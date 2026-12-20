import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Conjectures.BenGreen.BinaryStepCount.Pack021
import Conjectures.BenGreen.BinaryStepCount.Pack031

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/PrimitiveCovariancePSD.lean
section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

theorem covarianceEval_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι] {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (hA : Symmetric A) (hB : Symmetric B) :
    (∫ x, chaos A x * chaos B x ∂std ι) =
      if h : e=d then (d.factorial : ℝ) * ∑ w, A w * (transportArray h B) w else 0 := by
  by_cases h : e=d
  · subst e
    rw [dite_eq_left rfl]
    exact integral_chaos_mul_symmetric hA hB
  · rw [dite_eq_right h]
    exact integral_chaos_mul_different_degrees (Ne.symm h) A B

variable {I J : Type*} (ιs : I → Type*)
variable [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

theorem primitive_covariance_integral_tendsto (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a b : J) :
    Tendsto (fun i => ∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x ∂std (ιs i))
      (U : Filter I) (𝓝 (primitiveListCovariance ιs U D B a b)) := by
  unfold primitiveListCovariance
  by_cases h : D b = D a
  · rw [dite_eq_left h]
    have he (i : I) : (∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x
        ∂std (ιs i)) = primitiveCovarianceEval ιs h (B a) (B b) i := by
      rw [covarianceEval_eq_integral _ _ ((B a).val i).property ((B b).val i).property, dite_eq_left h]
      rfl
    simpa only [he] using primitiveCovarianceEval_tendsto ιs U h (B a) (B b)
  · rw [dite_eq_right h]
    have he (i : I) : (∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x
        ∂std (ιs i)) = 0 :=
      integral_chaos_mul_different_degrees (Ne.symm h) _ _
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : I => (0:ℝ)) (U : Filter I) (𝓝 0))

theorem primitive_covariance_symmetric (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a b : J) :
    primitiveListCovariance ιs U D B a b = primitiveListCovariance ιs U D B b a := by
  have h := primitive_covariance_integral_tendsto ιs U D B a b
  have h' := primitive_covariance_integral_tendsto ιs U D B b a
  have he : (fun i => ∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x ∂std (ιs i)) =
      fun i => ∫ x, chaos ((B b).val i).val.ofLp x * chaos ((B a).val i).val.ofLp x ∂std (ιs i) := by
    funext i
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => mul_comm _ _
  rw [he] at h
  exact tendsto_nhds_unique h h'

 
theorem primitive_covariance_posSemidef [Fintype J] [DecidableEq J]
    (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j))) :
    (Matrix.of (primitiveListCovariance ιs U D B)).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext a b
    exact primitive_covariance_symmetric ιs U D B b a
  · intro v
    let K := primitiveListCovariance ιs U D B
    let f (i : I) (a : J) (x : ιs i → ℝ) := chaos ((B a).val i).val.ofLp x
    let F (i : I) := ∑ a, ∑ b, (v a * v b) * ∫ x, f i a x * f i b x ∂std (ιs i)
    have hF : Tendsto F (U : Filter I) (𝓝 (∑ a, ∑ b, (v a * v b) * K a b)) := by
      refine tendsto_finsetSum _ (fun a _ => tendsto_finsetSum _ (fun b _ => ?_))
      exact (primitive_covariance_integral_tendsto ιs U D B a b).const_mul _
    have hnon (i : I) : 0 ≤ F i := by
      have hi (a b : J) : Integrable (fun x => f i a x * f i b x) (std (ιs i)) :=
        (memLp_chaos ((B a).val i).val.ofLp).integrable_mul (memLp_chaos ((B b).val i).val.ofLp)
      have he : F i = ∫ x, (∑ a, v a * f i a x)^2 ∂std (ιs i) := by
        unfold F
        simp_rw [← integral_const_mul]
        calc
          _ = ∑ a, ∫ x, ∑ b, (v a*v b) * (f i a x*f i b x) ∂std (ιs i) := by
            apply Finset.sum_congr rfl
            intro a _
            exact (integral_finsetSum Finset.univ (fun b _ => (hi a b).const_mul (v a*v b))).symm
          _ = ∫ x, ∑ a, ∑ b, (v a*v b) * (f i a x*f i b x) ∂std (ιs i) :=
            (integral_finsetSum Finset.univ (fun a _ => integrable_finsetSum _ (fun b _ =>
              (hi a b).const_mul (v a*v b)))).symm
          _ = _ := by
            apply integral_congr_ae
            filter_upwards with x
            simp only [pow_two, Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            ring
      rw [he]
      exact integral_nonneg (fun x => sq_nonneg _)
    have h := ge_of_tendsto hF (Filter.Eventually.of_forall hnon)
    convert h using 1
    simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change v a * (K a b * v b) = (v a * v b) * K a b
    ring

end Green17.SymmetricChaos
end

-- Green17/PrimitiveGaussianReference.lean
section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem multiplicity_degree_one (w : Fin 1 → ι) (a : ι) :
    multiplicity w a = if w 0 = a then 1 else 0 := by
  unfold multiplicity
  by_cases h : w 0 = a
  · rw [ite_eq_left h]
    letI : Unique {i : Fin 1 // w i = a} := ⟨⟨⟨0,h⟩⟩, fun _ => Subsingleton.elim _ _⟩
    exact Fintype.card_unique
  · rw [ite_eq_right h]
    letI : IsEmpty {i : Fin 1 // w i = a} :=
      ⟨fun i => h ((congrArg w (Subsingleton.elim i.val 0)).symm.trans i.property)⟩
    exact Fintype.card_eq_zero

theorem raw_degree_one (w : Fin 1 → ι) (x : ι → ℝ) :
    raw (multiplicity w) x = x (w 0) := by
  classical
  unfold raw
  rw [Finset.prod_eq_single (w 0)]
  · rw [multiplicity_degree_one, ite_eq_left rfl]
    simp [HermiteGaussian.H, Polynomial.hermite_one]
  · intro b _ hb
    rw [multiplicity_degree_one, ite_eq_right (Ne.symm hb)]
    simp [HermiteGaussian.H, Polynomial.hermite_zero]
  · simp

theorem chaos_linear_dot (A : (Fin 1 → ι) → ℝ) (x : ι → ℝ) :
    chaos A x = ∑ a, A (fun _ => a) * x a := by
  unfold chaos
  simp_rw [raw_degree_one]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι)
  intro w
  have h : (fun (_ : Fin 1) => w 0) = w := by
    funext i
    exact congrArg w (Subsingleton.elim _ _)
  rw [show (Equiv.funUnique (Fin 1) ι) w = w 0 from rfl, h]

 
theorem covariance_reference_gram (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (a b : ι) :
    (∑ w : Fin 1 → ι, CFC.sqrt S a (w 0) * CFC.sqrt S b (w 0)) = S a b := by
  have hs : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg S).isSelfAdjoint
  have hsq := CFC.sqrt_mul_sqrt_self S hS.nonneg
  calc
    _ = ∑ k, CFC.sqrt S a k * CFC.sqrt S b k :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ (fun _ => rfl)
    _ = (CFC.sqrt S * (CFC.sqrt S)ᵀ) a b := by rw [Matrix.mul_apply]; rfl
    _ = _ := by rw [hs,hsq]

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]

 
theorem primitive_moments_gaussian_reference
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) :
    let S := Matrix.of (primitiveListCovariance ιs U D B)
    Tendsto (fun i => ∫ x : ιs i → ℝ, (L.map (fun j => chaos ((B j).val i).val.ofLp x)).prod
        ∂std (ιs i)) (U : Filter I)
      (𝓝 (∫ x : J → ℝ, (L.map (fun j => ∑ k, CFC.sqrt S j k * x k)).prod ∂std J)) := by
  dsimp only
  let S := Matrix.of (primitiveListCovariance ιs U D B)
  have hS := primitive_covariance_posSemidef ιs U D B
  let A (j : J) (w : Fin 1 → J) := CFC.sqrt S j (w 0)
  have h := linear_reference_moment A L
  have hK : (fun a b => ∑ w, A a w * A b w) = primitiveListCovariance ιs U D B := by
    funext a b
    exact covariance_reference_gram S hS a b
  rw [hK] at h
  have he :
      (fun x : J → ℝ => (L.map (fun j => chaos (A j) x)).prod) =
      fun x => (L.map (fun j => ∑ k, CFC.sqrt S j k*x k)).prod := by
    funext x
    have hv : (fun j => chaos (A j) x) = fun j => ∑ k, CFC.sqrt S j k*x k := by
      funext j
      exact chaos_linear_dot (A j) x
    rw [hv]
  have h' := primitive_monomial_mean_limit ιs U D hD B hB L
  rw [← h, he] at h'
  exact h'

end Green17.SymmetricChaos
end

-- Green17/InjectiveGaussianWord.lean
section
open MeasureTheory WithLp
open scoped BigOperators
namespace Green17.SymmetricChaos
open Green17.HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem multiplicity_injective_word (w : Fin d ↪ ι) (a : ι) :
    multiplicity (w : Fin d → ι) a = if a ∈ Set.range w then 1 else 0 := by
  classical
  by_cases h : a ∈ Set.range w
  · obtain ⟨i,rfl⟩ := h
    have he : w i ∈ Set.range w := ⟨i,rfl⟩
    rw [if_pos he]
    unfold multiplicity
    letI : Unique {j : Fin d // w j = w i} :=
      ⟨⟨i,rfl⟩,fun j => Subtype.ext (w.injective j.property)⟩
    exact Fintype.card_unique
  · rw [if_neg h]
    unfold multiplicity
    letI : IsEmpty {j : Fin d // w j = a} := ⟨fun j => h ⟨j.val,j.property⟩⟩
    exact Fintype.card_eq_zero

 
theorem raw_injective_word (w : Fin d ↪ ι) (x : ι → ℝ) :
    raw (multiplicity (w : Fin d → ι)) x = ∏ i, x (w i) := by
  classical
  unfold raw
  have he (a : ι) : HermiteGaussian.H (multiplicity (w : Fin d → ι) a) (x a) =
      if a ∈ Set.range w then x a else 1 := by
    rw [multiplicity_injective_word]
    split_ifs <;> simp [HermiteGaussian.H,Polynomial.hermite_one,Polynomial.hermite_zero]
  simp_rw [he]
  rw [← Finset.prod_filter]
  have hu : Finset.univ.filter (· ∈ Set.range w) = (Finset.univ : Finset (Fin d)).map w := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Set.mem_range]
  rw [hu,Finset.prod_map]

theorem singleArray_chaos_injective_word (w : Fin d ↪ ι) (x : ι → ℝ) :
    chaos (Pi.single (w : Fin d → ι) (1 : ℝ)) x = ∏ i, x (w i) := by
  classical
  unfold chaos
  have h (j : Fin d → ι) : (Pi.single (w : Fin d → ι) (1:ℝ) : (Fin d → ι) → ℝ) j =
      if j = (w : Fin d → ι) then 1 else 0 := by
    rw [Pi.single_apply]
  simp_rw [h]
  rw [Finset.sum_eq_single (w : Fin d → ι)]
  · simp [raw_injective_word]
  · intro j _ hj
    simp [hj]
  · simp

end Green17.SymmetricChaos
end

-- Green17/PrimitiveProjectionMoments.lean
section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct

variable {J X : Type*} [Fintype J] [MeasurableSpace X]

theorem finiteLinearPower_expand (c : J → ℝ) (y : J → ℝ) (p : ℕ) :
    (∑ j, c j*y j)^p =
      ∑ u : Fin p → J, (∏ r, c (u r)) * ((List.ofFn u).map y).prod := by
  classical
  have hh := Fintype.prod_sum (fun (_ : Fin p) (j : J) => c j*y j)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.prod_mul_distrib, List.map_ofFn, List.prod_ofFn]
  rfl

theorem finiteLinearPower_mean {μ : Measure X}
    (c : J → ℝ) (Y : J → X → ℝ) (p : ℕ)
    (h : ∀ u : Fin p → J, Integrable (fun x => ((List.ofFn u).map (fun j => Y j x)).prod) μ) :
    (∫ x, (∑ j, c j*Y j x)^p ∂μ) =
      ∑ u : Fin p → J, (∏ r, c (u r)) * (∫ x, ((List.ofFn u).map (fun j => Y j x)).prod ∂μ) := by
  simp_rw [finiteLinearPower_expand]
  rw [integral_finsetSum _ (fun u _ => (h u).const_mul _)]
  simp only [integral_const_mul]

theorem finiteLinearPower_integrable {μ : Measure X}
    (c : J → ℝ) (Y : J → X → ℝ) (p : ℕ)
    (h : ∀ u : Fin p → J, Integrable (fun x => ((List.ofFn u).map (fun j => Y j x)).prod) μ) :
    Integrable (fun x => (∑ j, c j*Y j x)^p) μ := by
  simp_rw [finiteLinearPower_expand]
  exact integrable_finsetSum _ (fun u _ => (h u).const_mul _)

variable [DecidableEq J]
variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

theorem primitive_monomial_integrable
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) (i : I) :
    Integrable (fun x : ιs i → ℝ => (L.map (fun j => chaos ((B j).val i).val.ofLp x)).prod)
      (std (ιs i)) := by
  have h := primitiveWickLinear_integrable ιs U D hD B hB
    (monomialWickExpansion (primitiveListCovariance ιs U D B) L) i
  simpa only [monomialWickExpansion_eval] using h

theorem linear_gaussian_monomial_integrable (M : Matrix J J ℝ) (L : List J) :
    Integrable (fun x : J → ℝ => (L.map (fun j => ∑ k, M j k*x k)).prod) (std J) := by
  let U : Ultrafilter Unit := pure ()
  let A : J → (Fin 1 → J) → ℝ := fun j w => M j (w 0)
  let B := fun j => constantLinearPrimitive (A j)
  have h := primitive_monomial_integrable (fun _ : Unit => J) U (fun _ => 1)
    (fun _ => Nat.one_pos) B (fun j => degree_one_is_primitive _ U (B j)) L ()
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  have hv : (fun j => chaos (A j) x) = fun j => ∑ k, M j k*x k := by
    funext j
    exact chaos_linear_dot (A j) x
  change (L.map (fun j => chaos (A j) x)).prod = _
  rw [hv]

theorem primitive_projection_moment_limit
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (c : J → ℝ) (p : ℕ) :
    let S := Matrix.of (primitiveListCovariance ιs U D B)
    Tendsto (fun i => ∫ x : ιs i → ℝ, (∑ j, c j * chaos ((B j).val i).val.ofLp x)^p
        ∂std (ιs i)) (U : Filter I)
      (𝓝 (∫ x : J → ℝ, (∑ j, c j * ∑ k, CFC.sqrt S j k*x k)^p ∂std J)) := by
  dsimp only
  let S := Matrix.of (primitiveListCovariance ιs U D B)
  have ha (i : I) := finiteLinearPower_mean (μ := std (ιs i)) c
    (fun j x => chaos ((B j).val i).val.ofLp x) p
    (fun u => primitive_monomial_integrable ιs U D hD B hB (List.ofFn u) i)
  have hb := finiteLinearPower_mean (μ := std J) c
    (fun j x => ∑ k, CFC.sqrt S j k * x k) p
    (fun u => linear_gaussian_monomial_integrable (CFC.sqrt S) (List.ofFn u))
  change Tendsto (fun i => ∫ x : ιs i → ℝ, (∑ j, c j * chaos ((B j).val i).val.ofLp x)^p
    ∂std (ιs i)) (U : Filter I)
    (𝓝 (∫ x : J → ℝ, (∑ j, c j * ∑ k, CFC.sqrt S j k*x k)^p ∂std J))
  rw [hb]
  simp_rw [ha]
  exact tendsto_finsetSum _ (fun u _ =>
    (primitive_moments_gaussian_reference ιs U D hD B hB (List.ofFn u)).const_mul _)

end Green17.SymmetricChaos
end

-- Green17/GaussianSitePolynomial.lean
section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable {S : Type*} [Fintype S] [DecidableEq S]

def siteModeDegree (w : S → Fin 3) : ℕ := Fintype.card {s // w s ≠ 0}
def siteModeComponent (j : Fin 3) : Fin 2 :=
  ⟨j.val - 1, by omega⟩

def siteGaussianMode (w : S → Fin 3) (x : S × Fin 2 → ℝ) : ℝ :=
  ∏ s, if w s = 0 then 1 else x (s,siteModeComponent (w s))

noncomputable def siteGaussianWord (w : S → Fin 3) : Fin (siteModeDegree w) ↪ S × Fin 2 := by
  let e := (Fintype.equivFin {s // w s ≠ 0}).symm
  refine ⟨fun j => ((e j).val,siteModeComponent (w (e j).val)),?_⟩
  intro a b h
  exact e.injective (Subtype.ext (congrArg Prod.fst h))

theorem siteGaussianMode_word (w : S → Fin 3) (x : S × Fin 2 → ℝ) :
    siteGaussianMode w x = ∏ j, x (siteGaussianWord w j) := by
  classical
  unfold siteGaussianMode siteGaussianWord
  calc
    _ = ∏ s ∈ Finset.univ.filter (fun s => w s ≠ 0), x (s,siteModeComponent (w s)) := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro s _
      by_cases h : w s = 0 <;> simp [h]
    _ = ∏ s : {s // w s ≠ 0}, x (s.val,siteModeComponent (w s.val)) := by
      symm
      rw [Finset.prod_subtype (p := fun s => w s ≠ 0) (Finset.univ.filter (fun s => w s ≠ 0)) (by simp)]
    _ = _ := Fintype.prod_equiv (Fintype.equivFin {s // w s ≠ 0}) _ _ (fun j => by
      let e := Fintype.equivFin {s // w s ≠ 0}
      change x (j.val,siteModeComponent (w j.val)) =
        x ((e.symm (e j)).val,siteModeComponent (w (e.symm (e j)).val))
      rw [e.symm_apply_apply])

noncomputable def siteGaussianModeArray (w : S → Fin 3) :
    (Fin (siteModeDegree w) → S × Fin 2) → ℝ :=
  Pi.single (siteGaussianWord w : Fin (siteModeDegree w) → S × Fin 2) 1

theorem siteGaussianModeArray_ae (w : S → Fin 3) :
    ((chaosL2 (siteGaussianModeArray w) : (S × Fin 2 → ℝ) →₂[std (S × Fin 2)] ℝ) :
        (S × Fin 2 → ℝ) → ℝ) =ᵐ[std (S × Fin 2)] siteGaussianMode w := by
  filter_upwards [chaosL2_coefficients_ae (siteGaussianModeArray w)] with x hx
  rw [hx,siteGaussianModeArray,singleArray_chaos_injective_word,siteGaussianMode_word]

variable {I : Type*} (S' : I → Type*) [∀ i, Fintype (S' i)] [∀ i, DecidableEq (S' i)]

noncomputable def siteGaussianPolynomialL2
    (d : ℕ) (c : ∀ i, (S' i → Fin 3) → ℝ) (i : I) :
    (S' i × Fin 2 → ℝ) →₂[std (S' i × Fin 2)] ℝ :=
  ∑ w : {w : S' i → Fin 3 // siteModeDegree w ≤ d},
    c i w.val • chaosL2 (siteGaussianModeArray w.val)

 
theorem siteGaussianPolynomial_uniformlyGraded
    (d : ℕ) (c : ∀ i, (S' i → Fin 3) → ℝ) :
    UniformlyGraded (fun i => S' i × Fin 2) (siteGaussianPolynomialL2 S' d c) := by
  let J (i : I) := {w : S' i → Fin 3 // siteModeDegree w ≤ d}
  let g (i : I) (w : J i) := siteModeDegree w.val
  let A (i : I) (w : J i) := c i w.val • siteGaussianModeArray w.val
  refine ⟨d+1,fun i => gradedCollectArray (g i) (A i),
    fun i => symmetric_gradedCollectArray (g i) (A i),?_⟩
  intro i
  rw [gradedCollectArray_eval (g i) (A i) (fun w => Nat.lt_succ_of_le w.property)]
  simp only [A,chaosL2_smul_array,siteGaussianPolynomialL2]
  rfl

end Green17.PhaseHaar
end

-- Green17/GaussianSitePolynomialEnergy.lean
section
open MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable {S : Type*} [Fintype S] [DecidableEq S]

def siteModeMultiIndex (w : S → Fin 3) (a : S × Fin 2) : ℕ :=
  if w a.1 = a.2.succ then 1 else 0

theorem siteModeMultiIndex_injective : Function.Injective (siteModeMultiIndex (S := S)) := by
  intro w v h
  funext s
  have ha (a b : Fin 3) (h : ∀ k : Fin 2, (if a=k.succ then 1 else 0 : ℕ) =
      (if b=k.succ then 1 else 0)) : a=b := by
    fin_cases a <;> fin_cases b <;> first | rfl | exfalso; first | simpa using h 0 | simpa using h 1
  apply ha
  intro k
  exact congrFun h (s,k)

theorem siteGaussianMode_eq_raw (w : S → Fin 3) : siteGaussianMode w = raw (siteModeMultiIndex w) := by
  funext x
  unfold siteGaussianMode raw
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro s _
  rw [Fin.prod_univ_two]
  generalize h : w s = a
  fin_cases a <;>
    norm_num [siteModeMultiIndex,h,siteModeComponent, HermiteGaussian.H,
      Polynomial.hermite_zero,Polynomial.hermite_one]

theorem siteModeMultiIndex_factorial (w : S → Fin 3) :
    factorialWeight (siteModeMultiIndex w) = 1 := by
  unfold factorialWeight
  apply Finset.prod_eq_one
  intro j _
  unfold siteModeMultiIndex
  split_ifs <;> norm_num

theorem siteGaussianMode_gram (w v : S → Fin 3) :
    (∫ x, siteGaussianMode w x * siteGaussianMode v x ∂std (S × Fin 2)) =
      if w=v then 1 else 0 := by
  rw [siteGaussianMode_eq_raw,siteGaussianMode_eq_raw,integral_raw_mul,siteModeMultiIndex_factorial]
  simp only [siteModeMultiIndex_injective.eq_iff]

theorem siteGaussianModeOrthonormal :
    Orthonormal ℝ (fun w : S → Fin 3 => chaosL2 (siteGaussianModeArray w)) := by
  apply orthonormal_iff_ite.mpr
  intro w v
  rw [MeasureTheory.L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (siteGaussianMode_gram w v)
  filter_upwards [siteGaussianModeArray_ae w,siteGaussianModeArray_ae v] with x hw hv
  rw [hw,hv]
  simp [Real.inner_apply,mul_comm]

 
theorem siteGaussianPolynomial_energy {I : Type*} (S' : I → Type*) [∀ i, Fintype (S' i)]
    [∀ i, DecidableEq (S' i)] (d : ℕ) (c : ∀ i, (S' i → Fin 3) → ℝ) (i : I) :
    ‖siteGaussianPolynomialL2 S' d c i‖^2 =
      ∑ w : {w : S' i → Fin 3 // siteModeDegree w ≤ d}, (c i w.val)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold siteGaussianPolynomialL2
  let E := {w : S' i → Fin 3 // siteModeDegree w ≤ d}
  have ho : Orthonormal ℝ (fun w : E => chaosL2 (siteGaussianModeArray w.val)) :=
    (siteGaussianModeOrthonormal (S := S' i)).comp Subtype.val Subtype.val_injective
  rw [ho.inner_sum]
  simp [starRingEnd_apply,pow_two]
  rfl

end Green17.PhaseHaar
end
