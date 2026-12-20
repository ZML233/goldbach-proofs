import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.OpenPos
import Conjectures.BenGreen.BinaryStepCount.Pack012
import Conjectures.BenGreen.BinaryStepCount.Pack015
import Conjectures.BenGreen.BinaryStepCount.Pack021
import Conjectures.BenGreen.BinaryStepCount.Pack029
import Conjectures.BenGreen.BinaryStepCount.Pack031
import Conjectures.BenGreen.BinaryStepCount.Pack032
import Conjectures.BenGreen.BinaryStepCount.Pack035
import Conjectures.BenGreen.BinaryStepCount.Pack041
import Conjectures.BenGreen.BinaryStepCount.Pack043
import Conjectures.BenGreen.BinaryStepCount.Pack055

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/GaussianPrefixIndependence.lean
section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace Green17.SymmetricChaos

 
theorem gaussianCoordinateLaws_indep_prefix_tail
    (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K)
    (hps : ∀ (f : Bool → ℕ), (Matrix.of (fun a b => K (f a) (f b))).PosSemidef)
    {P T : Type} (pf : P → ℕ) (tail : T → ℕ)
    (hz : ∀ p t, K (pf p) (tail t) = 0) :
    IndepFun (fun (x : ℕ → ℝ) p => x (pf p)) (fun (x : ℕ → ℝ) t => x (tail t))
      (ν : Measure (ℕ → ℝ)) := by
  have h := gaussianCoordinateLaws_isGaussianProcess ν K hν (Sum.elim pf tail)
  have he : (fun j (x : ℕ → ℝ) => x (Sum.elim pf tail j)) =
      Sum.elim (fun p (x : ℕ → ℝ) => x (pf p)) (fun t (x : ℕ → ℝ) => x (tail t)) := by
    funext j x
    cases j <;> rfl
  rw [he] at h
  refine h.indepFun_of_covariance_eq_zero
    (fun p => (measurable_pi_apply (pf p)).aemeasurable)
    (fun t => (measurable_pi_apply (tail t)).aemeasurable) (fun p t => ?_)
  rw [gaussianCoordinateLaws_covariance ν K hν hps]
  exact hz p t

end Green17.SymmetricChaos
end

-- Green17/HilbertUltraPowers.lean
section
open Filter
open scoped InnerProductSpace
namespace Green17.HilbertUltra

variable (E : ℕ → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)

include hU
 
theorem limitOperator_congr
    (T S : ∀ i, E i →L[ℝ] E i) (C D : ℝ)
    (hT : ∀ i, ‖T i‖ ≤ C) (hS : ∀ i, ‖S i‖ ≤ D) (h : ∀ i x, T i x = S i x) :
    limitOperator E E U T C hT = limitOperator E E U S D hS := by
  ext v
  obtain ⟨a,rfl⟩ := familyClass_surjective E U hU v
  rw [limitOperator_familyClass,limitOperator_familyClass]
  congr 1
  apply Subtype.ext
  exact funext fun i => h i (a.val i)

theorem limitOperator_identity
    (S : ∀ i, E i →L[ℝ] E i) (C : ℝ) (hS : ∀ i, ‖S i‖ ≤ C)
    (h : ∀ i x, S i x = x) :
    limitOperator E E U S C hS = 1 := by
  ext v
  obtain ⟨a,rfl⟩ := familyClass_surjective E U hU v
  rw [limitOperator_familyClass]
  change familyClass E U (mapFamily E E S C hS a) = familyClass E U a
  congr 1
  apply Subtype.ext
  exact funext fun i => h i (a.val i)

theorem limitOperator_mul
    (T S R : ∀ i, E i →L[ℝ] E i) (C D F : ℝ)
    (hT : ∀ i, ‖T i‖ ≤ C) (hS : ∀ i, ‖S i‖ ≤ D) (hR : ∀ i, ‖R i‖ ≤ F)
    (h : ∀ i x, R i x = T i (S i x)) :
    limitOperator E E U R F hR =
      limitOperator E E U T C hT * limitOperator E E U S D hS := by
  ext v
  obtain ⟨a,rfl⟩ := familyClass_surjective E U hU v
  change limitOperator E E U R F hR (familyClass E U a) =
    limitOperator E E U T C hT (limitOperator E E U S D hS (familyClass E U a))
  rw [limitOperator_familyClass,limitOperator_familyClass,limitOperator_familyClass]
  congr 1
  apply Subtype.ext
  exact funext fun i => h i (a.val i)

theorem limitOperator_pow_of_bound
    (T : ∀ i, E i →L[ℝ] E i) (C : ℝ) (hT : ∀ i, ‖T i‖ ≤ C)
    (D : ℕ → ℝ) (hPow : ∀ k i, ‖(T i)^k‖ ≤ D k) (k : ℕ) :
    (limitOperator E E U T C hT)^k =
      limitOperator E E U (fun i => (T i)^k) (D k) (hPow k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    symm
    exact limitOperator_identity E U hU _ _ _ (fun i x => by simp)
  | succ k ih =>
    rw [pow_succ',ih]
    symm
    exact limitOperator_mul E U hU T (fun i => (T i)^k) _
      C (D k) (D (k+1)) hT (hPow k) (hPow (k+1)) (fun i x => by rw [pow_succ']; rfl)

omit hU

variable [∀ i, CompleteSpace (E i)]
theorem limitOperator_adjoint_of_pointwise
    (T S : ∀ i, E i →L[ℝ] E i) (C D : ℝ)
    (hT : ∀ i, ‖T i‖ ≤ C) (hS : ∀ i, ‖S i‖ ≤ D)
    (h : ∀ i, (T i).adjoint = S i) :
    (limitOperator E E U T C hT).adjoint = limitOperator E E U S D hS := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro y x
  calc
    _ = ⟪x,limitOperator E E U S D hS y⟫_ℝ := real_inner_comm _ _
    _ = ⟪limitOperator E E U T C hT x,y⟫_ℝ :=
      (limitOperator_adjoint_pair E E U T S C D hT hS
        (fun i a b => by rw [← h i]; exact ((T i).adjoint_inner_right a b).symm) x y).symm
    _ = ⟪y,limitOperator E E U T C hT x⟫_ℝ := real_inner_comm y (limitOperator E E U T C hT x)

end Green17.HilbertUltra
end

-- Green17/RoleLiteralTensor.lean
section
open Matrix
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {A B J : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype J]

def layoutSlotEquiv {d : ℕ} (tag : Fin d → J) (D : J → ℕ)
    (e : ∀ j, Fin (D j) ≃ {x // tag x = j}) : (Σ j, Fin (D j)) ≃ Fin d :=
  (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv tag)

def layoutWordEquiv {d : ℕ} (tag : Fin d → J) (D : J → ℕ)
    (e : ∀ j, Fin (D j) ≃ {x // tag x = j}) : (Fin d → A) ≃ ((j : J) → Fin (D j) → A) :=
  { toFun := fun w j k => w (e j k).val
    invFun := fun b t => let s := (layoutSlotEquiv tag D e).symm t; b s.1 s.2
    left_inv := fun w => by
      funext t
      let z := (layoutSlotEquiv tag D e).symm t
      change w (layoutSlotEquiv tag D e z) = w t
      rw [Equiv.apply_symm_apply]
    right_inv := fun b => by
      funext j k
      have he : (layoutSlotEquiv tag D e).symm (e j k).val = ⟨j,k⟩ :=
        (layoutSlotEquiv tag D e).symm_apply_apply ⟨j,k⟩
      exact congrArg (fun t : Σ j, Fin (D j) => b t.1 t.2) he }

theorem wordTensor_mulVec_literal {d : ℕ} (M : Matrix B A ℝ) (tag : Fin d → J)
    (D : J → ℕ) (e : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (X : ∀ j, (Fin (D j) → A) → ℝ) :
    wordTensor M d *ᵥ literalTensorOfArrays tag D e X =
      literalTensorOfArrays tag D e (fun j => wordTensor M (D j) *ᵥ X j) := by
  classical
  funext u
  change (∑ v, wordTensor M d u v * literalTensorOfArrays tag D e X v) = _
  unfold literalTensorOfArrays labeledTensor
  change (∑ v, wordTensor M d u v * ∏ j, X j (fun k => v (e j k).val)) =
    ∏ j, ∑ w : Fin (D j) → A, wordTensor M (D j) (fun k => u (e j k).val) w * X j w
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (layoutWordEquiv tag D e)
  intro v
  have ht : wordTensor M d u v = ∏ j, wordTensor M (D j)
      (fun k => u (e j k).val) (fun k => v (e j k).val) := by
    unfold wordTensor
    rw [← Fintype.prod_sigma (fun z : Σ j, Fin (D j) => M (u (e z.1 z.2).val) (v (e z.1 z.2).val))]
    exact Fintype.prod_equiv (layoutSlotEquiv tag D e).symm _ _ (fun t => by
      let z := (layoutSlotEquiv tag D e).symm t
      change M (u t) (v t) = M (u (layoutSlotEquiv tag D e z)) (v (layoutSlotEquiv tag D e z))
      rw [Equiv.apply_symm_apply])
  rw [ht,← Finset.prod_mul_distrib]
  rfl

 
theorem wordTensor_mulVec_canonicalWickArray (M : Matrix B A ℝ) (D : J → ℕ)
    (X : ∀ j, (Fin (D j) → A) → ℝ) :
    wordTensor M (WickTotalSlots D) *ᵥ canonicalWickArray D X =
      canonicalWickArray D (fun j => wordTensor M (D j) *ᵥ X j) :=
  wordTensor_mulVec_literal M _ _ _ _

end Green17.SymmetricChaos
end

-- Green17/ExactLinearWickPolynomial.lean
section
open MeasureTheory Filter WithLp
open scoped Topology BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {J ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pure_primitive_covariance_linear (A : J → (Fin 1 → ι) → ℝ) :
    primitiveListCovariance (fun _ : Unit => ι) (pure ()) (fun _ : J => 1)
      (fun j => constantLinearPrimitive (A j)) = fun a b => ∑ w, A a w * A b w := by
  funext a b
  let U : Ultrafilter Unit := pure ()
  let B := fun j => constantLinearPrimitive (A j)
  change primitiveListCovariance (fun _ : Unit => ι) U (fun _ : J => 1) B a b = _
  unfold primitiveListCovariance
  rw [dite_eq_left rfl]
  have h := primitiveCovarianceEval_tendsto (fun _ : Unit => ι) U rfl (B a) (B b)
  change Tendsto _ ((pure () : Ultrafilter Unit) : Filter Unit) _ at h
  rw [Ultrafilter.coe_pure] at h
  have hh := tendsto_nhds_unique h (tendsto_pure_nhds (primitiveCovarianceEval
    (fun _ : Unit => ι) rfl (B a) (B b)) ())
  rw [hh]
  change (Nat.factorial 1 : ℝ) * (∑ w, A a w * A b w) = _
  norm_num

 
theorem canonicalListWickL2_linear_ae (A : J → (Fin 1 → ι) → ℝ) (L : List J) :
    (canonicalListWickL2 (fun _ : J => 1) A L : (ι → ℝ) → ℝ) =ᵐ[std ι] fun x =>
      covarianceWick (fun a b => ∑ w, A a w * A b w) (fun j => chaos (A j) x) L := by
  let U : Ultrafilter Unit := pure ()
  let B := fun j => constantLinearPrimitive (A j)
  obtain ⟨F,_,hF,hlim⟩ := primitiveWickPolynomial_approx (fun _ : Unit => ι) U
    (fun _ : J => 1) (fun _ => Nat.one_pos) B
    (fun j => degree_one_is_primitive _ U (B j)) L
  change Tendsto _ ((pure () : Ultrafilter Unit) : Filter Unit) _ at hlim
  rw [Ultrafilter.coe_pure] at hlim
  have hzero := tendsto_nhds_unique (tendsto_pure_nhds
    (fun i : Unit => ‖F i - canonicalListWickL2 (fun _ : J => 1) A L‖) ()) hlim
  have he : F () = canonicalListWickL2 (fun _ : J => 1) A L :=
    sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hx := hF ()
  change (F () : (ι → ℝ) → ℝ) =ᵐ[std ι] fun x =>
    covarianceWick (primitiveListCovariance (fun _ : Unit => ι) (pure ())
      (fun _ : J => 1) (fun j => constantLinearPrimitive (A j))) (fun j => chaos (A j) x) L at hx
  rw [pure_primitive_covariance_linear,he] at hx
  exact hx

end Green17.SymmetricChaos
end

-- Green17/RoleChaosColumn.lean
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Topology NNReal
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem std_isOpenPosMeasure : Measure.IsOpenPosMeasure (std ι) := by
  letI : Measure.IsOpenPosMeasure (gaussianReal (0:ℝ) (1:ℝ≥0)) :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0) ≠ 0)).isOpenPosMeasure
  exact inferInstanceAs (Measure.IsOpenPosMeasure (Measure.pi fun _ : ι => gaussianReal 0 1))

 
theorem chaos_slotProduct (d : ℕ) (A : Fin d → ι → ℝ) :
    chaos (fun w : Fin d → ι => ∏ i, A i (w i)) =
      fun x : ι → ℝ => covarianceWick
        (fun i j => ∑ k, A i k * A j k)
        (fun i => ∑ k, A i k * x k) (List.ofFn (fun i : Fin d => i)) := by
  let C (i : Fin d) (w : Fin 1 → ι) := A i (w 0)
  let f : List (Fin d) := List.ofFn (fun i : Fin d => i)
  let e (i : Fin d) : Fin 1 ≃ {r : Fin d // r = i} :=
    { toFun := fun _ => ⟨i,rfl⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun x => Subtype.ext x.property.symm }
  have hL : chaosL2 (fun w : Fin d → ι => ∏ i, A i (w i)) =
      canonicalListWickL2 (fun _ : Fin d => 1) C f := by
    change chaosL2 (fun w : Fin d → ι => ∏ i, A i (w i)) =
      canonicalListWickL2 (fun _ : Fin d => 1) C (List.ofFn (Equiv.refl (Fin d)))
    rw [canonicalListWick_ofFn _ _ d (Equiv.refl (Fin d))]
    have he := chaosL2_literalTensor_eq_canonical (fun i : Fin d => i)
      (fun _ => 1) e C
    change chaosL2 (fun w : Fin d → ι => ∏ i, A i (w i)) = _
    rw [← he]
    rfl
  have hK (i j : Fin d) : (∑ w : Fin 1 → ι, C i w * C j w) = ∑ k, A i k * A j k := by
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ (fun _ => rfl)
  have hC (x : ι → ℝ) (i : Fin d) : chaos (C i) x = ∑ k, A i k * x k :=
    chaos_linear_dot _ _
  have hc := canonicalListWickL2_linear_ae C f
  rw [← hL] at hc
  have hae := (chaosL2_coefficients_ae _).symm.trans hc
  letI : Measure.IsOpenPosMeasure (std ι) := std_isOpenPosMeasure
  apply Measure.eq_of_ae_eq (μ := std ι)
  · simpa only [hK,hC] using hae
  · exact continuous_chaos _
  · apply continuous_covarianceWick_comp
    intro j
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))

end Green17.SymmetricChaos
end

-- Green17/RoleChaosEvaluation.lean
section
open MeasureTheory Matrix WithLp
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem chaos_identityWordColumn {d : ℕ} (w : Fin d → A) (x : A → ℝ) :
    chaos (fun u => wordTensor (1 : Matrix A A ℝ) d u w) x = raw (multiplicity w) x := by
  rw [wordTensor_one]
  classical
  simp [chaos,Matrix.one_apply,Finset.sum_ite_eq']

theorem chaos_wordTensor_column {d : ℕ} (M : Matrix B A ℝ) (hM : Mᵀ * M = 1)
    (w : Fin d → A) (x : B → ℝ) :
    chaos (fun u => wordTensor M d u w) x = raw (multiplicity w) (Mᵀ *ᵥ x) := by
  rw [← chaos_identityWordColumn w (Mᵀ *ᵥ x)]
  have he1 := congrFun (chaos_slotProduct d (fun i b => M b (w i))) x
  have he2 := congrFun (chaos_slotProduct d (fun i a => (1 : Matrix A A ℝ) a (w i))) (Mᵀ *ᵥ x)
  change chaos (fun u => wordTensor M d u w) x = _ at he1
  change chaos (fun u => wordTensor (1 : Matrix A A ℝ) d u w) (Mᵀ *ᵥ x) = _ at he2
  rw [he1,he2]
  congr 1
  · funext i j
    calc
      _ = (Mᵀ * M) (w i) (w j) := rfl
      _ = (1 : Matrix A A ℝ) (w i) (w j) := by rw [hM]
      _ = ((1 : Matrix A A ℝ)ᵀ * (1 : Matrix A A ℝ)) (w i) (w j) := by simp
      _ = _ := rfl
  · funext i
    change (Mᵀ *ᵥ x) (w i) =
      (∑ k, (1 : Matrix A A ℝ) k (w i) * (Mᵀ *ᵥ x) k)
    simp [Matrix.one_apply,Finset.sum_ite_eq']

 
theorem chaos_wordTensor_mulVec {d : ℕ} (M : Matrix B A ℝ) (hM : Mᵀ * M = 1)
    (a : (Fin d → A) → ℝ) (x : B → ℝ) :
    chaos (wordTensor M d *ᵥ a) x = chaos a (Mᵀ *ᵥ x) := by
  have he : chaos (wordTensor M d *ᵥ a) x =
      ∑ w, a w * chaos (fun u => wordTensor M d u w) x := by
    unfold chaos
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => ?_))
    ring
  rw [he]
  change _ = ∑ w, a w * raw (multiplicity w) (Mᵀ *ᵥ x)
  exact Finset.sum_congr rfl (fun w _ => congrArg (a w * ·) (chaos_wordTensor_column M hM w x))

end Green17.SymmetricChaos
end

-- Green17/RoleGaussianPullback.lean
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem std_roleProjection_measurePreserving (M : Matrix B A ℝ) (hM : Mᵀ * M = 1) :
    MeasurePreserving (fun x : B → ℝ => Mᵀ *ᵥ x) (std B) (std A) := by
  let l := Green17.matrixEuclideanMap Mᵀ
  let eB := MeasurableEquiv.toLp 2 (B → ℝ)
  let eA := MeasurableEquiv.toLp 2 (A → ℝ)
  have hB : (std B).map eB = stdGaussian (EuclideanSpace ℝ B) := map_pi_eq_stdGaussian
  have hA : (std A).map eA = stdGaussian (EuclideanSpace ℝ A) := map_pi_eq_stdGaussian
  have hL : (stdGaussian (EuclideanSpace ℝ B)).map l = stdGaussian (EuclideanSpace ℝ A) :=
    Green17.matrixEuclideanMap_coisometry Mᵀ (by simpa using hM)
  have hf : (fun x : B → ℝ => Mᵀ *ᵥ x) = eA.symm ∘ l ∘ eB := rfl
  refine ⟨?_,?_⟩
  · rw [hf]
    exact eA.symm.measurable.comp (l.continuous.measurable.comp eB.measurable)
  · rw [hf,← Measure.map_map eA.symm.measurable (l.continuous.measurable.comp eB.measurable),
      ← Measure.map_map l.continuous.measurable eB.measurable, hB,hL,← hA,
      Measure.map_map eA.symm.measurable eA.measurable]
    simp

noncomputable def roleGaussianPullback (M : Matrix B A ℝ) (hM : Mᵀ * M = 1) :
    ((A → ℝ) →₂[std A] ℝ) →ₗᵢ[ℝ] ((B → ℝ) →₂[std B] ℝ) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : B → ℝ => Mᵀ *ᵥ x) (std_roleProjection_measurePreserving M hM)

theorem roleGaussianPullback_chaosL2 (M : Matrix B A ℝ) (hM : Mᵀ * M = 1)
    {d : ℕ} (a : (Fin d → A) → ℝ) :
    roleGaussianPullback M hM (chaosL2 a) = chaosL2 (wordTensor M d *ᵥ a) := by
  let f (x : B → ℝ) := Mᵀ *ᵥ x
  have hf : MeasurePreserving f (std B) (std A) := std_roleProjection_measurePreserving M hM
  have hc := Lp.coeFn_compMeasurePreserving (chaosL2 a) hf
  have ha := hf.quasiMeasurePreserving.ae_eq (chaosL2_coefficients_ae a)
  apply Lp.ext
  refine hc.trans (ha.trans ?_)
  filter_upwards [chaosL2_coefficients_ae (wordTensor M d *ᵥ a)] with x hx
  change chaos a (Mᵀ *ᵥ x) = (chaosL2 (wordTensor M d *ᵥ a)) x
  rw [hx,chaos_wordTensor_mulVec M hM]

theorem roleGaussianPullback_canonicalWick (M : Matrix B A ℝ) (hM : Mᵀ * M = 1)
    {J : Type*} (D : J → ℕ) (a : ∀ j, (Fin (D j) → A) → ℝ) (L : List J) :
    roleGaussianPullback M hM (canonicalListWickL2 D a L) =
      canonicalListWickL2 D (fun j => wordTensor M (D j) *ᵥ a j) L := by
  unfold canonicalListWickL2 canonicalWickL2
  rw [roleGaussianPullback_chaosL2,wordTensor_mulVec_canonicalWickArray]

end Green17.SymmetricChaos
end

-- Green17/RolePrimitiveForm.lean
section
open Filter Matrix WithLp MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ) (α β : ℕ → Type*)
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

 
noncomputable def PrimitiveFiniteForm.roleMap (F : PrimitiveFiniteForm U α)
    (M : ∀ i, Matrix (β i) (α i) ℝ) {C D : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C) (hD : 0 ≤ D) (hMT : ∀ i, ‖(M i)ᵀ‖ ≤ D) :
    PrimitiveFiniteForm U β where
  J := F.J
  D := F.D
  pos := F.pos
  B := fun j => roleTensorFamilies α β M hC hM (F.B j)
  primitive := fun j => roleTensorFamilies_primitive α β U M hC hM hD hMT (F.B j) (F.primitive j)
  terms := F.terms

theorem PrimitiveFiniteForm.roleMap_physical (F : PrimitiveFiniteForm U α)
    (M : ∀ i, Matrix (β i) (α i) ℝ) {C D : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C) (hD : 0 ≤ D) (hMT : ∀ i, ‖(M i)ᵀ‖ ≤ D)
    (hiso : ∀ i, (M i)ᵀ * M i = 1) (i : ℕ) :
    (F.roleMap U α β M hC hM hD hMT).physical U β i =
      roleGaussianPullback (M i) (hiso i) (F.physical U α i) := by
  unfold PrimitiveFiniteForm.roleMap PrimitiveFiniteForm.physical
  let X (j : F.J) := ((F.B j).val i).val.ofLp
  change canonicalWickLinear β F.D (fun j => roleTensorFamilies α β M hC hM (F.B j)) i F.terms =
    roleGaussianPullback (M i) (hiso i) (canonicalWickLinear α F.D F.B i F.terms)
  generalize F.terms = L
  induction L with
  | nil => rw [canonicalWickLinear,canonicalWickLinear,map_zero]
  | cons a L ih =>
    obtain ⟨c,W⟩ := a
    simp only [canonicalWickLinear,map_add,map_smul,← ih,roleGaussianPullback_canonicalWick]
    rfl

theorem rolePullback_uniformlyGraded
    (M : ∀ i, Matrix (β i) (α i) ℝ) (hiso : ∀ i, (M i)ᵀ * M i = 1)
    (X : ∀ i, (α i → ℝ) →₂[std (α i)] ℝ) (hX : UniformlyGraded α X) :
    UniformlyGraded β (fun i => roleGaussianPullback (M i) (hiso i) (X i)) := by
  obtain ⟨d,A,hS,hA⟩ := hX
  refine ⟨d,fun i k => wordTensor (M i) k.val *ᵥ A i k,fun i k => wordTensor_symmetry (M i) (hS i k),
    fun i => ?_⟩
  change gradedChaos (fun k => wordTensor (M i) k.val *ᵥ A i k) = roleGaussianPullback (M i) (hiso i) (X i)
  rw [← hA i]
  simp only [gradedChaos,map_sum,roleGaussianPullback_chaosL2]

end Green17.SymmetricChaos
end

-- Green17/RoleApproximationBounds.lean
section
open Filter Matrix MeasureTheory WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

theorem roleMatrix_opNorm_le_one {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (M : Matrix B A ℝ) (hM : Mᵀ * M = 1) :
    ‖M‖ ≤ 1 := by
  apply Green17.Flattening.opNorm_le_of_sq_bound _ zero_le_one
  intro a
  have h := dotProduct_transpose_mulVec M a (M *ᵥ a)
  rw [Matrix.mulVec_mulVec,hM,Matrix.one_mulVec] at h
  simp only [dotProduct,← pow_two] at h
  simpa only [one_pow,one_mul] using h.symm.le

theorem roleMatrix_transpose_opNorm_le_one {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (M : Matrix B A ℝ) (hM : Mᵀ * M = 1) :
    ‖Mᵀ‖ ≤ 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,Matrix.l2_opNorm_conjTranspose]
  exact roleMatrix_opNorm_le_one M hM

theorem roleTensorGrade_crossInner
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (M : Matrix C A ℝ) (N : Matrix C B ℝ) {d : ℕ}
    (a : symmetricGrade (ι := A) d) (b : symmetricGrade (ι := B) d) :
    ⟪roleTensorGrade M a,roleTensorGrade N b⟫_ℝ =
      a.val.ofLp ⬝ᵥ (wordTensor (Mᵀ*N) d *ᵥ b.val.ofLp) := by
  change inner ℝ (toLp 2 (wordTensor M d *ᵥ a.val.ofLp))
    (toLp 2 (wordTensor N d *ᵥ b.val.ofLp)) = _
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  exact wordTensor_pairing M N d a.val.ofLp b.val.ofLp

variable (U : Ultrafilter ℕ) (α β : ℕ → Type*)
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

 
theorem exists_role_local_primitive_approximation
    (hU : (U : Filter ℕ) ≤ atTop)
    (M : ∀ i, Matrix (β i) (α i) ℝ) (hiso : ∀ i, (M i)ᵀ*M i = 1)
    (X : ∀ i, (α i → ℝ) →₂[std (α i)] ℝ)
    (hX : UniformlyGraded α X) (R : ℝ) (hR : ∀ i, ‖X i‖ ≤ R)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : PrimitiveFiniteForm U α, ∀ᶠ i in (U : Filter ℕ),
      dist ((F.roleMap U α β M zero_le_one (fun n => roleMatrix_opNorm_le_one (M n) (hiso n))
        zero_le_one (fun n => roleMatrix_transpose_opNorm_le_one (M n) (hiso n))).physical U β i)
        (roleGaussianPullback (M i) (hiso i) (X i)) ≤ ε := by
  obtain ⟨F,hF⟩ := primitiveApproximable_of_uniformlyGraded U α hU X hX R hR ε hε
  refine ⟨F,?_⟩
  filter_upwards [hF] with i hi
  rw [PrimitiveFiniteForm.roleMap_physical U α β F M _ _ _ _ hiso]
  exact ((roleGaussianPullback (M i) (hiso i)).isometry.dist_eq _ _).le.trans hi

end Green17.SymmetricChaos
end

-- Green17/RoleGradeOperator.lean
section
open Filter Matrix WithLp
open scoped Matrix.Norms.L2Operator BigOperators InnerProductSpace
namespace Green17.SymmetricChaos

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

theorem wordTensor_smul (c : ℝ) (M : Matrix B A ℝ) (d : ℕ) :
    wordTensor (c • M) d = (c^d) • wordTensor M d := by
  ext a b
  simp [wordTensor, Finset.prod_mul_distrib]

theorem roleTensorGrade_identity {d : ℕ} (a : symmetricGrade (ι := A) d) :
    roleTensorGrade (1 : Matrix A A ℝ) a = a := by
  apply Subtype.ext
  change toLp 2 (wordTensor (1 : Matrix A A ℝ) d *ᵥ a.val.ofLp) = a.val
  rw [wordTensor_one, Matrix.one_mulVec, toLp_ofLp]

theorem roleTensorGrade_mul (M : Matrix C B ℝ) (N : Matrix B A ℝ) {d : ℕ}
    (a : symmetricGrade (ι := A) d) :
    roleTensorGrade (M*N) a = roleTensorGrade M (roleTensorGrade N a) := by
  apply Subtype.ext
  change toLp 2 (wordTensor (M*N) d *ᵥ a.val.ofLp) =
    toLp 2 (wordTensor M d *ᵥ (wordTensor N d *ᵥ a.val.ofLp))
  rw [wordTensor_mul, mulVec_mulVec]

noncomputable def roleTensorGradeLinear (M : Matrix B A ℝ) (d : ℕ) :
    symmetricGrade (ι := A) d →ₗ[ℝ] symmetricGrade (ι := B) d where
  toFun := roleTensorGrade M
  map_add' a b := by
    apply Subtype.ext
    change toLp 2 (wordTensor M d *ᵥ (a.val.ofLp + b.val.ofLp)) =
      toLp 2 (wordTensor M d *ᵥ a.val.ofLp + wordTensor M d *ᵥ b.val.ofLp)
    rw [Matrix.mulVec_add]
  map_smul' c a := by
    apply Subtype.ext
    change toLp 2 (wordTensor M d *ᵥ (c • a.val.ofLp)) =
      toLp 2 (c • (wordTensor M d *ᵥ a.val.ofLp))
    rw [Matrix.mulVec_smul]

noncomputable def roleTensorGradeOperator (M : Matrix B A ℝ) (d : ℕ) :
    symmetricGrade (ι := A) d →L[ℝ] symmetricGrade (ι := B) d :=
  (roleTensorGradeLinear M d).mkContinuous (‖M‖^d) (norm_roleTensorGrade_le M)

theorem roleTensorGradeOperator_bound (M : Matrix B A ℝ) (d : ℕ) :
    ‖roleTensorGradeOperator M d‖ ≤ ‖M‖^d :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_roleTensorGrade_le M)

theorem roleTensorGradeOperator_mul (M : Matrix C B ℝ) (N : Matrix B A ℝ) (d : ℕ) :
    roleTensorGradeOperator (M*N) d =
      (roleTensorGradeOperator M d).comp (roleTensorGradeOperator N d) :=
  ContinuousLinearMap.ext (roleTensorGrade_mul M N)

theorem roleTensorGradeOperator_one (d : ℕ) :
    roleTensorGradeOperator (1 : Matrix A A ℝ) d = 1 :=
  ContinuousLinearMap.ext roleTensorGrade_identity

theorem roleTensorGradeOperator_pow (M : Matrix A A ℝ) (d k : ℕ) :
    roleTensorGradeOperator (M^k) d = (roleTensorGradeOperator M d)^k := by
  induction k with
  | zero => simpa only [pow_zero] using (roleTensorGradeOperator_one (A := A) d)
  | succ k ih =>
    rw [pow_succ,roleTensorGradeOperator_mul,ih,pow_succ]
    rfl

theorem roleTensorGradeOperator_adjoint (M : Matrix B A ℝ) (d : ℕ) :
    (roleTensorGradeOperator M d).adjoint = roleTensorGradeOperator Mᵀ d := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro y x
  exact (roleTensorGrade_adjoint M x y).symm

end Green17.SymmetricChaos
end

-- Green17/RoleLocalJointModel.lean
section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ) (β : ℕ → Type*)
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
variable (α : ℕ → ℕ → Type*)
  [∀ r i, Fintype (α r i)] [∀ r i, DecidableEq (α r i)]

noncomputable def roleCatalogueForms
    (M : ∀ r i, Matrix (β i) (α r i) ℝ) (hiso : ∀ r i, (M r i)ᵀ*M r i = 1)
    (F : ∀ r, ℕ → PrimitiveFiniteForm U (α r)) (k : ℕ) :
    PrimitiveFiniteForm U β :=
  let r := (Nat.unpair k).1
  (F r (Nat.unpair k).2).roleMap U (α r) β (M r) zero_le_one
    (fun i => roleMatrix_opNorm_le_one (M r i) (hiso r i))
    zero_le_one (fun i => roleMatrix_transpose_opNorm_le_one (M r i) (hiso r i))

def roleCatalogueSupport (C : ℕ → PrimitiveFiniteForm U β) (r : ℕ) : Set ℕ :=
  {j | ∃ (n : ℕ) (a : (C (Nat.pair r n)).J),
    j = primitiveCatalogueIndex U β C ⟨Nat.pair r n,a⟩}

 
theorem countable_role_local_joint_model (hU : (U : Filter ℕ) ≤ atTop)
    (M : ∀ r i, Matrix (β i) (α r i) ℝ) (hiso : ∀ r i, (M r i)ᵀ*M r i = 1)
    (X : ∀ r i, (α r i → ℝ) →₂[std (α r i)] ℝ)
    (hX : ∀ r, UniformlyGraded (α r) (X r)) (R : ℕ → ℝ) (hR : ∀ r i, ‖X r i‖ ≤ R r) :
    ∃ (F : ∀ r, ℕ → PrimitiveFiniteForm U (α r))
      (ν : ProbabilityMeasure (ℕ → ℝ)) (V : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let C := roleCatalogueForms U β α M hiso F
      AmbientMarginals β U (catalogueDegrees U β C) (catalogueFamilies U β C) ν ∧
      (∀ r, V r ∈ Set.range (wickRestrictLp (roleCatalogueSupport U β C r) (ν : Measure (ℕ → ℝ)))) ∧
      ∀ (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t
          ((∑ r ∈ s, c r • roleGaussianPullback (M r i) (hiso r i) (X r i)) x) ∂std (β i))
          (U : Filter ℕ) (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, c r • V r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  let ε (n : ℕ) := (1:ℝ) / (n+1)
  have hpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hz : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hF using fun r n => exists_role_local_primitive_approximation U (α r) β hU (M r)
    (hiso r) (X r) (hX r) (R r) (hR r) (ε n) (hpos n)
  let C := roleCatalogueForms U β α M hiso F
  let D := catalogueDegrees U β C
  let B := catalogueFamilies U β C
  let E (r n : ℕ) := catalogueExpression U β C (Nat.pair r n)
  let Y (r i : ℕ) := roleGaussianPullback (M r i) (hiso r i) (X r i)
  have hD := catalogueDegrees_pos U β C
  have hB := catalogueFamilies_primitive U β C
  obtain ⟨ν,_,hν⟩ := exists_countable_primitive_model β U D hD B hB
  have hE (r n : ℕ) (j : (E r n).J) : (E r n).idx j ∈ roleCatalogueSupport U β C r :=
    ⟨n,j,rfl⟩
  have hc (r n : ℕ) : ∀ᶠ i in (U : Filter ℕ), dist ((E r n).physical β D B i) (Y r i) ≤ ε n := by
    let L (k : ℕ × ℕ) : PrimitiveFiniteForm U β :=
      (F k.1 k.2).roleMap U (α k.1) β (M k.1) zero_le_one
        (fun i => roleMatrix_opNorm_le_one (M k.1 i) (hiso k.1 i)) zero_le_one
        (fun i => roleMatrix_transpose_opNorm_le_one (M k.1 i) (hiso k.1 i))
    have he : C (Nat.pair r n) = L (r,n) := congrArg L (Nat.unpair_pair r n)
    simpa only [E,D,B,catalogueExpression_physical,he,L,Y] using hF r n
  obtain ⟨V,hS,hV⟩ := prescribed_graded_joint_phase_model U β Y D B hD hB ν hν
    E (roleCatalogueSupport U β C) hE ε hz hc
  exact ⟨F,ν,V,hν,hS,hV⟩

end Green17.SymmetricChaos
end

-- Green17/TernaryGradeRotation.lean
section
open Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def ternarySiteRotation (S : Type*) [DecidableEq S] :
    Matrix (S × Fin 2) (S × Fin 2) ℝ := siteBlockLift ternaryRotation

theorem ternarySiteRotation_six : (ternarySiteRotation S)^6 = 1 := by
  unfold ternarySiteRotation
  rw [← siteBlockLift_pow, ternaryRotation_six, siteBlockLift_one]

theorem ternarySiteRotation_transpose_pow :
    (ternarySiteRotation S)ᵀ = (ternarySiteRotation S)^5 := by
  unfold ternarySiteRotation
  rw [siteBlockLift_transpose, ternaryRotation_transpose_eq_pow, siteBlockLift_pow]

theorem ternaryGradeRotation_six (d : ℕ) :
    (roleTensorGradeOperator (ternarySiteRotation S) d)^6 = 1 := by
  rw [← roleTensorGradeOperator_pow, ternarySiteRotation_six, roleTensorGradeOperator_one]

theorem ternarySiteRotation_isometry :
    (ternarySiteRotation S)ᵀ * ternarySiteRotation S = 1 := by
  unfold ternarySiteRotation
  rw [siteBlockLift_transpose,← siteBlockLift_mul,ternaryRotation_transpose_mul_self,siteBlockLift_one]

theorem ternaryGradeRotation_adjoint (d : ℕ) :
    (roleTensorGradeOperator (ternarySiteRotation S) d).adjoint =
      (roleTensorGradeOperator (ternarySiteRotation S) d)^5 := by
  rw [roleTensorGradeOperator_adjoint,ternarySiteRotation_transpose_pow,roleTensorGradeOperator_pow]

theorem ternaryRoleSite_wordGram (j l : Fin 3) (d : ℕ) :
    wordTensor ((ternaryRoleSite S j)ᵀ * ternaryRoleSite S l) d =
      if j=l then 1 else ((1/2 : ℝ)^d) •
        (if l=j+1 then wordTensor (ternarySiteRotation S) d
          else (wordTensor (ternarySiteRotation S) d)ᵀ) := by
  rw [ternaryRoleSite_gram]
  by_cases h : j=l
  · simp [h,wordTensor_one]
  by_cases g : l=j+1
  · simp [h,g,wordTensor_smul,ternarySiteRotation]
  · simp [h,g,wordTensor_smul,ternarySiteRotation]

end Green17.PhaseHaar
end

-- Green17/RoleCatalogueCovariance.lean
section
open Filter Matrix WithLp
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

noncomputable def primitivePairCovariance (U : Ultrafilter I) {d e : ℕ}
    (A : GradeFamilies ιs d) (B : GradeFamilies ιs e) : ℝ :=
  if h : e=d then primitiveCovarianceLimit ιs U h A B else 0

theorem primitivePairCovariance_transport (U : Ultrafilter I) {d e d' e' : ℕ}
    (A : GradeFamilies ιs d) (B : GradeFamilies ιs e) (ha : d=d') (hb : e=e') :
    primitivePairCovariance ιs U (transportGradeFamilies ιs ha A) (transportGradeFamilies ιs hb B) =
      primitivePairCovariance ιs U A B := by subst d'; subst e'; rfl

theorem catalogue_covariance_index (U : Ultrafilter ℕ) (ιn : ℕ → Type*)
    [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]
    (F : ℕ → PrimitiveFiniteForm U ιn) (m n : ℕ) (a : (F m).J) (b : (F n).J) :
    primitiveListCovariance ιn U (catalogueDegrees U ιn F) (catalogueFamilies U ιn F)
        (primitiveCatalogueIndex U ιn F ⟨m,a⟩) (primitiveCatalogueIndex U ιn F ⟨n,b⟩) =
      primitivePairCovariance ιn U ((F m).B a) ((F n).B b) := by
  let x := primitiveCatalogueIndex U ιn F ⟨m,a⟩
  let y := primitiveCatalogueIndex U ιn F ⟨n,b⟩
  change primitivePairCovariance ιn U (catalogueFamilies U ιn F x) (catalogueFamilies U ιn F y) = _
  exact (primitivePairCovariance_transport ιn U (catalogueFamilies U ιn F x) (catalogueFamilies U ιn F y)
    (catalogueDegrees_index U ιn F m a) (catalogueDegrees_index U ιn F n b)).symm.trans (by
      rw [catalogueFamilies_index U ιn F m a, catalogueFamilies_index U ιn F n b])

variable (α β γ : I → Type*)
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]

theorem rolePairCovariance_tendsto (U : Ultrafilter I)
    (M : ∀ i, Matrix (γ i) (α i) ℝ) (N : ∀ i, Matrix (γ i) (β i) ℝ)
    {C D : ℝ} (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C)
    (hD : 0 ≤ D) (hN : ∀ i, ‖N i‖ ≤ D)
    {d : ℕ} (a : GradeFamilies α d) (b : GradeFamilies β d) :
    Tendsto (fun i => (d.factorial : ℝ) *
      ((a.val i).val.ofLp ⬝ᵥ (wordTensor ((M i)ᵀ*N i) d *ᵥ (b.val i).val.ofLp)))
      (U : Filter I) (𝓝 (primitivePairCovariance γ U
        (roleTensorFamilies α γ M hC hM a) (roleTensorFamilies β γ N hD hN b))) := by
  let A := roleTensorFamilies α γ M hC hM a
  let B := roleTensorFamilies β γ N hD hN b
  have hi := (HilbertUltra.tendsto_inner_familyClass _ U A B).const_mul (d.factorial : ℝ)
  have he (i : I) : ⟪A.val i,B.val i⟫_ℝ =
    ((a.val i).val.ofLp ⬝ᵥ (wordTensor ((M i)ᵀ*N i) d *ᵥ (b.val i).val.ofLp)) :=
    roleTensorGrade_crossInner (M i) (N i) (a.val i) (b.val i)
  simp_rw [he] at hi
  unfold primitivePairCovariance
  rw [dite_eq_left rfl]
  exact hi

end Green17.SymmetricChaos
end

-- Green17/TernaryLimitRotation.lean
section
open Filter Matrix
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

noncomputable abbrev ternaryRoleGrade (d : ℕ) (i : ℕ) : Type _ :=
  ↥(symmetricGrade (ι := S i × Fin 2) d)

noncomputable def ternaryRotationFamily (d : ℕ) (i : ℕ) :
    ternaryRoleGrade S d i →L[ℝ] ternaryRoleGrade S d i :=
  roleTensorGradeOperator (ternarySiteRotation (S i)) d

theorem ternaryRotationFamily_bound (d i : ℕ) : ‖ternaryRotationFamily S d i‖ ≤ 1 := by
  have hm : ‖ternarySiteRotation (S i)‖ ≤ 1 :=
    roleMatrix_opNorm_le_one _ (ternarySiteRotation_isometry (S := S i))
  exact (roleTensorGradeOperator_bound (ternarySiteRotation (S i)) d).trans
    (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hm d)

theorem ternaryRotationFamily_pow_bound (d k i : ℕ) : ‖(ternaryRotationFamily S d i)^k‖ ≤ 1 := by
  cases k with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k =>
    refine (norm_pow_le' (ternaryRotationFamily S d i) (Nat.succ_pos k)).trans ?_
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg (ternaryRotationFamily S d i)) (ternaryRotationFamily_bound S d i) (k+1)

noncomputable def ternaryLimitRotation (U : Ultrafilter ℕ) (d : ℕ) :
    GradeLimit (fun i => S i × Fin 2) U d →L[ℝ] GradeLimit (fun i => S i × Fin 2) U d :=
  limitOperator (ternaryRoleGrade S d) (ternaryRoleGrade S d) U (ternaryRotationFamily S d) 1
    (ternaryRotationFamily_bound S d)

theorem ternaryLimitRotation_pow (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d k : ℕ) :
    (ternaryLimitRotation S U d)^k =
      limitOperator (ternaryRoleGrade S d) (ternaryRoleGrade S d) U
        (fun i => (ternaryRotationFamily S d i)^k) 1 (ternaryRotationFamily_pow_bound S d k) :=
  limitOperator_pow_of_bound _ U hU _ _ _ (fun _ => 1) (ternaryRotationFamily_pow_bound S d) k

theorem ternaryLimitRotation_six (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d : ℕ) :
    (ternaryLimitRotation S U d)^6 = 1 := by
  rw [ternaryLimitRotation_pow S U hU]
  exact limitOperator_identity _ U hU _ _ _ (fun i a => by
    change (((roleTensorGradeOperator (ternarySiteRotation (S i)) d)^6) a) = a
    rw [ternaryGradeRotation_six]
    rfl)

theorem ternaryLimitRotation_adjoint (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d : ℕ) :
    (ternaryLimitRotation S U d).adjoint = (ternaryLimitRotation S U d)^5 := by
  rw [ternaryLimitRotation_pow S U hU]
  exact limitOperator_adjoint_of_pointwise _ U _ _ _ _ _ _ (fun i => ternaryGradeRotation_adjoint (S := S i) d)

theorem ternaryLimitRotation_primitive (U : Ultrafilter ℕ) (d : ℕ)
    (a : GradeFamilies (fun i => S i × Fin 2) d)
    (ha : gradeClass _ U d a ∈ (HilbertUltra.decomposables (lowerGradeGenerators _ U d))ᗮ) :
    ternaryLimitRotation S U d (gradeClass _ U d a) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators _ U d))ᗮ := by
  unfold ternaryLimitRotation
  rw [limitOperator_familyClass]
  exact roleTensorFamilies_primitive _ _ U (fun i => ternarySiteRotation (S i))
    zero_le_one (fun i => roleMatrix_opNorm_le_one _ (ternarySiteRotation_isometry (S := S i)))
    zero_le_one (fun i => roleMatrix_transpose_opNorm_le_one _ (ternarySiteRotation_isometry (S := S i))) a ha

end Green17.PhaseHaar
end

-- Green17/AmbientGaussianRestriction.lean
section
open MeasureTheory Filter Matrix WithLp
namespace Green17.SymmetricChaos

variable {I : Type*} (S : I → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter I)
variable (D E : ℕ → ℕ)
variable (A : ∀ n, GradeFamilies S (D n)) (B : ∀ n, GradeFamilies S (E n))
variable (f : ℕ → ℕ)

 
theorem ambientMarginals_coordinateRelabel
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals S U E B ν)
    (hC : ∀ a b, primitiveListCovariance S U E B (f a) (f b) =
      primitiveListCovariance S U D A a b) :
    AmbientMarginals S U D A ((ν.map (coordinateRelabel f))) := by
  have H := gaussianCoordinateLaws_relabel ν (primitiveListCovariance S U E B)
    (primitiveCoordinateLaws S U E B ν hν) f
  have hK : (fun a b => primitiveListCovariance S U E B (f a) (f b)) =
      primitiveListCovariance S U D A := funext fun a => funext (hC a)
  rw [hK] at H
  intro J _ _ g
  exact H J g

theorem primitiveListCovariance_coordinateRelabel
    (hD : ∀ n, E (f n) = D n)
    (hA : ∀ n, transportGradeFamilies S (hD n) (B (f n)) = A n)
    (a b : ℕ) :
    primitiveListCovariance S U E B (f a) (f b) =
      primitiveListCovariance S U D A a b := by
  change primitivePairCovariance S U (B (f a)) (B (f b)) =
    primitivePairCovariance S U (A a) (A b)
  rw [← primitivePairCovariance_transport S U _ _ (hD a) (hD b),hA,hA]

end Green17.SymmetricChaos
end

-- Green17/DependentPrimitiveCatalogue.lean
section
open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
namespace Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (D : K → ℕ) (A : ∀ k, GradeFamilies S (D k))

noncomputable def dependentCatalogueDegrees (n : ℕ) : ℕ :=
  (Function.partialInv (Encodable.encode : K → ℕ) n).elim 1 D

noncomputable def dependentCatalogueLift (o : Option K) : GradeFamilies S (o.elim 1 D) :=
  match o with
  | none => 0
  | some k => A k

noncomputable def dependentCatalogueFamily (n : ℕ) :
    GradeFamilies S (dependentCatalogueDegrees D n) :=
  dependentCatalogueLift S D A (Function.partialInv (Encodable.encode : K → ℕ) n)

theorem dependentCatalogueDegrees_encode (k : K) :
    dependentCatalogueDegrees D (Encodable.encode k) = D k := by
  unfold dependentCatalogueDegrees
  rw [Function.partialInv_left Encodable.encode_injective]
  rfl

theorem dependentCatalogueFamily_encode (k : K) :
    transportGradeFamilies S (dependentCatalogueDegrees_encode D k)
      (dependentCatalogueFamily S D A (Encodable.encode k)) = A k := by
  have he (x y : Option K) (h : x=y) :
      transportGradeFamilies S (congrArg (fun o : Option K => o.elim 1 D) h)
        (dependentCatalogueLift S D A x) = dependentCatalogueLift S D A y := by subst y; rfl
  exact he _ _ (Function.partialInv_left Encodable.encode_injective k)

theorem dependentCatalogue_pos (hD : ∀ k, 0 < D k) (n : ℕ) :
    0 < dependentCatalogueDegrees D n := by
  unfold dependentCatalogueDegrees
  cases Function.partialInv (Encodable.encode : K → ℕ) n with
  | none => exact Nat.one_pos
  | some k => exact hD k

theorem dependentCatalogue_primitive
    (hA : ∀ k, gradeClass S U (D k) (A k) ∈ (HilbertUltra.decomposables (lowerGradeGenerators S U (D k)))ᗮ)
    (n : ℕ) :
    gradeClass S U (dependentCatalogueDegrees D n) (dependentCatalogueFamily S D A n) ∈
       (HilbertUltra.decomposables (lowerGradeGenerators S U (dependentCatalogueDegrees D n)))ᗮ := by
  unfold dependentCatalogueFamily dependentCatalogueDegrees
  cases Function.partialInv (Encodable.encode : K → ℕ) n with
  | none =>
    change HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := S i) 1) U 0 ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  | some k => exact hA k

theorem dependentCatalogue_covariance_encode (k l : K) :
    primitiveListCovariance S U (dependentCatalogueDegrees D) (dependentCatalogueFamily S D A)
        (Encodable.encode k) (Encodable.encode l) = primitivePairCovariance S U (A k) (A l) := by
  let Q := dependentCatalogueFamily S D A
  change primitivePairCovariance S U (Q (Encodable.encode k)) (Q (Encodable.encode l)) = _
  exact (primitivePairCovariance_transport S U (Q (Encodable.encode k)) (Q (Encodable.encode l))
      (dependentCatalogueDegrees_encode D k) (dependentCatalogueDegrees_encode D l)).symm.trans (by
        rw [dependentCatalogueFamily_encode S D A k,dependentCatalogueFamily_encode S D A l])

 
theorem exists_dependentCatalogue_model (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass S U (D k) (A k) ∈ (HilbertUltra.decomposables (lowerGradeGenerators S U (D k)))ᗮ) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ),
      Tendsto (countablePrimitiveProbability S (dependentCatalogueDegrees D)
        (dependentCatalogueFamily S D A)) (U : Filter ℕ) (nhds ν) ∧
      AmbientMarginals S U (dependentCatalogueDegrees D) (dependentCatalogueFamily S D A) ν :=
  exists_countable_primitive_model S U (dependentCatalogueDegrees D) (dependentCatalogue_pos D hD)
    (dependentCatalogueFamily S D A) (dependentCatalogue_primitive S U D A hA)

end Green17.SymmetricChaos
end

-- Green17/TernaryLimitCrossGram.lean
section
open Filter Matrix WithLp
open scoped Topology InnerProductSpace BigOperators Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra

def roleRotationPower (j l : Fin 3) : ℕ :=
  if j=l then 0 else if l=j+1 then 1 else 5

noncomputable def roleDamping (j l : Fin 3) (d : ℕ) : ℝ :=
  if j=l then 1 else (1/2)^d

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem ternaryRoleSite_wordGram_pow (j l : Fin 3) (d : ℕ) :
    wordTensor ((ternaryRoleSite A j)ᵀ * ternaryRoleSite A l) d =
      (roleDamping j l d) • wordTensor ((ternarySiteRotation A) ^ roleRotationPower j l) d := by
  rw [ternaryRoleSite_wordGram]
  by_cases h : j=l
  · simp [h,roleDamping,roleRotationPower,wordTensor_one]
  by_cases g : l=j+1
  · simp [h,g,roleDamping,roleRotationPower]
  · simp [h,g,roleDamping,roleRotationPower,wordTensor_transpose,ternarySiteRotation_transpose_pow]

theorem ternaryRoleSite_crossInner (j l : Fin 3) (d : ℕ)
    (a b : symmetricGrade (ι := A × Fin 2) d) :
    ⟪roleTensorGrade (ternaryRoleSite A j) a, roleTensorGrade (ternaryRoleSite A l) b⟫_ℝ =
      roleDamping j l d * ⟪a, (roleTensorGradeOperator (ternarySiteRotation A) d ^ roleRotationPower j l) b⟫_ℝ := by
  rw [roleTensorGrade_crossInner,ternaryRoleSite_wordGram_pow,
    Matrix.smul_mulVec,dotProduct_smul,← roleTensorGradeOperator_pow]
  congr 1
  change _ = inner ℝ a.val (toLp 2 (wordTensor ((ternarySiteRotation A)^roleRotationPower j l) d *ᵥ b.val.ofLp))
  simp only [PiLp.inner_apply,Real.inner_apply]
  rfl

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

noncomputable def ternaryRoleImage (j : Fin 3) {d : ℕ} (a : GradeFamilies (fun i => S i × Fin 2) d) :
    GradeFamilies (fun i => S i × ternaryPhaseSupport) d :=
  roleTensorFamilies (fun i => S i × Fin 2) (fun i => S i × ternaryPhaseSupport)
    (fun i => ternaryRoleSite (S i) j) zero_le_one
    (fun i => roleMatrix_opNorm_le_one _ (ternaryRoleSite_isometry (S := S i) j)) a

theorem ternaryLimitRole_crossInner (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (j l : Fin 3) (d : ℕ) (a b : GradeFamilies (fun i => S i × Fin 2) d) :
    ⟪gradeClass _ U d (ternaryRoleImage S j a),gradeClass _ U d (ternaryRoleImage S l b)⟫_ℝ =
      roleDamping j l d *
        ⟪gradeClass _ U d a, (ternaryLimitRotation S U d ^ roleRotationPower j l) (gradeClass _ U d b)⟫_ℝ := by
  let E := ternaryRoleGrade S d
  let k := roleRotationPower j l
  let T (i : ℕ) := (ternaryRotationFamily S d i)^k
  let L := limitOperator E E U T 1 (ternaryRotationFamily_pow_bound S d k)
  have hL : (ternaryLimitRotation S U d)^k = L := ternaryLimitRotation_pow S U hU d k
  rw [show (ternaryLimitRotation S U d)^roleRotationPower j l = L from hL]
  have h1 := HilbertUltra.tendsto_inner_familyClass _ U (ternaryRoleImage S j a) (ternaryRoleImage S l b)
  have h2 := HilbertUltra.tendsto_inner_limitOperator E E U T 1
    (ternaryRotationFamily_pow_bound S d k) b a
  have hf (i : ℕ) : ⟪(ternaryRoleImage S j a).val i,(ternaryRoleImage S l b).val i⟫_ℝ =
      roleDamping j l d * ⟪T i (b.val i),a.val i⟫_ℝ := by
    exact (ternaryRoleSite_crossInner j l d (a.val i) (b.val i)).trans
      (congrArg (roleDamping j l d * ·) (real_inner_comm (T i (b.val i)) (a.val i)))
  simp_rw [hf] at h1
  exact (tendsto_nhds_unique h1 (h2.const_mul _)).trans
    (congrArg (roleDamping j l d * ·) (real_inner_comm (gradeClass _ U d a) (L (gradeClass _ U d b))))

end Green17.PhaseHaar
end

-- Green17/EncodedCatalogueRestriction.lean
section
open Filter MeasureTheory
namespace Green17.SymmetricChaos

variable {J K : Type} [Encodable J] [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (U : Ultrafilter ℕ)
variable (D : J → ℕ) (E : K → ℕ)
variable (A : ∀ j, GradeFamilies S (D j)) (B : ∀ k, GradeFamilies S (E k))

noncomputable def encodedCatalogueSubset (f : J → K) (z : K) (n : ℕ) : ℕ :=
  Encodable.encode ((Function.partialInv (Encodable.encode : J → ℕ) n).elim z f)

theorem encodedCatalogueSubset_encode (f : J → K) (z : K) (j : J) :
    encodedCatalogueSubset f z (Encodable.encode j) = Encodable.encode (f j) := by
  unfold encodedCatalogueSubset
  rw [Function.partialInv_left Encodable.encode_injective]
  rfl

 
theorem ambientMarginals_encodedSubset (f : J → K) (z : K)
    (hd : ∀ j, E (f j) = D j)
    (hb : ∀ j, transportGradeFamilies S (hd j) (B (f j)) = A j)
    (hz : E z = 1) (hBz : transportGradeFamilies S hz (B z) = 0)
    (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : AmbientMarginals S U (dependentCatalogueDegrees E) (dependentCatalogueFamily S E B) ν) :
    AmbientMarginals S U (dependentCatalogueDegrees D) (dependentCatalogueFamily S D A)
      (ν.map (coordinateRelabel (encodedCatalogueSubset f z))) := by
  let q := encodedCatalogueSubset f z
  let label (p : Option J) : K := p.elim z f
  have hd' (p : Option J) : E (label p) = p.elim 1 D := by
    cases p with
    | none => exact hz
    | some j => exact hd j
  have hb' (p : Option J) :
      transportGradeFamilies S (hd' p) (B (label p)) = dependentCatalogueLift S D A p := by
    cases p with
    | none => exact hBz
    | some j => exact hb j
  have d' (n : ℕ) : dependentCatalogueDegrees E (q n) = dependentCatalogueDegrees D n :=
    (dependentCatalogueDegrees_encode E (label _)).trans (hd' _)
  have ht (n : ℕ) : transportGradeFamilies S (d' n) (dependentCatalogueFamily S E B (q n)) =
      dependentCatalogueFamily S D A n := by
    let p := Function.partialInv (Encodable.encode : J → ℕ) n
    let l := label p
    let α := dependentCatalogueDegrees_encode E l
    let β := hd' p
    have hs {d e w : ℕ} (h : d = e) (h' : e = w) (u : GradeFamilies S d) :
        transportGradeFamilies S (h.trans h') u =
        transportGradeFamilies S h' (transportGradeFamilies S h u) := by subst e w; rfl
    change transportGradeFamilies S (α.trans β) (dependentCatalogueFamily S E B (Encodable.encode l)) =
      dependentCatalogueLift S D A p
    rw [hs α β]
    rw [show transportGradeFamilies S α (dependentCatalogueFamily S E B (Encodable.encode l)) = B l from
      dependentCatalogueFamily_encode S E B l]
    exact hb' p
  apply ambientMarginals_coordinateRelabel S U _ _ _ _ q ν hν
  exact primitiveListCovariance_coordinateRelabel S U _ _ _ _ q d' ht

end Green17.SymmetricChaos
end

-- Green17/TernaryRolePrefixCovariance.lean
section
open Filter
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ) (v : ℕ → GradeLimit (fun i => S i × Fin 2) U d)

noncomputable abbrev ternaryRolePrefix (m : ℕ) :=
  sixOrbitPrefix (ternaryLimitRotation S U d) v m

include hU
theorem ternaryRolePrefix_crossCovariance_zero (m : ℕ) (j l : Fin 3)
    (a b : GradeFamilies (fun i => S i × Fin 2) d)
    (ha : gradeClass _ U d a ∈ ternaryRolePrefix S U d v m)
    (hb : gradeClass _ U d b ∈ (ternaryRolePrefix S U d v m)ᗮ) :
    primitivePairCovariance _ U (ternaryRoleImage S j a) (ternaryRoleImage S l b) = 0 ∧
    primitivePairCovariance _ U (ternaryRoleImage S j b) (ternaryRoleImage S l a) = 0 := by
  have h := sixOrbitPrefix_cross_zero
    (ternaryLimitRotation S U d) (ternaryLimitRotation_six S U hU d)
    (ternaryLimitRotation_adjoint S U hU d) v m (roleRotationPower j l) _ _ ha hb
  simp only [primitivePairCovariance,dite_eq_left rfl,primitiveCovarianceLimit]
  have eq1 : transportGradeFamilies (fun i => S i × ternaryPhaseSupport) (rfl : d=d)
      (ternaryRoleImage S l b) = ternaryRoleImage S l b := rfl
  have eq2 : transportGradeFamilies (fun i => S i × ternaryPhaseSupport) (rfl : d=d)
      (ternaryRoleImage S l a) = ternaryRoleImage S l a := rfl
  rw [eq1,eq2]
  change ((d.factorial : ℝ) *
    ⟪gradeClass _ U d (ternaryRoleImage S j a), gradeClass _ U d (ternaryRoleImage S l b)⟫_ℝ = 0) ∧
    ((d.factorial : ℝ) *
    ⟪gradeClass _ U d (ternaryRoleImage S j b), gradeClass _ U d (ternaryRoleImage S l a)⟫_ℝ = 0)
  rw [ternaryLimitRole_crossInner S U hU j l d a b,ternaryLimitRole_crossInner S U hU j l d b a,
    h.1,h.2]
  simp

end Green17.PhaseHaar
end

-- Green17/TernaryPrimitivePrefixSplit.lean
section
open Filter
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d : ℕ)

noncomputable abbrev rolePrimitiveSpace :=
  (HilbertUltra.decomposables (lowerGradeGenerators (fun i => S i × Fin 2) U d))ᗮ

include hU
theorem rolePrimitiveSpace_rotation (x : GradeLimit (fun i => S i × Fin 2) U d)
    (hx : x ∈ rolePrimitiveSpace S U d) :
    ternaryLimitRotation S U d x ∈ rolePrimitiveSpace S U d := by
  obtain ⟨a,rfl⟩ := HilbertUltra.familyClass_surjective (ternaryRoleGrade S d) U hU x
  exact ternaryLimitRotation_primitive S U d a hx

include hU
theorem rolePrimitiveSpace_rotation_pow (k : ℕ) (x : GradeLimit (fun i => S i × Fin 2) U d)
    (hx : x ∈ rolePrimitiveSpace S U d) :
    ((ternaryLimitRotation S U d)^k) x ∈ rolePrimitiveSpace S U d := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ']
    exact rolePrimitiveSpace_rotation S U hU d _ ih

theorem ternaryRolePrefix_le_primitive (v : ℕ → GradeLimit (fun i => S i × Fin 2) U d)
    (hv : ∀ n, v n ∈ rolePrimitiveSpace S U d) (m : ℕ) :
    ternaryRolePrefix S U d v m ≤ rolePrimitiveSpace S U d := by
  unfold ternaryRolePrefix sixOrbitPrefix
  apply Submodule.span_le.2
  rintro _ ⟨⟨i,k⟩,rfl⟩
  exact rolePrimitiveSpace_rotation_pow S U hU d k.val _ (hv i.val)

 
theorem exists_ternaryPrimitivePrefix_split (v : ℕ → GradeLimit (fun i => S i × Fin 2) U d)
    (hv : ∀ n, v n ∈ rolePrimitiveSpace S U d) (m : ℕ) (x : GradeLimit (fun i => S i × Fin 2) U d)
    (hx : x ∈ rolePrimitiveSpace S U d) :
    ∃ p ∈ ternaryRolePrefix S U d v m,
      ∃ t ∈ (ternaryRolePrefix S U d v m)ᗮ,
        p ∈ rolePrimitiveSpace S U d ∧ t ∈ rolePrimitiveSpace S U d ∧ x = p+t := by
  let P := ternaryRolePrefix S U d v m
  letI : FiniteDimensional ℝ P := sixOrbitPrefix_finite (ternaryLimitRotation S U d) v m
  obtain ⟨p,hp,t,ht,h⟩ := P.exists_add_mem_mem_orthogonal x
  have hp' := ternaryRolePrefix_le_primitive S U hU d v hv m hp
  refine ⟨p,hp,t,ht,hp',?_,h⟩
  have he : x-p=t := by rw [h]; abel
  rw [← he]
  exact Submodule.sub_mem _ hx hp'

end Green17.PhaseHaar
end

-- Green17/TernaryRoleSplitIndependence.lean
section
open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ)

theorem ternaryRoleImage_primitive (j : Fin 3)
    (A : GradeFamilies (fun i => S i × Fin 2) d)
    (h : gradeClass _ U d A ∈ rolePrimitiveSpace S U d) :
    gradeClass _ U d (ternaryRoleImage S j A) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators _ U d))ᗮ := by
  exact roleTensorFamilies_primitive _ _ U (fun i => ternaryRoleSite (S i) j)
    zero_le_one (fun i => roleMatrix_opNorm_le_one _ (ternaryRoleSite_isometry (S := S i) j))
    zero_le_one (fun i => roleMatrix_transpose_opNorm_le_one _ (ternaryRoleSite_isometry (S := S i) j)) A h

include hU in

 
theorem ternaryRoleSplit_joint_independence (hd : 0 < d)
    (v : ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ)
    (P T : ℕ → GradeFamilies (fun i => S i × Fin 2) d)
    (hP : ∀ n, gradeClass _ U d (P n) ∈ ternaryRolePrefix S U d v m)
    (hT : ∀ n, gradeClass _ U d (T n) ∈ (ternaryRolePrefix S U d v m)ᗮ)
    (pP : ∀ n, gradeClass _ U d (P n) ∈ rolePrimitiveSpace S U d)
    (pT : ∀ n, gradeClass _ U d (T n) ∈ rolePrimitiveSpace S U d) :
    ∃ (ν : ProbabilityMeasure (ℕ → ℝ))
      (B : ℕ → GradeFamilies (fun i => S i × ternaryPhaseSupport) d)
      (pf tf : (ℕ × Fin 3) → ℕ),
      AmbientMarginals (fun i => S i × ternaryPhaseSupport) U (fun _ => d) B ν ∧
      (∀ z, B (pf z) = ternaryRoleImage S z.2 (P z.1)) ∧
      (∀ z, B (tf z) = ternaryRoleImage S z.2 (T z.1)) ∧
      IndepFun (fun (x : ℕ → ℝ) z => x (pf z)) (fun (x : ℕ → ℝ) z => x (tf z))
        (ν : Measure (ℕ → ℝ)) := by
  classical
  let β (i : ℕ) := S i × ternaryPhaseSupport
  let K := (ℕ × Fin 3) ⊕ (ℕ × Fin 3)
  let code : K → ℕ := Encodable.encode
  let W : K → GradeFamilies β d :=
    Sum.elim (fun z => ternaryRoleImage S z.2 (P z.1))
      (fun z => ternaryRoleImage S z.2 (T z.1))
  let B (n : ℕ) : GradeFamilies β d := (Function.partialInv code n).elim 0 W
  let pf (z : ℕ × Fin 3) := code (.inl z)
  let tf (z : ℕ × Fin 3) := code (.inr z)
  have hcode (k : K) : B (code k) = W k := by
    unfold B
    rw [Function.partialInv_left (f := code) Encodable.encode_injective]
    rfl
  have hpf (z : ℕ × Fin 3) : B (pf z) = ternaryRoleImage S z.2 (P z.1) := hcode (.inl z)
  have htf (z : ℕ × Fin 3) : B (tf z) = ternaryRoleImage S z.2 (T z.1) := hcode (.inr z)
  have hB (n : ℕ) : gradeClass β U d (B n) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators β U d))ᗮ := by
    unfold B
    cases Function.partialInv code n with
    | none =>
      change HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := β i) d) U 0 ∈ _
      rw [map_zero]
      exact Submodule.zero_mem _
    | some k =>
      cases k with
      | inl z => exact ternaryRoleImage_primitive S U d z.2 (P z.1) (pP z.1)
      | inr z => exact ternaryRoleImage_primitive S U d z.2 (T z.1) (pT z.1)
  obtain ⟨ν,_,hν⟩ := exists_countable_primitive_model β U (fun _ : ℕ => d) (fun _ => hd) B hB
  refine ⟨ν,B,pf,tf,hν,hpf,htf,?_⟩
  let C := primitiveListCovariance β U (fun _ => d) B
  have hps (g : Bool → ℕ) : (Matrix.of (fun a b => C (g a) (g b))).PosSemidef :=
    primitive_covariance_posSemidef β U (fun _ : Bool => d) (B ∘ g)
  refine gaussianCoordinateLaws_indep_prefix_tail ν C
    (primitiveCoordinateLaws β U _ B ν hν) hps pf tf (fun p t => ?_)
  change primitivePairCovariance β U (B (pf p)) (B (tf t)) = 0
  rw [hpf,htf]
  exact (ternaryRolePrefix_crossCovariance_zero S U hU d v m p.2 t.2 (P p.1) (T t.1)
    (hP p.1) (hT t.1)).1

end Green17.PhaseHaar
end

-- Green17/TernaryMixedRoleModel.lean
section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (D : K → ℕ)
variable (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

noncomputable def ternaryMixedRoleFamily (p : K × Fin 3) :
    GradeFamilies (fun i => S i × ternaryPhaseSupport) (D p.1) :=
  ternaryRoleImage S p.2 (A p.1)

noncomputable abbrev ternaryMixedRoleDegree :=
  dependentCatalogueDegrees (D ∘ (Prod.fst : K × Fin 3 → K))

noncomputable abbrev ternaryMixedRoleCatalogue :=
  dependentCatalogueFamily (fun i => S i × ternaryPhaseSupport) (D ∘ Prod.fst)
    (ternaryMixedRoleFamily S D A)

def ternaryMixedRoleLabel (k : K) (j : Fin 3) : ℕ :=
  Encodable.encode (k,j)

noncomputable abbrev TernaryMixedRoleMarginals (ν : ProbabilityMeasure (ℕ → ℝ)) : Prop :=
  AmbientMarginals (fun i => S i × ternaryPhaseSupport) U
    (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A) ν

theorem exists_ternaryMixedRole_model (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ),
      Tendsto (countablePrimitiveProbability (fun i => S i × ternaryPhaseSupport)
        (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A)) (U : Filter ℕ) (𝓝 ν) ∧
      TernaryMixedRoleMarginals S U D A ν :=
  exists_dependentCatalogue_model _ U _ _
    (fun p : K × Fin 3 => hD p.1)
    (fun p => ternaryRoleImage_primitive S U (D p.1) p.2 (A p.1) (hA p.1))

theorem ternaryMixedRole_covariance_label (a b : K) (j l : Fin 3) :
    primitiveListCovariance (fun i => S i × ternaryPhaseSupport) U
      (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A)
      (ternaryMixedRoleLabel a j) (ternaryMixedRoleLabel b l) =
      primitivePairCovariance _ U (ternaryRoleImage S j (A a)) (ternaryRoleImage S l (A b)) :=
  dependentCatalogue_covariance_encode _ U _ (ternaryMixedRoleFamily S D A) (a,j) (b,l)

theorem ternaryMixedRole_covariance_unequalGrade (a b : K) (j l : Fin 3) (h : D b ≠ D a) :
    primitiveListCovariance (fun i => S i × ternaryPhaseSupport) U
      (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A)
      (ternaryMixedRoleLabel a j) (ternaryMixedRoleLabel b l) = 0 := by
  rw [ternaryMixedRole_covariance_label S U D A]
  simp only [primitivePairCovariance,dite_eq_right h]

end Green17.PhaseHaar
end
