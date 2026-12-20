import Mathlib.Data.Nat.Pairing
import Conjectures.BenGreen.BinaryStepCount.Pack041

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/AmbientWickCompletion.lean
section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

 
theorem ambient_wick_completion_controlled
    (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals ιs U D B ν)
    (X : ∀ i, (ιs i → ℝ) →₂[std (ιs i)] ℝ)
    (E : ℕ → AmbientWickExpression) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ n, ∀ᶠ i in (U : Filter I), dist ((E n).physical ιs D B i) (X i) ≤ ε n) :
    ∃ V : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ,
      (∃ v : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ),
        (∀ n, (v n : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] (E n).eval ιs U D B) ∧
        Tendsto v atTop (𝓝 V) ∧ ∀ n, dist (v n) V ≤ ε n) ∧
      ∀ t : ℝ, Tendsto (fun i => ∫ x, smoothPhase t (X i x) ∂std (ιs i))
        (U : Filter I) (𝓝 (∫ x, smoothPhase t (V x) ∂(ν : Measure (ℕ → ℝ)))) := by
  choose v hvae _ using fun n => AmbientWickExpression.exists_L2 ιs U D hD B hB ν hν (E n)
  have hdist (m n : ℕ) : dist (v m) (v n) ≤ ε m + ε n := by
    apply le_of_tendsto
      (AmbientWickExpression.dist_limit ιs U D hD B hB ν hν (E m) (E n)
        (v m) (v n) (hvae m) (hvae n))
    filter_upwards [hclose m,hclose n] with i hm hn
    refine (dist_triangle _ (X i) _).trans ?_
    rw [dist_comm (X i)]
    exact add_le_add hm hn
  have hc : CauchySeq v := by
    apply Metric.cauchySeq_iff.2
    intro η hη
    refine (eventually_atTop.1 (hε.eventually (gt_mem_nhds (half_pos hη)))).imp ?_
    intro N hN m hm n hn
    exact (hdist m n).trans_lt (by linarith [hN m hm,hN n hn])
  obtain ⟨V,hV⟩ := cauchySeq_tendsto_of_complete hc
  have hdistV (n : ℕ) : dist (v n) V ≤ ε n := by
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := v n)).dist hV)
      (show Tendsto (fun m => ε n + ε m) atTop (𝓝 (ε n)) from by
        simpa using (tendsto_const_nhds (x := ε n)).add hε)
    exact .of_forall fun m => hdist n m
  refine ⟨V, ⟨v,hvae,hV,hdistV⟩, fun t => ?_⟩
  let A (i : I) := ∫ x, smoothPhase t (X i x) ∂std (ιs i)
  let P (n : ℕ) (i : I) := ∫ x, smoothPhase t ((E n).physical ιs D B i x) ∂std (ιs i)
  let Q (a : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ) :=
    ∫ x, smoothPhase t (a x) ∂(ν : Measure (ℕ → ℝ))
  change Tendsto A (U : Filter I) (𝓝 (Q V))
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hεt : Tendsto (fun n => ‖t‖ * ε n) atTop (𝓝 0) := by
    simpa using hε.const_mul ‖t‖
  obtain ⟨n,hn⟩ := (hεt.eventually (gt_mem_nhds (show 0 < η / 3 by positivity))).exists
  have hP : Tendsto (P n) (U : Filter I) (𝓝 (Q (v n))) :=
    AmbientWickExpression.phase_tendsto ιs U D hD B hB ν hν (E n) (v n) (hvae n) t
  filter_upwards [hclose n, Metric.tendsto_nhds.1 hP (η/3) (by positivity)] with i hi hj
  letI : IsProbabilityMeasure (std (ιs i)) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
  have hAP : dist (A i) (P n i) ≤ ‖t‖ * ε n := by
    rw [dist_comm (A i), dist_eq_norm]
    exact (norm_integral_smoothPhase_sub_le t ((E n).physical ιs D B i) (X i)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hi) (norm_nonneg _))
  have hQ : dist (Q (v n)) (Q V) ≤ ‖t‖ * ε n := by
    rw [dist_eq_norm]
    exact (norm_integral_smoothPhase_sub_le t (v n) V).trans
      (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hdistV n) (norm_nonneg _))
  apply (dist_triangle _ (P n i) _).trans_lt
  have hh := dist_triangle (P n i) (Q (v n)) (Q V)
  linarith

theorem ambient_wick_completion
    (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals ιs U D B ν)
    (X : ∀ i, (ιs i → ℝ) →₂[std (ιs i)] ℝ)
    (E : ℕ → AmbientWickExpression) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ n, ∀ᶠ i in (U : Filter I), dist ((E n).physical ιs D B i) (X i) ≤ ε n) :
    ∃ V : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ,
      ∀ t : ℝ, Tendsto (fun i => ∫ x, smoothPhase t (X i x) ∂std (ιs i))
        (U : Filter I) (𝓝 (∫ x, smoothPhase t (V x) ∂(ν : Measure (ℕ → ℝ)))) := by
  obtain ⟨V,_,hV⟩ := ambient_wick_completion_controlled ιs U D hD B hB ν hν X E ε hε hclose
  exact ⟨V,hV⟩

end Green17.SymmetricChaos
end

-- Green17/AmbientWickExpressionLinear.lean
section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

def AmbientWickExpression.zero : AmbientWickExpression where
  J := Fin 0
  idx := Fin.elim0
  terms := []

theorem AmbientWickExpression.zero_physical (D : ℕ → ℕ)
    (B : ∀ j, GradeFamilies ιs (D j)) (i : I) :
    AmbientWickExpression.zero.physical ιs D B i = 0 := by
  unfold AmbientWickExpression.physical AmbientWickExpression.zero
  rfl

theorem AmbientWickExpression.zero_eval (U : Ultrafilter I) (D : ℕ → ℕ)
    (B : ∀ j, GradeFamilies ιs (D j)) (x : ℕ → ℝ) :
    AmbientWickExpression.zero.eval ιs U D B x = 0 := by
  unfold AmbientWickExpression.eval AmbientWickExpression.zero
  rfl

def AmbientWickExpression.add (A B : AmbientWickExpression) : AmbientWickExpression where
  J := A.J ⊕ B.J
  idx := Sum.elim A.idx B.idx
  terms := wickTermsMap Sum.inl A.terms ++ wickTermsMap Sum.inr B.terms

noncomputable def AmbientWickExpression.scale (c : ℝ) (A : AmbientWickExpression) : AmbientWickExpression :=
  { A with terms := A.terms.map fun (a,L) => (c*a,L) }

theorem AmbientWickExpression.add_physical (D : ℕ → ℕ)
    (B : ∀ j, GradeFamilies ιs (D j)) (i : I) (A C : AmbientWickExpression) :
    (A.add C).physical ιs D B i = A.physical ιs D B i + C.physical ιs D B i := by
  unfold AmbientWickExpression.physical AmbientWickExpression.add
  rw [canonicalWickLinear_append,canonicalWickLinear_map,canonicalWickLinear_map]
  rfl

theorem AmbientWickExpression.add_eval (U : Ultrafilter I) (D : ℕ → ℕ)
    (B : ∀ j, GradeFamilies ιs (D j)) (x : ℕ → ℝ) (A C : AmbientWickExpression) :
    (A.add C).eval ιs U D B x = A.eval ιs U D B x + C.eval ιs U D B x := by
  unfold AmbientWickExpression.eval AmbientWickExpression.add
  rw [wickLinearEval_append,wickLinearEval_map,wickLinearEval_map]
  rfl

theorem wickLinearEval_scale_terms {J : Type*} (K : J → J → ℝ) (z : J → ℝ)
    (c : ℝ) (T : WickLinearCombination J) :
    wickLinearEval K z (T.map fun (a,L) => (c*a,L)) = c * wickLinearEval K z T := by
  induction T with
  | nil => simp [wickLinearEval]
  | cons t T ih =>
    obtain ⟨a,L⟩ := t
    change (c*a) * covarianceWick K z L + wickLinearEval K z (T.map fun (a,L) => (c*a,L)) =
      c * (a * covarianceWick K z L + wickLinearEval K z T)
    rw [ih]
    ring

theorem AmbientWickExpression.scale_physical (D : ℕ → ℕ)
    (B : ∀ j, GradeFamilies ιs (D j)) (i : I) (c : ℝ) (A : AmbientWickExpression) :
    (A.scale c).physical ιs D B i = c • A.physical ιs D B i :=
  canonicalWickLinear_smul_terms ιs (D ∘ A.idx) _ i c A.terms

theorem AmbientWickExpression.scale_eval (U : Ultrafilter I) (D : ℕ → ℕ)
    (B : ∀ j, GradeFamilies ιs (D j)) (x : ℕ → ℝ) (c : ℝ) (A : AmbientWickExpression) :
    (A.scale c).eval ιs U D B x = c * A.eval ιs U D B x :=
  wickLinearEval_scale_terms _ _ c A.terms

end Green17.SymmetricChaos
end

-- Green17/PrimitiveCatalogue.lean
section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace Green17.SymmetricChaos

variable (U : Ultrafilter ℕ)
variable (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]
variable (F : ℕ → PrimitiveFiniteForm U ιn)

noncomputable def primitiveCatalogueIndex (x : Σ n, (F n).J) : ℕ :=
  Nat.pair x.1 ((Fintype.equivFin (F x.1).J) x.2).val

theorem primitiveCatalogueIndex_injective : Function.Injective (primitiveCatalogueIndex U ιn F) := by
  rintro ⟨a,j⟩ ⟨b,k⟩ h
  have hp := congrArg Nat.unpair h
  simp only [primitiveCatalogueIndex,Nat.unpair_pair] at hp
  have hab := congrArg Prod.fst hp
  dsimp at hab
  subst b
  have hjk : j = k :=
    (Fintype.equivFin (F a).J).injective (Fin.ext (congrArg Prod.snd hp))
  subst k
  rfl

noncomputable def primitiveCatalogueDegree (o : Option (Σ n, (F n).J)) : ℕ :=
  match o with
  | none => 1
  | some x => (F x.1).D x.2

noncomputable def primitiveCatalogueFamily :
    (o : Option (Σ n, (F n).J)) → GradeFamilies ιn (primitiveCatalogueDegree U ιn F o)
  | none => 0
  | some x => (F x.1).B x.2

theorem primitiveCatalogueDegree_pos (o : Option (Σ n, (F n).J)) :
    0 < primitiveCatalogueDegree U ιn F o := by
  cases o with
  | none => exact Nat.one_pos
  | some x => exact (F x.1).pos x.2

theorem primitiveCatalogueFamily_primitive (o : Option (Σ n, (F n).J)) :
    gradeClass ιn U (primitiveCatalogueDegree U ιn F o) (primitiveCatalogueFamily U ιn F o) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιn U (primitiveCatalogueDegree U ιn F o)))ᗮ := by
  cases o with
  | none =>
    change HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) 1) U 0 ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιn U 1))ᗮ
    rw [map_zero]
    exact Submodule.zero_mem _
  | some x => exact (F x.1).primitive x.2

theorem canonicalWickLinear_grade_congr {J : Type*} (D E : J → ℕ)
    (A : ∀ j, GradeFamilies ιn (D j)) (B : ∀ j, GradeFamilies ιn (E j))
    (h : ∀ j, D j = E j)
    (hB : ∀ j, transportGradeFamilies ιn (h j) (A j) = B j)
    (i : ℕ) (T : WickLinearCombination J) :
    canonicalWickLinear ιn D A i T = canonicalWickLinear ιn E B i T := by
  have he : D = E := funext h
  subst E
  have hf : A = B := funext hB
  rw [hf]

 
theorem exists_primitiveCatalogue :
    ∃ (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιn (D j)) (E : ℕ → AmbientWickExpression),
      (∀ j, 0 < D j) ∧
      (∀ j, gradeClass ιn U (D j) (B j) ∈
        (HilbertUltra.decomposables (lowerGradeGenerators ιn U (D j)))ᗮ) ∧
      ∀ n i, (E n).physical ιn D B i = (F n).physical U ιn i := by
  let c := primitiveCatalogueIndex U ιn F
  let inv := Function.partialInv c
  let D (j : ℕ) := primitiveCatalogueDegree U ιn F (inv j)
  let B (j : ℕ) : GradeFamilies ιn (D j) := primitiveCatalogueFamily U ιn F (inv j)
  let E (n : ℕ) : AmbientWickExpression := {
    J := (F n).J
    idx := fun j => c ⟨n,j⟩
    terms := (F n).terms }
  refine ⟨D,B,E,fun j => primitiveCatalogueDegree_pos U ιn F _, fun j =>
    primitiveCatalogueFamily_primitive U ιn F _, fun n i => ?_⟩
  let f (j : (F n).J) := c ⟨n,j⟩
  unfold AmbientWickExpression.physical
  change canonicalWickLinear ιn (D ∘ f) (fun j => B (f j)) i (F n).terms = _
  have he (j : (F n).J) : inv (f j) = some ⟨n,j⟩ :=
    Function.partialInv_left (primitiveCatalogueIndex_injective U ιn F) ⟨n,j⟩
  have hd (j : (F n).J) : (D ∘ f) j = (F n).D j :=
    congrArg (primitiveCatalogueDegree U ιn F) (he j)
  refine canonicalWickLinear_grade_congr ιn _ _ _ _ hd (fun j => ?_) i _
  change transportGradeFamilies ιn (congrArg (primitiveCatalogueDegree U ιn F) (he j))
    (primitiveCatalogueFamily U ιn F (inv (f j))) = primitiveCatalogueFamily U ιn F (some ⟨n,j⟩)
  have hg (x y : Option (Σ n, (F n).J)) (h : x = y) :
      transportGradeFamilies ιn (congrArg (primitiveCatalogueDegree U ιn F) h)
        (primitiveCatalogueFamily U ιn F x) = primitiveCatalogueFamily U ιn F y := by
    subst y
    rfl
  exact hg _ _ (he j)

end Green17.SymmetricChaos
end

-- Green17/PrimitiveFiniteApproximation.lean
section
open Filter WithLp MeasureTheory
open scoped Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ)
variable (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

noncomputable def gradeChaos (d : ℕ) (i : ℕ) :
    symmetricGrade (ι := ιn i) d →ₗ[ℝ] ((ιn i → ℝ) →₂[std (ιn i)] ℝ) where
  toFun A := chaosL2 A.val.ofLp
  map_add' A B := chaosL2_add_arrays A.val.ofLp B.val.ofLp
  map_smul' c A := chaosL2_smul_array c A.val.ofLp

theorem gradeChaos_dist_le (d : ℕ) (i : ℕ)
    (A B : symmetricGrade (ι := ιn i) d) :
    dist (gradeChaos ιn d i A) (gradeChaos ιn d i B) ≤
      Real.sqrt (d.factorial : ℝ) * dist A B := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  change ‖chaosL2 (A-B).val.ofLp‖ ≤ _
  refine (norm_chaosL2_le _).trans_eq ?_
  rw [wordNorm_eq_toLp_norm]
  rfl

theorem primitive_tree_span_represented (d : ℕ) (x : GradeLimit ιn U d)
    (h : x ∈ primitiveTreeSpan U ιn d) :
    ∃ (A : GradeFamilies ιn d) (F : PrimitiveFiniteForm U ιn),
      gradeClass ιn U d A = x ∧ ∀ i, F.physical U ιn i = gradeChaos ιn d i (A.val i) := by
  let CL := HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) d) U
  unfold primitiveTreeSpan at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T,rfl⟩ := hx
    exact ⟨T.family U ιn,(T.layout U ιn).asForm U ιn,rfl,PrimitiveTopTree.asForm_physical U ιn T⟩
  | zero =>
    refine ⟨0,PrimitiveFiniteForm.zero U ιn,map_zero CL,fun i => ?_⟩
    rw [PrimitiveFiniteForm.zero_physical]
    exact (map_zero (gradeChaos ιn d i)).symm
  | add x y _ _ hx hy =>
    obtain ⟨A,F,hA,hF⟩ := hx
    obtain ⟨B,G,hB,hG⟩ := hy
    refine ⟨A+B,F.add U ιn G,?_,fun i => ?_⟩
    · exact (map_add CL A B).trans (congrArg₂ (·+·) hA hB)
    · rw [PrimitiveFiniteForm.add_physical,hF,hG]
      exact (map_add (gradeChaos ιn d i) (A.val i) (B.val i)).symm
  | smul c x _ hx =>
    obtain ⟨A,F,hA,hF⟩ := hx
    refine ⟨c • A,F.smul U ιn c,?_,fun i => ?_⟩
    · exact (map_smul CL c A).trans (congrArg (c • ·) hA)
    · rw [PrimitiveFiniteForm.smul_physical,hF]
      exact (map_smul (gradeChaos ιn d i) c (A.val i)).symm

 
theorem exists_primitiveForm_approx_grade (hU : (U : Filter ℕ) ≤ atTop)
    (d : ℕ) (hd : 0 < d) (A : GradeFamilies ιn d) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : PrimitiveFiniteForm U ιn, ∀ᶠ i in (U : Filter ℕ),
      dist (F.physical U ιn i) (gradeChaos ιn d i (A.val i)) ≤ ε := by
  have hK : 0 < Real.sqrt (d.factorial : ℝ) := Real.sqrt_pos.2 (by positivity)
  let δ := ε / Real.sqrt (d.factorial : ℝ)
  have hδ : 0 < δ := div_pos hε hK
  have hD := primitiveTreeSpan_dense U hU ιn d hd (gradeClass ιn U d A)
  change gradeClass ιn U d A ∈ ((primitiveTreeSpan U ιn d).topologicalClosure :
    Set (GradeLimit ιn U d)) at hD
  rw [Submodule.topologicalClosure_coe] at hD
  obtain ⟨x,hx,hnear⟩ := Metric.mem_closure_iff.1 hD δ hδ
  obtain ⟨B,F,hB,hF⟩ := primitive_tree_span_represented U ιn d x hx
  refine ⟨F,?_⟩
  have hlim := HilbertUltra.tendsto_dist_familyClass
    (fun i => symmetricGrade (ι := ιn i) d) U A B
  have hnear' : dist (gradeClass ιn U d A) (gradeClass ιn U d B) < δ := by rwa [hB]
  filter_upwards [hlim.eventually (gt_mem_nhds hnear')] with i hi
  rw [hF,dist_comm (gradeChaos ιn d i (B.val i))]
  refine (gradeChaos_dist_le ιn d i (A.val i) (B.val i)).trans ?_
  have hq : Real.sqrt (d.factorial : ℝ) * δ = ε := by
    dsimp [δ]
    field_simp
  exact (mul_le_mul_of_nonneg_left hi.le hK.le).trans_eq hq

end Green17.SymmetricChaos
end

-- Green17/PrimitiveCatalogueLabels.lean
section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace Green17.SymmetricChaos

variable (U : Ultrafilter ℕ) (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]
variable (F : ℕ → PrimitiveFiniteForm U ιn)

noncomputable def catalogueDegrees (k : ℕ) : ℕ :=
  primitiveCatalogueDegree U ιn F (Function.partialInv (primitiveCatalogueIndex U ιn F) k)

noncomputable def catalogueFamilies (k : ℕ) : GradeFamilies ιn (catalogueDegrees U ιn F k) :=
  primitiveCatalogueFamily U ιn F (Function.partialInv (primitiveCatalogueIndex U ιn F) k)

noncomputable def catalogueExpression (n : ℕ) : AmbientWickExpression where
  J := (F n).J
  idx := fun j => primitiveCatalogueIndex U ιn F ⟨n,j⟩
  terms := (F n).terms

theorem catalogueDegrees_pos (k : ℕ) : 0 < catalogueDegrees U ιn F k :=
  primitiveCatalogueDegree_pos U ιn F _

theorem catalogueFamilies_primitive (k : ℕ) :
    gradeClass ιn U _ (catalogueFamilies U ιn F k) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιn U (catalogueDegrees U ιn F k)))ᗮ :=
  primitiveCatalogueFamily_primitive U ιn F _

theorem catalogueDegrees_index (n : ℕ) (j : (F n).J) :
    catalogueDegrees U ιn F (primitiveCatalogueIndex U ιn F ⟨n,j⟩) = (F n).D j :=
  congrArg (primitiveCatalogueDegree U ιn F)
    (Function.partialInv_left (primitiveCatalogueIndex_injective U ιn F) ⟨n,j⟩)

theorem catalogueFamilies_index (n : ℕ) (j : (F n).J) :
    transportGradeFamilies ιn (catalogueDegrees_index U ιn F n j)
      (catalogueFamilies U ιn F (primitiveCatalogueIndex U ιn F ⟨n,j⟩)) = (F n).B j := by
  have hg (x y : Option (Σ n, (F n).J)) (h : x = y) :
      transportGradeFamilies ιn (congrArg (primitiveCatalogueDegree U ιn F) h)
        (primitiveCatalogueFamily U ιn F x) = primitiveCatalogueFamily U ιn F y := by subst y; rfl
  exact hg _ _ (Function.partialInv_left (primitiveCatalogueIndex_injective U ιn F) ⟨n,j⟩)

theorem catalogueExpression_physical (n i : ℕ) :
    (catalogueExpression U ιn F n).physical ιn (catalogueDegrees U ιn F) (catalogueFamilies U ιn F) i =
      (F n).physical U ιn i :=
  canonicalWickLinear_grade_congr ιn _ _ _ _ (catalogueDegrees_index U ιn F n)
    (catalogueFamilies_index U ιn F n) i _

end Green17.SymmetricChaos
end

-- Green17/PrimitiveGradeZero.lean
section
open Filter MeasureTheory WithLp
open scoped Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ) (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

noncomputable def PrimitiveFiniteForm.const (c : ℝ) : PrimitiveFiniteForm U ιn :=
  { PrimitiveFiniteForm.zero U ιn with terms := [(c,[])] }

theorem PrimitiveFiniteForm.const_physical (c : ℝ) (i : ℕ) :
    ((PrimitiveFiniteForm.const U ιn c).physical U ιn i : (ιn i → ℝ) → ℝ)
      =ᵐ[std (ιn i)] fun _ => c := by
  let W := canonicalListWickL2 (fun j : Fin 0 => Fin.elim0 j)
    (fun j : Fin 0 => (Fin.elim0 j : (Fin (Fin.elim0 j : ℕ) → ιn i) → ℝ)) []
  have hW : (W : (ιn i → ℝ) → ℝ) =ᵐ[std (ιn i)] fun _ => 1 :=
    canonicalListWick_nil_ae _ _ _
  have he : (PrimitiveFiniteForm.const U ιn c).physical U ιn i = c • W := by
    unfold PrimitiveFiniteForm.physical PrimitiveFiniteForm.const
    rw [canonicalWickLinear]
    simp only [canonicalWickLinear,add_zero]
    congr 2
    funext j
    exact Fin.elim0 j
  rw [he]
  filter_upwards [Lp.coeFn_smul c W,hW] with x hx h1
  rw [hx]
  change c * W x = c
  rw [h1,mul_one]

theorem gradeZero_norm_eq (i : ℕ) (A : symmetricGrade (ι := ιn i) 0) :
    ‖A‖ = ‖A.val.ofLp (fun j => Fin.elim0 j)‖ := by
  change ‖A.val‖ = _
  rw [← show toLp 2 A.val.ofLp = A.val from rfl, ← wordNorm_eq_toLp_norm]
  unfold wordNorm
  simp only [Fintype.sum_unique]
  rw [Real.sqrt_sq_eq_abs,Real.norm_eq_abs]
  congr 1

theorem exists_primitiveForm_approx_gradeZero (A : GradeFamilies ιn 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : PrimitiveFiniteForm U ιn, ∀ᶠ i in (U : Filter ℕ),
      dist (F.physical U ιn i) (gradeChaos ιn 0 i (A.val i)) ≤ ε := by
  let y (i : ℕ) := (A.val i).val.ofLp (fun j => Fin.elim0 j)
  obtain ⟨R,hR⟩ := A.property
  have hbound : ∃ R : ℝ, ∀ᶠ i in (U : Filter ℕ), ‖y i‖ ≤ R :=
    ⟨R,Eventually.of_forall fun i => (gradeZero_norm_eq ιn i (A.val i)).symm.le.trans (hR i)⟩
  obtain ⟨c,hc⟩ := HilbertUltra.exists_bounded_real_ultralimit U y hbound
  refine ⟨PrimitiveFiniteForm.const U ιn c,?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hc ε hε] with i hi
  let B : symmetricGrade (ι := ιn i) 0 := ⟨toLp 2 (fun _ => c),fun _ _ => rfl⟩
  have hb : (PrimitiveFiniteForm.const U ιn c).physical U ιn i = gradeChaos ιn 0 i B := by
    apply Lp.ext
    exact (PrimitiveFiniteForm.const_physical U ιn c i).trans (chaosL2_zero_const c).symm
  rw [hb]
  refine (gradeChaos_dist_le ιn 0 i B (A.val i)).trans ?_
  rw [Nat.factorial_zero,Nat.cast_one,Real.sqrt_one,one_mul,dist_eq_norm,gradeZero_norm_eq]
  change ‖c - y i‖ ≤ ε
  have := hi.le
  rw [dist_comm,dist_eq_norm] at this
  exact this

end Green17.SymmetricChaos
end

-- Green17/PrimitiveGradedApproximation.lean
section
open Filter MeasureTheory WithLp ProbabilityTheory
open scoped Topology BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ) (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

abbrev PrimitiveApproximable (X : ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : PrimitiveFiniteForm U ιn,
    ∀ᶠ i in (U : Filter ℕ), dist (F.physical U ιn i) (X i) ≤ ε

theorem PrimitiveApproximable.add {X Y : ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ}
    (hX : PrimitiveApproximable U ιn X) (hY : PrimitiveApproximable U ιn Y) :
    PrimitiveApproximable U ιn (fun i => X i + Y i) := by
  intro ε hε
  obtain ⟨F,hF⟩ := hX (ε/2) (half_pos hε)
  obtain ⟨G,hG⟩ := hY (ε/2) (half_pos hε)
  refine ⟨F.add U ιn G,?_⟩
  filter_upwards [hF,hG] with i hi hj
  rw [PrimitiveFiniteForm.add_physical]
  have hh := (dist_add_add_le (F.physical U ιn i) (G.physical U ιn i) (X i) (Y i))
  exact hh.trans (by linarith)

theorem PrimitiveApproximable.finsetSum {K : Type*} (s : Finset K)
    (X : K → ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ)
    (hX : ∀ k ∈ s, PrimitiveApproximable U ιn (X k)) :
    PrimitiveApproximable U ιn (fun i => ∑ k ∈ s, X k i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    exact ⟨PrimitiveFiniteForm.zero U ιn,Eventually.of_forall fun i => by
      simp only [Finset.sum_empty,PrimitiveFiniteForm.zero_physical,dist_self]
      exact he.le⟩
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact PrimitiveApproximable.add U ιn (hX k (Finset.mem_insert_self _ _))
      (ih (fun j hj => hX j (Finset.mem_insert_of_mem hj)))

theorem primitiveApproximable_of_uniformlyGraded (hU : (U : Filter ℕ) ≤ atTop)
    (X : ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ)
    (hX : UniformlyGraded ιn X) (R : ℝ) (hR : ∀ i, ‖X i‖ ≤ R) :
    PrimitiveApproximable U ιn X := by
  obtain ⟨D,A,hS,ha⟩ := hX
  have he (i : ℕ) : X i = ∑ k : Fin D, chaosL2 (A i k) := (ha i).symm
  rw [funext he]
  apply PrimitiveApproximable.finsetSum U ιn Finset.univ
  intro k _
  let B : GradeFamilies ιn k.val := ⟨fun i => ⟨toLp 2 (A i k),hS i k⟩,
    ⟨R,fun i => by
      change ‖toLp 2 (A i k)‖ ≤ R
      rw [← wordNorm_eq_toLp_norm]
      exact (wordNorm_le_norm_chaosL2 (hS i k)).trans
        ((norm_graded_term_le (A i) k).trans (by rw [ha i]; exact hR i))⟩⟩
  intro ε hε
  by_cases hk : k.val = 0
  ·
    let hB : GradeFamilies ιn 0 := hk ▸ B
    obtain ⟨F,hF⟩ := exists_primitiveForm_approx_gradeZero U ιn hB ε hε
    refine ⟨F,?_⟩
    filter_upwards [hF] with i hi
    have heq (d : ℕ) (h : d = 0) (C : GradeFamilies ιn d) :
        gradeChaos ιn 0 i ((h ▸ C : GradeFamilies ιn 0).val i) =
          gradeChaos ιn d i (C.val i) := by subst d; rfl
    change dist (F.physical U ιn i) (gradeChaos ιn 0 i ((hk ▸ B : GradeFamilies ιn 0).val i)) ≤ ε at hi
    rw [heq _ hk B] at hi
    exact hi
  ·
    exact exists_primitiveForm_approx_grade U ιn hU k.val (by omega) B ε hε

 
theorem bounded_graded_family_phase_model (hU : (U : Filter ℕ) ≤ atTop)
    (X : ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ)
    (hX : UniformlyGraded ιn X) (R : ℝ) (hR : ∀ i, ‖X i‖ ≤ R) :
    ∃ (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιn (D j))
      (ν : ProbabilityMeasure (ℕ → ℝ)) (V : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ),
      AmbientMarginals ιn U D B ν ∧
      ∀ t : ℝ, Tendsto (fun i => ∫ x, smoothPhase t (X i x) ∂std (ιn i))
        (U : Filter ℕ) (𝓝 (∫ x, smoothPhase t (V x) ∂(ν : Measure (ℕ → ℝ)))) := by
  let ε (n : ℕ) := (1:ℝ) / (n+1)
  have hpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hz : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hA := primitiveApproximable_of_uniformlyGraded U ιn hU X hX R hR
  choose F hF using fun n => hA (ε n) (hpos n)
  obtain ⟨D,B,E,hD,hB,hE⟩ := exists_primitiveCatalogue U ιn F
  obtain ⟨ν,_,hν⟩ := exists_countable_primitive_model ιn U D hD B hB
  have hclose (n : ℕ) : ∀ᶠ i in (U : Filter ℕ), dist ((E n).physical ιn D B i) (X i) ≤ ε n := by
    simpa only [hE] using hF n
  obtain ⟨V,hV⟩ := ambient_wick_completion ιn U D hD B hB ν hν X E ε hz hclose
  exact ⟨D,B,ν,V,hν,hV⟩

end Green17.SymmetricChaos
end

-- Green17/JointPrimitiveModel.lean
section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ) (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]
variable (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιn (D j))
variable (ν : ProbabilityMeasure (ℕ → ℝ))

theorem ambient_expression_realize_sum
    (s : Finset ℕ) (c : ℕ → ℝ) (E : ℕ → AmbientWickExpression)
    (v : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))
    (hv : ∀ j, (v j : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] (E j).eval ιn U D B) :
    ∃ F : AmbientWickExpression,
      (∀ i, F.physical ιn D B i = ∑ j ∈ s, c j • (E j).physical ιn D B i) ∧
      ((∑ j ∈ s, c j • v j : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ) : (ℕ → ℝ) → ℝ)
        =ᵐ[(ν : Measure (ℕ → ℝ))] F.eval ιn U D B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.zero,fun i => by simp [AmbientWickExpression.zero_physical],?_⟩
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (ν : Measure (ℕ → ℝ))] with x hx
    rw [AmbientWickExpression.zero_eval]
    exact hx
  | @insert j s hj ih =>
    obtain ⟨F,hp,hf⟩ := ih
    let a := (E j).scale (c j)
    refine ⟨a.add F,fun i => by
      rw [AmbientWickExpression.add_physical,AmbientWickExpression.scale_physical,hp,Finset.sum_insert hj],?_⟩
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (c j • v j) (∑ k ∈ s,c k • v k),
      Lp.coeFn_smul (c j) (v j),hv j,hf] with x h1 h2 h3 h4
    rw [h1]
    change (c j • v j) x + (∑ k ∈ s,c k • v k) x = (a.add F).eval ιn U D B x
    rw [h2]
    change c j * v j x + (∑ k ∈ s,c k • v k) x = (a.add F).eval ιn U D B x
    rw [h3,h4,AmbientWickExpression.add_eval,AmbientWickExpression.scale_eval]

 
theorem countable_graded_joint_phase_model (hU : (U : Filter ℕ) ≤ atTop)
    (X : ℕ → ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ)
    (hX : ∀ r, UniformlyGraded ιn (X r)) (R : ℕ → ℝ) (hR : ∀ r i, ‖X r i‖ ≤ R r) :
    ∃ (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιn (D j))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (V : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      AmbientMarginals ιn U D B ν ∧
      ∀ (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t ((∑ r ∈ s, c r • X r i) x) ∂std (ιn i))
          (U : Filter ℕ) (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, c r • V r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  let ε (n : ℕ) := (1:ℝ) / (n+1)
  have hpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hz : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hF using fun r n => primitiveApproximable_of_uniformlyGraded U ιn hU (X r) (hX r) (R r) (hR r) (ε n) (hpos n)
  let C (k : ℕ) := F (Nat.unpair k).1 (Nat.unpair k).2
  obtain ⟨D,B,E,hD,hB,hE⟩ := exists_primitiveCatalogue U ιn C
  obtain ⟨ν,_,hν⟩ := exists_countable_primitive_model ιn U D hD B hB
  let M (r n : ℕ) := E (Nat.pair r n)
  have hclose (r n : ℕ) :
      ∀ᶠ i in (U : Filter ℕ), dist ((M r n).physical ιn D B i) (X r i) ≤ ε n := by
    simpa only [M,hE,C,Nat.unpair_pair] using hF r n
  choose V hVdata hphase using fun r =>
    ambient_wick_completion_controlled ιn U D hD B hB ν hν (X r) (M r) ε hz (hclose r)
  choose v hv hV hvdist using hVdata
  refine ⟨D,B,ν,V,hν,fun s c t => ?_⟩
  choose P hP hPv using fun n => ambient_expression_realize_sum U ιn D B ν s c (fun r => M r n)
    (fun r => v r n) (fun r => hv r n)
  let δ n := (∑ r ∈ s, ‖c r‖) * ε n
  have hδ : Tendsto δ atTop (𝓝 0) := by simpa only [δ,mul_zero] using hz.const_mul (∑ r ∈ s, ‖c r‖)
  have hPclose (n : ℕ) :
      ∀ᶠ i in (U : Filter ℕ), dist ((P n).physical ιn D B i) (∑ r ∈ s, c r • X r i) ≤ δ n := by
    have hall := (eventually_all_finset s).mpr (fun r _ => hclose r n)
    filter_upwards [hall] with i hi
    rw [hP,dist_eq_norm,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    change _ ≤ (∑ r ∈ s, ‖c r‖) * ε n
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro r hr
    rw [← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hi r hr) (norm_nonneg _)
  obtain ⟨W,⟨w,hw,hwlim,_⟩,hW⟩ := ambient_wick_completion_controlled ιn U D hD B hB ν hν
    (fun i => ∑ r ∈ s, c r • X r i) P δ hδ hPclose
  have hsame (n : ℕ) : w n = ∑ r ∈ s, c r • v r n :=
    Lp.ext ((hw n).trans (hPv n).symm)
  have hsum : Tendsto (fun n => ∑ r ∈ s, c r • v r n) atTop (𝓝 (∑ r ∈ s, c r • V r)) :=
    tendsto_finsetSum _ (fun r _ => (hV r).const_smul (c r))
  have hWV : W = ∑ r ∈ s,c r • V r := tendsto_nhds_unique hwlim (by rw [funext hsame]; exact hsum)
  rw [hWV] at hW
  exact hW t

end Green17.SymmetricChaos
end

-- Green17/AmbientWickSupport.lean
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Green17.SymmetricChaos

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

def wickRestrict (S : Set ℕ) (x : ℕ → ℝ) : S → ℝ := fun j => x j.val

theorem continuous_wickRestrict (S : Set ℕ) : Continuous (wickRestrict S) :=
  continuous_pi fun _ => continuous_apply _

noncomputable def wickRestrictLp (S : Set ℕ) (ν : Measure (ℕ → ℝ)) :
    ((S → ℝ) →₂[ν.map (wickRestrict S)] ℝ) →ₗᵢ[ℝ] ((ℕ → ℝ) →₂[ν] ℝ) :=
  Lp.compMeasurePreservingₗᵢ ℝ (wickRestrict S) ⟨(continuous_wickRestrict S).measurable,rfl⟩

 
theorem ambientWickExpression_mem_restrictLp_range
    (U : Ultrafilter I) (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιs (D j))
    (ν : Measure (ℕ → ℝ)) (S : Set ℕ) (E : AmbientWickExpression)
    (hE : ∀ j, E.idx j ∈ S)
    (v : (ℕ → ℝ) →₂[ν] ℝ)
    (hv : (v : (ℕ → ℝ) → ℝ) =ᵐ[ν] E.eval ιs U D B) :
    v ∈ Set.range (wickRestrictLp S ν) := by
  let K := primitiveListCovariance ιs U (D ∘ E.idx) (fun j => B (E.idx j))
  let f (x : S → ℝ) := wickLinearEval K (fun j => x ⟨E.idx j,hE j⟩) E.terms
  have hf : Continuous f := continuous_wickLinearEval_comp _ _ (fun _ => continuous_apply _) _
  have hg : AEMeasurable (wickRestrict S) ν := (continuous_wickRestrict S).measurable.aemeasurable
  have hfv : (v : (ℕ → ℝ) → ℝ) =ᵐ[ν] f ∘ wickRestrict S := hv
  have h : MemLp f 2 (ν.map (wickRestrict S)) :=
    (memLp_map_measure_iff hf.aestronglyMeasurable hg).2 ((memLp_congr_ae hfv).1 (Lp.memLp v))
  refine ⟨h.toLp f,Lp.ext ?_⟩
  let mp : MeasurePreserving (wickRestrict S) ν (ν.map (wickRestrict S)) :=
    ⟨(continuous_wickRestrict S).measurable,rfl⟩
  exact (Lp.coeFn_compMeasurePreserving (h.toLp f) mp).trans
    ((mp.quasiMeasurePreserving.ae_eq_comp h.coeFn_toLp).trans hfv.symm)

 
theorem ambientWickCompletion_mem_restrictLp_range
    (U : Ultrafilter I) (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιs (D j))
    (ν : Measure (ℕ → ℝ)) (S : Set ℕ) (E : ℕ → AmbientWickExpression)
    (hE : ∀ n j, (E n).idx j ∈ S)
    (v : ℕ → ((ℕ → ℝ) →₂[ν] ℝ)) (V : (ℕ → ℝ) →₂[ν] ℝ)
    (hv : ∀ n, (v n : (ℕ → ℝ) → ℝ) =ᵐ[ν] (E n).eval ιs U D B)
    (hlim : Tendsto v atTop (𝓝 V)) :
    V ∈ Set.range (wickRestrictLp S ν) := by
  have hc := (wickRestrictLp S ν).isometry.isClosedEmbedding.isClosed_range
  exact hc.mem_of_tendsto hlim (.of_forall fun n =>
    ambientWickExpression_mem_restrictLp_range ιs U D B ν S (E n) (hE n) (v n) (hv n))

end Green17.SymmetricChaos
end

-- Green17/PrescribedJointPrimitiveModel.lean
section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ) (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

 
theorem prescribed_graded_joint_phase_model
    (X : ℕ → ∀ i, (ιn i → ℝ) →₂[std (ιn i)] ℝ)
    (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιn (D j)) (hD : ∀ j, 0 < D j)
    (hB : ∀ j, gradeClass ιn U (D j) (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιn U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals ιn U D B ν)
    (M : ℕ → ℕ → AmbientWickExpression) (S : ℕ → Set ℕ)
    (hM : ∀ r n j, (M r n).idx j ∈ S r)
    (ε : ℕ → ℝ) (hz : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ r n, ∀ᶠ i in (U : Filter ℕ), dist ((M r n).physical ιn D B i) (X r i) ≤ ε n) :
    ∃ (V : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      (∀ r, V r ∈ Set.range (wickRestrictLp (S r) (ν : Measure (ℕ → ℝ)))) ∧
      ∀ (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t ((∑ r ∈ s, c r • X r i) x) ∂std (ιn i))
          (U : Filter ℕ) (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, c r • V r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  choose V hVdata hphase using fun r =>
    ambient_wick_completion_controlled ιn U D hD B hB ν hν (X r) (M r) ε hz (hclose r)
  choose v hv hV hvdist using hVdata
  refine ⟨V, ?_, fun s c t => ?_⟩
  · intro r
    exact ambientWickCompletion_mem_restrictLp_range ιn U D B (ν : Measure (ℕ → ℝ))
      (S r) (M r) (hM r) (v r) (V r) (hv r) (hV r)
  · choose P hP hPv using fun n => ambient_expression_realize_sum U ιn D B ν s c (fun r => M r n)
      (fun r => v r n) (fun r => hv r n)
    let δ n := (∑ r ∈ s, ‖c r‖) * ε n
    have hδ : Tendsto δ atTop (𝓝 0) := by simpa only [δ,mul_zero] using hz.const_mul (∑ r ∈ s, ‖c r‖)
    have hPclose (n : ℕ) :
        ∀ᶠ i in (U : Filter ℕ), dist ((P n).physical ιn D B i) (∑ r ∈ s, c r • X r i) ≤ δ n := by
      have hall := (eventually_all_finset s).mpr (fun r _ => hclose r n)
      filter_upwards [hall] with i hi
      rw [hP,dist_eq_norm,← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      change _ ≤ (∑ r ∈ s, ‖c r‖) * ε n
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro r hr
      rw [← smul_sub,norm_smul]
      exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hi r hr) (norm_nonneg _)
    obtain ⟨W,⟨w,hw,hwlim,_⟩,hW⟩ := ambient_wick_completion_controlled ιn U D hD B hB ν hν
      (fun i => ∑ r ∈ s, c r • X r i) P δ hδ hPclose
    have hsame (n : ℕ) : w n = ∑ r ∈ s, c r • v r n :=
      Lp.ext ((hw n).trans (hPv n).symm)
    have hsum : Tendsto (fun n => ∑ r ∈ s, c r • v r n) atTop (𝓝 (∑ r ∈ s, c r • V r)) :=
      tendsto_finsetSum _ (fun r _ => (hV r).const_smul (c r))
    have hWV : W = ∑ r ∈ s,c r • V r := tendsto_nhds_unique hwlim (by rw [funext hsame]; exact hsum)
    rw [hWV] at hW
    exact hW t

end Green17.SymmetricChaos
end
