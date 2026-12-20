import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Data.List.InsertIdx
import Conjectures.BenGreen.BinaryStepCount.Pack012
import Conjectures.BenGreen.BinaryStepCount.Pack017
import Conjectures.BenGreen.BinaryStepCount.Pack021
import Conjectures.BenGreen.BinaryStepCount.Pack029
import Conjectures.BenGreen.BinaryStepCount.Pack038

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/ConcatGradeLimitLinear.lean
section
open Filter
namespace Green17.SymmetricChaos

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)] {p q : ℕ}

theorem concatLimit_add_left (a a' : (GradeLimit ιn U (p))) (b : (GradeLimit ιn U (q))) :
    concatLimit U hU ιn (a+a') b = concatLimit U hU ιn a b + concatLimit U hU ιn a' b := by
  obtain ⟨A,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU a
  obtain ⟨A',rfl⟩ := HilbertUltra.familyClass_surjective _ U hU a'
  obtain ⟨B,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU b
  change concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A + (HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A') ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B) =
    concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A) ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B) + concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A') ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B)
  rw [← map_add, show concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A) ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B) =
    (HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p+q)) U) (concatFamilies ιn A B) from concatLimit_class U hU ιn A B,
    show concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A') ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B) = (HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p+q)) U) (concatFamilies ιn A' B) from
      concatLimit_class U hU ιn A' B, ← map_add]
  simp only [HilbertUltra.familyClassLinear_apply,concatLimit_class]
  congr 1
  apply Subtype.ext
  exact funext fun i => concatGrade_add_left (A.val i) (A'.val i) (B.val i)

theorem concatLimit_add_right (a : (GradeLimit ιn U (p))) (b b' : (GradeLimit ιn U (q))) :
    concatLimit U hU ιn a (b+b') = concatLimit U hU ιn a b + concatLimit U hU ιn a b' := by
  obtain ⟨A,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU a
  obtain ⟨B,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU b
  obtain ⟨B',rfl⟩ := HilbertUltra.familyClass_surjective _ U hU b'
  change concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A) ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B + (HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B') =
    concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A) ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B) + concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A) ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B')
  rw [← map_add, show concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A) ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B) =
    (HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p+q)) U) (concatFamilies ιn A B) from concatLimit_class U hU ιn A B,
    show concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A) ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B') = (HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p+q)) U) (concatFamilies ιn A B') from
      concatLimit_class U hU ιn A B', ← map_add]
  simp only [HilbertUltra.familyClassLinear_apply,concatLimit_class]
  congr 1
  apply Subtype.ext
  exact funext fun i => concatGrade_add_right (A.val i) (B.val i) (B'.val i)

theorem concatLimit_smul_left (c : ℝ) (a : (GradeLimit ιn U (p))) (b : (GradeLimit ιn U (q))) :
    concatLimit U hU ιn (c • a) b = c • concatLimit U hU ιn a b := by
  obtain ⟨A,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU a
  obtain ⟨B,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU b
  change concatLimit U hU ιn (c • (HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A) ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B) = c • concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A) ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B)
  rw [← map_smul, show concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A) ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B) =
    (HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p+q)) U) (concatFamilies ιn A B) from concatLimit_class U hU ιn A B, ← map_smul]
  simp only [HilbertUltra.familyClassLinear_apply,concatLimit_class]
  congr 1
  apply Subtype.ext
  exact funext fun i => concatGrade_smul_left c (A.val i) (B.val i)

theorem concatLimit_smul_right (c : ℝ) (a : (GradeLimit ιn U (p))) (b : (GradeLimit ιn U (q))) :
    concatLimit U hU ιn a (c • b) = c • concatLimit U hU ιn a b := by
  obtain ⟨A,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU a
  obtain ⟨B,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU b
  change concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A) (c • (HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B) = c • concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A) ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B)
  rw [← map_smul, show concatLimit U hU ιn ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p)) U) A) ((HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (q)) U) B) =
    (HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) (p+q)) U) (concatFamilies ιn A B) from concatLimit_class U hU ιn A B, ← map_smul]
  simp only [HilbertUltra.familyClassLinear_apply,concatLimit_class]
  congr 1
  apply Subtype.ext
  exact funext fun i => concatGrade_smul_right c (A.val i) (B.val i)

noncomputable def concatLimitLinear : (GradeLimit ιn U (p)) →ₗ[ℝ] (GradeLimit ιn U (q)) →ₗ[ℝ] (GradeLimit ιn U (p+q)) where
  toFun a := {
    toFun := concatLimit U hU ιn a
    map_add' := concatLimit_add_right U hU ιn a
    map_smul' := fun c b => concatLimit_smul_right U hU ιn c a b }
  map_add' a b := LinearMap.ext fun d => concatLimit_add_left U hU ιn a b d
  map_smul' c a := LinearMap.ext fun b => concatLimit_smul_left U hU ιn c a b

end Green17.SymmetricChaos
end

-- Green17/PrimitiveTopDensity.lean
section
open Filter Set
open scoped Topology InnerProductSpace
namespace Green17.SymmetricChaos

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

theorem concatLimit_mem_closed_span
    (S : ∀ d, Submodule ℝ (GradeLimit ιn U d))
    (step : ∀ p q, 0 < p → 0 < q → ∀ (a : GradeLimit ιn U p) (b : GradeLimit ιn U q),
      a ∈ S p → b ∈ S q → concatLimit U hU ιn a b ∈ S (p+q))
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (a : GradeLimit ιn U p) (b : GradeLimit ιn U q)
    (ha : a ∈ (S p).topologicalClosure) (hb : b ∈ (S q).topologicalClosure) :
    concatLimit U hU ιn a b ∈ (S (p+q)).topologicalClosure := by
  let f : GradeLimit ιn U p × GradeLimit ιn U q → GradeLimit ιn U (p+q) :=
    fun ab => concatLimit U hU ιn ab.1 ab.2
  have hclosed : IsClosed (f ⁻¹' ((S (p+q)).topologicalClosure : Set (GradeLimit ιn U (p+q)))) :=
    (S (p+q)).isClosed_topologicalClosure.preimage (continuous_concatLimit U hU ιn)
  have hs : ((S p : Set (GradeLimit ιn U p)) ×ˢ (S q : Set (GradeLimit ιn U q))) ⊆
      f ⁻¹' ((S (p+q)).topologicalClosure : Set (GradeLimit ιn U (p+q))) := by
    intro ab hab
    exact Submodule.le_topologicalClosure _ (step p q hp hq ab.1 ab.2 hab.1 hab.2)
  change (a,b) ∈ f ⁻¹' ((S (p+q)).topologicalClosure : Set (GradeLimit ιn U (p+q)))
  apply closure_minimal hs hclosed
  rw [closure_prod_eq]
  exact ⟨ha,hb⟩

 
theorem primitive_stable_submodules_dense
    (S : ∀ d, Submodule ℝ (GradeLimit ιn U d))
    (primitive : ∀ d, 0 < d → ∀ a ∈ (HilbertUltra.decomposables (lowerGradeGenerators ιn U d))ᗮ,
      a ∈ S d)
    (step : ∀ p q, 0 < p → 0 < q → ∀ (a : GradeLimit ιn U p) (b : GradeLimit ιn U q),
      a ∈ S p → b ∈ S q → concatLimit U hU ιn a b ∈ S (p+q))
    (d : ℕ) (hd : 0 < d) (v : GradeLimit ιn U d) :
    v ∈ (S d).topologicalClosure := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := grade_split ιn U d v
    apply Submodule.add_mem _
    · have hh : Submodule.span ℝ (lowerGradeGenerators ιn U d) ≤ (S d).topologicalClosure := by
        apply Submodule.span_le.2
        rintro w ⟨p,q,he,hp,hq,P,Q,rfl⟩
        subst d
        change gradeClass ιn U (p+q) (concatFamilies ιn P Q) ∈ (S (p+q)).topologicalClosure
        rw [← concatLimit_class U hU]
        refine concatLimit_mem_closed_span U hU ιn S step p q hp hq _ _ ?_ ?_
        · exact ih p (by omega) hp _
        · exact ih q (by omega) hq _
      exact (Submodule.topologicalClosure_minimal _ hh (S d).isClosed_topologicalClosure) ha
    · exact Submodule.le_topologicalClosure _ (primitive d hd b hb)

end Green17.SymmetricChaos
end

-- Green17/PrimitiveTreeSpan.lean
section
open Filter Set
open scoped InnerProductSpace
namespace Green17.SymmetricChaos

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

 
inductive PrimitiveTopTree : ℕ → Type _ where
  | leaf (d : ℕ) (hd : 0 < d) (A : GradeFamilies ιn d)
      (hA : gradeClass ιn U d A ∈ (HilbertUltra.decomposables (lowerGradeGenerators ιn U d))ᗮ) :
      PrimitiveTopTree d
  | join {p q : ℕ} : PrimitiveTopTree p → PrimitiveTopTree q → PrimitiveTopTree (p+q)

noncomputable def PrimitiveTopTree.family :
    {d : ℕ} → PrimitiveTopTree U ιn d → GradeFamilies ιn d
  | _, .leaf _ _ a _ => a
  | _, .join a b => concatFamilies ιn (PrimitiveTopTree.family a) (PrimitiveTopTree.family b)

noncomputable def PrimitiveTopTree.value {d : ℕ} (a : PrimitiveTopTree U ιn d) : GradeLimit ιn U d :=
  gradeClass ιn U d a.family

theorem PrimitiveTopTree.join_value {p q : ℕ}
    (a : PrimitiveTopTree U ιn p) (b : PrimitiveTopTree U ιn q) :
    (PrimitiveTopTree.join a b).value = concatLimit U hU ιn a.value b.value := by
  simpa only [PrimitiveTopTree.value,PrimitiveTopTree.family] using
    (concatLimit_class U hU ιn a.family b.family).symm

noncomputable def primitiveTreeSpan (d : ℕ) : Submodule ℝ (GradeLimit ιn U d) :=
  Submodule.span ℝ (Set.range (PrimitiveTopTree.value (U := U) (ιn := ιn) (d := d)))

theorem primitiveTreeSpan_concat (p q : ℕ)
    (a : GradeLimit ιn U p) (b : GradeLimit ιn U q)
    (ha : a ∈ primitiveTreeSpan U ιn p) (hb : b ∈ primitiveTreeSpan U ιn q) :
    concatLimit U hU ιn a b ∈ primitiveTreeSpan U ιn (p+q) := by
  let F := concatLimitLinear U hU ιn (p := p) (q := q)
  let S := primitiveTreeSpan U ιn (p+q)
  have hleft (y : PrimitiveTopTree U ιn q) :
      F a y.value ∈ S := by
    let L := F.flip y.value
    have hle : primitiveTreeSpan U ιn p ≤ S.comap L := by
      apply Submodule.span_le.2
      rintro _ ⟨x,rfl⟩
      change concatLimit U hU ιn x.value y.value ∈ S
      rw [← PrimitiveTopTree.join_value U hU ιn x y]
      exact Submodule.subset_span ⟨PrimitiveTopTree.join x y,rfl⟩
    exact hle ha
  have hle : primitiveTreeSpan U ιn q ≤ S.comap (F a) := by
    apply Submodule.span_le.2
    rintro _ ⟨y,rfl⟩
    exact hleft y
  exact hle hb

include hU in

 
theorem primitiveTreeSpan_dense (d : ℕ) (hd : 0 < d) (v : GradeLimit ιn U d) :
    v ∈ (primitiveTreeSpan U ιn d).topologicalClosure := by
  apply primitive_stable_submodules_dense U hU ιn (primitiveTreeSpan U ιn) ?_ ?_ d hd v
  · intro e he a ha
    obtain ⟨A,rfl⟩ := HilbertUltra.familyClass_surjective _ U hU a
    exact Submodule.subset_span ⟨PrimitiveTopTree.leaf e he A ha,rfl⟩
  · exact fun p q _ _ => primitiveTreeSpan_concat U hU ιn p q

end Green17.SymmetricChaos
end

-- Green17/WickJoinedLayout.lean
section
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {J K ι : Type*} [Fintype J] [Fintype K] {p q : ℕ}

def joinedTag (a : Fin p → J) (b : Fin q → K) (x : Fin (p+q)) : J ⊕ K :=
  Sum.elim (Sum.inl ∘ a) (Sum.inr ∘ b) (finSumFinEquiv.symm x)

@[simp] theorem joinedTag_left (a : Fin p → J) (b : Fin q → K) (x : Fin p) :
    joinedTag a b (finSumFinEquiv (Sum.inl x : Fin p ⊕ Fin q)) = .inl (a x) := by simp [joinedTag]

@[simp] theorem joinedTag_right (a : Fin p → J) (b : Fin q → K) (x : Fin q) :
    joinedTag a b (finSumFinEquiv (Sum.inr x : Fin p ⊕ Fin q)) = .inr (b x) := by simp [joinedTag]

noncomputable def joinedFiberL (a : Fin p → J) (b : Fin q → K) (j : J) :
    {x // a x = j} ≃ {x // joinedTag a b x = Sum.inl j} :=
  Equiv.ofBijective (fun x => ⟨finSumFinEquiv (Sum.inl x.val : Fin p ⊕ Fin q),
    by rw [joinedTag_left,x.property]⟩) ⟨by
      intro x y h
      exact Subtype.ext (Sum.inl.inj (finSumFinEquiv.injective (congrArg Subtype.val h))), by
      intro x
      obtain ⟨z,hz⟩ := finSumFinEquiv.surjective x.val
      have h := x.property
      rw [← hz] at h
      cases z with
      | inl t => rw [joinedTag_left] at h; exact ⟨⟨t,Sum.inl.inj h⟩,Subtype.ext hz⟩
      | inr t => rw [joinedTag_right] at h; cases h⟩

noncomputable def joinedFiberR (a : Fin p → J) (b : Fin q → K) (k : K) :
    {x // b x = k} ≃ {x // joinedTag a b x = Sum.inr k} :=
  Equiv.ofBijective (fun x => ⟨finSumFinEquiv (Sum.inr x.val : Fin p ⊕ Fin q),
    by rw [joinedTag_right,x.property]⟩) ⟨by
      intro x y h
      exact Subtype.ext (Sum.inr.inj (finSumFinEquiv.injective (congrArg Subtype.val h))), by
      intro x
      obtain ⟨z,hz⟩ := finSumFinEquiv.surjective x.val
      have h := x.property
      rw [← hz] at h
      cases z with
      | inr t => rw [joinedTag_right] at h; exact ⟨⟨t,Sum.inr.inj h⟩,Subtype.ext hz⟩
      | inl t => rw [joinedTag_left] at h; cases h⟩

noncomputable def joinedEnumeration (a : Fin p → J) (b : Fin q → K)
    (D : J → ℕ) (E : K → ℕ)
    (ea : ∀ j, Fin (D j) ≃ {x // a x = j}) (eb : ∀ k, Fin (E k) ≃ {x // b x = k}) :
    ∀ l, Fin (Sum.elim D E l) ≃ {x // joinedTag a b x = l}
  | .inl j => (ea j).trans (joinedFiberL a b j)
  | .inr k => (eb k).trans (joinedFiberR a b k)

def joinedArrays {D : J → ℕ} {E : K → ℕ}
    (A : ∀ j, (Fin (D j) → ι) → ℝ) (B : ∀ k, (Fin (E k) → ι) → ℝ) :
    ∀ l, (Fin (Sum.elim D E l) → ι) → ℝ
  | .inl j => A j
  | .inr k => B k

theorem appendTensor_literal_join (a : Fin p → J) (b : Fin q → K)
    (D : J → ℕ) (E : K → ℕ)
    (ea : ∀ j, Fin (D j) ≃ {x // a x = j}) (eb : ∀ k, Fin (E k) ≃ {x // b x = k})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) (B : ∀ k, (Fin (E k) → ι) → ℝ) :
    appendTensor (literalTensorOfArrays a D ea A) (literalTensorOfArrays b E eb B) =
      literalTensorOfArrays (joinedTag a b) (Sum.elim D E) (joinedEnumeration a b D E ea eb) (joinedArrays A B) := by
  funext z
  obtain ⟨⟨u,v⟩,rfl⟩ := appendWordEquiv.surjective z
  change appendTensor _ _ (appendWord u v) = _
  rw [appendTensor_appendWord]
  simp only [literalTensorOfArrays,labeledTensor,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    change A j (fun x => u (ea j x).val) = A j
      (fun x => appendWord u v (finSumFinEquiv (Sum.inl (ea j x).val : Fin p ⊕ Fin q)))
    congr 1
    funext x
    simp [appendWord]
  · apply Finset.prod_congr rfl
    intro k _
    change B k (fun x => v (eb k x).val) = B k
      (fun x => appendWord u v (finSumFinEquiv (Sum.inr (eb k x).val : Fin p ⊕ Fin q)))
    congr 1
    funext x
    simp [appendWord]

end Green17.SymmetricChaos
end

-- Green17/PrimitiveTreeLayout.lean
section
open Filter WithLp MeasureTheory
open scoped BigOperators InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ)
variable (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

 
structure PrimitiveTreeLayout (d : ℕ) where
  J : Type
  [finiteJ : Fintype J]
  [decidableJ : DecidableEq J]
  D : J → ℕ
  pos : ∀ j, 0 < D j
  B : ∀ j, GradeFamilies ιn (D j)
  primitive : ∀ j, gradeClass ιn U (D j) (B j) ∈
    (HilbertUltra.decomposables (lowerGradeGenerators ιn U (D j)))ᗮ
  tag : Fin d → J
  enumeration : ∀ j, Fin (D j) ≃ {x // tag x = j}

instance {d : ℕ} (x : PrimitiveTreeLayout U ιn d) : Fintype x.J := x.finiteJ
instance {d : ℕ} (x : PrimitiveTreeLayout U ιn d) : DecidableEq x.J := x.decidableJ

def allSlotEquiv (d : ℕ) (j : Unit) : Fin d ≃ {x : Fin d // () = j} :=
  { toFun := fun x => ⟨x,Subsingleton.elim _ _⟩
    invFun := Subtype.val
    left_inv := fun _ => rfl
    right_inv := fun _ => Subtype.ext rfl }

def joinedFamilies {J K : Type} (D : J → ℕ) (E : K → ℕ)
    (B : ∀ j, GradeFamilies ιn (D j)) (C : ∀ k, GradeFamilies ιn (E k)) :
    ∀ l, GradeFamilies ιn (Sum.elim D E l)
  | .inl j => B j
  | .inr k => C k

noncomputable def PrimitiveTreeLayout.tensor {d : ℕ} (L : PrimitiveTreeLayout U ιn d) (i : ℕ) :
    (Fin d → ιn i) → ℝ :=
  literalTensorOfArrays L.tag L.D L.enumeration (fun j => ((L.B j).val i).val.ofLp)

noncomputable def PrimitiveTreeLayout.join {p q : ℕ}
    (A : PrimitiveTreeLayout U ιn p) (B : PrimitiveTreeLayout U ιn q) :
    PrimitiveTreeLayout U ιn (p+q) where
  J := A.J ⊕ B.J
  D := Sum.elim A.D B.D
  pos := fun l => match l with
    | .inl j => A.pos j
    | .inr k => B.pos k
  B := joinedFamilies ιn A.D B.D A.B B.B
  primitive := fun l => match l with
    | .inl j => A.primitive j
    | .inr k => B.primitive k
  tag := joinedTag A.tag B.tag
  enumeration := joinedEnumeration A.tag B.tag A.D B.D A.enumeration B.enumeration

theorem PrimitiveTreeLayout.join_tensor {p q : ℕ}
    (A : PrimitiveTreeLayout U ιn p) (B : PrimitiveTreeLayout U ιn q) (i : ℕ) :
    (A.join U ιn B).tensor U ιn i = appendTensor (A.tensor U ιn i) (B.tensor U ιn i) := by
  unfold PrimitiveTreeLayout.tensor PrimitiveTreeLayout.join
  rw [appendTensor_literal_join]
  congr 1
  funext j
  cases j <;> rfl

noncomputable def PrimitiveTopTree.layout :
    {d : ℕ} → PrimitiveTopTree U ιn d → PrimitiveTreeLayout U ιn d
  | _,.leaf d hd A hA => {
      J := Unit
      D := fun _ => d
      pos := fun _ => hd
      B := fun _ => A
      primitive := fun _ => hA
      tag := fun _ => ()
      enumeration := allSlotEquiv d }
  | _,.join a b => (PrimitiveTopTree.layout a).join U ιn (PrimitiveTopTree.layout b)

theorem symmetrize_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (A : (Fin d → ι) → ℝ) (hA : Symmetric A) : symmetrize A = A := by
  apply symmetric_array_pairing_ext (symmetric_symmetrize _) hA
  exact fun C hC => wordPairing_symmetrize_right hC A

theorem PrimitiveTopTree.family_eq_symmetrize_layout {d : ℕ}
    (T : PrimitiveTopTree U ιn d) (i : ℕ) :
    ((T.family U ιn).val i).val.ofLp = symmetrize ((T.layout U ιn).tensor U ιn i) := by
  induction T with
  | leaf d hd A hA =>
    have h : ((A.val i).val.ofLp) =
        literalTensorOfArrays (fun _ : Fin d => ()) (fun _ => d) (allSlotEquiv d)
          (fun _ => (A.val i).val.ofLp) := by
      funext x
      unfold literalTensorOfArrays labeledTensor
      rw [Fintype.prod_unique]
      rfl
    change (A.val i).val.ofLp = symmetrize
      (literalTensorOfArrays (fun _ : Fin d => ()) (fun _ => d) (allSlotEquiv d)
        (fun _ => (A.val i).val.ofLp))
    exact ((congrArg symmetrize h.symm).trans (symmetrize_symmetric _ (A.val i).property)).symm
  | join a b ha hb =>
    simp only [PrimitiveTopTree.family,PrimitiveTopTree.layout,PrimitiveTreeLayout.join_tensor]
    change symmetrize (appendTensor _ _) = _
    rw [ha,hb,symmetrize_append_symmetrize_blocks]

theorem PrimitiveTopTree.chaosL2_eq_layout {d : ℕ}
    (T : PrimitiveTopTree U ιn d) (i : ℕ) :
    chaosL2 (((T.family U ιn).val i).val.ofLp) =
      canonicalWickL2 (T.layout U ιn).D (fun j => (((T.layout U ιn).B j).val i).val.ofLp) := by
  rw [PrimitiveTopTree.family_eq_symmetrize_layout U ιn T i,chaosL2_symmetrize]
  exact chaosL2_literalTensor_eq_canonical _ _ _ _

end Green17.SymmetricChaos
end

-- Green17/AmbientWickMoments.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp MvPolynomial
open scoped BigOperators Topology MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct

variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def gaussianGramMap (S : Matrix J J ℝ) (x : J → ℝ) : EuclideanSpace ℝ J :=
  toLp 2 (fun j => ∑ k, CFC.sqrt S j k*x k)

theorem continuous_gaussianGramMap (S : Matrix J J ℝ) : Continuous (gaussianGramMap S) := by
  unfold gaussianGramMap
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _))

theorem multivariateGaussian_zero_eq_gram_map (S : Matrix J J ℝ) :
    multivariateGaussian 0 S = (std J).map (gaussianGramMap S) := by
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x j
  simp [gaussianGramMap, Matrix.mulVec, dotProduct]

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

 
theorem ambient_primitive_polynomial_mean_limit
    (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (f : J → ℕ)
    (hν : (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j)))))
    (P : MvPolynomial J ℝ) :
    Integrable (fun x : ℕ → ℝ => eval (fun j => x (f j)) P) (ν : Measure (ℕ → ℝ)) ∧
    Tendsto (fun i => ∫ x : ιs i → ℝ, eval (fun j => chaos ((B (f j)).val i).val.ofLp x) P ∂std (ιs i))
      (U : Filter I) (𝓝 (∫ x : ℕ → ℝ, eval (fun j => x (f j)) P ∂(ν : Measure (ℕ → ℝ)))) := by
  let g : (ℕ → ℝ) → EuclideanSpace ℝ J := fun x => toLp 2 (fun j => x (f j))
  let S := Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j)))
  let p (z : EuclideanSpace ℝ J) := eval z.ofLp P
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)
  have hp : Continuous p := by
    have hx (j : J) : Continuous (fun z : EuclideanSpace ℝ J => z.ofLp j) := by fun_prop
    exact (MvPolynomial.continuous_eval P).comp (continuous_pi hx)
  have hmap : (ν : Measure (ℕ → ℝ)).map g = (std J).map (gaussianGramMap S) := by
    change (ν.map g).toMeasure = _
    rw [show (ν.map g).toMeasure = _ from hν, multivariateGaussian_zero_eq_gram_map]
  have h := primitive_polynomial_mean_limit ιs U (D ∘ f) (fun j => hD (f j))
    (fun j => B (f j)) (fun j => hB (f j)) P
  have hmg : AEMeasurable (gaussianGramMap S) (std J) :=
    (continuous_gaussianGramMap S).measurable.aemeasurable
  constructor
  · change Integrable (p ∘ g) (ν : Measure (ℕ → ℝ))
    apply (integrable_map_measure hp.aestronglyMeasurable hg.measurable.aemeasurable).1
    rw [hmap]
    exact (integrable_map_measure hp.aestronglyMeasurable hmg).2 h.2.1
  · have hh : (∫ x : ℕ → ℝ, eval (fun j => x (f j)) P ∂(ν : Measure (ℕ → ℝ))) =
        ∫ x : J → ℝ, eval (fun j => ∑ k, CFC.sqrt S j k * x k) P ∂std J := by
      change (∫ x, p (g x) ∂(ν : Measure (ℕ → ℝ))) = ∫ x, p (gaussianGramMap S x) ∂std J
      rw [← integral_map hg.measurable.aemeasurable hp.aestronglyMeasurable, hmap,
        integral_map hmg hp.aestronglyMeasurable]
    rw [hh]
    exact h.2.2

 
theorem ambient_primitive_polynomial_memLp
    (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (f : J → ℕ)
    (hν : (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j)))))
    (P : MvPolynomial J ℝ) :
    MemLp (fun x : ℕ → ℝ => eval (fun j => x (f j)) P) 2 (ν : Measure (ℕ → ℝ)) := by
  have h := ambient_primitive_polynomial_mean_limit ιs U D hD B hB ν f hν (P^2)
  have hc : Continuous (fun x : ℕ → ℝ => eval (fun j => x (f j)) P) :=
    (MvPolynomial.continuous_eval P).comp (continuous_pi fun _ => continuous_apply _)
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
    (by simpa only [map_pow] using h.1)

theorem ambient_wickLinear_norm_limit
    (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (f : J → ℕ)
    (hν : (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j)))))
    (T : WickLinearCombination J) :
    let K := primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j))
    ∃ V : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ,
      (V : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
        (fun x => wickLinearEval K (fun j => x (f j)) T) ∧
      Tendsto (fun i => ‖canonicalWickLinear ιs (D ∘ f) (fun j => B (f j)) i T‖)
        (U : Filter I) (𝓝 ‖V‖) := by
  dsimp only
  let K := primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j))
  let S := Matrix.of K
  let P := wickLinearPoly K T
  let F (x : ℕ → ℝ) := eval (fun j => x (f j)) P
  have hF : MemLp F 2 (ν : Measure (ℕ → ℝ)) :=
    ambient_primitive_polynomial_memLp ιs U D hD B hB ν f hν P
  let V := hF.toLp F
  have hV : (V : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] F := hF.coeFn_toLp
  have hae : (V : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
        (fun x => wickLinearEval K (fun j => x (f j)) T) := by
    filter_upwards [hV] with x hx
    exact hx.trans (eval_wickLinearPoly _ _ _)
  refine ⟨V,hae,?_⟩
  have h1 := (ambient_primitive_polynomial_mean_limit ιs U D hD B hB ν f hν (P^2)).2
  have h2 := (primitive_polynomial_mean_limit ιs U (D ∘ f) (fun j => hD (f j))
    (fun j => B (f j)) (fun j => hB (f j)) (P^2)).2.2
  have he := tendsto_nhds_unique h1 h2
  simp only [map_pow, P, eval_wickLinearPoly] at he
  have hs : ‖V‖^2 = ∫ x : ℕ → ℝ, (wickLinearEval K (fun j => x (f j)) T)^2 ∂(ν : Measure (ℕ → ℝ)) := by
    rw [lp2_norm_sq_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
  have hn := canonicalWickLinear_norm_limit ιs U (D ∘ f) (fun j => hD (f j))
    (fun j => B (f j)) (fun j => hB (f j)) T
  change Tendsto _ _ (𝓝 (Real.sqrt (∫ x : J → ℝ,
    (wickLinearEval K (fun j => ∑ k, CFC.sqrt S j k*x k) T)^2 ∂std J))) at hn
  rw [← he, ← hs, Real.sqrt_sq (norm_nonneg _)] at hn
  exact hn

end Green17.SymmetricChaos
end

-- Green17/AmbientWickDistance.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

def negateWickTerms (T : WickLinearCombination J) : WickLinearCombination J :=
  T.map fun (c,L) => (-c,L)

theorem wickLinearEval_negateWickTerms (K : J → J → ℝ) (x : J → ℝ) (T : WickLinearCombination J) :
    wickLinearEval K x (negateWickTerms T) = -wickLinearEval K x T := by
  induction T with
  | nil => simp [negateWickTerms,wickLinearEval]
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    change -c * covarianceWick K x L + wickLinearEval K x (negateWickTerms T) =
      -(c * covarianceWick K x L + wickLinearEval K x T)
    rw [ih]
    ring

theorem canonicalWickLinear_append (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (T R : WickLinearCombination J) :
    canonicalWickLinear ιs D B i (T ++ R) =
      canonicalWickLinear ιs D B i T + canonicalWickLinear ιs D B i R := by
  induction T with
  | nil => simp [canonicalWickLinear]
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    simp only [List.cons_append,canonicalWickLinear,ih,add_assoc]

theorem canonicalWickLinear_negateWickTerms (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (T : WickLinearCombination J) :
    canonicalWickLinear ιs D B i (negateWickTerms T) = -canonicalWickLinear ιs D B i T := by
  induction T with
  | nil => simp [negateWickTerms,canonicalWickLinear]
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    simp only [negateWickTerms,List.map_cons,canonicalWickLinear,neg_smul,neg_add_rev]
    rw [show List.map (fun (t : ℝ × List J) => (-t.1,t.2)) T = negateWickTerms T from rfl,ih]
    exact add_comm _ _

variable [Fintype J] [DecidableEq J]

 
theorem ambient_wickLinear_dist_limit
    (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (f : J → ℕ)
    (hν : (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j)))))
    (T R : WickLinearCombination J)
    (v w : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)
    (hv : (v : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
      fun x => wickLinearEval (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j))) (fun j => x (f j)) T)
    (hw : (w : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
      fun x => wickLinearEval (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j))) (fun j => x (f j)) R) :
    Tendsto (fun i => dist (canonicalWickLinear ιs (D ∘ f) (fun j => B (f j)) i T)
        (canonicalWickLinear ιs (D ∘ f) (fun j => B (f j)) i R)) (U : Filter I) (𝓝 (dist v w)) := by
  obtain ⟨d,hd,hlim⟩ := ambient_wickLinear_norm_limit ιs U D hD B hB ν f hν
    (T ++ negateWickTerms R)
  have he : d = v-w := by
    apply Lp.ext
    filter_upwards [hd,hv,hw,Lp.coeFn_sub v w] with x hx h1 h2 h3
    rw [h3]
    change d x = v x - w x
    rw [h1,h2,hx,wickLinearEval_append,wickLinearEval_negateWickTerms,sub_eq_add_neg]
  rw [he] at hlim
  simp only [dist_eq_norm, canonicalWickLinear_append, canonicalWickLinear_negateWickTerms,
    sub_eq_add_neg] at hlim ⊢
  exact hlim

end Green17.SymmetricChaos
end

-- Green17/WickAlphabetMap.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {J K : Type*}

def wickTermsMap (f : J → K) (T : WickLinearCombination J) : WickLinearCombination K :=
  T.map fun (c,L) => (c,L.map f)

theorem covarianceWick_map (f : J → K) (C : K → K → ℝ) (z : K → ℝ) (L : List J) :
    covarianceWick C z (L.map f) = covarianceWick (fun a b => C (f a) (f b)) (z ∘ f) L := by
  match L with
  | [] => simp
  | a::L =>
    rw [List.map_cons,covarianceWick_cons,covarianceWick_cons,covarianceWick_map]
    congr 1
    let e : Fin (L.map f).length ≃ Fin L.length := finCongr (List.length_map _)
    apply Fintype.sum_equiv e
    intro j
    have hget : (L.map f).get j = f (L.get (e j)) := by simp [e]
    rw [hget, List.eraseIdx_map, covarianceWick_map]
    rfl
termination_by L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)

theorem wickLinearEval_map (f : J → K) (C : K → K → ℝ) (z : K → ℝ) (T : WickLinearCombination J) :
    wickLinearEval C z (wickTermsMap f T) =
      wickLinearEval (fun a b => C (f a) (f b)) (z ∘ f) T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    change c * covarianceWick C z (L.map f) + wickLinearEval C z (wickTermsMap f T) =
      c * covarianceWick _ _ L + _
    rw [covarianceWick_map,ih]
    rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem canonicalListWickL2_map (f : J → K) (D : K → ℕ)
    (A : ∀ k, (Fin (D k) → ι) → ℝ) (L : List J) :
    canonicalListWickL2 D A (L.map f) =
      canonicalListWickL2 (D ∘ f) (fun j => A (f j)) L := by
  unfold canonicalListWickL2
  rw [← canonicalWickL2_equiv_to (finCongr (List.length_map f))]
  let e : Fin (L.map f).length ≃ Fin L.length := finCongr (List.length_map f)
  have hget (j : Fin (L.map f).length) : (L.map f).get j = f (L.get (e j)) := by simp [e]
  exact canonicalWickL2_degrees_congr (fun j => congrArg D (hget j)) _ _
    (fun j => transportArray_label A (hget j))

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

theorem canonicalWickLinear_map (f : J → K) (D : K → ℕ)
    (B : ∀ k, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D k)))
    (i : I) (T : WickLinearCombination J) :
    canonicalWickLinear ιs D B i (wickTermsMap f T) =
      canonicalWickLinear ιs (D ∘ f) (fun j => B (f j)) i T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    change c • canonicalListWickL2 D (fun k => ((B k).val i).val.ofLp) (L.map f) +
        canonicalWickLinear ιs D B i (wickTermsMap f T) =
      c • canonicalListWickL2 (D ∘ f) (fun j => ((B (f j)).val i).val.ofLp) L +
        canonicalWickLinear ιs (D ∘ f) (fun j => B (f j)) i T
    rw [canonicalListWickL2_map,ih]

end Green17.SymmetricChaos
end

-- Green17/AmbientWickExpression.lean
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

 
structure AmbientWickExpression where
  J : Type
  [finiteJ : Fintype J]
  [decidableJ : DecidableEq J]
  idx : J → ℕ
  terms : WickLinearCombination J

instance (x : AmbientWickExpression) : Fintype x.J := x.finiteJ
instance (x : AmbientWickExpression) : DecidableEq x.J := x.decidableJ

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

abbrev AmbientMarginals (U : Ultrafilter I) (D : ℕ → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (ν : ProbabilityMeasure (ℕ → ℝ)) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → ℕ),
    (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
      multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j))))

noncomputable def AmbientWickExpression.physical (E : AmbientWickExpression) (D : ℕ → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) : (ιs i → ℝ) →₂[std (ιs i)] ℝ :=
  canonicalWickLinear ιs (D ∘ E.idx) (fun j => B (E.idx j)) i E.terms

noncomputable def AmbientWickExpression.eval (E : AmbientWickExpression) (U : Ultrafilter I)
    (D : ℕ → ℕ) (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (x : ℕ → ℝ) : ℝ :=
  wickLinearEval (primitiveListCovariance ιs U (D ∘ E.idx) (fun j => B (E.idx j))) (fun j => x (E.idx j)) E.terms

variable (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals ιs U D B ν)

include hD hB hν
theorem AmbientWickExpression.exists_L2 (E : AmbientWickExpression) :
    ∃ v : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ,
      (v : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] E.eval ιs U D B ∧
      Tendsto (fun i => ‖E.physical ιs D B i‖) (U : Filter I) (𝓝 ‖v‖) :=
  ambient_wickLinear_norm_limit ιs U D hD B hB ν E.idx (hν E.J E.idx) E.terms

theorem AmbientWickExpression.dist_limit (E F : AmbientWickExpression)
    (v w : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)
    (hv : (v : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] E.eval ιs U D B)
    (hw : (w : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] F.eval ιs U D B) :
    Tendsto (fun i => dist (E.physical ιs D B i) (F.physical ιs D B i))
      (U : Filter I) (𝓝 (dist v w)) := by
  let iL : E.J → E.J ⊕ F.J := Sum.inl
  let iR : F.J → E.J ⊕ F.J := Sum.inr
  let a := Sum.elim E.idx F.idx
  let K := primitiveListCovariance ιs U (D ∘ a) (fun j => B (a j))
  have hv' : (v : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
      (fun x => wickLinearEval K (fun j => x (a j)) (wickTermsMap iL E.terms)) := by
    filter_upwards [hv] with x hx
    rw [hx,wickLinearEval_map]
    rfl
  have hw' : (w : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
      (fun x => wickLinearEval K (fun j => x (a j)) (wickTermsMap iR F.terms)) := by
    filter_upwards [hw] with x hx
    rw [hx,wickLinearEval_map]
    rfl
  have h := ambient_wickLinear_dist_limit ιs U D hD B hB ν a (hν _ a)
    (wickTermsMap iL E.terms) (wickTermsMap iR F.terms) v w hv' hw'
  simp only [canonicalWickLinear_map] at h
  exact h

theorem AmbientWickExpression.phase_tendsto (E : AmbientWickExpression)
    (v : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)
    (hv : (v : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] E.eval ιs U D B)
    (t : ℝ) :
    Tendsto (fun i => ∫ x, smoothPhase t (E.physical ιs D B i x) ∂std (ιs i))
      (U : Filter I) (𝓝 (∫ x, smoothPhase t (v x) ∂(ν : Measure (ℕ → ℝ)))) := by
  let f := E.idx
  let K := primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j))
  let g : (ℕ → ℝ) → EuclideanSpace ℝ E.J := fun x => toLp 2 (fun j => x (f j))
  let p (z : EuclideanSpace ℝ E.J) := smoothPhase t (wickLinearEval K z.ofLp E.terms)
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)
  have hp0 : Continuous (fun z : EuclideanSpace ℝ E.J => wickLinearEval K z.ofLp E.terms) :=
    continuous_wickLinearEval_comp _ _ (fun _ => by fun_prop) _
  have hp : Continuous p := by unfold p smoothPhase; fun_prop
  have hmap : ((ν : Measure (ℕ → ℝ)).map g) = multivariateGaussian 0 (Matrix.of K) :=
    hν E.J f
  have he : (∫ x, smoothPhase t (v x) ∂(ν : Measure (ℕ → ℝ))) =
      ∫ z, p z ∂multivariateGaussian 0 (Matrix.of K) := by
    calc
      _ = ∫ x, p (g x) ∂(ν : Measure (ℕ → ℝ)) := by
        apply integral_congr_ae
        filter_upwards [hv] with x hx
        exact congrArg (smoothPhase t) hx
      _ = _ := by rw [← integral_map hg.measurable.aemeasurable hp.aestronglyMeasurable, hmap]
  rw [he]
  exact primitiveWickLinear_phase_tendsto ιs U (D ∘ f) (fun j => hD (f j))
    (fun j => B (f j)) (fun j => hB (f j)) E.terms t

end Green17.SymmetricChaos
end

-- Green17/PrimitiveCoordinateIndependence.lean
section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory
namespace Green17.SymmetricChaos

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable (U : Ultrafilter I) (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιs (D j))
variable (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals ιs U D B ν)

include hν

theorem primitiveCoordinateLaws : HasGaussianCoordinateLaws ν (primitiveListCovariance ιs U D B) :=
  hν

theorem primitiveCoordinateLaws_indep_groups {T : Type} {S : T → Type}
    (f : ∀ t, S t → ℕ)
    (hz : ∀ t t', t ≠ t' → ∀ (a : S t) (b : S t'),
      primitiveListCovariance ιs U D B (f t a) (f t' b) = 0) :
    iIndepFun (fun t (x : ℕ → ℝ) j => x (f t j)) (ν : Measure (ℕ → ℝ)) := by
  apply gaussianCoordinateLaws_indep_groups ν (primitiveListCovariance ιs U D B)
    (primitiveCoordinateLaws ιs U D B ν hν) ?_ f hz
  intro g
  exact primitive_covariance_posSemidef ιs U (D ∘ g) (fun j => B (g j))

end Green17.SymmetricChaos
end

-- Green17/PrimitiveFiniteForm.lean
section
open Filter MeasureTheory WithLp
open scoped BigOperators InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable (U : Ultrafilter ℕ)
variable (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]

 
structure PrimitiveFiniteForm where
  J : Type
  [finiteJ : Fintype J]
  [decidableJ : DecidableEq J]
  D : J → ℕ
  pos : ∀ j, 0 < D j
  B : ∀ j, GradeFamilies ιn (D j)
  primitive : ∀ j, gradeClass ιn U (D j) (B j) ∈
    (HilbertUltra.decomposables (lowerGradeGenerators ιn U (D j)))ᗮ
  terms : WickLinearCombination J

instance (x : PrimitiveFiniteForm U ιn) : Fintype x.J := x.finiteJ
instance (x : PrimitiveFiniteForm U ιn) : DecidableEq x.J := x.decidableJ

noncomputable def PrimitiveFiniteForm.physical (F : PrimitiveFiniteForm U ιn) (i : ℕ) :
    (ιn i → ℝ) →₂[std (ιn i)] ℝ :=
  canonicalWickLinear ιn F.D F.B i F.terms

noncomputable def PrimitiveFiniteForm.zero : PrimitiveFiniteForm U ιn where
  J := Fin 0
  D := Fin.elim0
  pos := fun j => Fin.elim0 j
  B := fun j => Fin.elim0 j
  primitive := fun j => Fin.elim0 j
  terms := []

theorem PrimitiveFiniteForm.zero_physical (i : ℕ) :
    (PrimitiveFiniteForm.zero U ιn).physical U ιn i = 0 := by
  rfl

noncomputable def PrimitiveFiniteForm.add (F G : PrimitiveFiniteForm U ιn) : PrimitiveFiniteForm U ιn where
  J := F.J ⊕ G.J
  D := Sum.elim F.D G.D
  pos := fun j => match j with
    | .inl j => F.pos j
    | .inr j => G.pos j
  B := joinedFamilies ιn F.D G.D F.B G.B
  primitive := fun j => match j with
    | .inl j => F.primitive j
    | .inr j => G.primitive j
  terms := wickTermsMap Sum.inl F.terms ++ wickTermsMap Sum.inr G.terms

theorem PrimitiveFiniteForm.add_physical (F G : PrimitiveFiniteForm U ιn) (i : ℕ) :
    (F.add U ιn G).physical U ιn i = F.physical U ιn i + G.physical U ιn i := by
  unfold PrimitiveFiniteForm.physical PrimitiveFiniteForm.add
  rw [canonicalWickLinear_append,canonicalWickLinear_map,canonicalWickLinear_map]
  rfl

noncomputable def PrimitiveFiniteForm.smul (c : ℝ) (F : PrimitiveFiniteForm U ιn) : PrimitiveFiniteForm U ιn :=
  {F with terms := F.terms.map fun (a,L) => (c*a,L)}

theorem canonicalWickLinear_smul_terms {J I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (D : J → ℕ) (B : ∀ j, GradeFamilies ιs (D j)) (i : I) (c : ℝ) (L : WickLinearCombination J) :
    canonicalWickLinear ιs D B i (L.map fun (a,W) => (c*a,W)) =
      c • canonicalWickLinear ιs D B i L := by
  induction L with
  | nil => simp only [List.map_nil,canonicalWickLinear,smul_zero]
  | cons h L ih =>
    obtain ⟨a,W⟩ := h
    simp only [List.map_cons,canonicalWickLinear,ih,smul_add,mul_smul]

theorem PrimitiveFiniteForm.smul_physical (c : ℝ) (F : PrimitiveFiniteForm U ιn) (i : ℕ) :
    (F.smul U ιn c).physical U ιn i = c • F.physical U ιn i := by
  exact canonicalWickLinear_smul_terms ιn F.D F.B i c F.terms

theorem canonicalListWick_ofFn {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]
    (D : J → ℕ) (A : ∀ j, (Fin (D j) → ι) → ℝ)
    (m : ℕ) (e : Fin m ≃ J) :
    canonicalListWickL2 D A (List.ofFn e) = canonicalWickL2 D A := by
  let b : Fin (List.ofFn e).length ≃ Fin m := finCongr List.length_ofFn
  have hb (j : Fin (List.ofFn e).length) : (List.ofFn e).get j = e (b j) := by simp [b, Fin.ext_iff]
  unfold canonicalListWickL2
  rw [← canonicalWickL2_equiv_to (b.trans e)]
  exact canonicalWickL2_degrees_congr (fun j => congrArg D (hb j)) _ _
    (fun j => transportArray_label A (hb j))

noncomputable def PrimitiveTreeLayout.asForm {d : ℕ} (L : PrimitiveTreeLayout U ιn d) :
    PrimitiveFiniteForm U ιn where
  J := L.J
  D := L.D
  pos := L.pos
  B := L.B
  primitive := L.primitive
  terms := [(1,List.ofFn (Fintype.equivFin L.J).symm)]

theorem PrimitiveTopTree.asForm_physical {d : ℕ} (T : PrimitiveTopTree U ιn d) (i : ℕ) :
    ((T.layout U ιn).asForm U ιn).physical U ιn i = chaosL2 (((T.family U ιn).val i).val.ofLp) := by
  rw [PrimitiveTopTree.chaosL2_eq_layout U ιn T i]
  unfold PrimitiveFiniteForm.physical PrimitiveTreeLayout.asForm
  simp only [canonicalWickLinear,one_smul,add_zero,canonicalListWick_ofFn]

end Green17.SymmetricChaos
end
