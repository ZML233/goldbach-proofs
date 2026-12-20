import Conjectures.BenGreen.BinaryStepCount.Pack021
import Conjectures.BenGreen.BinaryStepCount.Pack026

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/PrimitiveGradeFlatten.lean
section
open WithLp Filter
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

noncomputable def symmetrizeFamilies {d : ℕ}
    (X : HilbertUltra.boundedFamilies (fun i => EuclideanSpace ℝ (Fin d → ιs i))) :
    HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d) :=
  ⟨fun i => ⟨toLp 2 (symmetrize (X.val i).ofLp),symmetric_symmetrize _⟩,by
    obtain ⟨C,hC⟩ := X.property
    refine ⟨C,fun i => ?_⟩
    change ‖toLp 2 (symmetrize (X.val i).ofLp)‖ ≤ C
    rw [← wordNorm_eq_toLp_norm]
    refine (wordNorm_symmetrize_le _).trans ?_
    rw [wordNorm_eq_toLp_norm]
    exact hC i⟩

theorem primitive_grade_tendsto_flatten_zero (U : Ultrafilter I) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (X : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (p+q)))
    (hX : HilbertUltra.familyClass _ U X ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (p+q)))ᗮ) :
    Tendsto (fun i => ‖flatten (X.val i).val.ofLp‖) (U : Filter I) (𝓝 0) := by
  obtain ⟨C,hC⟩ := X.property
  have hw : ∀ i, wordNorm (X.val i).val.ofLp ≤ C := by
    intro i
    rw [wordNorm_eq_toLp_norm]
    exact hC i
  apply tendsto_flatten_zero_of_tensorPairings U _ (fun i => (X.val i).property) C hw
  intro B D
  let b := symmetrizeFamilies ιs B
  let d := symmetrizeFamilies ιs D
  let Y := concatFamilies ιs b d
  have hY : HilbertUltra.familyClass _ U Y ∈ lowerGradeGenerators ιs U (p+q) :=
    ⟨p,q,rfl,hp,hq,b,d,rfl⟩
  have hz := HilbertUltra.primitive_inner_generator_zero _ hX hY
  have h := HilbertUltra.tendsto_inner_familyClass _ U Y X
  rw [hz] at h
  convert h using 1
  funext i
  have hA : Symmetric (X.val i).val.ofLp := (X.val i).property
  have h' : ⟪Y.val i,X.val i⟫_ℝ =
      wordPairing (X.val i).val.ofLp
        (symmetrize (appendTensor (symmetrize (B.val i).ofLp) (symmetrize (D.val i).ofLp))) := by
    change inner ℝ (toLp 2 _) ((X.val i).val) = _
    rw [real_inner_comm,PiLp.inner_apply]
    simp only [Real.inner_apply,wordPairing]
    rfl
  rw [h']
  simp only [wordPairing_symmetrize_right hA,wordPairing_appendTensor_symmetrize_blocks hA]

end Green17.SymmetricChaos
end

-- Green17/LiteralBlockSplit.lean
section
open Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open Green17.Flattening

def piCutEquiv {X ι : Type*} (P : X → Prop) [DecidablePred P] :
    (X → ι) ≃ ({x // P x} → ι) × ({x // ¬P x} → ι) where
  toFun f := (fun x => f x.val, fun x => f x.val)
  invFun fg x := if h : P x then fg.1 ⟨x,h⟩ else fg.2 ⟨x,h⟩
  left_inv f := by funext x; by_cases h : P x <;> simp [h]
  right_inv fg := by ext x <;> simp [x.property]

abbrev prefixPred {q d : ℕ} (P : Fin (q+d) → Prop) (i : Fin q) :=
  P (finSumFinEquiv (Sum.inl i : Fin q ⊕ Fin d))

abbrev suffixPred {q d : ℕ} (P : Fin (q+d) → Prop) (j : Fin d) :=
  P (finSumFinEquiv (Sum.inr j : Fin q ⊕ Fin d))

def sumCutEquiv {q d : ℕ} (P : Fin (q+d) → Prop) :
    {z : Fin q ⊕ Fin d // P (finSumFinEquiv z)} ≃ {k : Fin (q+d) // P k} :=
  finSumFinEquiv.subtypeEquiv (fun _ => Iff.rfl)

def appendRestricted {q d : ℕ} {ι : Type*}
    (P : Fin (q+d) → Prop)
    (u : {i : Fin q // prefixPred P i} → ι)
    (v : {j : Fin d // suffixPred P j} → ι) :
    {k : Fin (q+d) // P k} → ι := fun k =>
  match (sumCutEquiv P).symm k with
  | ⟨Sum.inl i, h⟩ => u ⟨i,h⟩
  | ⟨Sum.inr j, h⟩ => v ⟨j,h⟩

theorem appendRestricted_restrict {q d : ℕ} {ι : Type*}
    (P : Fin (q+d) → Prop) (u : Fin q → ι) (v : Fin d → ι) :
    appendRestricted P (fun i => u i.val) (fun j => v j.val) =
      fun k => appendWord u v k.val := by
  funext k
  obtain ⟨⟨z,hz⟩,rfl⟩ := (sumCutEquiv P).surjective k
  have hk : ((sumCutEquiv P) ⟨z,hz⟩).val = finSumFinEquiv z := rfl
  unfold appendRestricted
  rw [Equiv.symm_apply_apply]
  change _ = appendWord u v (((sumCutEquiv P) ⟨z,hz⟩).val)
  rw [hk]
  cases z <;> simp only [appendWord, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr]

theorem flatten_of_block_cut {q d : ℕ} {ι : Type*}
    (P : Fin (q+d) → Prop) [DecidablePred P]
    (T : (Fin (q+d) → ι) → ℝ)
    (F : ({k // P k} → ι) → ℝ) (G : ({k // ¬P k} → ι) → ℝ)
    (hT : ∀ x, T x = F (fun k => x k.val) * G (fun k => x k.val)) :
    flatten (p := q) (r := d) T =
      reindexMatrix (piCutEquiv (prefixPred P)) (piCutEquiv (suffixPred P))
        (kroneckerReal (Matrix.of fun u v => F (appendRestricted P u v))
          (Matrix.of fun u v => G (appendRestricted (fun k => ¬P k) u v))) := by
  funext u v
  change T (appendWord u v) =
    F (appendRestricted P (fun i => u i.val) (fun j => v j.val)) *
      G (appendRestricted (fun k => ¬P k) (fun i => u i.val) (fun j => v j.val))
  rw [appendRestricted_restrict, appendRestricted_restrict, hT]

def labeledWordEquiv {X J ι : Type*} (tag : X → J) :
    (X → ι) ≃ ((j : J) → ({x // tag x = j} → ι)) where
  toFun f j x := f x.val
  invFun f x := f (tag x) ⟨x,rfl⟩
  left_inv f := rfl
  right_inv f := by
    funext j x
    rcases x with ⟨x,h⟩
    subst j
    rfl

def labeledTensor {X J ι : Type*} [Fintype J] (tag : X → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (z : X → ι) : ℝ :=
  ∏ j, F j (fun x => z x.val)

noncomputable def arrayNorm {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] (F : (X → ι) → ℝ) : ℝ :=
  Real.sqrt (∑ z, F z ^ 2)

theorem arrayNorm_labeledTensor {X J ι : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Fintype ι]
    (tag : X → J) (F : (j : J) → ({x // tag x = j} → ι) → ℝ) :
    arrayNorm (labeledTensor tag F) = ∏ j, arrayNorm (F j) := by
  classical
  unfold arrayNorm
  rw [← Real.sqrt_prod]
  · congr 1
    rw [Fintype.prod_sum]
    apply Fintype.sum_equiv (labeledWordEquiv tag)
    intro z
    unfold labeledTensor
    rw [Finset.prod_pow]
    rfl
  · exact fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)

abbrev otherTag {X J : Type*} (tag : X → J) (j : J) :
    {x // tag x ≠ j} → {k // k ≠ j} := fun x => ⟨tag x.val,x.property⟩

def remainingFactor {X J ι : Type*} [Fintype J] [DecidableEq J]
    (tag : X → J) (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (j : J)
    (z : {x // tag x ≠ j} → ι) : ℝ :=
  ∏ k : {k // k ≠ j}, F k.val (fun x => z ⟨x.val, x.property.trans_ne k.property⟩)

theorem labeledTensor_at_block {X J ι : Type*} [Fintype J] [DecidableEq J]
    (tag : X → J) (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (j : J) (z : X → ι) :
    labeledTensor tag F z = F j (fun x => z x.val) * remainingFactor tag F j (fun x => z x.val) := by
  unfold labeledTensor remainingFactor
  have hh := Finset.prod_subtype_eq_prod_filter (s := (Finset.univ : Finset J))
    (p := fun k => k ≠ j) (fun k => F k (fun x => z x.val))
  simp only [Finset.subtype_univ, Finset.filter_ne'] at hh
  rw [hh]
  exact (Finset.mul_prod_erase (s := Finset.univ) (f := fun k => F k (fun x => z x.val))
    (Finset.mem_univ j)).symm

noncomputable def leftBlockMatrix {q d : ℕ} {ι : Type*} (P : Fin (q+d) → Prop)
    (F : ({k // P k} → ι) → ℝ) :
    Matrix ({i : Fin q // prefixPred P i} → ι) ({j : Fin d // suffixPred P j} → ι) ℝ :=
  Matrix.of fun u v => F (appendRestricted P u v)

noncomputable def middleBlockMatrix {q d : ℕ} {ι : Type*} (P : Fin (q+d) → Prop)
    [DecidablePred P] (A : (Fin d → ι) → ℝ) :
    Matrix ({j : Fin d // suffixPred P j} → ι) ({j : Fin d // ¬suffixPred P j} → ι) ℝ :=
  Matrix.of fun u v => A ((piCutEquiv (suffixPred P)).symm (u,v))

theorem fullFixed_eq_three_matrix {q d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P]
    (A : (Fin d → ι) → ℝ) (T : (Fin (q+d) → ι) → ℝ) (σ : Equiv.Perm (Fin (q+d)))
    (F : ({k // P k} → ι) → ℝ) (G : ({k // ¬P k} → ι) → ℝ)
    (hT : ∀ z, T (z ∘ σ) = F (fun k => z k.val) * G (fun k => z k.val))
    (u : Fin q → ι) :
    fullFixed A T σ u =
      (leftBlockMatrix P F * middleBlockMatrix P A * (leftBlockMatrix (fun k => ¬P k) G)ᵀ)
        ((piCutEquiv (prefixPred P)) u).1 ((piCutEquiv (prefixPred P)) u).2 := by
  classical
  unfold fullFixed
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (piCutEquiv (suffixPred P))
  intro w
  simp only [leftBlockMatrix, middleBlockMatrix, Matrix.of_apply]
  rw [hT]
  have hw : (piCutEquiv (suffixPred P)).symm
      (((piCutEquiv (suffixPred P)) w).1, ((piCutEquiv (suffixPred P)) w).2) = w :=
    (piCutEquiv (suffixPred P)).symm_apply_apply w
  rw [hw]
  change _ = F (appendRestricted P (fun i => u i.val) (fun j => w j.val)) * A w *
    G (appendRestricted (fun k => ¬P k) (fun i => u i.val) (fun j => w j.val))
  rw [appendRestricted_restrict, appendRestricted_restrict]
  ring

theorem wordNorm_fullFixed_eq_hs_three {q d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P]
    (A : (Fin d → ι) → ℝ) (T : (Fin (q+d) → ι) → ℝ) (σ : Equiv.Perm (Fin (q+d)))
    (F : ({k // P k} → ι) → ℝ) (G : ({k // ¬P k} → ι) → ℝ)
    (hT : ∀ z, T (z ∘ σ) = F (fun k => z k.val) * G (fun k => z k.val)) :
    wordNorm (fullFixed A T σ) =
      hsNorm (leftBlockMatrix P F * middleBlockMatrix P A * (leftBlockMatrix (fun k => ¬P k) G)ᵀ) := by
  classical
  unfold wordNorm hsNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piCutEquiv (prefixPred P)) _ _
    (fun u => congrArg (· ^ 2) (fullFixed_eq_three_matrix P A T σ F G hT u))

theorem hsNorm_middleBlock {q d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P] (A : (Fin d → ι) → ℝ) :
    hsNorm (middleBlockMatrix P A) = wordNorm A := by
  unfold hsNorm wordNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piCutEquiv (suffixPred P)).symm _ _ (fun _ => rfl)

def appendRestrictedEquiv {q d : ℕ} {ι : Type*} (P : Fin (q+d) → Prop) :
    (({i : Fin q // prefixPred P i} → ι) × ({j : Fin d // suffixPred P j} → ι)) ≃
      ({k : Fin (q+d) // P k} → ι) where
  toFun uv := appendRestricted P uv.1 uv.2
  invFun f :=
    (fun i => f (sumCutEquiv P ⟨Sum.inl i.val,i.property⟩),
      fun j => f (sumCutEquiv P ⟨Sum.inr j.val,j.property⟩))
  left_inv uv := by
    apply Prod.ext <;> funext i <;> simp only [appendRestricted,Equiv.symm_apply_apply]
  right_inv f := by
    funext k
    obtain ⟨⟨z,hz⟩,rfl⟩ := (sumCutEquiv P).surjective k
    simp only [appendRestricted,Equiv.symm_apply_apply]
    cases z <;> rfl

theorem hsNorm_leftBlock {q d : ℕ} {ι : Type*} [Fintype ι] (P : Fin (q+d) → Prop)
    [DecidablePred P] (F : ({k // P k} → ι) → ℝ) :
    hsNorm (leftBlockMatrix P F) = arrayNorm F := by
  unfold hsNorm arrayNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (appendRestrictedEquiv P) _ _ (fun _ => rfl)

theorem norm_fullFixed_eq_bound_of_cut {q d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P]
    (A : (Fin d → ι) → ℝ) (T : (Fin (q+d) → ι) → ℝ) (σ : Equiv.Perm (Fin (q+d)))
    (F : ({k // P k} → ι) → ℝ) (G : ({k // ¬P k} → ι) → ℝ)
    (hT : ∀ z, T (z ∘ σ) = F (fun k => z k.val) * G (fun k => z k.val)) :
    ‖chaosL2 (fullFixed A T σ)‖ ≤ Real.sqrt (q.factorial : ℝ) *
      (‖leftBlockMatrix P F‖ * ‖middleBlockMatrix P A‖ * arrayNorm G) := by
  apply (norm_chaosL2_le _).trans
  rw [wordNorm_fullFixed_eq_hs_three P A T σ F G hT]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (hsNorm_contraction_le _ _).trans ?_
  rw [hsNorm_leftBlock (fun k => ¬P k) G]
  exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (Real.sqrt_nonneg _)

theorem arrayNorm_relabel {X Y ι : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype ι] (e : X ≃ Y) (F : (X → ι) → ℝ) :
    arrayNorm (fun u : Y → ι => F (u ∘ e)) = arrayNorm F := by
  unfold arrayNorm
  congr 1
  exact Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl ι)) _ _ (fun _ => rfl)

def otherFiberEquiv {X J : Type*} (tag : X → J) (j : J) (k : {k // k ≠ j}) :
    {x // tag x = k.val} ≃ {x : {x // tag x ≠ j} // otherTag tag j x = k} where
  toFun x := ⟨⟨x.val, x.property.trans_ne k.property⟩, Subtype.ext x.property⟩
  invFun x := ⟨x.val.val, congrArg Subtype.val x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem arrayNorm_remainingFactor {X J ι : Type*} [Fintype X] [DecidableEq X]
    [Fintype J] [DecidableEq J] [Fintype ι]
    (tag : X → J) (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (j : J) :
    arrayNorm (remainingFactor tag F j) = ∏ k : {k // k ≠ j}, arrayNorm (F k.val) := by
  let G (k : {k // k ≠ j}) (u : {x : {x // tag x ≠ j} // otherTag tag j x = k} → ι) :=
    F k.val (u ∘ otherFiberEquiv tag j k)
  have h : remainingFactor tag F j = labeledTensor (otherTag tag j) G := rfl
  rw [h,arrayNorm_labeledTensor]
  exact Finset.prod_congr rfl (fun k _ => arrayNorm_relabel (otherFiberEquiv tag j k) _)

theorem unmatched_slot_split {q d : ℕ} {J : Type*} (hd : 0 < d)
    (tag : Fin (q+d) → J)
    (hun : ¬ ∃ j, ∀ x, tag x = j ↔ suffixSlot (q := q) (r := d) x) :
    ∃ j, (∃ i : Fin d, suffixPred (fun x => tag x = j) i) ∧
      ((∃ i : Fin q, prefixPred (fun x => tag x = j) i) ∨
       (∃ i : Fin d, ¬suffixPred (fun x => tag x = j) i)) := by
  classical
  let i : Fin d := ⟨0,hd⟩
  let j := tag (finSumFinEquiv (Sum.inr i : Fin q ⊕ Fin d))
  refine ⟨j,⟨i,rfl⟩,?_⟩
  by_contra! h
  apply hun
  refine ⟨j,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective x
  cases z with
  | inl v => exact iff_of_false (h.1 v) (suffixSlot_not_inl v)
  | inr w => exact iff_of_true (h.2 w) (suffixSlot_inr w)

theorem tendsto_fullFixed_labeled_unmatched {S J : Type*}
    [Fintype J] [DecidableEq J] {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {q d : ℕ} (hd : 0 < d)
    {A : (s : S) → (Fin d → ι s) → ℝ} {T : (s : S) → (Fin (q+d) → ι s) → ℝ}
    (σ : Equiv.Perm (Fin (q+d))) (tag : Fin (q+d) → J)
    (F : (s : S) → (j : J) → ({x // tag x = j} → ι s) → ℝ)
    (hT : ∀ s z, T s (z ∘ σ) = labeledTensor tag (F s) z)
    (hun : ¬ ∃ j, ∀ x, tag x = j ↔ suffixSlot (q := q) (r := d) x)
    {CA : ℝ} (hCA : 0 ≤ CA) (CF : J → ℝ) (hCF : ∀ j, 0 ≤ CF j)
    (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA)
    (hf : ∀ᶠ s in l, ∀ j, arrayNorm (F s j) ≤ CF j)
    (hopOld : ∀ j, (∃ i : Fin q, prefixPred (fun x => tag x = j) i) →
      (∃ i : Fin d, suffixPred (fun x => tag x = j) i) →
      Tendsto (fun s => ‖leftBlockMatrix (fun x => tag x = j) (F s j)‖) l (𝓝 0))
    (hopNew : ∀ j, (∃ i : Fin d, suffixPred (fun x => tag x = j) i) →
      (∃ i : Fin d, ¬suffixPred (fun x => tag x = j) i) →
      Tendsto (fun s => ‖middleBlockMatrix (fun x => tag x = j) (A s)‖) l (𝓝 0)) :
    Tendsto (fun s => ‖chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0) := by
  obtain ⟨j,hi,ho | hj⟩ := unmatched_slot_split hd tag hun
  · let R : ℝ := ∏ k : {k // k ≠ j}, CF k.val
    have ht := ((hopOld j ho hi).mul (tendsto_const_nhds (x := CA*R))).const_mul
      (Real.sqrt (q.factorial : ℝ))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [zero_mul,mul_zero] using ht)
    filter_upwards [ha,hf] with s hs hsF
    let P (x : Fin (q+d)) := tag x = j
    have hp : ∀ z, T s (z ∘ σ) =
        F s j (fun k : {x // P x} => z k.val) *
          remainingFactor tag (F s) j (fun k => z k.val) :=
      fun z => (hT s z).trans (labeledTensor_at_block tag (F s) j z)
    apply (norm_fullFixed_eq_bound_of_cut P _ _ _ (F s j) (remainingFactor tag (F s) j) hp).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul
    · exact (opNorm_le_hsNorm _).trans ((hsNorm_middleBlock P (A s)).le.trans hs)
    · rw [arrayNorm_remainingFactor]
      exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => hsF _)
    · exact Real.sqrt_nonneg _
    · exact hCA
  · let R : ℝ := ∏ k : {k // k ≠ j}, CF k.val
    have ht := ((hopNew j hi hj).mul (tendsto_const_nhds (x := CF j*R))).const_mul
      (Real.sqrt (q.factorial : ℝ))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [zero_mul,mul_zero] using ht)
    filter_upwards [hf] with s hsF
    let P (x : Fin (q+d)) := tag x = j
    have hp : ∀ z, T s (z ∘ σ) =
        F s j (fun k : {x // P x} => z k.val) *
          remainingFactor tag (F s) j (fun k => z k.val) :=
      fun z => (hT s z).trans (labeledTensor_at_block tag (F s) j z)
    apply (norm_fullFixed_eq_bound_of_cut P _ _ _ (F s j) (remainingFactor tag (F s) j) hp).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [mul_comm ‖leftBlockMatrix P (F s j)‖, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul
    · exact (opNorm_le_hsNorm _).trans ((hsNorm_leftBlock P (F s j)).le.trans (hsF j))
    · rw [arrayNorm_remainingFactor]
      exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => hsF _)
    · exact Real.sqrt_nonneg _
    · exact hCF j

end Green17.SymmetricChaos
end

-- Green17/LiteralLayoutRelocation.lean
section
open Filter
open scoped BigOperators Topology Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos

variable {q d : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

abbrev EqualGrade (tag : Fin (q+d) → J) :=
  {j : J // Fintype.card {x // tag x = j} = d}

theorem block_compl_card (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    Fintype.card {x // tag x ≠ j.val} = q := by
  have h := Fintype.card_congr (Equiv.sumCompl (fun x => tag x = j.val))
  rw [Fintype.card_sum, Fintype.card_fin] at h
  have h' : Fintype.card {x // tag x = j.val} +
      Fintype.card {x // tag x ≠ j.val} = q+d := h
  rw [j.property] at h'
  omega

noncomputable def relocateBlock (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    CutPerm (fun x => tag x = j.val) (@suffixSlot q d) :=
  cutPermEquiv.symm
    ((Fintype.equivOfCardEq (j.property.trans (Fintype.card_fin d).symm)).trans suffixEquiv,
     (Fintype.equivOfCardEq ((block_compl_card tag j).trans (Fintype.card_fin q).symm)).trans prefixEquiv)

noncomputable def reloc (tag : Fin (q+d) → J) : EqualGrade tag → Equiv.Perm (Fin (q+d)) :=
  fun j => (relocateBlock tag j).val

theorem reloc_iff (tag : Fin (q+d) → J) (j : EqualGrade tag) (x : Fin (q+d)) :
    tag x = j.val ↔ suffixSlot (q := q) (r := d) (reloc tag j x) := (relocateBlock tag j).property x

theorem reloc_disjoint (hd : 0 < d) (tag : Fin (q+d) → J)
    {i j : EqualGrade tag} (hij : i ≠ j) (σ : Equiv.Perm (Fin (q+d))) :
    ¬ (WholeCut (reloc tag i) σ ∧ WholeCut (reloc tag j) σ) := by
  rintro ⟨hi,hj⟩
  let x : Fin (q+d) := σ.symm (finSumFinEquiv (Sum.inr (⟨0,hd⟩ : Fin d) : Fin q ⊕ Fin d))
  have hx : suffixSlot (q := q) (r := d) (σ x) := by
    change suffixSlot (σ (σ.symm (finSumFinEquiv (Sum.inr (⟨0,hd⟩ : Fin d) : Fin q ⊕ Fin d))))
    rw [Equiv.apply_symm_apply]
    exact suffixSlot_inr _
  have h₁ := (reloc_iff tag i x).mpr ((hi x).mpr hx)
  have h₂ := (reloc_iff tag j x).mpr ((hj x).mpr hx)
  exact hij (Subtype.ext (h₁.symm.trans h₂))

def permutedTag (tag : Fin (q+d) → J) (σ : Equiv.Perm (Fin (q+d))) : Fin (q+d) → J :=
  fun x => tag (σ.symm x)

def permutedFiber (tag : Fin (q+d) → J) (σ : Equiv.Perm (Fin (q+d))) (j : J) :
    {x // tag x = j} ≃ {x // permutedTag tag σ x = j} :=
  σ.subtypeEquiv fun x => by simp [permutedTag]

def permutedFactors {ι : Type*} {tag : Fin (q+d) → J}
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (σ : Equiv.Perm (Fin (q+d))) :
    (j : J) → ({x // permutedTag tag σ x = j} → ι) → ℝ :=
  fun j u => F j (u ∘ permutedFiber tag σ j)

omit [DecidableEq J] in
theorem labeledTensor_permute {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (σ : Equiv.Perm (Fin (q+d))) (z : Fin (q+d) → ι) :
    labeledTensor tag F (z ∘ σ) = labeledTensor (permutedTag tag σ) (permutedFactors F σ) z := by
  unfold labeledTensor permutedFactors
  rfl

theorem unmatched_no_label (tag : Fin (q+d) → J) (σ : Equiv.Perm (Fin (q+d)))
    (hσ : σ ∈ unmatchedPerms (reloc tag)) :
    ¬ ∃ j, ∀ x, permutedTag tag σ x = j ↔ suffixSlot (q := q) (r := d) x := by
  rintro ⟨j,hj⟩
  have e : {x // tag x = j} ≃ {x // suffixSlot (q := q) (r := d) x} :=
    (permutedFiber tag σ j).trans (Equiv.subtypeEquiv (Equiv.refl _) (fun x => hj x))
  have hc : Fintype.card {x // tag x = j} = d :=
    (Fintype.card_congr (e.trans suffixEquiv.symm)).trans (Fintype.card_fin d)
  let i : EqualGrade tag := ⟨j,hc⟩
  have hs : WholeCut (reloc tag i) σ := by
    intro x
    rw [← reloc_iff tag i]
    simpa [permutedTag, i] using hj (σ x)
  exact (Finset.mem_filter.mp hσ).2 ⟨i,hs⟩

noncomputable def matchedMap (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    {x // tag x = j.val} ≃ Fin d :=
  ((reloc tag j).subtypeEquiv (reloc_iff tag j)).trans suffixEquiv.symm

noncomputable def freeMap (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    {x // tag x ≠ j.val} ≃ Fin q :=
  ((reloc tag j).subtypeEquiv (fun x => not_congr (reloc_iff tag j x))).trans prefixEquiv.symm

theorem matchedMap_apply (tag : Fin (q+d) → J) (j : EqualGrade tag) (x : {x // tag x = j.val}) :
    finSumFinEquiv (Sum.inr (matchedMap tag j x) : Fin q ⊕ Fin d) = reloc tag j x.val := by
  have h := suffixEquiv.apply_symm_apply (((reloc tag j).subtypeEquiv (reloc_iff tag j)) x)
  exact congrArg Subtype.val h

theorem freeMap_apply (tag : Fin (q+d) → J) (j : EqualGrade tag) (x : {x // tag x ≠ j.val}) :
    finSumFinEquiv (Sum.inl (freeMap tag j x) : Fin q ⊕ Fin d) = reloc tag j x.val := by
  have h := prefixEquiv.apply_symm_apply
    (((reloc tag j).subtypeEquiv (fun x => not_congr (reloc_iff tag j x))) x)
  exact congrArg Subtype.val h

noncomputable def matchedFactor {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (w : Fin d → ι) : ℝ :=
  F j.val (w ∘ matchedMap tag j)

noncomputable def freeFactor {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (v : Fin q → ι) : ℝ :=
  remainingFactor tag F j.val (v ∘ freeMap tag j)

theorem labeledTensor_reloc {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (z : Fin (q+d) → ι) :
    labeledTensor tag F (z ∘ reloc tag j) =
      appendTensor (freeFactor tag F j) (matchedFactor tag F j) z := by
  rw [labeledTensor_at_block tag F j.val]
  have hfree : (fun k : {x // tag x ≠ j.val} => (z ∘ reloc tag j) k.val) =
      (appendWordEquiv.symm z).1 ∘ (freeMap tag j) := by
    funext k
    change z (reloc tag j k.val) = z (finSumFinEquiv (Sum.inl (freeMap tag j k)))
    rw [freeMap_apply]
  have hmatched : (fun k : {x // tag x = j.val} => (z ∘ reloc tag j) k.val) =
      (appendWordEquiv.symm z).2 ∘ (matchedMap tag j) := by
    funext k
    change z (reloc tag j k.val) = z (finSumFinEquiv (Sum.inr (matchedMap tag j k)))
    rw [matchedMap_apply]
  rw [hfree,hmatched]
  unfold appendTensor freeFactor matchedFactor
  exact mul_comm _ _

end Green17.SymmetricChaos
end

-- Green17/ArbitraryCutNorm.lean
section
open Filter Matrix WithLp
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos
open Green17.Flattening

 
def cutOrder {X : Type*} (P : X → Prop) [DecidablePred P] {p r : ℕ}
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x}) : Fin (p+r) ≃ X :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e f).trans (Equiv.sumCompl P))

@[simp] theorem cutOrder_inl {X : Type*} (P : X → Prop) [DecidablePred P] {p r : ℕ}
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x}) (i : Fin p) :
    cutOrder P e f (finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin r)) = (e i).val := by
  simp [cutOrder, Equiv.sumCompl]

@[simp] theorem cutOrder_inr {X : Type*} (P : X → Prop) [DecidablePred P] {p r : ℕ}
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x}) (i : Fin r) :
    cutOrder P e f (finSumFinEquiv (Sum.inr i : Fin p ⊕ Fin r)) = (f i).val := by
  simp [cutOrder, Equiv.sumCompl]

theorem appendWord_cutOrder {X ι : Type*} (P : X → Prop) [DecidablePred P] {p r : ℕ}
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x})
    (u : {x // P x} → ι) (v : {x // ¬P x} → ι) :
    (appendWord (u ∘ e) (v ∘ f)) ∘ (cutOrder P e f).symm = (piCutEquiv P).symm (u,v) := by
  funext x
  obtain ⟨y,rfl⟩ := (cutOrder P e f).surjective x
  obtain ⟨z,rfl⟩ := (finSumFinEquiv (m := p) (n := r)).surjective y
  cases z with
  | inl i =>
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [cutOrder_inl]
    simp [appendWord, piCutEquiv, (e i).property]
  | inr i =>
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [cutOrder_inr]
    simp [appendWord, piCutEquiv, (f i).property]

def arbitraryCutMatrix {X ι : Type*} (P : X → Prop) [DecidablePred P]
    (A : (X → ι) → ℝ) :
    Matrix ({x // P x} → ι) ({x // ¬P x} → ι) ℝ :=
  Matrix.of fun u v => A ((piCutEquiv P).symm (u,v))

theorem arbitraryCutMatrix_reindex {X ι : Type*} (P : X → Prop) [DecidablePred P]
    {p r : ℕ} (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x})
    (A : (X → ι) → ℝ) :
    arbitraryCutMatrix P A =
      reindexMatrix (Equiv.arrowCongr e.symm (Equiv.refl ι))
        (Equiv.arrowCongr f.symm (Equiv.refl ι))
        (flatten (p := p) (r := r) (fun z => A (z ∘ (cutOrder P e f).symm))) := by
  funext u v
  change A ((piCutEquiv P).symm (u,v)) =
    A ((appendWord (u ∘ e) (v ∘ f)) ∘ (cutOrder P e f).symm)
  rw [appendWord_cutOrder]

theorem arbitraryCutMatrix_norm {X ι : Type*} (P : X → Prop) [DecidablePred P]
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {p r : ℕ} (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x})
    (A : (X → ι) → ℝ) :
    ‖arbitraryCutMatrix P A‖ =
      ‖flatten (p := p) (r := r) (fun z => A (z ∘ (cutOrder P e f).symm))‖ := by
  rw [arbitraryCutMatrix_reindex P e f A, opNorm_reindex]

theorem arbitraryCutMatrix_norm_of_symmetric {X ι : Type*} (P : X → Prop) [DecidablePred P]
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {p r : ℕ} (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x})
    (g : Fin (p+r) ≃ X) (A : (Fin (p+r) → ι) → ℝ) (hA : Symmetric A) :
    ‖arbitraryCutMatrix P (fun z => A (z ∘ g))‖ = ‖flatten (p := p) (r := r) A‖ := by
  rw [arbitraryCutMatrix_norm P e f]
  have h : (fun z => A ((z ∘ (cutOrder P e f).symm) ∘ g)) = A := by
    funext z
    exact hA z (g.trans (cutOrder P e f).symm)
  rw [h]

 
theorem primitive_tendsto_arbitraryCut
    {I X : Type*} [Fintype X] [DecidableEq X]
    (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) (P : X → Prop) [DecidablePred P]
    {p r d : ℕ} (hp : 0 < p) (hr : 0 < r) (hd : p+r=d)
    (e : Fin p ≃ {x // P x}) (f : Fin r ≃ {x // ¬P x}) (g : Fin d ≃ X)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ) :
    Tendsto (fun i => ‖arbitraryCutMatrix P (fun z => (A.val i).val.ofLp (z ∘ g))‖)
      (U : Filter I) (𝓝 0) := by
  subst d
  have hn := primitive_grade_tendsto_flatten_zero ιs U hp hr A hA
  convert hn using 1
  funext i
  exact arbitraryCutMatrix_norm_of_symmetric P e f g (A.val i).val.ofLp (A.val i).property

 
theorem primitive_tendsto_middleBlock
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {q d : ℕ} (P : Fin (q+d) → Prop) [DecidablePred P]
    (ha : ∃ i : Fin d, suffixPred P i) (hb : ∃ i : Fin d, ¬suffixPred P i)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ) :
    Tendsto (fun i => ‖middleBlockMatrix P (A.val i).val.ofLp‖) (U : Filter I) (𝓝 0) := by
  let Q : Fin d → Prop := suffixPred P
  let p := Fintype.card {x : Fin d // Q x}
  let r := Fintype.card {x : Fin d // ¬Q x}
  have hp : 0 < p := Fintype.card_pos_iff.mpr (by rcases ha with ⟨a,ha⟩; exact ⟨⟨a,ha⟩⟩)
  have hr : 0 < r := Fintype.card_pos_iff.mpr (by rcases hb with ⟨b,hb⟩; exact ⟨⟨b,hb⟩⟩)
  have hd : p + r = d := by
    have h := Fintype.card_congr (Equiv.sumCompl Q)
    simpa [p,r,Fintype.card_sum] using h
  let e : Fin p ≃ {x // Q x} := Fintype.equivOfCardEq (Fintype.card_fin p)
  let f : Fin r ≃ {x // ¬Q x} := Fintype.equivOfCardEq (Fintype.card_fin r)
  have hn := primitive_tendsto_arbitraryCut ιs U Q hp hr hd e f (Equiv.refl _) A hA
  convert hn using 1
  funext i
  rfl

end Green17.SymmetricChaos
end

-- Green17/ArbitraryLabeledWickStep.lean
section
open Filter
open scoped BigOperators Topology Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos

 
theorem tendsto_primitive_mul_literal_labeled {S J : Type*} [Fintype J] [DecidableEq J]
    {l : Filter S} {ι : S → Type*} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    {q d : ℕ} (hd : 0 < d)
    (tag : Fin (q+d) → J)
    (F : (s : S) → (j : J) → ({x // tag x = j} → ι s) → ℝ)
    {A : (s : S) → (Fin d → ι s) → ℝ} (hA : ∀ s, Symmetric (A s))
    {CA : ℝ} (hCA : 0 ≤ CA) (CF : J → ℝ) (hCF : ∀ j, 0 ≤ CF j)
    (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA)
    (hf : ∀ᶠ s in l, ∀ j, arrayNorm (F s j) ≤ CF j)
    (hopProper : ∀ r : Fin (min d (q+d)+1), 0 < r.val → r.val < d →
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0))
    (hopOld : ∀ (σ : Equiv.Perm (Fin (q+d))) j,
      (∃ i : Fin q, prefixPred (fun x => permutedTag tag σ x = j) i) →
      (∃ i : Fin d, suffixPred (fun x => permutedTag tag σ x = j) i) →
      Tendsto (fun s => ‖leftBlockMatrix (fun x => permutedTag tag σ x = j)
        (permutedFactors (F s) σ j)‖) l (𝓝 0))
    (hopNew : ∀ (σ : Equiv.Perm (Fin (q+d))) j,
      (∃ i : Fin d, suffixPred (fun x => permutedTag tag σ x = j) i) →
      (∃ i : Fin d, ¬suffixPred (fun x => permutedTag tag σ x = j) i) →
      Tendsto (fun s => ‖middleBlockMatrix (fun x => permutedTag tag σ x = j)
        (A s)‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (symmetrize (labeledTensor tag (F s))) r) -
      (chaosL2 (appendTensor (A s) (labeledTensor tag (F s))) +
        wholeContributionL2 (A s) (freeFactor tag (F s)) (matchedFactor tag (F s)))‖)
      l (𝓝 0) := by
  let T := fun s => labeledTensor tag (F s)
  have ht : ∀ᶠ s in l, wordNorm (T s) ≤ ∏ j, CF j := by
    filter_upwards [hf] with s hs
    change arrayNorm (labeledTensor tag (F s)) ≤ _
    rw [arrayNorm_labeledTensor]
    exact Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) (fun j _ => hs j)
  apply tendsto_primitive_mul_labeled_top_of_unmatched hd hA ha ht (reloc tag)
    (fun s => freeFactor tag (F s)) (fun s => matchedFactor tag (F s))
    (fun h σ => reloc_disjoint hd tag h σ) (fun s j v => labeledTensor_reloc tag (F s) j v)
    hopProper
  intro σ hσ
  refine tendsto_fullFixed_labeled_unmatched hd σ (permutedTag tag σ)
    (fun s => permutedFactors (F s) σ) (fun s z => labeledTensor_permute tag (F s) σ z)
    (unmatched_no_label tag σ hσ) hCA CF hCF ha ?_ (hopOld σ) (hopNew σ)
  filter_upwards [hf] with s hs j
  change arrayNorm (fun u => F s j (u ∘ permutedFiber tag σ j)) ≤ CF j
  rw [arrayNorm_relabel (permutedFiber tag σ j)]
  exact hs j

end Green17.SymmetricChaos
end

-- Green17/OldBlockPrimitiveCut.lean
section
open Filter Matrix WithLp
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos
open Green17.Flattening

abbrev PrefixFiber {q d : ℕ} (P : Fin (q+d) → Prop) := {i : Fin q // prefixPred P i}
abbrev SuffixFiber {q d : ℕ} (P : Fin (q+d) → Prop) := {j : Fin d // suffixPred P j}

def restrictedSlotEquiv {q d : ℕ} (P : Fin (q+d) → Prop) :
    PrefixFiber P ⊕ SuffixFiber P ≃ {k // P k} :=
  Equiv.subtypeSum.symm.trans (sumCutEquiv P)

def restrictedSlotOrder {q d p r : ℕ} (P : Fin (q+d) → Prop)
    (e : Fin p ≃ PrefixFiber P) (f : Fin r ≃ SuffixFiber P) :
    Fin (p+r) ≃ {k // P k} :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e f).trans (restrictedSlotEquiv P))

theorem appendRestricted_relabel {q d p r : ℕ} {ι : Type*} (P : Fin (q+d) → Prop)
    (e : Fin p ≃ PrefixFiber P) (f : Fin r ≃ SuffixFiber P)
    (u : PrefixFiber P → ι) (v : SuffixFiber P → ι) :
    appendRestricted P u v =
      (appendWord (u ∘ e) (v ∘ f)) ∘ (restrictedSlotOrder P e f).symm := by
  funext k
  obtain ⟨z,rfl⟩ := (restrictedSlotEquiv P).surjective k
  cases z with
  | inl i =>
    have h : restrictedSlotOrder P e f (finSumFinEquiv (Sum.inl (e.symm i) : Fin p ⊕ Fin r)) =
        restrictedSlotEquiv P (Sum.inl i) := by simp [restrictedSlotOrder]
    simp only [appendRestricted, restrictedSlotEquiv, Equiv.trans_apply, Equiv.symm_apply_apply] 
    change u i = appendWord (u ∘ e) (v ∘ f) ((restrictedSlotOrder P e f).symm
      (restrictedSlotEquiv P (Sum.inl i)))
    rw [← h, Equiv.symm_apply_apply]
    simp [appendWord]
  | inr j =>
    have h : restrictedSlotOrder P e f (finSumFinEquiv (Sum.inr (f.symm j) : Fin p ⊕ Fin r)) =
        restrictedSlotEquiv P (Sum.inr j) := by simp [restrictedSlotOrder]
    simp only [appendRestricted, restrictedSlotEquiv, Equiv.trans_apply, Equiv.symm_apply_apply] 
    change v j = appendWord (u ∘ e) (v ∘ f) ((restrictedSlotOrder P e f).symm
      (restrictedSlotEquiv P (Sum.inr j)))
    rw [← h, Equiv.symm_apply_apply]
    simp [appendWord]

theorem leftBlockMatrix_reindex {q d p r : ℕ} {ι : Type*} (P : Fin (q+d) → Prop)
    (e : Fin p ≃ PrefixFiber P) (f : Fin r ≃ SuffixFiber P)
    (A : ({k // P k} → ι) → ℝ) :
    leftBlockMatrix P A =
      reindexMatrix (Equiv.arrowCongr e.symm (Equiv.refl ι))
        (Equiv.arrowCongr f.symm (Equiv.refl ι))
        (flatten (p := p) (r := r) (fun z => A (z ∘ (restrictedSlotOrder P e f).symm))) := by
  funext u v
  change A (appendRestricted P u v) =
    A ((appendWord (u ∘ e) (v ∘ f)) ∘ (restrictedSlotOrder P e f).symm)
  rw [appendRestricted_relabel]

theorem leftBlockMatrix_norm_of_symmetric {q d p r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin (q+d) → Prop) [DecidablePred P]
    (e : Fin p ≃ PrefixFiber P) (f : Fin r ≃ SuffixFiber P)
    (g : Fin (p+r) ≃ {k // P k}) (A : (Fin (p+r) → ι) → ℝ) (hA : Symmetric A) :
    ‖leftBlockMatrix P (fun z => A (z ∘ g))‖ = ‖flatten (p := p) (r := r) A‖ := by
  rw [leftBlockMatrix_reindex P e f, opNorm_reindex]
  have h : (fun z => A ((z ∘ (restrictedSlotOrder P e f).symm) ∘ g)) = A := by
    funext z
    exact hA z (g.trans (restrictedSlotOrder P e f).symm)
  rw [h]

 
theorem primitive_tendsto_leftBlock
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {q d D : ℕ} (P : Fin (q+d) → Prop) [DecidablePred P]
    (ha : ∃ i : Fin q, prefixPred P i) (hb : ∃ i : Fin d, suffixPred P i)
    (g : Fin D ≃ {k // P k})
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) D))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U D))ᗮ) :
    Tendsto (fun i => ‖leftBlockMatrix P (fun z => (A.val i).val.ofLp (z ∘ g))‖)
      (U : Filter I) (𝓝 0) := by
  let p := Fintype.card (PrefixFiber P)
  let r := Fintype.card (SuffixFiber P)
  have hp : 0 < p := Fintype.card_pos_iff.mpr (by rcases ha with ⟨a,ha⟩; exact ⟨⟨a,ha⟩⟩)
  have hr : 0 < r := Fintype.card_pos_iff.mpr (by rcases hb with ⟨b,hb⟩; exact ⟨⟨b,hb⟩⟩)
  have hcard := Fintype.card_congr ((restrictedSlotEquiv P).trans g.symm)
  have hd : p + r = D := by simpa [p,r,Fintype.card_sum] using hcard
  let e : Fin p ≃ PrefixFiber P := Fintype.equivOfCardEq (Fintype.card_fin p)
  let f : Fin r ≃ SuffixFiber P := Fintype.equivOfCardEq (Fintype.card_fin r)
  subst D
  have hn := primitive_grade_tendsto_flatten_zero ιs U hp hr A hA
  convert hn using 1
  funext i
  exact leftBlockMatrix_norm_of_symmetric P e f g (A.val i).val.ofLp (A.val i).property

end Green17.SymmetricChaos
end

-- Green17/PrimitiveWickRecurrence.lean
section
open Filter WithLp
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos

theorem primitive_tendsto_transport_flatten
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {d p r : ℕ} (hs : d = p+r) (hp : 0 < p) (hr : 0 < r)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ) :
    Tendsto (fun i => ‖flatten (transportArray hs (A.val i).val.ofLp)‖)
      (U : Filter I) (𝓝 0) := by
  subst d
  exact primitive_grade_tendsto_flatten_zero ιs U hp hr A hA

def literalPrimitiveFactor
    {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] {N : ℕ}
    (tag : Fin N → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (j : J) (z : {x // tag x = j} → ιs i) : ℝ :=
  ((B j).val i).val.ofLp (z ∘ enum j)

 
theorem primitive_wick_step
    {I J : Type*} [Fintype J] [DecidableEq J]
    (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {q d : ℕ} (hd : 0 < d)
    (tag : Fin (q+d) → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    let F := literalPrimitiveFactor ιs tag D enum B
    let a := fun i => (A.val i).val.ofLp
    Tendsto (fun i => ‖(∑ r, productTermL2 (a i) (symmetrize (labeledTensor tag (F i))) r) -
      (chaosL2 (appendTensor (a i) (labeledTensor tag (F i))) +
        wholeContributionL2 (a i) (freeFactor tag (F i)) (matchedFactor tag (F i)))‖)
      (U : Filter I) (𝓝 0) := by
  classical
  dsimp only
  obtain ⟨M,hM⟩ := A.property
  choose N hN using (fun j => (B j).property)
  refine tendsto_primitive_mul_literal_labeled hd tag (literalPrimitiveFactor ιs tag D enum B)
    (fun i => (A.val i).property) (CA := max M 0) (le_max_right _ _)
    (fun j => max (N j) 0) (fun j => le_max_right _ _) ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun i => by
      rw [wordNorm_eq_toLp_norm]
      exact (hM i).trans (le_max_left _ _)
  · exact Filter.Eventually.of_forall fun i j => by
      unfold literalPrimitiveFactor
      rw [arrayNorm_relabel (enum j)]
      change wordNorm ((B j).val i).val.ofLp ≤ _
      rw [wordNorm_eq_toLp_norm]
      exact (hN j i).trans (le_max_left _ _)
  · intro r hr hrd
    exact primitive_tendsto_transport_flatten ιs U (leftSize r) (by omega) hr A hA
  · intro σ j ho hi
    let e := (enum j).trans (permutedFiber tag σ j)
    exact primitive_tendsto_leftBlock ιs U (fun x => permutedTag tag σ x = j)
      ho hi e (B j) (hB j)
  · intro σ j ho hi
    exact primitive_tendsto_middleBlock ιs U (fun x => permutedTag tag σ x = j) ho hi A hA

end Green17.SymmetricChaos
end

-- Green17/PrimitiveWickShorter.lean
section
open Filter WithLp
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos

 
theorem primitive_wick_step_shorter
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {d e : ℕ} (he : e < d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ)
    (T : ∀ i, (Fin e → ιs i) → ℝ) (C : ℝ)
    (ht : ∀ᶠ i in (U : Filter I), wordNorm (T i) ≤ C) :
    Tendsto (fun i =>
      ‖(∑ r : Fin (min d e + 1), productTermL2 (A.val i).val.ofLp (symmetrize (T i)) r) -
        chaosL2 (appendTensor (A.val i).val.ofLp (T i))‖) (U : Filter I) (𝓝 0) := by
  classical
  let P : Finset (Fin (min d e+1)) := Finset.univ.erase 0
  obtain ⟨C₀,hC₀⟩ := A.property
  have ha : ∀ᶠ i in (U : Filter I), wordNorm (A.val i).val.ofLp ≤ C₀ :=
    Filter.Eventually.of_forall fun i => by
      rw [wordNorm_eq_toLp_norm]
      exact hC₀ i
  have ht' : ∀ᶠ i in (U : Filter I), wordNorm (symmetrize (T i)) ≤ C :=
    ht.mono fun i h => (wordNorm_symmetrize_le _).trans h
  have hh := tendsto_product_minus_survivors
    (A := fun i => (A.val i).val.ofLp) (B := fun i => symmetrize (T i)) ha ht' P
    (fun r hr => Or.inl (by
      have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
      have hr0' : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
      have hrd : r.val ≤ e := (Nat.lt_succ_iff.mp r.isLt).trans (min_le_right d e)
      exact primitive_tendsto_transport_flatten ιs U (leftSize r) (by omega) (by omega) A hA))
  have hp : (Finset.univ \ P) = ({0} : Finset (Fin (min d e+1))) := by
    ext r
    simp [P]
  convert hh using 1
  funext i
  rw [hp, Finset.sum_singleton, productTerm_zero, chaosL2_appendTensor_symmetrize_right]

end Green17.SymmetricChaos
end

-- Green17/WickResidualLabels.lean
section
open WithLp Filter MeasureTheory
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos

variable {J : Type*} [Fintype J] [DecidableEq J] {q d : ℕ}

noncomputable def residualTag (tag : Fin (q+d) → J) (j : EqualGrade tag) :
    Fin q → {k // k ≠ j.val} :=
  fun x => otherTag tag j.val ((freeMap tag j).symm x)

noncomputable def residualFiber (tag : Fin (q+d) → J) (j : EqualGrade tag)
    (k : {k // k ≠ j.val}) :
    {x // tag x = k.val} ≃ {x : Fin q // residualTag tag j x = k} :=
  (otherFiberEquiv tag j.val k).trans <|
    (freeMap tag j).subtypeEquiv (fun x => by simp [residualTag])

noncomputable def residualFactor {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (k : {k // k ≠ j.val})
    (u : {x : Fin q // residualTag tag j x = k} → ι) : ℝ :=
  F k.val (u ∘ residualFiber tag j k)

 
theorem freeFactor_eq_labeledResidual {ι : Type*} (tag : Fin (q+d) → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ)
    (j : EqualGrade tag) (v : Fin q → ι) :
    freeFactor tag F j v = labeledTensor (residualTag tag j) (residualFactor tag F j) v := by
  unfold freeFactor remainingFactor labeledTensor residualFactor
  apply Finset.prod_congr rfl
  intro k _
  congr 1

theorem symmetric_reenumerate {ι : Type*} {D E : ℕ} (h : D=E)
    (g : Fin D ≃ Fin E) (A : (Fin D → ι) → ℝ) (hA : Symmetric A)
    (w : Fin E → ι) : A (w ∘ g) = transportArray h A w := by
  subst E
  exact hA w g

theorem matchedFactor_literalPrimitive
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)]
    (tag : Fin (q+d) → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (j : EqualGrade tag) (h : D j.val=d) :
    matchedFactor tag (literalPrimitiveFactor ιs tag D enum B i) j =
      transportArray h ((B j.val).val i).val.ofLp := by
  funext w
  change ((B j.val).val i).val.ofLp (w ∘ (enum j.val).trans (matchedMap tag j)) =
    transportArray h ((B j.val).val i).val.ofLp w
  exact symmetric_reenumerate h _ _ ((B j.val).val i).property w

 
theorem tendsto_primitiveCovariance
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)]
    (U : Ultrafilter I) {D : ℕ}
    (A B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) D)) :
    Tendsto (fun i => (D.factorial : ℝ) *
      ∑ w, (A.val i).val.ofLp w * (B.val i).val.ofLp w) (U : Filter I)
      (𝓝 ((D.factorial : ℝ) * ⟪HilbertUltra.familyClass _ U A, HilbertUltra.familyClass _ U B⟫_ℝ)) := by
  have h := (HilbertUltra.tendsto_inner_familyClass _ U A B).const_mul (D.factorial : ℝ)
  convert h using 1
  funext i
  congr 1
  change (∑ w, (A.val i).val.ofLp w * (B.val i).val.ofLp w) =
    ⟪(A.val i).val, (B.val i).val⟫_ℝ
  rw [PiLp.inner_apply]
  simp [Real.inner_apply, mul_comm]

 
theorem integral_chaos_posDegree_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (hD : 0 < D) (A : (Fin D → ι) → ℝ) :
    (∫ x, chaos A x ∂HermiteProduct.std ι) = 0 := by
  have hf := integral_chaos_mul_different_degrees (Nat.ne_of_gt hD) A
    (fun _ : Fin 0 → ι => (1:ℝ))
  calc
    _ = ∫ x, chaos A x * chaos (d := 0) (fun _ : Fin 0 → ι => (1:ℝ)) x
      ∂HermiteProduct.std ι := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change chaos A x = chaos A x * chaos (d := 0) (fun _ : Fin 0 → ι => (1:ℝ)) x
        rw [chaos_zero_const, mul_one]
    _ = _ := hf

end Green17.SymmetricChaos
end

-- Green17/WickFreshLabel.lean
section
open WithLp
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {J : Type*} {d e : ℕ}

def freshTag (tag : Fin e → J) (x : Fin (d+e)) : Unit ⊕ J :=
  Sum.elim (fun _ : Fin d => Sum.inl ()) (fun i => Sum.inr (tag i))
    (finSumFinEquiv.symm x)

@[simp] theorem freshTag_left (tag : Fin e → J) (i : Fin d) :
    freshTag tag (finSumFinEquiv (Sum.inl i : Fin d ⊕ Fin e)) = Sum.inl () := by
  simp [freshTag]

@[simp] theorem freshTag_right (tag : Fin e → J) (i : Fin e) :
    freshTag tag (finSumFinEquiv (Sum.inr i : Fin d ⊕ Fin e)) = Sum.inr (tag i) := by
  simp [freshTag]

noncomputable def freshFiber (tag : Fin e → J) :
    Fin d ≃ {x : Fin (d+e) // freshTag tag x = Sum.inl ()} :=
  Equiv.ofBijective
    (fun i => ⟨finSumFinEquiv (Sum.inl i : Fin d ⊕ Fin e), freshTag_left tag i⟩)
    ⟨by
      intro i j h
      exact Sum.inl.inj (finSumFinEquiv.injective (congrArg Subtype.val h)), by
      intro x
      obtain ⟨z,hz⟩ := finSumFinEquiv.surjective x.val
      cases z with
      | inl i => exact ⟨i, Subtype.ext hz⟩
      | inr i => have h := x.property; rw [← hz, freshTag_right] at h; cases h⟩

noncomputable def retainedFiber (tag : Fin e → J) (j : J) :
    {i // tag i = j} ≃ {x : Fin (d+e) // freshTag tag x = Sum.inr j} :=
  Equiv.ofBijective
    (fun i => ⟨finSumFinEquiv (Sum.inr i.val : Fin d ⊕ Fin e), by rw [freshTag_right, i.property]⟩)
    ⟨by
      intro i j h
      exact Subtype.ext (Sum.inr.inj (finSumFinEquiv.injective (congrArg Subtype.val h))), by
      intro x
      obtain ⟨z,hz⟩ := finSumFinEquiv.surjective x.val
      cases z with
      | inl i => have h := x.property; rw [← hz, freshTag_left] at h; cases h
      | inr i =>
        have h := x.property
        rw [← hz, freshTag_right] at h
        exact ⟨⟨i, Sum.inr.inj h⟩, Subtype.ext hz⟩⟩

noncomputable def freshFactors {ι : Type*} (tag : Fin e → J)
    (A : (Fin d → ι) → ℝ) (B : (j : J) → ({x // tag x = j} → ι) → ℝ) :
    (j : Unit ⊕ J) → ({x : Fin (d+e) // freshTag tag x = j} → ι) → ℝ
  | .inl () => fun f => A (f ∘ freshFiber tag)
  | .inr j => fun f => B j (f ∘ retainedFiber tag j)

theorem appendTensor_eq_labeledFresh {ι : Type*} [Fintype J]
    (tag : Fin e → J) (A : (Fin d → ι) → ℝ)
    (B : (j : J) → ({x // tag x = j} → ι) → ℝ) :
    appendTensor A (labeledTensor tag B) = labeledTensor (freshTag tag) (freshFactors tag A B) := by
  funext z
  obtain ⟨⟨u,v⟩,rfl⟩ := appendWordEquiv.surjective z
  change appendTensor A (labeledTensor tag B) (appendWord u v) = _
  rw [appendTensor_appendWord]
  conv_rhs => rw [labeledTensor, Fintype.prod_sum_type]
  change A u * (∏ j, B j (fun x => v x.val)) =
    (∏ j : Unit, freshFactors tag A B (Sum.inl j) (fun x => appendWord u v x.val)) *
    ∏ j, freshFactors tag A B (Sum.inr j) (fun x => appendWord u v x.val)
  simp only [Fintype.prod_unique]
  congr 1
  · change A u = A (fun i => appendWord u v (finSumFinEquiv (Sum.inl i : Fin d ⊕ Fin e)))
    congr 1
    funext i
    simp [appendWord]
  · apply Finset.prod_congr rfl
    intro j _
    change B j (fun x => v x.val) =
      B j (fun x => appendWord u v (finSumFinEquiv (Sum.inr x.val : Fin d ⊕ Fin e)))
    congr 1
    funext x
    simp [appendWord]

end Green17.SymmetricChaos
end

-- Green17/WickLayoutIndependence.lean
section
open WithLp MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {J : Type*} {ι : Type*} {N M : ℕ}

theorem chaos_slotPermutation [Fintype ι] [DecidableEq ι]
    (T : (Fin N → ι) → ℝ) (σ : Equiv.Perm (Fin N)) (x : ι → ℝ) :
    chaos (fun z => T (z ∘ σ)) x = chaos T x := by
  unfold chaos
  calc
    _ = ∑ u, T (u ∘ σ) * HermiteProduct.raw (multiplicity (u ∘ σ)) x := by
      apply Finset.sum_congr rfl
      intro u _
      rw [multiplicity_comp]
    _ = _ := sum_wordPerm (fun u => T u * HermiteProduct.raw (multiplicity u) x) σ

theorem chaosL2_slotPermutation [Fintype ι] [DecidableEq ι]
    (T : (Fin N → ι) → ℝ) (σ : Equiv.Perm (Fin N)) :
    chaosL2 (fun z => T (z ∘ σ)) = chaosL2 T := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (fun z => T (z ∘ σ)), chaosL2_coefficients_ae T]
    with x h₁ h₂
  rw [h₁,h₂,chaos_slotPermutation]

theorem ofFiberEquiv_on_fiber {X Y J : Type*} {tag : X → J} {tag' : Y → J}
    (h : ∀ j, {x // tag x = j} ≃ {y // tag' y = j}) (j : J)
    (x : {x // tag x = j}) :
    Equiv.ofFiberEquiv h x.val = (h j x).val := by
  rcases x with ⟨x,hx⟩
  subst j
  rfl

def literalTensorOfArrays [Fintype J]
    (tag : Fin N → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    (Fin N → ι) → ℝ :=
  labeledTensor tag (fun j z => A j (z ∘ enum j))

theorem literalTensorOfArrays_reindex [Fintype J]
    (tag : Fin N → J) (tag' : Fin M → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (enum' : ∀ j, Fin (D j) ≃ {x // tag' x = j})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) (z : Fin M → ι) :
    literalTensorOfArrays tag D enum A
      (z ∘ Equiv.ofFiberEquiv (fun j => (enum j).symm.trans (enum' j))) =
    literalTensorOfArrays tag' D enum' A z := by
  unfold literalTensorOfArrays labeledTensor
  apply Finset.prod_congr rfl
  intro j _
  apply congrArg (A j)
  funext k
  change z (Equiv.ofFiberEquiv (fun j => (enum j).symm.trans (enum' j)) (enum j k).val) =
    z (enum' j k).val
  rw [ofFiberEquiv_on_fiber (fun j => (enum j).symm.trans (enum' j)) j (enum j k)]
  simp

 
theorem chaosL2_literalTensor_layout [Fintype J] [Fintype ι] [DecidableEq ι]
    (tag : Fin N → J) (tag' : Fin M → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (enum' : ∀ j, Fin (D j) ≃ {x // tag' x = j})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    chaosL2 (literalTensorOfArrays tag D enum A) = chaosL2 (literalTensorOfArrays tag' D enum' A) := by
  let e := Equiv.ofFiberEquiv (fun j => (enum j).symm.trans (enum' j))
  have hn : N=M := by simpa using (Fintype.card_congr e)
  subst M
  have h : (fun z => literalTensorOfArrays tag D enum A (z ∘ e)) =
      literalTensorOfArrays tag' D enum' A := by
    funext z
    exact literalTensorOfArrays_reindex tag tag' D enum enum' A z
  rw [← h, chaosL2_slotPermutation]

end Green17.SymmetricChaos
end

-- Green17/CanonicalWickTensor.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {J ι : Type*} [Fintype J]

abbrev WickTotalSlots (D : J → ℕ) := Fintype.card (Σ j, Fin (D j))

noncomputable def canonicalWickTag (D : J → ℕ) (i : Fin (WickTotalSlots D)) : J :=
  ((Fintype.equivFin (Σ j, Fin (D j))).symm i).fst

noncomputable def canonicalWickFiber (D : J → ℕ) (j : J) :
    Fin (D j) ≃ {i // canonicalWickTag D i = j} :=
  let e := Fintype.equivFin (Σ j, Fin (D j))
  Equiv.ofBijective (fun k => ⟨e ⟨j,k⟩, by
    change (e.symm (e ⟨j,k⟩)).fst = j
    rw [e.symm_apply_apply]⟩)
    ⟨by
      intro a b h
      have hs := e.injective (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2, by
      intro x
      obtain ⟨⟨j',k⟩,hk⟩ := e.surjective x.val
      have hs : j' = j := by
        have ht := x.property
        change (e.symm x.val).fst = j at ht
        rwa [← hk, e.symm_apply_apply] at ht
      subst j'
      exact ⟨k, Subtype.ext hk⟩⟩

noncomputable def canonicalWickArray (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) : (Fin (WickTotalSlots D) → ι) → ℝ :=
  literalTensorOfArrays (canonicalWickTag D) D (canonicalWickFiber D) A

variable [Fintype ι] [DecidableEq ι]

noncomputable def canonicalWickL2 (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  chaosL2 (canonicalWickArray D A)

theorem chaosL2_literalTensor_eq_canonical {N : ℕ} (tag : Fin N → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    chaosL2 (literalTensorOfArrays tag D enum A) = canonicalWickL2 D A :=
  chaosL2_literalTensor_layout tag (canonicalWickTag D) D enum (canonicalWickFiber D) A

theorem canonicalWickL2_mean_nonempty (D : J → ℕ) (A : ∀ j, (Fin (D j) → ι) → ℝ)
    (hpos : ∃ j, 0 < D j) :
    (∫ x, (canonicalWickL2 D A : (ι → ℝ) → ℝ) x ∂std ι) = 0 := by
  obtain ⟨j,hj⟩ := hpos
  have hd : 0 < WickTotalSlots D := Fintype.card_pos_iff.mpr ⟨⟨j,⟨0,hj⟩⟩⟩
  exact (integral_congr_ae (chaosL2_coefficients_ae _)).trans
    (integral_chaos_posDegree_zero hd _)

end Green17.SymmetricChaos
end
