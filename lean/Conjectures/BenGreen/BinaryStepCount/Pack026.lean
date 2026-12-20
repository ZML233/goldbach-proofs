import Conjectures.BenGreen.BinaryStepCount.Pack017
import Conjectures.BenGreen.BinaryStepCount.Pack021

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/KroneckerOpNorm.lean
section
open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator
namespace Green17.Flattening
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def kroneckerReal (A : Matrix I J ℝ) (B : Matrix K L ℝ) :
    Matrix (I × K) (J × L) ℝ := fun i j => A i.1 j.1 * B i.2 j.2

theorem sum_mulVec_sq_le [DecidableEq J] (A : Matrix I J ℝ) (x : J → ℝ) :
    (∑ i, (A *ᵥ x) i ^ 2) ≤ ‖A‖^2 * ∑ j, x j ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (toLp 2 x)) 2
  change ‖toLp 2 (A *ᵥ x)‖ ^ 2 ≤ (‖A‖ * ‖toLp 2 x‖)^2 at h
  rw [mul_pow] at h
  simpa only [PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using h

omit [Fintype I] [Fintype K] in
theorem kroneckerReal_mulVec_components (A : Matrix I J ℝ) (B : Matrix K L ℝ)
    (x : J × L → ℝ) (i : I) (k : K) :
    ((kroneckerReal A B) *ᵥ x) (i,k) =
      (A *ᵥ fun j => (B *ᵥ fun l => x (j,l)) k) i := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => by simp only [kroneckerReal]; ring)

theorem sum_kronecker_mulVec_sq_le [DecidableEq J] [DecidableEq L] (A : Matrix I J ℝ) (B : Matrix K L ℝ) (x : J × L → ℝ) :
    (∑ i, ((kroneckerReal A B) *ᵥ x) i ^ 2) ≤ (‖A‖ * ‖B‖)^2 * ∑ j, x j ^ 2 := by
  let z (j : J) (k : K) := (B *ᵥ fun l => x (j,l)) k
  calc
    _ = ∑ k : K, ∑ i : I, (A *ᵥ fun j => z j k) i ^ 2 := by
      rw [Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl
        (fun i _ => congrArg (· ^ 2) (kroneckerReal_mulVec_components A B x i k)))
    _ ≤ ∑ k : K, ‖A‖^2 * ∑ j : J, z j k ^ 2 :=
      Finset.sum_le_sum (fun k _ => sum_mulVec_sq_le A (fun j => z j k))
    _ = ‖A‖^2 * ∑ j : J, ∑ k : K, z j k ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ‖A‖^2 * ∑ j : J, ‖B‖ ^ 2 * ∑ l : L, x (j,l) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => sum_mulVec_sq_le B (fun l => x (j,l))))
        (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, ← mul_pow, Fintype.sum_prod_type]

theorem opNorm_kroneckerReal_le [DecidableEq J] [DecidableEq L] (A : Matrix I J ℝ) (B : Matrix K L ℝ) :
    ‖kroneckerReal A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun x => ?_)
  obtain ⟨u,rfl⟩ := (WithLp.equiv 2 (J × L → ℝ)).symm.surjective x
  have h := sum_kronecker_mulVec_sq_le A B u
  have h' : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := I × K) (n := J × L)).trans
      LinearMap.toContinuousLinearMap (kroneckerReal A B) (toLp 2 u)‖ ^ 2 ≤
      (‖A‖ * ‖B‖ * ‖toLp 2 u‖)^2 := by
    change ‖toLp 2 ((kroneckerReal A B) *ᵥ u)‖^2 ≤ (‖A‖ * ‖B‖ * ‖toLp 2 u‖)^2
    rw [mul_pow]
    simpa only [PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using h
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) h'

end Green17.Flattening
end

-- Green17/WholeBlockContraction.lean
section
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {X : Type*} {P Q : X → Prop} [DecidablePred P] [DecidablePred Q]

abbrev CutPerm (P Q : X → Prop) :=
  {g : Equiv.Perm X // ∀ x, P x ↔ Q (g x)}

omit [DecidablePred P] [DecidablePred Q] in
theorem cutPerm_not (g : CutPerm P Q) : ∀ x, ¬ P x ↔ ¬ Q (g.val x) :=
  fun x => not_congr (g.property x)

def cutPermEquiv : CutPerm P Q ≃
    ({x // P x} ≃ {x // Q x}) × ({x // ¬P x} ≃ {x // ¬Q x}) where
  toFun g := (g.val.subtypeEquiv g.property, g.val.subtypeEquiv (cutPerm_not g))
  invFun ef := ⟨Equiv.subtypeCongr ef.1 ef.2, fun x => by
    by_cases hx : P x
    · have h : Q (Equiv.subtypeCongr ef.1 ef.2 x) := by
        simp only [Equiv.subtypeCongr, Equiv.trans_apply,
          Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply, Sum.map_inl]
        exact (ef.1 ⟨x,hx⟩).property
      exact iff_of_true hx h
    · have h : ¬ Q (Equiv.subtypeCongr ef.1 ef.2 x) := by
        simp only [Equiv.subtypeCongr, Equiv.trans_apply,
          Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCongr_apply, Sum.map_inr]
        exact (ef.2 ⟨x,hx⟩).property
      exact iff_of_false hx h⟩
  left_inv g := by
    apply Subtype.ext
    ext x
    by_cases hx : P x
    · simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hx]
    · simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hx]
  right_inv ef := by
    apply Prod.ext
    · ext x
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos x.property]
    · ext x
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg x.property]

theorem card_cutPerm [Fintype X] [DecidableEq X]
    (e : {x // P x} ≃ {x // Q x}) (f : {x // ¬P x} ≃ {x // ¬Q x}) :
    Fintype.card (CutPerm P Q) =
      (Fintype.card {x // P x}).factorial * (Fintype.card {x // ¬P x}).factorial := by
  rw [Fintype.card_congr cutPermEquiv, Fintype.card_prod, Fintype.card_equiv e, Fintype.card_equiv f]

theorem whole_block_factor {q r : ℕ} :
    slotFactor 0 q r * ((r.factorial : ℝ) * (q.factorial : ℝ)) / ((q+r).factorial : ℝ) =
      (r.factorial : ℝ) := by
  unfold slotFactor
  simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul]
  have hNat := Nat.add_choose_mul_factorial_mul_factorial q r
  have h : ((q+r).choose r : ℝ) * (q.factorial : ℝ) * (r.factorial : ℝ) =
      ((q+r).factorial : ℝ) := by exact_mod_cast hNat
  have hh : ((q+r).factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hh, ← h]
  ring

section Standard
def suffixSlot {q r : ℕ} (x : Fin (q+r)) : Prop :=
  ∃ i : Fin r, finSumFinEquiv (Sum.inr i : Fin q ⊕ Fin r) = x

instance suffixSlot_decidable {q r : ℕ} : DecidablePred (@suffixSlot q r) := by
  unfold suffixSlot
  infer_instance

@[simp] theorem suffixSlot_inr {q r : ℕ} (i : Fin r) :
    suffixSlot (q := q) (finSumFinEquiv (Sum.inr i)) := ⟨i,rfl⟩

@[simp] theorem suffixSlot_not_inl {q r : ℕ} (i : Fin q) :
    ¬ suffixSlot (r := r) (finSumFinEquiv (Sum.inl i)) := by
  rintro ⟨j,h⟩
  exact Sum.inr_ne_inl (finSumFinEquiv.injective h)

noncomputable def suffixEquiv {q r : ℕ} :
    Fin r ≃ {x : Fin (q+r) // suffixSlot (q := q) (r := r) x} :=
  Equiv.ofBijective (fun i => ⟨finSumFinEquiv (Sum.inr i), suffixSlot_inr i⟩)
    ⟨fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective (congrArg Subtype.val h)),
      fun ⟨_,i,hi⟩ => ⟨i, Subtype.ext hi⟩⟩

noncomputable def prefixEquiv {q r : ℕ} :
    Fin q ≃ {x : Fin (q+r) // ¬ suffixSlot (q := q) (r := r) x} :=
  Equiv.ofBijective (fun i => ⟨finSumFinEquiv (Sum.inl i), suffixSlot_not_inl i⟩) (by
    constructor
    · intro i j h
      exact Sum.inl.inj (finSumFinEquiv.injective (congrArg Subtype.val h))
    · intro y
      obtain ⟨j,hj⟩ := finSumFinEquiv.surjective y.val
      cases j with
      | inl j => exact ⟨j, Subtype.ext hj⟩
      | inr j => exact False.elim (y.property ⟨j,hj⟩))

theorem standardCut_card {q r : ℕ} :
    Fintype.card (CutPerm (@suffixSlot q r) (@suffixSlot q r)) = r.factorial * q.factorial := by
  let p := @suffixSlot q r
  calc
    _ = Fintype.card (Equiv.Perm {x // p x} × Equiv.Perm {x // ¬ p x}) :=
      Fintype.card_congr (cutPermEquiv (P := p) (Q := p))
    _ = _ := by
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm]
      have hh := Fintype.card_congr (suffixEquiv (q := q) (r := r))
      have hk := Fintype.card_congr (prefixEquiv (q := q) (r := r))
      simp only [Fintype.card_fin] at hh hk
      change _ = r.factorial * q.factorial
      have h₁ : Fintype.card {x // p x} = r := hh.symm
      have h₂ : Fintype.card {x // ¬ p x} = q := hk.symm
      rw [h₁,h₂]
end Standard

section Whole
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def splitPerm {q r : ℕ} (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin (q+r)) :=
  Equiv.permCongr finSumFinEquiv (Equiv.sumCongr σ τ)

theorem splitPerm_suffix_iff {q r : ℕ} (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r))
    (x : Fin (q+r)) : suffixSlot (q := q) (r := r) x ↔ suffixSlot (q := q) (r := r) (splitPerm σ τ x) := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective x
  cases j <;> simp only [splitPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, suffixSlot_not_inl, suffixSlot_inr]

theorem splitPerm_injective {q r : ℕ} :
    Function.Injective (fun στ : Equiv.Perm (Fin q) × Equiv.Perm (Fin r) => splitPerm στ.1 στ.2) := by
  intro a b h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    have hi := congrArg (fun σ : Equiv.Perm (Fin (q+r)) =>
      σ (finSumFinEquiv (Sum.inl i))) h
    simp only [splitPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.sumCongr_apply, Sum.map_inl] at hi
    exact Sum.inl.inj (finSumFinEquiv.injective hi)
  · apply Equiv.ext
    intro i
    have hi := congrArg (fun σ : Equiv.Perm (Fin (q+r)) =>
      σ (finSumFinEquiv (Sum.inr i))) h
    simp only [splitPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.sumCongr_apply, Sum.map_inr] at hi
    exact Sum.inr.inj (finSumFinEquiv.injective hi)

noncomputable def standardCutPermEquiv {q r : ℕ} :
    Equiv.Perm (Fin q) × Equiv.Perm (Fin r) ≃ CutPerm (@suffixSlot q r) (@suffixSlot q r) :=
  Equiv.ofBijective (fun στ => ⟨splitPerm στ.1 στ.2, splitPerm_suffix_iff στ.1 στ.2⟩) (by
    have hi : Function.Injective (fun στ : Equiv.Perm (Fin q) × Equiv.Perm (Fin r) =>
        (⟨splitPerm στ.1 στ.2, splitPerm_suffix_iff στ.1 στ.2⟩ :
          CutPerm (@suffixSlot q r) (@suffixSlot q r))) :=
      fun _ _ h => splitPerm_injective (congrArg Subtype.val h)
    refine ⟨hi, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, ?_⟩ |>.2⟩
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin, standardCut_card, mul_comm])

omit [Fintype ι] [DecidableEq ι] in
theorem appendWord_splitPerm {q r : ℕ} (v : Fin q → ι) (w : Fin r → ι)
    (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)) :
    appendWord v w ∘ splitPerm σ τ = appendWord (v ∘ σ) (w ∘ τ) := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp [splitPerm, appendWord, Equiv.permCongr_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem appendTensor_appendWord {q r : ℕ}
    (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ) (v : Fin q → ι) (w : Fin r → ι) :
    appendTensor B C (appendWord v w) = B v * C w := by
  unfold appendTensor
  have h : appendWordEquiv (v,w) = appendWord v w := rfl
  rw [← h, Equiv.symm_apply_apply]

omit [DecidableEq ι] in
theorem full_inner_permuted {r : ℕ} {A : (Fin r → ι) → ℝ} (hA : Symmetric A)
    (C : (Fin r → ι) → ℝ) (τ : Equiv.Perm (Fin r)) :
    (∑ w, A w * C (w ∘ τ)) = ∑ w, A w * C w := by
  trans ∑ w, A (w ∘ τ) * C (w ∘ τ)
  · exact Finset.sum_congr rfl (fun w _ => by rw [hA w τ])
  · exact sum_wordPerm (fun w => A w * C w) τ

theorem chaos_precompose_perm {q : ℕ} (B : (Fin q → ι) → ℝ) (σ : Equiv.Perm (Fin q))
    (x : ι → ℝ) :
    chaos (fun v => B (v ∘ σ)) x = chaos B x := by
  unfold chaos
  trans ∑ v, B (v ∘ σ) * raw (multiplicity (v ∘ σ)) x
  · exact Finset.sum_congr rfl (fun v _ => by rw [multiplicity_comp])
  · exact sum_wordPerm (fun v => B v * raw (multiplicity v) x) σ

noncomputable def designatedWholeTerm {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)) (x : ι → ℝ) : ℝ :=
  chaos (fun v => ∑ w, A w * appendTensor B C (appendWord v w ∘ splitPerm σ τ)) x

theorem designatedWholeTerm_eq {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)) (x : ι → ℝ) :
    designatedWholeTerm A B C σ τ x = (∑ w, A w * C w) * chaos B x := by
  have ht (v : Fin q → ι) :
      (∑ w, A w * appendTensor B C (appendWord v w ∘ splitPerm σ τ)) =
        B (v ∘ σ) * ∑ w, A w * C w := by
    simp_rw [appendWord_splitPerm,appendTensor_appendWord]
    rw [← full_inner_permuted hA C τ, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  unfold designatedWholeTerm
  simp_rw [ht]
  rw [← chaos_precompose_perm B σ x]
  unfold chaos
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem designated_whole_block_contribution {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (x : ι → ℝ) :
    slotFactor 0 q r *
      (∑ σ : Equiv.Perm (Fin q), ∑ τ : Equiv.Perm (Fin r), designatedWholeTerm A B C σ τ x) /
        ((q+r).factorial : ℝ) =
      ((r.factorial : ℝ) * ∑ w, A w * C w) * chaos B x := by
  simp_rw [designatedWholeTerm_eq hA B C]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hf := whole_block_factor (q := q) (r := r)
  calc
    _ = (slotFactor 0 q r * ((r.factorial : ℝ) * (q.factorial : ℝ)) / ((q+r).factorial : ℝ)) *
         ((∑ w, A w * C w) * chaos B x) := by ring
    _ = _ := by rw [hf]; ring
theorem designated_whole_block_actual_cut {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (x : ι → ℝ) :
    slotFactor 0 q r *
      (∑ σ : CutPerm (@suffixSlot q r) (@suffixSlot q r),
        chaos (fun v => ∑ w, A w * appendTensor B C (appendWord v w ∘ σ.val)) x) /
        ((q+r).factorial : ℝ) =
      ((r.factorial : ℝ) * ∑ w, A w * C w) * chaos B x := by
  rw [← designated_whole_block_contribution hA B C x, ← Fintype.sum_prod_type']
  congr 2
  apply Fintype.sum_equiv (standardCutPermEquiv (q := q) (r := r)).symm
  intro σ
  obtain ⟨⟨π,τ⟩,rfl⟩ := (standardCutPermEquiv (q := q) (r := r)).surjective σ
  rw [Equiv.symm_apply_apply]
  rfl

def relocatedCutEquiv {q r : ℕ} (π : Equiv.Perm (Fin (q+r))) :
    CutPerm (@suffixSlot q r) (@suffixSlot q r) ≃
      CutPerm (fun i => suffixSlot (q := q) (r := r) (π i)) (@suffixSlot q r) where
  toFun g := ⟨g.val * π, fun i => g.property (π i)⟩
  invFun g := ⟨g.val * π.symm, by
    intro i
    simpa only [Equiv.apply_symm_apply, Equiv.Perm.mul_apply] using g.property (π.symm i)⟩
  left_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    simp [Equiv.Perm.mul_apply]
  right_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    simp [Equiv.Perm.mul_apply]

theorem relocated_whole_block_actual_cut {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ)
    (T : (Fin (q+r) → ι) → ℝ) (π : Equiv.Perm (Fin (q+r)))
    (hT : ∀ v, T (v ∘ π) = appendTensor B C v) (x : ι → ℝ) :
    slotFactor 0 q r *
      (∑ σ : CutPerm (fun i => suffixSlot (q := q) (r := r) (π i)) (@suffixSlot q r),
        chaos (fun v => ∑ w, A w * T (appendWord v w ∘ σ.val)) x) /
        ((q+r).factorial : ℝ) =
      ((r.factorial : ℝ) * ∑ w, A w * C w) * chaos B x := by
  rw [← designated_whole_block_actual_cut hA B C x]
  congr 2
  apply Fintype.sum_equiv (relocatedCutEquiv π).symm
  intro σ
  obtain ⟨τ,rfl⟩ := (relocatedCutEquiv π).surjective σ
  rw [Equiv.symm_apply_apply]
  have h (v : Fin q → ι) (w : Fin r → ι) :
      T (appendWord v w ∘ (relocatedCutEquiv π τ).val) =
      appendTensor B C (appendWord v w ∘ τ.val) := by
    change T ((appendWord v w ∘ τ.val) ∘ π) = _
    exact hT _
  simp_rw [h]
end Whole

end Green17.SymmetricChaos
end

-- Green17/FullLeftMultiblock.lean
section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem transportArray_apply_word {d e : ℕ} (h : d = e) (T : (Fin d → ι) → ℝ)
    (v : Fin e → ι) : transportArray h T v = T (transportWord h.symm v) := by
  subst e
  rfl

theorem chaos_transport {d e : ℕ} (h : d = e) (T : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos (transportArray h T) x = chaos T x := by subst e; rfl

noncomputable def fullFixed {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (σ : Equiv.Perm (Fin (q+r)))
    (v : Fin q → ι) : ℝ :=
  ∑ w : Fin r → ι, A w * T (appendWord v w ∘ σ)

noncomputable def fullUnpermuted {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (v : Fin q → ι) : ℝ :=
  ∑ w : Fin r → ι, A w * T (appendWord v w)

omit [DecidableEq ι] in
theorem contract_full_left {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) :
    contract (p := 0) (q := q) (r := r) (transportArray (Nat.zero_add r).symm A) T =
      transportArray (Nat.zero_add q).symm (fullUnpermuted A T) := by
  funext z
  unfold contract fullUnpermuted
  rw [transportArray_apply_word]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [appendWord_empty_left, transportArray_cancel]
  have hz : ((appendWordEquiv (ι := ι) (d := 0) (e := q)).symm z).2 =
      transportWord (Nat.zero_add q) z := by
    funext i
    change z (finSumFinEquiv (Sum.inr i)) = z (Fin.cast (Nat.zero_add q).symm i)
    rw [finSumFinEquiv_apply_right]
    congr 1
    exact Fin.ext (Nat.zero_add _)
  rw [hz]

omit [DecidableEq ι] in
theorem fullUnpermuted_symmetrize {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (v : Fin q → ι) :
    fullUnpermuted A (symmetrize T) v =
      ((q+r).factorial : ℝ)⁻¹ * ∑ σ, fullFixed A T σ v := by
  unfold fullUnpermuted fullFixed symmetrize
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun σ _ => ?_))
  ring

theorem chaos_fullUnpermuted_symmetrize {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) :
    chaos (fullUnpermuted A (symmetrize T)) x =
      ((q+r).factorial : ℝ)⁻¹ * ∑ σ, chaos (fullFixed A T σ) x := by
  unfold chaos
  simp_rw [fullUnpermuted_symmetrize]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun v _ => ?_))
  ring

def fullLeftOrder (q r : ℕ) : Fin (min r (q+r)+1) :=
  ⟨r, Nat.lt_succ_iff.mpr (le_min le_rfl (Nat.le_add_left ..))⟩

theorem blockAt_fullLeft_symmetrize {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (T : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) :
    blockAt A (symmetrize T) x (fullLeftOrder q r) =
      slotFactor 0 q r * (∑ σ, chaos (fullFixed A T σ) x) / ((q+r).factorial : ℝ) := by
  rw [blockAt_eq_contract (p := 0) (q := q) (fullLeftOrder q r)
    (Nat.zero_add r).symm rfl hA (symmetric_symmetrize T)]
  change slotFactor 0 q r * chaos (contract (transportArray (Nat.zero_add r).symm A)
    (symmetrize T)) x = _
  rw [contract_full_left, chaos_transport, chaos_fullUnpermuted_symmetrize]
  rw [div_eq_mul_inv]
  ring

theorem wordNorm_fullFixed_le {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ)
    (σ : Equiv.Perm (Fin (q+r))) :
    wordNorm (fullFixed A T σ) ≤ ‖flatten (fun u => T (u ∘ σ))‖ * wordNorm A := by
  have h := Green17.Flattening.sum_mulVec_sq_le (flatten (p := q) (r := r) (fun u => T (u ∘ σ))) A
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  rw [wordNorm_sq,mul_pow]
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  convert h using 2
  unfold fullFixed Matrix.mulVec dotProduct flatten
  congr 1
  exact Finset.sum_congr rfl (fun w _ => mul_comm _ _)

theorem tendsto_fullFixed_of_split_op {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {q r : ℕ}
    {A : (s : S) → (Fin r → ι s) → ℝ} {T : (s : S) → (Fin (q+r) → ι s) → ℝ}
    {C : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ C)
    (σ : Equiv.Perm (Fin (q+r)))
    (hop : Tendsto (fun s => ‖flatten (fun u => T s (u ∘ σ))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0) := by
  have h := (hop.const_mul (Real.sqrt (q.factorial : ℝ))).mul (tendsto_const_nhds (x := C))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero,zero_mul] using h)
  filter_upwards [ha] with s hs
  apply (norm_chaosL2_le _).trans
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((wordNorm_fullFixed_le _ _ _).trans
    (mul_le_mul_of_nonneg_left hs (norm_nonneg _))) (Real.sqrt_nonneg _)

theorem tendsto_partial_old_permutations {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {q r : ℕ}
    {A : (s : S) → (Fin r → ι s) → ℝ} {T : (s : S) → (Fin (q+r) → ι s) → ℝ}
    {C : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ C)
    (P : Finset (Equiv.Perm (Fin (q+r))))
    (hop : ∀ σ ∈ P, Tendsto (fun s => ‖flatten (fun u => T s (u ∘ σ))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖∑ σ ∈ P, chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0) := by
  have h : Tendsto (fun s => ∑ σ ∈ P, ‖chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum P
      (fun σ hσ => tendsto_fullFixed_of_split_op ha σ (hop σ hσ))
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun s => norm_sum_le P _) h

end Green17.SymmetricChaos
end

-- Green17/LabeledPrimitiveRecurrence.lean
section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct

private theorem sum_filter_partition {X J V : Type*} [Fintype X] [Fintype J] [DecidableEq X]
    [AddCommMonoid V] (p : J → X → Prop) [∀ j, DecidablePred (p j)]
    [DecidablePred (fun x => ∃ j, p j x)]
    (hdis : ∀ {i j : J}, i ≠ j → ∀ x, ¬ (p i x ∧ p j x))
    (f : X → V) :
    (∑ x, f x) = (∑ x ∈ Finset.univ.filter (fun x => ¬ ∃ j, p j x), f x) +
      ∑ j, ∑ x : {x // p j x}, f x.val := by
  let S (j : J) := Finset.univ.filter (p j)
  have hS : (Finset.univ.filter (fun x => ∃ j, p j x)) = Finset.univ.biUnion S := by
    ext x
    simp [S]
  have hD : (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint S := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun x hi hj =>
      hdis hij x ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => ∃ j, p j x), hS, Finset.sum_biUnion hD]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simpa only [S, Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := p j) f).symm

abbrev WholeCut {q r : ℕ} (π : Equiv.Perm (Fin (q+r))) (σ : Equiv.Perm (Fin (q+r))) :=
  ∀ i, suffixSlot (q := q) (r := r) (π i) ↔ suffixSlot (q := q) (r := r) (σ i)

instance wholeCutDecidable {q r : ℕ} (π : Equiv.Perm (Fin (q+r))) : DecidablePred (WholeCut π) := by
  intro σ
  change Decidable (∀ i, suffixSlot (π i) ↔ suffixSlot (σ i))
  infer_instance

def unmatchedPerms {J : Type*} [Fintype J] {q r : ℕ}
    (π : J → Equiv.Perm (Fin (q+r))) : Finset (Equiv.Perm (Fin (q+r))) :=
  Finset.univ.filter (fun σ => ¬ ∃ j, WholeCut (π j) σ)

theorem blockAt_fullLeft_decompose {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (T : (Fin (q+r) → ι) → ℝ)
    (π : J → Equiv.Perm (Fin (q+r))) (B : J → (Fin q → ι) → ℝ) (C : J → (Fin r → ι) → ℝ)
    (hdis : ∀ {i j : J}, i ≠ j → ∀ σ, ¬ (WholeCut (π i) σ ∧ WholeCut (π j) σ))
    (hT : ∀ j v, T (v ∘ π j) = appendTensor (B j) (C j) v) (x : ι → ℝ) :
    blockAt A (symmetrize T) x (fullLeftOrder q r) =
      (slotFactor 0 q r / ((q+r).factorial : ℝ)) *
        (∑ σ ∈ unmatchedPerms π, chaos (fullFixed A T σ) x) +
        (∑ j, ((r.factorial : ℝ) * ∑ w, A w * C j w) * chaos (B j) x) := by
  rw [blockAt_fullLeft_symmetrize hA,
    sum_filter_partition (fun j => WholeCut (π j)) hdis (fun σ => chaos (fullFixed A T σ) x)]
  change slotFactor 0 q r * ((∑ σ ∈ unmatchedPerms π, chaos (fullFixed A T σ) x) +
      ∑ j, ∑ σ : CutPerm (fun i => suffixSlot (q := q) (r := r) (π j i)) (@suffixSlot q r),
        chaos (fullFixed A T σ.val) x) / ((q+r).factorial : ℝ) = _
  have h (j : J) :
      (slotFactor 0 q r / ((q+r).factorial : ℝ)) *
        (∑ σ : CutPerm (fun i => suffixSlot (q := q) (r := r) (π j i)) (@suffixSlot q r),
          chaos (fullFixed A T σ.val) x) =
        ((r.factorial : ℝ) * ∑ w, A w * C j w) * chaos (B j) x := by
    rw [div_mul_eq_mul_div]
    exact relocated_whole_block_actual_cut hA (B j) (C j) T (π j) (hT j) x
  calc
    _ = (slotFactor 0 q r / ((q+r).factorial : ℝ)) *
        (∑ σ ∈ unmatchedPerms π, chaos (fullFixed A T σ) x) +
        ∑ j, (slotFactor 0 q r / ((q+r).factorial : ℝ)) *
          (∑ σ : CutPerm (fun i => suffixSlot (q := q) (r := r) (π j i)) (@suffixSlot q r),
            chaos (fullFixed A T σ.val) x) := by rw [← Finset.mul_sum]; ring
    _ = _ := by simp_rw [h]

noncomputable def unmatchedContributionL2 {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] {q r : ℕ}
    (A : (Fin r → ι) → ℝ) (T : (Fin (q+r) → ι) → ℝ) (π : J → Equiv.Perm (Fin (q+r))) :
    (ι → ℝ) →₂[std ι] ℝ :=
  (slotFactor 0 q r / ((q+r).factorial : ℝ)) •
    ∑ σ ∈ unmatchedPerms π, chaosL2 (fullFixed A T σ)

noncomputable def wholeContributionL2 {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] {q r : ℕ} (A : (Fin r → ι) → ℝ)
    (B : J → (Fin q → ι) → ℝ) (C : J → (Fin r → ι) → ℝ) :
    (ι → ℝ) →₂[std ι] ℝ :=
  ∑ j, ((r.factorial : ℝ) * ∑ w, A w * C j w) • chaosL2 (B j)

private theorem chaosL2_ae {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (A : (Fin d → ι) → ℝ) : (chaosL2 A : (ι → ℝ) → ℝ) =ᵐ[std ι] chaos A :=
  (memLp_chaos A).coeFn_toLp

theorem productTerm_fullLeft_decompose {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] {q r : ℕ}
    {A : (Fin r → ι) → ℝ} (hA : Symmetric A) (T : (Fin (q+r) → ι) → ℝ)
    (π : J → Equiv.Perm (Fin (q+r))) (B : J → (Fin q → ι) → ℝ) (C : J → (Fin r → ι) → ℝ)
    (hdis : ∀ {i j : J}, i ≠ j → ∀ σ, ¬ (WholeCut (π i) σ ∧ WholeCut (π j) σ))
    (hT : ∀ j v, T (v ∘ π j) = appendTensor (B j) (C j) v) :
    productTermL2 A (symmetrize T) (fullLeftOrder q r) =
      unmatchedContributionL2 A T π + wholeContributionL2 A B C := by
  apply Lp.ext
  refine (productTermL2_ae hA (symmetric_symmetrize T) (fullLeftOrder q r)).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
  unfold unmatchedContributionL2 wholeContributionL2
  have h₁ := (Lp.coeFn_smul (slotFactor 0 q r / ((q+r).factorial : ℝ))
      (∑ σ ∈ unmatchedPerms π, chaosL2 (fullFixed A T σ))).trans
    (((Lp.coeFn_finsetSum _ _).trans
      (eventuallyEq_sum (fun σ _ => chaosL2_ae (fullFixed A T σ)))).const_smul _)
  have h₂ := (Lp.coeFn_finsetSum Finset.univ (fun j =>
    ((r.factorial : ℝ) * ∑ w, A w * C j w) • chaosL2 (B j))).trans
    (eventuallyEq_sum (fun j _ => (Lp.coeFn_smul _ _).trans ((chaosL2_ae (B j)).const_smul _)))
  filter_upwards [h₁,h₂] with x hx₁ hx₂
  rw [Pi.add_apply,hx₁,hx₂,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact blockAt_fullLeft_decompose hA T π B C hdis hT x

theorem chaos_appendTensor_symmetrize_right {ι : Type*} [Fintype ι] [DecidableEq ι] {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (T : (Fin e → ι) → ℝ) (x : ι → ℝ) :
    chaos (appendTensor A (symmetrize T)) x = chaos (appendTensor A T) x := by
  have ht (z : Fin (d+e) → ι) :
      appendTensor A (symmetrize T) z = (e.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin e),
        appendTensor A T (z ∘ splitPerm (Equiv.refl _) σ) := by
    obtain ⟨⟨u,v⟩,rfl⟩ := (appendWordEquiv (ι := ι) (d := d) (e := e)).surjective z
    change appendTensor A (symmetrize T) (appendWord u v) =
      (e.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin e),
        appendTensor A T (appendWord u v ∘ splitPerm (Equiv.refl _) σ)
    simp_rw [appendWord_splitPerm,appendTensor_appendWord]
    have hu : u ∘ (Equiv.refl (Fin d) : Equiv.Perm (Fin d)) = u := rfl
    simp only [symmetrize, Finset.mul_sum, hu]
    exact Finset.sum_congr rfl (fun σ _ => by ring)
  unfold chaos
  simp_rw [ht, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h₀ : (e.factorial : ℝ) ≠ 0 := by positivity
  have hs (σ : Equiv.Perm (Fin e)) :
      (∑ z : Fin (d+e) → ι,
        (e.factorial : ℝ)⁻¹ * appendTensor A T (z ∘ splitPerm (Equiv.refl _) σ) * raw (multiplicity z) x) =
        (e.factorial : ℝ)⁻¹ * ∑ z : Fin (d+e) → ι, appendTensor A T z * raw (multiplicity z) x := by
    rw [Finset.mul_sum]
    have h := chaos_precompose_perm (appendTensor A T) (splitPerm (Equiv.refl _) σ) x
    unfold chaos at h
    calc
      _ = (e.factorial : ℝ)⁻¹ *
          ∑ z : Fin (d+e) → ι, appendTensor A T (z ∘ splitPerm (Equiv.refl _) σ) * raw (multiplicity z) x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [h, Finset.mul_sum]
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_inv_cancel_left₀ h₀]

theorem chaosL2_appendTensor_symmetrize_right {ι : Type*} [Fintype ι] [DecidableEq ι] {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (T : (Fin e → ι) → ℝ) :
    chaosL2 (appendTensor A (symmetrize T)) = chaosL2 (appendTensor A T) := by
  apply Lp.ext
  have hp : chaos (appendTensor A (symmetrize T)) =ᵐ[std ι] chaos (appendTensor A T) :=
    Filter.Eventually.of_forall (chaos_appendTensor_symmetrize_right A T)
  exact (chaosL2_ae _).trans (hp.trans (chaosL2_ae _).symm)

theorem tendsto_primitive_mul_labeled_top_of_unmatched {S J : Type*} [Fintype J]
    {l : Filter S} {ι : S → Type*} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    {q d : ℕ} (hd : 0 < d)
    {A : (s : S) → (Fin d → ι s) → ℝ} {T : (s : S) → (Fin (q+d) → ι s) → ℝ}
    (hA : ∀ s, Symmetric (A s)) {CA CT : ℝ}
    (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (ht : ∀ᶠ s in l, wordNorm (T s) ≤ CT)
    (π : J → Equiv.Perm (Fin (q+d)))
    (B : (s : S) → J → (Fin q → ι s) → ℝ) (C : (s : S) → J → (Fin d → ι s) → ℝ)
    (hdis : ∀ {i j : J}, i ≠ j → ∀ σ, ¬ (WholeCut (π i) σ ∧ WholeCut (π j) σ))
    (hT : ∀ s j v, T s (v ∘ π j) = appendTensor (B s j) (C s j) v)
    (hopProper : ∀ r : Fin (min d (q+d)+1), 0 < r.val → r.val < d →
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0))
    (hopPartial : ∀ σ ∈ unmatchedPerms π,
      Tendsto (fun s => ‖chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (symmetrize (T s)) r) -
      (chaosL2 (appendTensor (A s) (T s)) + wholeContributionL2 (A s) (B s) (C s))‖)
      l (𝓝 0) := by
  have htop (s : S) : chaosL2 (appendTensor (A s) (symmetrize (T s))) =
      chaosL2 (appendTensor (A s) (T s)) := chaosL2_appendTensor_symmetrize_right _ _
  simp_rw [← htop]
  let E : Finset (Fin (min d (q+d)+1)) := {0, fullLeftOrder q d}
  let P : Finset (Fin (min d (q+d)+1)) := Finset.univ \ E
  have hP : ∀ r ∈ P, (0 < r.val) ∧ (r.val < d) := by
    intro r hr
    have he := (Finset.mem_sdiff.mp hr).2
    have hr0 : r ≠ 0 := fun h => he (by simp [E,h])
    have hrd : r ≠ fullLeftOrder q d := fun h => he (by simp [E,h])
    have hr0' : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
    have hrd' : r.val ≠ d := fun h => hrd (Fin.ext h)
    have hlt := (Nat.lt_succ_iff.mp r.isLt).trans (min_le_left d (q+d))
    omega
  have hsym : ∀ᶠ s in l, wordNorm (symmetrize (T s)) ≤ CT :=
    ht.mono fun s hs => (wordNorm_symmetrize_le _).trans hs
  have hn := tendsto_product_minus_survivors (A := A) (B := fun s => symmetrize (T s)) ha hsym P
    (fun r hr => Or.inl (hopProper r (hP r hr).1 (hP r hr).2))
  have hE : Finset.univ \ P = E := by ext r; simp [P]
  have hne : (0 : Fin (min d (q+d)+1)) ≠ fullLeftOrder q d := by
    intro h
    have H : 0 = d := congrArg Fin.val h
    omega
  have hEnd (s : S) : (∑ r ∈ Finset.univ \ P, productTermL2 (A s) (symmetrize (T s)) r) =
      chaosL2 (appendTensor (A s) (symmetrize (T s))) +
        productTermL2 (A s) (symmetrize (T s)) (fullLeftOrder q d) := by
    rw [hE]
    change (∑ r ∈ ({0,fullLeftOrder q d} : Finset (Fin (min d (q+d)+1))),
      productTermL2 (A s) (symmetrize (T s)) r) = _
    have hnm : (0 : Fin (min d (q+d)+1)) ∉ ({fullLeftOrder q d} : Finset (Fin (min d (q+d)+1))) := by
      simpa only [Finset.mem_singleton] using hne
    rw [Finset.sum_insert hnm, Finset.sum_singleton, productTerm_zero]
  simp_rw [hEnd] at hn
  have hu : Tendsto (fun s => ‖unmatchedContributionL2 (A s) (T s) π‖) l (𝓝 0) := by
    simp only [unmatchedContributionL2, norm_smul]
    have hsum : Tendsto (fun s => ∑ σ ∈ unmatchedPerms π, ‖chaosL2 (fullFixed (A s) (T s) σ)‖)
        l (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (unmatchedPerms π) hopPartial
    have h := squeeze_zero' (Filter.Eventually.of_forall fun s => norm_nonneg
      (∑ σ ∈ unmatchedPerms π, chaosL2 (fullFixed (A s) (T s) σ)))
      (Filter.Eventually.of_forall fun s => norm_sum_le (unmatchedPerms π)
        (fun σ => chaosL2 (fullFixed (A s) (T s) σ))) hsum
    simpa only [mul_zero] using h.const_mul ‖(slotFactor 0 q d / ((q+d).factorial : ℝ))‖
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_add] using hn.add hu)
  exact Filter.Eventually.of_forall (fun s => by
    have he := productTerm_fullLeft_decompose (hA s) (T s) π (B s) (C s) hdis (hT s)
    have he' : (∑ r, productTermL2 (A s) (symmetrize (T s)) r) -
        (chaosL2 (appendTensor (A s) (symmetrize (T s))) + wholeContributionL2 (A s) (B s) (C s)) =
        ((∑ r, productTermL2 (A s) (symmetrize (T s)) r) -
          (chaosL2 (appendTensor (A s) (symmetrize (T s))) +
            productTermL2 (A s) (symmetrize (T s)) (fullLeftOrder q d))) +
        unmatchedContributionL2 (A s) (T s) π := by rw [he]; abel
    rw [he']
    exact norm_add_le _ _)

theorem tendsto_primitive_mul_labeled_top {S J : Type*} [Fintype J]
    {l : Filter S} {ι : S → Type*} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    {q d : ℕ} (hd : 0 < d)
    {A : (s : S) → (Fin d → ι s) → ℝ} {T : (s : S) → (Fin (q+d) → ι s) → ℝ}
    (hA : ∀ s, Symmetric (A s)) {CA CT : ℝ}
    (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (ht : ∀ᶠ s in l, wordNorm (T s) ≤ CT)
    (π : J → Equiv.Perm (Fin (q+d)))
    (B : (s : S) → J → (Fin q → ι s) → ℝ) (C : (s : S) → J → (Fin d → ι s) → ℝ)
    (hdis : ∀ {i j : J}, i ≠ j → ∀ σ, ¬ (WholeCut (π i) σ ∧ WholeCut (π j) σ))
    (hT : ∀ s j v, T s (v ∘ π j) = appendTensor (B s j) (C s j) v)
    (hopProper : ∀ r : Fin (min d (q+d)+1), 0 < r.val → r.val < d →
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0))
    (hopPartial : ∀ σ ∈ unmatchedPerms π,
      Tendsto (fun s => ‖flatten (fun u => T s (u ∘ σ))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (symmetrize (T s)) r) -
      (chaosL2 (appendTensor (A s) (T s)) + wholeContributionL2 (A s) (B s) (C s))‖)
      l (𝓝 0) :=
  tendsto_primitive_mul_labeled_top_of_unmatched hd hA ha ht π B C hdis hT hopProper
    (fun σ hσ => tendsto_fullFixed_of_split_op ha σ (hopPartial σ hσ))

end Green17.SymmetricChaos
end

-- Green17/MultiblockSplitBounds.lean
section
open MeasureTheory Filter Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.Flattening

theorem opNorm_le_of_sq_bound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x : J → ℝ, (∑ i, (A *ᵥ x) i ^ 2) ≤ C^2 * ∑ j, x j ^ 2) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  obtain ⟨u,rfl⟩ := (WithLp.equiv 2 (J → ℝ)).symm.surjective x
  change ‖toLp 2 (A *ᵥ u)‖ ≤ C * ‖toLp 2 u‖
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow]
  simpa only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using h u

def reindexMatrix {I J K L : Type*} (a : I ≃ K) (b : J ≃ L) (M : Matrix K L ℝ) :
    Matrix I J ℝ := fun i j => M (a i) (b j)

theorem opNorm_reindex_le {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq J] [DecidableEq L] (a : I ≃ K) (b : J ≃ L) (M : Matrix K L ℝ) :
    ‖reindexMatrix a b M‖ ≤ ‖M‖ := by
  apply opNorm_le_of_sq_bound _ (norm_nonneg _)
  intro x
  let y : L → ℝ := fun l => x (b.symm l)
  have hy (j : J) : y (b j) = x j := by simp [y]
  have hx (i : I) : (reindexMatrix a b M *ᵥ x) i =
      (M *ᵥ y) (a i) := by
    unfold Matrix.mulVec dotProduct reindexMatrix
    exact Fintype.sum_equiv b _ _ (fun j => by rw [hy])
  simp_rw [hx]
  have h := sum_mulVec_sq_le M y
  have h₁ : (∑ i, (M *ᵥ y) (a i) ^ 2) = ∑ k, (M *ᵥ y) k ^ 2 :=
    Fintype.sum_equiv a _ _ (fun _ => rfl)
  have h₂ : (∑ j, x j ^ 2) = ∑ l, y l ^ 2 :=
    Fintype.sum_equiv b _ _ (fun _ => by rw [hy])
  rwa [h₁,h₂]

theorem opNorm_reindex {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq J] [DecidableEq L] (a : I ≃ K) (b : J ≃ L) (M : Matrix K L ℝ) :
    ‖reindexMatrix a b M‖ = ‖M‖ := by
  apply le_antisymm (opNorm_reindex_le a b M)
  have h : reindexMatrix a.symm b.symm (reindexMatrix a b M) = M := by
    ext i j
    simp only [reindexMatrix, Equiv.apply_symm_apply]
  simpa only [h] using (opNorm_reindex_le a.symm b.symm (reindexMatrix a b M))

theorem bilinear_sum_le_opNorm {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ) :
    |∑ i, ∑ j, M i j * a i * b j| ≤
      ‖M‖ * Real.sqrt (∑ i, a i^2) * Real.sqrt (∑ j, b j^2) := by
  have he : (∑ i, ∑ j, M i j * a i * b j) = ∑ i, a i * (M *ᵥ b) i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (M *ᵥ b)
  have hM := sum_mulVec_sq_le M b
  have ha := Finset.sum_nonneg (s := Finset.univ) (fun (i : I) _ => sq_nonneg (a i))
  have hb := Finset.sum_nonneg (s := Finset.univ) (fun (j : J) _ => sq_nonneg (b j))
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  exact h.trans ((mul_le_mul_of_nonneg_left hM ha).trans_eq (by ring))

end Green17.Flattening

namespace Green17.SymmetricChaos
open Green17.Flattening

theorem tendsto_fullFixed_of_old_split {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {q d : ℕ}
    {I J K L : S → Type*} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
    [∀ s, Fintype (K s)] [∀ s, Fintype (L s)] [∀ s, DecidableEq (J s)] [∀ s, DecidableEq (L s)]
    {A : (s : S) → (Fin d → ι s) → ℝ} {T : (s : S) → (Fin (q+d) → ι s) → ℝ}
    {C H : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ C)
    (σ : Equiv.Perm (Fin (q+d)))
    (u : (s : S) → (Fin q → ι s) ≃ I s × K s)
    (v : (s : S) → (Fin d → ι s) ≃ J s × L s)
    (M : (s : S) → Matrix (I s) (J s) ℝ) (N : (s : S) → Matrix (K s) (L s) ℝ)
    (hT : ∀ s, flatten (fun w => T s (w ∘ σ)) = reindexMatrix (u s) (v s) (kroneckerReal (M s) (N s)))
    (hm : Tendsto (fun s => ‖M s‖) l (𝓝 0))
    (hn : ∀ᶠ s in l, hsNorm (N s) ≤ H) :
    Tendsto (fun s => ‖chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0) := by
  apply tendsto_fullFixed_of_split_op ha σ
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_mul] using hm.mul tendsto_const_nhds (b := H))
  filter_upwards [hn] with s hs
  rw [hT s, opNorm_reindex]
  apply (opNorm_kroneckerReal_le _ _).trans
  exact mul_le_mul_of_nonneg_left ((opNorm_le_hsNorm _).trans hs) (norm_nonneg _)

theorem wordNorm_scalar_mul {ι : Type*} [Fintype ι] {q : ℕ}
    (a : ℝ) (B : (Fin q → ι) → ℝ) : wordNorm (fun w => a * B w) = |a| * wordNorm B := by
  unfold wordNorm
  simp only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

theorem norm_fullFixed_of_new_split_le {ι I J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I] [Fintype J] [DecidableEq J] {q d : ℕ}
    (A : (Fin d → ι) → ℝ) (T : (Fin (q+d) → ι) → ℝ) (σ : Equiv.Perm (Fin (q+d)))
    (e : (Fin d → ι) ≃ I × J) (D : (Fin q → ι) → ℝ) (a : I → ℝ) (b : J → ℝ)
    (hT : ∀ v w, T (appendWord v w ∘ σ) = D v * a (e w).1 * b (e w).2) :
    ‖chaosL2 (fullFixed A T σ)‖ ≤ Real.sqrt (q.factorial : ℝ) *
      (‖(Matrix.of (fun i j => A (e.symm (i,j))))‖ *
        Real.sqrt (∑ i, a i^2) * Real.sqrt (∑ j, b j^2) * wordNorm D) := by
  let M : Matrix I J ℝ := Matrix.of (fun i j => A (e.symm (i,j)))
  let c : ℝ := ∑ i, ∑ j, M i j * a i * b j
  have he : fullFixed A T σ = fun v => c * D v := by
    funext v
    unfold fullFixed c
    rw [← Fintype.sum_prod_type', Finset.sum_mul]
    apply Fintype.sum_equiv e
    intro w
    rw [hT]
    have hAw : M (e w).1 (e w).2 = A w := by
      change A (e.symm ((e w).1,(e w).2)) = A w
      rw [Prod.eta, Equiv.symm_apply_apply]
    rw [hAw]
    ring
  apply (norm_chaosL2_le _).trans
  rw [he,wordNorm_scalar_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (bilinear_sum_le_opNorm M a b) (Real.sqrt_nonneg _)

theorem tendsto_fullFixed_of_new_split {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {q d : ℕ}
    {I J : S → Type*} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {A : (s : S) → (Fin d → ι s) → ℝ} {T : (s : S) → (Fin (q+d) → ι s) → ℝ}
    (σ : Equiv.Perm (Fin (q+d))) (e : (s : S) → (Fin d → ι s) ≃ I s × J s)
    (D : (s : S) → (Fin q → ι s) → ℝ) (a : (s : S) → I s → ℝ) (b : (s : S) → J s → ℝ)
    (hT : ∀ s v w, T s (appendWord v w ∘ σ) = D s v * a s (e s w).1 * b s (e s w).2)
    {CA CB CD : ℝ} (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (ha : ∀ᶠ s in l, Real.sqrt (∑ i, a s i^2) ≤ CA)
    (hb : ∀ᶠ s in l, Real.sqrt (∑ j, b s j^2) ≤ CB)
    (hd : ∀ᶠ s in l, wordNorm (D s) ≤ CD)
    (hop : Tendsto (fun s => ‖Matrix.of (fun i j => A s ((e s).symm (i,j)))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖chaosL2 (fullFixed (A s) (T s) σ)‖) l (𝓝 0) := by
  have h := (hop.mul (tendsto_const_nhds (x := CA*CB*CD))).const_mul (Real.sqrt (q.factorial : ℝ))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_mul,mul_zero] using h)
  filter_upwards [ha,hb,hd] with s hs₁ hs₂ hs₃
  apply (norm_fullFixed_of_new_split_le _ _ _ _ _ _ _ (hT s)).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hh := mul_le_mul (mul_le_mul hs₁ hs₂ (Real.sqrt_nonneg _) hCA) hs₃
    (show 0 ≤ wordNorm (D s) from Real.sqrt_nonneg _) (mul_nonneg hCA hCB)
  calc
    _ = ‖Matrix.of (fun i j => A s ((e s).symm (i,j)))‖ *
        (Real.sqrt (∑ i, a s i^2) * Real.sqrt (∑ j, b s j^2) * wordNorm (D s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (norm_nonneg _)

end Green17.SymmetricChaos
end
