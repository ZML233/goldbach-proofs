import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma sum_inter_add_sum_sdiff (A B : Finset ℕ) (g : ℕ → ℚ) :
    (∑ i ∈ A ∩ B, g i) + (∑ i ∈ A \ B, g i) = ∑ i ∈ A, g i := by
  classical
  have hdisj : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  rw [← Finset.sum_union hdisj]
  congr 1
  ext i
  by_cases hi : i ∈ B <;> simp [hi]

private lemma hpz41m_le (A B : Finset ℕ) (f : ℕ → ℚ) (U : ℚ)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hf : ∀ i ∈ A ∪ B, 0 ≤ f i ∧ f i ≤ U)
    (hcard : A.card ≤ B.card) :
    |(∑ i ∈ A, f i) / (A.card : ℚ) - (∑ i ∈ B, f i) / (B.card : ℚ)| ≤
      U * (1 - ((A ∩ B).card : ℚ) / (B.card : ℚ)) := by
  classical
  have ha : (0 : ℚ) < (A.card : ℚ) := Nat.cast_pos.mpr hA.card_pos
  have hb : (0 : ℚ) < (B.card : ℚ) := Nat.cast_pos.mpr hB.card_pos
  have hab : (A.card : ℚ) ≤ (B.card : ℚ) := Nat.cast_le.mpr hcard
  have hsumA : (∑ i ∈ A ∩ B, f i) + (∑ i ∈ A \ B, f i) = ∑ i ∈ A, f i :=
    sum_inter_add_sum_sdiff A B f
  have hsumB : (∑ i ∈ A ∩ B, f i) + (∑ i ∈ B \ A, f i) = ∑ i ∈ B, f i := by
    rw [Finset.inter_comm]
    exact sum_inter_add_sum_sdiff B A f
  have hcardA : ((A ∩ B).card : ℚ) + ((A \ B).card : ℚ) = (A.card : ℚ) := by
    have h := sum_inter_add_sum_sdiff A B (fun _ => (1 : ℚ))
    simpa using h
  have hcardB : ((A ∩ B).card : ℚ) + ((B \ A).card : ℚ) = (B.card : ℚ) := by
    have h := sum_inter_add_sum_sdiff B A (fun _ => (1 : ℚ))
    rw [Finset.inter_comm] at h
    simpa using h
  have hC_nonneg : 0 ≤ ∑ i ∈ A ∩ B, f i :=
    Finset.sum_nonneg fun i hi =>
      (hf i (Finset.mem_union_left B (Finset.mem_of_mem_inter_left hi))).1
  have hC_le : ∑ i ∈ A ∩ B, f i ≤ ((A ∩ B).card : ℚ) * U := by
    calc ∑ i ∈ A ∩ B, f i ≤ ∑ _i ∈ A ∩ B, U :=
          Finset.sum_le_sum fun i hi =>
            (hf i (Finset.mem_union_left B (Finset.mem_of_mem_inter_left hi))).2
      _ = ((A ∩ B).card : ℚ) * U := by simp
  have hAB_nonneg : 0 ≤ ∑ i ∈ A \ B, f i :=
    Finset.sum_nonneg fun i hi =>
      (hf i (Finset.mem_union_left B (Finset.mem_sdiff.mp hi).1)).1
  have hAB_le : ∑ i ∈ A \ B, f i ≤ ((A \ B).card : ℚ) * U := by
    calc ∑ i ∈ A \ B, f i ≤ ∑ _i ∈ A \ B, U :=
          Finset.sum_le_sum fun i hi =>
            (hf i (Finset.mem_union_left B (Finset.mem_sdiff.mp hi).1)).2
      _ = ((A \ B).card : ℚ) * U := by simp
  have hBA_nonneg : 0 ≤ ∑ i ∈ B \ A, f i :=
    Finset.sum_nonneg fun i hi =>
      (hf i (Finset.mem_union_right A (Finset.mem_sdiff.mp hi).1)).1
  have hBA_le : ∑ i ∈ B \ A, f i ≤ ((B \ A).card : ℚ) * U := by
    calc ∑ i ∈ B \ A, f i ≤ ∑ _i ∈ B \ A, U :=
          Finset.sum_le_sum fun i hi =>
            (hf i (Finset.mem_union_right A (Finset.mem_sdiff.mp hi).1)).2
      _ = ((B \ A).card : ℚ) * U := by simp
  set SC : ℚ := ∑ i ∈ A ∩ B, f i
  set SAB : ℚ := ∑ i ∈ A \ B, f i
  set SBA : ℚ := ∑ i ∈ B \ A, f i
  set a : ℚ := (A.card : ℚ)
  set b : ℚ := (B.card : ℚ)
  set c : ℚ := ((A ∩ B).card : ℚ)
  set a1 : ℚ := ((A \ B).card : ℚ)
  set b1 : ℚ := ((B \ A).card : ℚ)
  have hmul_pos : 0 < a * b := mul_pos ha hb
  have hdiff_eq :
      ((∑ i ∈ A, f i) / a - (∑ i ∈ B, f i) / b) * (a * b) =
        b * (SC + SAB) - a * (SC + SBA) := by
    rw [← hsumA, ← hsumB]
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    have h1 : (SC + SAB) / a * (a * b) = b * (SC + SAB) := by
      calc (SC + SAB) / a * (a * b) = ((SC + SAB) / a * a) * b := by ring
        _ = (SC + SAB) * b := by rw [div_mul_cancel₀ _ ha0]
        _ = b * (SC + SAB) := by ring
    have h2 : (SC + SBA) / b * (a * b) = a * (SC + SBA) := by
      calc (SC + SBA) / b * (a * b) = ((SC + SBA) / b * b) * a := by ring
        _ = (SC + SBA) * a := by rw [div_mul_cancel₀ _ hb0]
        _ = a * (SC + SBA) := by ring
    rw [sub_mul, h1, h2]
  have hrhs_eq :
      U * (1 - c / b) * (a * b) = a * b1 * U := by
    have hb0 : b ≠ 0 := ne_of_gt hb
    have h1 : c / b * (a * b) = a * c := by
      calc c / b * (a * b) = (c / b * b) * a := by ring
        _ = c * a := by rw [div_mul_cancel₀ _ hb0]
        _ = a * c := by ring
    calc U * (1 - c / b) * (a * b)
        = U * (1 * (a * b) - c / b * (a * b)) := by ring
      _ = U * (a * b - a * c) := by rw [one_mul, h1]
      _ = a * b1 * U := by
          have hb1 : b - c = b1 := by linarith
          calc U * (a * b - a * c) = a * (b - c) * U := by ring
            _ = a * b1 * U := by rw [hb1]
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ hmul_pos
    rw [neg_mul, hrhs_eq, hdiff_eq]
    nlinarith
  · apply le_of_mul_le_mul_right _ hmul_pos
    rw [hdiff_eq, hrhs_eq]
    nlinarith

theorem Conjectures.Goldbach.Hpz41mBoundary : (by
  classical
  exact
    ∀ (A B : Finset ℕ) (f : ℕ → ℚ) (U : ℚ),
      A.Nonempty → B.Nonempty → (∀ i ∈ A ∪ B, 0 ≤ f i ∧ f i ≤ U) →
      |(∑ i ∈ A, f i) / (A.card : ℚ) - (∑ i ∈ B, f i) / (B.card : ℚ)| ≤
        U * (1 - ((A ∩ B).card : ℚ) / (max A.card B.card : ℚ))) := by
  classical
  intro A B f U hA hB hf
  rcases le_total A.card B.card with hcard | hcard
  · rw [max_eq_right (Nat.cast_le.mpr hcard : (A.card : ℚ) ≤ (B.card : ℚ))]
    exact hpz41m_le A B f U hA hB hf hcard
  · rw [max_eq_left (Nat.cast_le.mpr hcard : (B.card : ℚ) ≤ (A.card : ℚ)),
        abs_sub_comm, Finset.inter_comm]
    have hf' : ∀ i ∈ B ∪ A, 0 ≤ f i ∧ f i ≤ U := by
      intro i hi
      exact hf i (Finset.union_comm B A ▸ hi)
    exact hpz41m_le B A f U hB hA hf' hcard
