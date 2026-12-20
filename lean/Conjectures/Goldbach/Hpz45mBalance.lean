import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz45mBalance : (by
  classical
  exact
    ∀ (A B J : Finset ℕ) (x : ℕ → ℕ → ℚ) (w : ℕ → ℚ),
      (∀ i ∈ A ∪ B, 0 ≤ w i) → 0 < (∑ i ∈ A, w i) →
      (∑ i ∈ A, w i) = (∑ i ∈ B, w i) →
      (∀ j ∈ J, (∑ i ∈ A, w i * x i j) = ∑ i ∈ B, w i * x i j) →
      ∀ (a : ℕ → ℚ) (b : ℚ),
        (∃ i ∈ A, 0 < w i ∧ b ≤ ∑ j ∈ J, a j * x i j) ∨
        (∃ i ∈ B, 0 < w i ∧ (∑ j ∈ J, a j * x i j) < b)) := by
  classical
  intro A B J x w hw hp hs ht a b
  let f (i : ℕ) := ∑ j ∈ J, a j * x i j
  have eq (T : Finset ℕ) : (∑ i ∈ T, w i * f i) =
      ∑ j ∈ J, a j * (∑ i ∈ T, w i * x i j) := by
    simp only [f,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => by ring))
  have he : (∑ i ∈ A, w i * f i) = ∑ i ∈ B, w i * f i := by
    rw [eq,eq]
    exact sum_congr rfl (fun j hj => by rw [ht j hj])
  by_contra! h
  obtain ⟨i,hi,hp'⟩ : ∃ i ∈ A, 0 < w i := by
    by_contra! he'
    exact hp.not_ge (sum_nonpos he')
  have la : (∑ i ∈ A, w i * f i) < ∑ i ∈ A, w i * b := by
    apply sum_lt_sum
    · intro j hj
      rcases (hw j (mem_union_left B hj)).eq_or_lt with hh|hh
      · simp [← hh]
      exact mul_le_mul_of_nonneg_left (h.1 j hj hh).le hh.le
    exact ⟨i,hi,mul_lt_mul_of_pos_left (h.1 i hi hp') hp'⟩
  have lb : (∑ i ∈ B, w i * b) ≤ ∑ i ∈ B, w i * f i := by
    apply sum_le_sum
    intro j hj
    rcases (hw j (mem_union_right A hj)).eq_or_lt with hh|hh
    · simp [← hh]
    exact mul_le_mul_of_nonneg_left (h.2 j hj hh) hh.le
  rw [he,← sum_mul,hs,sum_mul] at la
  exact la.not_ge lb
