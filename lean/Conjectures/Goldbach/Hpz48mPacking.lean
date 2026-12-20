import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz48mPacking : (by
  classical
  exact
    ∀ (n C : ℕ) (B : Submodule ℚ (Fin n → ℚ)) (x : Fin n → ℚ)
        (T : Finset ℕ) (A : ℕ → Finset (Fin n)) (w : ℕ → ℕ)
        (f : ℕ → ((Fin n → ℚ) →ₗ[ℚ] ℚ)),
      (∀ j ∈ T, f j x ≠ 0 ∧ (∀ b ∈ B, f j b = 0) ∧
        ∀ y : Fin n → ℚ, (∀ i ∈ A j, y i = 0) → f j y = 0) →
      (∀ i, (∑ j ∈ T.filter (fun j => i ∈ A j), w j) ≤ C) →
      ∀ b ∈ B, (∑ j ∈ T, w j) ≤ C * (Finset.univ.filter (fun i => x i ≠ b i)).card) := by
  classical
  intro n C B x T A w f hf hc b hb
  let D := univ.filter fun i => x i ≠ b i
  have hit (j : ℕ) (hj : j ∈ T) : ∃ i ∈ D, i ∈ A j := by
    by_contra! h
    have hh := (hf j hj).2.2 (x-b) (by
      intro i hi
      rw [Pi.sub_apply,sub_eq_zero]
      exact Classical.byContradiction fun hn => h i (mem_filter.mpr ⟨mem_univ _,hn⟩) hi)
    rw [map_sub,(hf j hj).2.1 b hb,sub_zero] at hh
    exact (hf j hj).1 hh
  have row (j : ℕ) (hj : j ∈ T) : w j ≤ ∑ i ∈ D, if i ∈ A j then w j else 0 := by
    obtain ⟨i,hi,hm⟩ := hit j hj
    rw [← sum_filter]
    exact single_le_sum (f:=fun _ => w j) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hi,hm⟩)
  have h := sum_le_sum row
  rw [sum_comm] at h
  apply h.trans
  rw [mul_comm]
  apply sum_le_card_nsmul
  intro i _
  simpa only [sum_filter] using hc i
