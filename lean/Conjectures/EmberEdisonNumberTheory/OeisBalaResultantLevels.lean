import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/bala_factorial_ratio_divisibility.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisBalaResultantLevels : (∀ {ι : Type} (forms : Finset ι) (a b : ι → ℤ) (p n : ℤ),
    (∀ i ∈ forms, ∀ j ∈ forms, i ≠ j → ¬ p ∣ a i * b j - a j * b i) →
    ∀ e : ℕ, 0 < e → (forms.filter fun i => p ^ e ∣ a i * n + b i).card ≤ 1) := by
  intro ι forms a b p n hres e he
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi, hdi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj, hdj⟩ := Finset.mem_filter.mp hj
  by_contra hij
  apply hres i hi j hj hij
  have hp : p ∣ p ^ e := dvd_pow_self p (Nat.ne_of_gt he)
  have hd := dvd_sub (dvd_mul_of_dvd_right hdj (a i)) (dvd_mul_of_dvd_right hdi (a j))
  have heq : a i * (a j * n + b j) - a j * (a i * n + b i) =
      a i * b j - a j * b i := by ring
  rw [heq] at hd
  exact hp.trans hd
