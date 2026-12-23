import Mathlib

theorem Conjectures.CenterManuscripts.RankFromLabelCount : (by
  classical
  exact ∀ (M t r : ℕ), 0 < t → M = 2^r * t → Nat.log 2 (M / t) = r ∧ ∀ s : ℕ, M = 2^s * t → s = r) := by
  intro M t r ht hM
  have hdiv : M / t = 2 ^ r := by
    rw [hM, Nat.mul_div_cancel _ ht]
  have hlog : Nat.log 2 (2 ^ r) = r := Nat.log_pow (by norm_num : 1 < 2) r
  constructor
  · rw [hdiv, hlog]
  · intro s hs
    have hp : 2 ^ s = 2 ^ r := by
      apply Nat.eq_of_mul_eq_mul_right ht
      exact hs.symm.trans hM
    exact Nat.pow_right_injective (by norm_num : 1 < 2) hp
