import Mathlib

theorem Conjectures.CenterManuscripts.FujiiCoefficientBound : (
by
  classical
  exact ∀ n : ℕ, |(fun n : ℕ => if n.Prime ∧ 2 < n then ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) else 0) n| ≤ 1) := by
  classical
  intro n
  change |(if n.Prime ∧ 2 < n then ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) else 0)| ≤ 1
  by_cases hn : n.Prime ∧ 2 < n
  · rw [if_pos hn]
    have hchi := ZMod.χ₄_nat_eq_if_mod_four n
    have hcast : ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) = ((if n % 2 = 0 then (0 : ℤ) else if n % 4 = 1 then 1 else -1 : ℤ) : ℝ) := by
      rw [hchi]
    rw [hcast]
    split_ifs <;> norm_num
  · rw [if_neg hn]
    norm_num
