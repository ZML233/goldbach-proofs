import Mathlib

theorem Conjectures.CenterManuscripts.ChenFactorStrict : (by
  classical
  exact ∀ r q : ℕ, Nat.Prime q → (r : ℝ) ≤ (q : ℝ)^((93241:ℝ)/125000) → r < q) := by
  intro r q hq hr
  have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have h : (r : ℝ) < (q : ℝ) :=
    hr.trans_lt (Real.rpow_lt_self_of_one_lt hq' (by norm_num))
  exact_mod_cast h
