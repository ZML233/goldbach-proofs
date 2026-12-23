import Mathlib

theorem Conjectures.CenterManuscripts.FibreBezout : (by
  classical
  exact ∀ (K : Type) [Field K] (h g : Polynomial K), IsCoprime h g → ∀ x : K, h.eval x = 0 → g.eval x ≠ 0) := by
  classical
  intro K _ h g hc x hx
  rcases hc with ⟨a, b, hab⟩
  have he := congrArg (fun p : Polynomial K => p.eval x) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hx, mul_zero,
    zero_add] at he
  intro hg
  rw [hg, mul_zero] at he
  exact zero_ne_one he
