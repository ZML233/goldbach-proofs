import Mathlib

theorem Conjectures.CenterManuscripts.ElliottUnitDichotomy : (
by
  classical
  exact ∀ f : ℕ → ℂ, (∀ m n, 0 < m → 0 < n → Nat.Coprime m n → f (m*n)=f m*f n) → f 1=1 ∨ ∀ n, 0 < n → f n=0) := by
  classical
  intro f hf
  have h1 : f 1 = 0 ∨ f 1 = 1 := by
    have h11 := hf 1 1 (by norm_num) (by norm_num) (Nat.coprime_one_left 1)
    simp only [one_mul] at h11
    have hfactor : f 1 * (f 1 - 1) = 0 := by
      rw [mul_sub, mul_one, ← h11, sub_self]
    rcases mul_eq_zero.mp hfactor with h0 | h1
    · left; exact h0
    · right; exact sub_eq_zero.mp h1
  rcases h1 with h0 | h1
  · right
    intro n hn
    have hc := hf 1 n (by norm_num) hn (Nat.coprime_one_left n)
    simpa [h0] using hc
  · exact Or.inl h1
