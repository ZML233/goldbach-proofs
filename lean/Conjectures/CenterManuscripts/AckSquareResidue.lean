import Mathlib.Algebra.Ring.Parity

theorem Conjectures.CenterManuscripts.AckSquareResidue : (by
  classical
  exact ∀ k d : ℕ, (k^2*d % 8 = 5 ∨ k^2*d % 8 = 6 ∨ k^2*d % 8 = 7) → Odd k ∧ d % 8 = k^2*d % 8) := by
  intro k d h
  have ht : ∀ a b : Fin 8, let v := a.val^2 * b.val % 8; v = 5 ∨ v = 6 ∨ v = 7 → a.val % 2 = 1 ∧ b.val = v := by decide
  have e : k^2 * d % 8 = ((k % 8)^2 * (d % 8)) % 8 := by
    conv => lhs; rw [Nat.mul_mod, Nat.pow_mod]
    conv => rhs; rw [Nat.mul_mod, Nat.mod_mod d 8]
  rw [e] at h ⊢
  have r := ht ⟨k % 8, by omega⟩ ⟨d % 8, by omega⟩ h
  exact ⟨by rw [Nat.odd_iff]; have : k % 8 % 2 = 1 := r.1; omega, r.2⟩
