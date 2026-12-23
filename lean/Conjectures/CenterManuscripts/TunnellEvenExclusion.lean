import Mathlib.Data.Int.Notation

theorem Conjectures.CenterManuscripts.TunnellEvenExclusion : (by
  classical
  exact ∀ x y z u m : ℤ, 8 ∣ u → (2*m) % 8 = 6 → x^2+4*y^2+u*z^2 ≠ m) := by
  intro x y z u m hu hm h
  obtain ⟨v, rfl⟩ := hu
  have hx : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
    have table : ∀ i : Fin 4, let j := (i.val : ℤ); (j*j) % 4 = 0 ∨ (j*j) % 4 = 1 := by decide
    have h := table ⟨(x % 4).toNat, by omega⟩
    have e : (((x % 4).toNat : Nat) : ℤ) = x % 4 := by omega
    dsimp only at h
    rw [e] at h
    rw [show x^2 = x*x by rw [Int.pow_succ, Int.pow_one], Int.mul_emod]
    exact h
  rw [Int.mul_assoc (8:ℤ)] at h
  omega
