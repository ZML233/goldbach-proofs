import Mathlib

theorem Conjectures.Goldbach.BsdClosurePntFiniteLogpLe : (by classical exact ∀ x : ℝ, {p : Nat.Primes | Real.log p.val ≤ x}.Finite) := by
  intro x
  apply Set.Finite.of_finite_image (f := fun p : Nat.Primes => p.val) _ Subtype.val_injective.injOn
  apply (Set.finite_Iic ⌊Real.exp x⌋₊).subset
  rintro _ ⟨p,hp,rfl⟩
  have hpos : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  exact Nat.le_floor ((Real.log_le_iff_le_exp hpos).mp hp)
