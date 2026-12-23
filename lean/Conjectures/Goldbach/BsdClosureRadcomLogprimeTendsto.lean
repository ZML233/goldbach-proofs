import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomLogprimeTendsto : (by classical exact Filter.Tendsto (fun p : Nat.Primes => Real.log (p.val : ℝ)) Filter.cofinite Filter.atTop) := by
  refine Filter.tendsto_atTop.mpr ?_
  intro x
  apply Filter.eventually_cofinite.mpr
  apply Set.Finite.of_finite_image (f := fun p : Nat.Primes => p.val) _ Subtype.val_injective.injOn
  apply (Set.finite_Iic ⌊Real.exp x⌋₊).subset
  rintro _ ⟨p,hp,rfl⟩
  have hpos : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  exact Nat.le_floor ((Real.log_le_iff_le_exp hpos).mp (lt_of_not_ge hp).le)
