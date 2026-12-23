import Mathlib

theorem Conjectures.Goldbach.BsdClosureHwEventuallyLarge : (by classical exact ∀ (n : ℕ), ∀ᶠ p : Nat.Primes in Filter.cofinite, n < p.val) := by
  intro n
  rw [Filter.eventually_cofinite]
  have hinj : Set.InjOn (fun p : Nat.Primes => p.val) ((fun p : Nat.Primes => p.val) ⁻¹' (Set.Iic n)) := by
    intro a _ b _ h
    exact Subtype.ext h
  have hfin : ((fun p : Nat.Primes => p.val) ⁻¹' (Set.Iic n)).Finite :=
    Set.Finite.preimage hinj (Set.finite_Iic n)
  exact hfin.subset (by
    intro p hp
    exact le_of_not_gt hp)
