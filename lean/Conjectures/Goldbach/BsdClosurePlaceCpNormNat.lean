import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlaceCpNormNat : (by classical exact ∀ (p : Nat.Primes) (x : ℕ), ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ = ‖(x : Padic p.val)‖) := by
  intro p x
  have h : ((x : Padic p.val) : Conjectures.Bsd.SeedPlace.Cp p) = (x : Conjectures.Bsd.SeedPlace.Cp p) := by push_cast; rfl
  rw [← h]
  exact PadicComplex.norm_extends' (p := p.val) (x := (x : Padic p.val))
