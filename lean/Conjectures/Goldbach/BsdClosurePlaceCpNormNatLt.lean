import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlaceCpNormNatLt : (by classical exact ∀ (p : Nat.Primes) (x : ℕ), ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ < 1 ↔ p.val ∣ x) := by
  intro p x
  have h : ((x : Padic p.val) : Conjectures.Bsd.SeedPlace.Cp p) = (x : Conjectures.Bsd.SeedPlace.Cp p) := by push_cast; rfl
  rw [← h, PadicComplex.norm_extends']
  exact Padic.norm_natCast_lt_one_iff
