import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlaceCofiniteUnram : (by classical exact ∀ (K : Type*) [Field K] [NumberField K], ∀ᶠ p in Filter.cofinite, Conjectures.Bsd.SeedPlace.Unram K p) := by
  intro K _ _
  set N : ℕ := (NumberField.discr K).natAbs
  have hN : N ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)
  have hfin : ({p : Nat.Primes | p.val ≤ N} : Set Nat.Primes).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    exact (Set.finite_le_nat N).subset (by rintro _ ⟨p, hp, rfl⟩; exact hp)
  refine Filter.mem_of_superset hfin.compl_mem_cofinite ?_
  intro p hp hdvd
  apply hp
  show p.val ≤ N
  have hdvdN : p.val ∣ N := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvdN
