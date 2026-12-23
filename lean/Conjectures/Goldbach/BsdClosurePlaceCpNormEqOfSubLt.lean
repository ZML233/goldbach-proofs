import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlaceCpNormEqOfSubLt : (by classical exact ∀ {p : Nat.Primes} {x y : Conjectures.Bsd.SeedPlace.Cp p}, ‖x - y‖ < ‖y‖ → ‖x‖ = ‖y‖) := by
  classical
  intro p x y h
  apply le_antisymm
  · rw [← sub_add_cancel x y]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.le le_rfl)
  · have h' := IsUltrametricDist.norm_add_le_max (y - x) x
    rw [sub_add_cancel, norm_sub_rev] at h'
    exact (le_max_iff.mp h').resolve_left h.not_ge
