import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Goldbach.BsdClosureExportArithSeedsV2
import Conjectures.Goldbach.BsdClosurePlaceCompleteApprox

theorem Conjectures.Bsd.ClosurePlaceRoundArch : (∀ {K : Type*} [Field K] [NumberField K] (a : Conjectures.Bsd.SeedPlace.Divisor K), Conjectures.Bsd.SeedPlace.adelicCost K ≤ a.deg → ∀ (x : K) (y : Conjectures.Bsd.SeedPlace.Arch K → ℝ), ∃ t : Conjectures.Bsd.SeedPlace.AdFrame.lat a, (t : K) ≠ x ∧ ∀ i, |Conjectures.Bsd.SeedPlace.AdFrame.coord a i t - y i| ≤ 1) := by
  intro K _ _ a ha x y
  exact Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.AdFrame.round_arch a ha x y
