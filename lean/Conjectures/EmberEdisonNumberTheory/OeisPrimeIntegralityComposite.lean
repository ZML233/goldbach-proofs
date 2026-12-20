import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBilateralCoefficients.BilateralCoefficients
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityLowModel
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBinomialCoefficients
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityCompositeObstruction

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#4-p-composite--f--zx
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityComposite : (∀ (p : ℕ) (F : PowerSeries ℚ), 2 ≤ p → ¬ p.Prime →
  (∀ n : ℕ, A380681.Bilateral.diagonalCoeff p n F = if n = 0 then (p : ℚ) else 0) →
  ¬ ∃ A : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) A = F) := by
  intro p F hp hcomp hF
  rintro ⟨A, hA⟩
  obtain ⟨hndvd, hbound⟩ := Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityCompositeObstruction p hp hcomp
  let q := p.minFac
  let j := q - 1
  have hq : 0 < q := Nat.minFac_pos p
  have hj : j + 1 = q := by dsimp [j]; omega
  have hlt : j + 1 < p := by
    have : j ≤ p - 2 := hbound
    omega
  have hmodel := Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityLowModel p F hp hF j hlt
  have hcoeff := Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBinomialCoefficients p q (by omega)
  rw [hj] at hmodel
  rw [← hmodel, ← hA, PowerSeries.coeff_map] at hcoeff
  have hrat : (q.factorial : ℚ) * (↑(PowerSeries.coeff j A) : ℚ) =
      (↑((Finset.range q).prod (fun i => 1 + i * p)) : ℚ) := by
    simpa only [Int.coe_castRingHom, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using hcoeff
  have heq : (q.factorial : ℤ) * PowerSeries.coeff j A =
      (↑((Finset.range q).prod (fun i => 1 + i * p)) : ℤ) := by
    exact_mod_cast hrat
  apply hndvd
  refine ⟨(PowerSeries.coeff j A).natAbs, ?_⟩
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using (congrArg Int.natAbs heq).symm
