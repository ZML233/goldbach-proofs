import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/- Problem and mathematical background: Ziyu Neroli, Odd determinants of
   Fibonacci convolutions, Base408.lean and Seq408.lean in
   GFRIEND-Eunha-Yuju/Some-conjectures@846b13f23c0eaf4ed5303e6f6726056718a91dfd.
   Independent formalization for the bilateral generating-function statement. -/
open PowerSeries

noncomputable section
namespace FibBilateral

private def q : PowerSeries ℚ := 1 - X - X ^ 2
private def series (k : ℕ) := (q⁻¹ * X) ^ k

-- Deleting the constant term makes the zeroth layer identically zero.
private def layer (k : ℕ) (z : ℤ) : ℚ :=
  if z = 0 then 0 else
  if 0 ≤ z then coeff z.toNat (series k)
  else (-1 : ℚ) ^ (-z + 1) * coeff (-z).toNat (series k)

private theorem coeffStep (k n : ℕ) :
    coeff (n + 2) (series (k + 1)) - coeff (n + 1) (series (k + 1)) -
      coeff n (series (k + 1)) = coeff (n + 1) (series k) := by
  have hq : constantCoeff q ≠ 0 := by simp [q]
  have hs : series (k + 1) * q = series k * X := by
    unfold series
    rw [pow_succ, mul_assoc, mul_right_comm q⁻¹ X q,
      PowerSeries.inv_mul_cancel q hq, one_mul]
  have shift (p : PowerSeries ℚ) :
      coeff (n + 2) (p * X) = coeff (n + 1) p := by
    simpa only [pow_one] using coeff_mul_X_pow p 1 (n + 1)
  have h := congrArg (coeff (n + 2)) hs
  unfold q at h
  simp only [mul_sub, mul_one, map_sub, shift, coeff_mul_X_pow] at h
  exact h

private theorem constantZero (k : ℕ) : coeff 0 (series (k + 1)) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [series]

private theorem rightVal (k n : ℕ) :
    layer k ((n + 1 : ℕ) : ℤ) = coeff (n + 1) (series k) := by
  unfold layer
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Int.toNat_natCast]

private theorem leftVal (k n : ℕ) :
    layer k (-((n + 1 : ℕ) : ℤ)) =
      (-1 : ℚ) ^ (n + 2) * coeff (n + 1) (series k) := by
  unfold layer
  rw [ite_eq_right (by omega), ite_eq_right (by omega), neg_neg, Int.toNat_natCast,
      show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by omega, zpow_natCast]

private theorem rightAll (k n : ℕ) :
    layer (k + 1) n = coeff n (series (k + 1)) := by
  cases n with
  | zero => simp [layer, constantZero]
  | succ n => exact rightVal _ n

private theorem leftAll (k n : ℕ) :
    layer (k + 1) (-(n : ℤ)) = (-1 : ℚ) ^ (n + 1) * coeff n (series (k + 1)) := by
  cases n with
  | zero => simp [layer, constantZero]
  | succ n => exact leftVal _ n

private theorem layerZero (z : ℤ) : layer 0 z = 0 := by
  unfold layer
  split
  · rfl
  · split
    · rw [series, pow_zero, coeff_one, ite_eq_right (by omega)]
    · rw [series, pow_zero, coeff_one, ite_eq_right (by omega), mul_zero]

private theorem centered (k : ℕ) (z : ℤ) :
    layer (k + 1) (z + 1) - layer (k + 1) z - layer (k + 1) (z - 1) =
      layer k z := by
  by_cases hz : z = 0
  · subst z
    simp [layer]
  by_cases hp : 0 < z
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = ((n + 1 : ℕ) : ℤ) :=
      ⟨z.toNat - 1, by omega⟩
    rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by omega,
        show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
        rightAll k (n + 2), rightAll k (n + 1), rightAll k n, rightVal k n]
    exact coeffStep k n
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = -((n + 1 : ℕ) : ℤ) :=
      ⟨(-z).toNat - 1, by omega⟩
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega,
        show -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) by omega,
        leftAll k n, leftAll k (n + 1), leftAll k (n + 2), leftVal k n,
        ← coeffStep k n, pow_succ (-1 : ℚ) (n + 2), pow_succ (-1 : ℚ) (n + 1)]
    ring

private def diff (b : ℤ → ℚ) (n : ℤ) := b (n + 2) - b (n + 1) - b n

private theorem shifted (k : ℕ) (t : ℤ) :
    diff^[k] (fun n => layer k (n + t)) = 0 := by
  induction k generalizing t with
  | zero =>
    rw [Function.iterate_zero_apply]
    funext n
    exact layerZero _
  | succ k ih =>
    have step : diff (fun n => layer (k + 1) (n + t)) =
        (fun n => layer k (n + (t + 1))) := by
      funext n
      change layer (k + 1) (n + 2 + t) - layer (k + 1) (n + 1 + t) -
        layer (k + 1) (n + t) = layer k (n + (t + 1))
      simpa only [show n + (t + 1) + 1 = n + 2 + t by omega,
        show n + (t + 1) - 1 = n + t by omega,
        show n + 1 + t = n + (t + 1) by omega] using centered k (n + (t + 1))
    rw [Function.iterate_succ_apply, step]
    exact ih (t + 1)

end FibBilateral
open FibBilateral

theorem Conjectures.CenterManuscripts.FibonacciIteratedDifference : (by
  classical
  exact ∀ r : ℕ, let F := (((1-PowerSeries.X-PowerSeries.X^2 : PowerSeries ℚ)⁻¹)*PowerSeries.X)^(r+1); let a := fun n : ℤ => if 0 ≤ n then PowerSeries.coeff n.toNat F else (-1 : ℚ)^(-n+1) * PowerSeries.coeff (-n).toNat F; (fun b : ℤ → ℚ => fun n : ℤ => b (n+2) - b (n+1) - b n)^[r+1] a = 0) := by
  classical
  intro r F a
  have ha : a = layer (r + 1) := by
    funext z
    unfold layer
    by_cases hz : z = 0
    · subst z
      unfold a
      rw [ite_eq_left le_rfl, ite_eq_left rfl]
      exact constantZero r
    · rw [ite_eq_right hz]
      rfl
  rw [ha]
  change diff^[r + 1] (layer (r + 1)) = 0
  simpa only [add_zero] using shifted (r + 1) 0

end
