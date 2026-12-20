import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

open PowerSeries

namespace OEISPrimeFrobenius

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

/-- Reduce the coefficients of an integral power series modulo `p`. -/
def reduceCoeffs : PowerSeries ℤ →+* PowerSeries (ZMod p) :=
  PowerSeries.map (Int.castRingHom (ZMod p))

private theorem reduceCoeffs_X : reduceCoeffs p X = X := PowerSeries.map_X _

theorem frobenius_eq_expand (F : PowerSeries (ZMod p)) :
    F ^ p = PowerSeries.expand p hp.out.ne_zero F := by
  have h := PowerSeries.map_frobenius_expand p hp.out.ne_zero (f := F)
  rw [ZMod.frobenius_zmod p, PowerSeries.map_id] at h
  exact h.symm

theorem add_X_pow_frobenius (F : PowerSeries (ZMod p)) (n : ℕ) :
    (F + X ^ n) ^ p = PowerSeries.expand p hp.out.ne_zero F + X ^ (n * p) := by
  rw [frobenius_eq_expand p (F + X ^ n)]
  simp only [map_add, map_pow, PowerSeries.expand_X, ← pow_mul, Nat.mul_comm p n]

private theorem shifted_frobenius (F : PowerSeries (ZMod p)) (m : ℕ) :
    (1 + X ^ m * F) ^ p = 1 + X ^ (m * p) * PowerSeries.expand p hp.out.ne_zero F := by
  rw [frobenius_eq_expand p (1 + X ^ m * F)]
  simp only [map_add, map_one, map_mul, map_pow, PowerSeries.expand_X, ← pow_mul,
    Nat.mul_comm p m]

theorem shifted_pow (F : PowerSeries (ZMod p)) (m k : ℕ) :
    (1 + X ^ m * F) ^ (p * k) =
      (1 + X ^ (m * p) * PowerSeries.expand p hp.out.ne_zero F) ^ k := by
  rw [pow_mul, shifted_frobenius]

/-- A positive shift gives a unit over any commutative coefficient ring. -/
theorem isUnit_one_add_X_pow_mul {R : Type*} [CommRing R]
    (F : PowerSeries R) (m : ℕ) (hm : 0 < m) : IsUnit (1 + X ^ m * F) := by
  have h : PowerSeries.constantCoeff (1 + X ^ m * F) = 1 := by
    simp [Nat.ne_of_gt hm]
  rw [PowerSeries.isUnit_iff_constantCoeff, h]
  exact isUnit_one

/-- Interpret integer powers of the shifted series in the group of units. -/
theorem shifted_zpow (F : PowerSeries (ZMod p)) (m : ℕ)
    (u v : (PowerSeries (ZMod p))ˣ)
    (hu : (u : PowerSeries (ZMod p)) = 1 + X ^ m * F)
    (hv : (v : PowerSeries (ZMod p)) =
      1 + X ^ (m * p) * PowerSeries.expand p hp.out.ne_zero F) (k : ℤ) :
    u ^ ((p : ℤ) * k) = v ^ k := by
  have huv : u ^ p = v := by
    apply Units.ext
    change (u : PowerSeries (ZMod p)) ^ p = (v : PowerSeries (ZMod p))
    rw [hu, hv, shifted_frobenius]
  rw [zpow_mul, zpow_natCast, huv]

/-- Reduce one summand indexed by `n ≥ 0` in the original series. -/
theorem nonnegative_summand (F : PowerSeries ℤ) (n : ℕ) :
    reduceCoeffs p ((-1 : PowerSeries ℤ) ^ n * X ^ (p * n) * (F + X ^ n) ^ (p * n)) =
      (-1 : PowerSeries (ZMod p)) ^ n * X ^ (p * n) *
        (PowerSeries.expand p hp.out.ne_zero (reduceCoeffs p F) + X ^ (n * p)) ^ n := by
  have hbase :
      (reduceCoeffs p F + X ^ n) ^ (p * n) =
        (PowerSeries.expand p hp.out.ne_zero (reduceCoeffs p F) + X ^ (n * p)) ^ n := by
    rw [pow_mul, add_X_pow_frobenius]
  simp only [map_mul, map_pow, map_neg, map_one, map_add, reduceCoeffs_X, hbase]

/-- Reduce one shifted summand indexed by `-m`. Its original base is supplied as a unit. -/
theorem shifted_negative_summand (F : PowerSeries ℤ) (m : ℕ) (u : (PowerSeries ℤ)ˣ)
    (hu : (u : PowerSeries ℤ) = 1 + X ^ m * F) :
    ∃ v : (PowerSeries (ZMod p))ˣ,
      (v : PowerSeries (ZMod p)) =
        1 + X ^ (m * p) * PowerSeries.expand p hp.out.ne_zero (reduceCoeffs p F) ∧
      reduceCoeffs p ((-1 : PowerSeries ℤ) ^ m * X ^ (p * m * (m - 1)) *
        (↑(u ^ (-((p : ℤ) * (m : ℤ)))) : PowerSeries ℤ)) =
        (-1 : PowerSeries (ZMod p)) ^ m * X ^ (p * m * (m - 1)) *
          (↑(v ^ (-(m : ℤ))) : PowerSeries (ZMod p)) := by
  let U := Units.map (reduceCoeffs p).toMonoidHom u
  have hU : (U : PowerSeries (ZMod p)) = 1 + X ^ m * reduceCoeffs p F := by
    change reduceCoeffs p (u : PowerSeries ℤ) = _
    simp only [hu, map_add, map_one, map_mul, map_pow, reduceCoeffs_X]
  have hv : (↑(U ^ p) : PowerSeries (ZMod p)) =
      1 + X ^ (m * p) * PowerSeries.expand p hp.out.ne_zero (reduceCoeffs p F) := by
    change (U : PowerSeries (ZMod p)) ^ p = _
    rw [hU, shifted_frobenius]
  refine ⟨U ^ p, hv, ?_⟩
  have hpower := shifted_zpow p (reduceCoeffs p F) m U (U ^ p) hU hv (-(m : ℤ))
  have hmap : reduceCoeffs p (↑(u ^ (-((p : ℤ) * (m : ℤ)))) : PowerSeries ℤ) =
      (↑((U ^ p) ^ (-(m : ℤ))) : PowerSeries (ZMod p)) := by
    change (↑(Units.map (reduceCoeffs p).toMonoidHom (u ^ (-((p : ℤ) * (m : ℤ))))) :
      PowerSeries (ZMod p)) = _
    rw [map_zpow, ← mul_neg]
    exact congrArg (fun w : (PowerSeries (ZMod p))ˣ => (w : PowerSeries (ZMod p))) hpower
  simp only [map_mul, map_pow, map_neg, map_one, reduceCoeffs_X, hmap]

end

end OEISPrimeFrobenius
