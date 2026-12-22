import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748DescentSupport

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open IsLocalRing

theorem cubic_exponent_dvd_three_of_unit_total {R F : Type*}
    [CommRing R] [IsDomain R] [ValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {π : R}
    (hπ : π ≠ 0) (hgen : maximalIdeal R = Ideal.span ({π} : Set R))
    (n : ℕ) (b m : Rˣ)
    (hpoint : let f := algebraMap R F
      lambdaCubicHasPoint (f π ^ n * f (b : R)) (f (m : R) / (f π ^ n * f (b : R)))) :
    3 ∣ n := by
  let f := algebraMap R F
  let P := f π
  let B := f (b : R)
  let M := f (m : R)
  let c := m * b⁻¹
  let r := Fin.ofNat 3 n
  let s := Fin.ofNat 3 (3 - r.val)
  have hP : P ≠ 0 := by simpa only [P, map_zero] using (IsFractionRing.injective R F).ne hπ
  have hB : B ≠ 0 := (b.isUnit.map f).ne_zero
  have hr : r.val = n % 3 := rfl
  have hs : s.val = (3 - r.val) % 3 := rfl
  have hrlt := r.isLt
  have hsum : (r.val + s.val) % 3 = 0 := by omega
  have hsum' : (n + s.val) % 3 = 0 := by omega
  let u := P ^ (n / 3)
  let v := (P ^ ((n + s.val) / 3))⁻¹
  have hu : u ≠ 0 := pow_ne_zero _ hP
  have hv : v ≠ 0 := inv_ne_zero (pow_ne_zero _ hP)
  have huPow : P ^ r.val * u ^ 3 = P ^ n := by
    dsimp only [u]
    rw [← pow_mul, ← pow_add, show r.val + (n / 3) * 3 = n by omega]
  have hvPow : v ^ 3 = (P ^ n * P ^ s.val)⁻¹ := by
    dsimp only [v]
    rw [inv_pow, ← pow_mul, ← pow_add, show (n + s.val) / 3 * 3 = n + s.val by omega]
  have hc : f (c : R) * B = M := by
    change f ((m : R) * (↑(b⁻¹) : R)) * f (b : R) = f (m : R)
    rw [← f.map_mul, mul_assoc, Units.inv_mul, mul_one]
  have hbn : (P ^ r.val * B) * u ^ 3 = P ^ n * B := by
    rw [mul_right_comm, huPow]
  have hcn : (P ^ s.val * f (c : R)) * v ^ 3 = M / (P ^ n * B) := by
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hP) hB)).mpr
    rw [hvPow]
    calc
      _ = (P ^ n * P ^ s.val) * (P ^ n * P ^ s.val)⁻¹ * (f (c : R) * B) := by ring
      _ = M := by rw [mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hP)),
        one_mul, hc]
  have hscaled : lambdaCubicHasPoint ((P ^ r.val * B) * u ^ 3)
      ((P ^ s.val * f (c : R)) * v ^ 3) := by
    rw [hbn, hcn]
    exact hpoint
  have hnormalized := (lambdaCubicHasPoint_cube_rescale _ _ _ _ hu hv).mp hscaled
  have hzero := cubic_normalized_valuations_eq_zero_of_unit_total hπ hgen r s hsum b c hnormalized
  exact Nat.dvd_of_mod_eq_zero (hr.symm.trans hzero.1)

end OEIS.A060748
