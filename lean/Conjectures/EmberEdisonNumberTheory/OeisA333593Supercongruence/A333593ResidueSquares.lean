import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://oeis.org/A333593
-/

open scoped BigOperators

namespace Oeis.A333593

noncomputable section

private def inverseSquareOnUnits {q : ℕ} (a : ZMod q) : ZMod q := by
  classical
  exact if IsUnit a then (a⁻¹) ^ 2 else 0

private theorem inverseSquareOnUnits_sum_zero {q : ℕ} [NeZero q]
    (h2 : IsUnit (2 : ZMod q)) (h3 : IsUnit (3 : ZMod q)) :
    (∑ a : ZMod q, inverseSquareOnUnits a) = 0 := by
  classical
  let R := ZMod q
  let e : R ≃ R :=
    ⟨fun a => 2 * a, fun a => (2 : R)⁻¹ * a,
      fun a => by
        change (2 : R)⁻¹ * (2 * a) = a
        rw [← mul_assoc, ZMod.inv_mul_of_unit _ h2, one_mul],
      fun a => by
        change (2 : R) * ((2 : R)⁻¹ * a) = a
        rw [← mul_assoc, ZMod.mul_inv_of_unit _ h2, one_mul]⟩
  have hterm (a : R) : (4 : R) * inverseSquareOnUnits (e a) = inverseSquareOnUnits a := by
    change (4 : R) * inverseSquareOnUnits (2 * a) = inverseSquareOnUnits a
    by_cases ha : IsUnit a
    · have h2a : IsUnit (2 * a) := h2.mul ha
      have hinv : (2 * a)⁻¹ = (2 : R)⁻¹ * a⁻¹ := by
        apply ZMod.inv_eq_of_mul_eq_one
        calc
          _ = ((2 : R) * (2 : R)⁻¹) * (a * a⁻¹) := by ac_rfl
          _ = 1 := by rw [ZMod.mul_inv_of_unit _ h2, ZMod.mul_inv_of_unit _ ha, one_mul]
      simp only [inverseSquareOnUnits, ha, h2a, ite_true, hinv]
      calc
        _ = ((2 : R) * (2 : R)⁻¹) ^ 2 * (a⁻¹) ^ 2 := by ring
        _ = _ := by rw [ZMod.mul_inv_of_unit _ h2, one_pow, one_mul]
    · have h2a : ¬ IsUnit (2 * a) := fun h => ha (isUnit_of_mul_isUnit_right h)
      simp [inverseSquareOnUnits, ha, h2a]
  let S : R := ∑ a : R, inverseSquareOnUnits a
  have h4 : (4 : R) * S = S := by
    calc
      _ = (4 : R) * ∑ a : R, inverseSquareOnUnits (e a) := by
        rw [Equiv.sum_comp e inverseSquareOnUnits]
      _ = S := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => hterm a
  have hzero : (3 : R) * S = 0 := by linear_combination h4
  have h := congrArg (fun a : R => (3 : R)⁻¹ * a) hzero
  simpa only [← mul_assoc, ZMod.inv_mul_of_unit _ h3, one_mul, mul_zero] using h

private theorem finEquiv_eq_natCast {n : ℕ} [NeZero n] (b : Fin n) :
    ZMod.finEquiv n b = (b.val : ZMod n) := by
  cases n with
  | zero => exact b.elim0
  | succ n => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (n + 1) b)).symm

theorem sum_inverse_squares_nonmultiples_zero {p d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : 0 < d) (len : ℕ) :
    (∑ a ∈ (Finset.range (len * p ^ d)).filter (fun a => ¬ p ∣ a),
      ((a : ZMod (p ^ d))⁻¹) ^ 2) = 0 := by
  classical
  let q := p ^ d
  let R := ZMod q
  let _ : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hunit (n : ℕ) (hn : 0 < n) (hlt : n < p) : IsUnit (n : R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hd).mpr fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hn h)
  have h2 : IsUnit (2 : R) := by simpa only [Nat.cast_ofNat] using hunit 2 (by omega) (by omega)
  have h3 : IsUnit (3 : R) := by simpa only [Nat.cast_ofNat] using hunit 3 (by omega) (by omega)
  calc
    _ = ∑ a ∈ Finset.range (len * q), inverseSquareOnUnits (a : R) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha : IsUnit (a : R) ↔ ¬ p ∣ a := ZMod.isUnit_natCast_iff_not_dvd_pow hp hd
      by_cases h : ¬ p ∣ a
      · rw [ite_eq_left h, inverseSquareOnUnits, ite_eq_left (ha.mpr h)]
      · have hu : ¬ IsUnit (a : R) := fun hunit => h (ha.mp hunit)
        rw [ite_eq_right h, inverseSquareOnUnits, ite_eq_right hu]
    _ = ∑ K : Fin len, ∑ b : Fin q, inverseSquareOnUnits (ZMod.finEquiv q b) := by
      rw [← Fin.sum_univ_eq_sum_range,
        ← Equiv.sum_comp (finProdFinEquiv : Fin len × Fin q ≃ Fin (len * q)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun b _ => ?_
      change inverseSquareOnUnits ((b.val + q * K.val : ℕ) : R) =
        inverseSquareOnUnits (ZMod.finEquiv q b)
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, finEquiv_eq_natCast]
    _ = 0 := by
      have hsum : (∑ b : Fin q, inverseSquareOnUnits (ZMod.finEquiv q b)) = 0 :=
        (Equiv.sum_comp (ZMod.finEquiv q).toEquiv inverseSquareOnUnits).trans
          (inverseSquareOnUnits_sum_zero h2 h3)
      exact Finset.sum_eq_zero fun _ _ => hsum

end

end Oeis.A333593
