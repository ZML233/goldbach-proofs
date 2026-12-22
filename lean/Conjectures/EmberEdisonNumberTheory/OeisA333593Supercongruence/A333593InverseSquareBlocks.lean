import Conjectures.EmberEdisonNumberTheory.OeisA333593Supercongruence.A333593NonmultipleBridge
import Conjectures.EmberEdisonNumberTheory.OeisA333593Supercongruence.A333593Nonmultiples

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://oeis.org/A333593
-/

open Polynomial
open scoped BigOperators

namespace Oeis.A333593

private theorem two_isUnit_primePower {p d : ℕ} (hp : p.Prime) (ho : Odd p) (hd : 0 < d) :
    IsUnit (2 : ZMod (p ^ d)) := by
  change IsUnit ((2 : ℕ) : ZMod (p ^ d))
  refine (ZMod.isUnit_natCast_iff_not_dvd_pow hp hd).2 fun h => ?_
  have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
  have htwo := hp.two_le
  obtain ⟨j, hj⟩ := ho
  omega

private noncomputable def centeredResidue (p d : ℕ) (b : Fin (p - 1)) : ZMod (p ^ d) :=
  2 * ((b.val + 1 : ℕ) : ZMod (p ^ d)) - p

private theorem centeredResidue_isUnit {p d : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : 0 < d) (b : Fin (p - 1)) : IsUnit (centeredResidue p d b) := by
  have hj : ¬ p ∣ b.val + 1 := by
    intro hdiv
    have hle := Nat.le_of_dvd (Nat.succ_pos b.val) hdiv
    have hb := b.isLt
    omega
  have hunit := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hd).mpr hj
  have hpzero : (p : ZMod (p ^ d)) ^ d = 0 :=
    (Nat.cast_pow p d).symm.trans (ZMod.natCast_self _)
  have hnil : IsNilpotent (-(p : ZMod (p ^ d))) := ⟨d, by
    rw [neg_pow, hpzero, mul_zero]⟩
  rw [centeredResidue, sub_eq_add_neg]
  exact hnil.isUnit_add_left_of_commute ((two_isUnit_primePower hp ho hd).mul hunit)
    (Commute.all _ _)

private theorem inverse_square_add_truncation {q n : ℕ} (y u : ZMod q)
    (hu : IsUnit u) (hyu : IsUnit (y + u)) (hy : y ^ n = 0) :
    ((y + u)⁻¹) ^ 2 = ∑ e ∈ Finset.range n,
      ((e : ZMod q) + 1) * (-1 : ZMod q) ^ e * (u⁻¹) ^ (e + 2) * y ^ e := by
  let z := y * u⁻¹
  have hz : z ^ n = 0 := by rw [show z = y * u⁻¹ from rfl, mul_pow, hy, zero_mul]
  have hzu : (y + u) * u⁻¹ = 1 + z := by
    rw [add_mul, ZMod.mul_inv_of_unit u hu, add_comm]
  have hleft : (y + u) ^ 2 * ((y + u)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, ZMod.mul_inv_of_unit _ hyu, one_pow]
  have hright : (y + u) ^ 2 *
      ((u⁻¹) ^ 2 * ∑ e ∈ Finset.range n, ((e : ZMod q) + 1) * (-z) ^ e) = 1 := by
    rw [← mul_assoc, ← mul_pow, hzu]
    exact one_add_square_mul_truncated_inverse z n hz
  calc
    ((y + u)⁻¹) ^ 2 = ((y + u) ^ 2)⁻¹ := (ZMod.inv_eq_of_mul_eq_one q _ _ hleft).symm
    _ = (u⁻¹) ^ 2 * ∑ e ∈ Finset.range n, ((e : ZMod q) + 1) * (-z) ^ e :=
      ZMod.inv_eq_of_mul_eq_one q _ _ hright
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [neg_pow z e]
      dsimp only [z]
      rw [mul_pow y (u⁻¹) e, pow_add (u⁻¹) e 2]
      ring

private theorem inverse_square_block_term {p d : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : 0 < d) (K : ℕ) (b : Fin (p - 1)) :
    let R := ZMod (p ^ d)
    (((p * K + (b.val + 1) : ℕ) : R)⁻¹) ^ 2 =
      ∑ e ∈ Finset.range d, (4 : R) * ((e : R) + 1) * (-1 : R) ^ e *
        ((centeredResidue p d b)⁻¹) ^ (e + 2) *
        ((p : R) * (2 * (K : R) + 1)) ^ e := by
  let R := ZMod (p ^ d)
  let k : ℕ := p * K + (b.val + 1)
  let y : R := (p : R) * (2 * (K : R) + 1)
  let u := centeredResidue p d b
  change ((k : R)⁻¹) ^ 2 =
    ∑ e ∈ Finset.range d, (4 : R) * ((e : R) + 1) * (-1 : R) ^ e * (u⁻¹) ^ (e + 2) * y ^ e
  have htwo : IsUnit (2 : R) := two_isUnit_primePower hp ho hd
  have hnot : ¬ p ∣ k := not_dvd_block_index (by omega) (by have := b.isLt; omega)
  have hk : IsUnit (k : R) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hd).mpr hnot
  have hsum : y + u = 2 * (k : R) := by
    dsimp only [y, u, centeredResidue, k]
    push_cast
    ring
  have hyu : IsUnit (y + u) := hsum.symm ▸ htwo.mul hk
  have hpzero : (p : R) ^ d = 0 := (Nat.cast_pow p d).symm.trans (ZMod.natCast_self _)
  have hy : y ^ d = 0 := by
    dsimp only [y]
    rw [mul_pow, hpzero, zero_mul]
  have hinv : (k : R)⁻¹ = 2 * (y + u)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [← mul_assoc, mul_comm (k : R) 2, ← hsum, ZMod.mul_inv_of_unit _ hyu]
  calc
    ((k : R)⁻¹) ^ 2 = (4 : R) * ((y + u)⁻¹) ^ 2 := by rw [hinv, mul_pow]; norm_num
    _ = _ := by
      rw [inverse_square_add_truncation y u (centeredResidue_isUnit hp ho hd b) hyu hy,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring

private noncomputable def inverseSquareCoefficient (p d e : ℕ) : ZMod (p ^ d) :=
  ∑ b : Fin (p - 1), (-1 : ZMod (p ^ d)) ^ (b.val + 1) *
    ((centeredResidue p d b)⁻¹) ^ (e + 2)

private theorem inverseSquareCoefficient_even {p d : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : 0 < d) (e : ℕ) (he : Even e) : inverseSquareCoefficient p d e = 0 := by
  let R := ZMod (p ^ d)
  apply (ZMod.add_self_eq_zero_iff_eq_zero (ho.pow (n := d))).mp
  apply eq_neg_iff_add_eq_zero.mp
  unfold inverseSquareCoefficient
  rw [← Finset.sum_neg_distrib]
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (Finset.sum_congr rfl fun b _ => ?_)
  simp only [Fin.revPerm_apply]
  have hvals : b.rev.val + 1 + (b.val + 1) = p := by
    have hb := b.isLt
    rw [Fin.val_rev]
    omega
  have hsign_pair : (-1 : R) ^ (b.rev.val + 1) * (-1 : R) ^ (b.val + 1) = -1 := by
    rw [← pow_add, hvals, ho.neg_one_pow]
  have hsign_sq : (-1 : R) ^ (b.val + 1) * (-1 : R) ^ (b.val + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hsign : (-1 : R) ^ (b.rev.val + 1) = -((-1 : R) ^ (b.val + 1)) := by
    calc
      _ = (-1 : R) ^ (b.rev.val + 1) * ((-1 : R) ^ (b.val + 1) * (-1 : R) ^ (b.val + 1)) := by
        rw [hsign_sq, mul_one]
      _ = _ := by rw [← mul_assoc, hsign_pair, neg_one_mul]
  have hvalcast := congrArg (fun a : ℕ => (a : R)) hvals
  have hres : centeredResidue p d b.rev = -centeredResidue p d b := by
    unfold centeredResidue
    push_cast at hvalcast ⊢
    linear_combination 2 * hvalcast
  have hinv : (-centeredResidue p d b)⁻¹ = -((centeredResidue p d b)⁻¹) := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [neg_mul_neg, ZMod.mul_inv_of_unit _ (centeredResidue_isUnit hp ho hd b)]
  have hEven : Even (e + 2) := he.add (by decide)
  rw [hsign, hres, hinv, hEven.neg_pow, neg_mul]

private theorem alternatingInverseSquareSum_truncation {p d : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : 0 < d) (K : ℕ) :
    let R := ZMod (p ^ d)
    alternatingInverseSquareSum p d K =
      ∑ e ∈ Finset.range d, ((4 : R) * ((e : R) + 1) * (-1 : R) ^ e *
        (p : R) ^ e * (2 * (K : R) + 1) ^ e) * inverseSquareCoefficient p d e := by
  let R := ZMod (p ^ d)
  change alternatingInverseSquareSum p d K = _
  unfold alternatingInverseSquareSum
  simp_rw [inverse_square_block_term hp ho hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [inverseSquareCoefficient, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_pow]
  ring

private theorem centered_power_reflectsOdd {e : ℕ} (he : Odd e) :
    ReflectsOdd ((2 * X + 1 : Polynomial ℤ) ^ e) := by
  have h : (2 * X + 1 : Polynomial ℤ).comp (-1 - X) = -(2 * X + 1) := by
    simp only [add_comp, mul_comp, ofNat_comp, X_comp, one_comp]
    ring
  unfold ReflectsOdd
  rw [pow_comp, h, he.neg_pow]

private theorem centered_weighted_pow_sum_zero {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (m len r e : ℕ) (he : Odd e) :
    let R := ZMod (p ^ (r + 1))
    (p : R) ^ e * (∑ K : Fin (len * p ^ r), (-1 : R) ^ K.val *
      (Nat.choose (m * p ^ r + K.val) K.val : R) ^ 2 * (2 * (K.val : R) + 1) ^ e) = 0 := by
  let R := ZMod (p ^ (r + 1))
  let S : ℤ := ∑ K : Fin (len * p ^ r), (-1 : ℤ) ^ K.val *
    (Nat.choose (m * p ^ r + K.val) K.val : ℤ) ^ 2 * (2 * (K.val : ℤ) + 1) ^ e
  obtain ⟨z, hz⟩ : ((p ^ r : ℕ) : ℤ) ∣ S := by
    simpa [S, oddWeightedSum, eval_pow, eval_add, eval_mul] using
      pow_dvd_oddWeightedSum_choose_sq hp ho m len r (centered_power_reflectsOdd he)
  have hcast : (S : R) = (p : R) ^ r * (z : R) := by
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Nat.cast_pow] using
      congrArg (fun a : ℤ => (a : R)) hz
  change (p : R) ^ e * _ = 0
  have hsum : (S : R) = ∑ K : Fin (len * p ^ r), (-1 : R) ^ K.val *
      (Nat.choose (m * p ^ r + K.val) K.val : R) ^ 2 * (2 * (K.val : R) + 1) ^ e := by
    simp only [S, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_two,
      Int.cast_natCast, Int.cast_add]
  rw [← hsum, hcast, ← mul_assoc, ← pow_add (p : R) e r]
  have heq : e + r = (r + 1) + (e - 1) := by obtain ⟨j, hj⟩ := he; omega
  have hpzero : (p : R) ^ (r + 1) = 0 :=
    (Nat.cast_pow p (r + 1)).symm.trans (ZMod.natCast_self _)
  rw [heq, pow_add (p : R) (r + 1) (e - 1), hpzero, zero_mul, zero_mul]

theorem weighted_inverseSquareSum_zero {p : ℕ} (hp : p.Prime) (ho : Odd p) (m len r : ℕ) :
    let R := ZMod (p ^ (r + 1))
    (∑ K : Fin (len * p ^ r), (-1 : R) ^ K.val *
      (Nat.choose (m * p ^ r + K.val) K.val : R) ^ 2 *
      alternatingInverseSquareSum p (r + 1) K.val) = 0 := by
  let R := ZMod (p ^ (r + 1))
  change (∑ K : Fin (len * p ^ r), (-1 : R) ^ K.val *
    (Nat.choose (m * p ^ r + K.val) K.val : R) ^ 2 *
    alternatingInverseSquareSum p (r + 1) K.val) = 0
  simp_rw [alternatingInverseSquareSum_truncation hp ho (Nat.succ_pos r), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases he : Even e
  · simp only [inverseSquareCoefficient_even hp ho (Nat.succ_pos r) e he, mul_zero,
      Finset.sum_const_zero]
  · have heodd := Nat.not_even_iff_odd.mp he
    calc
      _ = ((4 : R) * ((e : R) + 1) * (-1 : R) ^ e * inverseSquareCoefficient p (r + 1) e) *
        ((p : R) ^ e * (∑ K : Fin (len * p ^ r), (-1 : R) ^ K.val *
          (Nat.choose (m * p ^ r + K.val) K.val : R) ^ 2 * (2 * (K.val : R) + 1) ^ e)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun K _ => by ring
      _ = 0 := by rw [centered_weighted_pow_sum_zero hp ho m len r e heodd, mul_zero]

theorem pow_dvd_nonmultiple_sum {p : ℕ} (hp : p.Prime) (ho : Odd p) (m len r : ℕ) :
    (↑(p ^ (3 * (r + 1))) : ℤ) ∣
      ∑ k ∈ (Finset.range (p * (len * p ^ r) + 1)).filter (fun k => ¬ p ∣ k),
        (-1 : ℤ) ^ k * (Nat.choose (m * p ^ (r + 1) + k - 1) k : ℤ) ^ 2 :=
  pow_dvd_nonmultiple_sum_of_inverseSquares hp ho m len r (weighted_inverseSquareSum_zero hp ho m len r)

theorem pow_dvd_nonmultiple_signed_sum {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (m len r n : ℕ) : (↑(p ^ (3 * (r + 1))) : ℤ) ∣
      ∑ k ∈ (Finset.range (p * (len * p ^ r) + 1)).filter (fun k => ¬ p ∣ k),
        (-1 : ℤ) ^ (n + k) * (Nat.choose (m * p ^ (r + 1) + k - 1) k : ℤ) ^ 2 := by
  have h := dvd_mul_of_dvd_right (pow_dvd_nonmultiple_sum hp ho m len r) ((-1 : ℤ) ^ n)
  simpa only [Finset.mul_sum, pow_add, mul_assoc] using h

end Oeis.A333593
