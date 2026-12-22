import Conjectures.EmberEdisonNumberTheory.OeisA333593Supercongruence.A333593BinomialBlock

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://oeis.org/A333593
-/

open scoped BigOperators

namespace Oeis.A333593

private theorem mul_choose_pred (M k : ℕ) (hk : 0 < k) :
    k * (M + k - 1).choose k = M * (M + k - 1).choose (k - 1) := by
  have hsucc : k - 1 + 1 = k := by omega
  have hsub : M + k - 1 - (k - 1) = M := by omega
  rw [Nat.mul_comm k, Nat.mul_comm M]
  simpa only [hsucc, hsub] using Nat.choose_succ_right_eq (M + k - 1) (k - 1)

theorem not_dvd_block_index {p K j : ℕ} (hj : 0 < j) (hjp : j < p) :
    ¬ p ∣ p * K + j := by
  intro hd
  have hdj : p ∣ j := (Nat.dvd_add_iff_right (dvd_mul_right p K)).mpr hd
  exact (not_le_of_gt hjp) (Nat.le_of_dvd hj hdj)

private theorem choose_eq_pow_mul_div {p : ℕ} (hp : p.Prime) (m r k : ℕ)
    (hk : ¬ p ∣ k) :
    (m * p ^ (r + 1) + k - 1).choose k =
      p ^ (r + 1) * ((m * p ^ (r + 1) + k - 1).choose k / p ^ (r + 1)) := by
  have hpos : 0 < k := by
    by_contra! h
    exact hk (by rw [Nat.eq_zero_of_le_zero h]; exact dvd_zero _)
  have hcop : (p ^ (r + 1)).Coprime k := ((hp.coprime_iff_not_dvd.mpr hk).pow_left _)
  have hd : p ^ (r + 1) ∣ (m * p ^ (r + 1) + k - 1).choose k := by
    apply hcop.dvd_of_dvd_mul_left
    rw [mul_choose_pred _ _ hpos]
    refine ⟨m * (m * p ^ (r + 1) + k - 1).choose (k - 1), ?_⟩
    ac_rfl
  exact (Nat.mul_div_cancel' hd).symm

theorem choose_quotient_block_congruence {p : ℕ} (hp : p.Prime) (m r K j : ℕ)
    (hj : 0 < j) (hjp : j < p) :
    let k := p * K + j
    let q := p ^ (r + 1)
    (↑((m * q + k - 1).choose k / q) : ZMod q) =
      (m : ZMod q) * (Nat.choose (m * p ^ r + K) K : ZMod q) * (k : ZMod q)⁻¹ := by
  let k := p * K + j
  let q := p ^ (r + 1)
  let C := (m * q + k - 1).choose k
  let D := (m * q + k - 1).choose (k - 1)
  change (↑(C / q) : ZMod q) = _ * _ * (k : ZMod q)⁻¹
  have hk : ¬ p ∣ k := not_dvd_block_index hj hjp
  have hpos : 0 < k := by dsimp [k]; omega
  have hfactor : C = q * (C / q) := choose_eq_pow_mul_div hp m r k hk
  have hmul : k * C = m * q * D := mul_choose_pred _ _ hpos
  have hquot : k * (C / q) = m * D := by
    have hqpos : 0 < q := pow_pos hp.pos _
    apply Nat.eq_of_mul_eq_mul_left hqpos
    calc
      q * (k * (C / q)) = k * (q * (C / q)) := by ac_rfl
      _ = k * C := by rw [← hfactor]
      _ = m * q * D := hmul
      _ = q * (m * D) := by ac_rfl
  have hpar : m * q = p * (m * p ^ r) := by
    dsimp [q]
    rw [pow_succ, ← mul_assoc, Nat.mul_comm (m * p ^ r)]
  have hindex : k - 1 = p * K + (j - 1) := by dsimp [k]; omega
  have htop : m * q + k - 1 = p * (m * p ^ r) + (p * K + (j - 1)) := by
    rw [hpar, Nat.add_sub_assoc (by omega : 1 ≤ k), hindex]
  have hcoarse : (D : ZMod q) = (Nat.choose (m * p ^ r + K) K : ZMod q) := by
    dsimp [D]
    rw [htop, hindex]
    exact choose_block_congruence hp (dvd_mul_left _ _) (by omega)
  have hu : IsUnit (k : ZMod q) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega : 0 < r + 1)).mpr hk
  have hcast := congrArg (fun a : ℕ => (a : ZMod q)) hquot
  simp only [Nat.cast_mul] at hcast
  rw [hcoarse] at hcast
  calc
    (↑(C / q) : ZMod q) = (k : ZMod q)⁻¹ * ((k : ZMod q) * (↑(C / q) : ZMod q)) := by
      rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
    _ = _ := by rw [hcast]; ac_rfl

theorem sum_nonmultiples_eq_blocks {R : Type*} [AddCommMonoid R] {p : ℕ}
    (hp : 0 < p) (len : ℕ) (f : ℕ → R) :
    (∑ k ∈ (Finset.range (p * len + 1)).filter (fun k => ¬ p ∣ k), f k) =
      ∑ K : Fin len, ∑ b : Fin (p - 1), f (p * K.val + (b.val + 1)) := by
  rw [Finset.sum_filter, Finset.sum_range_succ]
  simp only [dvd_mul_right p len, not_true_eq_false, ite_false, add_zero]
  rw [Nat.mul_comm p len, ← Fin.sum_univ_eq_sum_range,
    ← Equiv.sum_comp (finProdFinEquiv : Fin len × Fin p ≃ Fin (len * p)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  change (∑ b : Fin p, if ¬ p ∣ b.val + p * K.val then f (b.val + p * K.val) else 0) = _
  cases p with
  | zero => omega
  | succ p =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, dvd_mul_right, not_true_eq_false, ite_false, zero_add, Fin.val_succ]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.add_comm (b.val + 1), ite_eq_left (not_dvd_block_index (by omega) (by omega))]

noncomputable def alternatingInverseSquareSum (p d K : ℕ) : ZMod (p ^ d) :=
  ∑ b : Fin (p - 1), (-1 : ZMod (p ^ d)) ^ (b.val + 1) *
    (((p * K + (b.val + 1) : ℕ) : ZMod (p ^ d))⁻¹) ^ 2

theorem pow_dvd_nonmultiple_sum_of_inverseSquares {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (m len r : ℕ)
    (hzero : (∑ K : Fin (len * p ^ r), (-1 : ZMod (p ^ (r + 1))) ^ K.val *
      (Nat.choose (m * p ^ r + K.val) K.val : ZMod (p ^ (r + 1))) ^ 2 *
      alternatingInverseSquareSum p (r + 1) K.val) = 0) :
    (↑(p ^ (3 * (r + 1))) : ℤ) ∣
      ∑ k ∈ (Finset.range (p * (len * p ^ r) + 1)).filter (fun k => ¬ p ∣ k),
        (-1 : ℤ) ^ k * (Nat.choose (m * p ^ (r + 1) + k - 1) k : ℤ) ^ 2 := by
  let q := p ^ (r + 1)
  let C (k : ℕ) := (m * q + k - 1).choose k
  let indices := (Finset.range (p * (len * p ^ r) + 1)).filter (fun k => ¬ p ∣ k)
  let S : ℤ := ∑ k ∈ indices, (-1 : ℤ) ^ k * ((C k / q : ℕ) : ℤ) ^ 2
  change (↑(p ^ (3 * (r + 1))) : ℤ) ∣ ∑ k ∈ indices, (-1 : ℤ) ^ k * (C k : ℤ) ^ 2
  have hS : ((q : ℤ) ^ 2) * S = ∑ k ∈ indices, (-1 : ℤ) ^ k * (C k : ℤ) ^ 2 := by
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hnd : ¬ p ∣ k := (Finset.mem_filter.mp hk).2
    have h := congrArg (fun a : ℕ => (a : ℤ)) (choose_eq_pow_mul_div hp m r k hnd)
    change (C k : ℤ) = ((q * (C k / q) : ℕ) : ℤ) at h
    rw [Nat.cast_mul] at h
    calc
      _ = (-1 : ℤ) ^ k * ((q : ℤ) * ((C k / q : ℕ) : ℤ)) ^ 2 := by ring
      _ = _ := by rw [← h]
  have hcast : (S : ZMod q) =
      (m : ZMod q) ^ 2 * (∑ K : Fin (len * p ^ r), (-1 : ZMod q) ^ K.val *
        (Nat.choose (m * p ^ r + K.val) K.val : ZMod q) ^ 2 *
        alternatingInverseSquareSum p (r + 1) K.val) := by
    dsimp only [S, indices]
    rw [Int.cast_sum, sum_nonmultiples_eq_blocks hp.pos, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [alternatingInverseSquareSum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb : b.val + 1 < p := by have := b.isLt; omega
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [show ((C (p * K.val + (b.val + 1)) / q : ℕ) : ZMod q) =
        (m : ZMod q) * (Nat.choose (m * p ^ r + K.val) K.val : ZMod q) *
          ((p * K.val + (b.val + 1) : ℕ) : ZMod q)⁻¹ from
      choose_quotient_block_congruence hp m r K.val (b.val + 1) (by omega) hb]
    simp only [pow_add, pow_mul, ho.neg_one_pow]
    ring
  obtain ⟨z, hz⟩ : (q : ℤ) ∣ S := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (hcast.trans (by rw [hzero, mul_zero]))
  have hpower : p ^ (3 * (r + 1)) = q ^ 3 := by
    dsimp [q]
    rw [← pow_mul, Nat.mul_comm]
  have hpower_cast : (↑(p ^ (3 * (r + 1))) : ℤ) = (q : ℤ) ^ 3 := by
    rw [hpower, Nat.cast_pow q 3]
  exact ⟨z, by rw [← hS, hz, hpower_cast]; ring⟩

end Oeis.A333593
