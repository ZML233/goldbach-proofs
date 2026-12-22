import Conjectures.EmberEdisonNumberTheory.OeisA333593Supercongruence.A333593MultipleCongruence
import Conjectures.EmberEdisonNumberTheory.OeisA333593Supercongruence.A333593MultipleProduct
import Conjectures.EmberEdisonNumberTheory.OeisA333593Supercongruence.A333593Recurrence
import Mathlib.Data.Nat.Factorization.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://oeis.org/A333593
-/

open scoped BigOperators

namespace Oeis.A333593

private theorem shifted_choose_dvd_of_exponent {p r m j v j' : ℕ}
    (hp : p.Prime) (hj : 0 < j) (hj' : ¬ p ∣ j') (hfac : j = p ^ v * j') :
    p ^ (r - v) ∣ (m * p ^ r + j - 1).choose j := by
  by_cases hv : r ≤ v
  · simp [Nat.sub_eq_zero_of_le hv]
  have hmul := shifted_choose_mul_pred (m * p ^ r) j hj
  have hdiv : p ^ r ∣ j * (m * p ^ r + j - 1).choose j := by
    rw [hmul]
    exact (dvd_mul_left (p ^ r) m).trans (dvd_mul_right _ _)
  have hsum : v + (r - v) = r := by omega
  have hd : p ^ v * p ^ (r - v) ∣ p ^ v * (j' * (m * p ^ r + j - 1).choose j) := by
    rw [← pow_add, hsum, ← Nat.mul_assoc, ← hfac]
    exact hdiv
  exact ((hp.coprime_iff_not_dvd.mpr hj').pow_left _).dvd_of_dvd_mul_left
    ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos)).mp hd)

private theorem unitProduct_choose_eq {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (M j : ℕ) :
    let R := ZMod (p ^ a)
    ((p * M + p * j - 1).choose (p * j) : R) =
      ((M + j - 1).choose j : R) * (∏ i ∈ (Finset.range (p * j)).filter (fun i => ¬ p ∣ i + 1),
        (1 + ((p * M : ℕ) : R) * ((i + 1 : ℕ) : R)⁻¹)) := by
  let R := ZMod (p ^ a)
  let s := (Finset.range (p * j)).filter (fun i => ¬ p ∣ i + 1)
  let F (i : ℕ) : R := ((i + 1 : ℕ) : R)
  let G (i : ℕ) : R := 1 + ((p * M : ℕ) : R) * (F i)⁻¹
  let L : R := ((p * M + p * j - 1).choose (p * j) : R)
  let C : R := ((M + j - 1).choose j : R)
  let denom := ∏ i ∈ s, F i
  change L = C * (∏ i ∈ s, G i)
  have hu (i : ℕ) (hi : i ∈ s) : IsUnit (F i) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp ha).mpr (Finset.mem_filter.mp hi).2
  have hprod : IsUnit denom := by
    dsimp only [denom]
    exact Finset.prod_induction F IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one hu
  have he : L * denom = C * (∏ i ∈ s, (((p * M + (i + 1) : ℕ) : R))) := by
    simpa only [L, C, denom, F, nonmultipleProduct, s, Nat.cast_mul, Nat.cast_prod, id_eq] using
      congrArg (fun n : ℕ => (n : R)) (shifted_choose_mul_nonmultipleProduct hp.pos M j)
  have heach (i : ℕ) (hi : i ∈ s) :
      (((p * M + (i + 1) : ℕ) : R)) = F i * G i := by
    rw [Nat.cast_add (p * M) (i + 1)]
    change ((p * M : ℕ) : R) + F i = F i * (1 + ((p * M : ℕ) : R) * (F i)⁻¹)
    calc
      _ = F i + ((p * M : ℕ) : R) * (F i * (F i)⁻¹) := by
        rw [ZMod.mul_inv_of_unit _ (hu i hi), mul_one]
        ac_rfl
      _ = _ := by ring
  apply hprod.mul_right_cancel
  calc
    _ = C * (∏ i ∈ s, F i * G i) := by
      rw [he]
      congr 1
      exact Finset.prod_congr rfl heach
    _ = _ := by rw [Finset.prod_mul_distrib]; dsimp only [denom]; ac_rfl

theorem shifted_choose_sq_multiple_congruence {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (m r j : ℕ) :
    (Nat.choose (m * p ^ (r + 1) + p * j - 1) (p * j) : ZMod (p ^ (3 * (r + 1)))) ^ 2 =
      (Nat.choose (m * p ^ r + j - 1) j : ZMod (p ^ (3 * (r + 1)))) ^ 2 := by
  by_cases hj : j = 0
  · simp [hj]
  obtain ⟨v, j', hj', hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj p hp.ne_one
  let a := r + 1
  let d := min a (v + 1)
  let w := r - v
  let M := m * p ^ r
  let k := p * j
  let q := p ^ (3 * a)
  let q' := p ^ (a + 2 * d)
  let R := ZMod q
  let R' := ZMod q'
  let s := (Finset.range k).filter (fun i => ¬ p ∣ i + 1)
  let C := (M + j - 1).choose j
  let L := (p * M + k - 1).choose k
  let U (i : ℕ) : R := 1 + ((p * M : ℕ) : R) * ((i + 1 : ℕ) : R)⁻¹
  let P := ∏ i ∈ s, U i
  have hpar : m * p ^ (r + 1) = p * M := by rw [pow_succ p r]; dsimp only [M]; ac_rfl
  rw [hpar]
  change (L : R) ^ 2 = (C : R) ^ 2
  have hd : 0 < d := by dsimp only [d, a]; omega
  have hda : d ≤ a := min_le_left _ _
  have hdv : d ≤ v + 1 := min_le_right _ _
  have hscales : w + d = a := by dsimp only [w, d, a]; omega
  have hMa : p ^ a ∣ p * M := by rw [← hpar]; exact dvd_mul_left _ _
  have hkd : p ^ d ∣ k := by
    dsimp only [k]
    rw [hfac, ← Nat.mul_assoc, ← pow_succ' p v]
    exact (pow_dvd_pow p hdv).trans (dvd_mul_right _ _)
  have hCDvd : p ^ w ∣ C := shifted_choose_dvd_of_exponent hp (Nat.pos_of_ne_zero hj) hj' hfac
  obtain ⟨c, hc⟩ := hCDvd
  have hC : (C : R) = (p : R) ^ w * (c : R) := by rw [hc, Nat.cast_mul, Nat.cast_pow]
  have ha3 : 0 < 3 * a := Nat.mul_pos (by omega) (Nat.succ_pos r)
  have hL : (L : R) = (C : R) * P := unitProduct_choose_eq hp ha3 M j
  let reduce : R →+* R' := ZMod.castHom (pow_dvd_pow p (by omega : a + 2 * d ≤ 3 * a)) _
  have hreduce_neg : reduce (P ^ 2 - 1) = 0 := by
    have hmap (i : ℕ) (hi : i ∈ s) : reduce (U i) =
        1 + ((p * M : ℕ) : R') * ((i + 1 : ℕ) : R')⁻¹ := by
      have hu : IsUnit ((i + 1 : ℕ) : R) :=
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp ha3).mpr
          (Finset.mem_filter.mp hi).2
      have hinv : reduce (((i + 1 : ℕ) : R)⁻¹) = ((i + 1 : ℕ) : R')⁻¹ := by
        symm
        apply ZMod.inv_eq_of_mul_eq_one
        simpa only [map_mul, map_natCast, map_one] using
          congrArg reduce (ZMod.mul_inv_of_unit _ hu)
      simp only [U, map_add, map_one, map_mul, map_natCast, hinv]
    have he : reduce P = ∏ i ∈ s, (1 + ((p * M : ℕ) : R') * ((i + 1 : ℕ) : R')⁻¹) := by
      dsimp only [P]
      rw [map_prod]
      exact Finset.prod_congr rfl hmap
    rw [map_sub, map_pow, map_one, he, nonmultiple_unit_product_sq_eq_one hp hp5 hd hda hMa hkd, sub_self]
  let T := P ^ 2 - 1
  let _ : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hTdiv : q' ∣ T.val := (ZMod.natCast_eq_zero_iff _ _).mp (by
    simpa only [map_natCast, ZMod.natCast_zmod_val] using
      (show reduce (T.val : R) = 0 by rw [ZMod.natCast_zmod_val]; exact hreduce_neg))
  obtain ⟨t, ht⟩ := hTdiv
  have hT : T = (p : R) ^ (a + 2 * d) * (t : R) := by
    rw [← ZMod.natCast_zmod_val T, ht, Nat.cast_mul, Nat.cast_pow]
  have hpzero : (p : R) ^ (3 * a) = 0 := (Nat.cast_pow p _).symm.trans (ZMod.natCast_self _)
  have hzero : (C : R) ^ 2 * T = 0 := by
    rw [hC, hT]
    calc
      _ = (p : R) ^ (3 * a) * ((c : R) ^ 2 * (t : R)) := by
        rw [show 3 * a = w * 2 + (a + 2 * d) by omega,
          pow_add (p : R) (w * 2) (a + 2 * d), pow_mul (p : R) w 2]
        ring
      _ = _ := by rw [hpzero, zero_mul]
  apply sub_eq_zero.mp
  rw [hL, mul_pow]
  exact (mul_sub_one _ _).symm.trans hzero

theorem pow_dvd_sequence_sub {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (A B m r : ℕ) :
    (↑(p ^ (3 * (r + 1))) : ℤ) ∣ sequence A B (m * p ^ (r + 1)) - sequence A B (m * p ^ r) := by
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  refine pow_dvd_sequence_sub_of_multiple_congruence hp ho A B m r fun j _ => ?_
  simpa only [← Nat.mul_assoc] using shifted_choose_sq_multiple_congruence hp hp5 (B * m) r j

theorem sequence_supercongruence {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (A B m r : ℕ)
    (hr : 0 < r) : sequence A B (m * p ^ r) ≡ sequence A B (m * p ^ (r - 1))
      [ZMOD ((p ^ (3 * r) : ℕ) : ℤ)] := by
  have hdvd := pow_dvd_sequence_sub hp hp5 A B m (r - 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hr)] at hdvd
  exact (Int.modEq_iff_dvd.mpr hdvd).symm

theorem a333593_supercongruence {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m r : ℕ)
    (hr : 0 < r) : sequence 1 1 (m * p ^ r) ≡ sequence 1 1 (m * p ^ (r - 1))
      [ZMOD ((p ^ (3 * r) : ℕ) : ℤ)] :=
  sequence_supercongruence hp hp5 1 1 m r hr

end Oeis.A333593
