import Conjectures.EmberEdisonNumberTheory.OeisA333593Supercongruence.A333593ResidueSquares

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://oeis.org/A333593
-/

open scoped BigOperators

namespace Oeis.A333593

private theorem prod_one_add_eq_one_add_sum {ι R : Type*} [CommRing R]
    (s : Finset ι) (x : ι → R) (hzero : ∀ i ∈ s, ∀ j ∈ s, x i * x j = 0) :
    (∏ i ∈ s, (1 + x i)) = 1 + ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ht : ∀ a ∈ s, ∀ b ∈ s, x a * x b = 0 :=
      fun a ha b hb => hzero a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have hmul : x i * (∑ j ∈ s, x j) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => hzero i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih ht]
    linear_combination hmul

private theorem natCast_pow_eq_zero_of_le {p q a b : ℕ} (h : a ≤ b) (hq : q ∣ p ^ a) :
    (p : ZMod q) ^ b = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact hq.trans (pow_dvd_pow p h)

theorem nonmultiple_unit_product_sq_eq_one {p r d k M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : 0 < d) (hdr : d ≤ r) (hM : p ^ r ∣ M) (hk : p ^ d ∣ k) :
    let R := ZMod (p ^ (r + 2 * d))
    (∏ i ∈ (Finset.range k).filter (fun i => ¬ p ∣ i + 1),
      (1 + (M : R) * ((i + 1 : ℕ) : R)⁻¹)) ^ 2 = 1 := by
  let q := p ^ (r + 2 * d)
  let R := ZMod q
  let s := (Finset.range k).filter (fun i => ¬ p ∣ i + 1)
  let x (i : ℕ) : R := ((i + 1 : ℕ) : R)⁻¹
  let u (i : ℕ) : R := 1 + (M : R) * x i
  change (∏ i ∈ s, u i) ^ 2 = 1
  have hpd : p ∣ p ^ d := by simpa using pow_dvd_pow p (by omega : 1 ≤ d)
  have hpk := hpd.trans hk
  let rev (i : ℕ) := k - (i + 1) - 1
  have hmem (i : ℕ) (hi : i ∈ s) : i < k ∧ ¬ p ∣ i + 1 :=
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  have hlt (i : ℕ) (hi : i ∈ s) : i + 1 < k := by
    obtain ⟨hlt, hnd⟩ := hmem i hi
    by_contra! h
    have e : i + 1 = k := by omega
    exact hnd (e.symm ▸ hpk)
  have hpair (i : ℕ) (hi : i ∈ s) : i + 1 + (rev i + 1) = k := by
    have := hlt i hi
    dsimp [rev]
    omega
  have hrev (i : ℕ) (hi : i ∈ s) : rev i ∈ s := by
    have h := hpair i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun hdvd => ?_⟩
    exact (hmem i hi).2 ((Nat.dvd_add_iff_left hdvd).mpr (h.symm ▸ hpk))
  have hinvol (i : ℕ) (hi : i ∈ s) : rev (rev i) = i := by
    have h := hpair i hi
    have h' := hpair (rev i) (hrev i hi)
    omega
  have hprod : (∏ i ∈ s, u (rev i)) = ∏ i ∈ s, u i :=
    Finset.prod_nbij' rev rev hrev hrev hinvol hinvol (fun i _ => rfl)
  have hu (i : ℕ) (hi : i ∈ s) : IsUnit (((i + 1 : ℕ) : R)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega : 0 < r + 2 * d)).mpr (hmem i hi).2
  have hval (i : ℕ) (hi : i ∈ s) : ((i + 1 : ℕ) : R) * x i = 1 :=
    ZMod.mul_inv_of_unit _ (hu i hi)
  let c : R := (M : R) * ((M : R) + (k : R))
  let z (i : ℕ) : R := x i * x (rev i)
  have hterm (i : ℕ) (hi : i ∈ s) : u i * u (rev i) = 1 + c * z i := by
    have hi₁ := hval i hi
    have hi₂ := hval (rev i) (hrev i hi)
    have hsum : ((i + 1 : ℕ) : R) + ((rev i + 1 : ℕ) : R) = (k : R) := by
      simpa only [Nat.cast_add] using congrArg (fun a : ℕ => (a : R)) (hpair i hi)
    have hxin : x i + x (rev i) = (k : R) * z i := by
      dsimp only [z]
      calc
        _ = x i * (((rev i + 1 : ℕ) : R) * x (rev i)) +
            (((i + 1 : ℕ) : R) * x i) * x (rev i) := by rw [hi₁, hi₂, mul_one, one_mul]
        _ = _ := by rw [← hsum]; ring
    dsimp only [u, c, z]
    unfold z at hxin
    linear_combination (M : R) * hxin
  have hcDvd : p ^ (r + d) ∣ M * (M + k) := by
    rw [pow_add]
    exact Nat.mul_dvd_mul hM (dvd_add ((pow_dvd_pow p hdr).trans hM) hk)
  obtain ⟨c', hc'⟩ := hcDvd
  have hc : c = (p : R) ^ (r + d) * (c' : R) := by
    dsimp only [c]
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using
      congrArg (fun a : ℕ => (a : R)) hc'
  have hcross (i : ℕ) (_ : i ∈ s) (j : ℕ) (_ : j ∈ s) : (c * z i) * (c * z j) = 0 := by
    have hpow : (p : R) ^ ((r + d) + (r + d)) = 0 :=
      natCast_pow_eq_zero_of_le (by omega) (dvd_refl q)
    rw [hc]
    calc
      _ = (p : R) ^ ((r + d) + (r + d)) * ((c' : R) * z i * ((c' : R) * z j)) := by
        rw [pow_add (p : R) (r + d) (r + d)]
        ring
      _ = _ := by rw [hpow, zero_mul]
  have hreduce : p ^ d ∣ q := pow_dvd_pow p (by omega)
  let reduce : R →+* ZMod (p ^ d) := ZMod.castHom hreduce _
  have hmap_zero : reduce (∑ i ∈ s, z i) = 0 := by
    have hkzero : (k : ZMod (p ^ d)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hk
    have hred_inv (i : ℕ) (hi : i ∈ s) :
        reduce (x i) = (((i + 1 : ℕ) : ZMod (p ^ d))⁻¹) := by
      symm
      apply ZMod.inv_eq_of_mul_eq_one
      simpa only [map_mul, map_natCast, map_one] using congrArg reduce (hval i hi)
    have hneg (i : ℕ) (hi : i ∈ s) :
        (((rev i + 1 : ℕ) : ZMod (p ^ d))⁻¹) = -(((i + 1 : ℕ) : ZMod (p ^ d))⁻¹) := by
      apply ZMod.inv_eq_of_mul_eq_one
      have hcast : ((i + 1 : ℕ) : ZMod (p ^ d)) + ((rev i + 1 : ℕ) : ZMod (p ^ d)) = 0 := by
        rw [← Nat.cast_add, hpair i hi, hkzero]
      have hn : ((rev i + 1 : ℕ) : ZMod (p ^ d)) = -((i + 1 : ℕ) : ZMod (p ^ d)) := by
        linear_combination hcast
      rw [hn, neg_mul_neg, ZMod.mul_inv_of_unit]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hd).mpr (hmem i hi).2
    have hsum : (∑ i ∈ s, (((i + 1 : ℕ) : ZMod (p ^ d))⁻¹) ^ 2) = 0 := by
      obtain ⟨len, hlen⟩ := hk
      have hbase := sum_inverse_squares_nonmultiples_zero hp hp5 hd len
      have hEq : k = len * p ^ d := by rw [hlen, Nat.mul_comm]
      rw [← hEq, Finset.sum_filter] at hbase
      let f (a : ℕ) : ZMod (p ^ d) := if ¬ p ∣ a then ((a : ZMod (p ^ d))⁻¹) ^ 2 else 0
      change (∑ a ∈ Finset.range k, f a) = 0 at hbase
      have hf0 : f 0 = 0 := by simp [f]
      have hfk : f k = 0 := ite_eq_right (not_not_intro hpk)
      have hshift : (∑ a ∈ Finset.range (k + 1), f a) = 0 := by
        rw [Finset.sum_range_succ, hbase, hfk, add_zero]
      rw [Finset.sum_range_succ', hf0, add_zero] at hshift
      dsimp only [s]
      rw [Finset.sum_filter]
      exact hshift
    rw [map_sum]
    calc
      _ = -(∑ i ∈ s, (((i + 1 : ℕ) : ZMod (p ^ d))⁻¹) ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [z, map_mul, hred_inv i hi, hred_inv (rev i) (hrev i hi), hneg i hi,
          mul_neg, pow_two]
      _ = _ := by rw [hsum, neg_zero]
  let S : R := ∑ i ∈ s, z i
  let _ : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hSm : (S.val : ZMod (p ^ d)) = 0 := by
    simpa only [map_natCast, ZMod.natCast_zmod_val] using
      (show reduce (S.val : R) = 0 by rw [ZMod.natCast_zmod_val]; exact hmap_zero)
  obtain ⟨S', hS'⟩ : p ^ d ∣ S.val := (ZMod.natCast_eq_zero_iff _ _).mp hSm
  have hS : S = (p : R) ^ d * (S' : R) := by
    calc
      _ = (S.val : R) := (ZMod.natCast_zmod_val _).symm
      _ = _ := by rw [hS', Nat.cast_mul, Nat.cast_pow]
  have hp0 : (p : R) ^ (r + 2 * d) = 0 := (Nat.cast_pow p _).symm.trans (ZMod.natCast_self _)
  have hcS : c * S = 0 := by
    have hp0' : (p : R) ^ (r + d) * (p : R) ^ d = 0 := by
      rw [← pow_add, show r + d + d = r + 2 * d by omega, hp0]
    rw [hc, hS]
    calc
      _ = ((p : R) ^ (r + d) * (p : R) ^ d) * ((c' : R) * (S' : R)) := by ac_rfl
      _ = 0 := by rw [hp0', zero_mul]
  rw [pow_two]
  calc
    _ = (∏ i ∈ s, u i) * ∏ i ∈ s, u (rev i) := by rw [hprod]
    _ = ∏ i ∈ s, (1 + c * z i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl hterm
    _ = 1 + c * S := by rw [prod_one_add_eq_one_add_sum s _ hcross, Finset.mul_sum]
    _ = 1 := by rw [hcS, add_zero]

end Oeis.A333593
