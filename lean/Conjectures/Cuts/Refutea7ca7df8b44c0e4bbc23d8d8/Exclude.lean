import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Blocks

-- SPDX-License-Identifier: Apache-2.0

/-!
# A simultaneous exclusion at all bounded lengths

Independent formalization for Erdős 686. The family follows the claim in
ZeHua Lu's abstract, https://doi.org/10.5281/zenodo.25519038.
-/

open Finset
namespace Block686

private theorem mid_gap {k x y r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (h : r ^ k * block k x = block k y) : mid k y < r * mid k x := by
  by_contra! hmid
  have hs : (r * mid k x) ^ 2 ≤ mid k y ^ 2 := Nat.pow_le_pow_left hmid 2
  have hs' : 1 < r ^ 2 := by nlinarith
  have h₁ : 1 ∈ Icc 1 k := mem_Icc.mpr ⟨le_rfl, by omega⟩
  apply (scaled_pair_prod h).not_lt
  apply Finset.prod_lt_prod₀
  · exact fun i hi => Nat.mul_pos (by positivity) (pair_pos x hi)
  · intro i hi
    have e := congrArg (fun z : ℕ => r ^ 2 * z) (pair_eq x hi)
    have a : width k i ^ 2 ≤ r ^ 2 * width k i ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
    rw [mul_pow] at hs
    rw [pair_eq y hi] at hs
    rw [mul_add, mul_left_comm (r ^ 2) 4] at e
    omega
  · refine ⟨1, h₁, ?_⟩
    have e := congrArg (fun z : ℕ => r ^ 2 * z) (pair_eq x h₁)
    have a : width k 1 ^ 2 < r ^ 2 * width k 1 ^ 2 := by
      simpa only [one_mul] using
        Nat.mul_lt_mul_of_pos_right hs' (pow_pos (width_left hk) 2)
    rw [mul_pow, pair_eq y h₁] at hs
    rw [mul_add, mul_left_comm (r ^ 2) 4] at e
    omega

private theorem mid_bound {k x y r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (h : r ^ k * block k x = block k y) :
    2 * mid k y + 1 ≤ r ^ 2 * (k - 1) ^ 2 := by
  have hm := mid_gap hk hr h
  have hm' := Nat.pow_le_pow_left (show mid k y + 1 ≤ r * mid k x from hm) 2
  rw [mul_pow] at hm'
  by_contra! hmid
  apply (scaled_pair_prod h).symm.not_lt
  apply Finset.prod_lt_prod_of_nonempty₀ (fun i hi => pair_pos y hi) _ ⟨1, by simp; omega⟩
  intro i hi
  have e := congrArg (fun z : ℕ => r ^ 2 * z) (pair_eq x hi)
  have a := Nat.mul_le_mul_left (r ^ 2) (Nat.pow_le_pow_left (width_le hi) 2)
  rw [mul_add, mul_left_comm (r ^ 2) 4] at e
  have hsq : (mid k y + 1) ^ 2 = mid k y ^ 2 + 2 * mid k y + 1 := by ring
  have bot := pair_eq y hi
  omega

private theorem exponent_dominates {r k : ℕ} (hr : 4 ≤ r) (hk : 2 ≤ k) :
    r ^ 2 * (k - 1) ^ 2 ≤ r ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h₁ : (k + 1 - 1) ^ 2 ≤ (k - 1) ^ 2 * r := by
      have hd : k ≤ (k - 1) * 2 := by omega
      have hs := Nat.pow_le_pow_left hd 2
      rw [mul_pow] at hs
      exact hs.trans (Nat.mul_le_mul_left _ hr)
    calc
      _ ≤ r ^ 2 * ((k - 1) ^ 2 * r) := Nat.mul_le_mul_left _ h₁
      _ = (r ^ 2 * (k - 1) ^ 2) * r := by rw [mul_assoc]
      _ ≤ r ^ k * r := Nat.mul_le_mul_right r ih
      _ = r ^ (k + 1) := (pow_succ r k).symm

theorem no_block_powers {k x y a : ℕ} (hk : 2 ≤ k) (ha : 2 ≤ a) :
    2 ^ (a * k) * block k x ≠ block k y := by
  intro h
  have hbound := two_pow_bound (by omega : 0 < k) h
  rw [pow_mul] at h hbound
  have hr : 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have bad := (mid_bound hk (by omega : 2 ≤ 2 ^ a) h).trans
    ((exponent_dominates hr hk).trans hbound)
  unfold mid at bad
  omega

theorem no_small_length {k K x y : ℕ} (hk : 2 ≤ k) (hK : k ≤ K) :
    2 ^ (2 * K.factorial) * block k x ≠ block k y := by
  obtain ⟨b, hb⟩ := Nat.dvd_factorial (show 0 < k by omega) hK
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ Nat.factorial_pos K : 0 < k * b)
  rw [hb, mul_comm k b, ← mul_assoc]
  exact no_block_powers hk (by omega)

end Block686
