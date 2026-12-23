import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Blocks

-- SPDX-License-Identifier: Apache-2.0

/-!
# The two endpoints for a power of two

An elementary product comparison for the disjoint blocks of Erdős 686.
This independent estimate ensures that both binomial coefficients lie
on the increasing half of their respective rows when the length is large.
-/
open Finset
namespace Block686

theorem compare_blocks {x y k : ℕ} (hxy : x ≤ y) :
    (y+k)^k * block k x ≤ (x+k)^k * block k y := by
  have h : (∏ i ∈ Icc 1 k, (y+k)*(x+i)) ≤ ∏ i ∈ Icc 1 k, (x+k)*(y+i) := by
    apply prod_le_prod
    intro i hi
    have hik := (mem_Icc.mp hi).2
    exact (show (y+k)*(x+i) ≤ (x+k)*(y+i) by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
      nlinarith only [Nat.mul_le_mul_left d hik])
  simpa only [prod_mul_distrib, prod_const, Nat.card_Icc,
    Nat.add_sub_cancel, block] using h

private theorem exponential (r : ℕ) (hr : 9 ≤ r) :
    2^r * (2*(r+1)) ≤ 3^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ, pow_succ, mul_assoc]
    exact le_trans (Nat.mul_le_mul_left (2^r)
      (show 2 * (2 * (r + 1 + 1)) ≤ 2 * (r + 1) * 3 by omega))
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right 3 ih)

theorem endpoint_large {x y k t : ℕ} (hk : 10 ≤ k) (hxy : x+k ≤ y)
    (h : 2 ^ t * block k x = block k y) : 2*k ≤ x+k := by
  have hb := two_pow_bound (by omega : 0 < k) h
  have hp : 0 < block k x := prod_pos fun i hi => by
    have := (mem_Icc.mp hi).1
    omega
  have hc := compare_blocks (by omega : x ≤ y) (k := k)
  rw [← h, ← mul_assoc] at hc
  have hd := Nat.le_of_mul_le_mul_right hc hp
  cases k with
  | zero => omega
  | succ r =>
    let a := x+(r+1)
    let b := y+(r+1)
    have ha : 0 < a := by unfold a; omega
    have hb' : 0 < b := by unfold b; omega
    have he : b^r ≤ a^(r+1) := by
      change b^(r+1) ≤ a^(r+1) * 2^t at hd
      rw [pow_succ b] at hd
      exact Nat.le_of_mul_le_mul_right (hd.trans (Nat.mul_le_mul_left _ hb)) hb'
    by_contra! hsmall
    have hg : 3*a ≤ 2*b := by unfold a b; omega
    have hf := Nat.pow_le_pow_left hg r
    rw [mul_pow, mul_pow] at hf
    have hh := hf.trans (Nat.mul_le_mul_left (2^r) he)
    rw [pow_succ a, mul_comm (a^r), ← mul_assoc] at hh
    have hi := (exponential r (by omega)).trans (Nat.le_of_mul_le_mul_right hh (Nat.pow_pos ha))
    have := Nat.le_of_mul_le_mul_left hi (by positivity)
    exact hsmall.not_ge this

end Block686
