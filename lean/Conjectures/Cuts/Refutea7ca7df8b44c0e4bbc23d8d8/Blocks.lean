import Mathlib

-- SPDX-License-Identifier: Apache-2.0

/-!
# Paired factors for Erdős 686

Original proofs. The target family of powers is suggested by the abstract of
ZeHua Lu, *Prime divisors of quotients of consecutive products and a problem of
Erdős*, 22 December 2026, https://doi.org/10.5281/zenodo.25519038.
The arguments here use the binomial valuation bound and a comparison at the
two nearest possible integer midpoints.
-/

open Finset
namespace Block686

def block (k x : ℕ) := ∏ i ∈ Icc 1 k, (x + i)

def mirror (k i : ℕ) := k + 1 - i
def mid (k x : ℕ) := 2 * x + (k + 1)
def pairTerm (k x i : ℕ) := (x + i) * (x + mirror k i)
def width (k i : ℕ) := if i ≤ mirror k i then mirror k i - i else i - mirror k i

theorem block_eq (k x : ℕ) :
    block k x = k.factorial * (x + k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  unfold block
  apply prod_nbij' (fun i => i - 1) (fun i => i + 1)
  · intro i hi
    simp only [mem_Icc] at hi
    simp only [mem_range]
    omega
  · intro i hi
    simp only [mem_range] at hi
    simp only [mem_Icc]
    omega
  · intro i hi
    simp only [mem_Icc] at hi
    omega
  · intro i _
    omega
  · intro i hi
    simp only [mem_Icc] at hi
    omega

theorem quotient_choose {k x y a : ℕ} (h : a * block k x = block k y) :
    a * (x + k).choose k = (y + k).choose k := by
  rw [block_eq, block_eq, mul_left_comm] at h
  exact Nat.mul_left_cancel (Nat.factorial_pos k) h

theorem two_pow_bound {k x y t : ℕ} (hk : 0 < k)
    (h : 2 ^ t * block k x = block k y) : 2 ^ t ≤ y + k := by
  have hd : 2 ^ t ∣ (y + k).choose k :=
    ⟨(x + k).choose k, (quotient_choose h).symm⟩
  have hc := Nat.choose_pos (show k ≤ y + k by omega)
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hc.ne').mp hd
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans
    (Nat.pow_factorization_choose_le (by omega))

theorem mirror_mem {k i : ℕ} (hi : i ∈ Icc 1 k) : mirror k i ∈ Icc 1 k := by
  rw [mem_Icc] at hi ⊢
  unfold mirror
  omega

theorem mirror_twice {k i : ℕ} (hi : i ∈ Icc 1 k) : mirror k (mirror k i) = i := by
  rw [mem_Icc] at hi
  unfold mirror
  omega

theorem mirror_prod (k x : ℕ) : ∏ i ∈ Icc 1 k, (x + mirror k i) = block k x := by
  unfold block
  apply prod_nbij' (mirror k) (mirror k)
  · exact fun _ hi => mirror_mem hi
  · exact fun _ hi => mirror_mem hi
  · exact fun _ hi => mirror_twice hi
  · exact fun _ hi => mirror_twice hi
  · exact fun _ _ => rfl

theorem pair_prod (k x : ℕ) : ∏ i ∈ Icc 1 k, pairTerm k x i = block k x ^ 2 := by
  unfold pairTerm
  rw [Finset.prod_mul_distrib, mirror_prod, sq]
  rfl

theorem pair_pos (x : ℕ) {k i : ℕ} (hi : i ∈ Icc 1 k) : 0 < pairTerm k x i := by
  have h1 := (mem_Icc.mp hi).1
  have h2 := (mem_Icc.mp (mirror_mem hi)).1
  exact Nat.mul_pos (by omega) (by omega)

theorem width_le {k i : ℕ} (hi : i ∈ Icc 1 k) : width k i ≤ k - 1 := by
  have hj := mem_Icc.mp (mirror_mem hi)
  rw [mem_Icc] at hi
  unfold width
  split <;> omega

theorem width_left {k : ℕ} (hk : 2 ≤ k) : 0 < width k 1 := by
  unfold width mirror
  split <;> omega

theorem pair_eq (x : ℕ) {k i : ℕ} (hi : i ∈ Icc 1 k) :
    mid k x ^ 2 = 4 * pairTerm k x i + width k i ^ 2 := by
  have he : mid k x = 2 * x + (i + mirror k i) := by
    rw [mem_Icc] at hi
    unfold mid mirror
    omega
  rw [he]
  unfold pairTerm
  by_cases hl : i ≤ mirror k i
  · have he' : mirror k i = i + width k i := by
      unfold width
      rw [ite_eq_left hl]
      omega
    rw [he']
    ring
  · have he' : i = mirror k i + width k i := by
      unfold width
      rw [ite_eq_right hl]
      omega
    generalize mirror k i = j at *
    generalize width k i = w at *
    rw [he']
    ring

theorem scaled_pair_prod {k x y r : ℕ} (h : r ^ k * block k x = block k y) :
    ∏ i ∈ Icc 1 k, (r ^ 2 * pairTerm k x i) =
      ∏ i ∈ Icc 1 k, pairTerm k y i := by
  rw [prod_mul_distrib, prod_const, Nat.card_Icc, pair_prod, pair_prod, ← h, mul_pow]
  simp only [Nat.add_sub_cancel, ← pow_mul, Nat.mul_comm 2 k]

end Block686
