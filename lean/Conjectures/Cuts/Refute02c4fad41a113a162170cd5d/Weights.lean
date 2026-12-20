import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Control
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP
open Finset
noncomputable section

/-- Any fixed collection of distinct primes suffices, with first weight two. -/
def wt := Nat.nth Nat.Prime

theorem prime_wt (i : ℕ) : Nat.Prime (wt i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

theorem inj_wt : Function.Injective wt :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective

def prodW (N : ℕ) := ∏ i ∈ range N, wt i
def pack (N : ℕ) (s : Store) := ∏ i ∈ range N, wt i ^ s i

theorem prodW_pos (N : ℕ) : 0 < prodW N :=
  Finset.prod_pos (fun i _ => (prime_wt i).pos)

theorem wt_dvd {i N : ℕ} (hi : i < N) : wt i ∣ prodW N :=
  dvd_prod_of_mem wt (mem_range.mpr hi)

theorem pack_up {i N : ℕ} (hi : i < N) (s : Store) :
    pack N (up s i) = pack N s * wt i := by
  unfold pack
  have h (j : ℕ) : wt j ^ up s i j = wt j ^ s j * (if j = i then wt j else 1) := by
    by_cases hj : j = i
    · subst j; simp [up, put, pow_succ]
    · simp [up, put, hj]
  simp only [h, prod_mul_distrib, prod_ite_eq', mem_range, ite_eq_left hi]

theorem pack_down {i N : ℕ} (hi : i < N) (s : Store) (h : s i ≠ 0) :
    pack N s = pack N (down s i) * wt i := by
  rw [← pack_up hi]
  have he : up (down s i) i = s := by
    funext j
    by_cases hj : j = i
    · subst j; simp [up, down, put, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
    · simp [up, down, put, hj]
  rw [he]

theorem pack_test {i N : ℕ} (hi : i < N) (s : Store) :
    wt i ∣ pack N s % prodW N ↔ s i ≠ 0 := by
  rw [Nat.dvd_mod_iff (wt_dvd hi)]
  refine ⟨?_, fun h => by rw [pack_down hi s h]; exact dvd_mul_left _ _⟩
  intro hd h
  obtain ⟨j, _, hj⟩ := ((prime_wt i).prime.dvd_finsetProd_iff _).mp hd
  have eq := inj_wt ((Nat.prime_dvd_prime_iff_eq (prime_wt i) (prime_wt j)).mp
    ((prime_wt i).prime.dvd_of_dvd_pow hj))
  subst j
  rw [h, pow_zero] at hj
  exact (prime_wt i).not_dvd_one hj

def init (x : ℕ) : Store := fun i => if i = 0 then x else 0

theorem pack_init {N : ℕ} (hN : 0 < N) (x : ℕ) : pack N (init x) = 2 ^ x := by
  have he (j : ℕ) : wt j ^ init x j = if j = 0 then wt j ^ x else 1 := by
    by_cases hj : j = 0 <;> simp [init, hj]
  simp only [pack, he, prod_ite_eq', mem_range, ite_eq_left hN]
  simp [wt]

def Search.bound (S : Search) : ℕ := (range S.K).sup (fun j => (S.f j).reg) + 1

theorem Search.inBound (S : Search) {a : ℕ} (ha : a+1 < S.K) :
    (S.f a).reg < S.bound := by
  exact Nat.lt_succ_of_le (le_sup (f:=fun j => (S.f j).reg) (mem_range.mpr (by omega : a < S.K)))

end
end ThreePCP
