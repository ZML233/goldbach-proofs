import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.GCongr
import Mathlib.Order.Interval.Finset.Nat

open Finset ArithmeticFunction

private theorem tailBound (U : ℕ → ℝ) (hU : ∀ m, |U m| ≤ 4 * vonMangoldt m)
    (n : ℕ) (hn : 2 ≤ n) :
    |(∑ m ∈ Icc 1 (n-1), U m * U (n-m)) -
      ∑ m ∈ Icc 1 (n-1), if m.Prime ∧ (n-m).Prime then U m * U (n-m) else 0| ≤
      128 * Real.sqrt n * (Real.log n)^3 := by
  let E := fun m : ℕ => if ¬m.Prime then vonMangoldt m else 0
  have hE (m) : 0 ≤ E m := by
    dsimp [E]
    split <;> simp [vonMangoldt_nonneg]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1/2 ≤ Real.log n := by
    have := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn'
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h2
    linarith
  have hlog : 0 ≤ Real.log n := by linarith
  have hsmall (m : ℕ) (h : m ∈ Icc 1 (n-1)) : |U m| ≤ 4 * Real.log n := by
    obtain ⟨hm,hb⟩ := mem_Icc.mp h
    have hp : 0 < m := hm
    exact (hU m).trans (by
      gcongr
      exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity)
        (by exact_mod_cast (show m ≤ n by omega))))
  have refl (m : ℕ) (h : m ∈ Icc 1 (n-1)) : n-m ∈ Icc 1 (n-1) := by
    simp only [mem_Icc] at *
    omega
  have hr : (∑ m ∈ Icc 1 (n-1), E (n-m)) = ∑ m ∈ Icc 1 (n-1), E m := by
    refine sum_nbij' (n - ·) (n - ·) refl refl ?_ ?_ (fun _ _ => rfl)
    all_goals intro m hm; simp only [mem_Icc] at hm; omega
  have he : (∑ m ∈ Icc 1 (n-1), E m) ≤ 2 * Real.sqrt n * Real.log n := by
    have h := Chebyshev.psi_sub_theta_le (x := n) (by linarith)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter] at h
    exact le_trans (b := ∑ m ∈ Ioc 0 n, E m) (sum_le_sum_of_subset_of_nonneg
      (by intro m hm; simp only [mem_Icc, mem_Ioc] at *; omega)
      (fun m _ _ => hE m)) h
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ Icc 1 (n-1), (E m + E (n-m)) * (16 * Real.log n) := by
      apply sum_le_sum
      intro m hm
      split
      · rw [sub_self, abs_zero]
        exact mul_nonneg (add_nonneg (hE _) (hE _)) (by positivity)
      · rename_i h
        rw [sub_zero, abs_mul]
        rcases not_and_or.mp h with h | h
        · have h1 := hU m
          have hm' : E m = vonMangoldt m := ite_eq_left h
          rw [← hm'] at h1
          have h2 := mul_le_mul h1 (hsmall _ (refl m hm)) (abs_nonneg _) (by have := hE m; positivity)
          nlinarith [mul_nonneg (hE (n-m)) hlog]
        · have h1 := hU (n-m)
          have hm' : E (n-m) = vonMangoldt (n-m) := ite_eq_left h
          rw [← hm'] at h1
          have h2 := mul_le_mul (hsmall _ hm) h1 (abs_nonneg _) (by positivity)
          nlinarith [mul_nonneg (hE m) hlog]
    _ ≤ (2 * Real.sqrt n * Real.log n + 2 * Real.sqrt n * Real.log n) *
          (16 * Real.log n) := by
      rw [← sum_mul, sum_add_distrib, hr]
      exact mul_le_mul_of_nonneg_right (add_le_add he he) (by positivity)
    _ ≤ _ := by
      nlinarith only [mul_nonneg (show 0 ≤ Real.sqrt n * (Real.log n)^2 by positivity)
        (sub_nonneg.mpr hl)]

theorem Conjectures.Goldbach.Bsd386Tail : (by
  classical
  exact
    let A := fun p : ℕ => ((p:ℤ) - (((Finset.range p ×ˢ Finset.range p).filter fun v =>
      (v.2^2+v.1) % p=(v.1^3+1) % p).card:ℤ))
    let t := fun p : ℕ => (A p:ℝ)/(2*Real.sqrt p)
    let z := fun p : ℕ => (t p:ℂ)+(Real.sqrt (1-(t p)^2):ℂ)*Complex.I
    let B := fun p k : ℕ => 2*((z p)^k).re
    let U := fun m : ℕ => if IsPrimePow m ∧ 23 < m.minFac then
      (B m.minFac (m.factorization m.minFac))^2*Real.log m.minFac else 0
    let R := fun n : ℕ => ∑ m ∈ Finset.Icc 1 (n-1), U m*U (n-m)
    let P := fun n : ℕ => ∑ m ∈ Finset.Icc 1 (n-1), if m.Prime ∧ (n-m).Prime then U m*U (n-m) else 0
    (∀ p : ℕ, p.Prime → 23<p → |(A p:ℝ)| ≤ 2*Real.sqrt p) → ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2≤n → |R n-P n| ≤ C*Real.sqrt n*(Real.log n)^3) := by
  intro A t z B U R P H
  refine ⟨128, by norm_num, tailBound U ?_⟩
  intro m
  dsimp only [U]
  split
  · rename_i h
    let p := m.minFac
    have hp : 23 < p := h.2
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hd : 0 < 2 * Real.sqrt (p : ℝ) := by positivity
    have ht : |t p| ≤ 1 := by
      dsimp only [t]
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
      exact H p (Nat.minFac_prime h.1.ne_one) hp
    have hs : 0 ≤ 1 - (t p)^2 := by
      obtain ⟨hl, hu⟩ := abs_le.mp ht
      nlinarith
    have hn : Complex.normSq (z p) = 1 := by
      rw [Complex.normSq_apply, ← sq, ← sq]
      have hre : (z p).re = t p := by simp [z]
      have him : (z p).im = Real.sqrt (1 - (t p)^2) := by simp [z]
      rw [hre, him, Real.sq_sqrt hs]
      ring
    have hb (k : ℕ) : B p k ^ 2 ≤ 4 := by
      have h1 := Complex.abs_re_le_norm ((z p)^k)
      rw [Complex.norm_def, map_pow, hn, one_pow, Real.sqrt_one] at h1
      obtain ⟨hl, hu⟩ := abs_le.mp h1
      dsimp only [B]
      nlinarith
    have hl : 0 ≤ Real.log (m.minFac : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    rw [vonMangoldt_apply, ite_eq_left h.1, abs_of_nonneg (mul_nonneg (sq_nonneg _) hl)]
    exact mul_le_mul_of_nonneg_right (hb _) hl
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) vonMangoldt_nonneg
