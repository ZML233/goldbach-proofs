import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
This proof uses the Serre uniformity library adapted from lsernau/abc-lean
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Copyright 2026 Anthropic, PBC. Proof by Alpöge et al. with Claude,
rewritten by Luke Sernau with Claude. Additional arguments for the rational
complex multiplication case and the task statement are supplied here.
Licensed under the Apache License, Version 2.0. See the root file
for the full license, notices and Mathlib credits.
-/

noncomputable section
namespace CMJ
open Finset

def err (x : ℝ) : ℝ := 300000*x^5

theorem ratio_bound (x : ℝ) (hx : |x| ≤ 1/32) (n : ℕ) :
    240 * ((↑(n+5 : ℕ) : ℝ)^4) * |x|^(n+5) ≤ (150000*|x|^5)*(1/2 : ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n.succ+5 = (n+5)+1 by omega, pow_succ |x| (n+5)] 
    have h : (↑(n+5+1 : ℕ) : ℝ)^4 ≤ (2*(↑(n+5 : ℕ) : ℝ))^4 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ 240 * (2*(↑(n+5 : ℕ) : ℝ))^4 * (|x|^(n+5)*(1/32)) := by
        gcongr
      _ = 240 * (↑(n+5 : ℕ) : ℝ)^4 * |x|^(n+5) * (1/2) := by ring
      _ ≤ _ := by rw [pow_succ (1/2 : ℝ) n, ← mul_assoc]; gcongr

theorem tail_five {a : ℕ → ℝ} {x y : ℝ} (hx : |x| ≤ 1/32)
    (hs : HasSum (fun n : ℕ => a n*x^n) y)
    (hg : ∀ n : ℕ, 5 ≤ n → |a n| ≤ 240*(n:ℝ)^4) :
    |y - ∑ n ∈ range 5, a n * x^n| ≤ err |x| := by
  have ht := (hasSum_nat_add_iff' 5).mpr hs
  have geom := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).mul_left (150000*|x|^5)
  rw [← Real.norm_eq_abs]
  refine le_trans (ht.norm_le_of_bounded geom fun n => ?_) (by unfold err; norm_num; ring_nf; exact le_rfl)
  rw [Real.norm_eq_abs, abs_mul,abs_pow]
  apply le_trans _ (ratio_bound x hx n)
  exact mul_le_mul_of_nonneg_right (hg _ (by omega)) (by positivity)

end CMJ
