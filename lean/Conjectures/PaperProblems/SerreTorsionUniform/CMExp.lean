import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMBox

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

open Real
noncomputable section
namespace CMJ
namespace Box

def piBounds : Box := ⟨314159265358979323846 * 10^24,314159265358979323847 * 10^24⟩

theorem pi_ok : piBounds.Contains π := by
  norm_num [Contains,piBounds,scale]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

def root (r : ℕ) : Box := ⟨r,↑r + 1⟩

abbrev RootBound (d r : ℕ) : Prop := r^2 ≤ d*10^88 ∧ d*10^88 ≤ (r+1)^2

theorem root_ok {d r : ℕ} (h : RootBound d r) : (root r).Contains (√d) := by
  have hs : (√(d : ℝ) * scale)^2 = d * (10:ℝ)^88 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num [scale]
  have hp : 0 ≤ √(d : ℝ) * scale := mul_nonneg (Real.sqrt_nonneg _) scale_pos.le
  constructor
  · change (↑(↑r : ℤ) : ℝ) ≤ _
    push_cast
    apply le_of_sq_le_sq _ hp
    rw [hs]
    exact_mod_cast h.1
  · change _ ≤ (↑((r : ℤ)+1) : ℝ)
    push_cast
    apply le_of_sq_le_sq _ (by positivity)
    rw [hs]
    exact_mod_cast h.2

def horner (a : Box) : ℕ → Box → Box
  | 0, u => u
  | n+1, u => horner a n ((whole 1).add ((a.divide (n+1)).mul u))

theorem horner_ok {a u : Box} {x y : ℝ} (ha : a.Contains x) (hu : u.Contains y) (n : ℕ) :
    (a.horner n u).Contains (expNear n x y) := by
  induction n generalizing u y with
  | zero => simpa [horner] using hu
  | succ n ih =>
    rw [horner,expNear_succ]
    apply ih
    simpa only [Int.cast_one,Nat.cast_add,Nat.cast_one] using
      (whole_ok 1).add ((ha.divide (n := n+1) (by omega)).mul hu)

def approxExp (a : Box) : Box := (a.horner 26 (whole 0)).pad ⟨0,10^19⟩

theorem approxExp_ok {a : Box} {x : ℝ} (ha : a.Contains x) (hx : |x| ≤ 1) :
    a.approxExp.Contains (exp x) := by
  have hr : (⟨0,10^19⟩ : Box).Contains (1/10^25) := by norm_num [Contains,scale]
  have hz : (whole 0).Contains 0 := by simpa using whole_ok 0
  apply (horner_ok ha hz 26).pad hr
  apply le_trans (exp_approx_end 25 26 x rfl hx)
  have hpow : |x|^26 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  norm_num [Nat.factorial]
  linarith

def squares : ℕ → Box → Box
  | 0, a => a
  | n+1, a => squares n (a.mul a)

theorem squares_ok {a : Box} {x : ℝ} (ha : a.Contains x) (n : ℕ) :
    (squares n a).Contains (x^(2^n)) := by
  induction n generalizing x a with
  | zero => simpa [squares] using ha
  | succ n ih => rw [squares,pow_succ',pow_mul,sq]; exact ih (ha.mul ha)

def magnitude (r : ℕ) : Box :=
  squares 6 (((piBounds.mul (root r)).neg.divide 64).approxExp)

end Box

def radius (d : ℕ) : ℝ := exp (-(π * √d))

theorem radius_pos (d : ℕ) : 0 < radius d := exp_pos _

theorem magnitude_ok {d r : ℕ} (hr : Box.RootBound d r) (hd : d ≤ 256) :
    (Box.magnitude r).Contains (radius d) := by
  have hm : ((Box.piBounds.mul (Box.root r)).neg.divide 64).Contains (-(π * √d) / 64) := by
    simpa using (Box.pi_ok.mul (Box.root_ok hr)).neg.divide (n := 64) (by decide)
  have h : |-(π * √d) / 64| ≤ 1 := by
    have hs : √(d:ℝ) ≤ 16 := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · norm_num
      · norm_num
        exact_mod_cast hd
    rw [abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (by norm_num : (0:ℝ)<64)]
    have := mul_le_mul Real.pi_lt_four.le hs (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have he := Box.squares_ok (Box.approxExp_ok hm h) 6
  rw [← Real.exp_nat_mul, show ((↑(2^6 : ℕ) : ℝ) * (-(π * √d) / 64)) =
    -(π * √d) by norm_num; ring] at he
  exact he

end CMJ
