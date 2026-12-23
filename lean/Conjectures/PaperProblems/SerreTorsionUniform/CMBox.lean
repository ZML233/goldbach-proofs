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

/-- Closed real bounds stored as integers in units of 10⁻⁴⁴. -/
structure Box where
  lo : ℤ
  hi : ℤ

namespace Box

def scale : ℤ := 10^44

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

def Contains (a : Box) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x * scale ∧ x * scale ≤ a.hi

def quotient (l u n : ℤ) : Box := ⟨l / n,-((-u)/n)⟩
def whole (i : ℤ) : Box := ⟨i * scale,i * scale⟩
def neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def divide (a : Box) (n : ℕ) : Box := quotient a.lo a.hi n
def pad (a b : Box) : Box := ⟨a.lo-b.hi,a.hi+b.hi⟩

def mul (a b : Box) : Box :=
  quotient (min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)))
    (max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))) scale

def power (a : Box) : ℕ → Box
  | 0 => whole 1
  | n+1 => (a.power n).mul a

variable {a b : Box} {x y z : ℝ}

theorem quotient_ok {l u n : ℤ} (hn : 0 < n)
    (hl : (l : ℝ) ≤ x * scale * n) (hu : x * scale * n ≤ (u : ℝ)) :
    (quotient l u n).Contains x := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · apply le_of_mul_le_mul_right _ hn'
    exact le_trans (by exact_mod_cast Int.ediv_mul_le l hn.ne') hl
  · apply le_of_mul_le_mul_right _ hn'
    apply le_trans hu
    have h : u ≤ -((-u)/n) * n := by
      rw [neg_mul, le_neg]
      exact Int.ediv_mul_le _ hn.ne'
    exact_mod_cast h

theorem whole_ok (i : ℤ) : (whole i).Contains (i : ℝ) := by
  simp [Contains,whole]

theorem Contains.neg (ha : a.Contains x) : a.neg.Contains (-x) := by
  simpa [Contains,Box.neg,neg_mul,and_comm] using ha

theorem Contains.add (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simpa [Contains,Box.add,add_mul] using And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

theorem Contains.divide (ha : a.Contains x) {n : ℕ} (hn : 0 < n) :
    (a.divide n).Contains (x/n) := by
  apply quotient_ok (by exact_mod_cast hn)
  · push_cast
    rw [mul_right_comm, div_mul_cancel₀ _ (by positivity)]
    exact ha.1
  · push_cast
    rw [mul_right_comm, div_mul_cancel₀ _ (by positivity)]
    exact ha.2

theorem Contains.pad (ha : a.Contains x) (hb : b.Contains y) (h : |z-x| ≤ y) :
    (a.pad b).Contains z := by
  have e := abs_le.mp h
  have h₁ := mul_le_mul_of_nonneg_right e.1 scale_pos.le
  have h₂ := mul_le_mul_of_nonneg_right e.2 scale_pos.le
  simp only [Contains, Box.pad, Int.cast_sub, Int.cast_add]
  constructor <;> linarith [ha.1,ha.2,hb.2]

theorem two_bounds {l u t : ℝ} (hx : l ≤ x ∧ x ≤ u)
    (hl : y ≤ l*t) (hu : y ≤ u*t) : y ≤ x*t := by
  rcases le_total 0 t with h|h
  · exact hl.trans (mul_le_mul_of_nonneg_right hx.1 h)
  · exact hu.trans (mul_le_mul_of_nonpos_right hx.2 h)

theorem four_bounds {l u r s t : ℝ} (hx : l ≤ x ∧ x ≤ u) (hy : r ≤ y ∧ y ≤ s)
    (hlr : t ≤ l*r) (hls : t ≤ l*s) (hur : t ≤ u*r) (hus : t ≤ u*s) : t ≤ x*y := by
  apply two_bounds hx
  · rw [mul_comm]
    exact two_bounds hy (by rwa [mul_comm]) (by rwa [mul_comm])
  · rw [mul_comm]
    exact two_bounds hy (by rwa [mul_comm]) (by rwa [mul_comm])

theorem Contains.mul (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have he : x*y*scale*scale = x*scale*(y*scale) := by ring
  apply quotient_ok (by decide +kernel)
  · rw [he]
    push_cast
    apply four_bounds ha hb <;> simp
  · rw [he, ← neg_le_neg_iff]
    have hna : (-(a.hi : ℝ) ≤ -(x*scale) ∧ -(x*scale) ≤ -(a.lo : ℝ)) :=
      ⟨neg_le_neg ha.2,neg_le_neg ha.1⟩
    rw [← neg_mul]
    push_cast
    apply four_bounds hna hb <;> simp

theorem Contains.power (ha : a.Contains x) (n : ℕ) : (a.power n).Contains (x^n) := by
  induction n with
  | zero => simpa [Box.power] using whole_ok 1
  | succ n ih => rw [Box.power,pow_succ]; exact ih.mul ha

theorem Contains.lt (ha : a.Contains x) (hb : b.Contains y) (h : a.hi < b.lo) : x < y := by
  apply lt_of_mul_lt_mul_right _ scale_pos.le
  exact lt_of_le_of_lt ha.2 (lt_of_lt_of_le (by exact_mod_cast h) hb.1)

end Box
end CMJ
