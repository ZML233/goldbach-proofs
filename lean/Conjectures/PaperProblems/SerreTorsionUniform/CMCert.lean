import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMExp
import Conjectures.PaperProblems.SerreTorsionUniform.CMSeries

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

def parity (d : ℕ) : ℤ := if d % 2 = 0 then 1 else -1

theorem abs_parity (d : ℕ) : |(parity d : ℝ)| = 1 := by
  unfold parity
  split <;> norm_num

namespace Box

def approxE (a : Box) :=
  (((whole 1).add ((whole 240).mul a)).add ((whole 2160).mul (a.power 2))).add
    ((whole 6720).mul (a.power 3)) |>.add ((whole 17520).mul (a.power 4))

def approxU (a : Box) :=
  ((whole 1).add ((whole (-1)).mul a)).add ((whole (-1)).mul (a.power 2))

def approxErr (t : Box) := (whole 300000).mul (t.power 5)

theorem approxE_ok {a : Box} {x : ℝ} (ha : a.Contains x) : a.approxE.Contains (polyE x) := by
  simpa [approxE,polyE] using ((((whole_ok 1).add ((whole_ok 240).mul ha)).add
    ((whole_ok 2160).mul (ha.power 2))).add ((whole_ok 6720).mul (ha.power 3))).add
    ((whole_ok 17520).mul (ha.power 4))

theorem approxU_ok {a : Box} {x : ℝ} (ha : a.Contains x) : a.approxU.Contains (polyU x) := by
  simpa [approxU,polyU] using ((whole_ok 1).add ((whole_ok (-1)).mul ha)).add
    ((whole_ok (-1)).mul (ha.power 2))

theorem approxErr_ok {t : Box} {x : ℝ} (ht : t.Contains x) :
    t.approxErr.Contains (err x) := by
  simpa [approxErr,err] using (whole_ok 300000).mul (ht.power 5)

def q (d r : ℕ) := (whole (parity d)).mul (magnitude r)
def numerator (d r : ℕ) :=
  (((q d r).approxE).pad ((magnitude r).approxErr)).power 3
def denominator (d r : ℕ) :=
  (magnitude r).mul ((((q d r).approxU).pad ((magnitude r).approxErr)).power 24)

abbrev Valid (d r : ℕ) (j : ℤ) : Prop :=
  RootBound d r ∧ d ≤ 256 ∧ (magnitude r).hi * 32 ≤ scale ∧
  ((whole (parity d * j - 1)).mul (denominator d r)).hi < (numerator d r).lo ∧
  (numerator d r).hi < ((whole (parity d * j + 1)).mul (denominator d r)).lo

theorem small {d r : ℕ} {j : ℤ} (hv : Valid d r j) :
    |(parity d : ℝ) * radius d| ≤ 1/32 := by
  have hm := magnitude_ok hv.1 hv.2.1
  rw [abs_mul,abs_parity,one_mul,abs_of_pos (radius_pos d)]
  apply le_of_mul_le_mul_right _ scale_pos
  apply hm.2.trans
  have he : ((magnitude r).hi : ℝ) * 32 ≤ scale := by exact_mod_cast hv.2.2.1
  linarith

theorem isolate {d r : ℕ} {j n : ℤ} (hv : Valid d r j) {e u : ℝ}
    (he : |e - polyE ((parity d : ℝ)*radius d)| ≤ err |(parity d : ℝ)*radius d|)
    (hu : |u - polyU ((parity d : ℝ)*radius d)| ≤ err |(parity d : ℝ)*radius d|)
    (hid : e^3 = ((parity d * n : ℤ) : ℝ) * (radius d * u^24)) : n = j := by
  have ht := magnitude_ok hv.1 hv.2.1
  have ha : (q d r).Contains ((parity d : ℝ)*radius d) := (whole_ok _).mul ht
  rw [abs_mul, abs_parity, one_mul, abs_of_pos (radius_pos d)] at he hu
  have hb := approxErr_ok ht
  have hn : (numerator d r).Contains (e^3) := ((approxE_ok ha).pad hb he).power 3
  have hd : (denominator d r).Contains (radius d * u^24) :=
    ht.mul (((approxU_ok ha).pad hb hu).power 24)
  have lo := (((whole_ok (parity d*j-1)).mul hd).lt hn hv.2.2.2.1)
  have hi := hn.lt ((whole_ok (parity d*j+1)).mul hd) hv.2.2.2.2
  rw [hid] at lo hi
  have hpos : 0 ≤ radius d * u^24 := mul_nonneg (radius_pos d).le (by positivity)
  have hl : parity d*j-1 < parity d*n := by exact_mod_cast lt_of_mul_lt_mul_right lo hpos
  have hh : parity d*n < parity d*j+1 := by exact_mod_cast lt_of_mul_lt_mul_right hi hpos
  have hp : parity d ≠ 0 := by unfold parity; split <;> decide
  exact mul_left_cancel₀ hp (by omega)

end Box
end CMJ
