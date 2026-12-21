import Conjectures.Cuts.Task0591a6f08ab0a403450af054
import Conjectures.Goldbach.ButhePsiError094Small.Core.SmallRange

/-
This bundle adapts RSBounds, revision 82d7a55f02e52cd071cd8ed800cc889a23ad3e61,
and calr3/ternary-goldbach, revision 192ca57362fa3ee737cd83205cb9ea99526c4553,
including portions copyright 2026 Charlie Reams. Original notices are retained.
The low-range walk uses 94/100 on [11,1500) and the upstream 4/5 on [1500,10000).
Module paths and proof namespaces were relocated, and the unused end enclosure removed.
The range starting at 10000 uses previously verified repository lemmas.


Apache-2.0. See the repository LICENSE file.
Ternary Goldbach formalizes Harald Helfgott's ternary Goldbach theorem.
Canonical repository https://github.com/calr3/ternary-goldbach.
The portions of that project based on PrimeNumberTheoremAnd retain
their Apache-2.0 notice and attribution.


MIT License

Copyright (c) 2026 SparkInterval contributors
Copyright (c) 2026 Gershon Bialer. All rights reserved.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

theorem Conjectures.Goldbach.ButhePsiError094Small : (∀ (x : ℝ) (h11 : 11 < x)
    (h10 : x ≤ (10 : ℝ) ^ (10 : ℕ)),
        |Chebyshev.psi x - x| ≤ (0.94 : ℝ) * Real.sqrt x) := by
  intro x h11 h10
  by_cases hsmall : x < 10000
  · by_cases h1500 : x < 1500
    · have h := ButheSmallPsiFinite.gap_bound (show 8 ≤ x by linarith) hsmall
      have lo : 11 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h11.le)
      have hi : ⌊x⌋₊ < 1500 := (Nat.floor_lt (by linarith)).mpr h1500
      have hc : ((ButheSmallPsiFinite.kNum ⌊x⌋₊ : ℝ) /
          ButheSmallPsiFinite.kDen ⌊x⌋₊) = 0.94 := by
        simp only [ButheSmallPsiFinite.kNum, ButheSmallPsiFinite.kDen, ite_eq_left hi,
          ite_eq_right (by omega : ¬ ⌊x⌋₊ < 11)]
        norm_num
      rwa [hc] at h
    · exact (ButheSmallPsiFinite.small_four_fifths (le_of_not_gt h1500) hsmall).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg x))
  · by_cases hMillion : x < (10 : ℝ) ^ (6 : ℕ)
    · have hmax : x ≤ (100005648 : ℝ) :=
        hMillion.le.trans (by norm_num)
      have h := PsiFinite.GoldbachChebyshev.lowerRange x
        (by simpa using le_of_not_gt hsmall) (by simpa using hmax)
      exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg x))
    · exact Conjectures.Cuts.Task0591a6f08ab0a403450af054 x (le_of_not_gt hMillion) h10
