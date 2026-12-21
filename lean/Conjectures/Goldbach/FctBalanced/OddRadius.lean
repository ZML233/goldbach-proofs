import Conjectures.Goldbach.FctBalanced.OddSolve
import Conjectures.Goldbach.FctBalanced.Valuation

/-
SPDX-License-Identifier: Apache-2.0
The two radii about the ramified centre in residue characteristic three.
-/
noncomputable section
namespace SquareProfile
open OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime] {r : PadicAlgCl p} {h b : ℝ}

lemma bound_power (hr : VBound p r h) (n : ℕ) (hh : b ≤ n*h) : VBound p (r^n) b :=
  (hr.pow n).mono hh

lemma scaled_val (n q m k : ℕ) (hq : VExact p (q : PadicAlgCl p) 1)
    (hn : n = q^m*k) : VBound p (n : PadicAlgCl p) (m:ℝ) := by
  rw [hn,Nat.cast_mul,Nat.cast_pow]
  simpa using (hq.pow m).bound.mul (numer k)

namespace Odd

lemma radius_half (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) 1) (hr : VBound p r 0)
    (hD : VBound p (D r) 1) : VBound p r (1/2) := by
  have h6 : VBound p (6 : PadicAlgCl p) 1 := by
    simpa using six h3
  have hh := (hD.add ((h6.mul hr).mono (by norm_num))).sub h3.bound
  have ht : VBound p (2*r^2) 1 := hh.congr (by unfold D; ring)
  by_cases he : r = 0
  · rw [he]; exact VBound.zero
  have hv := val he
  have hl := (h2.mul (hv.pow 2)).bound_iff.mp ht
  exact hv.bound.mono (by push_cast at hl; linarith)

lemma radius_full (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) 1) (hr : VBound p r 0)
    (hD : VBound p (D r) 1) (hQ : VBound p (Q r) 4) : VBound p r (2/3) := by
  have hu := radius_half h2 h3 hr hD
  have h36 := scaled_val 36 3 2 4 h3 (by decide)
  have h₂ := scaled_val 216 3 3 8 h3 (by decide)
  have h₃ := scaled_val 324 3 4 4 h3 (by decide)
  have h₄ := scaled_val 243 3 5 1 h3 (by decide)
  have h₅ := scaled_val 81 3 4 1 h3 (by decide)
  have hq : VBound p (Q r-36*r^5-36*r^4+216*r^3-324*r^2+243*r-81) 4 := by
    norm_num at h36 h₂ h₃ h₄ h₅
    exact (((((hQ.sub ((h36.mul (hu.pow 5)).mono (by norm_num))).sub
      ((h36.mul (hu.pow 4)).mono (by norm_num))).add
      ((h₂.mul (hu.pow 3)).mono (by norm_num))).sub
      ((h₃.mul (hu.pow 2)).mono (by norm_num))).add
      ((h₄.mul hu).mono (by norm_num))).sub h₅
  have ht : VBound p (-16*r^6) 4 := hq.congr (by unfold Q; ring)
  by_cases he : r = 0
  · rw [he]; exact VBound.zero
  have hv := val he
  have hl := ((sixteen h2).neg.mul (hv.pow 6)).bound_iff.mp ht
  exact hv.bound.mono (by push_cast at hl; linarith)

end Odd
end SquareProfile
end
