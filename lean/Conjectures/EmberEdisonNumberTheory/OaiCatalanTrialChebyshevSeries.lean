import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanChebyshevUGeneratingSeries

/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI, OAI/NumberTheory/Catalan/Energy/BarrierTrialUHasSum.lean
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Specialized the finite coefficients and used the verified generating series.
-/
open Polynomial

private theorem barrierTailRow_U_hasSum (z r : ℂ) (hz : ‖z‖ < 1)
    {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ => (r * z ^ (k + 1)).re * (Chebyshev.U ℝ (k : ℤ)).eval x)
      (r * z / (1 - 2 * (x : ℂ) * z + z ^ 2)).re := by
  have hc : HasSum
      (fun k : ℕ => (r * z ^ (k + 1)) *
        (((Chebyshev.U ℝ (k : ℤ)).eval x : ℝ) : ℂ))
      (r * z / (1 - 2 * (x : ℂ) * z + z ^ 2)) := by
    convert (Conjectures.EmberEdisonNumberTheory.OaiCatalanChebyshevUGeneratingSeries x z hx hz).mul_left (r * z) using 1
    · funext k
      rw [pow_succ]
      ring
    · simp only [div_eq_mul_inv, one_mul]
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
    Complex.hasSum_re hc

private theorem barrierTail_U_hasSum (tail : List (ℂ × ℂ))
    (htail : ∀ zr ∈ tail, ‖zr.1‖ < 1) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ =>
      (tail.map (fun zr : ℂ × ℂ => zr.2 * zr.1 ^ (k + 1))).sum.re *
        (Chebyshev.U ℝ (k : ℤ)).eval x)
      (tail.map (fun zr : ℂ × ℂ =>
        zr.2 * zr.1 / (1 - 2 * (x : ℂ) * zr.1 + zr.1 ^ 2))).sum.re := by
  revert htail
  induction tail with
  | nil =>
      intro _
      simp
  | cons zr tail ih =>
      intro htail
      have hr := barrierTailRow_U_hasSum zr.1 zr.2 (htail zr List.mem_cons_self) hx
      have ht := ih (fun w hw => htail w (List.mem_cons_of_mem _ hw))
      simpa only [List.map_cons, List.sum_cons, Complex.add_re, add_mul] using hr.add ht

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanTrialChebyshevSeries : (∀ (cs : List ℤ) (tail : List (ℂ × ℂ)) (x : ℝ),
          (∀ zr ∈ tail, ‖zr.1‖ < 1) → |x| ≤ 1 →
          HasSum (fun k : ℕ =>
              ((cs.getD k 0 : ℝ) / 100000000 +
                (tail.map (fun zr : ℂ × ℂ => zr.2 * zr.1 ^ (k + 1))).sum.re) * ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x))
            ((Finset.range cs.length).sum
              (fun k => ((cs.getD k 0 : ℝ) / 100000000) * ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x)) +
              (tail.map (fun zr : ℂ × ℂ => zr.2 * zr.1 / (1 - 2 * (x : ℂ) * zr.1 + zr.1 ^ 2))).sum.re)) := by
  intro cs tail x htail hx
  have hs : HasSum
      (fun k : ℕ => ((cs.getD k 0 : ℝ) / 100000000) *
        (Chebyshev.U ℝ (k : ℤ)).eval x)
      (∑ k ∈ Finset.range cs.length, ((cs.getD k 0 : ℝ) / 100000000) *
        (Chebyshev.U ℝ (k : ℤ)).eval x) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    have hlen : cs.length ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    rw [List.getD_eq_default cs 0 hlen]
    norm_num
  simpa only [add_mul] using hs.add (barrierTail_U_hasSum tail htail hx)
