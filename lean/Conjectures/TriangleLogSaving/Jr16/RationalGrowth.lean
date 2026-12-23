import Conjectures.TriangleLogSaving.Jr16.Growth

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

open Filter

lemma growthQ (a b p q : ℤ) (r s : ℚ) :
    ∀ᶠ k : ℕ in atTop, ∀ i j : ℕ, i ≤ k → j ≤ k → a ≠ 0 → (j < i → b ≠ 0) →
      (a : ℝ) * rate ^ i + b * rate ^ j ≠ 0 →
      (k : ℝ) * (a * rate ^ i + b * rate ^ j) +
        p * rate ^ i + q * rate ^ j + r + s * rate ^ k ≠ 0 := by
  let c : ℤ := ↑r.den * ↑s.den
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast r.den_nz) (by exact_mod_cast s.den_nz)
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hr : (c : ℝ) * r = ↑r.num * (s.den : ℝ) := by
    have he : (r : ℝ) * r.den = r.num := by
      exact_mod_cast Rat.mul_den_eq_num r
    unfold c
    push_cast
    rw [← he]
    ring
  have hs : (c : ℝ) * s = ↑s.num * (r.den : ℝ) := by
    have he : (s : ℝ) * s.den = s.num := by
      exact_mod_cast Rat.mul_den_eq_num s
    unfold c
    push_cast
    rw [← he]
    ring
  filter_upwards [growth (c*a) (c*b) (c*p) (c*q) (r.num*s.den) (s.num*r.den)] with k hk
  intro i j hi hj ha hb hn he
  apply hk i j hi hj (mul_ne_zero hc ha) (fun h => mul_ne_zero hc (hb h))
  · push_cast
    rw [mul_assoc,mul_assoc (c : ℝ) (b : ℝ),← mul_add]
    exact mul_ne_zero hc' hn
  · push_cast
    rw [← hr,← hs]
    linear_combination (c : ℝ) * he

end TLS09.J16
