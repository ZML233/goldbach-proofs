import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748ClassNumberSeriesBound.OeisA060748ClassNumberCertificate

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748ClassNumberSeriesBound : (∀ (a : ℝ), 0 < a → ∀ (c : ℕ → ℝ),
    (∀ n, |c n| ≤ (n.divisors.card : ℝ)) →
    ∀ (M : ℕ), 1 ≤ M → ∀ (prefixUpper : ℝ),
      let f : ℕ → ℝ := fun k =>
        let x : ℝ := a * ((k : ℝ) + 1)
        c (k + 1) * (Real.exp (-x) / x +
          ∫ t : ℝ in Set.Ioi x, Real.exp (-t) / t)
      (Finset.range M).sum f ≤ prefixUpper →
      tsum f ≤ prefixUpper + (2 / a) * Real.exp (-(a * (M : ℝ))) *
        (1 + Real.log (M : ℝ) + (2 + Real.log (M : ℝ)) / (a * (M : ℝ)))) := by
  intro a ha c hc M hM prefixUpper f hPrefix
  have hEq (k : ℕ) : f k = c (k + 1) * Oeis.A060748.classNumberWeight a (k + 1) := by
    simp only [f, Oeis.A060748.classNumberWeight, Nat.cast_add, Nat.cast_one]
  calc
    tsum f = tsum (fun k => c (k + 1) * Oeis.A060748.classNumberWeight a (k + 1)) :=
      tsum_congr hEq
    _ ≤ _ := Oeis.A060748.class_number_series_le ha c hc hM
      ((Finset.sum_congr rfl (fun k _ => (hEq k).symm)).trans_le hPrefix)
