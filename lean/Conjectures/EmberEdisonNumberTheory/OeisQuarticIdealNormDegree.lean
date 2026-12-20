import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/norm_euclidean_real_cyclic_quartic.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisQuarticIdealNormDegree : (∀ {K : Type} [Field K] [NumberField K] (p d : ℕ), p.Prime →
    (∀ P : Ideal (NumberField.RingOfIntegers K),
      P.IsMaximal → P.under ℤ = Ideal.span {(p : ℤ)} → d ≤ P.inertiaDeg ℤ) →
    ∀ I : Ideal (NumberField.RingOfIntegers K), p ∣ I.absNorm → p ^ d ∣ I.absNorm) := by
  intro K _ _ p d hprime hdegree I hI
  obtain ⟨P, hmax, hover, hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hprime I hI
  letI : P.IsMaximal := hmax
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hover.symm⟩
  have hd := pow_dvd_pow p (hdegree P hmax hover)
  rw [Ideal.pow_inertiaDeg p P] at hd
  exact hd.trans (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdiv))
