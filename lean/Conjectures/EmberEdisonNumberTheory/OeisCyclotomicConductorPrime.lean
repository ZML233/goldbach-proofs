import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/norm_euclidean_real_cyclic_quartic.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisCyclotomicConductorPrime : (∀ (m : ℕ), m.Prime →
    ∀ (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {m} ℚ L]
      (K : IntermediateField ℚ L),
      ∃ P : Ideal (NumberField.RingOfIntegers K),
        P.IsPrime ∧ P.under ℤ = Ideal.span (Set.singleton (m : ℤ)) ∧
        P.absNorm = m ∧
        ∀ Q : Ideal (NumberField.RingOfIntegers K),
          Q.IsPrime → Q.under ℤ = P.under ℤ → Q = P) := by
  intro m hm L _ _ _ K
  letI : NeZero m := ⟨hm.ne_zero⟩
  letI : Fact m.Prime := ⟨hm⟩
  let O := NumberField.RingOfIntegers K
  let S := NumberField.RingOfIntegers L
  let p : Ideal ℤ := Ideal.span {(m : ℤ)}
  letI : p.IsMaximal := Int.ideal_span_isMaximal_of_prime m
  obtain ⟨P, hPmax, hPover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := O) p
  letI : P.IsMaximal := hPmax
  letI : P.LiesOver p := hPover
  obtain ⟨R, hRmax, hRover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) P
  letI : R.IsMaximal := hRmax
  letI : R.LiesOver P := hRover
  letI : R.LiesOver p := Ideal.LiesOver.trans R P p
  have hRdeg := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime m L R
  have hdiv : P.inertiaDeg ℤ ∣ R.inertiaDeg ℤ := Ideal.inertiaDeg_below_dvd (R := ℤ) P R
  rw [hRdeg] at hdiv
  have hPdeg : P.inertiaDeg ℤ = 1 := Nat.dvd_one.mp hdiv
  have hPnorm : P.absNorm = m := by
    have h := Ideal.natAbs_pow_inertiaDeg (m : ℤ) P
    simpa only [hPdeg, one_pow, pow_one, Int.natAbs_natCast] using h.symm
  refine ⟨P, inferInstance, (Ideal.over_def P p).symm, hPnorm, ?_⟩
  intro Q hQprime hQunder
  letI : Q.IsPrime := hQprime
  letI : Q.LiesOver p := ⟨(Ideal.over_def P p).trans hQunder.symm⟩
  letI : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q p
  obtain ⟨R', hR'max, hR'over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) Q
  letI : R'.IsMaximal := hR'max
  letI : R'.LiesOver Q := hR'over
  letI : R'.LiesOver p := Ideal.LiesOver.trans R' Q p
  have hζ := IsCyclotomicExtension.zeta_spec m ℚ L
  have hsame : R' = R :=
    (IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' m L hζ R').trans
      (IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' m L hζ R).symm
  exact (Ideal.over_def R' Q).trans (hsame ▸ (Ideal.over_def R P).symm)
