import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/norm_euclidean_real_cyclic_quartic.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisQuarticCyclotomicNonresidue : (∀ (m q : ℕ), m.Prime → q.Prime → ¬ q ∣ m →
    ∀ (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {m} ℚ L]
      (K : IntermediateField ℚ L), Module.finrank ℚ K = 4 →
      (q : ZMod m) ^ ((m - 1) / 4) ≠ 1 →
      ∀ P : Ideal (NumberField.RingOfIntegers K),
        P.IsMaximal → P.under ℤ = Ideal.span (Set.singleton (q : ℤ)) →
        2 ≤ P.inertiaDeg ℤ) := by
  intro m q hm hq hqm L _ _ _ K hK hnon P hmax hover
  letI : NeZero m := ⟨hm.ne_zero⟩
  letI : Fact q.Prime := ⟨hq⟩
  letI : P.IsMaximal := hmax
  letI : P.LiesOver (Ideal.span {(q : ℤ)}) := ⟨hover.symm⟩
  obtain ⟨Q, hQmax, hQover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := NumberField.RingOfIntegers L) P
  letI : Q.IsMaximal := hQmax
  letI : Q.LiesOver P := hQover
  letI : Q.LiesOver (Ideal.span {(q : ℤ)}) :=
    Ideal.LiesOver.trans Q P (Ideal.span {(q : ℤ)})
  have degree : Module.finrank K L = (m - 1) / 4 := by
    have hL : Module.finrank ℚ L = m - 1 := by
      rw [IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat hm.pos),
        Nat.totient_prime hm]
    have hmul := Module.finrank_mul_finrank ℚ K L
    rw [hK, hL] at hmul
    omega
  have fullGalois : IsGalois ℚ L := IsCyclotomicExtension.isGalois {m} ℚ L
  letI : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let G := L ≃ₐ[K] L
  letI : IsGaloisGroup G (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) :=
    IsGaloisGroup.of_isFractionRing G _ _ K L
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      P (NumberField.RingOfIntegers L) G
  rw [Ideal.inertiaDegIn_eq_inertiaDeg P Q G] at hfund
  change _ = Nat.card (L ≃ₐ[K] L) at hfund
  rw [IsGalois.card_aut_eq_finrank] at hfund
  by_contra hsmall
  have hone : P.inertiaDeg ℤ = 1 := by
    have hp := Ideal.inertiaDeg_pos P ℤ
    omega
  have htop : orderOf (q : ZMod m) = Q.inertiaDeg (NumberField.RingOfIntegers K) := by
    rw [← IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd q L Q hqm,
      Ideal.inertiaDeg_tower (R := ℤ) P Q, hone, one_mul]
  have hdvd : orderOf (q : ZMod m) ∣ (m - 1) / 4 := by
    rw [htop, ← degree, ← hfund]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  exact hnon (orderOf_dvd_iff_pow_eq_one.mp hdvd)
