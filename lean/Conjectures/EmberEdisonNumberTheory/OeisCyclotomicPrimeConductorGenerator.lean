import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisQuarticCyclotomicNonresidue

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/norm_euclidean_real_cyclic_quartic.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisCyclotomicPrimeConductorGenerator : (∀ (m : ℕ), m.Prime → m ≠ 2 →
    ∀ (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {m} ℚ L]
      (K : IntermediateField ℚ L),
      ∃ (P : Ideal (NumberField.RingOfIntegers K)) (β : NumberField.RingOfIntegers K),
        P.IsPrime ∧ P.under ℤ = Ideal.span (Set.singleton (m : ℤ)) ∧
        (∀ Q : Ideal (NumberField.RingOfIntegers K),
          Q.IsPrime → Q.under ℤ = P.under ℤ → Q = P) ∧
        β ∈ P ∧ (Algebra.norm ℤ β).natAbs = m) := by
  intro m hm hm₂ L _ _ _ K
  letI : Fact m.Prime := ⟨hm⟩
  letI : NeZero m := ⟨hm.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ L (Set.mem_singleton m) hm.ne_zero
  let α : NumberField.RingOfIntegers L := hζ.toInteger - 1
  let β : NumberField.RingOfIntegers K := NumberField.RingOfIntegers.norm K α
  have hα : Algebra.norm ℤ α = (m : ℤ) := hζ.norm_toInteger_sub_one_of_prime_ne_two' hm₂
  have hβ : Algebra.norm ℤ β = (m : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [← hα, Algebra.coe_norm_int, Algebra.coe_norm_int,
      NumberField.RingOfIntegers.coe_norm, Algebra.norm_norm]
  have hβabs : (Algebra.norm ℤ β).natAbs = m := by simp [hβ]
  let I : Ideal (NumberField.RingOfIntegers K) := Ideal.span {β}
  have hdvd : m ∣ I.absNorm := by
    change m ∣ (Ideal.span ({β} : Set (NumberField.RingOfIntegers K))).absNorm
    rw [Ideal.absNorm_span_singleton, hβabs]
  obtain ⟨P, hPmax, hPover, hIP⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hm I hdvd
  letI : P.IsMaximal := hPmax
  have hPprime : P.IsPrime := inferInstance
  letI : P.LiesOver (Ideal.span {(m : ℤ)}) := ⟨hPover.symm⟩
  have hβP : β ∈ P := Ideal.dvd_iff_le.mp hIP (Ideal.subset_span (Set.mem_singleton β))
  refine ⟨P, β, hPprime, hPover, ?_, hβP, hβabs⟩
  have hcard := IsCyclotomicExtension.Rat.ncard_primesOver_of_prime m L
  obtain ⟨Z, hZ⟩ := Set.ncard_eq_one.mp hcard
  obtain ⟨R, hRmax, hRP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := NumberField.RingOfIntegers L) P
  letI : R.IsMaximal := hRmax
  letI : R.LiesOver P := hRP
  letI : R.LiesOver (Ideal.span {(m : ℤ)}) := Ideal.LiesOver.trans R P (Ideal.span {(m : ℤ)})
  have hRmem : R ∈ (Ideal.span {(m : ℤ)}).primesOver (NumberField.RingOfIntegers L) :=
    ⟨inferInstance, inferInstance⟩
  have hRZ : R = Z := Set.mem_singleton_iff.mp (hZ ▸ hRmem)
  intro Q hQprime hQP
  letI : Q.IsPrime := hQprime
  letI : Q.LiesOver (Ideal.span {(m : ℤ)}) := ⟨(hQP.trans hPover).symm⟩
  obtain ⟨⟨S, hSprime, hSQ⟩⟩ := Q.nonempty_primesOver (S := NumberField.RingOfIntegers L)
  letI : S.IsPrime := hSprime
  letI : S.LiesOver Q := hSQ
  letI : S.LiesOver (Ideal.span {(m : ℤ)}) := Ideal.LiesOver.trans S Q (Ideal.span {(m : ℤ)})
  have hSmem : S ∈ (Ideal.span {(m : ℤ)}).primesOver (NumberField.RingOfIntegers L) :=
    ⟨inferInstance, inferInstance⟩
  have hSZ : S = Z := Set.mem_singleton_iff.mp (hZ ▸ hSmem)
  calc
    Q = S.under (NumberField.RingOfIntegers K) := Ideal.over_def S Q
    _ = R.under (NumberField.RingOfIntegers K) := congrArg _ (hSZ.trans hRZ.symm)
    _ = P := (Ideal.over_def R P).symm
