import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisQuarticCyclotomicNonresidue
import Conjectures.EmberEdisonNumberTheory.OeisQuarticHeilbronnWitness.Witness
import Conjectures.EmberEdisonNumberTheory.OeisCyclotomicPrimeConductorGenerator
import Conjectures.EmberEdisonNumberTheory.OeisQuarticPrimeConductorHeilbronn

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/norm_euclidean_real_cyclic_quartic.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisQuarticPrimeConductorCriterion : (∀ (m : ℕ), m.Prime →
    ∀ (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {m} ℚ L]
      (K : IntermediateField ℚ L), Module.finrank ℚ K = 4 →
    ∀ (a : ℤ) (n q₁ q₂ : ℕ), IsCoprime a (m : ℤ) →
      q₁.Prime → q₂.Prime → (¬ q₁ ∣ m) → (¬ q₂ ∣ m) →
      (q₁ : ZMod m) ^ ((m - 1) / 4) ≠ 1 → (q₂ : ZMod m) ^ ((m - 1) / 4) ≠ 1 →
      0 < n → n < m → (n : ZMod m) = (a : ZMod m) ^ 4 →
      q₁ ∣ n → ¬ q₁ ^ 2 ∣ n → q₂ ∣ m - n → ¬ q₂ ^ 2 ∣ m - n →
      ¬ QuarticWitness.IsNormEuclidean K) := by
  intro m hm L _ _ _ K hK
  letI : NeZero m := ⟨hm.ne_zero⟩
  have hm₂ : m ≠ 2 := by
    intro h
    have hL : Module.finrank ℚ L = m - 1 := by
      rw [IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat hm.pos),
        Nat.totient_prime hm]
    have hmul := Module.finrank_mul_finrank ℚ K L
    rw [hK, hL, h] at hmul
    omega
  letI : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {m} ℚ L
  letI : IsGalois ℚ K := inferInstance
  obtain ⟨P, β, hP, hspan, hunique, hβP, hβ⟩ := Conjectures.EmberEdisonNumberTheory.OeisCyclotomicPrimeConductorGenerator m hm hm₂ L K
  exact Conjectures.EmberEdisonNumberTheory.OeisQuarticPrimeConductorHeilbronn m hm L K hK P hP hspan hunique β hβP hβ
