import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisQuarticHeilbronnWitness.Witness
import Conjectures.EmberEdisonNumberTheory.OeisQuarticCyclotomicNonresidue
import Conjectures.EmberEdisonNumberTheory.OeisQuarticIdealNormDegree
import Conjectures.EmberEdisonNumberTheory.OeisQuarticStructuredWitness
import Conjectures.EmberEdisonNumberTheory.OeisQuarticRamifiedNormCongruence

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/norm_euclidean_real_cyclic_quartic.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisQuarticPrimeConductorHeilbronn : (∀ (m : ℕ), m.Prime →
    ∀ (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {m} ℚ L]
      (K : IntermediateField ℚ L) [IsGalois ℚ K], Module.finrank ℚ K = 4 →
    ∀ (P : Ideal (NumberField.RingOfIntegers K)), P.IsPrime →
      P.under ℤ = Ideal.span (Set.singleton (m : ℤ)) →
      (∀ Q : Ideal (NumberField.RingOfIntegers K),
        Q.IsPrime → Q.under ℤ = P.under ℤ → Q = P) →
    ∀ (β : NumberField.RingOfIntegers K), β ∈ P → (Algebra.norm ℤ β).natAbs = m →
    ∀ (a : ℤ) (n q₁ q₂ : ℕ), IsCoprime a (m : ℤ) →
      q₁.Prime → q₂.Prime → (¬ q₁ ∣ m) → (¬ q₂ ∣ m) →
      (q₁ : ZMod m) ^ ((m - 1) / 4) ≠ 1 → (q₂ : ZMod m) ^ ((m - 1) / 4) ≠ 1 →
      0 < n → n < m → (n : ZMod m) = (a : ZMod m) ^ 4 →
      q₁ ∣ n → ¬ q₁ ^ 2 ∣ n → q₂ ∣ m - n → ¬ q₂ ^ 2 ∣ m - n →
      ¬ QuarticWitness.IsNormEuclidean K) := by
  intro m hm L _ _ _ K _ hK P hP hspan hunique β hβP hβ a n q₁ q₂ ha
    hq₁ hq₂ hqm₁ hqm₂ hnr₁ hnr₂ hn hnm hres hd₁ hsq₁ hd₂ hsq₂
  let allowed (k : ℕ) := ∃ I : Ideal (NumberField.RingOfIntegers K), I.absNorm = k
  have hdvd (q : ℕ) (hq : q.Prime) (hqm : ¬ q ∣ m)
      (hnr : (q : ZMod m) ^ ((m - 1) / 4) ≠ 1) :
      ∀ k, allowed k → q ∣ k → q ^ 2 ∣ k := by
    rintro k ⟨I, rfl⟩ hk
    exact Conjectures.EmberEdisonNumberTheory.OeisQuarticIdealNormDegree q 2 hq (Conjectures.EmberEdisonNumberTheory.OeisQuarticCyclotomicNonresidue m q hm hq hqm L K hK hnr) I hk
  have hw := Conjectures.EmberEdisonNumberTheory.OeisQuarticStructuredWitness m n q₁ q₂ a allowed hn hnm hres hd₁ hsq₁ hd₂ hsq₂
    (fun k hk => ⟨hdvd q₁ hq₁ hqm₁ hnr₁ k hk, hdvd q₂ hq₂ hqm₂ hnr₂ k hk⟩)
  have hcongr := Conjectures.EmberEdisonNumberTheory.OeisQuarticRamifiedNormCongruence K hK m P hP hspan hunique β hβP a
  refine (QuarticWitness.heilbronn_obstruction hm.pos a ha β hβ allowed hw hcongr ?_).2
  intro η
  let γ : NumberField.RingOfIntegers K := (a : NumberField.RingOfIntegers K) - η * β
  have hcop := QuarticWitness.natAbs_coprime_of_congr ha (hcongr η)
  refine ⟨?_, ⟨Ideal.span ({γ} : Set (NumberField.RingOfIntegers K)),
    Ideal.absNorm_span_singleton γ⟩⟩
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz, Nat.coprime_zero_left] at hcop
  exact hm.ne_one hcop
