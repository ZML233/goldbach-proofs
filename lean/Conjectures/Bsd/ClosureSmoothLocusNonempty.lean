import Mathlib

namespace DenseGeneric

lemma field_ext (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  letI := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

lemma at_min {A : Type*} [CommRing A] [IsReduced A] {p : Ideal A} [p.IsPrime]
    (h : p ∈ minimalPrimes A) : IsField (Localization.AtPrime p) := by
  have := Ring.KrullDimLE.of_isLocalization p h (Localization.AtPrime p)
  exact Ring.KrullDimLE.isField_of_isReduced

end DenseGeneric

theorem Conjectures.Bsd.ClosureSmoothLocusNonempty : (by classical exact ∀ {R : Type*} {S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsReduced R] [IsReduced S] [Algebra ℚ S] [Nontrivial R], Function.Injective ⇑(algebraMap R S) → (Algebra.smoothLocus R S).Nonempty) := by
  intro R S _ _ _ _ _ _ _ h
  obtain ⟨⟨p,hp⟩⟩ := Ideal.nonempty_minimalPrimes (R := R) (I := ⊥) bot_ne_top
  have hh : p ∈ (Ideal.comap (algebraMap R S) ⊥).minimalPrimes := by
    rw [Ideal.comap_bot_of_injective _ h]; exact hp
  obtain ⟨q,hq,he⟩ := Ideal.exists_minimalPrimes_comap_eq _ _ hh
  have hq' := Ideal.IsMinimalPrime.isPrime hq
  refine ⟨⟨q,hq'⟩,?_⟩
  -- Direct specialization of my generic smoothness argument for ClosureSmoothAtMinimalPrime.
  have hc : Ideal.comap (algebraMap R S) q ∈ minimalPrimes R := he.symm ▸ hp
  letI := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  have hR : Algebra.FormallySmooth R (Localization.AtPrime (q.under R)) :=
    Algebra.FormallySmooth.of_isLocalization (q.under R).primeCompl
  have hS : Algebra.FormallySmooth (Localization.AtPrime (q.under R)) (Localization.AtPrime q) := by
    have : CharZero (Localization.AtPrime q) := Algebra.charZero_of_charZero ℚ _
    letI := (DenseGeneric.at_min hc).toField
    letI := (DenseGeneric.at_min hq).toField
    exact DenseGeneric.field_ext _ _
  exact Algebra.FormallySmooth.comp R (Localization.AtPrime (q.under R)) (Localization.AtPrime q)
