import Mathlib

namespace GenericSmooth

lemma field_ext (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  letI := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

lemma at_min {A : Type*} [CommRing A] [IsReduced A] {p : Ideal A} [p.IsPrime]
    (h : p ∈ minimalPrimes A) : IsField (Localization.AtPrime p) := by
  have := Ring.KrullDimLE.of_isLocalization p h (Localization.AtPrime p)
  exact Ring.KrullDimLE.isField_of_isReduced

end GenericSmooth

theorem Conjectures.Bsd.ClosureSmoothAtMinimalPrime : (by classical exact ∀ {R : Type*} {S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsReduced R] [IsReduced S] [Algebra ℚ S] {q : Ideal S} [q.IsPrime], q ∈ minimalPrimes S → q.under R ∈ minimalPrimes R → Algebra.IsSmoothAt R q) := by
  intro R S _ _ _ _ _ _ q _ hq hp
  let p := q.under R
  letI := Localization.AtPrime.algebraOfLiesOver p q
  have hR : Algebra.FormallySmooth R (Localization.AtPrime p) :=
    Algebra.FormallySmooth.of_isLocalization p.primeCompl
  have hS : Algebra.FormallySmooth (Localization.AtPrime p) (Localization.AtPrime q) := by
    have : CharZero (Localization.AtPrime q) := Algebra.charZero_of_charZero ℚ _
    letI := (GenericSmooth.at_min hp).toField
    letI := (GenericSmooth.at_min hq).toField
    exact GenericSmooth.field_ext _ _
  exact Algebra.FormallySmooth.comp R (Localization.AtPrime p) (Localization.AtPrime q)
