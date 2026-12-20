import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.RingTheory_DedekindDomain_SInteger_Rank

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/NumberField/Units/SUnit/Basic.lean
-/

section

namespace TauCeti

 
theorem finrank_sUnits_numberField (F : Type*) [Field F] [NumberField F]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) [Finite S] :
    Module.finrank ℤ (Additive (S.unit F)) = NumberField.Units.rank F + Nat.card S := by
  rw [finrank_sUnits, NumberField.Units.finrank_eq]

 
theorem relIndex_range_powMonoidHom_sUnits_numberField (F : Type*) [Field F] [NumberField F]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) [Finite S]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity F n] :
    (powMonoidHom n : Fˣ →* Fˣ).range.relIndex (S.unit F) =
      n ^ (Fintype.card (NumberField.InfinitePlace F) + Nat.card S) := by
  rw [relIndex_range_powMonoidHom_sUnits, NumberField.Units.finrank_eq,
    HasEnoughRootsOfUnity.natCard_rootsOfUnity, ← pow_succ, NumberField.Units.rank]
  have := Fintype.card_pos (α := NumberField.InfinitePlace F)
  congr 1
  omega

end TauCeti
