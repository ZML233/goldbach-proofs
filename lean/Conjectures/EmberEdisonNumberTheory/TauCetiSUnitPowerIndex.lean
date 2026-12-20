import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.NumberTheory_NumberField_Units_SUnit_Basic

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of TauCetiProject.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/NumberField/Units/SUnit/Basic.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex : (∀ (F : Type) [Field F] [NumberField F]
      (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) [Finite S]
      (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity F n],
      (powMonoidHom n : Fˣ →* Fˣ).range.relIndex (Set.unit S F) =
        n ^ (Fintype.card (NumberField.InfinitePlace F) + Nat.card S)) := by
  intro F _ _ S _ n _ _
  exact TauCeti.relIndex_range_powMonoidHom_sUnits_numberField F S n
