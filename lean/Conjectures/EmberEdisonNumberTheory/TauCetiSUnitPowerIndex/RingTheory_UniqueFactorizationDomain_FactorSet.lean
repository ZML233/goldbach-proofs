import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/UniqueFactorizationDomain/FactorSet.lean
-/

section

namespace Associates

variable {α : Type*} [CommMonoidWithZero α] [DecidableEq (Associates α)]
  [∀ p : Associates α, Decidable (Irreducible p)]

 
@[simp]
theorem count_top (p : Associates α) : p.count (⊤ : FactorSet α) = 0 := by
  unfold Associates.count
  split_ifs <;> rfl

end Associates
