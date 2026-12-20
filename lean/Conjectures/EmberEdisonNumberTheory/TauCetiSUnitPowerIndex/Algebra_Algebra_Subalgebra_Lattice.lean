import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Algebra/Algebra/Subalgebra/Lattice.lean
-/

section

namespace Algebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

 
@[simp]
theorem algebraMap_botEquivOfInjective (h : Function.Injective (algebraMap R A))
    (x : (⊥ : Subalgebra R A)) : algebraMap R A (botEquivOfInjective h x) = (x : A) := by
  
  simpa using
    congr_arg Subtype.val ((botEquivOfInjective h).symm.commutes (botEquivOfInjective h x)).symm

variable (R) in

 
theorem adjoin_coe_eq_span {M₀ : Type*} [SetLike M₀ A] [SubmonoidClass M₀ A] (M : M₀) :
    Subalgebra.toSubmodule (adjoin R (M : Set A)) = Submodule.span R (M : Set A) :=
  adjoin_eq_span_of_subset R <| .trans
    (SetLike.coe_subset_coe.2 <| (Submonoid.closure_le (S := .ofClass M)).2 subset_rfl)
    Submodule.subset_span

end Algebra

namespace Subalgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

 
instance isMulCommutative_bot : IsMulCommutative (⊥ : Subalgebra R A) :=
  Algebra.adjoin_empty R A ▸ Algebra.isMulCommutative_adjoin R (by simp)

end Subalgebra

end
