import Mathlib.GroupTheory.Index
import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.GroupTheory_Index_Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/GroupTheory/Index/Map.lean
-/

open scoped Pointwise

section

namespace Subgroup

variable {G G' : Type*} [Group G] [Group G']

 
theorem index_map_mul_relIndex_ker (H : Subgroup G) (f : G →* G')
    (hf : Function.Surjective f) :
    (H.map f).index * H.relIndex f.ker = H.index := by
  rw [Subgroup.index_map, f.range_eq_top_of_surjective hf,
    Subgroup.index_top, mul_one,
    ← Subgroup.relIndex_sup_of_le_normalizer
      (H := H) (N := f.ker) Subgroup.le_normalizer_of_normal, mul_comm]
  exact Subgroup.relIndex_mul_index (H := H) (K := H ⊔ f.ker) le_sup_left

 
@[simp]
theorem index_smul {α : Type*} [Group α] [MulDistribMulAction α G] (a : α)
    (H : Subgroup G) : (a • H).index = H.index :=
  index_map_of_bijective (MulAction.bijective a) H

end Subgroup

namespace MonoidHom

variable {G G' : Type*} [Group G] [Group G']

 
theorem index_range_mul_index_mul_card_inf_ker (f : G →* G') (H : Subgroup G) :
    f.range.index * H.index * Nat.card ↥(H ⊓ f.ker) = (H.map f).index * Nat.card f.ker := by
  
  rw [H.index_map f, ← Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ f.ker),
    Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal,
    ← Subgroup.relIndex_mul_card (H := H) (K := f.ker)]
  ac_rfl

end MonoidHom
