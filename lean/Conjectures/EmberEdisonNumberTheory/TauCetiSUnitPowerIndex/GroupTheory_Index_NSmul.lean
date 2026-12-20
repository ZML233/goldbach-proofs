import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.GroupTheory_Index_Map

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/GroupTheory/Index/NSmul.lean
-/

section

open Module

namespace Subgroup

variable {G : Type*} [CommGroup G]

 
theorem subgroupOf_ker_powMonoidHom (U : Subgroup G) (n : ℕ) :
    (powMonoidHom (α := G) n).ker.subgroupOf U = (powMonoidHom (α := U) n).ker := by
  ext
  simp [mem_subgroupOf, Subtype.ext_iff]

 

theorem index_range_pow_mul_card_ker (U : Subgroup G) [U.FiniteIndex] (n : ℕ) :
    (powMonoidHom (α := G) n).range.index * Nat.card (powMonoidHom (α := U) n).ker =
      Nat.card (powMonoidHom (α := G) n).ker * (powMonoidHom (α := U) n).range.index := by
  set φG := powMonoidHom (α := G) n
  set φU := powMonoidHom (α := U) n
  
  have hBU : U.map φG ≤ U := by
    rintro _ ⟨u, hu, rfl⟩
    exact U.pow_mem hu n
  have hmap : (U.map φG).index = φU.range.index * U.index := by
    rw [← relIndex_mul_index hBU, relIndex, subgroupOf_map_powMonoidHom_eq_range]
  
  have hker : Nat.card ↥(U ⊓ φG.ker) = Nat.card φU.ker := by
    rw [inf_comm, ← subgroupOf_map_subtype, card_map_of_injective U.subtype_injective,
      subgroupOf_ker_powMonoidHom]
  
  have h := φG.index_range_mul_index_mul_card_inf_ker U
  rw [hmap, hker] at h
  refine mul_right_cancel₀ (FiniteIndex.index_ne_zero (H := U)) ?_
  calc φG.range.index * Nat.card φU.ker * U.index
      = φG.range.index * U.index * Nat.card φU.ker := by ac_rfl
    _ = φU.range.index * U.index * Nat.card φG.ker := h
    _ = Nat.card φG.ker * φU.range.index * U.index := by ac_rfl

end Subgroup

namespace MulEquiv

variable {G H : Type*} [CommGroup G] [CommGroup H]

 

lemma map_ker_powMonoidHom (e : G ≃* H) (n : ℕ) :
    ((powMonoidHom n : G →* G).ker).map e.toMonoidHom = (powMonoidHom n : H →* H).ker := by
  ext x
  rw [Subgroup.mem_map_equiv]
  simp only [MonoidHom.mem_ker, powMonoidHom_apply]
  rw [← map_pow, EmbeddingLike.map_eq_one_iff]

 
theorem card_ker_powMonoidHom (e : G ≃* H) (n : ℕ) :
    Nat.card (powMonoidHom n : G →* G).ker = Nat.card (powMonoidHom n : H →* H).ker := by
  rw [← e.map_ker_powMonoidHom n]
  exact Nat.card_congr (Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).toEquiv

 

theorem index_range_powMonoidHom (e : G ≃* H) (n : ℕ) :
    (powMonoidHom n : G →* G).range.index = (powMonoidHom n : H →* H).range.index := by
  rw [← e.map_range_powMonoidHom n, Subgroup.index_map_equiv]

end MulEquiv

namespace AddEquiv

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem index_range_nsmulAddMonoidHom (e : G ≃+ H) (n : ℕ) :
    (nsmulAddMonoidHom (α := G) n).range.index =
      (nsmulAddMonoidHom (α := H) n).range.index := by
  rw [← e.map_range_nsmulAddMonoidHom n, AddSubgroup.index_map_equiv]

theorem card_ker_nsmulAddMonoidHom (e : G ≃+ H) (n : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := G) n).ker =
      Nat.card (nsmulAddMonoidHom (α := H) n).ker := by
  have hmap : ((nsmulAddMonoidHom (α := G) n).ker).map e.toAddMonoidHom =
      (nsmulAddMonoidHom (α := H) n).ker := by
    ext x
    rw [AddSubgroup.mem_map_equiv]
    simp only [AddMonoidHom.mem_ker]
    change (n • e.symm x = 0) ↔ n • x = 0
    rw [← map_nsmul e.symm, EmbeddingLike.map_eq_zero_iff]
  rw [← hmap]
  exact Nat.card_congr
    (AddSubgroup.equivMapOfInjective _ e.toAddMonoidHom e.injective).toEquiv

end AddEquiv

namespace AddSubgroup

open Module in

 
private theorem index_range_zero_nsmul (G : Type*) [AddCommGroup G] :
    (nsmulAddMonoidHom (α := G) 0).range.index =
      0 ^ finrank ℤ G * Nat.card (nsmulAddMonoidHom (α := G) 0).ker := by
  have h0 : nsmulAddMonoidHom (α := G) 0 = 0 := by ext; simp
  rw [h0, AddMonoidHom.range_zero, AddMonoidHom.ker_zero, AddSubgroup.index_bot,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv]
  rcases finite_or_infinite G with hG | hG
  · simp [Module.IsTorsion.finrank_eq_zero
    (isAddTorsion_iff_isTorsion_int.mp (isAddTorsion_of_finite (G := G)))]
  · simp [Nat.card_eq_zero_of_infinite]

open scoped DirectSum in

 

theorem index_range_nsmul_of_fg (G : Type*) [AddCommGroup G] [AddGroup.FG G] (n : ℕ) :
    (nsmulAddMonoidHom (α := G) n).range.index =
      n ^ finrank ℤ G * Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact index_range_zero_nsmul G
  obtain ⟨r, ι, fι, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have hne (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).pos.ne'⟩
  have hTfin : Finite (⨁ i, ZMod (p i ^ e i)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hidx : (nsmulAddMonoidHom (α := G) n).range.index
      = (nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).range.index :=
    AddEquiv.index_range_nsmulAddMonoidHom eqv n
  have hker : Nat.card (nsmulAddMonoidHom (α := G) n).ker
      = Nat.card (nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).ker :=
    eqv.card_ker_nsmulAddMonoidHom n
  have hrk : finrank ℤ G = r := by
    have h1 : Module.rank ℤ ((Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) = r := by
      set π := LinearMap.fst ℤ (Fin r →₀ ℤ) (⨁ i, ZMod (p i ^ e i))
      have h0 : Module.rank ℤ (LinearMap.ker π) = 0 := by
        rw [LinearMap.ker_fst, rank_range_of_injective _ LinearMap.inr_injective]
        exact Module.IsTorsion.rank_eq_zero
          (isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite)
      rw [← π.rank_range_add_rank_ker, LinearMap.range_eq_top.mpr Prod.fst_surjective, rank_top,
        rank_finsupp_self', Cardinal.mk_fin, h0, add_zero]
    rw [eqv.toIntLinearEquiv.finrank_eq]
    exact finrank_eq_of_rank_eq h1
  have hkerF : (nsmulAddMonoidHom (α := Fin r →₀ ℤ) n).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).mpr
      (AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree hn)
  
  have hprod : nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n =
      (nsmulAddMonoidHom (α := Fin r →₀ ℤ) n).prodMap
        (nsmulAddMonoidHom (α := ⨁ i, ZMod (p i ^ e i)) n) := by
    ext x <;> simp
  rw [hidx, hker, hrk, hprod, AddMonoidHom.range_prodMap, AddSubgroup.index_prod,
    AddSubgroup.index_range_nsmul, AddSubgroup.index_range,
    AddMonoidHom.ker_prodMap, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv,
    Nat.card_prod, hkerF]
  simp

end AddSubgroup

namespace Subgroup

 
theorem index_range_powMonoidHom_of_fg (G : Type*) [CommGroup G] [Group.FG G] (n : ℕ) :
    (powMonoidHom (α := G) n).range.index =
      n ^ finrank ℤ (Additive G) * Nat.card (powMonoidHom (α := G) n).ker := by
  have h : (powMonoidHom (α := G) n).toAdditive = nsmulAddMonoidHom n := by
    ext x
    simp
  have := AddSubgroup.index_range_nsmul_of_fg (Additive G) n
  rwa [← h, MonoidHom.coe_toAdditive_range, MonoidHom.coe_toAdditive_ker,
    index_toAddSubgroup] at this

 
@[simp]
theorem index_range_powMonoidHom_prod {A B : Type*} [CommGroup A] [CommGroup B] (n : ℕ) :
    (powMonoidHom n : A × B →* A × B).range.index =
      (powMonoidHom n : A →* A).range.index * (powMonoidHom n : B →* B).range.index := by
  have : (powMonoidHom n : A × B →* A × B) = (powMonoidHom n).prodMap (powMonoidHom n) := by
    ext x <;> simp
  rw [this, MonoidHom.range_prodMap, index_prod]

 
theorem card_ker_powMonoidHom_prod {A B : Type*} [CommGroup A] [CommGroup B] (n : ℕ) :
    Nat.card (powMonoidHom n : A × B →* A × B).ker =
      Nat.card (powMonoidHom n : A →* A).ker * Nat.card (powMonoidHom n : B →* B).ker := by
  have : (powMonoidHom n : A × B →* A × B) = (powMonoidHom n).prodMap (powMonoidHom n) := by
    ext x <;> simp
  rw [this, MonoidHom.ker_prodMap, Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod]

end Subgroup

end
