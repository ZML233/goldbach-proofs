import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/GroupTheory/Finiteness.lean
-/

section

 

instance (priority := 100) AddSubgroup.fg_of_addCommGroup {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] (H : AddSubgroup G) : AddGroup.FG H :=
  (AddGroup.fg_iff_addSubgroup_fg H).mpr <| H.toIntSubmodule_toAddSubgroup ▸
    (Submodule.fg_iff_addSubgroup_fg _).mp (IsNoetherian.noetherian (R := ℤ) H.toIntSubmodule)

 

instance (priority := 100) Subgroup.fg_of_commGroup {G : Type*} [CommGroup G] [Group.FG G]
    (H : Subgroup G) : Group.FG H :=
  
  (Group.fg_iff_subgroup_fg H).mpr <| (Subgroup.fg_iff_add_fg H).mpr <|
    (AddGroup.fg_iff_addSubgroup_fg (Subgroup.toAddSubgroup H)).mp inferInstance

 

theorem Subgroup.fg_of_fg_map_of_fg_inf_ker {G H : Type*} [Group G] [Group H] (φ : G →* H)
    {K : Subgroup G} (h₁ : (K.map φ).FG) (h₂ : (K ⊓ φ.ker).FG) : K.FG := by
  obtain ⟨T, hT, hTfin⟩ := (Subgroup.fg_iff _).mp h₁
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff _).mp h₂
  
  have hTmem : ∀ t ∈ T, ∃ g, g ∈ K ∧ φ g = t := fun t ht ↦
    Subgroup.mem_map.mp (by rw [← hT]; exact Subgroup.subset_closure ht)
  choose! σ hσK hσ using hTmem
  have hSle : S ⊆ (K ⊓ φ.ker : Subgroup G) := by rw [← hS]; exact Subgroup.subset_closure
  refine (Subgroup.fg_iff _).mpr ⟨σ '' T ∪ S, ?_, (hTfin.image σ).union hSfin⟩
  set N := Subgroup.closure (σ '' T ∪ S) with hN
  
  have hle : N ≤ K := by
    rw [hN, Subgroup.closure_le]
    rintro g (⟨t, ht, rfl⟩ | hg)
    exacts [hσK t ht, (hSle hg).1]
  refine le_antisymm hle fun x hx ↦ ?_
  
  have hTle : T ⊆ (N.map φ : Set H) := fun t ht ↦
    ⟨σ t, Subgroup.subset_closure (Set.mem_union_left _ ⟨t, ht, rfl⟩), hσ t ht⟩
  have hxT : φ x ∈ Subgroup.closure T := by rw [hT]; exact ⟨x, hx, rfl⟩
  obtain ⟨n, hnN, hn⟩ := (Subgroup.closure_le _).mpr hTle hxT
  
  have hker : n⁻¹ * x ∈ K ⊓ φ.ker :=
    ⟨K.mul_mem (K.inv_mem (hle hnN)) hx, by simp [hn]⟩
  rw [← hS] at hker
  have := (Subgroup.closure_le N).mpr
    (fun s hs ↦ Subgroup.subset_closure (Set.mem_union_right _ hs)) hker
  simpa using N.mul_mem hnN this

 
theorem Group.fg_of_fg_ker_of_fg_range {G H : Type*} [Group G] [Group H] (φ : G →* H)
    [Group.FG φ.ker] [Group.FG φ.range] : Group.FG G := by
  have h₁ : ((⊤ : Subgroup G).map φ).FG := by
    rw [← MonoidHom.range_eq_map]
    exact (Group.fg_iff_subgroup_fg _).mp ‹Group.FG φ.range›
  have h₂ : ((⊤ : Subgroup G) ⊓ φ.ker).FG := by
    rw [top_inf_eq]
    exact (Group.fg_iff_subgroup_fg _).mp ‹Group.FG φ.ker›
  
  exact Group.fg_def.mpr (Subgroup.fg_of_fg_map_of_fg_inf_ker φ h₁ h₂)

 
theorem Group.fg_iff_exists_fin_generating_family {G : Type*} [Group G] :
    Group.FG G ↔ ∃ (n : ℕ) (S : Fin n → G), Subgroup.closure (Set.range S) = ⊤ := by
  refine ⟨fun h => ?_, fun ⟨n, S, hS⟩ => Group.fg_iff.2 ⟨_, hS, Set.finite_range S⟩⟩
  obtain ⟨n, s, rfl, hs⟩ := Group.fg_iff'.1 h
  exact ⟨_, Subtype.val ∘ s.equivFin.symm, by simpa using hs⟩

 
instance IsMulFG.ulift {M : Type*} [Mul M] [IsMulFG M] : IsMulFG (ULift M) :=
  (isMulFG_congr MulEquiv.ulift).mpr ‹_›

 
instance IsMulFG.finite_monoidHom {M N : Type*} [MulOneClass M] [IsMulFG M] [MulOneClass N]
    [Finite N] : Finite (M →* N) := by
  obtain ⟨S, hSfin, hS⟩ := Monoid.exists_finite_of_isMulFG M
  have := hSfin.to_subtype
  refine Finite.of_injective (fun f : M →* N => fun s : S => f s) fun f g hfg => ?_
  exact MonoidHom.eq_of_eqOn_denseM hS fun s hs => congr_fun hfg ⟨s, hs⟩

namespace TauCeti

 
theorem CommGroup.finite_torsion_of_fg (G : Type*) [CommGroup G] [Group.FG G] :
    Finite (CommGroup.torsion G) :=
  CommGroup.finite_of_fg_isMulTorsion _ fun P ↦
    (CommGroup.torsion G).subtype_injective.isOfFinOrder_iff.mp P.property

 
theorem CommGroup.exists_finiteIndex_isMulTorsionFree (G : Type*) [CommGroup G] [Group.FG G] :
    ∃ K : Subgroup G, K.FiniteIndex ∧ IsMulTorsionFree K := by
  have := CommGroup.finite_torsion_of_fg G
  let n := Nat.card (CommGroup.torsion G)
  refine ⟨(powMonoidHom n).range, Subgroup.finiteIndex_range_powMonoidHom_of_fg G Nat.card_pos.ne',
    .of_not_isOfFinOrder ?_⟩
  intro x hx hfin
  obtain ⟨g, hg⟩ := x.2
  
  have hgn : IsOfFinOrder (g ^ n) := by
    simpa [← hg] using Submonoid.isOfFinOrder_coe.2 hfin
  have hg' : g ∈ CommGroup.torsion G :=
    (isOfFinOrder_pow.1 hgn).resolve_right Nat.card_pos.ne'
  refine hx (Subtype.ext ?_)
  rw [← hg]
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨g, hg'⟩ : CommGroup.torsion G)))

end TauCeti

end
