import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.Index
import Conjectures.EmberEdisonNumberTheory.TauCetiSUnitPowerIndex.Algebra_Group_Subgroup_Map
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Group

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/GroupTheory/Index/Basic.lean
-/

section

namespace Subgroup

universe u

 
theorem exists_mul_out_eq {G : Type u} [Group G] (S : Subgroup G) (x : G) :
    ∃ s ∈ S, s * (Quotient.mk (QuotientGroup.rightRel S) x).out = x :=
  ⟨_, QuotientGroup.rightRel_apply.1
    (Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel S) x))), by group⟩

 
def compositeTransversal (G : Type u) [Group G] (U V : Subgroup G) (hVU : V ≤ U)
    (t : G ⧸ U → G)
    (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
    (s : U ⧸ V.subgroupOf U → U) (q : G ⧸ V) : G :=
  t ((Subgroup.quotientEquivProdOfLE' hVU t ht q).1) *
    s ((Subgroup.quotientEquivProdOfLE' hVU t ht q).2)

 
@[simp]
theorem compositeTransversal_apply (G : Type u) [Group G] (U V : Subgroup G) (hVU : V ≤ U)
    (t : G ⧸ U → G)
    (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
    (s : U ⧸ V.subgroupOf U → U) (q : G ⧸ V) :
    compositeTransversal G U V hVU t ht s q =
      t ((Subgroup.quotientEquivProdOfLE' hVU t ht q).1) *
        s ((Subgroup.quotientEquivProdOfLE' hVU t ht q).2) := by
  rw [compositeTransversal]

 
theorem compositeTransversal_spec (G : Type u) [Group G] (U V : Subgroup G) (hVU : V ≤ U)
    (t : G ⧸ U → G)
    (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
    (s : U ⧸ V.subgroupOf U → U)
    (hs : ∀ v : U ⧸ V.subgroupOf U,
      (QuotientGroup.mk (s v) : U ⧸ V.subgroupOf U) = v)
    (q : G ⧸ V) :
    (QuotientGroup.mk (compositeTransversal G U V hVU t ht s q) : G ⧸ V) = q := by
  let e := Subgroup.quotientEquivProdOfLE' hVU t ht
  let hmap : ∀ a b : U, QuotientGroup.leftRel (V.subgroupOf U) a b →
      QuotientGroup.leftRel V (t (e q).1 * (a : G)) (t (e q).1 * (b : G)) := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    
    change ((a : G)⁻¹ * (b : G)) ∈ V at hab
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hab
  calc
    QuotientGroup.mk (compositeTransversal G U V hVU t ht s q) = e.symm (e q) := by
      
      change QuotientGroup.mk (t (e q).1 * s (e q).2) =
        Quotient.map' (fun b : U => t (e q).1 * b) hmap (e q).2
      calc
        _ = Quotient.map' (fun b : U => t (e q).1 * b) hmap
            (QuotientGroup.mk (s (e q).2)) := rfl
        _ = _ := congrArg _ (hs (e q).2)
    _ = q := e.symm_apply_apply q

section

noncomputable local instance finiteIndexQuotientFintype {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex] : Fintype (G ⧸ H) :=
  Subgroup.fintypeQuotientOfFiniteIndex

 
theorem sum_compositeTransversal {G M : Type*} [Group G] [AddCommMonoid M]
    [DistribMulAction G M] (U V : Subgroup G) (hVU : V ≤ U) [U.FiniteIndex] [V.FiniteIndex]
    (t : G ⧸ U → G)
    (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
    (s : U ⧸ V.subgroupOf U → U) (m : M) :
    ∑ q : G ⧸ V, Subgroup.compositeTransversal G U V (hVU := hVU) t ht s q • m =
      ∑ a : G ⧸ U, t a • ∑ b : U ⧸ V.subgroupOf U, (s b : U) • m := by
  let e := Subgroup.quotientEquivProdOfLE' hVU t ht
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Subgroup.compositeTransversal_apply, e, e.apply_symm_apply, mul_smul,
    Subgroup.smul_def]

end

end Subgroup

namespace MonoidHom

universe u v w

variable {A : Type u} {B : Type v} {C : Type w} [Group A] [Group B] [Group C]

 
theorem mk_mul_out_bijective (φ₁ : A →* B) (φ₂ : B →* C) (hker : φ₂.ker ≤ φ₁.range) :
    Function.Bijective fun x : Quotient (QuotientGroup.rightRel φ₂.range) ×
        Quotient (QuotientGroup.rightRel φ₁.range) =>
      Quotient.mk (QuotientGroup.rightRel (φ₂.comp φ₁).range) (φ₂ x.2.out * x.1.out) := by
  constructor
  · rintro ⟨p, q⟩ ⟨p', q'⟩ h
    obtain ⟨a, ha⟩ := QuotientGroup.rightRel_apply.1 (Quotient.exact h)
    have hp : p = p' := by
      rw [← Quotient.out_eq p, ← Quotient.out_eq p']
      refine Quotient.sound (QuotientGroup.rightRel_apply.2 ⟨q'.out⁻¹ * φ₁ a * q.out, ?_⟩)
      simp only [map_mul, map_inv]
      rw [← MonoidHom.comp_apply φ₂ φ₁, ha]
      group
    subst hp
    have hq : q = q' := by
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
      rw [show q'.out * q.out⁻¹ = φ₁ a * ((φ₁ a)⁻¹ * q'.out * q.out⁻¹) by group]
      refine φ₁.range.mul_mem ⟨a, rfl⟩ (hker ?_)
      rw [MonoidHom.mem_ker]
      simp only [map_mul, map_inv]
      rw [← MonoidHom.comp_apply φ₂ φ₁, ha]
      group
    rw [hq]
  · intro t
    induction t using Quotient.inductionOn with | h x =>
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Subgroup.exists_mul_out_eq φ₂.range x
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Subgroup.exists_mul_out_eq φ₁.range b
    refine ⟨(Quotient.mk _ x, Quotient.mk _ b), Quotient.sound
      (QuotientGroup.rightRel_apply.2 ⟨a, ?_⟩)⟩
    rw [eq_mul_inv_iff_mul_eq]
    conv_rhs => rw [← hb]
    conv_rhs => rw [← ha]
    simp only [MonoidHom.coe_comp, Function.comp_apply, map_mul, mul_assoc]

 
abbrev rangeCompHom (φ₁ : A →* B) (φ₂ : B →* C) : φ₁.range →* (φ₂.comp φ₁).range :=
  (φ₂.comp φ₁.range.subtype).codRestrict _ fun ⟨_, a, ha⟩ => ⟨a, by simp [← ha]⟩

 
theorem finiteIndex_range_comp (φ₁ : A →* B) (φ₂ : B →* C) [φ₁.range.FiniteIndex]
    [φ₂.range.FiniteIndex] : (φ₂.comp φ₁).range.FiniteIndex := by
  refine ⟨?_⟩
  rw [MonoidHom.range_comp, Subgroup.index_map]
  have hle : φ₁.range ≤ φ₁.range ⊔ φ₂.ker := le_sup_left
  exact Nat.mul_ne_zero
    (Subgroup.finiteIndex_of_le hle).index_ne_zero
    Subgroup.FiniteIndex.index_ne_zero

end MonoidHom

namespace Subgroup

 
instance instCountableQuotient {G : Type*} [Group G] [Countable G] (H : Subgroup G) :
    Countable (G ⧸ H) :=
  
  
  inferInstanceAs (Countable (Quotient (QuotientGroup.leftRel H)))

 
theorem finiteIndex_of_finiteIndex_subgroupOf {G : Type*} [Group G] (H K : Subgroup G)
    [K.FiniteIndex] [(H.subgroupOf K).FiniteIndex] : H.FiniteIndex :=
  isFiniteRelIndex_top_iff.mp <|
    ((isFiniteRelIndex_iff_finiteIndex (H := H) (K := K)).mpr inferInstance).trans
      (isFiniteRelIndex_top_iff.mpr inferInstance)

 
theorem finiteIndex_inf_comap {G N : Type*} [Group G] [Group N] (H : Subgroup G)
    [H.FiniteIndex] (K : Subgroup N) (f : G →* N) [K.IsFiniteRelIndex (H.map f)] :
    (H ⊓ K.comap f).FiniteIndex := by
  refine ⟨?_⟩
  rw [← relIndex_mul_index (inf_le_left : H ⊓ K.comap f ≤ H), inf_comm, inf_relIndex_right,
    relIndex_comap]
  exact mul_ne_zero IsFiniteRelIndex.relIndex_ne_zero FiniteIndex.index_ne_zero

 
theorem infinite_of_finiteIndex {G : Type*} [Group G] [Infinite G] (H : Subgroup G)
    [H.FiniteIndex] : Infinite H := by
  by_contra h
  have := (finite_iff_finite_and_finiteIndex H).mpr ⟨not_infinite_iff_finite.mp h, ‹_›⟩
  exact not_finite G

 
theorem finiteIndex_of_index_coprime {G : Type*} [Group G] (H : Subgroup G) {p : ℕ} (hp : p ≠ 1)
    (hcop : H.index.Coprime p) : H.FiniteIndex :=
  ⟨fun h => hp ((Nat.coprime_zero_left p).1 (h ▸ hcop))⟩

 
theorem finiteIndex_of_map_eq {G N : Type*} [Group G] [Group N] (H : Subgroup G) [H.FiniteIndex]
    (f : G →* N) (hf : Function.Surjective f) {K : Subgroup N} (h : H.map f = K) :
    K.FiniteIndex :=
  ⟨h ▸ ne_zero_of_dvd_ne_zero FiniteIndex.index_ne_zero (H.index_map_dvd hf)⟩

 
instance finiteIndex_map_mk' {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex]
    (N : Subgroup G) [N.Normal] : (H.map (QuotientGroup.mk' N)).FiniteIndex :=
  .map_of_surjective _ (QuotientGroup.mk'_surjective N)

 
def withCenter {G : Type*} [Group G] (Γ : Subgroup G) : Subgroup G :=
  Γ ⊔ Subgroup.center G

 
theorem withCenter_def {G : Type*} [Group G] (Γ : Subgroup G) :
    Γ.withCenter = Γ ⊔ Subgroup.center G := (rfl)

 
lemma le_withCenter {G : Type*} [Group G] (Γ : Subgroup G) : Γ ≤ Γ.withCenter :=
  le_sup_left

 
lemma center_le_withCenter {G : Type*} [Group G] (Γ : Subgroup G) :
    Subgroup.center G ≤ Γ.withCenter :=
  le_sup_right

 
@[simp]
theorem withCenter_le_iff {G : Type*} [Group G] {Γ H : Subgroup G} :
    Γ.withCenter ≤ H ↔ Γ ≤ H ∧ Subgroup.center G ≤ H :=
  sup_le_iff

 

theorem mem_withCenter_iff {G : Type*} [Group G] {Γ : Subgroup G} {g : G} :
    g ∈ Γ.withCenter ↔ ∃ γ ∈ Γ, ∃ c ∈ Subgroup.center G, γ * c = g :=
  Subgroup.mem_sup_of_normal_right

 
@[simp]
theorem withCenter_eq_self_iff {G : Type*} [Group G] {Γ : Subgroup G} :
    Γ.withCenter = Γ ↔ Subgroup.center G ≤ Γ :=
  sup_eq_left

instance instFiniteIndexWithCenter {G : Type*} [Group G] (Γ : Subgroup G)
    [Γ.FiniteIndex] : Γ.withCenter.FiniteIndex :=
  Subgroup.finiteIndex_of_le Γ.le_withCenter

variable {G : Type*} [Group G] {Γ : Subgroup G} {a : G}

 
theorem relIndex_sup_of_le_normalizer {H N : Subgroup G} (hH : H ≤ normalizer N) :
    H.relIndex (H ⊔ N) = H.relIndex N := by
  
  have hle : N ≤ H ⊔ N := le_sup_right
  have key (x y : N) : QuotientGroup.leftRel (H.subgroupOf N) x y ↔
      QuotientGroup.leftRel (H.subgroupOf (H ⊔ N)) (inclusion hle x) (inclusion hle y) := by
    simp [QuotientGroup.leftRel_apply, mem_subgroupOf]
  refine (Nat.card_congr (Equiv.ofBijective
    (Quotient.map' (inclusion hle) fun x y ↦ (key x y).1) ⟨?_, ?_⟩)).symm
  · refine Quotient.ind' fun x ↦ Quotient.ind' fun y h ↦ ?_
    exact Quotient.sound' ((key x y).2 (Quotient.exact' h))
  · 
    rintro ⟨g, hg⟩
    rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right H N hH] at hg
    obtain ⟨h, hh, n, hn, rfl⟩ := hg
    refine ⟨Quotient.mk'' ⟨h * n * h⁻¹, (mem_normalizer_iff.1 (hH hh) n).1 hn⟩,
      Quotient.sound' ?_⟩
    rw [QuotientGroup.leftRel_apply, mem_subgroupOf]
    simpa [mul_assoc] using hh

 
theorem relIndex_sup_eq_two (N : Subgroup G) (hnorm : Γ ≤ Subgroup.normalizer N) (ha : a ∈ N)
    (haΓ : a ∉ Γ) (hN : ∀ c ∈ N, c = 1 ∨ c = a) : Γ.relIndex (Γ ⊔ N) = 2 := by
  have ha2 : a * a = 1 := by
    rcases hN _ (N.mul_mem ha ha) with h | h
    · exact h
    · exact absurd (mul_eq_left.mp h ▸ Γ.one_mem) haΓ
  refine Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
    ⟨a, Subgroup.mem_sup_right ha, haΓ, fun b hb ↦ ?_⟩
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right Γ N hnorm] at hb
  obtain ⟨g, hg, c, hc, rfl⟩ := hb
  rcases hN c hc with rfl | rfl
  · exact Or.inr (by simpa using hg)
  · exact Or.inl (by simpa [mul_assoc, ha2] using hg)

 
theorem index_eq_two_mul_index_sup (N : Subgroup G) (hnorm : Γ ≤ Subgroup.normalizer N)
    (ha : a ∈ N) (haΓ : a ∉ Γ) (hN : ∀ c ∈ N, c = 1 ∨ c = a) :
    Γ.index = 2 * (Γ ⊔ N).index := by
  rw [← Subgroup.relIndex_mul_index (le_sup_left : Γ ≤ Γ ⊔ N),
    relIndex_sup_eq_two N hnorm ha haΓ hN]

 
theorem relIndex_withCenter_eq_two (ha : a ∈ Subgroup.center G) (haΓ : a ∉ Γ)
    (hcenter : ∀ c ∈ Subgroup.center G, c = 1 ∨ c = a) : Γ.relIndex Γ.withCenter = 2 :=
  Subgroup.withCenter_def Γ ▸
    relIndex_sup_eq_two _ Subgroup.le_normalizer_of_normal ha haΓ hcenter

 
theorem index_eq_two_mul_index_withCenter (ha : a ∈ Subgroup.center G) (haΓ : a ∉ Γ)
    (hcenter : ∀ c ∈ Subgroup.center G, c = 1 ∨ c = a) : Γ.index = 2 * Γ.withCenter.index :=
  Subgroup.withCenter_def Γ ▸
    index_eq_two_mul_index_sup _ Subgroup.le_normalizer_of_normal ha haΓ hcenter

end Subgroup

namespace TauCeti

 
theorem index_eq_of_natCard_eq_mul {G : Type*} [Group G] {H : Subgroup G} {c d : ℕ}
    (hpos : 0 < c) (hH : Nat.card H = c) (hG : Nat.card G = c * d) : H.index = d := by
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  calc c * H.index = Nat.card H * H.index := by rw [hH]
    _ = Nat.card G := Subgroup.card_mul_index H
    _ = c * d := hG

 
theorem isUnit_natCard_subgroup {k : Type*} {G : Type*} [Semiring k] [Group G]
    (S : Subgroup G) (hG : IsUnit (Nat.card G : k)) : IsUnit (Nat.card S : k) := by
  have h : IsUnit ((Nat.card S : k) * (S.index : k)) := by
    rwa [← Nat.cast_mul, S.card_mul_index]
  exact ((Nat.cast_commute _ _).isUnit_mul_iff.mp h).1

end TauCeti
