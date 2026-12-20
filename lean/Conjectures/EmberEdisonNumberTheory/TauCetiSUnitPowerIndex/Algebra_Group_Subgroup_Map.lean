import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Algebra/Group/Subgroup/Map.lean
-/

section

section

variable {G H : Type*} [Group G] [Group H]

 
theorem MonoidHom.center_le_ker (f : G →* H) (hf : Function.Surjective f)
    (hH : Subgroup.center H = ⊥) : Subgroup.center G ≤ f.ker :=
  (Subgroup.map_eq_bot_iff _).mp <| le_bot_iff.mp <| hH ▸ Subgroup.map_center_le_center hf

 
@[simp]
theorem Subgroup.subtype_comp_subgroupOfEquivOfLe {A B : Subgroup G} (h : A ≤ B) :
    A.subtype.comp (Subgroup.subgroupOfEquivOfLe h : A.subgroupOf B →* A) =
      B.subtype.comp (A.subgroupOf B).subtype :=
  MonoidHom.ext <| Subgroup.subgroupOfEquivOfLe_apply_coe h

 
theorem Subgroup.subgroupOf_smul_eq (U V : Subgroup G)
    (M : Type*) [SMul G M] (v : V.subgroupOf U) (w : V) (a : M)
    (h : ((v : U) : G) = (w : G)) : w • a = v • a := by
  
  change (w : G) • a = ((v : U) : G) • a
  exact congrArg (· • a) h.symm

 
theorem MonoidHom.closure_preimage_eq_of_injective (f : G →* H)
    (hf : Function.Injective f) {s : Set H} (hs : s ⊆ Set.range f) :
    Subgroup.closure (f ⁻¹' s) = (Subgroup.closure s).comap f := by
  rw [← Subgroup.comap_map_eq_self_of_injective hf (Subgroup.closure _),
    MonoidHom.map_closure, Set.image_preimage_eq_of_subset hs]

 

variable {K : Type*} [Group K]

 
def TauCeti.Subgroup.congrOfMapEq (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) : ↥A ≃* ↥B :=
  (e.subgroupMap A).trans (MulEquiv.subgroupCongr h)

@[simp]
theorem TauCeti.Subgroup.coe_congrOfMapEq_apply (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) (x : ↥A) : (TauCeti.Subgroup.congrOfMapEq e h x : H) = e (x : G) := by
  simp only [TauCeti.Subgroup.congrOfMapEq, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MulEquiv.coe_subgroupMap_apply]

@[simp]
theorem TauCeti.Subgroup.coe_congrOfMapEq_symm_apply (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) (y : ↥B) :
    ((TauCeti.Subgroup.congrOfMapEq e h).symm y : G) = e.symm (y : H) := by
  simp only [TauCeti.Subgroup.congrOfMapEq, MulEquiv.symm_trans_apply, MulEquiv.subgroupCongr_symm_apply,
    MulEquiv.subgroupMap_symm_apply]

@[simp]
theorem TauCeti.Subgroup.congrOfMapEq_refl {A : Subgroup G}
    (h : A.map (MulEquiv.refl G : G →* G) = A) :
    TauCeti.Subgroup.congrOfMapEq (MulEquiv.refl G) h = MulEquiv.refl ↥A :=
  MulEquiv.ext fun _ => Subtype.ext (by simp)

@[simp]
theorem TauCeti.Subgroup.congrOfMapEq_trans (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) (f : H ≃* K) {C : Subgroup K}
    (h' : B.map (f : H →* K) = C) :
    (TauCeti.Subgroup.congrOfMapEq e h).trans (TauCeti.Subgroup.congrOfMapEq f h') =
      TauCeti.Subgroup.congrOfMapEq (e.trans f)
        (by rw [MulEquiv.toMonoidHom_trans, ← Subgroup.map_map, h, h']) :=
  MulEquiv.ext fun _ => Subtype.ext (by simp)

 
@[simp]
theorem TauCeti.Subgroup.subtype_comp_congrOfMapEq (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) :
    B.subtype.comp (TauCeti.Subgroup.congrOfMapEq e h : A →* B) = (e : G →* H).comp A.subtype :=
  MonoidHom.ext <| TauCeti.Subgroup.coe_congrOfMapEq_apply e h

theorem TauCeti.Subgroup.congrOfMapEq_symm (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) :
    (TauCeti.Subgroup.congrOfMapEq e h).symm =
      TauCeti.Subgroup.congrOfMapEq e.symm ((Subgroup.map_symm_eq_iff_map_eq A).mpr h) :=
  MulEquiv.ext fun _ => Subtype.ext (by simp)

 
def MonoidHom.subgroupCongr {A A' : Subgroup G} {B B' : Subgroup H}
    (hA : A' = A) (hB : B' = B) (f : A →* B) : A' →* B' :=
  ((MulEquiv.subgroupCongr hB).symm.toMonoidHom).comp
    (f.comp (MulEquiv.subgroupCongr hA).toMonoidHom)

 
@[simp]
theorem MonoidHom.coe_subgroupCongr_apply {A A' : Subgroup G} {B B' : Subgroup H}
    (hA : A' = A) (hB : B' = B) (f : A →* B) (x : A') :
    (f.subgroupCongr hA hB x : H) = f ⟨x, hA ▸ x.2⟩ := by
  simp only [MonoidHom.subgroupCongr, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.subgroupCongr_symm_apply]
  exact congrArg (fun y ↦ (f y : H)) (Subtype.ext (MulEquiv.subgroupCongr_apply hA x))

 
@[simp]
theorem MonoidHom.subgroupCongr_id {A A' : Subgroup G} (hA : A' = A) :
    (MonoidHom.id A).subgroupCongr hA hA = MonoidHom.id A' :=
  MonoidHom.ext (MulEquiv.subgroupCongr hA).symm_apply_apply

 
theorem MonoidHom.subgroupCongr_comp {A A' : Subgroup G} {B B' : Subgroup H}
    {C C' : Subgroup K} (hA : A' = A) (hB : B' = B) (hC : C' = C) (f : A →* B) (g : B →* C) :
    (g.comp f).subgroupCongr hA hC = (g.subgroupCongr hB hC).comp (f.subgroupCongr hA hB) :=
  MonoidHom.ext fun _ ↦ Subtype.ext <| by simp

 
theorem MonoidHom.subgroupCongr_injective {A A' : Subgroup G} {B B' : Subgroup H}
    (hA : A' = A) (hB : B' = B) {f : A →* B} (hf : Function.Injective f) :
    Function.Injective (f.subgroupCongr hA hB) :=
  (MulEquiv.subgroupCongr hB).symm.injective.comp <| hf.comp (MulEquiv.subgroupCongr hA).injective

 

 
def MulEquiv.commutatorCongr (e : G ≃* H) : ↥(commutator G) ≃* ↥(commutator H) :=
  TauCeti.Subgroup.congrOfMapEq e <| map_commutator_of_surjective e.surjective

 
@[simp]
theorem MulEquiv.coe_commutatorCongr_apply (e : G ≃* H) (x : ↥(commutator G)) :
    (MulEquiv.commutatorCongr e x : H) = e (x : G) :=
  TauCeti.Subgroup.coe_congrOfMapEq_apply e _ x

 
@[simp]
theorem MulEquiv.coe_commutatorCongr_symm_apply (e : G ≃* H) (y : ↥(commutator H)) :
    ((MulEquiv.commutatorCongr e).symm y : G) = e.symm (y : H) :=
  TauCeti.Subgroup.coe_congrOfMapEq_symm_apply e _ y

 
@[simp]
theorem MulEquiv.commutatorCongr_refl :
    MulEquiv.commutatorCongr (MulEquiv.refl G) = MulEquiv.refl ↥(commutator G) :=
  TauCeti.Subgroup.congrOfMapEq_refl _

 
@[simp]
theorem MulEquiv.commutatorCongr_trans (e : G ≃* H) (f : H ≃* K) :
    (MulEquiv.commutatorCongr e).trans (MulEquiv.commutatorCongr f) =
      MulEquiv.commutatorCongr (e.trans f) :=
  TauCeti.Subgroup.congrOfMapEq_trans e _ f _

 
theorem MulEquiv.commutatorCongr_symm (e : G ≃* H) :
    (MulEquiv.commutatorCongr e).symm = MulEquiv.commutatorCongr e.symm :=
  TauCeti.Subgroup.congrOfMapEq_symm e _

 
theorem Subgroup.map_inf_comap {G N : Type*} [Group G] [Group N]
    (H : Subgroup G) (K : Subgroup N) (f : G →* N) :
    (H ⊓ K.comap f).map f = H.map f ⊓ K := by
  apply SetLike.coe_injective
  simp only [Subgroup.coe_map, Subgroup.coe_inf, Subgroup.coe_comap]
  exact Set.image_inter_preimage f H K

 
theorem Subgroup.normalCore_comap_of_forall_exists_mul_eq (f : G →* H) {B : Subgroup H}
    (hf : ∀ g, ∃ x, ∃ b ∈ Subgroup.normalizer (B : Set H), f x * b = g) :
    (B.comap f).normalCore = B.normalCore.comap f := by
  refine le_antisymm (fun x hx g ↦ ?_) fun x hx y ↦ by simpa using hx (f y)
  
  obtain ⟨y, b, hb, hyb⟩ := hf g⁻¹
  have hconj : g * f x * g⁻¹ = b⁻¹ * f (y⁻¹ * x * y⁻¹⁻¹) * b⁻¹⁻¹ := by
    rw [← inv_inv g, ← hyb]
    simp only [map_mul, map_inv]
    group
  rw [hconj]
  exact (Subgroup.mem_normalizer_iff.mp (inv_mem hb) _).mp (hx y⁻¹)

 
theorem Subgroup.mul_mul_injective_of_disjoint (U B : Subgroup G) {n : G}
    (h : Disjoint U (B.map (MulAut.conj n).toMonoidHom)) :
    Function.Injective (fun p : U × B => (p.1 : G) * n * p.2) := by
  
  
  convert (mul_left_injective n).comp ((Subgroup.mul_injective_of_disjoint h).comp
    (Function.injective_id.prodMap ((MulAut.conj n).subgroupMap B).injective)) using 1
  funext p
  simp [mul_assoc]

 
theorem Subgroup.map_map_conj (R : Subgroup G) (f : G →* H) (g : G) :
    (R.map (MulAut.conj g).toMonoidHom).map f = (R.map f).map (MulAut.conj (f g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  
  exact congrArg (Subgroup.map · R) (MonoidHom.ext fun x ↦ by simp)

 
theorem Subgroup.map_conj_map_conj (R : Subgroup G) (g h : G) :
    (R.map (MulAut.conj g).toMonoidHom).map (MulAut.conj h).toMonoidHom =
      R.map (MulAut.conj (h * g)).toMonoidHom := by
  simp only [Subgroup.map_map, MulEquiv.toMonoidHom_eq_coe,
    ← MulEquiv.toMonoidHom_trans, ← MulAut.mul_def, ← map_mul]

 
theorem Subgroup.le_map_conj_of_forall_coe_eq (V U : Subgroup G) (g : G) (κ : V → U)
    (hκ : ∀ v : V, (κ v : G) = g⁻¹ * v * g) : V ≤ U.map (MulAut.conj g).toMonoidHom :=
  fun v hv ↦ Subgroup.mem_map.2 ⟨κ ⟨v, hv⟩, (κ ⟨v, hv⟩).2, by simp [hκ, mul_assoc]⟩

 
@[simp]
theorem Subgroup.map_quotientGroupMap_map_mk' (R : Subgroup G) {N : Subgroup G}
    {M : Subgroup H} [N.Normal] [M.Normal] (f : G →* H) (h : N ≤ M.comap f) :
    (R.map (QuotientGroup.mk' N)).map (QuotientGroup.map N M f h) =
      (R.map f).map (QuotientGroup.mk' M) := by
  have hf : (QuotientGroup.map N M f h).comp (QuotientGroup.mk' N) =
      (QuotientGroup.mk' M).comp f :=
    MonoidHom.ext fun x ↦ QuotientGroup.map_mk' N M f h x
  rw [Subgroup.map_map, Subgroup.map_map, hf]

 
theorem QuotientGroup.map_mk'_eq_top {N : Subgroup G} [N.Normal] {K : Subgroup G} :
    K.map (QuotientGroup.mk' N) = ⊤ ↔ N ⊔ K = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [sup_comm, ← QuotientGroup.ker_mk' N, ← Subgroup.comap_map_eq, h, Subgroup.comap_top]
  · rw [← bot_sup_eq (K.map _), ← QuotientGroup.map_mk'_self N, ← Subgroup.map_sup, h,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]

 

 
def TauCeti.QuotientGroup.congrOfMapEq (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) : G ⧸ A ≃ H ⧸ B :=
  Quotient.congr e.toEquiv fun a b ↦ by
    simp [← h, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]

 
@[simp]
theorem TauCeti.QuotientGroup.congrOfMapEq_mk (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) (a : G) :
    TauCeti.QuotientGroup.congrOfMapEq e h (QuotientGroup.mk a) = QuotientGroup.mk (e a) := by rfl

 
noncomputable def TauCeti.QuotientGroup.congrComapOfSurjectiveMk (ψ : G →* H) (B : Subgroup H)
    (hψ : Function.Surjective fun g : G ↦ (ψ g : H ⧸ B)) : G ⧸ B.comap ψ ≃ H ⧸ B :=
  (Quotient.congrRight fun a b ↦ by
    simp only [QuotientGroup.leftRel_apply, Setoid.ker_def,
      QuotientGroup.eq, Subgroup.mem_comap, map_mul, map_inv]).trans
    (Setoid.quotientKerEquivOfSurjective (fun g : G ↦ (ψ g : H ⧸ B)) hψ)

 
@[simp]
theorem TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk (ψ : G →* H) (B : Subgroup H)
    (hψ : Function.Surjective fun g : G ↦ (ψ g : H ⧸ B)) (a : G) :
    TauCeti.QuotientGroup.congrComapOfSurjectiveMk ψ B hψ (QuotientGroup.mk a) =
      QuotientGroup.mk (ψ a) :=
  (rfl)

 
noncomputable def TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe (ψ : G →* H)
    (hsurj : Function.Surjective ψ) {A : Subgroup G} {B : Subgroup H}
    (hker : ψ.ker ≤ A) (hmap : A.map ψ = B) : G ⧸ A ≃ H ⧸ B :=
  (Subgroup.quotientEquivOfEq (hmap ▸ Subgroup.comap_map_eq_self hker).symm).trans
    (TauCeti.QuotientGroup.congrComapOfSurjectiveMk ψ B (QuotientGroup.mk_surjective.comp hsurj))

@[simp]
theorem TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe_mk (ψ : G →* H)
    (hsurj : Function.Surjective ψ) {A : Subgroup G} {B : Subgroup H}
    (hker : ψ.ker ≤ A) (hmap : A.map ψ = B) (a : G) :
    TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe ψ hsurj hker hmap (QuotientGroup.mk a) =
      QuotientGroup.mk (ψ a) := by
  
  
  
  
  
  rw [TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
    TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk]

end

namespace MonoidHom

variable {A B : Type*} [CommGroup A] [Group B]

 
theorem map_eq_of_map_le_of_map_le_map_pow (f : A →* B) (g : B →* A) {n : ℕ}
    (hgf : ∀ a, g (f a) = a ^ n) (hfg : ∀ b, f (g b) = b ^ n) {U : Subgroup A}
    {V : Subgroup B} (hUV : U.map f ≤ V) (hVU : V.map g ≤ U.map (powMonoidHom n))
    (hV : Function.Injective (fun x : V ↦ x ^ n)) : U.map f = V := by
  refine le_antisymm hUV fun b hb ↦ ?_
  
  obtain ⟨a, ha, hab⟩ := hVU ⟨b, hb, rfl⟩
  have hg : g (b * (f a)⁻¹) = 1 := by
    rw [map_mul, map_inv, hgf, ← hab, powMonoidHom_apply, mul_inv_cancel]
  have hd : (⟨b * (f a)⁻¹, mul_mem hb (inv_mem (hUV ⟨a, ha, rfl⟩))⟩ : V) = 1 :=
    hV (Subtype.ext (by simp only [Subgroup.coe_pow, OneMemClass.coe_one, one_pow,
      ← hfg, hg, map_one]))
  exact ⟨a, ha, (mul_inv_eq_one.mp (congrArg Subtype.val hd)).symm⟩

end MonoidHom
