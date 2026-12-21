import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintSourceStretch

/-! # Elementary maps of stretched term quotients -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {ω B α β T : M.Domain}

/-- Keep base constants and standard labels while moving ordinal generators. -/
noncomputable def bl_rename_m (h : (fun γ : M.Domain => {x // M.mem x γ}) α → (fun γ : M.Domain => {x // M.mem x γ}) β) (t : (fun γ : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B γ T) α) : (fun γ : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B γ T) β :=
  t.subst (fun a => .gen (Sum.map id h a))

private theoremₛ bl_rename_support_l (h : (fun γ : M.Domain => {x // M.mem x γ}) α → (fun γ : M.Domain => {x // M.mem x γ}) β)
    (t : (fun γ : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B γ T) α) (a : (fun γ : M.Domain => {x // M.mem x γ}) α) (ha : a ∈ t.ord_support) : h a ∈ (bl_rename_m Z h t).ord_support := by
  induction t with
  | gen g =>
    cases g with
    | inl b => simp [Wt_term_m.ord_support] at ha
    | inr b =>
      change h a ∈ [h b]
      exact List.mem_singleton.mpr (congrArg h (List.mem_singleton.mp ha))
  | app l n ts ih =>
    simp only [Wt_term_m.ord_support, List.mem_flatten, List.mem_ofFn] at ha
    obtain_dep ⟨_, ⟨i,rfl⟩, hi⟩ := ha
    change h a ∈ (List.ofFn fun j => (bl_rename_m Z h (ts j)).ord_support).flatten
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩, ih i hi⟩

section Source
variable {c X R C S D K H θ E κ J Δ Cf Q S₀ P Tf A Ff : M.Domain}
  (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K) (BX : M.MemberSubset B X)

private theoremₛ bl_value_rename_l (hw : M.IsOmega ω) (h : (fun γ : M.Domain => {x // M.mem x γ}) α → (fun γ : M.Domain => {x // M.mem x γ}) β)
    (q : (fun γ : M.Domain => {x // M.mem x γ}) β → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain) (t : (fun γ : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B γ T) α) :
    bl_value_l Z src weak BX hw (q ∘ h) t =
      bl_value_l Z src weak BX hw q (bl_rename_m Z h t) := by
  let read := Subtype.val ∘ bl_seed_value_l Z src BX q
  have seed : read ∘ Sum.map id h = Subtype.val ∘ bl_seed_value_l Z src BX (q ∘ h) := by
    funext a
    cases a <;> rfl
  have ev := (st_eval_rename_l (kp_pair_l (ZF.modelsKP Z)) Z.1 weak.graph.1 (Sum.map id h) read t
    (bl_value_l Z src weak BX hw q (bl_rename_m Z h t)).val).mp
      (bl_value_spec_l Z src weak BX hw q (bl_rename_m Z h t))
  rw [seed] at ev
  exact Subtype.ext
    (wt_eval_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 weak.graph.1 _ _ (bl_value_spec_l Z src weak BX hw (q ∘ h) t) ev)

include tr weak BX in
/-- Every increasing map on ordinal names gives an injective elementary map
of the corresponding generated quotients. -/
theoremₛ bl_stretch_elementary_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (ob : M.IsOrdinal β) (ord : M.IsOrdinal κ) (κX : M.MemberSubset κ X)
    (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (witness : Bl_witness_d ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1))) (baseA : (fun γ : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B γ T) α) (baseB : (fun γ : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B γ T) β)
    (qA : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ)) (qB : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B β T Δ))
    (h : (fun γ : M.Domain => {x // M.mem x γ}) α → (fun γ : M.Domain => {x // M.mem x γ}) β) (grows : ∀ a b, M.mem a.val b.val → M.mem (h a).val (h b).val) :
    ∃ j : qA.model.Domain → qB.model.Domain, Function.Injective j ∧ Pe_d j ∧
      ∀ t, j (qA.term t) = qB.term (bl_rename_m Z h t) := by
  let FA := bl_finite_source_l Z src tr weak BX HX hw oa ord κX cap ind family bp cover en inc witness baseA
  let FB := bl_finite_source_l Z src tr weak BX HX hw ob ord κX cap ind family bp cover en inc witness baseB
  refine qA.elementary_map_l FA FB qB (bl_rename_m Z h) ?_
  intro L
  obtain ⟨q, hq⟩ := FB.place (L.map (bl_rename_m Z h))
  have placed : Bl_finite_place_d Z Subtype.val H (L.map (bl_rename_m Z h)) q := hq
  have support (a : (fun γ : M.Domain => {x // M.mem x γ}) α) (ha : a ∈ bl_support_l Z L) :
      h a ∈ bl_support_l Z (L.map (bl_rename_m Z h)) := by
    obtain_dep ⟨t, ht, inTerm⟩ := (bl_support_iff_l Z).mp ha
    exact (bl_support_iff_l Z).mpr ⟨bl_rename_m Z h t, List.mem_map.mpr ⟨t,ht,rfl⟩,
      bl_rename_support_l Z h t a inTerm⟩
  have pull : Bl_finite_place_d Z Subtype.val H L (q ∘ h) :=
    ⟨fun a ha => placed.1 (h a) (support a ha),
      fun a b ha hb ab => placed.2 (h a) (h b) (support a ha) (support b hb) (grows a b ab)⟩
  exact ⟨q ∘ h, q, pull, hq, fun t _ => bl_value_rename_l Z src weak BX hw h q t⟩

end Source
end YesMetaZFC.SetTheory.Internal
