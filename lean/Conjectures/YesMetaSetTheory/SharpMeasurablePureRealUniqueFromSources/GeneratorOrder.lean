import Conjectures.YesMetaSetTheory.SharpMeasurableSourceAtCardinal.PureFormulaMeasurableHeight

/-! # 同一有限赋值中的生成元序数性与上界 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u v w
variable {M : Structure.{u}} (Z : M.Models ZF)

section Transfer
variable {Γ : Type v} {A : Bool → Γ → Γ → Prop} {Place : Type w}
  {c X R U : M.Domain} (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
variable (F : Bl_finite_eval_m A ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) Place) (qM : Bl_model_m A)
  {nu : Nonempty {x // M.mem x U}} (j : qM.model.Domain → (rt_model_l U nu).Domain)
  (mem : ∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y))

include mem in
/-- 任一有效有限赋值读取同一个坍塌的实际成员边。 -/
theoremₛ sharp_em_term_mem_iff_l {p : Place} (s t : Γ) (hp : F.valid [s, t] p) :
    M.mem (j (qM.term s)).val (j (qM.term t)).val ↔
      M.mem (F.value p s).val (F.value p t).val :=
  (mem _ _).symm.trans ((qM.mem_iff s t).trans
    ((F.mem_iff s t hp).trans (smem_member_l (kp_pair_l (ZF.modelsKP Z)) src.1 src.2 _ _)))

include mem in
/-- 同一项在任一有效有限赋值下为序数，当且仅当它的坍塌值为序数。 -/
theoremₛ sharp_em_term_ordinal_iff_l (trX : M.TransitiveSet X) (trU : M.TransitiveSet U)
    (onto : Function.Surjective j) {p : Place} (t : Γ)
    (hp : F.valid (List.ofFn (fun _ : Fin 1 => t)) p) :
    M.IsOrdinal (j (qM.term t)).val ↔ M.IsOrdinal (F.value p t).val := by
  let φ : Formula 1 1 := Formula.isOrdinal .newest
  have closed : φ.FreeClosed := Formula.isOrdinal_freeClosed _ rfl
  let ρ : Env qM.model 1 := ⟨fun _ => qM.term t, fun _ => qM.term F.base⟩
  let τ : Env ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) 1 := ⟨fun _ => F.value p t, fun _ => F.default⟩
  let nx : Nonempty {x // M.mem x X} := ⟨F.default⟩
  let η : Env (rt_model_l X nx) 1 := ⟨τ.bound, τ.free⟩
  have truth : (Definitional.Semantics.satisfies Semantics.interpretation) ρ (source_core_l φ) ↔ (Definitional.Semantics.satisfies Semantics.interpretation) τ (source_core_l φ) :=
    qM.truth_l F (source_core_l φ) (source_core_closed_l φ closed) (fun _ => t) hp
  have read : Formula.satisfies (image_env_l j ρ) φ ↔ Formula.satisfies η φ :=
    (formula_image_l j onto mem φ ρ).symm.trans ((source_core_sat_l φ ρ).symm.trans
      (truth.trans ((source_core_sat_l φ τ).trans (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) src nx φ η).symm)))
  have left : Formula.satisfies (image_env_l j ρ) φ ↔ M.IsOrdinal (j (qM.term t)).val :=
    (Formula.satisfies_isOrdinal_iff (image_env_l j ρ) .newest).trans
      (rt_ordinal_iff_l trU nu (ZF.modelsKP Z) (j (qM.term t)))
  have right : Formula.satisfies η φ ↔ M.IsOrdinal (F.value p t).val :=
    (Formula.satisfies_isOrdinal_iff η .newest).trans (rt_ordinal_iff_l trX nx (ZF.modelsKP Z) (F.value p t))
  exact left.symm.trans (read.trans right)

end Transfer

section Measured
variable {ω B α T c X R C S D K H θ E κ J Δ Cf Q S₀ P Tf A Ff U : M.Domain}
  (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (trX : M.TransitiveSet X)
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K) (BX : M.MemberSubset B X) (HX : M.MemberSubset H X)
  (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ord : M.IsOrdinal κ)
  (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
  (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
  (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
  (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ)
  (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
  (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
variable (witness : Bl_witness_d ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1))) (seed : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))
  (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))
  {nu : Nonempty {x // M.mem x U}} (j : qM.model.Domain → (rt_model_l U nu).Domain)
  (mem : ∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y))

include src trX weak BX HX hw oa ord κX cap ind family bp cover en inc witness seed mem in
/-- 严格顺序由同一蓝图的有效两点赋值读取。 -/
theoremₛ sharp_em_generators_increasing_l (trU : M.TransitiveSet U) (onto : Function.Surjective j) :
    (∀ i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α, M.IsOrdinal ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i))) ∧
      ∀ i k : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α, M.mem i.val k.val → M.mem ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i)) ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) k)) := by
  let F := bl_finite_source_l Z src trX weak BX HX hw oa ord κX cap ind family bp cover en inc witness seed
  constructor
  · intro i
    let ts : Fin 1 → (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) := fun _ => (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i
    obtain ⟨p, hp⟩ := F.place (List.ofFn ts)
    have supported : i ∈ bl_support_l Z (List.ofFn ts) :=
      (bl_support_iff_l Z).mpr ⟨(fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i, List.mem_ofFn.mpr ⟨0, rfl⟩, by simp [Wt_term_m.ord_support]⟩
    have hp' : Bl_finite_place_d Z Subtype.val H (List.ofFn ts) p := hp
    exact (sharp_em_term_ordinal_iff_l Z src F qM j mem trX trU onto ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i) hp).mpr (by
      change M.IsOrdinal (bl_value_l Z src weak BX hw p ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i)).val
      simpa only [bl_value_gen_l] using ord.mem (cap _ (hp'.1 i supported)))
  · intro i k ik
    obtain ⟨p, hp⟩ := F.place [(fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i, (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) k]
    have iSupport : i ∈ bl_support_l Z [(fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i, (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) k] :=
      (bl_support_iff_l Z).mpr ⟨(fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i, by simp, by simp [Wt_term_m.ord_support]⟩
    have kSupport : k ∈ bl_support_l Z [(fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i, (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) k] :=
      (bl_support_iff_l Z).mpr ⟨(fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) k, by simp, by simp [Wt_term_m.ord_support]⟩
    have hp' : Bl_finite_place_d Z Subtype.val H [(fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i, (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) k] p := hp
    exact (sharp_em_term_mem_iff_l Z src F qM j mem ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) k) hp).mpr (by
      change M.mem (bl_value_l Z src weak BX hw p ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i)).val (bl_value_l Z src weak BX hw p ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) k)).val
      simpa only [bl_value_gen_l] using hp'.2 i k iSupport kSupport ik)

private theoremₛ sharp_em_realize_support_l (t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α)
    (hi : i ∉ t.ord_support) : Sum.inr i ∉ (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t).support := by
  induction t with
  | gen a =>
    cases a with
    | inl b => simp [St_realize_m, Wt_term_m.support]
    | inr b =>
      intro h
      apply hi
      exact List.mem_singleton.mpr (Sum.inr.inj (List.mem_singleton.mp h))
  | app l n ts ih =>
    intro h
    simp only [St_realize_m, Wt_term_m.support, List.mem_flatten, List.mem_ofFn] at h
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := h
    have noSupport : i ∉ (ts a).ord_support := by
      intro hs
      apply hi
      simp only [Wt_term_m.ord_support, List.mem_flatten, List.mem_ofFn]
      exact ⟨_, ⟨a, rfl⟩, hs⟩
    exact ih a noSupport ha

include src trX weak BX HX hw oa ord κX cap ind family bp cover en inc witness seed mem in
/-- 在精确高度的测度源中，可在原赋值中只抬高严格晚于支撑的生成元。 -/
theoremₛ sharp_em_term_below_later_generator_l (trU : M.TransitiveSet U) (onto : Function.Surjective j)
    (height : ∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x)
    (cofinal : M.IsCofinalSubset H κ) (t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α)
    (later : ∀ a ∈ t.ord_support, M.mem a.val i.val)
    (ot : M.IsOrdinal ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) => (j (qM.term t)).val) t)) : M.mem ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) => (j (qM.term t)).val) t) ((fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i)) := by
  classical
  let F := bl_finite_source_l Z src trX weak BX HX hw oa ord κX cap ind family bp cover en inc witness seed
  let value : ((fun a : M.Domain => {x : M.Domain // M.mem x a}) α → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain) → (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain := bl_value_l Z src weak BX hw
  have noSelf : i ∉ t.ord_support := fun hi => KP.mem_irrefl_d (ZF.modelsKP Z) i.val (later i hi)
  have support (a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) : a ∈ bl_support_l Z [t, (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i] ↔ a ∈ t.ord_support ∨ a = i := by
    simp [bl_support_l, Wt_term_m.ord_support]
  obtain ⟨p, hp⟩ := F.place [t, (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i]
  have place : Bl_finite_place_d Z Subtype.val H [t, (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i] p := hp
  have single : F.valid (List.ofFn (fun _ : Fin 1 => t)) p := F.restrict (by
    intro s hs
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hs
    simp) hp
  have ot' := (sharp_em_term_ordinal_iff_l Z src F qM j mem trX trU onto t single).mp ot
  have vt := (height (value p t).val).mpr ⟨(value p t).property, ot'⟩
  have vi := cap _ (place.1 i ((support i).mpr (Or.inr rfl)))
  have high : ∃ b, M.mem b H ∧ M.mem (p i).val b ∧ M.mem (value p t).val b := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ord.mem vi) (ord.mem vt) with eq | lt | gt
    · obtain ⟨b, bh, tb⟩ := (cofinal.2.2 _).mp vt
      exact ⟨b, bh, eq.symm ▸ tb, tb⟩
    · obtain ⟨b, bh, tb⟩ := (cofinal.2.2 _).mp vt
      exact ⟨b, bh, (ord.mem (cap _ bh)).transitive _ tb _ lt, tb⟩
    · obtain ⟨b, bh, ib⟩ := (cofinal.2.2 _).mp vi
      exact ⟨b, bh, ib, (ord.mem (cap _ bh)).transitive _ ib _ gt⟩
  obtain ⟨b, bh, ib, tb⟩ := high
  let top : ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain := ⟨b, HX b bh⟩
  let q : ((fun a : M.Domain => {x : M.Domain // M.mem x a}) α → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain) := fun a => if a = i then top else p a
  have atI : q i = top := if_pos rfl
  have offI (a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (ne : a ≠ i) : q a = p a := if_neg ne
  have stays (a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (ha : a ∈ t.ord_support) : q a = p a :=
    offI a (fun eq => noSelf (eq ▸ ha))
  have valid : Bl_finite_place_d Z Subtype.val H [t, (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i] q := by
    constructor
    · intro a ha
      rcases (support a).mp ha with ht | rfl
      · rw [stays a ht]
        exact place.1 _ ha
      · exact atI.symm ▸ bh
    · intro a d ha hd ad
      have ne : a ≠ i := by
        intro eq
        subst a
        rcases (support d).mp hd with ht | di
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) i.val ((oa.mem i.property).transitive _ (later d ht) _ ad)
        · subst d
          exact KP.mem_irrefl_d (ZF.modelsKP Z) i.val ad
      rw [offI a ne]
      rcases (support d).mp hd with ht | di
      · rw [stays d ht]
        exact place.2 a d ha hd ad
      · subst d
        rw [atI]
        exact (ord.mem (cap _ bh)).transitive _ ib _ (place.2 a i ha hd ad)
  let ρ (r : ((fun a : M.Domain => {x : M.Domain // M.mem x a}) α → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain)) := Subtype.val ∘ bl_seed_value_l Z src BX r
  have agrees (a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) B ⊕ (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (ha : a ∈ (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t).support) : ρ p a = ρ q a := by
    cases a with
    | inl a => rfl
    | inr a =>
      have ne : a ≠ i := fun eq => sharp_em_realize_support_l Z t i noSelf (eq ▸ ha)
      exact congrArg Subtype.val (offI a ne).symm
  have keep : value q t = value p t := Subtype.ext (wt_eval_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 weak.graph.1
    (ρ q) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) (bl_value_spec_l Z src weak BX hw q t)
    ((wt_eval_support_l (kp_pair_l (ZF.modelsKP Z)) (ρ p) (ρ q) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) agrees (value p t).val).mp
      (bl_value_spec_l Z src weak BX hw p t)))
  exact (sharp_em_term_mem_iff_l Z src F qM j mem t ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i) valid).mpr (by
    change M.mem (value q t).val (value q ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i)).val
    rw [keep]
    change M.mem (value p t).val (bl_value_l Z src weak BX hw q ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i)).val
    simpa only [bl_value_gen_l, atI] using tb)

end Measured
end YesMetaZFC.SetTheory.InnerModel
