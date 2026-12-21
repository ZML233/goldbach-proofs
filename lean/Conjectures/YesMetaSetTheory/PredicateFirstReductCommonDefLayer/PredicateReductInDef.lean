import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefFromJensen
import Conjectures.YesMetaSetTheory.PredicateFirstReductCommonDefLayer.PredicateMasterCodeSuccessor

/-! # 第一约化的主码在 L[A] 中的实际层 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ def_step_member_l (Z : M.Models ZF) {ω A C T D : M.Domain}
    (hw : M.IsOmega ω) (cL : Ja_member_d A C) (trace : Ra_cut_d A C T)
    (hD : Jpdef_step_d (kp_pair_l (ZF.modelsKP Z)) ω C T D) : Ja_member_d A D := by
  let P := lp_set_membership_schema
  let env := lp_set_membership_env_l A
  let N := lp_model_l Z P env
  let W : N.Models ZF := lp_model_zf_l Z (φ := P) (ρ := env)
  let e : N.Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full (x : N.Domain) (y : M.Domain) : M.mem y (e x) ↔ ∃ t, N.mem t x ∧ e t = y :=
    ⟨fun yx => ⟨⟨y, lp_transitive_l (ZF.models_kpi_l Z) x.property yx⟩, yx, rfl⟩,
      fun ⟨t, tx, eq⟩ => eq ▸ tx⟩
  obtain_dep ⟨C', T', ν, D', a, X, c, t, hν, step, oa, hX, dX⟩ :=
    ja_predicate_def_successor_l Z A C cL
  have sameC : e C' = C := c
  have sameT : e T' = T := Z.1.eq_of_same_members (e T') T fun x =>
    (t x).trans ((ra_cut_iff_l.mp trace) x).symm
  have sameω := KP.kp_omega_image_eq_l (ZF.modelsKP W) (ZF.modelsKP Z) e inj full hν hw
  have marked : N.MemberSubset T' C' := fun x hx =>
    show M.mem (e x) (e C') from sameC.symm ▸ ((t (e x)).mp hx).1
  have image := jpdef_step_full_image_zf_l W Z e inj full hν marked step
  have step' : Jpdef_step_d (kp_pair_l (ZF.modelsKP Z)) ω C T (e D') := by
    simpa only [sameω, sameC, sameT] using image
  have same := jpdef_unique_l Z step' hD
  exact same ▸ (show Ja_member_d A (e D') from ⟨a, X, oa, hX, dX⟩)

/-- 固定谓词 A。若第一投影和标准参数可在原层内作实参，则第一约化的缺失主码
首次进入紧邻 Jensen 后继。其定义已在原层的带谓词 Def 中给出。实际 Def
层级存在同一层同时容纳第一约化载体、主码、原层、谓词迹及两个后继。 -/
theoremₛ Ra_p1_d.reduct_in_def_l (Z : M.Models ZF)
    {ω A α c C T S ρ p : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (trace : Ra_cut_d A C T) (source : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C T S)
    (ρC : M.mem ρ C) (pC : M.mem p C)
    (h : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p) :
    ∃ β B Q d R D b W δ V,
      Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R ∧
      Jpdef_step_d (kp_pair_l (ZF.modelsKP Z)) ω C T D ∧ M.mem Q D ∧
      M.IsOrdinal b ∧ M.SuccessorOf b α ∧ Ja_value_d A b W ∧ M.mem Q W ∧
      (∀ i X, M.mem i b → Ja_value_d A i X → ¬ M.mem Q X) ∧
      M.IsOrdinal δ ∧ Jpdef_value_d (kp_pair_l (ZF.modelsKP Z))
        lp_set_membership_schema (lp_set_membership_env_l A) ω δ V ∧
      M.mem W V ∧ M.mem C V ∧ M.mem T V ∧ M.mem B V ∧ M.mem Q V ∧ M.mem D V := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let P := lp_set_membership_schema
  let env := lp_set_membership_env_l A
  have sub : M.MemberSubset ρ C := ja_value_trans_l K hC ρ ρC
  obtain_dep ⟨β, B, Q, d, R, red, missing⟩ := h.reduct_l Z hw oa hC sub
  obtain ⟨D, hD⟩ := jpdef_exists_l Z ω C T
  obtain_dep ⟨b, ob, next⟩ := KP.ordinal_successor_l k oa
  obtain ⟨W, hW⟩ := ja_value_exists_l K A b
  obtain ⟨qD, qW⟩ := red.master_code_in_successors_l Z hw oa hC trace source ρC pC hD ob next hW
  have first (i X : M.Domain) (ib : M.mem i b) (hX : Ja_value_d A i X) : ¬ M.mem Q X := by
    intro qX
    rcases (next i).mp ib with lt | same
    · exact missing (ja_value_mono_l K (oa.transitive i lt) hX hC Q qX)
    · have eq := Z.1.eq_of_same_members i α same
      have eqX := ja_value_unique_l K (eq ▸ hX) hC
      exact missing (eqX ▸ qX)
  have step := ja_successor_l K oa next hC hW
  have cW := (ja_step_spec_l K step).2.2
  have tW := (ja_value_closed_l K ob hW).2 C cW T trace
  have βb : M.mem β b := by
    rcases KP.ordinal_trichotomy_l k red.index.1 oa with same | lt | gt
    · exact same.symm ▸ next.predecessor_mem
    · exact ob.transitive α next.predecessor_mem β lt
    · exact (KP.mem_irrefl_d k α (red.index.2.1 α gt)).elim
  have bW := ja_value_mem_l K βb red.level hW
  have jW : Jp_value_d P env b W := (jp_set_membership_value_l K A ob).mpr hW
  have wL := jpdef_contains_jensen_layer_zf_l Z P env hw ob jW
  have dL := (jpdef_member_iff_ja_zf_l Z hw A D).mpr
    (def_step_member_l Z hw ⟨b, W, ob, hW, cW⟩ trace hD)
  obtain_dep ⟨δ, U, V, _, lim, wU, dU, level, cut, _⟩ :=
    jpdef_rank_cut_zf_l Z P env hw [] W (fun _ : Fin 1 => D)
  have wV := (cut W).mpr ⟨wU, wL⟩
  have dV := (cut D).mpr ⟨dU 0, dL⟩
  have trV := jpdef_value_trans_induction_l Z P env hw level
  exact ⟨β, B, Q, d, R, D, b, W, δ, V, red, hD, qD, ob, next, hW, qW, first,
    lim.1, level, wV, trV W wV C cW, trV W wV T tW, trV W wV B bW, trV W wV Q qW, dV⟩

end YesMetaZFC.SetTheory.InnerModel
