import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullEnumeration
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRecordCallRead
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRunSyntax

/-! # 针对实际主动壳的第一投影

真记录码优先的图生成原主动 Σ₁ 壳。原层内的程序求值式沿原逆坍塌搬运，
用同一套自然数名字构造坍塌层中缺失的 Σ₁ 可定义子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_record_run_call_sound_l {ω E α β X F zero one A W C T S Gr : M.Domain}
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one) (zeroX : M.mem zero X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (params : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S)
    (read : ∀ p x, Rd_entry_d p x Gr ↔ Momega_record_select_d (ZF.modelsKP Z) X A zero W T S p x) :
    Momega_run_call_sound_d (ZF.modelsKP Z) ω X Gr A zero := by
  intro B a i s y p t b bX yX iw bw fs formula tag label cert
  have tT := (labels t).mpr ⟨a, (codes a).mpr formula, i, iw, label⟩
  have sS := (params s).mpr ⟨b, bw, fs⟩
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) source
  obtain_dep ⟨w, wB, L, lB, S₀, sB, q, qB, v, vB, U, uB, D, dB, J, jB, Q, hQ, check⟩ := cert
  exact momega_record_call_entry_l Z oa source ob whole active ne zeroX yX read tT sS tag label
    (w := ⟨w, tr B bX w wB⟩) (L := ⟨L, tr B bX L lB⟩) (S₀ := ⟨S₀, tr B bX S₀ sB⟩)
    (b := ⟨q, tr B bX q qB⟩) (q := ⟨v, tr B bX v vB⟩) (U := ⟨U, tr B bX U uB⟩)
    (D := ⟨D, tr B bX D dB⟩) (L₀ := ⟨J, tr B bX J jB⟩) (Q := ⟨Q, tr B bX Q hQ⟩) check

private theoremₛ momega_record_run_call_complete_l {ω E α β X F zero one A W C T S Gr : M.Domain}
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one) (zeroX : M.mem zero X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω)
    (read : ∀ p x, Rd_entry_d p x Gr ↔ Momega_record_select_d (ZF.modelsKP Z) X A zero W T S p x) :
    Momega_run_call_complete_d (ZF.modelsKP Z) ω X Gr A zero := by
  intro p t a i s y tag label edge
  obtain_dep ⟨yX, t', tT, s', sS, a', i', tag', label', _, _, _, _⟩ := (read p y).mp edge
  obtain ⟨sameT, sameS⟩ := kpair_injective_l M tag' tag
  subst t' s'
  obtain ⟨sameA, sameI⟩ := kpair_injective_l M label' label
  subst a' i'
  obtain_dep ⟨a', aC, i', iw, label'⟩ := (labels t).mp tT
  obtain ⟨sameA, sameI⟩ := kpair_injective_l M label' label
  subst a' i'
  obtain_dep ⟨w, L, S₀, b, q, U, D, J, Q, check⟩ :=
    momega_record_call_check_of_entry_l Z oa source ob whole active ne zeroX read tT sS tag label edge
  let fields : List {x // M.mem x X} := [w, L, S₀, b, q, U, D, J, Q]
  obtain_dep ⟨B, bX, _, mem⟩ := momega_run_enclose_l Z oa source yX (fields.map Subtype.val) (by
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact v.property)
  exact ⟨iw, (codes a).mp aC, B, bX, w.val, mem w.val (by simp [fields]),
    L.val, mem L.val (by simp [fields]), S₀.val, mem S₀.val (by simp [fields]),
    b.val, mem b.val (by simp [fields]), q.val, mem q.val (by simp [fields]),
    U.val, mem U.val (by simp [fields]), D.val, mem D.val (by simp [fields]),
    J.val, mem J.val (by simp [fields]), Q.val, mem Q.val (by simp [fields]), check⟩

/-- 实际主动 Σ₁ 壳的传递坍塌在原拉回谓词下的第一投影是 `ω`。 -/
theoremₛ sharp4MOmega_active_hull_first_projectum_l
    {ω E α β X F zero one A c R W C T S G H B D j : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ L, Ra_cut_d A U L → M.mem L X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (params : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S)
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p x)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H) (rud : Rd_closed_d H) (tb : M.TransitiveSet B)
    (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B H)
    (fixed : ∀ n, M.mem n ω → M.PairMember (kp_pair_l (ZF.modelsKP Z)) n n j) (zeroω : M.mem zero ω) :
    ∃ c' R' Q, Spred_d (kp_pair_l (ZF.modelsKP Z)) c' B D R' ∧ ¬ M.mem Q B ∧
      Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c' B ω Q ∧ Ra_pr1_d (ZF.modelsKP Z) ω c' B ω := by
  obtain_dep ⟨dom, Gr, graph, read, recordHull⟩ :=
    momega_record_hull_l Z hw oa source ob whole active ne hs amen codes labels params table hull rud tb emb bij zeroω
  have keys p x (edge : Rd_entry_d p x Gr) : ∃ t, M.mem t T ∧ ∃ s a i, KPair_d M p t s ∧ KPair_d M t a i := by
    obtain_dep ⟨_, t, tT, s, _, a, i, tag, label, _, _, _, _⟩ := (read p x).mp edge
    exact ⟨t, tT, s, a, i, tag, label⟩
  obtain_dep ⟨N, f, _, fn, onto, _, _, lookup⟩ :=
    momega_hull_enumeration_l Z hw codes labels graph keys recordHull
  have zeroH := hull.1 zero zeroω
  have natX : M.MemberSubset ω X := fun n nw => hull.2.1 n (hull.1 n nw)
  let u : {y // M.mem y X} := ⟨zero, natX zero zeroω⟩
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) source
  have sound : Momega_run_call_sound_d (ZF.modelsKP Z) ω X Gr A u.val :=
    @momega_record_run_call_sound_l M Z ω E α β X F zero one A W C T S Gr
      oa source ob whole active ne u.property codes labels params read
  have complete : Momega_run_call_complete_d (ZF.modelsKP Z) ω X Gr A u.val :=
    @momega_record_run_call_complete_l M Z ω E α β X F zero one A W C T S Gr
      oa source ob whole active ne u.property codes labels read
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 1 := ⟨fun _ => u, fun _ => u⟩
  apply sharp4MOmega_active_hull_projectum_of_enumeration_l Z hw oa source hs fn onto lookup tb emb bij fixed
    pr_momega_run_sigma1_l pr_momega_run_closed_l η (fun _ => zeroH)
  intro C x _
  exact ⟨pr_momega_run_sound_l Z hw hs tr u C x sound,
    pr_momega_run_complete_l Z hw oa source hs amen natX u C x complete⟩

end YesMetaZFC.SetTheory.InnerModel
