import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInitialAgreement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRestriction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct

/-! # 逆坍塌下的公共谓词 Jensen 初段

若带谓词的 Σ₁ 逆坍塌的值域含有某个真宏初段的全部序数以及宏索引，
则该初段及其谓词迹在坍塌前后相同。第一核因此可保留实际第一归约的载体。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 真宏初段的序数都在逆坍塌值域时，原图固定该初段及其全部元素，
    并识别两边的实际谓词迹。值域覆盖条件只量化序数。 -/
theoremₛ Spred_s1map_d.fixed_initial_layer_l
    {ω C D b c R U A a d S j V i : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (oa : M.IsOrdinal a)
    (hC : Ja_value_d D b C) (hU : Ja_value_d A a U)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C D R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d U A S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (hi : M.mem i a) (pos : ∃ t, M.mem t i) (hV : Ja_value_d A i V)
    (cover : ∀ x, M.IsOrdinal x → (M.mem x V ∨ x = i) → ∃ y, Rd_entry_d y x j) :
    Ja_value_d D i V ∧ Rd_entry_d V V j ∧ (∀ x, M.mem x V → Rd_entry_d x x j) ∧
      ∃ T, Ra_cut_d A V T ∧ Ra_cut_d D V T := by
  let trC := ja_value_trans_l (ZF.models_kpi_l Z) hC
  let trU := ja_value_trans_l (ZF.models_kpi_l Z) hU
  let trV := ja_value_trans_l (ZF.models_kpi_l Z) hV
  let clC := ja_value_closed_l (ZF.models_kpi_l Z) ob hC
  let clU := ja_value_closed_l (ZF.models_kpi_l Z) oa hU
  let m := f.s0_l (kp_pair_l (ZF.modelsKP Z))
  have oi := oa.mem hi
  obtain_dep ⟨H, F, ran, iso, inv⟩ := m.range_collapse_l Z sx sy
  have fixed {x} (ox : M.IsOrdinal x) (hx : M.mem x V ∨ x = i) : Rd_entry_d x x j := by
    obtain_dep ⟨y, yx⟩ := cover x ox hx
    have sub : M.MemberSubset x H := by
      intro z hz
      have zv : M.mem z V := hx.elim
        (fun xv => trV x xv z hz)
        (fun e => ja_value_ordinals_l (ZF.models_kpi_l Z) oi hV z (e ▸ hz))
      exact (ran z).mpr (cover z (ox.mem hz) (.inl zv))
    have canonical := iso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) trC ((inv y x).mpr yx)
    have eq := mc_fixed_subset_l (ZF.models_kpi_l Z) ox.transitive sub (fun _ h => h) canonical
    exact eq.symm ▸ yx
  have ii := fixed oi (.inr rfl)
  let x : {z // M.mem z C} := ⟨i, f.inject.1.input_mem_of_pairMember ii⟩
  let y : {z // M.mem z U} := ⟨i, f.inject.1.output_mem_of_pairMember ii⟩
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sx.1.2.1) 1 := ⟨fun _ => x, fun _ => x⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) sy.1.2.1) 1 := ⟨fun _ => y, fun _ => y⟩
  let p : Formula 1 1 := .existsE (pr_level_at_m (.bound 1) .newest)
  have cp : p.FreeClosed := pr_level_at_closed_l (.bound 1 : Term 2) .newest rfl rfl
  have sp : Pr_sigma1_d p := .existsE (pr_level_at_sigma1_l (.bound 1) .newest)
  let v : {z // M.mem z U} := ⟨V, ja_value_mem_l (ZF.models_kpi_l Z) hi hV hU⟩
  have sat : Formula.satisfies η p := (Formula.satisfies_exists_iff ..).mpr
    ⟨v, (pr_level_at_sat_l (kp_pair_l (ZF.modelsKP Z)) Z sy trU clU (η.push v) (.bound 1) .newest).mpr ⟨oi, hV⟩⟩
  obtain_dep ⟨w, hs⟩ := (Formula.satisfies_exists_iff ..).mp
    ((f.source p cp sp ρ η (fun _ => ii)).mpr sat)
  have hW : Ja_value_d D i w.val :=
    ((pr_level_at_sat_l (kp_pair_l (ZF.modelsKP Z)) Z sx trC clC (ρ.push w) (.bound 1) .newest).mp hs).2
  obtain_dep ⟨V', _, wv'⟩ := f.inject.1.2.2 w.val w.property
  have same := ja_value_unique_l (ZF.models_kpi_l Z) (m.level_l (kp_pair_l (ZF.modelsKP Z)) Z sx sy trC trU clC ii wv' oi hW).2 hV
  have wv : Rd_entry_d w.val V j := same ▸ wv'
  obtain_dep ⟨P, cutP⟩ := ra_cut_exists_l (ZF.modelsKP Z) D w.val
  obtain_dep ⟨Q, _, pq⟩ := f.inject.1.2.2 P (clC.2 w.val w.property P cutP)
  have cutQ := (m.cut_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) sx sy trC trU wv pq).mp cutP
  obtain_dep ⟨t, ti⟩ := pos
  have tw := ja_value_ordinals_l (ZF.models_kpi_l Z) oi hW t ti
  have tv := ja_value_ordinals_l (ZF.models_kpi_l Z) oi hV t ti
  obtain_dep ⟨e, G, sw⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨t, tw⟩ (fun z hz => (cutP.1 z hz).1)
  obtain_dep ⟨l, T, sv⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨t, tv⟩ (fun z hz => (cutQ.1 z hz).1)
  let trW := ja_value_trans_l (ZF.models_kpi_l Z) hW
  obtain_dep ⟨g, gm, restriction⟩ := m.restrict_l Z sx sy trC trU wv pq sw sv trW trV
  obtain_dep ⟨id, im, identity⟩ := spred_s1_identity_l (ZF.modelsKP Z) sv
  have ordinals x y (ox : M.IsOrdinal x) (xy : Rd_entry_d x y g) : Rd_entry_d x y id := by
    have yv := gm.inject.1.output_mem_of_pairMember xy
    have xy' := ((restriction.2 x y).mp xy).2
    have oy := (m.ordinal_l (ZF.modelsKP Z) sx sy trC trU xy').mp ox
    have eq := f.inject.2 x y y xy' (fixed oy (.inl yv))
    exact (identity x y).mpr ⟨eq.symm ▸ yv, eq⟩
  obtain_dep ⟨hAgree, agree, _⟩ := (gm.s0_l (kp_pair_l (ZF.modelsKP Z))).agrees_on_initial_l Z hw oi oi
    (ja_value_trace_l (ZF.models_kpi_l Z) oi hW cutP) (ja_value_trace_l (ZF.models_kpi_l Z) oi hV cutQ) sw sv sv
    (im.s0_l (kp_pair_l (ZF.modelsKP Z))) trV ordinals
  have ew := ja_value_unique_l (ZF.models_kpi_l Z) hAgree (ja_value_trace_l (ZF.models_kpi_l Z) oi hV cutQ)
  have fixMember x (xv : M.mem x V) : Rd_entry_d x x j := by
    obtain_dep ⟨y, _, xy⟩ := gm.inject.1.2.2 x (ew.symm ▸ xv)
    have eq := ((identity x y).mp (agree x y xy)).2
    exact eq.symm ▸ ((restriction.2 x y).mp xy).2
  have cutD : Ra_cut_d D V Q := by
    apply ra_cut_iff_l.mpr
    intro x
    exact ((ra_cut_iff_l.mp cutQ) x).trans
      (and_congr_right (fun xv => (m.pred_l (ZF.modelsKP Z) sx sy (fixMember x xv)).symm))
  exact ⟨ew ▸ hW, ew ▸ wv, fixMember, Q, cutQ, cutD⟩

/-- 第一归约的载体为真初段且宏索引低于投影时，第一核的实际逆坍塌
    保留该载体、载体中的元素和原谓词的整个截口。 -/
theoremₛ Ra_c1_d.fixed_reduct_carrier_l
    {ω A a c U ρ p H C D j b i V Q e R : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (hU : Ja_value_d A a U)
    (core : Ra_c1_d (ZF.modelsKP Z) ω A a U ρ p H C D j b)
    (reduct : Ra_r1_d (ZF.modelsKP Z) ω A a c U ρ p i V Q e R)
    (hi : M.mem i a) (hiρ : M.mem i ρ) (pos : ∃ t, M.mem t i) :
    Ja_value_d D i V ∧ Rd_entry_d V V j ∧ (∀ x, M.mem x V → Rd_entry_d x x j) ∧
      ∃ T, Ra_cut_d A V T ∧ Ra_cut_d D V T := by
  obtain_dep ⟨_, _, _, _, src, dst, f⟩ := core.embedding
  refine f.fixed_initial_layer_l Z hw core.level.1 oa core.level.2.1 hU src dst hi pos reduct.level ?_
  intro x ox hx
  have xr : M.mem x ρ := hx.elim (fun xv => (reduct.height x).mpr ⟨xv, ox⟩) (fun e => e.symm ▸ hiρ)
  exact ⟨x, core.fixed x xr⟩

end YesMetaZFC.SetTheory.InnerModel
