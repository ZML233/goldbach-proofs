import Conjectures.YesMetaSetTheory.PredicateHullSharedFirstMasterCode.FixedInitialLayer
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import Conjectures.YesMetaSetTheory.PredicateHullSharedFirstMasterCode.PredicateMasterCodeSuccessor

/-! # 带谓词 Skolem 壳的第一约化和 Def 后继 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ hull_master_code_l (Z : M.Models ZF)
    {ω A α c C R D b d B S j ρ p u β V Q e P : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ob : M.IsOrdinal b)
    (hC : Ja_value_d A α C) (hB : Ja_value_d D b B)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hd : Spred_d (kp_pair_l (ZF.modelsKP Z)) d B D S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) d S c R j hd.1 hs.1)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (red : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β V Q e P)
    (up : Rd_entry_d u p j) (fix : ∀ x, M.mem x V → Rd_entry_d x x j) :
    Ra_mc_d (ZF.modelsKP Z) ω d B ρ u Q := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have cl := (ja_value_closed_l K red.index.1 red.level).1
  have low : M.MemberSubset ρ V := fun x xr => ((red.height x).mp xr).1
  have natV : M.MemberSubset ω V := fun x xw => low x (ja_pr1_omega_l Z hw oa hC hρ x xw)
  have read {x a n F r i m s : M.Domain} (xr : M.mem x ρ)
      (ha : Ss1_formula_d I ω a n F r) (iw : M.mem i ω) (mw : M.mem m ω)
      (fn : M.IsSetFunctionFromTo I s m ρ) :
      Ssk_wit_d I ω d B u a i s x ↔ Ssk_wit_d I ω c C p a i s x := by
    have aV := rd_sformula_mem_l Z hw cl natV ha.1
    have sV := rd_finite_seq_mem_l Z hw cl (low x xr) mw (fn.mono_target_l I low)
    exact f.native_truth_l Z hw ob oa hB hC hd hs
      (fix x (low x xr)) up (fix a aV) (fix i (natV i iw)) (fix s sV) ha iw
  intro q
  refine (red.code q).trans ⟨?_, ?_⟩
  · rintro ⟨x, t, l, s, tag, key, xr, ⟨m, mw, fn⟩, z, i, a, n, F, r, iw, idx, num, ha, truth⟩
    exact ⟨x, t, l, s, tag, key, xr, ⟨m, mw, fn⟩, z, i, a, n, F, r, iw, idx, num, ha,
      (read xr ha iw mw fn).mpr truth⟩
  · rintro ⟨x, t, l, s, tag, key, xr, ⟨m, mw, fn⟩, z, i, a, n, F, r, iw, idx, num, ha, truth⟩
    exact ⟨x, t, l, s, tag, key, xr, ⟨m, mw, fn⟩, z, i, a, n, F, r, iw, idx, num, ha,
      (read xr ha iw mw fn).mp truth⟩

private theoremₛ reduct_code_in_next_layers_l (Z : M.Models ZF)
    {ω A α c C R ρ p β V Q e P : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (ρC : M.mem ρ C) (pC : M.mem p C)
    (red : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β V Q e P) :
    ∃ E a W, Jpdef_step_d (kp_pair_l (ZF.modelsKP Z)) ω C A E ∧ M.mem Q E ∧
      M.IsOrdinal a ∧ M.SuccessorOf a α ∧ Ja_value_d A a W ∧ M.mem Q W := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have cut : Ra_cut_d A C A := ra_cut_iff_l.mpr fun x =>
    ⟨fun ax => ⟨hs.2.1 x ax, ax⟩, And.right⟩
  obtain ⟨E, hE⟩ := jpdef_exists_l Z ω C A
  obtain_dep ⟨a, o, next⟩ := KP.ordinal_successor_l k oa
  obtain ⟨W, hW⟩ := ja_value_exists_l K A a
  obtain ⟨qE, qW⟩ := red.master_code_in_successors_l Z hw oa hC cut hs ρC pC hE o next hW
  exact ⟨E, a, W, hE, qE, o, next, hW, qW⟩

/-- 种子包含原第一投影、其全部元素、标准参数及一个谓词元素。
规范壳坍塌为实际相对 Jensen 层，逆坍塌保留原投影截口处的第一约化。
两侧均省略同一个主码，各自在实际带谓词 Def 和 Jensen 后继中取得它。 -/
theoremₛ Ra_p1_d.skolem_hull_shared_reduct_in_def_l (Z : M.Models ZF)
    {ω A α c C R ρ p T m : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (tC : M.MemberSubset T C) (lowT : M.MemberSubset ρ T)
    (ρT : M.mem ρ T) (pT : M.mem p T) (mT : M.mem m T) (mA : M.mem m A) :
    let k := ZF.modelsKP Z
    let I := kp_pair_l k
    ∃ γ L H B D F j b u d S β V Q e P,
      (M.IsOrdinal γ ∧ Ra_order_value_d A γ C L ∧ Ra_sw_hull_d k ω A C L T H) ∧
      (M.IsOrdinal b ∧ Ja_value_d D b B ∧ M.MemberSubset b α) ∧
      (Mc_iso_d H B F ∧ Spred_s1_emb_d I B D C A j ∧ M.IsSetBijectionFromTo I j B H ∧
        (∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y F) ∧
        (∀ y, M.mem y D ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y F)) ∧
      (Spred_d I d B D S ∧ Rd_entry_d ρ ρ j ∧ Rd_entry_d u p j ∧
        ∃ y, M.mem y D ∧ Rd_entry_d y m j) ∧
      (Ra_r1_d k ω A α c C ρ p β V Q e P ∧ Ra_r1_d k ω D b d B ρ u β V Q e P ∧
        Rd_entry_d V V j ∧ (∀ x, M.mem x V → Rd_entry_d x x j) ∧
        ∃ U, Ra_cut_d A V U ∧ Ra_cut_d D V U) ∧
      (¬ M.mem Q C ∧ ¬ M.mem Q B) ∧
      (∃ E a W, Jpdef_step_d I ω C A E ∧ M.mem Q E ∧ M.IsOrdinal a ∧
        M.SuccessorOf a α ∧ Ja_value_d A a W ∧ M.mem Q W) ∧
      ∃ E a W, Jpdef_step_d I ω B D E ∧ M.mem Q E ∧ M.IsOrdinal a ∧
        M.SuccessorOf a b ∧ Ja_value_d D a W ∧ M.mem Q W := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have ρC := tC ρ ρT
  have pC := tC p pT
  have trC := ja_value_trans_l K hC
  obtain_dep ⟨β, V, Q, e, P, red, noC⟩ := hp.reduct_l Z hw oa hC (trC ρ ρC)
  obtain_dep ⟨γ, L, H, og, hL, hull⟩ := ra_sw_hull_exists_l Z oa hw hC tC
  obtain_dep ⟨B, D, F, j, b, ob, hB, ba, iso, emb, ran, inv, mark⟩ :=
    hull.collapse_l Z hw oa hC og hL hs pT
  have trB := ja_value_trans_l K hB
  have lowH : M.MemberSubset ρ H := fun x xr => hull.1 x (lowT x xr)
  have fixLow x (xr : M.mem x ρ) : Rd_entry_d x x j := by
    obtain_dep ⟨y, _, xy⟩ := iso.function.2.1 x (lowH x xr)
    have value := iso.toMc_map_d.canonical_l K trB xy
    have eq := mc_fixed_transitive_l K hp.1.1.transitive lowH xr value
    exact (inv x x).mpr (eq.symm ▸ xy)
  have fixρ : Rd_entry_d ρ ρ j := by
    obtain_dep ⟨v, _, rv⟩ := iso.function.2.1 ρ (hull.1 ρ ρT)
    have value := iso.toMc_map_d.canonical_l K trB rv
    have eq := mc_fixed_subset_l K hp.1.1.transitive lowH (fun _ h => h) value
    exact (inv ρ ρ).mpr (eq.symm ▸ rv)
  obtain_dep ⟨u, uB, up⟩ := ran.2 p (hull.1 p pT)
  obtain_dep ⟨y, _, ym⟩ := ran.2 m (hull.1 m mT)
  have yD : M.mem y D := (mark y).mpr ⟨m, mA, (inv m y).mp ym⟩
  obtain_dep ⟨d, S, c', R', hd, hs', f⟩ := emb
  obtain ⟨ec, er⟩ := spred_unique_l I Z.1 hs' hs
  subst c'
  subst R'
  have ov := red.index.1
  have βa : M.mem β α := by
    rcases KP.ordinal_trichotomy_l k ov oa with eq | lt | gt
    · have same := ja_value_unique_l K (eq ▸ red.level) hC
      exact (KP.mem_irrefl_d k ρ ((red.height ρ).mpr ⟨same.symm ▸ ρC, hp.1.1⟩)).elim
    · exact lt
    · exact (KP.mem_irrefl_d k α (red.index.2.1 α gt)).elim
  have pos : ∃ x, M.mem x β := by
    obtain_dep ⟨z, _, zw⟩ := hw.1.1
    have zv := ((red.height z).mp (ja_pr1_omega_l Z hw oa hC hp.1 z zw)).1
    obtain_dep ⟨i, iβ, _, _, _, _, _⟩ := (ja_value_equation_l K red.level z).mp zv
    exact ⟨i, iβ⟩
  have βρ : M.MemberSubset β ρ := fun x xβ =>
    (red.height x).mpr ⟨ja_value_ordinals_l K ov red.level x xβ, ov.mem xβ⟩
  have fixβ : Rd_entry_d β β j := by
    rcases KP.ordinal_trichotomy_l k ov hp.1.1 with eq | lt | gt
    · exact eq.symm ▸ fixρ
    · exact fixLow β lt
    · exact (KP.mem_irrefl_d k ρ (βρ ρ gt)).elim
  have cover x (ox : M.IsOrdinal x) (hx : M.mem x V ∨ x = β) : ∃ z, Rd_entry_d z x j :=
    ⟨x, hx.elim (fun xv => fixLow x ((red.height x).mpr ⟨xv, ox⟩)) (fun eq => eq.symm ▸ fixβ)⟩
  obtain_dep ⟨hV, vv, fixV, cuts⟩ :=
    f.fixed_initial_layer_l Z hw ob oa hB hC hd hs βa pos red.level cover
  have vB := f.inject.1.input_mem_of_pairMember vv
  have βb := ra_level_lt_l K ob ov hB hV vB
  have code := hull_master_code_l Z hw oa ob hC hB hs hd f hp.1 red up fixV
  have redB : Ra_r1_d k ω D b d B ρ u β V Q e P :=
    ⟨⟨ov, ob.transitive β βb, red.index.2.2⟩, trB V vB, hV, red.height, code, red.model⟩
  have noB : ¬ M.mem Q B := by
    intro qB
    obtain_dep ⟨Q', q'C, qq⟩ := f.inject.1.2.2 Q qB
    let g := f.s0_l I
    have subQ := red.model.2.1
    have subQ' := (g.subset_l I k hd hs trB trC qq vv).mp subQ
    have eq := Z.1.eq_of_same_members Q' Q fun x =>
      ⟨fun xQ' => (g.mem_l k hd hs (fixV x (subQ' x xQ')) qq).mpr xQ',
        fun xQ => (g.mem_l k hd hs (fixV x (subQ x xQ)) qq).mp xQ⟩
    exact noC (eq ▸ q'C)
  have nextC := reduct_code_in_next_layers_l Z hw oa hC hs ρC pC red
  have nextB := reduct_code_in_next_layers_l Z hw ob hB hd
    (f.inject.1.input_mem_of_pairMember fixρ) uB redB
  exact ⟨γ, L, H, B, D, F, j, b, u, d, S, β, V, Q, e, P,
    ⟨og, hL, hull⟩, ⟨ob, hB, ba⟩, ⟨iso, ⟨d, S, c, R, hd, hs, f⟩, ran, inv, mark⟩,
    ⟨hd, fixρ, up, y, yD, ym⟩, ⟨red, redB, vv, fixV, cuts⟩, ⟨noC, noB⟩, nextC, nextB⟩

end YesMetaZFC.SetTheory.InnerModel
