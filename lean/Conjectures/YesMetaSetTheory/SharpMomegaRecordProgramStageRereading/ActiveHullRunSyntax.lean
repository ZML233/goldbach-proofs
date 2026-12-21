import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRunRead

/-! # 主动壳运行的正确性和完备性

从主动公式的表头和逐行证书重建原运行。反向在 Jensen 层收集逐行见证，取得同一传递界
及其谓词截面，并将整张运行表送回主动公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
theoremₛ pr_momega_run_sound_l {ω c X A S G : M.Domain} (hw : M.IsOmega ω)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A S) (tr : M.TransitiveSet X) (u F x : {y // M.mem y X})
    (read : Momega_run_call_sound_d (ZF.modelsKP Z) ω X G A u.val)
    (hit : Formula.satisfies
      ((⟨fun _ => u, fun _ => u⟩ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) hs.1.2.1) 1).push F |>.push x)
        pr_momega_run_m) :
    Momega_hull_run_d (ZF.modelsKP Z) ω X G F.val x.val := by
  obtain_dep ⟨V, j, R, P, n, U, D, cut, matrix⟩ :=
    (pr_momega_run_matrix_read_l (ZF.modelsKP Z) hs tr u F x).mp hit
  obtain ⟨head, rows⟩ :=
    (momega_run_matrix_iff_l (ZF.modelsKP Z) D.val u.val U.val F.val x.val n.val P.val R.val j.val V.val).mp matrix
  have trU : M.TransitiveSet U.val := head.1
  obtain_dep ⟨e, o, z, p, r, d, he, ho, fF, ez, hz, hd, hp, hr, nw, fp, fr, fv, jx⟩ :=
    head.sound_l Z hw (tr U.val U.property)
  refine ⟨e, o, z, p, r, d, n.val, P.val, R.val, j.val, V.val, he, ho, fF, ez, hz, hd, hp, hr,
    nw, fp, fr, fv, jx, ?_⟩
  intro l y q ly lq
  obtain_dep ⟨T, tU, row⟩ := rows l (fv.input_mem_of_pairMember ly)
  have sub := trU T tU
  have same v (hv : M.mem v T) : M.mem v D.val ↔ M.mem v A :=
    ((ra_cut_iff_l.mp cut) v).trans (and_iff_right (sub v hv))
  obtain_dep ⟨y', q', ly', lq', check⟩ := (row.trace_l same).sound_l Z hw tr (tr U.val U.property T tU) read
  exact fv.1.2 l y' y ly' ly ▸ fp.1.2 l q' q lq' lq ▸ check

include Z in
theoremₛ pr_momega_run_complete_l {ω E α c X A S G : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A S)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, Ra_cut_d A U D → M.mem D X)
    (natX : M.MemberSubset ω X) (u F x : {y // M.mem y X})
    (complete : Momega_run_call_complete_d (ZF.modelsKP Z) ω X G A u.val)
    (run : Momega_hull_run_d (ZF.modelsKP Z) ω X G F.val x.val) :
    Formula.satisfies
      ((⟨fun _ => u, fun _ => u⟩ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) hs.1.2.1) 1).push F |>.push x)
        pr_momega_run_m := by
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K source
  have cl := (ja_value_closed_l K oa source).1
  obtain_dep ⟨e, o, z, p, r, d, n, P, R, j, V, he, ho, fF, ez, hz, hd, hp, hr,
    nw, fp, fr, fv, jx, rows⟩ := run
  have pX := rd_finite_seq_mem_l Z hw cl F.property nw (fp.mono_target_l (kp_pair_l (ZF.modelsKP Z)) natX)
  have rX := rd_finite_seq_mem_l Z hw cl F.property nw (fr.mono_target_l (kp_pair_l (ZF.modelsKP Z)) natX)
  have vX := rd_finite_seq_mem_l Z hw cl F.property nw fv
  have jX := natX j (hw.transitive (ZF.modelsKP Z) n nw j (fv.input_mem_of_pairMember jx))
  have head : Momega_run_head_d (ZF.modelsKP Z) ω X F.val x.val n P R j V :=
    ⟨e, o, z, p, r, d, he, ho, fF, ez, hz, hd, hp, hr, nw, fp, fr, fv, jx⟩
  obtain_dep ⟨U₁, u₁X, head⟩ := head.enclosed_l Z hw oa source natX F.property
  let ρ : Env M 6 := ⟨fun i => [V, R, P, n, u.val, A].get i, fun _ => F.val⟩
  let φ : BinarySchema 6 :=
    {code := closedₛ momega_run_row0_m (.bound 7) (.bound 6) .newest (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1)}
  have sat l T : φ.denote ρ l T ↔ Momega_run_row0_d (ZF.modelsKP Z) A u.val T n P R V l := by
    simp only [φ, schema_read, momega_run_row0_sat_l (ZF.modelsKP Z)]
    rfl
  obtain_dep ⟨U₂, u₂X, _, cert⟩ := momega_run_collect_l Z hw oa source F.property nw φ ρ (by
    intro l ln
    obtain_dep ⟨y, yX, ly⟩ := fv.2.2 l ln
    obtain_dep ⟨q, _, lq⟩ := fp.2.2 l ln
    obtain_dep ⟨T, tX, check⟩ := momega_run_row0_exists_l Z hw oa source natX rX yX nw fp ly lq
      complete (rows l y q ly lq)
    exact ⟨T, tX, (sat l T).mpr check⟩)
  obtain_dep ⟨U, uX, tu, mem⟩ := momega_run_enclose_l Z oa source F.property [U₁, U₂]
    (by simpa using ⟨u₁X, u₂X⟩)
  obtain_dep ⟨D, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) A U
  refine (pr_momega_run_matrix_read_l (ZF.modelsKP Z) hs tr u F x).mpr
    ⟨⟨V, vX⟩, ⟨j, jX⟩, ⟨R, rX⟩, ⟨P, pX⟩, ⟨n, natX n nw⟩, ⟨U, uX⟩, ⟨D, amen U uX tu D cut⟩, cut, ?_⟩
  refine (momega_run_matrix_iff_l (ZF.modelsKP Z) D u.val U F.val x.val n P R j V).mpr
    ⟨head.mono_l tu (tu _ (mem U₁ (by simp))), ?_⟩
  intro l ln
  obtain_dep ⟨T, tU₂, test⟩ := cert l ln
  have tU := tu U₂ (mem U₂ (by simp)) T tU₂
  exact ⟨T, tU, ((sat l T).mp test).trace_l (fun v hv =>
    (((ra_cut_iff_l.mp cut) v).trans (and_iff_right (tu T tU v hv))).symm)⟩

end YesMetaZFC.SetTheory.InnerModel
