import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth

/-! # 主动谓词的局部见证证书 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ ja_transitive_cover_l (Z : M.Models ZF) {A α C : M.Domain}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) :
    ∃ D, M.IsUnionOf C D ∧ (∀ U, M.mem U D ↔ M.mem U C ∧ M.TransitiveSet U) ∧
      ∀ U V, M.mem U D → M.mem V D → ∃ W, M.mem W D ∧ M.MemberSubset U W ∧ M.MemberSubset V W := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K oa hC).1
  obtainₛ D, read := ⟪U ∈ C | Trans(U)⟫
  refine ⟨D, fun x => ⟨?_, fun ⟨U, hu, xu⟩ => tr U ((read U).mp hu).1 x xu⟩, read, ?_⟩
  · intro hx
    obtain_dep ⟨U, hu, trans, xu⟩ := ja_transitive_enclosure_l Z hC hx
    exact ⟨U, (read U).mpr ⟨hu, trans⟩, xu⟩
  · intro U V hu hv
    obtain ⟨uC, tu⟩ := (read U).mp hu
    obtain ⟨vC, tv⟩ := (read V).mp hv
    obtain_dep ⟨W, wC, un⟩ := cl.union_l k uC vC
    exact ⟨W, (read W).mpr ⟨wC, fun a ha b hb => (un b).mpr (((un a).mp ha).elim
      (fun hu => .inl (tu a hu b hb)) (fun hv => .inr (tv a hv b hb)))⟩,
      fun a ha => (un a).mpr (.inl ha), fun a ha => (un a).mpr (.inr ha)⟩

/-- 被动 Jensen 载体内的主动谓词可以直接使用统一的局部真值证书。
谓词截面的成集性只用于包含实际赋值和见证的局部传递集。 -/
theoremₛ ja_s1_witness_cert_of_cuts_l (Z : M.Models ZF) {ω A B α C d R u a i s x l F r : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) d C B R)
    (amen : ∀ U, M.mem U C → M.TransitiveSet U → ∀ D, Ra_cut_d B U D → M.mem D C)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r) (aC : M.mem a C)
    (hu : M.mem u C) (hi : M.mem i ω) (hx : M.mem x C) :
    Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d C u a i s x ↔
      ∃ U D S W : {y // M.mem y C}, Ra_cut_d B U.val D.val ∧
        Ra_swc_d (ZF.modelsKP Z) x U.val D.val S.val W.val u a i s := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K oa hC).1
  constructor
  · rintro ⟨n, f, g, nw, sf, fill, upd, truth⟩
    have sC := rd_finite_seq_mem_l Z hw cl hu nw sf
    obtain_dep ⟨U₀, u₀C, tu₀, u₀u⟩ := ja_transitive_enclosure_l Z hC hu
    obtain_dep ⟨U, uC, tu, sub, inside⟩ := rd_finite_enclosed_l k cl u₀C tu₀ [s, x] (by
      intro y h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ja_transitive_enclosure_l Z hC sC
      · exact ja_transitive_enclosure_l Z hC hx)
    have us := inside s (by simp)
    have uU := sub u u₀u
    have xU := inside x (by simp)
    have fn : M.IsSetFunctionFromTo I s n U := ⟨sf.1, sf.2.1, fun i hi => by
      obtain_dep ⟨y, _, h⟩ := sf.2.2 i hi
      exact ⟨y, (rd_entry_transitive_l tu us h).2, h⟩⟩
    have gn := upd.function_l I (fill.function_l I fn uU) hi xU
    obtain_dep ⟨Fam, union, fam, dir⟩ := ja_transitive_cover_l Z oa hC
    obtain_dep ⟨V, vF, uv, e, D, S, hv, same, valid⟩ :=
      ha.reflect_l I Z hs union (fun V h => ((fam V).mp h).2) dir ((fam U).mpr ⟨uC, tu⟩) gn truth
    obtain ⟨vC, tv⟩ := (fam V).mp vF
    have cut : Ra_cut_d B V D := ra_cut_iff_l.mpr fun y => ⟨fun h => ⟨hv.2.1 y h, (same y (hv.2.1 y h)).mp h⟩,
      fun ⟨hy, hb⟩ => (same y hy).mpr hb⟩
    have dC := amen V vC tv D cut
    have sc := ja_rel_mem_l Z oa hC vC dC hv
    have uv' := uv u uU
    have xv := uv x xU
    have vv : Ssk_wit_d I ω e V u a i s x := ⟨n, f, g, nw, fn.mono_target_l I uv, fill, upd, valid⟩
    obtain_dep ⟨W, wC, cert⟩ := ja_fw_local_l Z hw oa hC vC sc aC hv.1 uv' hi xv vv
    exact ⟨⟨V, vC⟩, ⟨D, dC⟩, ⟨S, sc⟩, ⟨W, wC⟩, cut, tv, uv', xv, ra_rel_of_spred_l Z hv, cert⟩
  · rintro ⟨U, D, S, W, cut, tu, uu, xu, rel, cert⟩
    obtain_dep ⟨e, eu⟩ := rel.spred_l Z ⟨u, uu⟩ (fun y hy => ((ra_cut_iff_l.mp cut) y).mp hy |>.1)
    obtain_dep ⟨n, f, g, nw, sf, fill, upd, p⟩ := cert.witness_l Z hw eu.1 uu hi xu
    have gg := upd.function_l I (fill.function_l I sf uu) hi xu
    have ev := ha.upward_l I Z eu hs tu (tr U.val U.property)
      (fun y hy => ((ra_cut_iff_l.mp cut) y).trans (and_iff_right hy)) gg p
    exact ⟨n, f, g, nw, sf.mono_target_l I (tr U.val U.property), fill, upd, ev⟩

/-- 原层的主动语言统一真值式直接核验同一张见证表使用的查询。 -/
theoremₛ pr_swt_read_of_cuts_l (Z : M.Models ZF) {ω A B α c C R n F r : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R)
    (amen : ∀ U, M.mem U C → M.TransitiveSet U → ∀ D, Ra_cut_d B U D → M.mem D C)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 5)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω (ρ.bound 2).val n F r) (hi : M.mem (ρ.bound 3).val ω) :
    Formula.satisfies ρ pr_swt_m ↔ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C
      (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val (ρ.bound 4).val (ρ.bound 0).val := by
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  change Formula.satisfies ρ (rt_exists_m 4 (pr_swc_m (.bound 4) (.bound 3) (.bound 2) (.bound 1)
    .newest (.bound 5) (.bound 6) (.bound 7) (.bound 8))) ↔ _
  simp only [rt_exists_m, Formula.satisfies_exists_iff, pr_swc_sat_l (ZF.modelsKP Z) hs tr]
  exact (ja_s1_witness_cert_of_cuts_l Z hw oa hC hs amen ha (ρ.bound 2).property (ρ.bound 1).property hi
    (ρ.bound 0).property (s := (ρ.bound 4).val)).symm

end YesMetaZFC.SetTheory.InnerModel
