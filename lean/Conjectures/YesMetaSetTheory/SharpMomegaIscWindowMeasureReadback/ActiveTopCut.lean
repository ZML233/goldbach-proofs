import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveSequence
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.TopExtenderCutpoint

/-! # Steel §3.2 主动顶扩张子在非空截点的读回

在原主动层中用极限秩窗界住严格短图。该图的测试从原派生图、原主动标签和
同一移位读出。存在同源完成行时，两张实际截取图相同，保留该行的 Jensen 索引。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 规范限制保持原源的整条测度行和同一支撑上的相对超滤。 -/
theoremₛ Momega_support_cut_d.source_family_l (hZF : M.Models ZF) {ω κ L X F ξ G : M.Domain}
    (top : Em_source_d ω κ L X F) (sub : M.MemberSubset ξ L)
    (cut : Momega_support_cut_d ω ξ F G) : Em_source_d ω κ ξ X G := by
  refine ⟨?_, ?_, ?_⟩
  · intro n a hn ha
    obtain_dep ⟨U, aU⟩ := top.total n a hn (ha.mono_target_l sub)
    exact ⟨U, cut.entry_l.mpr ⟨⟨n, hn, ha⟩, aU⟩⟩
  · intro a U V aU aV
    exact top.function a U V (cut.entry_l.mp aU).2 (cut.entry_l.mp aV).2
  · intro a U aU
    obtain_dep ⟨⟨n, hn, ha⟩, old⟩ := cut.entry_l.mp aU
    obtain_dep ⟨m, D, _, hm, hD, measure⟩ := top.measure a U old
    have eq := hm.domain_eq_l hZF.1 ha
    subst m
    exact ⟨n, D, hn, ha, hD, measure⟩

private theoremₛ momega_top_restriction_l {ω κ L X F ξ : M.Domain}
    (hw : M.IsOmega ω) (top : Em_source_d ω κ L X F) (sub : M.MemberSubset ξ L) :
    ∃ G, M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) G ∧ Momega_support_cut_d ω ξ F G ∧ Em_source_d ω κ ξ X G := by
  obtain_dep ⟨S, space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw ξ
  obtainₛ G, trim := ⟪F ↾ S⟫ using (kp_pair_l (ZF.modelsKP Z))
  have support a : M.mem a S ↔ ∃ n, M.mem n ω ∧ Fn0_d n ξ a :=
    (space a).trans (exists_congr fun n => and_congr_right fun _ =>
      ⟨fn0_of_function_l (ZF.modelsKP Z), fn0_function_l (ZF.modelsKP Z)⟩)
  have read a U : Rd_entry_d a U G ↔ (∃ n, M.mem n ω ∧ Fn0_d n ξ a) ∧ Rd_entry_d a U F :=
    (trim.2 a U).trans (and_congr_left fun _ => support a)
  have cut := Momega_support_cut_d.of_entries_l Z.1 trim.1 read
  exact ⟨G, trim.1, cut, Momega_support_cut_d.source_family_l Z top sub cut⟩

/-- 任何容纳实际短支撑的极限秩都容纳同一张短图。 -/
theoremₛ momega_short_graph_rank_mem_l {ω κ ξ X G δ C : M.Domain}
    (hw : M.IsOmega ω) (oξ : M.IsOrdinal ξ) (κξ : M.mem κ ξ)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ C) (limit : M.IsLimitOrdinal δ) (ωC : M.mem ω C) (ξC : M.mem ξ C)
    (graph : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) G) (family : Em_source_d ω κ ξ X G) : M.mem G C := by
  obtain_dep ⟨W, wC, ωW, ξW⟩ := v_joint_bound_l (kp_pair_l (ZF.modelsKP Z)) rank ωC ξC
  obtain_dep ⟨A, aC, bound⟩ := v_relation_cover_l (kp_pair_l (ZF.modelsKP Z)) rank limit wC
  have finite {n a} (hn : M.mem n ω) (ha : Fn0_d n ξ a) : M.mem a A := by
    apply bound a
    intro p hp
    obtain_dep ⟨i, hi, z, hz, pair⟩ := ha.1 p hp
    exact ⟨i, ωW i ((hw.isOrdinal (ZF.modelsKP Z)).transitive n hn i hi), z, ξW z hz, pair⟩
  obtain_dep ⟨P, hp⟩ := v_power_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) rank aC
  have pC := v_power_mem_l (kp_pair_l (ZF.modelsKP Z)) rank limit aC hp
  obtain_dep ⟨Q, hq⟩ := v_power_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) rank pC
  have qC := v_power_mem_l (kp_pair_l (ZF.modelsKP Z)) rank limit pC hq
  obtain_dep ⟨Y, yC, aY, qY⟩ := v_joint_bound_l (kp_pair_l (ZF.modelsKP Z)) rank aC qC
  apply v_relation_mem_l (kp_pair_l (ZF.modelsKP Z)) rank limit yC
  intro p pg
  obtain_dep ⟨a, U, pair⟩ := graph p pg
  obtain_dep ⟨n, D, hn, ha, hD, measure⟩ := family.measure a U ⟨p, pair, pg⟩
  have uQ : M.mem U Q := (hq U).mpr fun T hTU => (hp T).mpr fun s hs =>
    finite hn (((hD s).mp (measure.base.bounds T hTU s hs)).mono_target_l (oξ.transitive κ κξ))
  exact ⟨a, aY a (finite hn ha), U, qY U uQ, pair⟩

/-- 在原主动 Jensen 层的指定秩窗内生成规范顶截，并逐项读取全部源内查询。 -/
theoremₛ sharp4MOmega_active_top_cut_l
    {ω E E' α β X P Y Q j κ k L K R S F J O H₀ D p₀ T₀ V₀ q c U W ξ δ C zero one A : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (target : Ja_value_d E' β Y) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k) (oL : M.IsOrdinal L) (bound : M.MemberSubset L k)
    (κξ : M.mem κ ξ) (ξL : M.mem ξ L) (cut : Je_cutpoint_d X κ k j ξ)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (family : Em_source_d ω κ L X F) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O H₀ D p₀ T₀ V₀) (limitModel : Di_limit_d D p₀ T₀ V₀ q U W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c U W) (elem : Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω O D p₀ T₀ V₀)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one) (oneX : M.mem one X)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ C) (limit : M.IsLimitOrdinal δ) (ξC : M.mem ξ C) (cX : M.mem C X) :
    ∃ G b d N i e κ', M.mem G C ∧ M.mem G X ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) G ∧
      Momega_support_cut_d ω ξ F G ∧ Em_source_d ω κ ξ X G ∧
      Ep_realizer_d Z ω X q b c U W d N i ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X i κ κ' ∧
      (∀ η, M.mem η ξ → Rd_entry_d η η e) ∧ Je_cutpoint_d X κ κ' i ξ ∧
      ∀ n a V, M.mem n ω → Fn0_d n ξ a → M.mem V X →
        ∃ p t H, M.mem p X ∧ KPair_d M p one t ∧ KPair_d M t a V ∧
          M.mem H C ∧ Rd_entry_d a H G ∧ Rd_entry_d a H F ∧ (M.mem p A ↔ M.mem V H) ∧
          (M.mem V H ↔ (∀ s, M.mem s V → Fn0_d n κ s) ∧ ∃ V', Rd_entry_d V V' j ∧ M.mem a V') := by
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) source
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) target
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa source).1
  have tc := v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank
  have ωC := tc κ (tc ξ ξC κ κξ) ω (ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty crit)
  have sub := oL.transitive ξ ξL
  obtain_dep ⟨G, graph, restriction, short⟩ := momega_top_restriction_l Z hw family sub
  have gC := momega_short_graph_rank_mem_l Z hw (oL.mem ξL) κξ rank limit ωC ξC graph short
  have factor := sharp4MOmega_top_factor_l Z oa ob source target sourceCode emb crit bound derived family
    system limitModel
  obtain ⟨_, length⟩ := sharp4MOmega_top_length_l Z hw oa ob source target emb crit oL (sub κ κξ) bound
    sourceCode family system limitModel model elem factor
  obtain_dep ⟨b, d, N, i, e, κ', realize, hc, fix, cp⟩ :=
    sharp4MOmega_top_cutpoint_l Z hw tx ty emb crit length oL ξL cut
  refine ⟨G, b, d, N, i, e, κ', gC, tx C cX G gC, graph, restriction, short, realize, hc, fix, cp, ?_⟩
  intro n a V hn ha vX
  obtain_dep ⟨H, aH⟩ := short.total n a hn ha
  have old := (restriction.entry_l.mp aH).2
  have haL := ha.mono_target_l sub
  have support : M.MemberSubset ξ X := tx ξ (tx C cX ξ ξC)
  have aX := rd_finite_seq_mem_l Z hw cl oneX hn (fn0_function_l (ZF.modelsKP Z) (ha.mono_target_l support))
  obtain_dep ⟨t, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total a V
  have tX := cl .opair a V a aX vX aX t (rd_opair_value_l Z.1 pair)
  obtain_dep ⟨p, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total one t
  have pX := cl .opair one t one oneX tX oneX p (rd_opair_value_l Z.1 tag)
  have mark := active.measure_l ne family old pX aX vX tag pair
  obtain_dep ⟨_, m, D, hm, space, measure⟩ := (derived.2.2 a H).mp old
  have eq := hm.domain_eq_l Z.1 haL
  subst m
  refine ⟨p, t, H, pX, tag, pair, (rd_entry_transitive_l tc gC aH).2, aH, old, mark, ?_⟩
  exact (measure V).trans (and_congr
    ⟨fun h s hs => (space s).mp (h s hs), fun h s hs => (space s).mpr (h s hs)⟩ Iff.rfl)

/-- 完成行与规范顶截在同一秩窗给出同一张短图，原行的 Jensen 索引用于壳的请求。 -/
theoremₛ sharp4MOmega_top_cut_completed_row_l
    {ω κ ξ L X F S i E r l H μ δ C V G j s ξ₀ : M.Domain}
    (range : V_d (kp_pair_l (ZF.modelsKP Z)) δ C) (limit : M.IsLimitOrdinal δ) (ξC : M.mem ξ C) (gC : M.mem G C)
    (graph : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) G) (short : Em_source_d ω κ ξ X G)
    (restriction : Momega_support_cut_d ω ξ F G) (ξL : M.MemberSubset ξ L)
    (topFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) i) (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) i κ L S F)
    (sr : M.PairMember (kp_pair_l (ZF.modelsKP Z)) s r j) (ss : M.PairMember (kp_pair_l (ZF.modelsKP Z)) ξ₀ ξ j) (rE : M.mem r E)
    (row : Rd_triple_d r l κ H) (ol : M.IsOrdinal l) (ξl : M.mem ξ l) (κξ : M.mem κ ξ)
    (full : Ex_short_d (kp_pair_l (ZF.modelsKP Z)) ω κ μ H) (ξμ : M.MemberSubset ξ μ) (code : ∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C V)
    (seed : Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ξ C i H) :
    Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V r ξ G ∧ Momega_source_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω E κ L F C V j s ξ₀ := by
  have tc := v_transitive_l (kp_pair_l (ZF.modelsKP Z)) range
  have ωC := tc κ (tc ξ ξC κ κξ) ω full.uncountable
  obtain_dep ⟨G', application, entries⟩ := ex_restrict_l Z full (ol.mem ξl) κξ ξμ
  have family' := application.measures.source_l (ZF.modelsKP Z) (fun _ D _ _ => ZF.exists_powerSet Z D) X
  have g'C := momega_short_graph_rank_mem_l Z full.omega (ol.mem ξl) κξ range limit ωC ξC
    application.graph.1 family'
  have agree := seed.agreement_l Z topFn top ξL
  have value {n a A B} (hn : M.mem n ω) (ha : Fn0_d n ξ a)
      (aA : Rd_entry_d a A G) (aB : Rd_entry_d a B G') : A = B := by
    have aC := (rd_entry_transitive_l tc gC aA).2
    have bC := (rd_entry_transitive_l tc g'C aB).2
    have read {T} (tC : M.mem T C) : M.mem T A ↔ M.mem T B :=
      (agree n a T A hn ha tC (restriction.entry_l.mp aA).2).trans ⟨fun ⟨Q, aq, hit⟩ =>
        family'.function a Q B ((entries a Q).mpr ⟨⟨n, hn, ha⟩, aq⟩) aB ▸ hit,
        fun hit => ⟨B, ((entries a B).mp aB).2, hit⟩⟩
    exact Z.1.eq_of_same_members A B fun T =>
      ⟨fun hit => (read (tc A aC T hit)).mp hit, fun hit => (read (tc B bC T hit)).mpr hit⟩
  have eq : G = G' := by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pg
      obtain_dep ⟨a, A, tag⟩ := graph p pg
      have aA : Rd_entry_d a A G := ⟨p, tag, pg⟩
      obtain_dep ⟨⟨n, hn, ha⟩, _⟩ := restriction.entry_l.mp aA
      obtain_dep ⟨B, aB⟩ := family'.total n a hn ha
      have same := value hn ha aA aB
      obtain_dep ⟨p', tag', pg'⟩ := aB
      have pair : KPair_d M p' a A := same.symm ▸ tag'
      exact kpair_unique_l M Z.1 pair tag ▸ pg'
    · intro pg'
      obtain_dep ⟨a, B, tag'⟩ := application.graph.1 p pg'
      have aB : Rd_entry_d a B G' := ⟨p, tag', pg'⟩
      obtain_dep ⟨⟨n, hn, ha⟩, _⟩ := (entries a B).mp aB
      obtain_dep ⟨A, aA⟩ := short.total n a hn ha
      have same := value hn ha aA aB
      obtain_dep ⟨p', tag, pg⟩ := aA
      have pair : KPair_d M p' a B := same ▸ tag
      exact kpair_unique_l M Z.1 pair tag' ▸ pg
  have localShort : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω C V κ ξ G := eq.symm ▸ application.local_l Z range limit ξC g'C code
  have cut : Momega_support_cut_d ω ξ H G :=
    eq.symm ▸ Momega_support_cut_d.of_entries_l Z.1 application.graph.1 entries
  exact ⟨⟨l, κ, H, row, ol, ξl, cut, localShort⟩,
    ⟨r, l, ξ, H, G, sr, ss, rE, row, ol, ξl, ξL, localShort, cut, agree⟩⟩

end YesMetaZFC.SetTheory.InnerModel
