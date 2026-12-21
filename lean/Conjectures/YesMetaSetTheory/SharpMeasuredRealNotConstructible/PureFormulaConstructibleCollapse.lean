import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.PureFormulaRowConstructible
import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.PureFormulaCollapseAbsoluteness

/-! # 原零锐锋蓝图在 L 的实际商坍塌 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- Assuming the same pure code is constructible, collapse the original
well-founded term relations using actual graphs in (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))). Both interpretations of
the carrier retain the original labels and words. -/
theoremₛ Sharp_pure_real_d.constructible_collapse_l
    {a ω θ κ α B H E c X R C S T D K J₀ Δ Cf Q S₀ P Tf A Ff real : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω X R H real) (hreal : L_d real)
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (above : M.mem ω θ)
    (ha : M.IsOrdinal a) (layer : Jh_value_d a X) (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D K)
    (empty : ∀ x, ¬ M.mem x B) (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Q S₀ P Tf J₀ A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J₀ Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H)
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ)) (ext : Extensional qM.model) :
    ∃ w α₀ b b₀ o p V W T₀ F EqRows MemRows q classes rel U f g : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain,
      w.val = ω ∧ α₀.val = α ∧ b.val = B ∧ T₀.val = T ∧ ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsOmega w ∧
      (∀ x, M.mem x b₀.val ↔ M.mem x B ∨ x = B) ∧
      Ep_alphabet_d α₀ b₀ V o p ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) w V W ∧ ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsCartesianProduct (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) F T₀ W ∧
      Ep_alphabet_d α b₀.val V.val o.val p.val ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω V.val W.val ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F.val T W.val ∧
      Qt_map_d F EqRows q classes ∧ Qt_relation_d MemRows q rel ∧ Wc_iso_d classes rel U f ∧ Fn0_d F U g ∧
      (∀ a x, Rd_entry_d a x g ↔ ∃ d, Rd_entry_d a d q ∧ Rd_entry_d d x f) ∧
      Qt_map_d F.val EqRows.val q.val classes.val ∧ Qt_relation_d MemRows.val q.val rel.val ∧
      Wc_iso_d classes.val rel.val U.val f.val ∧ Fn0_d F.val U.val g.val ∧
      ∃ nu : Nonempty {x // M.mem x U.val},
      ∃ j : qM.model.Domain → (rt_model_l U.val nu).Domain,
        (Function.Injective j ∧ Function.Surjective j) ∧
        (∀ x y, qM.model.mem x y ↔ (rt_model_l U.val nu).mem (j x) (j y)) ∧
        ∀ a l v s, M.mem a F.val → KPair_d M a l v → Bl_code_d (ZFC.models_zf_l ZC) o.val p.val l v s →
          Rd_entry_d a (j (qM.term s)).val g.val := by
  obtainₛ B₀, base := ⟪B ∪ {B}⟫
  have BX : M.MemberSubset B X := fun x hx => (empty x hx).elim
  have BX₀ : M.MemberSubset B₀ X := fun x hx =>
    ((base x).mp hx).elim (BX x) (fun h => h.symm ▸ weak.point)
  have BB₀ : M.MemberSubset B B₀ := fun x hx => (base x).mpr (Or.inl hx)
  have bB : M.mem B B₀ := (base B).mpr (Or.inr rfl)
  have tr := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) layer
  obtain_dep ⟨_, o, p, tags, oω, pω⟩ := ep_alphabet_l (ZFC.models_zf_l ZC) (B := B) hw
  obtain_dep ⟨V, W, F, ranked, β, rank, abc, words, terms, rankRead, _, rk, down⟩ :=
    bl_rank_l ZC hw card above oa en inc BX₀ HX weak tags.distinct
  obtainₛ EqOut, eqOuter, eqRead := ⟪s, t ∈ F | Bl_equal_d(ω, c, X, B, o, p, H, s, t)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
  obtainₛ MemOut, memOuter, memRead := ⟪s, t ∈ F | Bl_edge_d(ω, c, X, B, o, p, H, s, t)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
  obtain_dep ⟨w, α₀, b, b₀, o₀, p₀, V₀, W₀, T₀, F₀, d, G, EqRows, MemRows,
      sameω, sameα, sameB, sameB₀, sameO, sameP, sameV, sameW, sameT, sameF, _, hwL,
      alphabet₀, words₀, terms₀, table, rows, eqQuery, memQuery⟩ :=
    code.constructible_rows_l ZC hreal hw wf card above ha layer ord oa en inc
      src weak empty HX cap family bp ind base oω pω abc words terms eqRead memRead
  subst F
  let Row (a : {a // M.mem a F₀.val}) (s : Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) :=
    ∃ l v, KPair_d M a.val l v ∧ Bl_row_read_d (ZFC.models_zf_l ZC) ω c X B α T K H o p l v s
  have standard := (std_omega_acc_iff_l (ZF.modelsKP (ZFC.models_zf_l ZC)) hw).mp (wf.apply ω)
  have decode (a : {a // M.mem a F₀.val}) : ∃ s, Row a s := by
    obtain_dep ⟨l, hl, v, hv, pair⟩ := (terms a.val).mp a.property
    obtain_dep ⟨s, hs⟩ := bl_row_decode_l (ZFC.models_zf_l ZC) hw src tr weak BX HX abc
      (fun x hx => (base x).mp hx) standard words hl hv
    exact ⟨s, l, v, pair, hs⟩
  have encode (s : Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) : ∃ a, Row a s := by
    obtain_dep ⟨a, l, v, ha, pair, hc⟩ := bl_code_l (ZFC.models_zf_l ZC) hw oa weak abc bB BB₀ words terms s
    exact ⟨⟨a, ha⟩, l, v, pair, hc.row_read_l (ZFC.models_zf_l ZC) hw tags.distinct src tr weak BX HX⟩
  have atoms {a b : {a // M.mem a F₀.val}} {s t} (as : Row a s) (bt : Row b t) :
      (Rd_entry_d a.val b.val EqOut ↔ Bp_eq_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ s t) ∧
      (Rd_entry_d a.val b.val MemOut ↔ Bp_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ s t) := by
    obtain_dep ⟨l, w, al, ls⟩ := as
    obtain_dep ⟨k, v, bk, kt⟩ := bt
    obtain_dep ⟨l', hl, w', hw', al'⟩ := (terms a.val).mp a.property
    obtain_dep ⟨k', hk, v', hv', bk'⟩ := (terms b.val).mp b.property
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M al' al
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M bk' bk
    obtain ⟨eq, mem⟩ := bl_rows_atoms_l ZC hw card above ord oa en inc src tr weak BX HX cap
      family bp ind abc BX₀ words al bk hl hk hw' hv' ls kt
    exact ⟨(eqRead a.val b.val).trans ((and_iff_right a.property).trans ((and_iff_right b.property).trans eq)),
      (memRead a.val b.val).trans ((and_iff_right a.property).trans ((and_iff_right b.property).trans mem))⟩
  obtain_dep ⟨Pβ, wp, memβ⟩ := wf_membership_l (ZFC.models_zf_l ZC) β
  have wfRel : Wf_rel_d F₀.val MemOut := wf_of_map_l (ZFC.models_zf_l ZC) wp rk (fun a b x y ab ax by₀ =>
    (memβ x y).mpr ⟨(rk.bound_l ax).2, (rk.bound_l by₀).2,
      down a b x y ((rankRead a b).mpr ((memRead a b).mp ab)) ax by₀⟩)
  obtain_dep ⟨sameEq, sameMem, _, _, _, q, classes, rel, U, f, g,
      qt, rel₀, iso, fn, graph, qt', rel', iso', fn', graph', nu, j, bij, reads, value⟩ :=
    qM.internal_collapse_constructible_l (ZFC.models_zf_l ZC) ext rows.eq_relation rows.mem_relation eqOuter memOuter
      eqQuery memQuery Row decode encode (fun as bt => (atoms as bt).1) (fun as bt => (atoms as bt).2) wfRel
  have input : ∀ a l v s, M.mem a F₀.val → KPair_d M a l v → Bl_code_d (ZFC.models_zf_l ZC) o p l v s →
      Rd_entry_d a (j (qM.term s)).val g.val := fun a l v s ha pair hc =>
    value ⟨a, ha⟩ s ⟨l, v, pair, hc.row_read_l (ZFC.models_zf_l ZC) hw tags.distinct src tr weak BX HX⟩
  refine ⟨w, α₀, b, b₀, o₀, p₀, V₀, W₀, T₀, F₀, EqRows, MemRows, q, classes, rel, U, f, g,
    sameω, sameα, sameB, sameT, hwL, ?_, alphabet₀, words₀, terms₀, ?_, ?_, ?_,
    qt, rel₀, iso, fn, graph, ?_, ?_, iso', fn', nu, j, bij, reads, ?_⟩
  · simpa only [sameB₀] using base
  · simpa only [sameB₀, sameV, sameO, sameP] using abc
  · simpa only [sameV, sameW] using words
  · simpa only [sameW] using terms
  · exact sameEq.symm ▸ qt'
  · exact sameMem.symm ▸ rel'
  · simpa only [sameO, sameP] using input

end YesMetaZFC.SetTheory.InnerModel
