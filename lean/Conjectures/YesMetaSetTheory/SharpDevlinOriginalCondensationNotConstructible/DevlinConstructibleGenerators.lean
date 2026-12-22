import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.InternalJensenEnumeration
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.PureFormulaConstructibleCollapse
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenStage

/-! # 原凝聚实数的构造内生成元图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC}

/-- 如果原凝聚实数属于 (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))，则原项商的构造内坍塌逐点与实际坍塌相同。
    由同一内部项值图得到阶段生成元枚举和极限坐标的内部基数界。 -/
theoremₛ Sharp_remarkable_jensen_stage_m.constructible_generator_prefix_size_l
    {ω κ : M.Domain} {source : Sharp_remarkable_source_m ZC ω κ} {α : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain}
    (stage : Sharp_remarkable_jensen_stage_m ZC source α.val)
    (wf : WellFounded M.mem) (hreal : L_d source.real)
    (w : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain) (hw : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsOmega w) :
    ∃ E H : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain, ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) E α H ∧
      ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) E α ∧ E.val = stage.generator_graph ∧
      ∀ β a ν, ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsLimitOrdinal β → ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).PairMember (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) β a E →
        ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) w ν → ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) β ν →
        ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) a ν := by
  have injective := sharp_l_val_inj_l (ZFC.models_zf_l ZC)
  have full := sharp_l_val_full_l (ZFC.models_zf_l ZC)
  have wVal : w.val = ω := KP.kp_omega_image_eq_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) injective full hw source.omega
  subst ω
  have ord := stage.cardinal.1.1
  have stageTransitive := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) stage.layer
  have ext : Extensional stage.quotient.model := by
    refine ⟨fun x y same => stage.injective ?_⟩
    apply (rt_model_ext_l (ZFC.models_zf_l ZC).1 stageTransitive stage.nonempty).eq_of_same_members
    intro z
    obtain ⟨t, rfl⟩ := stage.onto z
    exact (stage.member t x).symm.trans ((same t).trans (stage.member t y))
  obtain_dep ⟨Cf, Q, Sf, P, Tf, Af, Ff, family⟩ := source.family
  obtain_dep ⟨w₀, α₀, B, B₀, o, p, A, W, T, F, _, _, _, _, _, U, _, g,
    sameω, sameα, sameB, sameT, _, base, _, _, _, alphabet, words, terms,
    _, _, _, values, _, _, _, iso, _, nu, j, bij, mem, read⟩ :=
    source.code.constructible_collapse_l ZC hreal source.omega wf source.cardinal.1
      source.cardinal.2 source.layer.1 source.layer.2 source.cofinal.1.1 ord
      source.enumeration source.increasing source.src source.weak source.empty source.inside
      source.cofinal.2.1 family source.blueprint source.indiscernible stage.quotient ext
  have wEq : w₀ = w := Subtype.ext sameω
  subst w₀
  have indexEq : α₀ = α := Subtype.ext sameα
  subst α₀
  have collapseTransitive := iso.transitive
  have collapseMem (x y : stage.quotient.model.Domain) :
      stage.quotient.model.mem x y ↔ M.mem (j x).val (j y).val := mem x y
  have quotientWf : WellFounded stage.quotient.model.mem :=
    Subrelation.wf (fun {x y} h => (stage.member x y).mp h)
      (InvImage.wf (fun x => (stage.collapse x).val) wf)
  have sameValue (x : stage.quotient.model.Domain) : (j x).val = (stage.collapse x).val := by
    induction x using quotientWf.induction with
    | h x ih =>
      apply (ZFC.models_zf_l ZC).1.eq_of_same_members (j x).val (stage.collapse x).val
      intro y
      constructor
      · intro hy
        obtain ⟨v, hv⟩ := bij.2
          (⟨y, collapseTransitive _ (j x).property y hy⟩ : (rt_model_l U.val nu).Domain)
        have equal : (j v).val = y := congrArg Subtype.val hv
        have edge := (collapseMem v x).mpr (equal.symm ▸ hy)
        exact ((ih v edge).symm.trans equal) ▸ (stage.member v x).mp edge
      · intro hy
        obtain ⟨v, hv⟩ := stage.onto
          (⟨y, stageTransitive _ (stage.collapse x).property y hy⟩ :
            (rt_model_l stage.U stage.nonempty).Domain)
        have equal : (stage.collapse v).val = y := congrArg Subtype.val hv
        have edge := (stage.member v x).mpr (equal.symm ▸ hy)
        exact ((ih v edge).trans equal) ▸ (collapseMem v x).mp edge
  obtain_dep ⟨E, H, fn, range, _, rows⟩ :=
    Bl_model_m.constructible_generator_graph_l (ZFC.models_zf_l ZC) stage.quotient j sameB sameT hw source.weak
      ((base source.B).mpr (Or.inr rfl)) alphabet words terms values read
  have sameRows (i x : M.Domain) : Rd_entry_d i x E.val ↔ Rd_entry_d i x stage.generator_graph := by
    refine (rows i x).trans (Iff.trans ?_ (stage.generator_graph_read i x).symm)
    exact exists_congr fun hi => by
      rw [sameValue (stage.quotient.term (.gen (.inr ⟨i, hi⟩)))]
  have ambientFn := KP.kp_function_from_to_image_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) injective full fn
  have sameGraph : E.val = stage.generator_graph :=
    ambientFn.1.1.eq_of_pairMember_iff (ZFC.models_zf_l ZC).1 stage.generator_graph_normal.1.1.1.2.1.1 sameRows
  obtain ⟨_, normal⟩ := sharp_l_enumeration_normal_l (ZFC.models_zf_l ZC) fn range
    (sameGraph.symm ▸ stage.generator_graph_normal)
  refine ⟨E, H, fn, normal, sameGraph, ?_⟩
  intro β a ν lim edge infinite bound
  obtain ⟨hi, coord⟩ := (rows β.val a.val).mp ((sharp_l_entry_iff_l (ZFC.models_zf_l ZC) β a E).mp edge)
  let i : {x : M.Domain // M.mem x α.val} := ⟨β.val, hi⟩
  have ordinalLimit := (KP.kp_limit_image_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) injective full).mp lim
  refine Bl_model_m.constructible_prefix_size_l (ZFC.models_zf_l ZC) stage.quotient j sameB sameT hw ord
    source.weak source.empty base alphabet words terms values read ?_ infinite bound
  intro x hx
  let y := j (stage.quotient.term (.gen (.inr i)))
  have xU := collapseTransitive y.val y.property x (coord.symm ▸ hx)
  obtain ⟨z, hz⟩ := bij.2 (⟨x, xU⟩ : (rt_model_l U.val nu).Domain)
  obtain ⟨s, rfl⟩ := stage.quotient.onto z
  have sx : (j (stage.quotient.term s)).val = x := congrArg Subtype.val hz
  have below : stage.quotient.model.mem (stage.quotient.term s)
      (stage.quotient.term (.gen (.inr i))) :=
    (collapseMem _ _).mpr (show M.mem (j (stage.quotient.term s)).val y.val from
      sx.symm ▸ coord.symm ▸ hx)
  obtain_dep ⟨t, supported, same⟩ := stage.shorten i ordinalLimit s below
  exact ⟨t, supported, (congrArg (fun r => (j r).val) same).trans sx⟩

end YesMetaZFC.SetTheory.InnerModel
