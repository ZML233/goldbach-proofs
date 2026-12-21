import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.GeneratorCodeUniqueness
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.InternalJensenCode
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.PureFormulaConstructibleCollapse

/-! # 实际构造内零锐锋项商的 Jensen 阶段 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

private theoremₛ sharp_collapse_carrier_eq_l {N : Structure.{u}} {X U : M.Domain}
    {nx : Nonempty {x // M.mem x X}} {nu : Nonempty {x // M.mem x U}}
    (ext : Extensional M) (wf : WellFounded M.mem)
    (trX : M.TransitiveSet X) (trU : M.TransitiveSet U)
    (f : N.Domain → (rt_model_l X nx).Domain) (g : N.Domain → (rt_model_l U nu).Domain)
    (ontoF : Function.Surjective f) (ontoG : Function.Surjective g)
    (memF : ∀ a b, N.mem a b ↔ (rt_model_l X nx).mem (f a) (f b))
    (memG : ∀ a b, N.mem a b ↔ (rt_model_l U nu).mem (g a) (g b)) :
    X = U := by
  have fixed (x : M.Domain) : ∀ a : N.Domain, (f a).val = x → (g a).val = x := by
    induction x using wf.induction with
    | h x ih =>
      intro a ax
      apply ext.eq_of_same_members
      intro y
      constructor
      · intro ya
        obtain ⟨b, bg⟩ := ontoG (⟨y, trU (g a).val (g a).property y ya⟩ : (rt_model_l U nu).Domain)
        have byG : (g b).val = y := congrArg Subtype.val bg
        have ba : N.mem b a := (memG b a).mpr (show M.mem (g b).val (g a).val from byG.symm ▸ ya)
        have fy : M.mem (f b).val x := ax ▸ (show M.mem (f b).val (f a).val from (memF b a).mp ba)
        exact ((ih (f b).val fy b rfl).symm.trans byG) ▸ fy
      · intro yx
        have ya : M.mem y (f a).val := ax.symm ▸ yx
        obtain ⟨b, bf⟩ := ontoF (⟨y, trX (f a).val (f a).property y ya⟩ : (rt_model_l X nx).Domain)
        have byF : (f b).val = y := congrArg Subtype.val bf
        have ba : N.mem b a := (memF b a).mpr (show M.mem (f b).val (f a).val from byF.symm ▸ ya)
        exact ih y yx b byF ▸ (show M.mem (g b).val (g a).val from (memG b a).mp ba)
  apply ext.eq_of_same_members
  intro x
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := ontoF (⟨x, hx⟩ : (rt_model_l X nx).Domain)
    exact fixed x a (congrArg Subtype.val ha) ▸ (g a).property
  · intro hx
    obtain ⟨a, ha⟩ := ontoG (⟨x, hx⟩ : (rt_model_l U nu).Domain)
    have gx : (g a).val = x := congrArg Subtype.val ha
    have fx : (f a).val = x := (fixed (f a).val a rfl).symm.trans gx
    exact Eq.mp (congrArg (fun y : M.Domain => M.mem y X) fx) (f a).property

/-- At an ambient uncountable cardinal, the actual collapse in (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) yields the
same Jensen stage and pure real. Its internal enumeration and initial-segment
injections use the term-value graph constructed in (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))). -/
theoremₛ Sharp_measurable_source_m.constructible_jensen_stage_l {ω κ : M.Domain}
    (source : Sharp_measurable_source_m ZC ω κ) (wf : WellFounded M.mem)
    (height : ∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x)
    (d w α : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain) (dReal : d.val = source.real) (hw : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsOmega w)
    (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α.val) :
    ∃ U c R B H E : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain, ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsLimitOrdinal α ∧ Jh_value_d α U ∧
      Smem_d (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) c U R ∧ ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).MemberSubset H U ∧ ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).MemberSubset B U ∧ ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem B U ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) w c U B B H ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) w U R H d ∧
      ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) E α H ∧ ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) E α ∧
      ∀ β a ν, ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsLimitOrdinal β → ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).PairMember (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) β a E →
        ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) w ν → ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) β ν →
        ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) a ν := by
  have inj := sharp_l_val_inj_l (ZFC.models_zf_l ZC)
  have full := sharp_l_val_full_l (ZFC.models_zf_l ZC)
  have ew : w.val = ω := KP.kp_omega_image_eq_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) inj full hw source.omega
  subst ω
  have oa := card.1.1
  have inf : M.MemberSubset w.val α.val := oa.transitive w.val card.2
  have limit := ZF.infiniteCardinal_isLimitOrdinal (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) source.omega (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega)
    ⟨card.1, ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) inf⟩
  obtain_dep ⟨qM, _, bV, _, _, _, _, _, _, _, _, _, V, _, _, _, jV,
    _, _, _, _, _, _, _, _, nuV, j₀, bij₀, mem₀, _, _⟩ :=
    Sharp_measurable_source_m.stretch_internal_collapse_l ZC source wf oa inf
  have trV := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) jV.2
  have ext : Extensional qM.model := by
    refine ⟨fun x y same => bij₀.1 ?_⟩
    apply (rt_model_ext_l (ZFC.models_zf_l ZC).1 trV nuV).eq_of_same_members
    intro z
    obtain ⟨t, rfl⟩ := bij₀.2 z
    exact (mem₀ t x).symm.trans ((same t).trans (mem₀ t y))
  obtain_dep ⟨C, S, D, K₀, weak⟩ := source.weak
  obtain_dep ⟨Cf, Q, S₀, P, Tf, Af, Ff, family⟩ := source.family
  have cap := source.measure.ultra.1.1 source.H source.large
  have HX : M.MemberSubset source.H source.X := fun x hx => source.ordinals x (cap x hx)
  have hReal : L_d source.real := dReal ▸ d.property
  obtain_dep ⟨_, α₀, B, B₀, o, p, A, W, T, F, _, _, _, _, _, U, _, g,
    _, sameα, sameB, sameT, _, base, _, _, _, alphabet, words, terms,
    _, _, _, values, _, _, _, iso, values', nu, j, bij, mem, read⟩ :=
    source.code.constructible_collapse_l ZC hReal source.omega wf source.cardinal source.above
      source.layer.1 source.layer.2 source.cardinal.1 oa source.enumeration.1.1 source.increasing
      source.src weak source.empty HX cap family source.blueprint source.indiscernible qM ext
  have indexEq : α₀ = α := Subtype.ext sameα
  subst α₀
  have trU := iso.transitive
  have sameU := sharp_collapse_carrier_eq_l (ZFC.models_zf_l ZC).1 wf trV trU j₀ j bij₀.2 bij.2 mem₀ mem
  have layer : J_d bV U.val := sameU ▸ jV
  obtain_dep ⟨E, H, fn, range, sub, rows⟩ :=
    Bl_model_m.constructible_generator_graph_l (ZFC.models_zf_l ZC) qM j sameB sameT hw weak
      ((base source.B).mpr (Or.inr rfl)) alphabet words terms values read
  obtain_dep ⟨E', H', enum', normal', range', sub', rows', prefixCover, heights⟩ :=
    Sharp_measurable_source_m.generator_enumeration_l ZC source qM j oa inf height
      trU bij.2 mem base alphabet words terms values' read
  obtain_dep ⟨δ, cofinal, cut⟩ := heights limit
  have stage := sharp_em_jensen_layer_of_cardinal_enum_l ZC source.omega card layer
    enum'.1.1 normal' range' prefixCover cofinal cut
  have layer₀ := (l_jh_value_iff_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) α U).mpr stage
  have fn' := KP.kp_function_from_to_image_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) inj full fn
  have eqE : E.val = E' := fn'.1.1.eq_of_pairMember_iff (ZFC.models_zf_l ZC).1 enum'.1.1.1.1
    (fun i x => (rows i x).trans (rows' i x).symm)
  have sameRange : M.IsRangeOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H.val E' := eqE ▸ sharp_l_range_image_l (ZFC.models_zf_l ZC) fn.1.1 range
  have eqH : H.val = H' := sameRange.eq (ZFC.models_zf_l ZC).1 range'
  obtain ⟨enum, normal⟩ := sharp_l_enumeration_normal_l (ZFC.models_zf_l ZC) fn range (eqE.symm ▸ normal')
  obtain_dep ⟨c', R', src', point', ind', code'⟩ :=
    Sharp_measurable_source_m.generator_internal_code_l ZC source qM j wf oa inf trU bij.2 mem
      enum'.1.1 normal'.1 range' sub' rows'
  have point : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem B U := by
    change M.mem B.val U.val
    simpa only [sameB] using point'
  have empty (x : M.Domain) : ¬ M.mem x B.val := by
    simpa only [sameB] using source.empty x
  have ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) w.val c' U.val B.val B.val H.val := by
    simpa only [sameB, eqH] using ind'
  have code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) w.val U.val R' H.val d.val := by
    simpa only [eqH, dReal] using code'
  obtain_dep ⟨c, R, src, ind₀, code₀⟩ :=
    sharp_l_generator_code_l (ZFC.models_zf_l ZC) hw (fun x hx => inf x.val hx) fn range normal.1 sub point empty src' ind code
  have trX := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) source.layer.2
  have BX : M.MemberSubset source.B source.X := fun x hx => (source.empty x hx).elim
  have cover := source.cardinal.1.transitive w.val source.above
  have shorten := sharp_em_limit_support_of_measure_l (ZFC.models_zf_l ZC) source.src trX weak BX HX source.omega oa source.cardinal.1
    cap source.indiscernible family source.blueprint cover source.enumeration.1.1 source.increasing
    source.empty source.measure source.large qM
  have lim₀ := (KP.kp_limit_image_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) inj full (a := α)).mpr limit
  refine ⟨U, c, R, B, H, E, lim₀, layer₀, src, sub, fun x hx => (empty x.val hx).elim, point,
    ind₀, code₀, enum, normal, ?_⟩
  intro β a ν lim edge infinite bound
  obtain ⟨hi, coord⟩ := (rows β.val a.val).mp ((sharp_l_entry_iff_l (ZFC.models_zf_l ZC) β a E).mp edge)
  let i : {x // M.mem x α.val} := ⟨β.val, hi⟩
  have olim := (KP.kp_limit_image_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) ((Subtype.val : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain)) inj full).mp lim
  refine Bl_model_m.constructible_prefix_size_l (ZFC.models_zf_l ZC) qM j sameB sameT hw oa weak
    source.empty base alphabet words terms values read ?_ infinite bound
  intro x hx
  let y := j (qM.term (.gen (.inr i)))
  have xU := trU y.val y.property x (coord.symm ▸ hx)
  obtain ⟨z, hz⟩ := bij.2 (⟨x, xU⟩ : (rt_model_l U.val nu).Domain)
  obtain ⟨s, rfl⟩ := qM.onto z
  have sx : (j (qM.term s)).val = x := congrArg Subtype.val hz
  have below : qM.model.mem (qM.term s) (qM.term (.gen (.inr i))) :=
    (mem _ _).mpr (show M.mem (j (qM.term s)).val y.val from sx.symm ▸ coord.symm ▸ hx)
  obtain_dep ⟨t, supported, same⟩ := shorten i olim s below
  exact ⟨t, supported, (congrArg (fun r => (j r).val) same).trans sx⟩

end YesMetaZFC.SetTheory.InnerModel
