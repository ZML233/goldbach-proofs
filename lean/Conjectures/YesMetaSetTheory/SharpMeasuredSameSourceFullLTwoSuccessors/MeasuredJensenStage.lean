import Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors.GeneratorCardinalLayer
import Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors.GeneratorEnumeration
import Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors.MeasurableSuccessorGraph

/-! # 固定测度蓝图在不可数基数上的实际 Jensen 阶段 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 由原测度蓝图产生的商、同一个实际 Jensen 坍塌、后继图和生成元读法。 -/
structure Sharp_measurable_jensen_stage_m {ω κ : M.Domain}
    (source : Sharp_measurable_source_m ZC ω κ) (α : M.Domain) where
  cardinal : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α
  limit : M.IsLimitOrdinal α
  U : M.Domain
  layer : Jh_value_d α U
  quotient : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T source.Δ)
  nonempty : Nonempty ((fun a : M.Domain => {x : M.Domain // M.mem x a}) U)
  collapse : quotient.model.Domain → (rt_model_l U nonempty).Domain
  injective : Function.Injective collapse
  onto : Function.Surjective collapse
  member : ∀ x y, quotient.model.mem x y ↔ M.mem (collapse x).val (collapse y).val
  next : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α
  next_spec : ∀ i, M.SuccessorOf (next i).val i.val
  shift : quotient.model.Domain → quotient.model.Domain
  shift_elementary : Pe_d shift
  shift_action : ∀ t, shift (quotient.term t) = quotient.term (bl_rename_m (ZFC.models_zf_l ZC) next t)
  graph : M.Domain
  graph_fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) graph U U
  graph_read : ∀ x, Rd_entry_d (collapse x).val (collapse (shift x)).val graph
  generator_graph : M.Domain
  generator_range : M.Domain
  generator_graph_normal : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) generator_graph α
  generator_graph_range : M.IsRangeOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) generator_range generator_graph
  generator_range_cofinal : M.IsCofinalSubset generator_range α
  generator_graph_read : ∀ i x, Rd_entry_d i x generator_graph ↔
    ∃ hi : M.mem i α, (collapse (quotient.term (.gen (.inr ⟨i, hi⟩)))).val = x
  generator_ord : ∀ i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α, M.IsOrdinal (collapse (quotient.term (.gen (.inr i)))).val
  generator_inc : ∀ i j : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α, M.mem i.val j.val →
    M.mem (collapse (quotient.term (.gen (.inr i)))).val (collapse (quotient.term (.gen (.inr j)))).val
  generator_cofinal : ∀ x, M.mem x U → M.IsOrdinal x → ∃ i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α,
    M.IsLimitOrdinal i.val ∧ M.mem x (collapse (quotient.term (.gen (.inr i)))).val
  shorten : ∀ (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α), M.IsLimitOrdinal i.val → ∀ t : Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T,
    quotient.model.mem (quotient.term t) (quotient.term (.gen (.inr i))) →
    ∃ s : Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T, Bp_supported_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) i.val s ∧ quotient.term s = quotient.term t
  truth : ∀ (φ : Sharp_formula_instance_m (M := M) α) (z : (rt_model_l U nonempty).Domain),
    Sharp_formula_truth_d (ZFC.models_zf_l ZC) ω source.real φ.formula ↔
    (Definitional.Semantics.satisfies Semantics.interpretation) (⟨fun i => collapse (quotient.term (.gen (.inr (φ.names i)))), fun _ => z⟩ :
      Env (rt_model_l U nonempty) φ.arity) φ.formula

include ZC in
private theoremₛ sharp_stage_later_limit_l {ω α i : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α) (hi : M.mem i α) :
    ∃ j, M.mem j α ∧ M.mem i j ∧ M.IsLimitOrdinal j := by
  have oa := card.1.1
  have ow := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))
  obtain_dep ⟨ν, να, inf, iν, _⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) oa card.2 hi hi
  obtain_dep ⟨j, sum, _⟩ := ZF.ordinalAddition_existsUnique (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) i ow
  have lim := (ZF.ordinalAddition_isNormalOrdinalFunction (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (oa.mem hi)).limit_value
    (hw.isLimitOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))) sum
  obtain_dep ⟨zero, empty, zw⟩ := hw.1.1
  have ij := (ZF.ordinalAddition_mem_iff (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ow sum).mpr
    (Or.inr ⟨zero, zw, (ZF.ordinalAddition_zero_iff (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) empty).mpr rfl⟩)
  have jν := ZF.oa_omega_size_l (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hw inf iν sum
  have deny := ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) card.1 να
  have ja : M.mem j α := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) lim.1 oa with eq | lt | gt
    · exact (deny (eq ▸ jν)).elim
    · exact lt
    · obtain ⟨f, hf⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (lim.1.transitive α gt)
      obtain ⟨g, hg⟩ := jν
      exact (deny (ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hf hg)).elim
  exact ⟨j, ja, ij, lim⟩

/-- 同一个源产生全部不可数基数长度的阶段。每个载体为精确的 J_α，
    而每个实际序数都低于某个极限指标的生成元。 -/
theoremₛ Sharp_measurable_source_m.jensen_successor_stage_l {ω κ α : M.Domain}
    (source : Sharp_measurable_source_m ZC ω κ) (wf : WellFounded M.mem)
    (height : ∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x)
    (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α) :
    Nonempty (Sharp_measurable_jensen_stage_m ZC source α) := by
  have hw := source.omega
  have oa := card.1.1
  have infinite : M.MemberSubset ω α := oa.transitive ω card.2
  have limit := ZF.infiniteCardinal_isLimitOrdinal (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hw (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw)
    ⟨card.1, ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) infinite⟩
  obtain_dep ⟨qM, _, b, o, p, B₀, A, W, F, _, _, _, U, _, _, g,
    hU, base, alphabet, words, terms, _, _, values, _, nu, collapse, bij, member, read, truth,
    next, shift, graph, nextSpec, elementary, action, graphFn, graphRead⟩ :=
    Sharp_measurable_source_m.stretch_internal_successor_graph_l ZC source wf limit infinite
  let generator (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) := collapse (qM.term (.gen (.inr i)))
  have trU := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hU.2
  obtain_dep ⟨E, H, enum, normal, range, _, rows, prefixBounds, heights⟩ :=
    Sharp_measurable_source_m.generator_enumeration_l ZC source qM collapse oa infinite height
      trU bij.2 member base alphabet words terms values read
  obtain_dep ⟨δ, cofinal, cut⟩ := heights limit
  have layer := sharp_em_jensen_layer_of_cardinal_enum_l ZC hw card hU enum.1.1 normal range prefixBounds cofinal cut
  have cardinalCut := jh_uncountable_cardinal_height_l ZC hw card.1 card.2 layer
  have heightEq : δ = α := (ZFC.models_zf_l ZC).1.eq_of_same_members δ α fun x => (cut x).trans (cardinalCut x).symm
  have row (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) : Rd_entry_d i.val (generator i).val E :=
    (rows i.val (generator i).val).mpr ⟨i.property, rfl⟩
  have generatorOrd (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) : M.IsOrdinal (generator i).val :=
    normal.1.1.2 i.val i.property _ (row i)
  have generatorInc (i j : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (ij : M.mem i.val j.val) :
      M.mem (generator i).val (generator j).val :=
    normal.1.2 i.val i.property j.val j.property ij _ _ (row i) (row j)
  have generatorCofinal (x : M.Domain) (hx : M.mem x U) (ox : M.IsOrdinal x) :
      ∃ i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α, M.IsLimitOrdinal i.val ∧ M.mem x (generator i).val := by
    obtain ⟨y, hy, xy⟩ := (cofinal.2.2 x).mp ((cut x).mpr ⟨hx, ox⟩)
    obtain ⟨i, iy⟩ := (range y).mp hy
    obtain ⟨hi, same⟩ := (rows i y).mp iy
    obtain_dep ⟨j, hj, ij, lj⟩ := sharp_stage_later_limit_l ZC hw card hi
    let k : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α := ⟨j, hj⟩
    have yk : M.mem y (generator k).val := same ▸ generatorInc ⟨i, hi⟩ k ij
    exact ⟨k, lj, (generatorOrd k).transitive y yk x xy⟩
  obtain_dep ⟨_, _, _, _, weak⟩ := source.weak
  obtain_dep ⟨_, _, _, _, _, _, _, family⟩ := source.family
  have cap : M.MemberSubset source.H κ := source.measure.ultra.1.1 source.H source.large
  have HX : M.MemberSubset source.H source.X := fun x hx => source.ordinals x (cap x hx)
  have BX : M.MemberSubset source.B source.X := fun x hx => (source.empty x hx).elim
  have trX := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) source.layer.2
  have cover : M.MemberSubset ω κ := source.cardinal.1.transitive ω source.above
  have shorten := sharp_em_limit_support_of_measure_l (ZFC.models_zf_l ZC) source.src trX weak BX HX hw oa source.cardinal.1
    cap source.indiscernible family source.blueprint cover source.enumeration.1.1 source.increasing
    source.empty source.measure source.large qM
  exact ⟨{
    cardinal := card
    limit := limit
    U := U
    layer := layer
    quotient := qM
    nonempty := nu
    collapse := collapse
    injective := bij.1
    onto := bij.2
    member := member
    next := next
    next_spec := nextSpec
    shift := shift
    shift_elementary := elementary
    shift_action := action
    graph := graph
    graph_fn := graphFn
    graph_read := graphRead
    generator_graph := E
    generator_range := H
    generator_graph_normal := normal
    generator_graph_range := range
    generator_range_cofinal := heightEq ▸ cofinal
    generator_graph_read := rows
    generator_ord := generatorOrd
    generator_inc := generatorInc
    generator_cofinal := generatorCofinal
    shorten := shorten
    truth := truth
  }⟩

end YesMetaZFC.SetTheory.InnerModel
