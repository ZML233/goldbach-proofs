import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableSource
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.GeneratorCardinalLayer
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.GeneratorEnumeration
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.InternalSuccessorGraph
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintSuccessorSquare

/-! # The actual Jensen stages of a remarkable cofinal realization -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- The original term quotient and its actual Jensen collapse, with the internal
    successor and generator graphs from the same term values. -/
structure Sharp_remarkable_jensen_stage_m {ω κ : M.Domain}
    (source : Sharp_remarkable_source_m ZC ω κ) (α : M.Domain) where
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
  prefix_cover : Sharp_em_prefix_cover_d (ZFC.models_zf_l ZC) ω α generator_graph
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
private theoremₛ sharp_remarkable_stage_later_limit_l {ω α i : M.Domain}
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

/-- Stretch the single remarkable realization to an uncountable cardinal. Regression
    bounds the earlier term supports, so the actual transitive collapse is exactly J_α. -/
theoremₛ Sharp_remarkable_source_m.jensen_successor_stage_l {ω κ α : M.Domain}
    (source : Sharp_remarkable_source_m ZC ω κ) (wf : WellFounded M.mem)
    (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω α) :
    Nonempty (Sharp_remarkable_jensen_stage_m ZC source α) := by
  have hw := source.omega
  have oa := card.1.1
  have infinite : M.MemberSubset ω α := oa.transitive ω card.2
  have limit := ZF.infiniteCardinal_isLimitOrdinal (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hw (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw)
    ⟨card.1, ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) infinite⟩
  obtain_dep ⟨Cf, Q, Sf, P, Tf, Af, Ff, family⟩ := source.family
  have ord := source.cofinal.1.1
  have cap := source.cofinal.2.1
  have BX : M.MemberSubset source.B source.X := fun x hx => (source.empty x hx).elim
  have trX := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) source.layer.2
  have witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := source.R) source.src.1.2.1) :=
    jh_smem_bl_witness_l (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) source.layer.1 source.layer.2 source.src
  obtain_dep ⟨qM, _, b, o, p, B₀, A, W, F, _, _, _, U, _, _, g,
    hU, base, alphabet, words, terms, _, _, values, _, nu, collapse, bij, member, read, truth⟩ :=
    Sharp_pure_real_d.stretch_internal_collapse_rows_l ZC source.code hw wf
      source.cardinal.1 source.cardinal.2 source.layer.1 source.layer.2 ord oa infinite
      source.enumeration source.increasing source.src source.weak BX source.inside source.ordinals cap
      family source.blueprint source.indiscernible
  let nx : Nonempty ((fun a : M.Domain => {x : M.Domain // M.mem x a}) source.X) := ⟨⟨source.B, source.weak.point⟩⟩
  let generator (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) := collapse (qM.term (.gen (.inr i)))
  have trU := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) hU.2
  have shorten := sharp_em_limit_support_of_tail_preservation_l (ZFC.models_zf_l ZC) source.src trX source.weak BX (nx := nx) source.inside
    hw oa ord cap source.indiscernible family source.blueprint source.cover source.enumeration
    source.increasing source.empty source.remarkable qM
  have codeRows a l w t (ha : M.mem a F) (al : KPair_d M a l w)
      (code : Bl_code_d (ZFC.models_zf_l ZC) o p l w t) : Rd_entry_d a (collapse (qM.term t)).val g :=
    read a l w t ha al (code.row_read_l (ZFC.models_zf_l ZC) hw alphabet.distinct source.src trX source.weak BX source.inside)
  obtain_dep ⟨E, H, enum, normal, range, _, rows, heights⟩ :=
    sharp_em_generator_enumeration_l ZC source.src trX source.weak BX source.inside hw oa ord
      source.ordinals cap source.indiscernible family source.blueprint source.cover source.enumeration
      source.increasing qM collapse infinite witness source.height source.cofinal trU bij.2 member
      base alphabet words terms values codeRows shorten
  have rowAt (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (x : M.Domain) (ix : Rd_entry_d i.val x E) : (generator i).val = x := by
    obtain ⟨_, equal⟩ := (rows i.val x).mp ix
    exact equal
  have prefixCover : Sharp_em_prefix_cover_d (ZFC.models_zf_l ZC) ω α E :=
    sharp_em_prefix_cover_l (ZFC.models_zf_l ZC) source.weak source.empty qM collapse bij.2 member trU base alphabet
      words terms values codeRows rowAt shorten
  obtain_dep ⟨δ, cofinal, cut⟩ := heights limit
  have layer := sharp_em_jensen_layer_of_cardinal_enum_l ZC hw card hU enum.1.1 normal range
    prefixCover cofinal cut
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
    obtain_dep ⟨j, hj, ij, lj⟩ := sharp_remarkable_stage_later_limit_l ZC hw card hi
    let k : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α := ⟨j, hj⟩
    have yk : M.mem y (generator k).val := same ▸ generatorInc ⟨i, hi⟩ k ij
    exact ⟨k, lj, (generatorOrd k).transitive y yk x xy⟩
  obtain_dep ⟨zero, hz⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) 0
  let seed : Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T :=
    .gen (.inr ⟨zero, infinite zero (num_mem_l (ZFC.models_zf_l ZC).1 hw hz)⟩)
  obtain_dep ⟨s, _, _, shift, _, next, _, _, _, elementary, _, _, action, _, _⟩ :=
    bl_stretch_successor_square_l (ZFC.models_zf_l ZC) source.src trX source.weak BX hw limit limit (fun _ h => h)
      ord source.ordinals source.inside cap source.indiscernible family source.blueprint source.cover
      source.enumeration source.increasing witness seed seed qM qM
  have standard := (std_omega_acc_iff_l (ZF.modelsKP (ZFC.models_zf_l ZC)) hw).mp (wf.apply ω)
  obtain_dep ⟨G, graphFn, graphRead⟩ := sharp_em_internal_successor_graph_l (ZFC.models_zf_l ZC) hw standard
    source.src trX source.weak BX source.inside base alphabet words terms qM collapse s next shift action
    read oa bij.1 bij.2 values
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
    next := s
    next_spec := next
    shift := shift
    shift_elementary := elementary
    shift_action := action
    graph := G
    graph_fn := graphFn
    graph_read := graphRead
    generator_graph := E
    generator_range := H
    generator_graph_normal := normal
    generator_graph_range := range
    generator_range_cofinal := heightEq ▸ cofinal
    prefix_cover := prefixCover
    generator_graph_read := rows
    generator_ord := generatorOrd
    generator_inc := generatorInc
    generator_cofinal := generatorCofinal
    shorten := shorten
    truth := truth
  }⟩

end YesMetaZFC.SetTheory.InnerModel
