import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.MeasuredNamedTruth
import Conjectures.YesMetaSetTheory.SharpNormalSupportGroundHeight.NormalSupportGroundHeight
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.RelativeNamedFiniteReflection
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedInitialInclusion
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportGroundFixed
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedSupportLayer
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportSourceCut
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportSourceComparison
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportClassRead
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedLongClass
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportClassTail
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedLongTail
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportClassGround
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportClassDiagonal
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedSupportClass
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedCofinalInclusion

theorem Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω κ U a ℓ : M.Domain},
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z a
  ∀ (source : YesMetaZFC.SetTheory.InnerModel.Sharp_relative_measured_source_m Z ω κ U a),
    M.mem ω κ → M.IsLimitOrdinal ℓ →
    ∃ (β Y b j H : M.Domain)
      (inSource : YesMetaZFC.SetTheory.InnerModel.Ja_member_d a source.X)
      (inTarget : YesMetaZFC.SetTheory.InnerModel.Ja_member_d a Y)
      (name : M.mem a Y) (e : L.Domain → L.Domain),
    let T := YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ⟨⟨a, name⟩⟩
    let includeTarget (x : T.Domain) : L.Domain := ⟨x.val, inTarget.transitive_l Z x.property⟩
    YesMetaZFC.SetTheory.InnerModel.Ja_value_d a β Y ∧
    YesMetaZFC.SetTheory.InnerModel.Ra_height_d b Y ∧ M.MemberSubset ℓ b ∧
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d source.X Y j ∧
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ b j ∧
    (e ⟨source.X, inSource⟩).val = Y ∧
    (e ⟨κ, YesMetaZFC.SetTheory.InnerModel.ja_member_ordinal_l Z a source.limit.1⟩).val = b ∧
    YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) e ∧
    (∀ x : L.Domain, M.mem x.val source.X → e x = x) ∧
    YesMetaZFC.SetTheory.Pe_d (M := T) (N := L) includeTarget ∧
    (∀ (x : L.Domain) {y : M.Domain},
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val y j → (e x).val = y) ∧
    (∃ S G R q f Y' d J t X' c A k : M.Domain,
      YesMetaZFC.SetTheory.Fseq_space_d I ω κ S ∧
      YesMetaZFC.SetTheory.LargeCardinal.Nm_stage_d Z ω ℓ U G R q f Y' d J ∧
      YesMetaZFC.SetTheory.LargeCardinal.Nm_term_d Z ω ℓ G t ∧
      YesMetaZFC.SetTheory.LargeCardinal.Nm_ground_term_d S source.H t ∧
      YesMetaZFC.SetTheory.LargeCardinal.Nm_stage_value_d q f t H ∧
      M.mem source.H X' ∧ M.TransitiveSet X' ∧ M.TransitiveSet Y' ∧
      M.IsFunctionSpace I G S X' ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I c X' A ∧ YesMetaZFC.SetTheory.Internal.Smem_d I d Y' J ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X' Y' k ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d source.H H k ∧
      (∀ x u y, M.mem x X' → YesMetaZFC.SetTheory.LargeCardinal.Nm_term_d Z ω ℓ G u →
        YesMetaZFC.SetTheory.LargeCardinal.Nm_ground_term_d S x u →
        (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y k ↔
          YesMetaZFC.SetTheory.LargeCardinal.Nm_stage_value_d q f u y)) ∧
      (∀ u, YesMetaZFC.SetTheory.LargeCardinal.Nm_term_d Z ω ℓ G u →
        ∃ y, M.mem y Y' ∧ YesMetaZFC.SetTheory.LargeCardinal.Nm_stage_value_d q f u y) ∧
      (∀ y, M.mem y Y' →
        ∃ u, YesMetaZFC.SetTheory.LargeCardinal.Nm_term_d Z ω ℓ G u ∧
          YesMetaZFC.SetTheory.LargeCardinal.Nm_stage_value_d q f u y)) ∧
    M.MemberSubset H Y ∧
    (∀ i, M.mem i ℓ → ∃ x, M.mem x H ∧ ¬ M.mem x i) ∧
    (∀ {n : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n), p.FreeClosed →
      ∃ len q l F r num bit : M.Domain,
        YesMetaZFC.SetTheory.Internal.Num_d n len ∧
        YesMetaZFC.SetTheory.Internal.Sformula_d I ω q l F r ∧
        YesMetaZFC.SetTheory.Internal.Sc_num_d I ω q num ∧
        YesMetaZFC.SetTheory.Oc_pair_d I num len bit ∧ M.mem bit ω ∧
        ∀ g : Fin n → T.Domain, (∀ i, M.mem (g i).val H) →
          (∀ i j, i < j → M.mem (g i).val (g j).val) →
          (M.mem bit source.D ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
            (fun x : L.Domain => M.mem x.val a)
            (YesMetaZFC.SetTheory.image_env_l (M := T) (N := L) includeTarget
              ⟨g, fun _ => ⟨a, name⟩⟩) p)) := by
  intro M C ω κ U a ℓ Z I L source above lim
  obtain ⟨target⟩ := source.long_named_layer_l C above lim
  let nx : Nonempty {x : M.Domain // M.mem x source.X} := ⟨⟨a, source.name_mem⟩⟩
  let ny : Nonempty {x : M.Domain // M.mem x target.carrier} := ⟨⟨a, target.name_mem⟩⟩
  obtain ⟨e, elementary, fixed, _, rows⟩ := source.support_class_shift_l C above lim
  have included : YesMetaZFC.SetTheory.Pe_d
      (YesMetaZFC.SetTheory.InnerModel.sharp_named_layer_class_map_l Z target.target_in_class_l (nx := ny)) := by
    intro arity φ closed ρ
    exact target.target_class_elementary_l above lim (ny := ny) (n := arity) φ closed ρ
  let query : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula 0 := .truth
  have cquery : query.FreeClosed := by trivial
  obtain ⟨H, _, _, _, _, _, _, _, originalImage, inside, seeds, _⟩ :=
    target.read_support_tail_class_l above lim (nx := nx) (ny := ny) query cquery
  obtain ⟨support, Hrow⟩ := originalImage
  have live := support.elementary.1.1.input_mem_of_pairMember Hrow
  obtain ⟨t, term, constant⟩ := YesMetaZFC.SetTheory.LargeCardinal.nm_ground_term_l
    Z (ℓ := ℓ) source.omega support.functionSpace live
  have value := (support.ground source.H t H live term constant).mp Hrow
  have card := YesMetaZFC.SetTheory.LargeCardinal.ed_cardinal_l I Z source.limit.1
    source.measure.ultra source.measure.nonprincipal source.measure.complete
  refine ⟨target.index, target.carrier, target.criticalImage, target.graph, H,
    source.in_class_l Z, target.target_in_class_l, target.name_mem, e, target.layer, target.height,
    target.covers, target.layer_row, target.critical_row,
    rows target ⟨source.X, source.in_class_l Z⟩ target.layer_row,
    rows target ⟨κ, YesMetaZFC.SetTheory.InnerModel.ja_member_ordinal_l Z a source.limit.1⟩ target.critical_row,
    elementary, fixed, included, rows target,
    ⟨support.samples, support.functions, support.diagonal, support.projection, support.collapse,
      support.target, support.targetCode, support.targetRelation, t, support.source, support.sourceCode,
      support.sourceRelation, support.graph, support.space, support.stage, term, constant, value,
      live, support.source_transitive_l, support.target_transitive, support.functionSpace,
      support.source_model, support.target_model, support.elementary, Hrow, support.ground,
      fun _ ht => support.value_l ht, fun _ hy => support.term_l hy⟩,
    inside, seeds, ?_⟩
  intro n p closed
  obtain ⟨H', len, q, l, F, r, num, bit, image, _, _, arity, formulaCode, number, pair, nat, read⟩ :=
    target.read_support_tail_class_l above lim (nx := nx) (ny := ny) p closed
  have same : H' = H := YesMetaZFC.SetTheory.LargeCardinal.nm_class_image_ground_agrees_l
    C source.omega card above lim source.measure support.space support.functionSpace
    support.source_transitive_l support.target_transitive support.target_model support.equalRows
    support.stage support.ground live image Hrow
  refine ⟨len, q, l, F, r, num, bit, arity, formulaCode, number, pair, nat, ?_⟩
  intro g inH ordered
  have inImage : ∀ i, M.mem (g i).val H' := fun i => same.symm ▸ inH i
  exact read g inImage ordered
