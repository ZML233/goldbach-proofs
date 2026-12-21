import Conjectures.YesMetaSetTheory.SharpMeasurableSourceAtCardinal.PureFormulaMeasurableHeight
import Conjectures.YesMetaSetTheory.SharpMeasuredFullLExplicitClubGenerators.MeasuredJensenGenerators

theorem Conjectures.YesMetaSetTheory.SharpMeasuredFullLExplicitClubGenerators :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
    {ω κ : M.Domain} (source : YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m ZC ω κ)
    (wf : WellFounded M.mem)
    (height : ∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let L := YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let ordinalNames := {i : M.Domain // M.IsOrdinal i}
  let cardinalIndices := {a : M.Domain // M.IsUncountableCardinal I ω a}
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∃ (j : L.Domain → L.Domain) (g : ordinalNames → L.Domain) (critical : L.Domain)
    (U F E H : cardinalIndices → M.Domain),
    let generator := fun i x : M.Domain => ∃ oi : M.IsOrdinal i, (g ⟨i, oi⟩).val = x
    YesMetaZFC.SetTheory.Pe_d j ∧
    M.IsOrdinal critical.val ∧ M.mem critical.val (j critical).val ∧
    (∀ x : L.Domain, M.mem x.val critical.val → j x = x) ∧
    (∀ i k : ordinalNames, M.SuccessorOf k.val i.val → j (g i) = g k) ∧
    (∀ {n : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 0 n),
      φ.FreeClosed → ∀ a : Fin n → ordinalNames,
        (∀ i k, i < k → M.mem (a i).val (a k).val) → ∀ z : L.Domain,
        YesMetaZFC.SetTheory.InnerModel.Sharp_formula_truth_d Z ω source.real φ ↔
          YesMetaZFC.SetTheory.Definitional.Semantics.satisfies
            YesMetaZFC.SetTheory.Definitional.Project.Semantics.interpretation
            (⟨fun i => g (a i), fun _ => z⟩ : YesMetaZFC.SetTheory.Env L n) φ) ∧
    M.IsNormalOrdinalFunction generator ∧
    (∀ a : cardinalIndices, YesMetaZFC.SetTheory.InnerModel.Jh_value_d a.val (U a) ∧
      M.IsSetFunctionFromTo I (F a) (U a) (U a) ∧
      (∀ (x : L.Domain) y, M.mem x.val (U a) → (entry x.val y (F a) ↔ y = (j x).val)) ∧
      M.IsNormalOrdinalSequence I (E a) a.val ∧ M.IsRangeOf I (H a) (E a) ∧
      (∀ i x, entry i x (E a) ↔ M.mem i a.val ∧ generator i x) ∧
      (∀ x, M.mem x (H a) ↔ M.mem x a.val ∧ ∃ i, generator i x) ∧
      (((∀ x, M.mem x (H a) → M.mem x a.val) ∧
        (∀ α, M.mem α a.val →
          ((∃ x, M.mem x α ∧ M.mem x (H a)) ∧
            (∀ b, M.mem b α → ∃ x, M.mem x α ∧ M.mem b x ∧ M.mem x (H a))) →
          M.mem α (H a))) ∧
        (∀ b, M.mem b a.val → ∃ x, M.mem x (H a) ∧ M.mem b x))) ∧
    (∀ δ : M.Domain, M.IsOrdinal δ → ∃ (a : cardinalIndices) (f : M.Domain),
      M.mem δ a.val ∧ M.IsRestrictionOf I f (E a) δ ∧ M.IsSequenceOfLength I f δ ∧
      ∀ i x, entry i x f ↔ M.mem i δ ∧ generator i x) ∧
    (∀ δ x : M.Domain, M.IsLimitOrdinal δ → generator δ x → ∃ (a : cardinalIndices) (f K : M.Domain),
      M.mem δ a.val ∧ M.IsRestrictionOf I f (E a) δ ∧ M.IsRangeOf I K f ∧ M.IsUnionOf x K ∧
      ∀ i y, entry i y f ↔ M.mem i δ ∧ generator i y) ∧
    ((∀ x : M.Domain, M.IsOrdinal x → ∃ y, M.mem x y ∧ ∃ i, generator i y) ∧
      (∀ δ : M.Domain, M.IsLimitOrdinal δ →
        (∀ x, M.mem x δ → ∃ y, M.mem y δ ∧ M.mem x y ∧ ∃ i, generator i y) →
        ∃ i, generator i δ)) := by
  intro M ZC ω κ source wf height
  obtain ⟨shift⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m.full_l_successor_l ZC source wf height
  refine ⟨shift.map, shift.generator, shift.critical, fun a => (shift.stages a).U,
    fun a => (shift.stages a).graph, fun a => (shift.stages a).generator_graph,
    fun a => (shift.stages a).generator_range, shift.elementary, shift.critical_ordinal,
    shift.critical_move, shift.critical_fixed, shift.successor, shift.truth, shift.generator_normal_l,
    ?_, fun δ ord => shift.generator_initial_graph_l ord,
    fun δ x lim value => shift.generator_limit_graph_l lim value, shift.generator_range_club_l⟩
  intro a
  let stage := shift.stages a
  refine ⟨stage.layer, stage.graph_fn, ?_, stage.generator_graph_normal, stage.generator_graph_range,
    shift.generator_graph_read_l a, shift.generator_stage_range_l a, ?_⟩
  · intro x y hx
    let localX : (shift.stages a).model.Domain := ⟨x.val, hx⟩
    have localValue : localX.val = x.val := rfl
    have samePoint : (shift.stages a).into_l localX = x := Subtype.ext localValue
    have mapValue : (shift.map ((shift.stages a).into_l localX)).val = (shift.map x).val :=
      congrArg (fun point => (shift.map point).val) samePoint
    let readAt (value : M.Domain) : Prop :=
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d value y (shift.stages a).graph
    have readValue : readAt localX.val = readAt x.val := congrArg readAt localValue
    have graphRead := shift.graph_read a localX y
    change readAt x.val ↔ y = (shift.map x).val
    exact ⟨fun row => (graphRead.mp (Eq.mpr readValue row)).trans mapValue,
      fun image => Eq.mp readValue (graphRead.mpr (image.trans mapValue.symm))⟩
  · have club := shift.generator_stage_club_l a
    exact ⟨⟨fun x hx => club.1.1 x hx, fun α hα hits => club.1.2 α hα ⟨hits.1, hits.2⟩⟩,
      fun b hb => club.2 b hb⟩
