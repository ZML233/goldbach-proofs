import YesMetaZFC.SetTheory.Filter.Relative
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model
import Conjectures.YesMetaSetTheory.SharpJensenSkolemWitnesses.BlueprintLocalTruth
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaReal
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.MeasuredJensenTermHull
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.MeasuredJensenClassHull
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.DerivedConstructibleFilter
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.MeasuredJensenDerivedMeasure

theorem Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC) {ω κ : M.Domain},
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let L := YesMetaZFC.SetTheory.InnerModel.l_model_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let ordinalIndex := {i : M.Domain // M.IsOrdinal i}
  let Name := fun U : M.Domain => {v : M.Domain // M.mem v U}
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ (a X B c R D H E T J Δ real : M.Domain)
    (hw : M.IsOmega ω) (cardinal : M.IsCardinal I κ) (aboveOmega : M.mem ω κ)
    (sourceLayer : YesMetaZFC.SetTheory.InnerModel.J_d a X) (ordinals : M.MemberSubset κ X)
    (empty : ∀ v, ¬ M.mem v B) (sourceModel : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ D) (large : M.mem H D)
    (enumeration : M.IsSetBijectionFromTo I E κ H) (increasing : M.IsIncreasingOrdinalSequence I E κ)
    (indiscernible : YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B B H)
    (weak : ∃ C S Q F, YesMetaZFC.SetTheory.Internal.Wsk_d I ω c X B C S T Q F)
    (family : ∃ C Q S P T' A F, YesMetaZFC.SetTheory.Internal.Mc_family_d Kp ω κ c X B B C Q S P T' J A F)
    (blueprint : YesMetaZFC.SetTheory.Internal.Bp_set_d I ω c X B B H J Δ)
    (code : YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω X R H real)
    (wf : WellFounded M.mem) (height : ∀ v, M.mem v κ ↔ M.mem v X ∧ M.IsOrdinal v),
    ∃ (j : L.Domain → L.Domain) (k : L.Domain) (g : ordinalIndex → L.Domain),
      let generator := fun i v => ∃ oi : M.IsOrdinal i, (g ⟨i, oi⟩).val = v
      YesMetaZFC.SetTheory.Pe_d j ∧ M.IsOrdinal k.val ∧ L.mem k (j k) ∧
      (∀ v : L.Domain, L.mem v k → j v = v) ∧
      (∀ i, M.IsOrdinal (g i).val) ∧
      (∀ i i', M.mem i.val i'.val → M.mem (g i).val (g i').val) ∧
      (∀ v : L.Domain, M.IsOrdinal v.val → ∃ i, M.mem v.val (g i).val) ∧
      (∀ i i', M.SuccessorOf i'.val i.val → j (g i) = g i') ∧
      (∃ (P : L.Domain) (μ : M.Domain),
        L.IsPowerSetOf P k ∧ M.MemberSubset μ P.val ∧
        (∀ A : L.Domain, M.mem A.val μ ↔ L.mem A P ∧ L.mem k (j A)) ∧
        YesMetaZFC.SetTheory.FilterZF.Rel_ultra_d k.val P.val μ ∧
        ∀ A v, M.mem v k.val → M.IsSingletonOf A v → ¬ M.mem A μ) ∧
      ∀ (x : L.Domain) (γ : M.Domain), M.IsOrdinal γ →
        ∃ (α U F E₁ H₁ : M.Domain) (card : M.IsUncountableCardinal I ω α)
          (inh : Nonempty (Name U))
          (q : YesMetaZFC.SetTheory.Internal.Bl_model_m
            (YesMetaZFC.SetTheory.Internal.Bp_atom_d I ω B α T Δ))
          (collapse : q.model.Domain → (YesMetaZFC.SetTheory.InnerModel.rt_model_l U inh).Domain),
          let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l U inh
          let genAt := fun i : Name α => collapse (q.term (.gen (.inr i)))
          M.mem γ α ∧ YesMetaZFC.SetTheory.InnerModel.Jh_value_d α U ∧
          Function.Injective collapse ∧ Function.Surjective collapse ∧
          (∀ v w, q.model.mem v w ↔ M.mem (collapse v).val (collapse w).val) ∧
          M.IsSetFunctionFromTo I F U U ∧
          (∀ (v : L.Domain) (w : M.Domain),
            M.mem v.val U → (entry v.val w F ↔ w = (j v).val)) ∧
          M.IsNormalOrdinalSequence I E₁ α ∧ M.IsRangeOf I H₁ E₁ ∧
          (∀ i v, entry i v E₁ ↔ M.mem i α ∧ generator i v) ∧
          (∀ i : Name α, (g ⟨i.val, card.1.1.mem i.property⟩).val = (genAt i).val) ∧
          (∀ v, M.mem v H₁ ↔ M.mem v α ∧ ∃ i, generator i v) ∧
          ∃ (y : N.Domain) (b : List (Name α))
            (t : YesMetaZFC.SetTheory.Internal.Wt_term_m (Fin b.length)
              (YesMetaZFC.SetTheory.Internal.St_label_m I ω T))
            (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 0 (b.length + 1)),
            y.val = x.val ∧ b.Pairwise (fun i i' => M.mem i.val i'.val) ∧
            collapse (q.term (t.subst (fun i => .gen (.inr (b.get i))))) = y ∧
            (∀ i : Fin b.length,
              entry (b.get i).val (g ⟨(b.get i).val, card.1.1.mem (b.get i).property⟩).val E₁) ∧
            φ.FreeClosed ∧
            YesMetaZFC.SetTheory.Internal.St_unique_d φ (fun _ => y) (fun i => genAt (b.get i)) y ∧
            YesMetaZFC.SetTheory.Internal.St_unique_d φ (fun _ => x)
              (fun i => g ⟨(b.get i).val, card.1.1.mem (b.get i).property⟩) x ∧
            ∃ c' R', YesMetaZFC.SetTheory.Internal.Smem_d I c' U R' ∧ M.mem B U ∧
              YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c' U B B H₁ ∧
              YesMetaZFC.SetTheory.InnerModel.Sharp_pure_real_d I ω U R' H₁ real := by
  intro M ZC ω κ
  dsimp only
  intro a X B c R D H E T J Δ real hw cardinal aboveOmega sourceLayer ordinals empty sourceModel
    measure large enumeration increasing indiscernible weak family blueprint code wf height
  let source : YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m ZC ω κ := {
    a := a
    X := X
    B := B
    c := c
    R := R
    U := D
    H := H
    E := E
    T := T
    J := J
    Δ := Δ
    real := real
    omega := hw
    cardinal := cardinal
    above := aboveOmega
    layer := sourceLayer
    ordinals := ordinals
    empty := empty
    src := sourceModel
    measure := measure
    large := large
    enumeration := enumeration
    increasing := increasing
    indiscernible := indiscernible
    weak := weak
    family := family
    blueprint := blueprint
    code := code
  }
  obtain ⟨shift⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m.full_l_successor_l ZC source wf height
  obtain ⟨d, ultra, singletons⟩ := shift.derived_constructible_ultrafilter_l
  refine ⟨shift.map, shift.critical, shift.generator, shift.elementary, shift.critical_ordinal,
    shift.critical_move, shift.critical_fixed, shift.generator_ordinal, shift.generator_increasing,
    shift.generator_cofinal, shift.successor, ?_, ?_⟩
  · exact ⟨d.power, d.measure, d.power_spec, d.admissible, d.read, ultra, singletons⟩
  · intro x γ ord
    obtain ⟨index, y, b, t, φ, above, same, sorted, value, rows, range, closed, inStage, inL,
      c', R', stageModel, emptyInStage, indiscernibles, sameReal⟩ := shift.generator_hull_above_l wf x ord
    let stage := shift.stages index
    refine ⟨index.val, stage.U, stage.graph, stage.generator_graph, stage.generator_range,
      index.property, stage.nonempty, stage.quotient, stage.collapse, above, stage.layer,
      stage.injective, stage.onto, stage.member, stage.graph_fn, ?_, stage.generator_graph_normal,
      stage.generator_graph_range, shift.generator_graph_read_l index, ?_, range, ?_⟩
    · intro v w hv
      let localV : stage.model.Domain := ⟨v.val, hv⟩
      have h : (shift.stages index).into_l localV = v := Subtype.ext rfl
      exact (shift.graph_read index localV w).trans
        (Iff.of_eq (congrArg (fun b => w = (shift.map b).val) h))
    · intro i
      exact congrArg Subtype.val (shift.generator_read index i)
    · exact ⟨y, b, t, φ, congrArg Subtype.val same, sorted, value, rows, closed, inStage, inL,
        c', R', stageModel, emptyInStage, indiscernibles, sameReal⟩
