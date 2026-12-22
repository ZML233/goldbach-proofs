import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCriticalOrbit.FiniteRelativeMeasuredSuccessorOrbit
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredExtendCriticalGraph.FiniteRelativeMeasuredSuccessorExtension

theorem Conjectures.YesMetaSetTheory.SharpFiniteMeasuredExtendCriticalGraph :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let criticalGraph (ω κ U δ R O : M.Domain)
      (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d (M := M) κ U) : Prop :=
    M.IsLimitOrdinal δ ∧ M.IsSetFunctionFromTo I R δ δ ∧
    (∀ x y, M.PairMember I x y R ↔
      M.mem x δ ∧ YesMetaZFC.SetTheory.LargeCardinal.Nu_diagonal_value_d Z measure.ultra x y) ∧
    M.IsSetFunctionFromTo I O ω δ ∧
    (∀ e, (∀ x, ¬ M.mem x e) → M.PairMember I e κ O) ∧
    (∀ i j x y, M.SuccessorOf j i → M.PairMember I i x O → M.PairMember I j y O →
      M.PairMember I x y R) ∧
    M.IsIncreasingOrdinalSequence I O ω ∧
    (∀ x, M.mem x δ → ∃ i y, M.PairMember I i y O ∧ M.mem x y)
  let readCode {ω κ U zero a D : M.Domain}
      {measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d (M := M) κ U}
      (edge : YesMetaZFC.SetTheory.InnerModel.Sharp_measured_successor_readback_m Z ω κ U zero a D measure)
      (O : M.Domain) {arity : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula arity) : Prop :=
    let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z a
    let name : L.Domain := ⟨a, YesMetaZFC.SetTheory.InnerModel.sharp_relative_em_real_in_l Z
      edge.agreement.short_source.omega edge.agreement.short_source.real⟩
    let leftOrbit : Nat → L.Domain := fun i =>
      Nat.rec (motive := fun _ => L.Domain)
        ⟨κ, YesMetaZFC.SetTheory.InnerModel.ja_member_ordinal_l Z a edge.agreement.short_source.limit.1⟩
        (fun _ x => edge.short_window.shift x) i
    let rightOrbit : Nat → L.Domain := fun i =>
      Nat.rec (motive := fun _ => L.Domain)
        ⟨κ, YesMetaZFC.SetTheory.InnerModel.ja_member_ordinal_l Z a edge.agreement.long_source.limit.1⟩
        (fun _ x => edge.long_window.shift x) i
    let leftTail : Nat → M.Domain := fun k =>
      Nat.rec (motive := fun _ => M.Domain) edge.agreement.short_source.H
        (fun _ x => edge.short_window.image x) k
    let rightTail : Nat → M.Domain := fun k =>
      Nat.rec (motive := fun _ => M.Domain) edge.agreement.long_source.H
        (fun _ x => edge.long_window.image x) k
    ∃ len q l P r num bit : M.Domain,
      YesMetaZFC.SetTheory.Internal.Num_d arity len ∧
      YesMetaZFC.SetTheory.Internal.Sformula_d I ω q l P r ∧
      YesMetaZFC.SetTheory.Internal.Sc_num_d I ω q num ∧
      YesMetaZFC.SetTheory.Oc_pair_d I num len bit ∧ M.mem bit ω ∧
      ∀ (index : Fin arity → M.Domain), (∀ i, M.mem (index i) ω) →
        (∀ i j, i < j → M.mem (index i) (index j)) →
        ∃ coord : Fin arity → L.Domain,
          (∀ i, M.PairMember I (index i) (coord i).val O) ∧
          (∀ i j, i < j → M.mem (coord i).val (coord j).val) ∧
          (∃ (k : Nat) (s : Fin arity → Fin k), ∀ i,
            coord i = leftOrbit (s i).val ∧ coord i = rightOrbit (s i).val ∧
            M.mem (coord i).val (leftTail k) ∧ M.mem (coord i).val (rightTail k)) ∧
          (M.mem bit D ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
            (fun x : L.Domain => M.mem x.val a) ⟨coord, fun _ => name⟩ p)
  ∀ {ω κ U zero A₀ n F s a δ R O : M.Domain}
    {measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d (M := M) κ U},
    YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCodeHistory_d I ω κ U zero A₀ n F →
    criticalGraph ω κ U δ R O measure →
    M.IsOmega ω → M.IsCardinal I κ → M.mem ω κ →
    (∀ x, ¬ M.mem x zero) → M.mem n ω → M.SuccessorOf n s →
    M.PairMember I s a F → WellFounded M.mem →
    ∃ m q G J D : M.Domain, M.SuccessorOf m n ∧ M.SuccessorOf q m ∧
      YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCodeHistory_d I ω κ U zero A₀ m G ∧
      YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCodeHistory_d I ω κ U zero A₀ q J ∧
      M.IsRestrictionOf I F G n ∧ M.IsRestrictionOf I G J m ∧
      M.PairMember I s a G ∧ M.PairMember I n D G ∧
      M.PairMember I s a J ∧ M.PairMember I n D J ∧
      ∃ edge : YesMetaZFC.SetTheory.InnerModel.Sharp_measured_successor_readback_m Z ω κ U zero a D measure,
        ∀ {arity : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula arity), p.FreeClosed →
          readCode edge O p := by
  intro M C Z I criticalGraph readCode ω κ U zero A₀ n F s a δ R O measure
  intro history graphFields hw card above empty nω last prior wf
  change M.IsLimitOrdinal δ ∧ M.IsSetFunctionFromTo I R δ δ ∧
    (∀ x y, M.PairMember I x y R ↔
      M.mem x δ ∧ YesMetaZFC.SetTheory.LargeCardinal.Nu_diagonal_value_d Z measure.ultra x y) ∧
    M.IsSetFunctionFromTo I O ω δ ∧
    (∀ e, (∀ x, ¬ M.mem x e) → M.PairMember I e κ O) ∧
    (∀ i j x y, M.SuccessorOf j i → M.PairMember I i x O → M.PairMember I j y O →
      M.PairMember I x y R) ∧ M.IsIncreasingOrdinalSequence I O ω ∧
    (∀ x, M.mem x δ → ∃ i y, M.PairMember I i y O ∧ M.mem x y) at graphFields
  obtain ⟨limit, restriction, diagonal, rows, start, step, increasing, cofinal⟩ := graphFields
  have orbit : YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCriticalGraph_d Z ω κ U δ R O measure :=
    ⟨limit, restriction, diagonal, rows, start, step, increasing, cofinal⟩
  obtain ⟨m, q, G, J, D, nextM, nextQ, middle, long, firstCut, secondCut,
    priorG, rowG, priorJ, rowJ, edge, read⟩ :=
    YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCodeHistory_d.extend_on_critical_graph_l
      C history orbit hw card above empty nω last prior wf
  refine ⟨m, q, G, J, D, nextM, nextQ, middle, long, firstCut, secondCut,
    priorG, rowG, priorJ, rowJ, edge, ?_⟩
  intro arity p closed
  change YesMetaZFC.SetTheory.InnerModel.Sharp_measured_graph_truth_d Z edge O p
  exact read p closed
