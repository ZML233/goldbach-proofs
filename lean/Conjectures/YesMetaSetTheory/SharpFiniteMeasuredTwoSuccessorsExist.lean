import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCriticalOrbit.FiniteRelativeMeasuredSuccessorOrbit
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.PureFormulaMeasurableHeight
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredTwoSuccessorsExist.FiniteRelativeMeasuredCriticalGraph
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredTwoSuccessorsExist.FiniteRelativeMeasuredSuccessorGraphTruth
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredTwoSuccessorsExist.FiniteRelativeMeasuredSuccessorExistence

theorem Conjectures.YesMetaSetTheory.SharpFiniteMeasuredTwoSuccessorsExist :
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
  ∀ {ω κ : M.Domain}, M.IsOmega ω →
    YesMetaZFC.SetTheory.LargeCardinal.Measurable_d I κ → WellFounded M.mem →
    ∃ source : YesMetaZFC.SetTheory.InnerModel.Sharp_measurable_source_m C ω κ,
      source.a = κ ∧ (∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x) ∧
      M.IsCofinalSubset source.H κ ∧
      ∃ zero one two n m F G A₁ A₂ : M.Domain,
        (∀ x, ¬ M.mem x zero) ∧ M.SuccessorOf one zero ∧ M.SuccessorOf two one ∧
        M.SuccessorOf n two ∧ M.SuccessorOf m n ∧
        YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCodeHistory_d I ω κ source.U zero source.real n F ∧
        YesMetaZFC.SetTheory.InnerModel.SharpMeasuredCodeHistory_d I ω κ source.U zero source.real m G ∧
        M.IsRestrictionOf I F G n ∧
        M.PairMember I one A₁ F ∧ M.PairMember I two A₂ F ∧
        M.PairMember I one A₁ G ∧ M.PairMember I two A₂ G ∧
        ∃ δ R O : M.Domain, criticalGraph ω κ source.U δ R O source.measure ∧
          ∃ (first : YesMetaZFC.SetTheory.InnerModel.Sharp_measured_successor_readback_m
              Z ω κ source.U zero source.real A₁ source.measure)
            (second : YesMetaZFC.SetTheory.InnerModel.Sharp_measured_successor_readback_m
              Z ω κ source.U zero A₁ A₂ source.measure),
            (∀ (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula 1), p.FreeClosed →
              YesMetaZFC.SetTheory.InnerModel.Sharp_measured_successor_critical_read_d Z first p) ∧
            (∀ (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula 1), p.FreeClosed →
              YesMetaZFC.SetTheory.InnerModel.Sharp_measured_successor_critical_read_d Z second p) ∧
            (∀ {arity : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula arity), p.FreeClosed →
              readCode first O p) ∧
            (∀ {arity : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula arity), p.FreeClosed →
              readCode second O p) := by
  intro M C Z I criticalGraph readCode ω κ hw measurable wf
  obtain ⟨source, heightIndex, height, cofinal, zero, one, two, n, m, F, G, A₁, A₂,
    empty, oneNext, twoNext, nNext, mNext, short, long, cut, oneF, twoF, oneG, twoG,
    δ, R, O, orbit, first, second, firstCritical, secondCritical, firstRead, secondRead⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_measured_two_successors_exist_l C hw measurable wf
  refine ⟨source, heightIndex, height, cofinal, zero, one, two, n, m, F, G, A₁, A₂,
    empty, oneNext, twoNext, nNext, mNext, short, long, cut, oneF, twoF, oneG, twoG,
    δ, R, O, ?_, first, second, firstCritical, secondCritical, ?_, ?_⟩
  · exact ⟨orbit.limit, orbit.restriction, orbit.diagonal, orbit.graph, orbit.start,
      orbit.step, orbit.increasing, orbit.cofinal⟩
  · intro arity p closed
    change YesMetaZFC.SetTheory.InnerModel.Sharp_measured_graph_truth_d Z first O p
    exact firstRead p closed
  · intro arity p closed
    change YesMetaZFC.SetTheory.InnerModel.Sharp_measured_graph_truth_d Z second O p
    exact secondRead p closed
