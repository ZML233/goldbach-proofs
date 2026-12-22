import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredTwoSuccessorsExist.FiniteRelativeMeasuredSuccessorGraphTruth
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.FiniteRelativeMeasuredSuccessorReadback

/-! # 在原有限历史上追加一条后继 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 从给定历史的实际最后一行添出一条新后继。原历史是独立生成的长历史的
    规范限制。新后继的两条实际窗口继续读取给定临界图的坐标。 -/
theoremₛ SharpMeasuredCodeHistory_d.extend_on_critical_graph_l
    {ω κ U zero A₀ n F s a δ R O : M.Domain}
    {measure : Nm_measure_d κ U}
    (history : SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ n F)
    (orbit : SharpMeasuredCriticalGraph_d (ZFC.models_zf_l C) ω κ U δ R O measure)
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (above : M.mem ω κ)
    (empty : ∀ x, ¬ M.mem x zero) (nω : M.mem n ω) (last : M.SuccessorOf n s)
    (prior : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s a F) (wf : WellFounded M.mem) :
    ∃ m q G J D, M.SuccessorOf m n ∧ M.SuccessorOf q m ∧
      SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ m G ∧
      SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ U zero A₀ q J ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F G n ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G J m ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s a G ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) n D G ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) s a J ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) n D J ∧
      ∃ edge : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ U zero a D measure,
        ∀ {arity : Nat} (p : LpExpandedFormula arity), p.FreeClosed →
          Sharp_measured_graph_truth_d (ZFC.models_zf_l C) edge O p := by
  obtain ⟨m, nextM, mω⟩ := hw.1.2 n nω
  obtain ⟨q, nextQ, qω⟩ := hw.1.2 m mω
  have nSubM : M.MemberSubset n m := fun x hx => (nextM x).mpr (Or.inl hx)
  have mSubQ : M.MemberSubset m q := fun x hx => (nextQ x).mpr (Or.inl hx)
  have zeroIn := (history.sequence.2.2 zero).mpr ⟨A₀, history.start⟩
  have real := history.real_row history.start
  obtain ⟨G, middle⟩ := sharp_measured_code_history_l (ZFC.models_zf_l C) hw card above measure empty
    mω (nSubM zero zeroIn) real
  obtain ⟨J, long⟩ := sharp_measured_code_history_l (ZFC.models_zf_l C) hw card above measure empty
    qω (mSubQ zero (nSubM zero zeroIn)) real
  have firstCut := history.canonical_restriction_l (ZFC.models_zf_l C) middle hw card.1 above measure empty nω nSubM
  have secondCut := middle.canonical_restriction_l (ZFC.models_zf_l C) long hw card.1 above measure empty mω mSubQ
  obtain ⟨a', D, priorG, rowG, priorJ, rowJ, ⟨edge⟩⟩ :=
    middle.successor_readback_l C long secondCut hw card above measure empty last nextM.predecessor_mem
  have originalRow := ((firstCut.2 s a).mp prior).2
  have same := middle.sequence.2.1.2 s a' a priorG originalRow
  subst a'
  exact ⟨m, q, G, J, D, nextM, nextQ, middle, long, firstCut, secondCut, priorG, rowG, priorJ, rowJ,
    edge, fun {_} p closed => edge.read_internal_critical_graph_l C orbit above wf p closed⟩

end YesMetaZFC.SetTheory.InnerModel
