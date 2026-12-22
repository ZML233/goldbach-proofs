import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredTwoSuccessorsExist.FiniteRelativeMeasuredSuccessorGraphTruth
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.FiniteRelativeMeasuredSuccessorReadback
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.PureFormulaMeasurableHeight

/-! # 可测高度的原纯码及其两个实际有限后继 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 由可测基数取得精确高度的底层纯码。两条独立有限历史保留原后继实数，
    且前两条实际后继都在共用的内部临界图上读取各自的原码。 -/
theoremₛ sharp_measured_two_successors_exist_l {ω κ : M.Domain}
    (hw : M.IsOmega ω) (meas : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ) (wf : WellFounded M.mem) :
    ∃ source : Sharp_measurable_source_m C ω κ,
      source.a = κ ∧ (∀ x, M.mem x κ ↔ M.mem x source.X ∧ M.IsOrdinal x) ∧
      M.IsCofinalSubset source.H κ ∧
      ∃ zero one two n m F G A₁ A₂,
        (∀ x, ¬ M.mem x zero) ∧ M.SuccessorOf one zero ∧ M.SuccessorOf two one ∧
        M.SuccessorOf n two ∧ M.SuccessorOf m n ∧
        SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ source.U zero source.real n F ∧
        SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κ source.U zero source.real m G ∧
        M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F G n ∧
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) one A₁ F ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) two A₂ F ∧
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) one A₁ G ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) two A₂ G ∧
        ∃ δ J O, SharpMeasuredCriticalGraph_d (ZFC.models_zf_l C) ω κ source.U δ J O source.measure ∧
          ∃ (first : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ source.U zero source.real A₁ source.measure)
            (second : Sharp_measured_successor_readback_m (ZFC.models_zf_l C) ω κ source.U zero A₁ A₂ source.measure),
            (∀ (p : LpExpandedFormula 1), p.FreeClosed →
              Sharp_measured_successor_critical_read_d (ZFC.models_zf_l C) first p) ∧
            (∀ (p : LpExpandedFormula 1), p.FreeClosed →
              Sharp_measured_successor_critical_read_d (ZFC.models_zf_l C) second p) ∧
            (∀ {arity : Nat} (p : LpExpandedFormula arity), p.FreeClosed →
              Sharp_measured_graph_truth_d (ZFC.models_zf_l C) first O p) ∧
            (∀ {arity : Nat} (p : LpExpandedFormula arity), p.FreeClosed →
              Sharp_measured_graph_truth_d (ZFC.models_zf_l C) second O p) := by
  obtain ⟨source, index, height, cofinal⟩ := sharp_measurable_source_at_cardinal_l C hw meas
  obtain ⟨zero, one, two, n, m, F, G, A₁, A₂, empty, nextOne, nextTwo, nextN, nextM,
    short, long, cut, rowOne, rowTwo, rowOneG, rowTwoG, first, second, firstCritical, secondCritical⟩ :=
    source.code.measured_two_successors_readback_l C hw source.cardinal source.above source.measure
  obtain ⟨δ, J, O, orbit⟩ := first.short_window.critical_graph_l C source.above wf
  exact ⟨source, index, height, cofinal, zero, one, two, n, m, F, G, A₁, A₂, empty,
    nextOne, nextTwo, nextN, nextM, short, long, cut, rowOne, rowTwo, rowOneG, rowTwoG,
    δ, J, O, orbit, first, second, firstCritical, secondCritical,
    fun {_} p closed => first.read_internal_critical_graph_l C orbit source.above wf p closed,
    fun {_} p closed => second.read_internal_critical_graph_l C orbit source.above wf p closed⟩

end YesMetaZFC.SetTheory.InnerModel
