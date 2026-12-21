import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord.ActiveHullOrderTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderSegment

/-! # 主动谓词中的有序微层证书

根式公式以主动谓词截面和被动递归历史核验有序微层，下面核验其自由闭合性与有界性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

def Ra_momega_order_d (A zero b p T D L Q U S : M.Domain) : Prop :=
  Ra_cut_d A L Q ∧ Ra_momega_trace_d zero T L Q D ∧ Ra_osc_d D b p T U S

noncomputable def pr_momega_order_mat_m {d}
    (zero b p T D L Q U S : Term d) : Formula 1 d :=
  let trace : Formula 1 d := ra_momega_trace_m zero T L Q D
  let history : Formula 1 d := ra_osc_m D b p T U S
  let body : Formula 1 d := Definitional.Formula.conj trace history
  Definitional.Formula.conj (pr_cut_m L Q) (pr_base_m body)

/-- 展开证书的最外层，并把两个底层公式作为整体传给原语言的翻译。 -/
theorem pr_momega_order_mat_shape_l {d} (zero b p T D L Q U S : Term d) :
    pr_momega_order_mat_m zero b p T D L Q U S =
      Definitional.Formula.conj (pr_cut_m L Q)
        (pr_base_m (Definitional.Formula.conj (ra_momega_trace_m zero T L Q D) (ra_osc_m D b p T U S))) := rfl

private theorem order_matrix_closed_of_components_l {d} {cut trace history : Formula 1 d}
    (cutClosed : cut.FreeClosed) (traceClosed : trace.FreeClosed) (historyClosed : history.FreeClosed) :
    (Definitional.Formula.conj cut (pr_base_m (Definitional.Formula.conj trace history))).FreeClosed :=
  And.intro cutClosed (pr_base_closed_l (Definitional.Formula.conj trace history) (And.intro traceClosed historyClosed))

theorem pr_momega_order_mat_closed_l {d} (zero b p T D L Q U S : Term d)
    (hz : zero.freeSupport = []) (hb : b.freeSupport = []) (hp : p.freeSupport = [])
    (hT : T.freeSupport = []) (hD : D.freeSupport = []) (hL : L.freeSupport = [])
    (hQ : Q.freeSupport = []) (hU : U.freeSupport = []) (hS : S.freeSupport = []) :
    (pr_momega_order_mat_m zero b p T D L Q U S).FreeClosed := by
  have cutClosed : (pr_cut_m L Q).FreeClosed := pr_cut_closed_l L Q hL hQ
  have traceClosed : (ra_momega_trace_m zero T L Q D).FreeClosed :=
    ra_momega_trace_m_freeClosed zero T L Q D hz hT hL hQ hD
  have historyClosed : (ra_osc_m D b p T U S).FreeClosed :=
    ra_osc_m_freeClosed D b p T U S hD hb hp hT hU hS
  have componentsClosed := @order_matrix_closed_of_components_l d
    (pr_cut_m L Q) (ra_momega_trace_m zero T L Q D) (ra_osc_m D b p T U S)
    cutClosed traceClosed historyClosed
  exact Eq.mpr (congrArg (fun ψ : Formula 1 d => ψ.FreeClosed)
    (pr_momega_order_mat_shape_l zero b p T D L Q U S)) componentsClosed

private theorem order_matrix_delta_of_components_l {d} {cut trace history : Formula 1 d}
    (cutDelta : Pr_delta_d cut) (traceDelta : trace.IsDelta0) (historyDelta : history.IsDelta0) :
    Pr_delta_d (Definitional.Formula.conj cut (pr_base_m (Definitional.Formula.conj trace history))) :=
  @Pr_delta_d.conj d cut (pr_base_m (Definitional.Formula.conj trace history)) cutDelta
    (@Pr_delta_d.pure d (Definitional.Formula.conj trace history)
      (@Formula.IsDelta0.conj d trace history traceDelta historyDelta))

theorem pr_momega_order_mat_delta_l {d} (zero b p T D L Q U S : Term d) :
    Pr_delta_d (pr_momega_order_mat_m zero b p T D L Q U S) := by
  have cutDelta : Pr_delta_d (pr_cut_m L Q) := Pr_delta_d.cut L Q
  have traceDelta : (ra_momega_trace_m zero T L Q D).IsDelta0 := ra_momega_trace_delta_l zero T L Q D
  have historyDelta : (ra_osc_m D b p T U S).IsDelta0 := ra_osc_delta_l D b p T U S
  have componentsDelta := @order_matrix_delta_of_components_l d
    (pr_cut_m L Q) (ra_momega_trace_m zero T L Q D) (ra_osc_m D b p T U S)
    cutDelta traceDelta historyDelta
  exact Eq.mpr (congrArg (fun ψ : Formula 1 d => Pr_delta_d ψ)
    (pr_momega_order_mat_shape_l zero b p T D L Q U S)) componentsDelta

end YesMetaZFC.SetTheory.InnerModel
