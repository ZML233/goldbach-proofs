import Conjectures.Erdos.P114.M0413
import Conjectures.Erdos.P114.M0722
import Conjectures.Erdos.P114.M0723
theorem applyZhangH1 : P114Bridge.CircleDominator := by
  intro n hn p hp hd
  obtain ⟨q, hq, hdegree, _, unit, largest⟩ :=
    EHP.exists_length_maximizer_on_unit_circle n hn
  refine ⟨q, hq, hdegree, largest p hp hd, ?_⟩
  intro z hz
  exact unit (q.eval z) ⟨z, hz, rfl⟩
theorem remainingExact : P114Bridge.NonCollisionBound → frozenP114 :=
  P114Bridge.comparison_from_two_analytic_inputs applyZhangH1
