import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace QuarterFifth.Joint21

theorem small : (0.0001 : ℝ)*0.07712 / 0.249^2 < 0.000125 := by norm_num

theorem balanced : (220 : ℝ)/(0.06*2.8) * (0.00000002 / 0.49999999)
    < 0.000053 := by norm_num

/-- Variables lo and hi are deviations from their separate reference values. -/
theorem transfer {x c lo hi tiny edge err : ℝ}
    (split : x - c = lo + hi + tiny + edge + err)
    (ht : tiny ≤ 0.000125) (hb : edge ≤ 0.000053)
    (he : err ≤ 0.000009) :
    x - c ≤ lo + hi + 0.000187 := by linarith

theorem witness {x c lo hi : ℝ} (hx : 0.00736699 ≤ x)
    (hc : c ≤ 0.000119) (h : x - c ≤ lo + hi + 0.000187) :
    0.00706 < lo + hi ∧ (0.00353 < lo ∨ 0.00353 < hi) := by
  constructor
  · linarith
  by_cases hl : 0.00353 < lo
  · exact Or.inl hl
  · right
    linarith

theorem jointGate {x c lo hi : ℝ} (hc : c ≤ 0.000119)
    (h : x - c ≤ lo + hi + 0.000187)
    (joint : lo + hi ≤ 0.00706) : x < 0.00736699 := by linarith

#print axioms small
#print axioms balanced
#print axioms transfer
#print axioms witness
#print axioms jointGate
end QuarterFifth.Joint21
