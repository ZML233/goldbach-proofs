import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace QuarterFifth.Lower20

/-- A signed lower bound after upper-sieving the positive layer. -/
theorem signed {R P t l a D H mass err : ℝ}
    (hl : a ≤ l) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hr : 0 ≤ R) (hd : D ≤ R-P) (hp : P ≤ H)
    (s : 2*(l*R-P) ≤ t*(err+mass)) :
    2*(a*D-(1-a)*H) ≤ t*(err+mass) := by
  nlinarith [mul_le_mul_of_nonneg_right hl hr,
    mul_le_mul_of_nonneg_left hd ha,
    mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu)]

theorem columnCost :
    (0.0668:ℝ)*0.399 < 2*(0.58389*0.044787-(1-0.58389)*0.0308) := by norm_num

theorem sixCut :
    (0.08560:ℝ)*0.499 < 2*(0.69014*0.044787-(1-0.69014)*0.0308) := by norm_num

theorem primeGate {p composite G err : ℝ}
    (h : 0.08560 ≤ p + composite) (hc : composite ≤ 0.04661)
    (hg : G ≤ 0.04634) (he : err ≤ 0.00001) :
    G-p+err < 0.00736699 := by linarith

#print axioms sixCut
#print axioms primeGate

theorem globalCost :
    (0.01874:ℝ)*0.499 < 2*(0.46935*0.044787-(1-0.46935)*0.0308) := by norm_num

theorem fifthCost :
    (220:ℝ)*0.04^4/(2880*0.192^5*0.06*2.8) < 0.00447 := by norm_num

theorem recover {p c₂ c₃ c₄ c₅ : ℝ}
    (h : 0.01874 ≤ p+c₂+c₃+c₄+c₅)
    (h₅ : c₅ ≤ 0.00447) :
    0.01427 ≤ p+c₂+c₃+c₄ := by linarith

theorem obstruction : ∃ p c₂ c₃ c₄ c₅ : ℝ,
    p = 0 ∧ 0.01874 ≤ p+c₂+c₃+c₄+c₅ ∧ c₅ ≤ 0.00447 :=
  ⟨0,0.02,0,0,0,by norm_num⟩

#print axioms signed
#print axioms columnCost
#print axioms globalCost
#print axioms fifthCost
#print axioms recover
#print axioms obstruction
end QuarterFifth.Lower20


