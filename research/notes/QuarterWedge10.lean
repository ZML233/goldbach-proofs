import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace QuarterFifth.Recovery

/-- Exponent of the reduced cutoff D^(1000/1001). -/
theorem wedge10_cut {v t : ℝ} (hv : v < 0.4999) (ht : 0.4999 - v < t) :
    0 < (0.4999-v)*1000/1001 ∧ (0.4999-v)*1000/1001 < t := by
  constructor <;> linarith

theorem wedge10_reach {v t : ℝ} (hv : 0.410000001 < v)
    (hu : 1.5*t ≤ 0.4999-v) : t < 0.059933333 := by
  linarith

theorem wedge10_relax {a relaxed m c err : ℝ} (ha : a ≤ relaxed)
    (hs : relaxed ≤ c*m + err) : a-m ≤ (c-1)*m + err := by
  rw [sub_mul, one_mul]
  linarith

theorem wedge10_planA {B deep low high joint rest : ℝ}
    (hd : deep ≤ 0.00044*B) (hl : low ≤ 0.019168*B)
    (hh : high ≤ 0.015149*B) (hj : joint ≤ 0.032554*B)
    (hr : rest ≤ 0.00107899*B) :
    deep + low + high + joint + rest ≤ 0.06838999*B := by
  linarith

theorem wedge10_planB {B deep low high joint rest : ℝ}
    (hd : deep ≤ 0.00044*B) (hl : low ≤ 0.039457*B)
    (hh : high ≤ 0.00674*B) (hj : joint ≤ 0.020725*B)
    (hr : rest ≤ 0.00102799*B) :
    deep + low + high + joint + rest ≤ 0.06838999*B := by
  linarith
end QuarterFifth.Recovery
