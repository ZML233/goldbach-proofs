import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace QuarterFifth.Recovery

/-- The lower sieve for the child has parameter w - 1. -/
theorem child10_range {x y : ℝ} (hx : 0 < x)
    (hl : y / 8 ≤ x) (hu : x ≤ y / 3) :
    2 ≤ (y-x)/x ∧ (y-x)/x ≤ 7 := by
  constructor
  · apply (le_div_iff₀ hx).mpr
    linarith
  · apply (div_le_iff₀ hx).mpr
    linarith

theorem child10_direct {B a m : ℝ} (hb : 0 < B)
    (ha : 0.16907*B ≤ a) (hm : m ≤ 0.27556*B) :
    0.6135*m ≤ a := by
  linarith

theorem child10_hybrid {B a m : ℝ} (hb : 0 < B)
    (hm : 0.27419*B ≤ m) (hl : m-a ≤ 0.083709122*B) :
    0.6947*m ≤ a := by
  linarith

theorem child10_net {B low high joint deep rest z : ℝ}
    (h1 : low ≤ 0.039261*B) (h2 : high ≤ 0.006682*B)
    (h3 : joint ≤ 0.020716*B) (h4 : deep ≤ 0.00044*B)
    (h5 : rest+z ≤ 0.00129099*B) :
    low + high + joint + deep + rest + z ≤ 0.06838999*B := by
  linarith

theorem child10_target {B m a rest z : ℝ} (hb : 0 < B)
    (hm : m ≤ 0.27556*B) (ha : 0.99532*m ≤ a)
    (hr : rest ≤ 0) (he : |z - (m-a)| ≤ 0.000000122*B) :
    rest+z ≤ 0.00129099*B := by
  have h := (abs_le.mp he).2
  linarith
end QuarterFifth.Recovery
