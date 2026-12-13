import Main
import QuarterSharpStandalone

/- Optional entry point using the pinned grh_show_term package of goldbach-proofs. -/
namespace QuarterFifth.Wide
open Filter Switch

theorem official_sharp_upper :
    ∀ᶠ N : ℕ in atTop, Even N → ((small N).card : ℝ) ≤ 0.314 * theta N :=
  sharp_upper LFunction_eq_zero_re

theorem official_sharp_residual {a : ℝ} (ha : a < 1/2) :
    ∀ᶠ N : ℕ in atTop, Even N →
      1.30786 * theta N ≤ ((pairs N).card:ℝ) + (outside N a).card +
        (layerCount N 3).card + (layerCount N 4).card :=
  sharp_residual LFunction_eq_zero_re ha
end QuarterFifth.Wide

#print axioms QuarterFifth.Wide.official_sharp_upper
#print axioms QuarterFifth.Wide.official_sharp_residual
