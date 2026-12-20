import Conjectures.Erdos.P114.M4232
import Conjectures.Erdos.P114.M3307
import Conjectures.Erdos.P114.M4310
import Conjectures.Erdos.P114.M4219
noncomputable section
open Polynomial
namespace EHP
theorem sextic_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) :
    length p ≤ length (model 6) ∧ (length p = length (model 6) ↔ IsExtremalForm 6 p) := by
  apply sextic_comparison_and_equality_of_remaining_paired_range _ p hp hd
  intro q hq hdq hc diam _ third _ _ w u hu _
  rcases le_total (3/4:ℝ) ‖q.coeff 4‖ with largeFourth | smallFourth
  · exact sextic_affine_deficit_of_large_fourth q hq hdq hc largeFourth third w u hu
  rcases le_total ‖q.coeff 3‖ (3/5:ℝ) with smallThird | largeThird
  · exact sextic_affine_deficit_of_small_third q hq hdq hc diam smallFourth smallThird w u hu
  · exact sextic_affine_deficit_of_large_third q hq hdq hc smallFourth largeThird w u hu
end EHP
