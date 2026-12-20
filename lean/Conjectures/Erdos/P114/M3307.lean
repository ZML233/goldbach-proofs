import Conjectures.Erdos.P114.M3229
import Conjectures.Erdos.P114.M2812
noncomputable section
open Polynomial
open EHP.Certificates.SexticBands
namespace EHP
theorem sextic_affine_deficit_of_large_fourth
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (fourth : 3/4 ≤ ‖p.coeff 4‖) (third : ‖p.coeff 3‖ ≤ 1073/1000)
    (w u : ℂ) (hu : ‖u‖ = 1) : 73/100 < affineLineDeficit p w u := by
  obtain ⟨q,w',u',hq,hdq,hcq,eq₄,caps,hu',deficit⟩ :=
    exists_line_with_fixed_coefficient p 6 4 (by decide) hp hd hc (3/4)
      (by norm_num) fourth w u hu
  have cq₄ : ThreeQuarters.grid.fourth.Contains (1000*‖q.coeff 4‖) := by
    norm_num [ThreeQuarters.grid,Certificates.IntSpan.Contains,eq₄]
  have cq₃ : 1000*‖q.coeff 3‖ ≤ (ThreeQuarters.grid.third : ℝ) := by
    change _ ≤ 1073
    linarith only [(caps 3 (by decide)).trans third]
  have area := affine_deficit_of_cover (by decide) (by decide) (by decide)
    (by decide) (by decide) ThreeQuarters.cover q hq hdq hcq cq₄ cq₃ w' u' hu'
  change (Real.pi/512)*((1/256:ℝ)*30457) ≤ _ at area
  apply lt_of_lt_of_le _ deficit
  linarith only [area,Real.pi_gt_d6]
end EHP
