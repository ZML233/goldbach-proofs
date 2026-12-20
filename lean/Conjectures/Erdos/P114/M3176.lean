import Conjectures.Erdos.P114.M3111
import Conjectures.Erdos.P114.M2812
noncomputable section
open Polynomial
open EHP.Certificates EHP.Certificates.SexticPhase
namespace EHP
def sexticPhaseGrid (l u : ℤ) : SexticBands.Grid :=
  ⟨256,128,10240000,64,⟨l,u⟩,600⟩
theorem sextic_deficit_of_normalized_phase_interval {l h : ℤ}
    (tree : Covered (sexticPhaseGrid l h) 7615 0 43)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (cubic : ‖p.coeff 3‖ = 3/5)
    (low : (l:ℝ) ≤ 1000*‖p.coeff 4‖) (high : 1000*‖p.coeff 4‖ ≤ (h:ℝ))
    (w u : ℂ) (hu : ‖u‖ = 1) : 73/100 < affineLineDeficit p w u := by
  have within : (sexticPhaseGrid l h).fourth.Contains (1000*‖p.coeff 4‖) := ⟨low,high⟩
  have third : 1000*‖p.coeff 3‖ = ((sexticPhaseGrid l h).third:ℝ) := by
    norm_num [cubic,sexticPhaseGrid]
  have area := SexticPhase.affine_deficit_of_cover (by change 0 < 256; decide)
    (by change 0 < 128; decide) (by change 128*10240000 = 20000*65536; decide)
    (by change 2*(256/2) = 256; decide) (by change 256 ≤ 6*43; decide)
    tree p hp hd hc within third w u hu
  change (Real.pi/256)*((1/128:ℝ)*7615) ≤ _ at area
  linarith only [area,Real.pi_gt_d6]
theorem sextic_high_third_of_phase_covers
    (first : Covered (sexticPhaseGrid 0 200) 7615 0 43)
    (second : Covered (sexticPhaseGrid 200 350) 7615 0 43)
    (third : Covered (sexticPhaseGrid 350 475) 7615 0 43)
    (fourth : Covered (sexticPhaseGrid 475 575) 7615 0 43)
    (fifth : Covered (sexticPhaseGrid 575 675) 7615 0 43)
    (sixth : Covered (sexticPhaseGrid 675 750) 7615 0 43)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (upperFourth : ‖p.coeff 4‖ ≤ 3/4) (lowerThird : 3/5 ≤ ‖p.coeff 3‖)
    (w u : ℂ) (hu : ‖u‖ = 1) : 73/100 < affineLineDeficit p w u := by
  obtain ⟨q,w',u',hq,hdq,hcq,eq₃,caps,hu',deficit⟩ :=
    exists_line_with_fixed_coefficient p 6 3 (by decide) hp hd hc (3/5)
      (by norm_num) lowerThird w u hu
  let f := 1000 * ‖q.coeff 4‖
  have f₀ : 0 ≤ f := by dsimp [f]; positivity
  have f₁ : f ≤ 750 := by
    dsimp [f]
    linarith only [(caps 4 (by decide)).trans upperFourth]
  have radial (l h : ℤ) (tree : Covered (sexticPhaseGrid l h) 7615 0 43)
      (low : (l:ℝ) ≤ f) (high : f ≤ (h:ℝ)) : 73/100 < affineLineDeficit q w' u' :=
    sextic_deficit_of_normalized_phase_interval tree q hq hdq hcq eq₃ low high w' u' hu'
  apply lt_of_lt_of_le _ deficit
  by_cases h₂ : f ≤ 200
  · exact radial _ _ first (by simpa using f₀) (by simpa using h₂)
  by_cases h₃ : f ≤ 350
  · exact radial _ _ second (by norm_num; linarith only [lt_of_not_ge h₂]) (by simpa using h₃)
  by_cases h₄ : f ≤ 475
  · exact radial _ _ third (by norm_num; linarith only [lt_of_not_ge h₃]) (by simpa using h₄)
  by_cases h₅ : f ≤ 575
  · exact radial _ _ fourth (by norm_num; linarith only [lt_of_not_ge h₄]) (by simpa using h₅)
  by_cases h₆ : f ≤ 675
  · exact radial _ _ fifth (by norm_num; linarith only [lt_of_not_ge h₅]) (by simpa using h₆)
  exact radial _ _ sixth (by norm_num; linarith only [lt_of_not_ge h₆]) (by simpa using f₁)
end EHP
