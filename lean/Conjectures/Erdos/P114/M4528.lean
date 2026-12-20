import Conjectures.Erdos.P114.M4513
import Conjectures.Erdos.P114.M4347
import Conjectures.Erdos.P114.M4524
noncomputable section
open Polynomial Metric
namespace EHP
open Certificates.AveragedInterpolation in
theorem finite_averaged_normalized_line_deficit (n : ℕ) (hn : 28≤n) (hmax : n≤49)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F) (hD : diam (criticalValues F)=2) :
    4/5<lineDeficit F := by
  by_cases hsmall : n≤29
  · interval_cases n
    · exact row28.product_line_deficit 28 checked28.1 (13/10) checked28.2.2 checked28.2.1 F hF hd hc hD
    · exact row29.product_line_deficit 29 checked29.1 (13/10) checked29.2.2 checked29.2.1 F hF hd hc hD
  have hw : ∃ w : Certificates.AveragedInterpolationRow,
      w.validBounds n ∧ w.valueSumSmall n ∧ w.leadingDominates n := by
    by_cases h34 : n≤34
    · exact rows30To34 n (by omega) h34
    by_cases h39 : n≤39
    · exact rows35To39 n (by omega) h39
    by_cases h44 : n≤44
    · exact rows40To44 n (by omega) h44
    exact rows45To49 n (by omega) hmax
  obtain ⟨w,hb,hv,hp⟩ := hw
  exact w.line_deficit n hb hp hv F hF hd hc hD
theorem affine_line_deficit_of_degree_ge_28 (F : ℂ[X]) (hF : F.Monic) (hn : 28≤F.natDegree)
    (hD : 0<diam (criticalValues F)) (w₀ u : ℂ) (hu : ‖u‖=1) :
    (4/5:ℝ)*(diam (criticalValues F)/2)^(F.natDegree:ℝ)⁻¹ < affineLineDeficit F w₀ u := by
  by_cases hmax : F.natDegree≤49
  · exact affine_line_deficit_of_normalized_diameter F hF (by omega) hD _
      (fun G hG hd hc hdiam => finite_averaged_normalized_line_deficit F.natDegree hn hmax
        G hG hd hc hdiam) w₀ u hu
  · exact fifty_degree_affine_line_deficit F hF (by omega) hD w₀ u hu
theorem comparison_and_equality_of_degree_ge_28 (n : ℕ) (hn : 28≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  apply uniform_circle_comparison_of_collinear_line_bound n hn _ p hp hd
  intro F hF hdeg hc hD w₀ u hu _
  have h := affine_line_deficit_of_degree_ge_28 F hF (by omega) (by rw [hD]; norm_num) w₀ u hu
  simpa only [hD,div_self (by norm_num : (2:ℝ)≠0),Real.one_rpow,mul_one] using h
end EHP
