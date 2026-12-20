import Conjectures.Erdos.P114.M4355
import Conjectures.Erdos.P114.M4391
import Conjectures.Erdos.P114.M4521
import Conjectures.Erdos.P114.M4519
section
namespace EHP
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_interpolation_witness_50_255 (n : ℕ) (hlo : 50≤n) (hhi : n≤255) :
    ∃ w : Certificates.InterpolationRow, w.valid n := by
  by_cases hb63 : n≤63
  · exact Certificates.Interpolation.rows050To063 n (by omega) hb63
  by_cases hb79 : n≤79
  · exact Certificates.Interpolation.rows064To079 n (by omega) hb79
  by_cases hb95 : n≤95
  · exact Certificates.Interpolation.rows080To095 n (by omega) hb95
  by_cases hb111 : n≤111
  · exact Certificates.Interpolation.rows096To111 n (by omega) hb111
  by_cases hb127 : n≤127
  · exact Certificates.Interpolation.rows112To127 n (by omega) hb127
  by_cases hb143 : n≤143
  · exact Certificates.Interpolation.rows128To143 n (by omega) hb143
  by_cases hb159 : n≤159
  · exact Certificates.Interpolation.rows144To159 n (by omega) hb159
  by_cases hb175 : n≤175
  · exact Certificates.Interpolation.rows160To175 n (by omega) hb175
  by_cases hb191 : n≤191
  · exact Certificates.Interpolation.rows176To191 n (by omega) hb191
  by_cases hb207 : n≤207
  · exact Certificates.Interpolation.rows192To207 n (by omega) hb207
  by_cases hb223 : n≤223
  · exact Certificates.Interpolation.rows208To223 n (by omega) hb223
  by_cases hb239 : n≤239
  · exact Certificates.Interpolation.rows224To239 n (by omega) hb239
  exact Certificates.Interpolation.rows240To255 n (by omega) hhi
end EHP
end
section
open Polynomial Metric
namespace EHP
theorem fifty_degree_comparison_and_equality (n : ℕ) (hn : 50≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  by_cases hhi : n≤255
  · obtain ⟨w,hw⟩ := finite_interpolation_witness_50_255 n hn hhi
    exact w.comparison n hw p hp hd
  · exact ⟨large_degree_length_comparison n (by omega) p hp hd,
      large_degree_equality_classification n (by omega) p hp hd⟩
theorem fifty_degree_affine_line_deficit (F : ℂ[X]) (hF : F.Monic) (hn : 50≤F.natDegree)
    (hD : 0<diam (criticalValues F)) (w₀ u : ℂ) (hu : ‖u‖=1) :
    (4/5:ℝ)*(diam (criticalValues F)/2)^(F.natDegree:ℝ)⁻¹ < affineLineDeficit F w₀ u := by
  by_cases hhi : F.natDegree≤255
  · obtain ⟨w,hw⟩ := finite_interpolation_witness_50_255 F.natDegree hn hhi
    exact affine_line_deficit_of_normalized_diameter F hF (by omega) hD (4/5)
      (fun G hG hdG hcG hDG => w.line_deficit F.natDegree hw G hG hdG hcG hDG) w₀ u hu
  · exact large_affine_line_deficit F hF (by omega) hD w₀ u hu
end EHP
end
