import Conjectures.Erdos.P114.M0711
import Conjectures.Erdos.P114.M0068
import Conjectures.Erdos.P114.M0670
noncomputable section
open Polynomial Metric Set Complex
open scoped ENNReal
namespace EHP
open Certificates
theorem circle_excess_lower_on_chord (n : ℕ) (hn : 2≤n) (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (δ : ℝ) (hdiam : diam (criticalValues p)/2=δ) (hδ : 0<δ)
    (K : ℝ) (hK : 0≤K) (hupper : mobiusUniversalBound n/(2*Real.pi)-1≤K^2)
    (C : ℝ) (hC : 0≤C) (hsize : C^2+δ^2≤1) (hsmall : δ≤4/5) :
    (157/25:ℝ)*(circleCoefficient n:ℝ)^2*(max 0 ((circleCoefficient n:ℝ)*C-K*δ))^2 ≤
      (ENNReal.ofReal (sourceCoefficientExcess p n (fun _ => deformationQuotient p) 1)).toReal := by
  obtain ⟨c,hsq,hball⟩ := unit_circle_diameter_disk_of_le_eight_fifths (criticalValues p)
    (criticalValues_finite p (by omega)).isCompact (criticalValues_nonempty_of_two_le p (by omega))
    (by rintro _ ⟨ζ,hζ,rfl⟩; exact hu ζ hζ) (by linarith)
  rw [hdiam] at hsq
  have hcc : C≤‖c‖ := (sq_le_sq₀ hC (norm_nonneg _)).mp (by linarith only [hsize,hsq])
  obtain ⟨y,hy,hamp,hmass⟩ := disk_first_exterior_energy_of_bound n hn p hp hd
    (fun ζ hζ => (hu ζ hζ).le) c δ hδ (by linarith)
    (fun ζ hζ => by simpa only [hdiam] using hball _ ⟨ζ,hζ,rfl⟩) K hK hupper
  rw [←circleCoefficient_cast] at hamp hmass
  have hb := circleCoefficient_nonneg n (by omega)
  have hle : max 0 ((circleCoefficient n:ℝ)*C-K*δ)≤y :=
    max_le hy ((sub_le_sub_right (mul_le_mul_of_nonneg_left hcc hb) _).trans hamp)
  have hweight : (157/25:ℝ)*(circleCoefficient n:ℝ)^2≤2*Real.pi*(circleCoefficient n:ℝ)^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_d2]) (sq_nonneg _)
  have h := (mul_le_mul hweight (pow_le_pow_left₀ (le_max_left _ _) hle 2)
    (sq_nonneg _) (by positivity)).trans hmass
  rwa [ENNReal.toReal_ofReal (show 0≤sourceCoefficientExcess p n (fun _ => deformationQuotient p) 1 from
    (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _)).trans hmass)]
theorem finite_circle_transfer_strict (w : FiniteCircleRow) (n : ℕ) (hw : w.valid n)
    (hK : mobiusUniversalBound n/(2*Real.pi)-1≤(w.slope:ℝ)^2)
    (hgap : mobiusUniversalBound n < (length (model n)).toReal+(w.gap:ℝ))
    (hline : CollinearLineBound n w.line)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) (hpos : 0<diam (criticalValues p))
    (hshort : diam (criticalValues p)/2≤(w.cutoff:ℝ) → length p<length (model n)) :
    length p<length (model n) := by
  let δ := diam (criticalValues p)/2
  by_cases hs : δ≤(w.cutoff:ℝ)
  · exact hshort hs
  have hn := hw.1
  have hL : 0≤(w.line:ℝ) := Rat.cast_nonneg.mpr hw.2.1
  have hδ : 0<δ := half_pos hpos
  let E := sourceCoefficientExcess p n (fun _ => deformationQuotient p) 1
  have lower := w.mass_lower n hw δ (ENNReal.ofReal E).toReal (le_of_not_ge hs) ENNReal.toReal_nonneg
    (circle_excess_lower_on_chord n hn p hp hd hu δ rfl hδ w.slope
      (Rat.cast_nonneg.mpr hw.2.2.1) hK)
  have upper := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (collinear_circle_mass n hn w.line hL hline p hp hd hc hu)
  change (length p+ENNReal.ofReal E+ENNReal.ofReal ((w.line:ℝ)*δ^(n:ℝ)⁻¹)).toReal ≤ _ at upper
  have hfin := (length_lt_top p (by omega)).ne
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin,ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hL (Real.rpow_nonneg hδ.le _)),
    ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg n hn)] at upper
  by_contra! hh
  have hm := ENNReal.toReal_mono hfin hh
  linarith only [lower,upper,hgap,hm]
end EHP
