import Conjectures.Erdos.P114.M0712
import Conjectures.Erdos.P114.M0484
import Conjectures.Erdos.P114.M4534
import Conjectures.Erdos.P114.M4498
import Conjectures.Erdos.P114.M4329
section
noncomputable section
open Polynomial Metric Set Complex
open scoped ENNReal
namespace EHP
open Certificates
theorem maximizer_circle_excess_on_chord (n : ℕ) (hn : 2≤n) (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=n → length q≤length p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (δ : ℝ) (hdiam : diam (criticalValues p)/2=δ) (hδ : 0<δ)
    (K T : ℝ) (hK : 0≤K) (hT : 0<T)
    (hKT : mobiusUniversalBound n/(2*Real.pi)-1≤K^2)
    (hLen : (length p).toReal≤2*Real.pi*(1+T))
    (C : ℝ) (hC : 0≤C) (hsize : C^2+δ^2≤1) (hsmall : δ≤4/5) :
    (157/25:ℝ)*(circleCoefficient n:ℝ)^2*(max 0 ((circleCoefficient n:ℝ)*C-K*δ))^2 ≤
      (ENNReal.ofReal (sourceCoefficientExcess p n (fun _ => deformationQuotient p) 1)).toReal/
        (1+1/T) := by
  obtain ⟨c,hsq,hball⟩ := unit_circle_diameter_disk_of_le_eight_fifths (criticalValues p)
    (criticalValues_finite p (by omega)).isCompact (criticalValues_nonempty_of_two_le p (by omega))
    (by rintro _ ⟨ζ,hζ,rfl⟩; exact hu ζ hζ) (by linarith)
  rw [hdiam] at hsq
  have hcc : C≤‖c‖ := (sq_le_sq₀ hC (norm_nonneg _)).mp (by linarith only [hsize,hsq])
  have hnp : 0<p.natDegree := by omega
  obtain ⟨g,hg0,hga,hgp⟩ := exists_exterior_multiplier_on_unitDisk p hp hnp (fun ζ hζ => (hu ζ hζ).le)
  have hg (t : ℂ) (ht : t∈ball 0 1) := (hgp t ht).1
  obtain ⟨H,hH0,_,hHa,hHp⟩ := exists_exterior_jacobian_square_root p hnp g hg0 hga hg
  have hH (t : ℂ) (ht : t∈ball 0 1) := (hHp t ht).1
  have hamp := disk_exterior_coefficient_lower n hn p hp hd c δ hδ (by linarith)
    (fun ζ hζ => by simpa only [hdiam] using hball _ ⟨ζ,hζ,rfl⟩) K hK hKT g H hg0 hga hg hH0 hHa hH
  have hmass := maximizer_first_exterior_coefficient_energy p hp (by omega) hc
    (by simpa only [hd] using hm) g H hg0 hga hg hH0 hHa hH T hT hLen
  rw [hd,←circleCoefficient_cast] at hmass
  rw [←circleCoefficient_cast] at hamp
  have hb := circleCoefficient_nonneg n (by omega)
  have hle := max_le (norm_nonneg _) ((sub_le_sub_right (mul_le_mul_of_nonneg_left hcc hb) _).trans hamp)
  have hpow := pow_le_pow_left₀ (le_max_left _ _) hle 2
  let factor := 1+1/T
  have hfactor : 0<factor := by dsimp [factor]; positivity
  have he : 0≤sourceCoefficientExcess p n (fun _ => deformationQuotient p) 1 :=
    (show 0≤2*Real.pi*(1+1/T)*(circleCoefficient n:ℝ)^2*
      ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 by positivity).trans hmass
  rw [ENNReal.toReal_ofReal he]
  apply (le_div_iff₀ hfactor).mpr
  have hh : (157/25:ℝ)≤2*Real.pi := by linarith only [Real.pi_gt_d2]
  calc
    _ ≤ (2*Real.pi*(circleCoefficient n:ℝ)^2*
        ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2)*factor := by
      apply mul_le_mul_of_nonneg_right _ hfactor.le
      exact mul_le_mul (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
        hpow (sq_nonneg _) (by positivity)
    _ = 2*Real.pi*(1+1/T)*(circleCoefficient n:ℝ)^2*
        ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 := by dsimp only [factor]; ring
    _ ≤ _ := hmass
theorem comparison_and_equality_of_stationary_arc_row (n : ℕ) (hn : 6≤n)
    (w : FiniteCircleRow) (hw : w.valid n) (T : ℝ) (hT : 0<T)
    (hU : mobiusUniversalBound n/(2*Real.pi)-1≤T)
    (hKT : T≤(w.slope:ℝ)^2)
    (hgap : mobiusUniversalBound n < (length (model n)).toReal+(1+1/T)*(w.gap:ℝ))
    (hcut : ShortArcCutoff n (w.cutoff:ℝ) ((1+1/T)*(w.line:ℝ)))
    (hl : 0≤(1+1/T)*(w.line:ℝ))
    (hline : CollinearLineBound n ((1+1/T)*(w.line:ℝ)))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter n (by omega) _ p hp hd
  intro q hq hdq hc hu hpos hm
  let δ := diam (criticalValues q)/2
  let A := 1+1/T
  have hA : 0<A := by dsimp [A]; positivity
  have hL : 0≤A*(w.line:ℝ) := hl
  have hδ : 0<δ := half_pos hpos
  by_cases hs : δ≤(w.cutoff:ℝ)
  · apply short_arc_strict_of_chord_cutoff n hn _ _ hcut _ q hq hdq hc hu hpos hs
    intro F hF hdF hD hreal
    exact collinear_real_normalized_bound n (by omega) _ hline F hF hdF hD hreal
  have hLen : (length q).toReal≤2*Real.pi*(1+T) := by
    have H := (div_le_iff₀ Real.two_pi_pos).mp (show mobiusUniversalBound n/(2*Real.pi)≤1+T by linarith only [hU])
    exact (universal_length_comparison n (by omega) q hq hdq).1.trans (by linarith only [H])
  let E := sourceCoefficientExcess q n (fun _ => deformationQuotient q) 1
  have hh := w.mass_lower n hw δ ((ENNReal.ofReal E).toReal/A) (le_of_not_ge hs)
    (div_nonneg ENNReal.toReal_nonneg hA.le)
    (maximizer_circle_excess_on_chord n (by omega) q hq hdq hc hm hu δ rfl hδ w.slope T
      (Rat.cast_nonneg.mpr hw.2.2.1) hT (hU.trans hKT) hLen)
  have lower := mul_le_mul_of_nonneg_left hh hA.le
  rw [mul_add,←mul_assoc,show A*((ENNReal.ofReal E).toReal/A)=(ENNReal.ofReal E).toReal by field_simp] at lower
  have upper := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (collinear_circle_mass n (by omega) (A*(w.line:ℝ)) hL hline q hq hdq hc hu)
  change (length q+ENNReal.ofReal E+ENNReal.ofReal (A*(w.line:ℝ)*δ^(n:ℝ)⁻¹)).toReal ≤ _ at upper
  have hfin := (length_lt_top q (by omega)).ne
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin,ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hL (Real.rpow_nonneg hδ.le _)),
    ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg n (by omega))] at upper
  by_contra! hbad
  have hmod := ENNReal.toReal_mono hfin hbad
  change mobiusUniversalBound n < (length (model n)).toReal+A*(w.gap:ℝ) at hgap
  linarith only [lower,upper,hmod,hgap]
theorem comparison_and_equality_of_stationary_circle_row (n : ℕ) (hn : 6≤n)
    (w : FiniteCircleRow) (hw : w.valid n) (T : ℝ) (hT : 0<T)
    (hU : mobiusUniversalBound n/(2*Real.pi)-1≤T)
    (hKT : T≤(w.slope:ℝ)^2)
    (hgap : mobiusUniversalBound n < (length (model n)).toReal+(1+1/T)*(w.gap:ℝ))
    (hcut : (w.cutoff:ℝ)≤1/(128*(n:ℝ)^2))
    (hl : (3/4:ℝ)<(1+1/T)*(w.line:ℝ))
    (hline : CollinearLineBound n ((1+1/T)*(w.line:ℝ)))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  exact comparison_and_equality_of_stationary_arc_row n hn w hw T hT hU hKT hgap
    (shortArcCutoff_of_old_cutoff n hn _ _ hcut hl.le) (by linarith only [hl]) hline p hp hd
end EHP
end
end
section
noncomputable section
open Polynomial Complex
namespace EHP
open Certificates
theorem degree_fifteen_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=15) :
    length p≤length (model 15) ∧ (length p=length (model 15) ↔ IsExtremalForm 15 p) := by
  let w := FiniteCircle.row15
  have hline : (1+1/(9/2:ℝ))*(w.line:ℝ)=2047/2500 := by
    change (1+1/(9/2:ℝ))*((18423/27500:ℚ):ℝ)=2047/2500
    norm_num
  have hgap : (1+1/(9/2:ℝ))*(w.gap:ℝ)=7371/10000 := by
    change (1+1/(9/2:ℝ))*((66339/110000:ℚ):ℝ)=7371/10000
    norm_num
  have hslope := (Rat.cast_le (K:=ℝ)).mpr FiniteCircle.checked15.2
  push_cast at hslope
  apply comparison_and_equality_of_stationary_circle_row 15 (by decide) w FiniteCircle.checked15.1
    (9/2) (by norm_num) fifteen_universal_energy hslope (by rw [hgap]; exact fifteen_universal_gap)
    _ (by rw [hline]; norm_num) (by rw [hline]; exact collinear_line_bound_fifteen) p hp hd
  change ((1/28800:ℚ):ℝ)≤1/(128*(15:ℝ)^2)
  norm_num
theorem comparison_and_equality_of_degree_ge_15 (n : ℕ) (hn : 15≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  rcases eq_or_lt_of_le hn with he | hlarge
  · rw [← he]
    exact degree_fifteen_comparison_and_equality p hp (hd.trans he.symm)
  · exact comparison_and_equality_of_degree_ge_16 n (by omega) p hp hd
end EHP
end
end
