import Conjectures.Erdos.P114.M0691
import Conjectures.Erdos.P114.M0712
noncomputable section
open Polynomial Complex Metric Set
open scoped ENNReal
namespace EHP
open Certificates
def ChordExteriorCoefficientBound (n : ℕ) (K : ℝ) : Prop :=
  ∀ (q : ℂ[X]), q.Monic → q.natDegree=n → IsCentered q →
    (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
    ∀ (c : ℂ) (δ : ℝ), 0<δ → δ≤4/5 → ‖c‖^2+δ^2=1 →
    (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ-c‖≤δ) →
    ∀ (g H : ℂ → ℂ), g 0=1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial q) t (g t)=1) →
    H 0=1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) →
    (1-(n:ℝ)⁻¹)/2*‖c‖-K*δ ≤ ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖
theorem chordExteriorCoefficientBound_of_energy (n : ℕ) (hn : 2≤n) (K : ℝ) (hK : 0≤K)
    (he : mobiusUniversalBound n/(2*Real.pi)-1≤K^2) : ChordExteriorCoefficientBound n K := by
  intro q hq hd _ _ c δ hδ hsmall _ hball g H hg0 hga hg hH0 hHa hH
  exact disk_exterior_coefficient_lower n hn q hq hd c δ hδ (by linarith only [hsmall])
    hball K hK he g H hg0 hga hg hH0 hHa hH
theorem selected_circle_mass_at_maximizer_with_chord_mean (n : ℕ) (hn : 2 ≤ n) (J : ℕ)
    (A T L K : ℝ) (hT : 0 < T) (hL : 0 ≤ L)
    (henergy : mobiusUniversalBound n/(2*Real.pi)-1 ≤ T) (hchord : ChordExteriorCoefficientBound n K)
    (hweight : A*(circleCoefficient n:ℝ)^2 ≤ selectedCircleWeight n J T)
    (hline : CollinearLineBound n L)
    (q : ℂ[X]) (hq : q.Monic) (hdq : q.natDegree = n) (hc : IsCentered q)
    (hu : ∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖ = 1)
    (hpos : 0 < diam (criticalValues q))
    (hm : ∀ p : ℂ[X], p.Monic → p.natDegree = n → length p ≤ length q) :
    ∃ E : ℝ, 0 ≤ E ∧
      (∀ C : ℝ, 0 ≤ C → C^2 + (diam (criticalValues q)/2)^2 ≤ 1 →
        diam (criticalValues q)/2 ≤ 4/5 →
        (157/25:ℝ)*(circleCoefficient n:ℝ)^2*
          (max 0 ((circleCoefficient n:ℝ)*C-K*(diam (criticalValues q)/2)))^2 ≤ E) ∧
      (length q).toReal + A*E + L*(diam (criticalValues q)/2)^(n:ℝ)⁻¹*
        chordMeanFactor n (diam (criticalValues q)/2) ≤
        mobiusUniversalBound n := by
  let δ := diam (criticalValues q)/2
  have hδ : 0 < δ := half_pos hpos
  have hu' (ζ : ℂ) (hζ : IsCriticalPoint q ζ) := (hu ζ hζ).le
  obtain ⟨g,hg0,hga,hgp⟩ := exists_exterior_multiplier_on_unitDisk q hq (by omega) hu'
  have hg (t : ℂ) (ht : t ∈ ball 0 1) := (hgp t ht).1
  obtain ⟨H,hH0,_,hHa,hHp⟩ := exists_exterior_jacobian_square_root q (by omega) g hg0 hga hg
  have hH (t : ℂ) (ht : t ∈ ball 0 1) := (hHp t ht).1
  let y := ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖
  let B : ℝ := (circleCoefficient n : ℝ)
  have hB : 0 ≤ B := circleCoefficient_nonneg n (by omega)
  let E := 2*Real.pi*B^2*y^2
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hlen : (length q).toReal ≤ 2*Real.pi*(1+T) := by
    have he := (div_le_iff₀ Real.two_pi_pos).mp
      (show mobiusUniversalBound n/(2*Real.pi) ≤ 1+T by linarith only [henergy])
    exact (universal_length_comparison n (by omega) q hq hdq).1.trans (by linarith only [he])
  refine ⟨E,hE,?_,?_⟩
  · intro C hC hCδ hsmall
    change δ ≤ 4/5 at hsmall
    obtain ⟨c,hsq,hball⟩ := unit_circle_diameter_disk_of_le_eight_fifths (criticalValues q)
      (criticalValues_finite q (by omega)).isCompact (criticalValues_nonempty_of_two_le q (by omega))
      (by rintro _ ⟨ζ,hζ,rfl⟩; exact hu ζ hζ) (by dsimp [δ] at hsmall; linarith)
    have hcc : C ≤ ‖c‖ := (sq_le_sq₀ hC (norm_nonneg _)).mp
      (by change _ + (diam (criticalValues q)/2)^2 ≤ 1 at hCδ; linarith only [hsq,hCδ])
    have hamp := hchord q hq hdq hc hu c δ hδ hsmall hsq
      (fun ζ hζ => hball _ ⟨ζ,hζ,rfl⟩) g H hg0 hga hg hH0 hHa hH
    rw [←circleCoefficient_cast] at hamp
    have hy : max 0 (B*C-K*δ) ≤ y := max_le (norm_nonneg _)
      ((sub_le_sub_right (mul_le_mul_of_nonneg_left hcc hB) _).trans hamp)
    have hpi : (157/25:ℝ) ≤ 2*Real.pi := by linarith only [Real.pi_gt_d2]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hpi (sq_nonneg B))
      (pow_le_pow_left₀ (le_max_left _ _) hy 2) (sq_nonneg _) (by positivity)
  · have upper := collinear_selected_circle_mass_with_chord n (by omega) J L hL hline q hq hdq hc hm hpos
      g H hg0 hga hg hH0 hHa hH T hT hlen
    have hcoeff : A*E ≤ 2*Real.pi*selectedCircleWeight n J T*y^2 := by
      calc
        A*E = 2*Real.pi*(A*B^2)*y^2 := by dsimp only [E]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight Real.two_pi_pos.le) (sq_nonneg _)
    change (length q).toReal + 2*Real.pi*selectedCircleWeight n J T*y^2 +
      L*δ^(n:ℝ)⁻¹*chordMeanFactor n δ ≤ _ at upper
    linarith only [hcoeff,upper]
theorem selected_circle_mass_at_maximizer_of_chord (n : ℕ) (hn : 2 ≤ n) (J : ℕ)
    (A T L K : ℝ) (hT : 0 < T) (hL : 0 ≤ L)
    (henergy : mobiusUniversalBound n/(2*Real.pi)-1 ≤ T) (hchord : ChordExteriorCoefficientBound n K)
    (hweight : A*(circleCoefficient n:ℝ)^2 ≤ selectedCircleWeight n J T)
    (hline : CollinearLineBound n L)
    (q : ℂ[X]) (hq : q.Monic) (hdq : q.natDegree = n) (hc : IsCentered q)
    (hu : ∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖ = 1)
    (hpos : 0 < diam (criticalValues q))
    (hm : ∀ p : ℂ[X], p.Monic → p.natDegree = n → length p ≤ length q) :
    ∃ E : ℝ, 0 ≤ E ∧
      (∀ C : ℝ, 0 ≤ C → C^2 + (diam (criticalValues q)/2)^2 ≤ 1 →
        diam (criticalValues q)/2 ≤ 4/5 →
        (157/25:ℝ)*(circleCoefficient n:ℝ)^2*
          (max 0 ((circleCoefficient n:ℝ)*C-K*(diam (criticalValues q)/2)))^2 ≤ E) ∧
      (length q).toReal + A*E + L*(diam (criticalValues q)/2)^(n:ℝ)⁻¹ ≤
        mobiusUniversalBound n := by
  obtain ⟨E,hE,hcoeff,hupper⟩ := selected_circle_mass_at_maximizer_with_chord_mean n hn J
    A T L K hT hL henergy hchord hweight hline q hq hdq hc hu hpos hm
  have hfac := one_le_chordMeanFactor n (half_pos hpos).le (half_diam_unit_criticalValues_le_one q hu)
  have hdrop := le_mul_of_one_le_right
    (mul_nonneg hL (Real.rpow_nonneg (half_pos hpos).le (n:ℝ)⁻¹)) hfac
  exact ⟨E,hE,hcoeff,(add_le_add le_rfl hdrop).trans hupper⟩
theorem selected_circle_mass_at_maximizer (n : ℕ) (hn : 2 ≤ n) (J : ℕ)
    (A T L K : ℝ) (hT : 0 < T) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (henergy : mobiusUniversalBound n/(2*Real.pi)-1 ≤ T) (hslope : T ≤ K^2)
    (hweight : A*(circleCoefficient n:ℝ)^2 ≤ selectedCircleWeight n J T)
    (hline : CollinearLineBound n L)
    (q : ℂ[X]) (hq : q.Monic) (hdq : q.natDegree = n) (hc : IsCentered q)
    (hu : ∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖ = 1)
    (hpos : 0 < diam (criticalValues q))
    (hm : ∀ p : ℂ[X], p.Monic → p.natDegree = n → length p ≤ length q) :
    ∃ E : ℝ, 0 ≤ E ∧
      (∀ C : ℝ, 0 ≤ C → C^2 + (diam (criticalValues q)/2)^2 ≤ 1 →
        diam (criticalValues q)/2 ≤ 4/5 →
        (157/25:ℝ)*(circleCoefficient n:ℝ)^2*
          (max 0 ((circleCoefficient n:ℝ)*C-K*(diam (criticalValues q)/2)))^2 ≤ E) ∧
      (length q).toReal + A*E + L*(diam (criticalValues q)/2)^(n:ℝ)⁻¹ ≤
        mobiusUniversalBound n := by
  exact selected_circle_mass_at_maximizer_of_chord n hn J A T L K hT hL henergy
    (chordExteriorCoefficientBound_of_energy n hn K hK (henergy.trans hslope))
    hweight hline q hq hdq hc hu hpos hm
theorem comparison_and_equality_of_selected_arc_row (n : ℕ) (hn : 6 ≤ n)
    (J : ℕ) (w : FiniteCircleRow) (hw : w.valid n) (A T L : ℝ)
    (hA : 0 ≤ A) (hT : 0 < T) (hL : 0 ≤ L)
    (henergy : mobiusUniversalBound n/(2*Real.pi)-1 ≤ T) (hslope : T ≤ (w.slope:ℝ)^2)
    (hweight : A*(circleCoefficient n:ℝ)^2 ≤ selectedCircleWeight n J T)
    (hLw : A*(w.line:ℝ) ≤ L)
    (hgap : mobiusUniversalBound n < (length (model n)).toReal+A*(w.gap:ℝ))
    (hcut : ShortArcCutoff n (w.cutoff:ℝ) L) (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) :
    length p ≤ length (model n) ∧ (length p = length (model n) ↔ IsExtremalForm n p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter n (by omega) _ p hp hd
  intro q hq hdq hc hu hpos hm
  let δ := diam (criticalValues q)/2
  have hδ : 0 < δ := half_pos hpos
  by_cases hshort : δ ≤ (w.cutoff:ℝ)
  · apply short_arc_strict_of_chord_cutoff n hn _ _ hcut _ q hq hdq hc hu hpos hshort
    intro F hF hdeg hD hreal
    exact collinear_real_normalized_bound n (by omega) _ hline F hF hdeg hD hreal
  obtain ⟨E,hE,he,upper⟩ := selected_circle_mass_at_maximizer n (by omega) J
    A T L w.slope hT hL (Rat.cast_nonneg.mpr hw.2.2.1) henergy hslope hweight hline
    q hq hdq hc hu hpos hm
  have lower := w.mass_lower n hw δ E (le_of_not_ge hshort) hE he
  have hlin := mul_le_mul_of_nonneg_right hLw (Real.rpow_nonneg hδ.le (n:ℝ)⁻¹)
  change (length q).toReal + A*E + L*δ^(n:ℝ)⁻¹ ≤ _ at upper
  by_contra! hbad
  have hmodel := ENNReal.toReal_mono (length_lt_top q (by omega)).ne hbad
  linarith only [mul_le_mul_of_nonneg_left lower hA,hlin,upper,hgap,hmodel]
end EHP
