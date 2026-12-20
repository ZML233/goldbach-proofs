import Conjectures.Erdos.P114.M0713
import Conjectures.Erdos.P114.M0067
noncomputable section
open Polynomial Metric
open scoped ENNReal
namespace EHP.Certificates
theorem DiameterCell.mass_lower_of_cover (n : ℕ) (hn : 0 < n) {L K gap left right : ℚ}
    (cs : List DiameterCell) (hcover : DiameterCell.covers n L K gap right left cs = true)
    (hL : 0 ≤ (L:ℝ)) (hK : 0 ≤ (K:ℝ)) {δ E : ℝ}
    (hlo : (left:ℝ) ≤ δ) (hhi : δ ≤ (right:ℝ))
    (he : ∀ C : ℝ, 0 ≤ C → C^2+δ^2 ≤ 1 → δ ≤ 4/5 →
      (157/25:ℝ)*(circleCoefficient n:ℝ)^2*
        (max 0 ((circleCoefficient n:ℝ)*C-(K:ℝ)*δ))^2 ≤ E) :
    (gap:ℝ) ≤ (L:ℝ)*δ^(n:ℝ)⁻¹+E := by
  induction cs generalizing left with
  | nil => simp [DiameterCell.covers] at hcover
  | cons c cs ih =>
    simp only [DiameterCell.covers, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hcover
    by_cases h : δ ≤ (c.upper:ℝ)
    · exact c.mass_lower n hn hcover.1 hL hK hlo h he
    · rcases hcover.2 with hlast | hrest
      · exact False.elim (h (hhi.trans (Rat.cast_le.mpr hlast)))
      · exact ih hrest (le_of_not_ge h)
end EHP.Certificates
namespace EHP
open Certificates
theorem not_maximizing_of_diameter_cover_with_chord_mean (n : ℕ) (hn : 2 ≤ n) (J : ℕ)
    {l K gap left right : ℚ} (cs : List DiameterCell)
    (hcover : DiameterCell.covers n l K gap right left cs = true)
    (A T L : ℝ) (hA : 0 ≤ A) (hT : 0 < T) (hL : 0 ≤ L)
    (hl : 0 ≤ (l:ℝ)) (hK : 0 ≤ (K:ℝ))
    (henergy : mobiusUniversalBound n/(2*Real.pi)-1 ≤ T) (hchord : ChordExteriorCoefficientBound n K)
    (hweight : A*(circleCoefficient n:ℝ)^2 ≤ selectedCircleWeight n J T)
    (hline : CollinearLineBound n L) (hlL : ∀ δ : ℝ, (left:ℝ) ≤ δ → δ ≤ (right:ℝ) → 0 ≤ δ → δ ≤ 1 →
      A*(l:ℝ) ≤ L*chordMeanFactor n δ)
    (hgap : mobiusUniversalBound n < (length (model n)).toReal + A*(gap:ℝ))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hpos : 0 < diam (criticalValues p))
    (hlo : (left:ℝ) ≤ diam (criticalValues p)/2)
    (hhi : diam (criticalValues p)/2 ≤ (right:ℝ)) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p) := by
  intro hm
  have hu := critical_values_on_unit_circle_of_maximal n hn p hp hd hm
  obtain ⟨E,_,he,hupp⟩ := selected_circle_mass_at_maximizer_with_chord_mean n hn J A T L K
    hT hL henergy hchord hweight hline p hp hd hc
    (fun ζ hζ => hu _ ⟨ζ,hζ,rfl⟩) hpos hm
  have hlow := DiameterCell.mass_lower_of_cover n (by omega) cs hcover hl hK hlo hhi he
  have hlsub := hlL _ hlo hhi (half_pos hpos).le
    (half_diam_unit_criticalValues_le_one p (fun ζ hζ => hu _ ⟨ζ,hζ,rfl⟩))
  have hlin := mul_le_mul_of_nonneg_right hlsub
    (Real.rpow_nonneg (half_pos hpos).le (n:ℝ)⁻¹)
  have hmod := ENNReal.toReal_mono (length_lt_top p (by omega)).ne
    (hm (model n) (monic_X_pow_sub_C 1 (by omega : n ≠ 0)) (natDegree_X_pow_sub_C (1 : ℂ)))
  have hscaled := mul_le_mul_of_nonneg_left hlow hA
  linarith only [hscaled,hlin,hupp,hgap,hmod]
theorem not_maximizing_of_diameter_cover_of_chord (n : ℕ) (hn : 2 ≤ n) (J : ℕ)
    {l K gap left right : ℚ} (cs : List DiameterCell)
    (hcover : DiameterCell.covers n l K gap right left cs = true)
    (A T L : ℝ) (hA : 0 ≤ A) (hT : 0 < T) (hL : 0 ≤ L)
    (hl : 0 ≤ (l:ℝ)) (hK : 0 ≤ (K:ℝ))
    (henergy : mobiusUniversalBound n/(2*Real.pi)-1 ≤ T) (hchord : ChordExteriorCoefficientBound n K)
    (hweight : A*(circleCoefficient n:ℝ)^2 ≤ selectedCircleWeight n J T)
    (hline : CollinearLineBound n L) (hlL : A*(l:ℝ) ≤ L)
    (hgap : mobiusUniversalBound n < (length (model n)).toReal + A*(gap:ℝ))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hpos : 0 < diam (criticalValues p))
    (hlo : (left:ℝ) ≤ diam (criticalValues p)/2)
    (hhi : diam (criticalValues p)/2 ≤ (right:ℝ)) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p) := by
  refine not_maximizing_of_diameter_cover_with_chord_mean n hn J cs hcover A T L hA hT hL
    hl hK henergy hchord hweight hline ?_ hgap p hp hd hc hpos hlo hhi
  intro δ _ _ hδ hδ₁
  exact hlL.trans (le_mul_of_one_le_right hL (one_le_chordMeanFactor n hδ hδ₁))
theorem not_maximizing_of_diameter_cover (n : ℕ) (hn : 2 ≤ n) (J : ℕ)
    {l K gap left right : ℚ} (cs : List DiameterCell)
    (hcover : DiameterCell.covers n l K gap right left cs = true)
    (A T L : ℝ) (hA : 0 ≤ A) (hT : 0 < T) (hL : 0 ≤ L)
    (hl : 0 ≤ (l:ℝ)) (hK : 0 ≤ (K:ℝ))
    (henergy : mobiusUniversalBound n/(2*Real.pi)-1 ≤ T) (hslope : T ≤ (K:ℝ)^2)
    (hweight : A*(circleCoefficient n:ℝ)^2 ≤ selectedCircleWeight n J T)
    (hline : CollinearLineBound n L) (hlL : A*(l:ℝ) ≤ L)
    (hgap : mobiusUniversalBound n < (length (model n)).toReal + A*(gap:ℝ))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hpos : 0 < diam (criticalValues p))
    (hlo : (left:ℝ) ≤ diam (criticalValues p)/2)
    (hhi : diam (criticalValues p)/2 ≤ (right:ℝ)) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p) := by
  exact not_maximizing_of_diameter_cover_of_chord n hn J cs hcover A T L hA hT hL hl hK
    henergy (chordExteriorCoefficientBound_of_energy n hn K hK (henergy.trans hslope))
    hweight hline hlL hgap p hp hd hc hpos hlo hhi
end EHP
