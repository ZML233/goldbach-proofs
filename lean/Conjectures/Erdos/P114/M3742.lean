import Conjectures.Erdos.P114.M0715
import Conjectures.Erdos.P114.M0648
import Conjectures.Erdos.P114.M0716
import Conjectures.Erdos.P114.M0759
noncomputable section
open Polynomial Metric
open scoped ENNReal
namespace EHP
open Certificates
private theorem strict_length_of_chord_endpoint (n : ℕ) (hn : 2 ≤ n)
    (L gap a r : ℝ) (hL : 0 ≤ L) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hroot : r^n ≤ a) (hcost : gap ≤ L*(r*chordMeanFactor n a))
    (hgap : mobiusUniversalBound n < (length (model n)).toReal+gap)
    (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hpos : 0 < diam (criticalValues p)) (hdiam : a ≤ diam (criticalValues p)/2) :
    length p < length (model n) := by
  let δ := diam (criticalValues p)/2
  have hr : r ≤ a^(n:ℝ)⁻¹ := by
    apply le_of_pow_le_pow_left₀ (n:=n) (by omega) (Real.rpow_nonneg ha.1 _)
    rw [←Real.rpow_natCast (a^(n:ℝ)⁻¹) n, ←Real.rpow_mul ha.1,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)),Real.rpow_one]
    exact hroot
  have hmono := chord_mean_contribution_mono n hn ha
    ⟨(half_pos hpos).le,half_diam_unit_criticalValues_le_one p hu⟩ hdiam
  have hlower : gap ≤ L*(δ^(n:ℝ)⁻¹*chordMeanFactor n δ) :=
    hcost.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hr ((one_le_chordMeanFactor n ha.1 ha.2).trans' zero_le_one)).trans
       hmono) hL)
  have upper := length_add_chord_mean_le n hn L hL hline p hp hd hc hu hpos
  by_contra! bad
  have hmodel := ENNReal.toReal_mono (length_lt_top p (by omega)).ne bad
  change (length p).toReal+L*δ^(n:ℝ)⁻¹*chordMeanFactor n δ ≤ _ at upper
  linarith only [upper,hlower,hmodel,hgap]
theorem sextic_large_diameter_from_line (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hδ : 22/25≤diam (criticalValues p)/2) : length p < length (model 6) := by
  exact strict_length_of_chord_endpoint 6 (by decide) (73/100) (7188/10000) (22/25)
    (97891/100000) (by norm_num) (by constructor <;> norm_num) (by norm_num)
    (by norm_num [chordMeanFactor]) sextic_universal_bounds.2 hline p hp hd hc hu
    (by linarith only [hδ]) hδ
theorem sextic_middle_diameter_from_line (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hlo : 1/45≤diam (criticalValues p)/2)
    (hhi : diam (criticalValues p)/2≤7/10) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=6 → length q≤length p) := by
  refine not_maximizing_of_diameter_cover_with_chord_mean 6 (by decide) 6
    FiniteCircle.sexticLaurentCells FiniteCircle.sexticLaurentCells_checked
    (179/100) (14963/10000) (73/100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) sextic_universal_bounds.1 ?_ ?_ hline ?_ ?_
    p hp hd hc (by linarith only [hlo]) ?_ ?_
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using sextic_chord_exterior_coefficient
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
      pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
  · intro δ _ hδ hδ₀ _
    have hδ' : δ≤7/10 := by simpa only [Rat.cast_div,Rat.cast_ofNat] using hδ
    have hs := pow_le_pow_left₀ hδ₀ hδ' 2
    norm_num [chordMeanFactor] at hs ⊢
    linarith only [hs]
  · convert sextic_universal_bounds.2 using 1
    norm_num
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hlo
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using hhi
theorem septic_large_diameter_from_line (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hδ : 22/25≤diam (criticalValues p)/2) : length p < length (model 7) := by
  exact strict_length_of_chord_endpoint 7 (by decide) (367/500) (724/1000) (22/25)
    (98190/100000) (by norm_num) (by constructor <;> norm_num) (by norm_num)
    (by norm_num [chordMeanFactor]) septic_universal_bounds.2 hline p hp hd hc hu
    (by linarith only [hδ]) hδ
theorem septic_middle_diameter_from_line (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hlo : 1/98≤diam (criticalValues p)/2)
    (hhi : diam (criticalValues p)/2≤7/12) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=7 → length q≤length p) := by
  refine not_maximizing_of_diameter_cover_with_chord_mean 7 (by decide) 6
    FiniteCircle.septicLaurentCells FiniteCircle.septicLaurentCells_checked
    (167/100) (18109/10000) (367/500) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) septic_universal_bounds.1 ?_ ?_ hline ?_ ?_
    p hp hd hc (by linarith only [hlo]) ?_ ?_
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using septic_chord_exterior_coefficient
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
      pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
  · intro δ _ hδ hδ₀ _
    have hδ' : δ≤7/12 := by simpa only [Rat.cast_div,Rat.cast_ofNat] using hδ
    have hs := pow_le_pow_left₀ hδ₀ hδ' 2
    norm_num [chordMeanFactor] at hs ⊢
    linarith only [hs]
  · convert septic_universal_bounds.2 using 1
    norm_num
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hlo
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using hhi
end EHP
