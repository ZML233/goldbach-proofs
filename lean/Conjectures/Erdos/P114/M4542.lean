import Conjectures.Erdos.P114.M4533
import Conjectures.Erdos.P114.M4486
import Conjectures.Erdos.P114.M0714
import Conjectures.Erdos.P114.M4365
import Conjectures.Erdos.P114.M4541
noncomputable section
open Polynomial Metric
open scoped ENNReal
namespace EHP
open Certificates
theorem octic_chord_exterior_coefficient : ChordExteriorCoefficientBound 8 (53/100) :=
  chordExteriorCoefficientBound_of_projection 8 (by decide) _ octic_normalized_exterior_projection
theorem octic_not_maximizing_laurent (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p) (hlo : 3/25≤diam (criticalValues p)/2)
    (hhi : diam (criticalValues p)/2≤7/12) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=8 → length q≤length p) := by
  refine not_maximizing_of_diameter_cover_with_chord_mean 8 (by decide) 8
    FiniteCircle.octicLaurentCells FiniteCircle.octicLaurentCells_checked
    (1589/1000) (21263/10000) (77/100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) octic_universal_energy ?_ ?_ collinear_line_bound_eight
    ?_ ?_ p hp hd hc (by linarith only [hlo]) ?_ ?_
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using octic_chord_exterior_coefficient
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
      pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
  · intro δ _ hδ hδ₀ _
    have hδ' : δ≤7/12 := by simpa only [Rat.cast_div,Rat.cast_ofNat] using hδ
    have hs := pow_le_pow_left₀ hδ₀ hδ' 2
    norm_num [chordMeanFactor] at hs ⊢
    linarith only [hs]
  · convert octic_universal_gap using 1; norm_num
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using hlo
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using hhi
theorem degree_eight_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8) :
    length p≤length (model 8) ∧ (length p=length (model 8) ↔ IsExtremalForm 8 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 8 (by decide) _ p hp hd
  intro q hq hdq hc _ hpos hm
  obtain ⟨hlo,hhi⟩ := octic_maximizer_diameter_interval q hq hdq hc hm hpos
  exact False.elim (octic_not_maximizing_laurent q hq hdq hc hlo.le hhi.le hm)
theorem comparison_and_equality_of_degree_ge_8 (n : ℕ) (hn : 8≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  by_cases h : n=8
  · rw [h]
    exact degree_eight_comparison_and_equality p hp (hd.trans h)
  · exact comparison_and_equality_of_degree_ge_9 n (by omega) p hp hd
end EHP
