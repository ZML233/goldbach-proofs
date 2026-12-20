import Conjectures.Erdos.P114.M2572
import Conjectures.Erdos.P114.M2567
import Conjectures.Erdos.P114.M0413
noncomputable section
open Polynomial Complex Set Metric
open scoped Topology ENNReal
namespace EHP
theorem quartic_positive_critical_diameter_strict (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) :
    length p < length (model 4) := by
  by_cases hsmall : diam (criticalValues p)≤32/625
  · exact quartic_small_diameter_strict p hp hd hc hcv hpos hsmall
  · exact quartic_diameter_ge_improved_cutoff_strict p hp hd hc hcv (by linarith)
theorem quartic_centered_maximizer_single_value (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=4) (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=4 → length q≤length p) :
    ∃ v : ℂ, ‖v‖=1 ∧ ∀ ζ, IsCriticalPoint p ζ → p.eval ζ=v := by
  have hunit := critical_values_on_unit_circle_of_maximal 4 (by norm_num) p hp hd hm
  have hcv (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖=1 :=
    hunit _ ⟨ζ,hζ,rfl⟩
  have hdiam : diam (criticalValues p)=0 := by
    apply le_antisymm _ diam_nonneg
    by_contra h
    have hlt := quartic_positive_critical_diameter_strict p hp hd hc hcv (lt_of_not_ge h)
    have hmodel := hm (model 4)
      (by change (X^4-C (1:ℂ)).Monic; exact monic_X_pow_sub_C 1 (by norm_num))
      (by change (X^4-C (1:ℂ)).natDegree=4; rw [natDegree_X_pow_sub_C])
    exact (not_lt_of_ge hmodel) hlt
  obtain ⟨v,hv⟩ := criticalValues_nonempty_of_two_le p (by omega)
  refine ⟨v,hunit v hv,?_⟩
  intro ζ hζ
  have hh := dist_le_diam_of_mem (criticalValues_finite p (by omega)).isCompact.isBounded
    (show p.eval ζ∈criticalValues p from ⟨ζ,hζ,rfl⟩) hv
  rw [hdiam] at hh
  exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)
theorem quartic_maximizer_form (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=4)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=4 → length q≤length p) :
    IsExtremalForm 4 p := by
  obtain ⟨hq,hdq,hcq,hlq⟩ := centeredPolynomial_spec p hp (by omega)
  have hmq : ∀ q : ℂ[X], q.Monic → q.natDegree=4 → length q≤length (centeredPolynomial p) := by
    intro q hq hdq
    rw [hlq]
    exact hm q hq hdq
  obtain ⟨v,hv,hall⟩ := quartic_centered_maximizer_single_value (centeredPolynomial p)
    hq (hdq.trans hd) hcq hmq
  have hsingle (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : p.eval ζ=v := by
    have hh := hall (ζ-centeringShift p)
      ((isCriticalPoint_comp_translate p (centeringShift p) ζ).mpr hζ)
    simpa only [centeredPolynomial, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel] using hh
  simpa only [hd] using
    isExtremalForm_of_single_unit_critical_value p hp (by omega) v hv hsingle
theorem quartic_length_comparison (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=4) :
    length p≤length (model 4) := by
  obtain ⟨q,hq,hdq,_,hm⟩ := exists_length_maximizer 4 (by norm_num)
  have hform := quartic_maximizer_form q hq hdq hm
  exact (hm p hp hd).trans_eq (length_eq_model_of_isExtremalForm (by norm_num) hform)
theorem quartic_equality_classification (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=4) :
    length p=length (model 4) ↔ IsExtremalForm 4 p := by
  constructor
  · intro he
    apply quartic_maximizer_form p hp hd
    intro q hq hdq
    rw [he]
    exact quartic_length_comparison q hq hdq
  · exact length_eq_model_of_isExtremalForm (by norm_num)
end EHP
