import Conjectures.Erdos.P114.M0745
import Conjectures.Erdos.P114.M0413
noncomputable section
open Polynomial Complex Set
open scoped ENNReal
namespace EHP
theorem cubic_centered_maximizer_single_value (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=3) (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=3 → length q≤length p) :
    ∃ v : ℂ, ‖v‖=1 ∧ ∀ ζ, IsCriticalPoint p ζ → p.eval ζ=v := by
  have hunit := critical_values_on_unit_circle_of_maximal 3 (by norm_num) p hp hd hm
  obtain ⟨ζ,hform⟩ := centered_cubic_normal_form p hp hd hc
  have hcv : criticalValues p={p.coeff 0-2*ζ^3,p.coeff 0+2*ζ^3} := by
    conv_lhs => rw [hform]
    exact cubicNormalPolynomial_critical_values ζ (p.coeff 0)
  have hminus : ‖p.coeff 0-2*ζ^3‖=1 := hunit _ (by rw [hcv]; simp)
  have hplus : ‖p.coeff 0+2*ζ^3‖=1 := hunit _ (by rw [hcv]; simp)
  have hζ : ζ=0 := by
    by_contra hζ
    have hlt := cubic_unit_distinct_strict ζ (p.coeff 0) hζ hminus hplus
    rw [←hform] at hlt
    have hmodel := hm (model 3)
      (by change (X^3-C (1:ℂ)).Monic; exact monic_X_pow_sub_C 1 (by norm_num))
      (by change (X^3-C (1:ℂ)).natDegree=3; rw [natDegree_X_pow_sub_C])
    exact (not_lt_of_ge hmodel) hlt
  refine ⟨p.coeff 0,by simpa only [hζ,zero_pow (by norm_num : (3:ℕ)≠0),
    mul_zero,sub_zero] using hminus,?_⟩
  intro z hz
  have hv : p.eval z∈criticalValues p := ⟨z,hz,rfl⟩
  rw [hcv,hζ] at hv
  simpa using hv
theorem cubic_maximizer_form (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=3)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=3 → length q≤length p) :
    IsExtremalForm 3 p := by
  obtain ⟨hq,hdq,hcq,hlq⟩ := centeredPolynomial_spec p hp (by omega)
  have hmq : ∀ q : ℂ[X], q.Monic → q.natDegree=3 → length q≤length (centeredPolynomial p) := by
    intro q hq hdq
    rw [hlq]
    exact hm q hq hdq
  obtain ⟨v,hv,hall⟩ := cubic_centered_maximizer_single_value (centeredPolynomial p)
    hq (hdq.trans hd) hcq hmq
  have hsingle (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : p.eval ζ=v := by
    have hh := hall (ζ-centeringShift p)
      ((isCriticalPoint_comp_translate p (centeringShift p) ζ).mpr hζ)
    simpa only [centeredPolynomial, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel] using hh
  simpa only [hd] using
    isExtremalForm_of_single_unit_critical_value p hp (by omega) v hv hsingle
theorem cubic_length_comparison (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=3) :
    length p≤length (model 3) := by
  obtain ⟨q,hq,hdq,_,hm⟩ := exists_length_maximizer 3 (by norm_num)
  have hform := cubic_maximizer_form q hq hdq hm
  exact (hm p hp hd).trans_eq (length_eq_model_of_isExtremalForm (by norm_num) hform)
theorem cubic_equality_classification (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=3) :
    length p=length (model 3) ↔ IsExtremalForm 3 p := by
  constructor
  · intro he
    apply cubic_maximizer_form p hp hd
    intro q hq hdq
    rw [he]
    exact cubic_length_comparison q hq hdq
  · exact length_eq_model_of_isExtremalForm (by norm_num)
end EHP
