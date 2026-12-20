import Conjectures.Erdos.P114.M0413
import Conjectures.Erdos.P114.M0121
import Conjectures.Erdos.P114.M0547
noncomputable section
open Polynomial Complex Metric Set
namespace EHP
theorem comparison_and_equality_of_maximizer_positive_diameter (n : ℕ) (hn : 2≤n)
    (hstrict : ∀ p : ℂ[X], p.Monic → p.natDegree=n → IsCentered p →
      (∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) → 0<diam (criticalValues p) →
      (∀ q : ℂ[X], q.Monic → q.natDegree=n → length q≤length p) → length p<length (model n)) :
    ∀ p : ℂ[X], p.Monic → p.natDegree=n →
      length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  have hn₀ : 0<n := by omega
  have hmon : (model n).Monic := monic_X_pow_sub_C 1 hn₀.ne'
  have hdeg : (model n).natDegree=n := by
    simpa only [model, map_one] using (natDegree_X_pow_sub_C (n := n) (1 : ℂ))
  have hform (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
      (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=n → length q≤length p) : IsExtremalForm n p := by
    let q := centeredPolynomial p
    obtain ⟨hq,hdq,hcq,hlq⟩ := centeredPolynomial_spec p hp (by omega)
    have hm' (r : ℂ[X]) (hr : r.Monic) (hdr : r.natDegree=n) : length r≤length q := by
      change length r≤length (centeredPolynomial p)
      rw [hlq]
      exact hm r hr hdr
    have hunit := critical_values_on_unit_circle_of_maximal n hn q hq (hdq.trans hd) hm'
    have huc (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : ‖q.eval ζ‖=1 := hunit _ ⟨ζ,hζ,rfl⟩
    have hdiam : diam (criticalValues q)≤0 := by
      by_contra! he
      exact (not_lt_of_ge (hm' (model n) hmon hdeg)) (hstrict q hq (hdq.trans hd) hcq huc he hm')
    obtain ⟨v,hv⟩ := criticalValues_nonempty_of_two_le q (by change 2≤(centeredPolynomial p).natDegree; omega)
    have hsingle (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : q.eval ζ=v := by
      have hpos : 0<q.natDegree := by change 0<(centeredPolynomial p).natDegree; omega
      have hh := dist_le_diam_of_mem (criticalValues_finite q hpos).isCompact.isBounded
        (show q.eval ζ∈criticalValues q from ⟨ζ,hζ,rfl⟩) hv
      exact dist_eq_zero.mp (le_antisymm (hh.trans hdiam) dist_nonneg)
    have hall (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : p.eval ζ=v := by
      have he := hsingle (ζ-centeringShift p)
        ((isCriticalPoint_comp_translate p (centeringShift p) ζ).mpr hζ)
      simpa only [q,centeredPolynomial,eval_comp,eval_add,eval_X,eval_C,sub_add_cancel] using he
    simpa only [hd] using isExtremalForm_of_single_unit_critical_value p hp (by omega) v (hunit v hv) hall
  obtain ⟨q,hq,hdq,_,hm⟩ := exists_length_maximizer n hn₀
  have hm' := length_eq_model_of_isExtremalForm hn₀ (hform q hq hdq hm)
  have hall (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) : length p≤length (model n) :=
    (hm p hp hd).trans_eq hm'
  intro p hp hd
  refine ⟨hall p hp hd,?_,length_eq_model_of_isExtremalForm hn₀⟩
  intro he
  apply hform p hp hd
  intro r hr hdr
  rw [he]
  exact hall r hr hdr
theorem comparison_and_equality_of_positive_diameter (n : ℕ) (hn : 2≤n)
    (hstrict : ∀ p : ℂ[X], p.Monic → p.natDegree=n → IsCentered p →
      (∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) → 0<diam (criticalValues p) →
      length p<length (model n)) :
    ∀ p : ℂ[X], p.Monic → p.natDegree=n →
      length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) :=
  comparison_and_equality_of_maximizer_positive_diameter n hn
    (fun p hp hd hc hu hpos _ => hstrict p hp hd hc hu hpos)
end EHP
