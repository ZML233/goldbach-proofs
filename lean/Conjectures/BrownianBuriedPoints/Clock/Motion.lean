import Conjectures.BrownianBuriedPoints.Clock.Grid

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

def fourth (P : Measure F) := (∫⁻ f, (dyadicSum f)^4 ∂P).toReal
def high (r : ℝ) := {f : F | (ENNReal.ofReal (1/(256*r^3)))^4 ≤ (dyadicSum f)^4}
def large (r : ℝ) := {f : Ω | ∃ t ∈ I_unit, 1/(128*r^3) < ‖X f t‖}

variable {P : Measure F} [IsProbabilityMeasure P] {r a b : ℝ}

lemma high_bound (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (hr : 0 < r) :
    P (high r) ≤ ENNReal.ofReal (fourth P * 256^4 * r^12) := by
  have ht : 0 < 1/(256*r^3) := by positivity
  have he : 0 < ENNReal.ofReal (1/(256*r^3)) := ENNReal.ofReal_pos.mpr ht
  refine (meas_ge_le_lintegral_div (μ := P)
    (measurable_dyadicSum.pow_const 4).aemeasurable (pow_ne_zero 4 he.ne') (by finiteness)).trans ?_
  have h : ENNReal.ofReal (fourth P) = ∫⁻ f, (dyadicSum f)^4 ∂P :=
    ENNReal.ofReal_toReal (lintegral_dyadicSum_pow4_lt_top hB).ne
  rw [← h,← ENNReal.ofReal_pow ht.le,← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by field_simp)

lemma large_bound (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (hr : 0 < r) :
    (P.prod P) (large r) ≤ ENNReal.ofReal (2 * (fourth P * 256^4) * r^12) := by
  have hf (f : F) (h : f 0 = 0) (hn : f ∉ high r) (t) (ht : t ∈ I_unit) :
      ‖f t.toNNReal‖ ≤ 1/(256*r^3) := by
    by_contra! h'
    have he := enorm_le_dyadicSum f h t ht
    rw [Real.eNorm_eq_ofReal_abs,← Real.norm_eq_abs] at he
    exact hn (pow_le_pow_left' ((ENNReal.ofReal_le_ofReal h'.le).trans he) _)
  have hsub : large r ≤ᵐ[P.prod P] (Prod.fst ⁻¹' high r ∪ Prod.snd ⁻¹' high r) := by
    have h₁ : ∀ᵐ f ∂P.prod P, f.1 0 = 0 :=
      Measure.quasiMeasurePreserving_fst.ae hB.eval_zero_ae_eq_zero
    have h₂ : ∀ᵐ f ∂P.prod P, f.2 0 = 0 :=
      Measure.quasiMeasurePreserving_snd.ae hB.eval_zero_ae_eq_zero
    filter_upwards [h₁,h₂] with f hf₁ hf₂ h
    obtain ⟨t,ht,ht'⟩ := h
    by_contra hn
    have hn' := not_or.mp (show ¬(f.1 ∈ high r ∨ f.2 ∈ high r) from hn)
    apply ht'.not_ge
    unfold X
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real]
    have he : 1/(128*r^3) = 1/(256*r^3) + 1/(256*r^3) := by field_simp; ring
    rw [he]
    exact add_le_add (hf _ hf₁ hn'.1 t ht) (hf _ hf₂ hn'.2 t ht)
  have hp : 0 ≤ fourth P := ENNReal.toReal_nonneg
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  have h₁ : (P.prod P) (Prod.fst ⁻¹' high r) ≤ _ :=
    measurePreserving_fst.measure_preimage_le (high r)
  have h₂ : (P.prod P) (Prod.snd ⁻¹' high r) ≤ _ :=
    measurePreserving_snd.measure_preimage_le (high r)
  refine (add_le_add (h₁.trans (high_bound hB hr)) (h₂.trans (high_bound hB hr))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

def quiet (f : Ω) (a b r : ℝ) := ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (X f s) (X f t) ≤ r/64

end
end Conjectures.BrownianBuriedPoints.ClockAux
