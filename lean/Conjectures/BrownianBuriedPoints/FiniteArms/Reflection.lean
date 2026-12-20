import Conjectures.BrownianBuriedPoints.FiniteArms.Angles

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules BrownianBuriedPoints.InfiniteArms,
FiniteContact, Excursions, FrozenTargets and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

namespace Cuts
variable {ι : Type} (p : ι → ℂ →L[ℝ] ℝ)
  {c ε a b d : ℝ} {f g : Ω} {P : Measure F} [IsProbabilityMeasure P]

def line (a : ℝ) := {z : ℂ | z.re = -a}
def survives (a : ℝ) := {f : Ω | 6 ≤ (X f 1).re ∧ ∀ t ∈ I_unit, -a ≤ (X f t).re}

lemma hit_line (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 < a) (ha' : a < 1) : ∀ᵐ f ∂P.prod P, f ∈ hits (line a) 0 := by
  let μ := P.prod P
  have hz : ‖(2:ℂ)‖ = 2 := by norm_num
  have hle (R : ℝ) (hr : 2 < R) :
      μ.real (hits (line a) 0)ᶜ ≤ Real.log 2 / Real.log R := by
    have h' := annulusExitProb_eq_log hB zero_lt_one (by linarith : 1 < R)
      (show 1 < ‖(2:ℂ)‖ by rw [hz]; norm_num) (hz.trans_lt hr)
    rw [hz,div_one,div_one] at h'
    refine le_trans (outer_mono ?_) h'.le
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal,
      ae_annulusHitOuter_or_inner hB (show 1 < ‖(2:ℂ)‖ by rw [hz]; norm_num) (hz.trans_lt hr)]
      with f hf hh hno
    apply hh.resolve_right
    rintro ⟨t,ht,_,he⟩
    have h := (le_abs_self _).trans (Complex.abs_re_le_norm (2 + X f t))
    rw [he,Complex.add_re,show (2:ℂ).re = 2 by norm_num] at h
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' ht.le
      (Complex.continuous_re.comp (continuous_X f)).continuousOn
      (show -a ∈ Icc (X f t).re (X f 0).re from ⟨by linarith,by simp [hf,ha.le]⟩)
    exact hno ⟨s,hs.1,by change (0 + X f s).re = -a; rw [zero_add]; exact hs'⟩
  have hzero := ge_of_tendsto (tendsto_const_nhds.div_atTop
    (a := Real.log 2) Real.tendsto_log_atTop)
    ((eventually_gt_atTop (2:ℝ)).mono hle)
  rw [ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm hzero measureReal_nonneg)

set_option maxHeartbeats 800000 in
lemma reflection (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 < a) (ha' : a < 1) :
    (P.prod P).real {f | (X f 1).re ∈ Icc 6 (6+a)} ≤ (P.prod P).real (survives a) := by
  let μ := P.prod P
  let E := {f : Ω | 6 ≤ (X f 1).re}
  let D := {f : Ω | 6+2*a ≤ (X f 1).re}
  let A := {f : Ω | (X f 1).re ∈ Icc 6 (6+a)}
  have hd : MeasurableSet D := (isClosed_le continuous_const (Complex.continuous_re.comp
    (continuous_X_uncurry.comp (continuous_id.prodMk continuous_const)))).measurableSet
  have hE : MeasurableSet E := (isClosed_le continuous_const (Complex.continuous_re.comp
    (continuous_X_uncurry.comp (continuous_id.prodMk continuous_const)))).measurableSet
  have hS : MeasurableSet (survives a) := by
    apply IsClosed.measurableSet
    simp only [survives,ofPred_and,ofPred_forall]
    have hc (u : ℝ) : Continuous (fun f => (X f u).re) :=
      Complex.continuous_re.comp (continuous_X_uncurry.comp (continuous_id.prodMk continuous_const))
    exact (isClosed_le continuous_const (hc 1)).inter
      (isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le continuous_const (hc t))
  have hp := hB.toIsPreBrownianReal
  have hr := measurePreserving_rotMap2 hp Real.pi
  have neg (g : Ω) (t : ℝ) : X (rotMap2 Real.pi g) t = -X g t := by
    rw [X_rotMap2,Complex.exp_pi_mul_I,neg_one_mul]
  have hl : IsClosed (line a) := isClosed_eq Complex.continuous_re continuous_const
  have hf := hit_line hB ha ha'
  have hg := first_law hp hl hf
  have hm := hr.comp (hg.comp ((MeasurePreserving.id μ).prod hr))
  have hcost : μ.real (E \ survives a) ≤ μ.real D := by
    rw [← hg.measureReal_preimage (hE.diff hS).nullMeasurableSet,
      ← hm.measureReal_preimage hd.nullMeasurableSet]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    have h₁ : ∀ᵐ q ∂μ.prod μ, q.1 ∈ hits (line a) 0 ∧ X q.1 0 = 0 :=
      Measure.quasiMeasurePreserving_fst.ae (hf.and (ae_X_zero hp))
    have h₂ : ∀ᵐ q ∂μ.prod μ, X q.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae (ae_X_zero hp)
    filter_upwards [h₁,h₂] with q hq hq' h
    let t := first (line a) 0 q.1
    let W := paste t q.1 q.2
    have h6 : 6 ≤ (X W 1).re := h.1
    have ht : (t:ℝ) ≤ 1 := by
      by_contra! hn
      apply h.2
      refine ⟨h6,?_⟩
      intro u hu
      rw [X_paste_before (hu.2.trans hn.le)]
      by_contra! h'
      obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hu.1
        (Complex.continuous_re.comp (continuous_X q.1)).continuousOn
        (show -a ∈ Icc (X q.1 u).re (X q.1 0).re from
          ⟨h'.le,by rw [hq.2,Complex.zero_re]; linarith⟩)
      exact hn.not_ge ((first_le (K := line a) (z := 0) (f := q.1)
        (u := s) ⟨hs.1,by rw [zero_add]; exact he⟩).trans (hs.2.trans hu.2))
    have ht' : (0 + X q.1 t).re = -a := (first_mem hl hq.1).2
    rw [zero_add] at ht'
    have e := X_paste_after (t := t) (sub_nonneg.mpr ht) q.1 q.2 hq'
    have e' := X_paste_after (t := t) (sub_nonneg.mpr ht) q.1 (rotMap2 Real.pi q.2)
      (by rw [neg,hq',neg_zero])
    rw [add_sub_cancel] at e e'
    change 6+2*a ≤ (X (rotMap2 Real.pi (paste t q.1 (rotMap2 Real.pi q.2))) 1).re
    rw [neg,e',neg,Complex.neg_re,Complex.add_re,Complex.neg_re]
    unfold W at h6
    rw [e,Complex.add_re] at h6
    linarith
  have h1 := measureReal_inter_add_sdiff (μ := μ) (s := E) hd
  have h2 := measureReal_inter_add_sdiff (μ := μ) (s := E) hS
  have hde : D ⊆ E := fun _ h => le_trans (by linarith : 6 ≤ 6+2*a) h
  rw [inter_eq_self_of_subset_right hde] at h1
  have hsub : A ⊆ E \ D := fun _ h => ⟨h.1,not_le.mpr (h.2.trans_lt (by linarith))⟩
  change μ.real A ≤ μ.real (survives a)
  linarith only [h1,h2,hcost,measureReal_mono (μ := μ) hsub,
    measureReal_mono (μ := μ) (inter_subset_right (s := E) (t := survives a))]
end Cuts

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
