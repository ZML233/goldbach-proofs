import Conjectures.BrownianBuriedPoints.FiniteArms.Wedge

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
variable {P : Measure F} [IsProbabilityMeasure P] {K h T : ℝ} {f : Ω}

/-- Stop on the two vertical lines or on leaving the horizontal band between
them. The bound on the real coordinate is built into the stopping set. -/
def wall (K h : ℝ) : Set ℂ :=
  {z | |z.re| = h ∨ (|z.re| ≤ h ∧ 4*K*h ≤ |z.im|)}

def rightFace (K h : ℝ) : Set Ω :=
  {f | (X f (first (wall K h) 0 f)).re = h}

lemma wall_closed (K h : ℝ) : IsClosed (wall K h) :=
  (isClosed_eq Complex.continuous_re.abs continuous_const).union
    ((isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im.abs))

lemma right_meas (K h : ℝ) : MeasurableSet (rightFace K h) := by
  have hm : Measurable (fun f : Ω => X f (first (wall K h) 0 f)) :=
    continuous_X_uncurry.measurable.comp
      (measurable_id.prodMk (first_meas (wall_closed K h) 0).coe_nnreal_real)
  exact measurableSet_eq_fun (Complex.continuous_re.measurable.comp hm) measurable_const

lemma wall_by (hf : X f 0 = 0) (hh : 0 < h) (ht : 0 ≤ T)
    (he : h ≤ |(X f T).re| ∨ 4*K*h ≤ |(X f T).im|) :
    ∃ s ∈ Icc (0:ℝ) T, 0 + X f s ∈ wall K h := by
  by_cases hx : h ≤ |(X f T).re|
  · obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ht
      (Complex.continuous_re.comp (continuous_X f)).abs.continuousOn
      (show h ∈ Icc |(X f 0).re| |(X f T).re| from ⟨by simp [hf,hh.le],hx⟩)
    exact ⟨s,hs,by rw [zero_add]; exact Or.inl hs'⟩
  exact ⟨T,⟨ht,le_rfl⟩,by rw [zero_add]; exact Or.inr ⟨(not_le.mp hx).le,he.resolve_left hx⟩⟩

lemma wall_hit (hB : IsBrownianReal (fun t (x : F) => x t) P) (hK : 0 < K) (hh : 0 < h) :
    ∀ᵐ f ∂P.prod P, f ∈ hits (wall K h) 0 := by
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB
    (show ‖(0:ℂ)‖ < h+4*K*h by rw [norm_zero]; positivity)] with f hf hh'
  obtain ⟨T,ht,he⟩ := hh'
  change ‖0 + X f T‖ = h+4*K*h at he
  rw [zero_add] at he
  have hxy : h ≤ |(X f T).re| ∨ 4*K*h ≤ |(X f T).im| := by
    by_contra! hn
    linarith [Complex.norm_le_abs_re_add_abs_im (X f T),hn.1,hn.2]
  obtain ⟨s,hs,hs'⟩ := wall_by hf hh ht hxy
  exact ⟨s,hs.1,hs'⟩

/-- A half turn interchanges the two vertical sides and preserves the exit time. -/
lemma right_flip (K h : ℝ) (f : Ω) :
    rotMap2 Real.pi f ∈ rightFace K h ↔ (X f (first (wall K h) 0 f)).re = -h := by
  have neg (t : ℝ) : X (rotMap2 Real.pi f) t = -X f t := by
    rw [X_rotMap2,Complex.exp_pi_mul_I,neg_one_mul]
  have he : times (wall K h) 0 (rotMap2 Real.pi f) = times (wall K h) 0 f := by
    ext t
    simp [times,wall,neg]
  simp only [rightFace,mem_ofPred_eq,first,he,neg,Complex.neg_re,neg_eq_iff_eq_neg]

/-- The horizontal Brownian motion can stay in a fixed strip, while its
independent vertical companion ends above any prescribed finite level. -/
lemma transverse_pos (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (b : ℝ) :
    0 < (P.prod P).real {f | (∀ t ∈ I_unit, |(X f t).re| < 7) ∧ b < (X f 1).im} := by
  let A := {g : F | ∀ t ∈ I_unit, |g (Real.toNNReal t)| < 7}
  let B := (fun g : F => g 1) ⁻¹' Ioi b
  obtain ⟨r,hr,ht⟩ := prob_tube_hit_ball hB
  have hA : 0 < P.real A := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (ht 0 (by norm_num))
    rw [ENNReal.toReal_ofReal hr.le] at h
    have ha : (P.prod P).real (A ×ˢ (univ : Set F)) = P.real A := by
      rw [measureReal_prod_prod,probReal_univ,mul_one]
    refine hr.trans_le (h.trans ((measureReal_mono ?_).trans ha.le))
    intro f hf
    refine ⟨fun t ht' => ?_,mem_univ _⟩
    have hu := (Complex.abs_re_le_norm (X f t)).trans_lt (hf.2 t ht')
    simpa [X] using hu.trans (by norm_num : (6:ℝ) < 7)
  have hB' : 0 < P.real B := by
    unfold B
    rw [Measure.real,← Measure.map_apply (ContinuousMap.measurable_eval 1) measurableSet_Ioi,
      (hB.hasLaw_eval 1).map_eq]
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro he
    have hzero := gaussianReal_absolutelyContinuous' 0 one_ne_zero he
    rw [Real.volume_Ioi] at hzero
    exact ENNReal.top_ne_zero hzero
  have he : (P.prod P).real (A ×ˢ B) = P.real A * P.real B := measureReal_prod_prod A B
  refine (mul_pos hA hB').trans_le (he.ge.trans (measureReal_mono ?_))
  rintro f ⟨ha,hb⟩
  simpa [X,A,B] using And.intro ha hb

lemma right_lt_half (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (K : ℝ) :
    (P.prod P).real (rightFace K 7) < 1/2 := by
  let μ := P.prod P
  let A := rightFace K 7
  let B := rotMap2 Real.pi ⁻¹' A
  have hp := measurePreserving_rotMap2 hB Real.pi
  have ha : MeasurableSet A := right_meas _ _
  have hb : MeasurableSet B := ha.preimage hp.measurable
  have he : μ.real B = μ.real A := hp.measureReal_preimage ha.nullMeasurableSet
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro f hf hg
    have h1 : (X f (first (wall K 7) 0 f)).re = 7 := hf
    have h2 := (right_flip K 7 f).mp hg
    linarith
  have hc : 0 < μ.real (A ∪ B)ᶜ := by
    refine (transverse_pos hB (4*K*7)).trans_le (measureReal_mono ?_)
    rintro f ⟨hx,hy⟩
    have ht : (first (wall K 7) 0 f : ℝ) ≤ 1 := by
      apply first_le
      refine ⟨zero_le_one,?_⟩
      rw [zero_add]
      exact Or.inr ⟨(hx 1 ⟨zero_le_one,le_rfl⟩).le,hy.le.trans (le_abs_self _)⟩
    have h := abs_lt.mp (hx _ ⟨NNReal.coe_nonneg _,ht⟩)
    exact fun h' => h'.elim (fun hr => h.2.ne hr) (fun hl => h.1.ne' ((right_flip K 7 f).mp hl))
  rw [probReal_compl_eq_one_sub (ha.union hb),measureReal_union hd hb,he] at hc
  change μ.real A < 1/2
  linarith

lemma wall_scale {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (r:ℂ)*z ∈ wall K (r*h) ↔ z ∈ wall K h := by
  simp only [wall,mem_ofPred_eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.mul_im,add_zero,abs_mul,abs_of_pos hr,
    show 4*K*(r*h) = r*(4*K*h) by ring,mul_right_inj' hr.ne',mul_le_mul_iff_right₀ hr]

/-- Scaling the path also scales the first exit, including when a corner is hit. -/
lemma right_scale (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (K h : ℝ) (hh : 0 < h) :
    (P.prod P).real (rightFace K h) ≤ (P.prod P).real (rightFace K 7) := by
  let r := 7/h
  have hr : 0 < r := by unfold r; positivity
  have hrh : r*h = 7 := div_mul_cancel₀ _ hh.ne'
  obtain ⟨τ,ht,φ,hφ,hx⟩ := zoom hB (Complex.ofReal_ne_zero.mpr hr.ne')
  apply image_probability hφ
  intro f hf
  let u := first (wall K h) 0 f
  let v := first (wall K 7) 0 (φ f)
  have h0 : (X f u).re = h := hf
  have he (s : ℝ) (hs : 0 ≤ s) :
      (τ:ℝ)*s ∈ times (wall K 7) 0 (φ f) ↔ s ∈ times (wall K h) 0 f := by
    simp only [times,mem_ofPred_eq,zero_add,hx f s hs,← hrh,wall_scale hr,
      mul_nonneg ht.le hs,hs,true_and]
  have hu : (u:ℝ) ∈ times (wall K h) 0 f := by
    refine ⟨u.2,?_⟩
    rw [zero_add]
    exact Or.inl (by rw [h0,abs_of_pos hh])
  have hv := (he u u.2).mpr hu
  have hve : (v:ℝ) = (τ:ℝ)*u := by
    refine le_antisymm (first_le hv) ?_
    have hm : (v:ℝ) ∈ times (wall K 7) 0 (φ f) :=
      first_mem (wall_closed _ _) ⟨_,hv⟩
    have hdiv := he (v/τ) (div_nonneg v.2 ht.le)
    rw [mul_div_cancel₀ _ ht.ne'] at hdiv
    exact (le_div_iff₀' ht).mp (first_le (hdiv.mp hm))
  change (X (φ f) v).re = 7
  rw [hve,hx f (u:ℝ) u.2,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,h0,hrh]

end Cuts

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
