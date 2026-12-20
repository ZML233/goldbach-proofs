import Conjectures.BrownianBuriedPoints.DoubleApproach.ArcClasses
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Travel
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Trials
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Conjectures.BrownianBuriedPoints.Splice.MeasureZero

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the scratch reductions for DoubleApproach and RootDichotomy,
using community BrownianBuriedPoints lemmas under Apache-2.0.
-/

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {P : Measure F} [IsProbabilityMeasure P] {D ε t : ℝ} {f g : Ω}
  {v w z : ℂ} {a : ℝ≥0}

lemma steer (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hD : 0 < D) (he : 0 < ε) :
    ∃ t : ℝ≥0, ∃ p : ℝ, 0 < p ∧ ∀ w : ℂ, ‖w‖ ≤ D →
      p ≤ (P.prod P).real (travel w ε t) := by
  let d := ε/7
  have hd : 0 < d := div_pos he (by norm_num)
  obtain ⟨τ,c,hc,h⟩ := step_exists hB hd
  obtain ⟨n,hn⟩ := exists_nat_gt (D/d)
  have hn0 : 0 < (n:ℝ) := (by positivity : 0 < D/d).trans hn
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  refine ⟨n*τ,c^n,pow_pos hc n,fun w hw => ?_⟩
  have hv : ‖w/(n:ℂ)‖ ≤ d := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ hn0,mul_comm]
    exact hw.trans ((div_lt_iff₀ hd).mp hn).le
  refine (steps hB hc hd h hv n).trans (measureReal_mono ?_)
  rintro f ⟨hf,hs⟩
  rw [mul_div_cancel₀ _ hn'] at hf
  rw [NNReal.coe_mul,NNReal.coe_natCast]
  refine ⟨hf.trans (by unfold d; linarith),?_⟩
  intro s hs'
  obtain ⟨i,hi,hh⟩ := hs s hs'
  refine ⟨i/(n:ℝ),⟨by positivity,(div_le_one hn0).mpr (by exact_mod_cast hi)⟩,?_⟩
  rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,div_mul_eq_mul_div]
  rw [← mul_div_assoc] at hh
  exact hh.trans_eq (by unfold d; ring)

lemma travel_bound (hf : f ∈ travel w ε t) (s : ℝ) (hs : s ∈ Icc 0 t) :
    ‖v + X f s‖ ≤ ‖v‖ + ‖w‖ + ε := by
  obtain ⟨b,hb,hb'⟩ := hf.2 s hs
  have h := norm_sub_norm_le (X f s) ((b:ℂ)*w)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.1] at h
  exact (norm_add_le _ _).trans (by
    linarith [mul_le_of_le_one_left (norm_nonneg w) hb.2])

lemma paste_before (a : ℝ≥0) (z : ℂ) (f g : Ω) {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (fun w => z+w) (T f a) (trace z (paste a f g) (a+t)) := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨s,⟨hs.1,by linarith [hs.2]⟩,by dsimp only; rw [X_paste_before hs.2]⟩

lemma paste_late (a : ℝ≥0) (z : ℂ) (f : Ω) (hg : X g 0 = 0) (t : ℝ) :
    trace (z+X f a) g t ⊆ trace z (paste a f g) (a+t) := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨a+s,⟨add_nonneg a.2 hs.1,add_le_add_right hs.2 _⟩,by
    dsimp only; rw [X_paste_after hs.1 _ _ hg,add_assoc]⟩

lemma paste_stay (hg : X g 0 = 0)
    (hf : ∀ s ∈ Icc (0:ℝ) a, ‖z+X f s‖ < D)
    (hs : ∀ s ∈ Icc 0 t, ‖z+X f a + X g s‖ < D) :
    ∀ s ∈ Icc 0 ((a:ℝ)+t), ‖z+X (paste a f g) s‖ < D := by
  intro s hs'
  rcases le_total s (a:ℝ) with h|h
  · rw [X_paste_before h]; exact hf _ ⟨hs'.1,h⟩
  have he := X_paste_after (t := a) (sub_nonneg.mpr h) f g hg
  rw [add_sub_cancel] at he
  rw [he,← add_assoc]
  exact hs _ ⟨sub_nonneg.mpr h,by linarith [hs'.2]⟩

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
def finish (w : ℂ) (D ρ : ℝ) := {g : Ω | ∃ t : ℝ, 0 ≤ t ∧
  (∀ u ∈ Icc 0 t, ‖w + X g u‖ < 5*D) ∧
  ∃ σ ∈ Icc (3*ρ/4) (5*ρ/4), fence σ (trace w g t)}

variable {P : Measure F} [IsProbabilityMeasure P] {D ρ σ m L : ℝ}
  {v w z : ℂ} {f g : Ω}

lemma finish_prob (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (lock : Lock (P.prod P)) (hr : 0 < ρ) (hrD : ρ ≤ D) :
    ∃ p : ℝ, 0 < p ∧ ∀ w : ℂ, ‖w‖ ≤ D → p ≤ (P.prod P).real (finish w D ρ) := by
  have hd := hr.trans_le hrD
  obtain ⟨c,hc,_,htrial⟩ := trial_chance hB lock
  obtain ⟨a,p,hp,hs⟩ := steer hB.toIsPreBrownianReal (by positivity : 0 < 2*D) (by positivity : 0 < ρ/4)
  refine ⟨p*c,mul_pos hp hc,fun w hw => ?_⟩
  let y := (ρ:ℂ)-w
  have hy : ‖y‖ ≤ 2*D := (norm_sub_le _ _).trans (by
    rw [Complex.norm_real,Real.norm_of_nonneg hr.le]; linarith)
  refine (mul_le_mul_of_nonneg_right (hs y hy) hc.le).trans
    (outer_single (paste_preserving hB.toIsPreBrownianReal a) _ _ hc.le ?_)
  refine Eventually.of_forall fun f hf => ?_
  let v := w + X f a
  have he : dist v (ρ:ℂ) ≤ ρ/4 := by
    rw [dist_eq_norm,show v-(ρ:ℂ) = X f a-y by unfold v y; abel]
    exact hf.1
  have hv₁ := norm_le_norm_add_dist v (ρ:ℂ)
  have hv₂ := norm_le_norm_add_dist (ρ:ℂ) v
  rw [Complex.norm_real,Real.norm_of_nonneg hr.le] at hv₁
  rw [Complex.norm_real,Real.norm_of_nonneg hr.le,dist_comm] at hv₂
  have hv : ‖v‖ ∈ Icc (3*ρ/4) (5*ρ/4) := ⟨by linarith,by linarith⟩
  have hv' : 0 < ‖v‖ := by linarith [hv.1]
  have hz : ‖v‖ < 2*‖v‖ := by linarith
  refine (htrial _ hv' v rfl).trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,FiniteContactAux.reach hB hz] with g hg hh h
  let t := first (rim (2*‖v‖)) v g
  have he' : fence ‖v‖ (trace v g t) := h
  refine ⟨a+t,add_nonneg a.2 t.2,paste_stay hg ?_ ?_,‖v‖,hv,
    fence_mono _ (paste_late a w f hg t) he'⟩
  · intro s h'
    exact (travel_bound (v := w) hf _ h').trans_lt (by linarith)
  intro u hu
  exact (early hg hz hh u hu).trans_lt (by linarith [hv.2])

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
lemma zoom_timed {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) {k : ℂ} (hk : k ≠ 0) :
    ∃ τ : ℝ≥0, 0 < (τ:ℝ) ∧ (τ:ℝ) = ‖k‖^2 ∧ ∃ φ : Ω → Ω, MeasurePreserving φ (P.prod P) (P.prod P) ∧
      ∀ f t, 0 ≤ t → X (φ f) (τ*t) = k * X f t := by
  let τ : ℝ≥0 := ⟨‖k‖^2,sq_nonneg _⟩
  have hk0 := norm_pos_iff.mpr hk
  have ht : 0 < (τ:ℝ) := sq_pos_of_pos hk0
  have ht' : τ ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨τ,ht,rfl,_,(measurePreserving_scaleMap2 hB (inv_ne_zero ht')).comp
    (measurePreserving_rotMap2 hB k.arg),?_⟩
  intro f t h
  have hs : Real.sqrt ((τ⁻¹:ℝ≥0) : ℝ) = ‖k‖⁻¹ := by
    rw [NNReal.coe_inv,Real.sqrt_inv]
    exact congrArg Inv.inv (Real.sqrt_sq hk0.le)
  rw [Function.comp_apply,X_scaleMap2 _ _ (mul_nonneg ht.le h),hs,Complex.ofReal_inv,
    inv_inv,NNReal.coe_inv,inv_mul_cancel_left₀ ht.ne',X_rotMap2,← mul_assoc,
    Complex.norm_mul_exp_arg_mul_I]

variable {S U : Set ℂ} {r k B m : ℝ} {x u z : ℂ} {f g : Ω}

lemma scale_fence (hk : 0 < k) (hs : MapsTo (fun z => (k:ℂ)*z) S U)
    (hf : fence r S) : fence (k*r) U := by
  have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
  intro F
  obtain ⟨E,he⟩ := pull_finite F (mul_right_injective₀ hk')
  obtain ⟨C,hc,hb⟩ := hf E
  refine ⟨(fun z => (k:ℂ)*z) '' C,?_,hb.1.image _ (by fun_prop),?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨hs (hc hw).1,fun h' => (hc hw).2 (he w h')⟩
  intro D hd x hx hx' y hy hy'
  obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := hb.2 _ (hd.image (fun z => z/(k:ℂ)) (by fun_prop))
    _ (mem_image_of_mem _ hx) (by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hk.le,div_le_iff₀ hk]; linarith)
    _ (mem_image_of_mem _ hy) (by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hk.le,le_div_iff₀ hk]; linarith)
  exact ⟨w,hw,_,hw',mul_div_cancel₀ _ hk'⟩


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {u v w r d m σ : ℝ} {f : Ω}

def shield (r : ℝ) (S : Set ℂ) := ∃ σ ∈ Icc (3*r) (5*r), fence σ S

lemma shield_mono {S U : Set ℂ} (hs : S ⊆ U) (h : shield r S) : shield r U := by
  obtain ⟨σ,hσ,hf⟩ := h
  exact ⟨σ,hσ,fence_mono σ hs hf⟩

lemma merge {s t : ℝ} (hv : v ≤ u) (hu : u ≤ w) (hr : 0 < r)
    (hs : activeMark f v d m s) (ht : activeMark f v d m t)
    (hs' : closeMark f u r s) (ht' : closeMark f u r t)
    (hd : 20*r < d) (hf : shield r (moved f w (X f u))) :
    HClass f w s = HClass f w t := by
  obtain ⟨σ,hσ,hf⟩ := hf
  obtain ⟨s',hs₁,hs₂⟩ := far_visit hs (show 2*(2*σ) < d by linarith [hσ.2]) (X f u)
  obtain ⟨t',ht₁,ht₂⟩ := far_visit ht (show 2*(2*σ) < d by linarith [hσ.2]) (X f u)
  have hv₀ := hs.1.1.trans hs.1.2
  obtain ⟨p,hp,hp'⟩ := hs'
  obtain ⟨q,hq,hq'⟩ := ht'
  rw [← (same_class hv₀ hv hs.2.1 hs₁.2).1] at hp
  rw [← (same_class hv₀ hv ht.2.1 ht₁.2).1] at hq
  have h := bridge (hv₀.trans hv) hu (show 0 < σ by linarith [hσ.1]) hf hs₂ ht₂
    (show dist p (X f u) < σ/2 by linarith [mem_closedBall.mp hp',hσ.1])
    (show dist q (X f u) < σ/2 by linarith [mem_closedBall.mp hq',hσ.1]) hp hq
  obtain ⟨he,hk⟩ := same_class hv₀ (hv.trans hu) hs.2.1 hs₁.2
  obtain ⟨he',hk'⟩ := same_class hv₀ (hv.trans hu) ht.2.1 ht₁.2
  rw [← he,← he']
  exact k_rule ((hv₀.trans hv).trans hu) hk hk' h

lemma score_step (hu : u ≤ w) (hr : 0 < r) (hm : 0 < m) (hd : 20*r < d)
    (h : f ∈ nearPair u d m r) (hf : shield r (moved f w (X f u))) :
    m^2 ≤ score w f - score u f := by
  obtain ⟨v,s,t,hv,hv',hs,ht,hs',ht',hn⟩ := h
  exact increase hv hv' hs ht hm hu hn (merge hv hu hr hs ht hs' ht' hd hf)

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

def sourceEvent := {f : Ω | ¬ IsTotallyDisconnected (KSet (T f 1))}

def trial (r t : ℝ) := {g : Ω | shield r (T g t)}
def supply (μ : Measure Ω) (B p : ℝ) :=
  0 < B ∧ 0 < p ∧ ∀ r : ℝ, 0 < r → p ≤ μ.real (trial r (B*r^2))

variable {P : Measure F} [IsProbabilityMeasure P] {f : Ω} {t u r : ℝ}

lemma trial_mono (ht : t ≤ u) : trial r t ⊆ trial r u :=
  fun _ h => shield_mono (sub_trace ht) h

lemma from_lock (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (lock : Lock (P.prod P)) : ∃ n : ℕ, 0 < (P.prod P) (trial 1 (n+1)) := by
  obtain ⟨p,hp,h⟩ := finish_prob hB lock (by norm_num : (0:ℝ) < 4) le_rfl
  by_contra! hn
  have haz := ae_all_iff.mpr (fun n : ℕ =>
    measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp (hn n)))
  have hh := hp.trans_le (h 0 (by simp))
  obtain ⟨f,⟨t,_,_,σ,hσ,hf⟩,hbad⟩ :=
    sample_pos (ENNReal.toReal_pos_iff.mp hh).1 haz
  obtain ⟨n,hn⟩ := exists_nat_gt t
  apply hbad n
  apply trial_mono (show t ≤ (n:ℝ)+1 by linarith)
  simp only [trace,zero_add] at hf
  exact ⟨σ,by norm_num at hσ ⊢; exact hσ,hf⟩

lemma get_supply (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : 0 < (P.prod P) sourceEvent) : ∃ B p, supply (P.prod P) B p := by
  obtain ⟨lock⟩ := lock_exists hB (he.trans_le (measure_mono (fun _ h h' =>
    h (disconnected_of_bounded h'))))
  obtain ⟨n,hn⟩ := from_lock hB lock
  let B : ℝ := n+1
  have hp : 0 < (P.prod P).real (trial 1 B) := ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  refine ⟨B,_,by unfold B; positivity,hp,fun r hr => ?_⟩
  obtain ⟨τ,hτ,heq,φ,hφ,hx⟩ := zoom_timed hB.toIsPreBrownianReal
    (Complex.ofReal_ne_zero.mpr hr.ne')
  rw [Complex.norm_real,Real.norm_of_nonneg hr.le] at heq
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) (hφ.measure_preimage_le _))
  refine measureReal_mono ?_
  rintro g ⟨σ,hσ,hf⟩
  refine ⟨r*σ,⟨?_,?_⟩,scale_fence hr ?_ hf⟩
  · nlinarith [hσ.1]
  · nlinarith [hσ.2]
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨τ*s,⟨mul_nonneg hτ.le hs.1,?_⟩,hx _ _ hs.1⟩
  rw [heq,mul_comm B]
  exact mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {u v m : ℝ}

def meter (μ : Measure Ω) (u : ℝ) := ∫ f, score u f ∂μ
def jump (u v m : ℝ) := {f : Ω | m^2 ≤ score v f - score u f}

lemma score_int (hu : 0 ≤ u) : Integrable (score u) μ := by
  refine (integrable_const (4:ℝ)).mono' (score_meas hu).aestronglyMeasurable ?_
  exact Eventually.of_forall fun f => by
    rw [Real.norm_of_nonneg (score_nn u f)]
    exact score_le u f

lemma meter_nn (μ : Measure Ω) (u : ℝ) : 0 ≤ meter μ u :=
  integral_nonneg (score_nn u)

lemma meter_le (μ : Measure Ω) [IsProbabilityMeasure μ] (hu : 0 ≤ u) : meter μ u ≤ 4 := by
  have hh := integral_mono (μ := μ) (score_int hu) (integrable_const (4:ℝ)) (score_le u)
  simpa [meter] using hh

lemma meter_mono (μ : Measure Ω) [IsProbabilityMeasure μ] (hu : 0 ≤ u) (h : u ≤ v) :
    meter μ u ≤ meter μ v :=
  integral_mono (score_int hu) (score_int (hu.trans h)) (score_mono h)

lemma jump_le (μ : Measure Ω) [IsProbabilityMeasure μ] (hu : 0 ≤ u) (h : u ≤ v) (m : ℝ) :
    μ.real (jump u v m) * m^2 ≤ meter μ v - meter μ u := by
  have hm : MeasurableSet (jump u v m) :=
    measurableSet_le measurable_const ((score_meas (hu.trans h)).sub (score_meas hu))
  have hi := score_int (μ := μ) hu
  have hi' := score_int (μ := μ) (hu.trans h)
  unfold meter
  rw [← integral_sub hi' hi,← smul_eq_mul,← integral_indicator_const (m^2) hm]
  refine integral_mono ((integrable_const _).indicator hm) (hi'.sub hi) fun f => ?_
  by_cases hf : f ∈ jump u v m
  · rw [indicator_of_mem hf]; exact hf
  rw [indicator_of_notMem hf]
  exact sub_nonneg.mpr (score_mono h f)

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {f g : Ω} {u v d m r s B p : ℝ} {P : Measure F} [IsProbabilityMeasure P]

lemma matched_mark (h : EqOn (X f) (X g) (Icc 0 u)) (hv : v ≤ u)
    (hs : activeMark f v d m s) : activeMark g v d m s := by
  have h' := h.mono (Icc_subset_Icc_right hv)
  have he : T g v = T f v := h'.symm.image_eq
  have hm (S : Set ℂ) : occMass g v S = occMass f v S := by
    unfold occMass
    exact congrArg L_real (Set.ext fun t => and_congr_right fun ht => by rw [h' ht])
  unfold activeMark
  rw [← h' hs.1,hm]
  unfold DComp
  rw [he]
  exact hs

lemma transferred (h : EqOn (X f) (X g) (Icc 0 u))
    (hf : f ∈ nearPair u d m r) : g ∈ nearPair u d m r := by
  obtain ⟨v,s,t,hv,hv',hs,ht,hs',ht',hn⟩ := hf
  refine ⟨v,s,t,hv,hv',matched_mark h hv hs,matched_mark h hv ht,?_⟩
  have he : T g u = T f u := h.symm.image_eq
  have hu : u ∈ Icc (0:ℝ) u := ⟨hs.1.1.trans (hs.1.2.trans hv),le_rfl⟩
  unfold closeMark HClass
  rw [he,← h hu,← h (Icc_subset_Icc_right hv hs.1),← h (Icc_subset_Icc_right hv ht.1)]
  exact ⟨hs',ht',hn⟩

lemma paid_jump (hu : 0 ≤ u) (hw : 0 ≤ v) (hm : 0 < m) (hr : 0 < r) (hd : 20*r < d)
    (hf : f ∈ nearPair u d m r) (h₀ : X g 0 = 0) (hg : g ∈ trial r v) :
    paste u.toNNReal f g ∈ jump u (u+v) m := by
  have hc := Real.coe_toNNReal _ hu
  have he : EqOn (X f) (X (paste u.toNNReal f g)) (Icc 0 u) :=
    fun _ ht => (X_paste_before (ht.2.trans_eq hc.symm) f g).symm
  refine score_step (le_add_of_nonneg_right hw) hr hm hd (transferred he hf)
    (shield_mono ?_ hg)
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨u+t,⟨add_nonneg hu ht.1,add_le_add_right ht.2 _⟩,?_⟩
  have hx := X_paste_after (t := u.toNNReal) ht.1 f g h₀
  rw [hc] at hx
  dsimp only
  rw [hx,← he ⟨hu,le_rfl⟩,add_sub_cancel_left]

lemma near_cost (hB : IsBrownianReal (fun t (x : F) => x t) P) (hs : supply (P.prod P) B p)
    (hu : 0 ≤ u) (hm : 0 < m) (hr : 0 < r) (hd : 20*r < d) :
    (P.prod P).real (nearPair u d m r) * (p*m^2) ≤
      meter (P.prod P) (u+B*r^2) - meter (P.prod P) u := by
  have hw := mul_nonneg hs.1.le (sq_nonneg r)
  rw [← mul_assoc]
  refine le_trans ?_ (jump_le _ hu (le_add_of_nonneg_right hw) m)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg m)
  refine outer_single (paste_preserving hB.toIsPreBrownianReal u.toNNReal) _ _ hs.2.1.le
    (Eventually.of_forall fun f hf => (hs.2.2 r hr).trans (outer_mono ?_))
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg h
  exact paid_jump hu hw hm hr hd hf hg h

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
lemma hull_avoid {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    [T2Space X] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.InnerRegularCompactLTTop] {f : X → Y} (hf : Continuous f) (hp : MeasurePreserving f μ ν)
    {A : Set X} (ha : MeasurableSet A) (D : Set Y) (hs : ∀ x ∈ A, f x ∉ D) :
    μ (A ∩ (f ⁻¹' toMeasurable ν D)) = 0 := by
  by_contra he
  obtain ⟨K,hk,hc,hpos⟩ := (ha.inter (hp.measurable (measurableSet_toMeasurable ν D))).exists_lt_isCompact_of_ne_top
    (measure_ne_top μ _) (pos_of_ne_zero he)
  have hm := (hc.image hf).isClosed.measurableSet
  have hsub : f '' K ⊆ toMeasurable ν D := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hk hx).2
  have heq : D ∩ f '' K = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨hd,x,hx,rfl⟩
    exact hs x (hk hx).1 hd
  have hzero := Measure.measure_toMeasurable_inter hm (measure_ne_top ν D)
  rw [inter_eq_self_of_subset_right hsub,heq,measure_empty] at hzero
  exact hpos.ne' (measure_mono_null (subset_preimage_image f K)
    ((hp.measure_preimage hm.nullMeasurableSet).trans hzero))

lemma outer_preimage {A B : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [T2Space B]
    [T2Space A] {μ : Measure A} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.InnerRegularCompactLTTop] {f : A → B} (hf : Continuous f) (hp : MeasurePreserving f μ ν)
    (D : Set B) : μ.real (f ⁻¹' D) = ν.real D := by
  have hs := hull_avoid hf hp (measurableSet_toMeasurable μ (f ⁻¹' D)).compl D
    (fun _ h he => h (subset_toMeasurable μ _ he))
  rw [inter_comm,← sdiff_eq] at hs
  have he := hp.measure_preimage (measurableSet_toMeasurable ν D).nullMeasurableSet
  rw [measure_toMeasurable] at he
  have hle := measure_mono_ae (show f ⁻¹' toMeasurable ν D ≤ᵐ[μ] toMeasurable μ (f ⁻¹' D) from
    ae_subset.mpr hs)
  rw [he,measure_toMeasurable] at hle
  exact congrArg ENNReal.toReal (le_antisymm (hp.measure_preimage_le _) hle)

variable {P : Measure F} [IsProbabilityMeasure P] {u h r R d m : ℝ}

def fast (u h r : ℝ) := {f : Ω | ∃ t ∈ Icc u (u+h), r < dist (X f t) (X f u)}
def far (h r : ℝ) := {f : Ω | ∃ t ∈ Icc 0 h, r < ‖X f t‖}

lemma fast_bound (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hu : 0 ≤ u) (d m R h r : ℝ) :
    (P.prod P).real (nearPair u d m R ∩ fast u h r) ≤
      (P.prod P).real (nearPair u d m R) * (P.prod P).real (far h r) := by
  let : TopologicalSpace.IsCompletelyPseudoMetrizableSpace Ω := inferInstance
  let : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Ω × Ω) :=
    TopologicalSpace.IsCompletelyPseudoMetrizableSpace.prod
  let G (a : Ω × Ω) := paste u.toNNReal a.1 a.2
  have hc : Continuous G := paste_cont.comp (continuous_const.prodMk continuous_id)
  rw [← outer_preimage hc (paste_preserving hB u.toNNReal),← measureReal_prod_prod]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have haz : ∀ᵐ a ∂(P.prod P).prod (P.prod P), X a.2 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_X_zero hB)
  filter_upwards [haz] with a ha
  have he := Real.coe_toNNReal _ hu
  have heq : EqOn (X (G a)) (X a.1) (Icc 0 u) :=
    fun _ hs => X_paste_before (hs.2.trans_eq he.symm) _ _
  rintro ⟨hf,t,ht,ht'⟩
  refine ⟨transferred heq hf,t-u,⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩,?_⟩
  have hh := X_paste_after (t := u.toNNReal) (sub_nonneg.mpr ht.1) a.1 a.2 ha
  rw [he,add_sub_cancel] at hh
  change r < dist (X (G a) t) (X (G a) u) at ht'
  rw [heq (show u ∈ Icc 0 u from ⟨hu,le_rfl⟩),show X (G a) t = _ from hh,dist_eq_norm, add_sub_cancel_left] at ht'
  exact ht'

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
lemma map_buried (e : ℂ ≃ₜ ℂ) {A B : Set ℂ} (h : MapsTo e A B) :
    MapsTo e (KSet A) (KSet B) := by
  intro x hx
  apply SpliceAux.K_mono (mapsTo_iff_image_subset.mp h)
  refine ⟨mem_image_of_mem e hx.1, ?_⟩
  rintro ⟨y, hy, hf⟩
  have hy' : e.symm y ∈ Aᶜ := fun he => hy ⟨_, he, e.apply_symm_apply y⟩
  apply hx.2
  refine ⟨e.symm y, hy', ?_⟩
  have heq : e '' Aᶜ = (e '' A)ᶜ := e.toEquiv.image_compl A
  have hm : e x ∈ e '' frontier (connectedComponentIn Aᶜ (e.symm y)) := by
    rwa [e.image_frontier, e.image_connectedComponentIn hy', heq, e.apply_symm_apply]
  exact (e.injective.mem_set_image).mp hm

lemma time_move (y : ℝ) (S : Set ℝ) :
    (volume : Measure ℝ) ((fun x : ℝ => y + x) '' S) = (volume : Measure ℝ) S := by
  have h : (fun x : ℝ => y + x) '' S = (fun z : ℝ => (-y) + z) ⁻¹' S := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hz; exact ⟨-y + z, hz, by ring⟩
  have hmp : MeasurePreserving (fun z : ℝ => (-y) + z) (volume : Measure ℝ) volume :=
    measurePreserving_add_left (volume : Measure ℝ) (-y)
  rw [h, hmp.measure_preimage_emb (MeasurableEquiv.addLeft (-y)).measurableEmbedding]

lemma time_scale {a : ℝ} (ha : 0 < a) (S : Set ℝ) :
    volume.real ((fun x => a*x) '' S) = a * volume.real S := by
  have h : (fun x => a*x) '' S = (fun x => a⁻¹*x) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      rw [mem_preimage,inv_mul_cancel_left₀ ha.ne']; exact hs
    intro hx
    exact ⟨_,hx,mul_inv_cancel_left₀ ha.ne' x⟩
  rw [Measure.real_def,h,Real.volume_preimage_mul_left (inv_ne_zero ha.ne'),inv_inv,
    abs_of_pos ha,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le]; rfl


variable {f g : Ω} {v w a b c d m s : ℝ} {e : ℂ ≃ₜ ℂ}

lemma image_part (hx : X f s ∈ KSet (T f v)) (he : MapsTo e (T f v) (T g w)) :
    MapsTo e (DComp f v (X f s)) (DComp g w (e (X f s))) := by
  rw [mapsTo_iff_image_subset]
  have hc : IsConnected (DComp f v (X f s)) := isConnected_connectedComponentIn_iff.mpr hx
  exact (hc.isPreconnected.image _ e.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (mem_connectedComponentIn hx))
    (image_subset_iff.mpr fun _ h => map_buried e he (connectedComponentIn_subset _ _ h))

lemma time_image (ha : 0 ≤ a) (hc : 0 < c) (hw : a+c*v ≤ w) :
    MapsTo (fun t => a+c*t) (Icc 0 v) (Icc 0 w) :=
  fun _ h => ⟨add_nonneg ha (mul_nonneg hc.le h.1),
    (add_le_add_right (mul_le_mul_of_nonneg_left h.2 hc.le) a).trans hw⟩

lemma path_image (ha : 0 ≤ a) (hc : 0 < c) (hw : a+c*v ≤ w)
    (he : ∀ t ∈ Icc 0 v, X g (a+c*t) = e (X f t)) :
    MapsTo e (T f v) (T g w) := by
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨_,time_image ha hc hw ht,he t ht⟩

lemma active_image (ha : 0 ≤ a) (hc : 0 < c) (hw : a+c*v ≤ w)
    (he : ∀ t ∈ Icc 0 v, X g (a+c*t) = e (X f t)) (hb : 0 < b)
    (hd : ∀ x y, dist (e x) (e y) = b * dist x y) (hs : activeMark f v d m s) :
    activeMark g w (b*d) (c*m) (a+c*s) := by
  have hp := path_image ha hc hw he
  have hm := image_part hs.2.1 hp
  have hsub : DComp g w (e (X f s)) ⊆ T g w :=
    fun _ hy => (show _ ∈ KSet (T g w) from connectedComponentIn_subset _ _ hy).1
  have hbnd := (compact_trace g w).isBounded.subset hsub
  unfold activeMark
  rw [he s hs.1]
  refine ⟨time_image ha hc hw hs.1,map_buried _ hp hs.2.1,?_,?_⟩
  · let S := visits f v s
    let D := DComp g w (e (X f s))
    have hi : (fun x => a+x) '' ((fun t => c*t) '' S) ⊆ {t | t ∈ Icc 0 w ∧ X g t ∈ D} := by
      rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
      exact ⟨time_image ha hc hw ht.1,by rw [he t ht.1]; exact hm ht.2⟩
    have hf : L_real {t | t ∈ Icc 0 w ∧ X g t ∈ D} ≠ ⊤ :=
      (measure_lt_top_mono (show {t | t ∈ Icc 0 w ∧ X g t ∈ D} ⊆ Icc 0 w from fun _ h => h.1)
        (by simp : L_real (Icc 0 w) < ⊤)).ne
    have hle := ENNReal.toReal_mono hf (measure_mono hi)
    rw [time_move,← Measure.real_def,time_scale hc] at hle
    exact (mul_le_mul_of_nonneg_left hs.2.2.1 hc.le).trans hle
  rw [mul_comm,← le_div_iff₀ hb]
  refine hs.2.2.2.trans (diam_le_of_forall_dist_le (div_nonneg diam_nonneg hb.le) ?_)
  intro x hx y hy
  rw [le_div_iff₀ hb,mul_comm,← hd]
  exact dist_le_diam_of_mem hbnd (hm hx) (hm hy)

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

structure Dilation (f g : Ω) (c b : ℝ) (e : ℂ ≃ₜ ℂ) : Prop where
  pos : 0 < c
  factor : 0 < b
  path : ∀ t, 0 ≤ t → X g (c*t) = e (X f t)
  geom : ∀ x y, dist (e x) (e y) = b * dist x y

variable {f g : Ω} {c b s v d m x y u r : ℝ} {e : ℂ ≃ₜ ℂ} {P : Measure F} [IsProbabilityMeasure P]

lemma rescaling (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (hc : 0 < c) :
    ∃ (φ : Ω → Ω) (e : ℂ ≃ₜ ℂ), MeasurePreserving φ (P.prod P) (P.prod P) ∧
    ∀ f, Dilation f (φ f) c (Real.sqrt c) e := by
  have hp := Real.sqrt_pos.mpr hc
  have hk := Complex.ofReal_ne_zero.mpr hp.ne'
  obtain ⟨τ,_,he,φ,hφ,hx⟩ := zoom_timed hB hk
  rw [Complex.norm_real,Real.norm_of_nonneg hp.le,Real.sq_sqrt hc.le] at he
  rw [he] at hx
  refine ⟨φ,Homeomorph.mulLeft₀ _ hk,hφ,fun f => ⟨hc,hp,hx f,?_⟩⟩
  intro z w
  change dist ((Real.sqrt c:ℂ)*z) ((Real.sqrt c:ℂ)*w) = _
  rw [dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,dist_eq_norm]

lemma Dilation.trace_eq (h : Dilation f g c b e) (u : ℝ) :
    T g (c*u) = e '' T f u := by
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    have h₀ := div_nonneg ht.1 h.pos.le
    have h₁ : t/c ≤ u := (div_le_iff₀ h.pos).mpr (by rw [mul_comm]; exact ht.2)
    exact ⟨_,mem_image_of_mem (X f) (show t/c ∈ Icc 0 u from ⟨h₀,h₁⟩),
      by rw [← h.path _ h₀,mul_div_cancel₀ _ h.pos.ne']⟩
  rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
  exact ⟨_,⟨mul_nonneg h.pos.le ht.1,mul_le_mul_of_nonneg_left ht.2 h.pos.le⟩,h.path t ht.1⟩

lemma Dilation.group (h : Dilation f g c b e) (hs : 0 ≤ s) (u : ℝ) :
    HClass g (c*u) (c*s) = e '' HClass f u s := by
  unfold HClass
  rw [h.path s hs,h.trace_eq]
  refine Subset.antisymm (fun z hz => ⟨e.symm z,?_,e.apply_symm_apply _⟩) ?_
  · have hm : MapsTo e.symm (e '' T f u) (T f u) := by
      rintro _ ⟨y,hy,rfl⟩
      simpa using hy
    simpa only [Homeomorph.symm_apply_apply] using convey e.symm.continuous e.symm.injective hm hz
  exact image_subset_iff.mpr fun _ hz => convey e.continuous e.injective (mapsTo_image _ _) hz

lemma Dilation.heavy (h : Dilation f g c b e) (hs : activeMark f v d m s)
    (hd : x ≤ b*d) (hm : y ≤ c*m) : activeMark g (c*v) x y (c*s) := by
  have h' := active_image (f := f) (g := g) (e := e) le_rfl h.pos (by rw [zero_add] : 0+c*v ≤ c*v)
    (fun t ht => by rw [zero_add,h.path t ht.1]) h.factor h.geom hs
  rw [zero_add] at h'
  exact ⟨h'.1,h'.2.1,hm.trans h'.2.2.1,hd.trans h'.2.2.2⟩

lemma Dilation.close (h : Dilation f g c b e) (hu : 0 ≤ u) (hs : 0 ≤ s)
    (hc : closeMark f u r s) (hr : b*r ≤ x) : closeMark g (c*u) x (c*s) := by
  obtain ⟨z,hz,hz'⟩ := hc
  unfold closeMark
  rw [h.group hs,h.path u hu]
  refine ⟨e z,mem_image_of_mem _ hz,mem_closedBall.mpr ?_⟩
  rw [h.geom]
  exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz') h.factor.le).trans hr

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
def fourth (P : Measure F) := (∫⁻ f, (dyadicSum f)^4 ∂P).toReal
def high (r : ℝ) := {f : F | (ENNReal.ofReal (r/2))^4 ≤ (dyadicSum f)^4}
def large (r : ℝ) := {f : Ω | ∃ t ∈ I_unit, r < ‖X f t‖}

variable {P : Measure F} [IsProbabilityMeasure P] {r a b : ℝ}

lemma high_bound (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (hr : 0 < r) :
    P (high r) ≤ ENNReal.ofReal (fourth P * 2^4 / r^4) := by
  have ht : 0 < r/2 := by positivity
  have he : 0 < ENNReal.ofReal (r/2) := ENNReal.ofReal_pos.mpr ht
  refine (meas_ge_le_lintegral_div (μ := P)
    (measurable_dyadicSum.pow_const 4).aemeasurable (pow_ne_zero 4 he.ne') (by finiteness)).trans ?_
  have h : ENNReal.ofReal (fourth P) = ∫⁻ f, (dyadicSum f)^4 ∂P :=
    ENNReal.ofReal_toReal (lintegral_dyadicSum_pow4_lt_top hB).ne
  rw [← h,← ENNReal.ofReal_pow ht.le,← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by field_simp)

lemma large_bound (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (hr : 0 < r) :
    (P.prod P) (large r) ≤ ENNReal.ofReal (2 * (fourth P * 2^4) / r^4) := by
  have hf (f : F) (h : f 0 = 0) (hn : f ∉ high r) (t) (ht : t ∈ I_unit) :
      ‖f t.toNNReal‖ ≤ r/2 := by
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
    have he : r = r/2 + r/2 := by ring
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

def moment (P : Measure F) := 2 * (fourth P * 2^4)

lemma moment_nn (P : Measure F) : 0 ≤ moment P := by
  have : 0 ≤ fourth P := ENNReal.toReal_nonneg
  unfold moment
  positivity

lemma far_bound (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {h : ℝ} (hh : 0 < h) (hr : 0 < r) :
    (P.prod P).real (far h r) ≤ moment P * h^2 / r^4 := by
  obtain ⟨φ,e,hφ,he⟩ := rescaling hB (inv_pos.mpr hh)
  let v := Real.sqrt h⁻¹
  have hv := Real.sqrt_pos.mpr (inv_pos.mpr hh)
  have hsub : far h r ≤ᵐ[P.prod P] φ ⁻¹' large (v*r) := by
    filter_upwards [ae_X_zero hB,hφ.quasiMeasurePreserving.ae (ae_X_zero hB)] with f hf hg
    rintro ⟨t,ht,ht'⟩
    refine ⟨h⁻¹*t,⟨mul_nonneg (inv_nonneg.mpr hh.le) ht.1,?_⟩,?_⟩
    · exact (mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hh.le)).trans
        (inv_mul_cancel₀ hh.ne').le
    have hz := (he f).path 0 le_rfl
    rw [mul_zero,hg,hf] at hz
    rw [(he f).path _ ht.1,← dist_zero_right, hz, (he f).geom,dist_zero_right]
    exact mul_lt_mul_of_pos_left ht' hv
  refine (outer_mono hsub).trans ?_
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (hφ.measure_preimage_le _)) ?_
  have hlarge := large_bound hB (mul_pos hv hr)
  have hnn : 0 ≤ moment P / (v*r)^4 := div_nonneg (moment_nn _) (by positivity)
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlarge) ?_
  change (ENNReal.ofReal (moment P / (v*r)^4)).toReal ≤ _
  rw [ENNReal.toReal_ofReal hnn,mul_pow,show v^4 = (h⁻¹)^2 by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul]; unfold v; rw [Real.sq_sqrt (by positivity)]]
  exact le_of_eq (by field_simp)

end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end
