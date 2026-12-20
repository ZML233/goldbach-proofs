import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Scaled
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Obstacle
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.LocalTrial

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {a b d r t : ℝ}
  {H : Ω → Set ℂ} {f : Ω}

/-- The endpoint can be approached in arbitrarily high order in the incoming
piece alone, at the first hit after a and before b. -/
def adverse (H : Ω → Set ℂ) (a b r : ℝ) :=
  {f | a < encounter H a b 0 f ∧ encounter H a b 0 f < b ∧
    rough f a (encounter H a b 0 f) r}

namespace Obstacle
variable (h : Obstacle a H) (hab : a ≤ b)
include h hab

lemma first_hit (he : encounter H a b 0 f < b) :
    IsLeast {s | a ≤ s ∧ X f s ∈ H f} (encounter H a b 0 f) :=
  ⟨⟨(h.span hab 0 f).1,h.hit hab he⟩,fun _ ht => h.le_hit hab ht.1 ht.2 le_rfl⟩

lemma adverse_meas (r : ℝ) : MeasurableSet (adverse H a b r) :=
  (measurableSet_lt measurable_const (h.past hab 0).meas).inter
    ((measurableSet_lt (h.past hab 0).meas measurable_const).inter
      (rough_meas h.start (fun f => (h.span hab 0 f).1) (h.past hab 0).meas r))

lemma stable (hf : f ∈ adverse H a b r) (g : Ω) :
    spliceAt (encounter H a b 0) f g ∈ adverse H a b r := by
  have hp := h.past hab 0
  have he := (hp.prefix_eq f g).1
  simp only [adverse,mem_ofPred_eq,he]
  exact ⟨hf.1,hf.2.1,(rough_congr h.start (h.span hab 0 f).1 (hp.before f g) r).mp hf.2.2⟩

set_option maxHeartbeats 600000 in
lemma trial (hB : IsBrownianReal (fun t (x : F) => x t) P) (hf : f ∈ adverse H a b r)
    (hd : 0 < d) (hsmall : 2*d ≤ r) (hdist : d ≤ infDist (X f a) (H f))
    {p q : ℂ} (hp : p ∈ H f) (hq : q ∈ H f) (hpq : d ≤ dist p q) :
    (P.prod P).real inbound ≤
      (P.prod P).real {g | spliceAt (encounter H a b d) f g ∉ adverse H a b r} := by
  let σ := encounter H a b d
  have ht : σ f < b := (h.sooner hab hd.le f).trans_lt hf.2.1
  obtain ⟨y,hy,he⟩ := (h.closed f).exists_infDist_eq_dist (h.ne f) (X f (σ f))
  let k := y - X f (σ f)
  have hk : ‖k‖ = d := by
    rw [show ‖k‖ = dist y (X f (σ f)) from (dist_eq_norm _ _).symm,dist_comm,
      ← he,h.exact_dist hab hdist ht]
  have hk' := norm_pos_iff.mp (hd.trans_eq hk.symm)
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ H f, ‖k‖/10 ≤ dist z y := by
    rcases le_or_gt (‖k‖/10) (dist p y) with hl|hl
    · exact ⟨p,hp,hl⟩
    have hle := dist_triangle p y q
    rw [dist_comm y q] at hle
    exact ⟨q,hq,by linarith⟩
  obtain ⟨l,hl,φ,hφ,hscale⟩ := zoom hB.toIsPreBrownianReal hk'
  refine (image_probability hφ (mapsTo_image φ inbound)).trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg hu
  obtain ⟨w,hw,rfl⟩ := hu
  intro hbad
  let v := spliceAt σ f (φ w)
  have hs := h.past hab d
  have ha : a ≤ σ f := (h.span hab d f).1
  have heq : EqOn (X f) (X v) (Icc 0 (σ f)) := hs.before f (φ w)
  have hv : H f = H v := h.same f v (heq.mono (Icc_subset_Icc_right ha))
  have hstart : X f (σ f) = X v (σ f) := heq ⟨hs.1 f,le_rfl⟩
  have hfirst : IsLeast {s | a ≤ s ∧ X v s ∈ H f} (encounter H a b 0 v) := by
    rw [hv]
    exact h.first_hit hab hbad.2.1
  refine scaled_trial (h.conn f) hy hz hk' hz' ha ?_ ?_ hl (g := w) ?_ hw hfirst
    (by rwa [hk]) hbad.2.2
  · intro x hx z' hz''
    rw [← heq (show x ∈ Icc 0 (σ f) from ⟨h.start.trans hx.1,hx.2⟩),hk]
    exact h.separating hab hdist ht hx hz''
  · rw [← hstart,show k = y - X f (σ f) from rfl,add_sub_cancel]
  intro s hs'
  have hm : X v (σ f+l*s) = X f (σ f) + X (φ w) (l*s) :=
    hs.after f hg (mul_nonneg hl.le hs')
  rw [hm,hstart,hscale _ _ hs']

theorem null_adverse (hB : IsBrownianReal (fun t (x : F) => x t) P) (hr : 0 < r) :
    (P.prod P) {f | f ∈ adverse H a b r ∧ (H f).Nontrivial} = 0 := by
  refine stopped_trial (σ := fun n => encounter H a b (1/(n+1:ℝ))) (τ := encounter H a b 0)
    hB (inbound_pos hB) (h.adverse_meas hab r) (fun _ => h.past hab _)
    (fun f _ => h.tends hab f) (fun _ hf => h.stable hab hf.1) ?_
  rintro f ⟨hf,p,hp,q,hq,hne⟩
  have hd := h.strict_before hab (show a ∈ Ico a (encounter H a b 0 f) from ⟨le_rfl,hf.1⟩)
  have hl := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos hr)),hl.eventually (gt_mem_nhds hd),
    hl.eventually (gt_mem_nhds (dist_pos.mpr hne))] with n hn hn' hn''
  exact h.trial hab hB hf (by positivity) (by linarith) hn'.le hp hq hn''.le

end Obstacle

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
