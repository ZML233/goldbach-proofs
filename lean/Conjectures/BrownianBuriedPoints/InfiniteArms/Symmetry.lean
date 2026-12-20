import Conjectures.BrownianBuriedPoints.InfiniteArms.Meas
import Conjectures.BrownianBuriedPoints.InfiniteArms.Restart

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community BrownianBuriedPoints modules, in particular
FiniteContact, FrozenTargets, Excursions and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.InfiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {z w : ℂ} {r a R s : ℝ} {n : ℕ}

/-- A similarity takes a stopped crossing to a stopped crossing. -/
lemma scale_goal (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hz : ‖z‖ < R) {k : ℂ} (hk : k ≠ 0) :
    (P.prod P).real (goal z R a n) ≤
      (P.prod P).real (goal (k*z) (‖k‖*R) (‖k‖*a) n) := by
  obtain ⟨τ,hτ,φ,hφ,hx⟩ := zoom hB.toIsPreBrownianReal hk
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) (hφ.measure_preimage_le _))
  have hR : ‖k*z‖ < ‖k‖*R := by
    rw [norm_mul]; exact mul_lt_mul_of_pos_left hz (norm_pos_iff.mpr hk)
  refine outer_mono ?_
  filter_upwards [hφ.quasiMeasurePreserving.ae (reach hB hR)] with f hf h
  let u := first (rim (‖k‖*R)) (k*z) (φ f)
  have hu : ‖k*z + X (φ f) u‖ = ‖k‖*R := (first_mem (rim_closed _) hf).2
  have hu' : 0 ≤ (u:ℝ)/τ := div_nonneg u.2 hτ.le
  have hc : (u:ℝ)/τ ∈ times (rim R) z f := by
    have he := hx f _ hu'
    rw [mul_div_cancel₀ _ hτ.ne'] at he
    rw [he,← mul_add,norm_mul] at hu
    exact ⟨hu',mul_left_cancel₀ (norm_ne_zero_iff.mpr hk) hu⟩
  have hle := first_le hc
  change cross (‖k‖*a) (‖k‖*R/2) n (run _ _ _)
  rw [mul_div_assoc]
  refine cross.scale hk (show cross a (R/2) n (run z R f) from h) ?_
  rintro _ ⟨t,ht,rfl⟩
  have htu : (τ:ℝ)*t ≤ u := by
    rw [mul_comm]; exact (le_div_iff₀ hτ).mp (ht.2.trans hle)
  exact ⟨τ*t,⟨mul_nonneg hτ.le ht.1,htu⟩,by dsimp only; rw [hx f t ht.1,mul_add]⟩

lemma dilate (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hz : ‖z‖ < R) (hs : 0 < s) :
    (P.prod P).real (goal z R a n) ≤
      (P.prod P).real (goal ((s:ℂ)*z) (s*R) (s*a) n) := by
  simpa only [Complex.norm_real,Real.norm_of_nonneg hs.le] using
    scale_goal (a := a) (n := n) hB hz (Complex.ofReal_ne_zero.mpr hs.ne')

lemma rotate (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 < a) (ha' : a < 1) (hz : ‖z‖ = a) (hw : ‖w‖ = a) :
    (P.prod P).real (goal z 1 a n) ≤ (P.prod P).real (goal w 1 a n) := by
  have hz' := norm_pos_iff.mp (hz.symm ▸ ha : 0 < ‖z‖)
  have hw' := norm_pos_iff.mp (hw.symm ▸ ha : 0 < ‖w‖)
  have h1 : ‖w / z‖ = 1 := by rw [norm_div,hz,hw,div_self ha.ne']
  simpa only [div_mul_cancel₀ _ hz',h1,one_mul] using
    scale_goal (a := a) (n := n) hB (hz.trans_lt ha') (div_ne_zero hw' hz')

lemma suffix_le (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 < a) (hb : a < 1/2) (hz : ‖z‖ = a) :
    (P.prod P).real (goal z 1 a n) ≤ (P.prod P).real (arms a n) := by
  have h0 : ‖(0:ℂ)‖ < a := by simpa
  have ha' : a < 1 := by linarith
  rw [← goal_unit]
  refine uniform_section (law hB h0) _ measureReal_nonneg ?_
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB h0] with f hf hh
  let t := first (rim a) 0 f
  have hw : ‖0 + X f t‖ = a := (first_mem (rim_closed a) hh).2
  refine after_hit hB (fun u hu => (before_rim hf h0 u hu).trans ha') (hw.trans_lt ha')
    ((rotate hB ha ha' hz hw).trans (measureReal_mono ?_))
  exact fun _ h => cross.mono h subset_union_right

lemma le_suffix (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 < a) (hb : a < 1/2) (hz : ‖z‖ = a) :
    (P.prod P).real (arms a n) ≤ (P.prod P).real (goal z 1 a n) := by
  let μ := P.prod P
  have h0 : ‖(0:ℂ)‖ < a := by simpa
  have ha' : a < 1 := by linarith
  have aux : 1 - μ.real (goal z 1 a n) ≤ μ.real (arms a n)ᶜ := by
    refine uniform_section (law hB h0) _ (sub_nonneg.mpr measureReal_le_one) ?_
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB h0] with f hf hh
    let w := (0:ℂ) + X f (first (rim a) 0 f)
    have hw : ‖w‖ = a := (first_mem (rim_closed a) hh).2
    have hcomp : 1 ≤ μ.real (goal w 1 a n) + μ.real (goal w 1 a n)ᶜ := by
      simpa only [union_compl_self,probReal_univ] using
        (measureReal_union_le (μ := μ) (goal w 1 a n) (goal w 1 a n)ᶜ)
    refine le_trans (b := μ.real (goal w 1 a n)ᶜ)
      (by linarith only [hcomp,show μ.real (goal w 1 a n) ≤ μ.real (goal z 1 a n) from
        rotate hB ha ha' hw hz]) (outer_mono ?_)
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB (hw.trans_lt ha')] with g hg hh'
    intro h h'
    rw [← goal_unit] at h'
    exact h (outer_part hf h0 hh hb hg hh' le_rfl h')
  rw [probReal_compl_eq_one_sub₀ (measurable_arms μ hb n)] at aux
  change μ.real (arms a n) ≤ μ.real (goal z 1 a n)
  linarith only [aux]

lemma fresh (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 < a) (hb : a < R/2) (hz : ‖z‖ = a) :
    (P.prod P).real (arms (a/R) n) ≤ (P.prod P).real (goal z R a n) := by
  have hr : 0 < R := by linarith
  have hR := Complex.ofReal_ne_zero.mpr hr.ne'
  have hb' : a/R < 1/2 := (div_lt_iff₀ hr).mpr (by linarith)
  have he : ‖z / (R:ℂ)‖ = a/R := by
    rw [norm_div,hz,Complex.norm_real,Real.norm_of_nonneg hr.le]
  refine (le_suffix hB (div_pos ha hr) hb' he).trans ?_
  simpa only [mul_div_cancel₀ _ hR,mul_one,mul_div_cancel₀ _ hr.ne'] using
    dilate (a := a/R) (n := n) hB (he.trans_lt (by linarith : a/R < 1)) hr

lemma big_le (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hr : 0 < r) (hr' : r < 1/2) (hR : 1 ≤ R) :
    (P.prod P).real (goal 0 R r n) ≤ (P.prod P).real (arms r n) := by
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have h := dilate (a := r) (n := n) hB (show ‖(0:ℂ)‖ < R by simpa) (inv_pos.mpr hR')
  rw [mul_zero,inv_mul_cancel₀ hR'.ne',goal_unit,inv_mul_eq_div] at h
  exact h.trans (measureReal_mono (arms_mono (div_le_self hr.le hR) hr'))

end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
