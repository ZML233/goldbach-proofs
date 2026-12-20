import Conjectures.BrownianBuriedPoints.FiniteArms.Overshoot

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

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {j : ℕ} {w : ℂ}

lemma joint_rotate (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hw : ‖w‖ = ρ j) :
    joint (P.prod P) j ≤ (P.prod P).real
      (AnnulusHitOuter (ρ (j+1)) 1 w ∩ goal w 1 (ρ j) 2) := by
  let z : ℂ := ρ j
  let k := Complex.exp ((w.arg:ℂ) * Complex.I)
  have hk : ‖k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hw' : k*z = w := by
    rw [mul_comm,show z = (‖w‖:ℂ) by rw [hw]]
    exact Complex.norm_mul_exp_arg_mul_I w
  refine image_probability (measurePreserving_rotMap2 hB w.arg) ?_
  rintro f ⟨h,h'⟩
  refine ⟨?_,?_⟩
  · have he := annulusHitOuter_rot (R₁ := ρ (j+1)) (R₂ := 1) w.arg z
    change rotMap2 w.arg ⁻¹' AnnulusHitOuter _ _ (k*z) = _ at he
    rw [hw'] at he
    rw [← mem_preimage,he]
    exact h
  have he (s : ℝ) : w + X (rotMap2 w.arg f) s = k*(z + X f s) := by
    rw [X_rotMap2,mul_add,hw']
  have ht : times (rim 1) w (rotMap2 w.arg f) = times (rim 1) z f := by
    ext t
    simp only [times,rim,mem_ofPred_eq,he t,norm_mul,hk,one_mul]
  have hs : MapsTo (fun x => k*x) (run z 1 f) (run w 1 (rotMap2 w.arg f)) := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,by simpa only [first,ht] using hs,he s⟩
  have hscale := cross.scale (norm_ne_zero_iff.mp (hk.trans_ne one_ne_zero))
    (show cross (ρ j) (1/2) 2 (run z 1 f) from h') hs
  rw [hk,one_mul,one_mul] at hscale
  exact hscale

lemma fail_inside (hB : IsBrownianReal (fun t (x : F) => x t) P) (j k : ℕ) :
    1 - prob (P.prod P) (k+1) ≤
      (P.prod P).real (goal 0 (ρ j) (ρ (j+(k+2))) 2)ᶜ := by
  let E := goal 0 (ρ j) (ρ (j+(k+2))) 2
  have hj := rho_pos j
  have hd : (P.prod P).real E ≤ prob (P.prod P) (k+1) := by
    have h := dilate (a := ρ (j+(k+2))) (n := 2) hB
      (show ‖(0:ℂ)‖ < ρ j by simpa) (inv_pos.mpr hj)
    rw [mul_zero,inv_mul_cancel₀ hj.ne',goal_unit,rho_add,inv_mul_cancel_left₀ hj.ne'] at h
    unfold E
    rw [prob_eq,rho_add]
    exact h
  have h1 : 1 ≤ (P.prod P).real E + (P.prod P).real Eᶜ := by
    simpa only [union_compl_self,probReal_univ] using measureReal_union_le (μ := P.prod P) E Eᶜ
  change _ ≤ (P.prod P).real Eᶜ
  linarith only [hd,h1]

lemma joint_drop (hB : IsBrownianReal (fun t (x : F) => x t) P) (j k : ℕ) :
    (1 - prob (P.prod P) (k+1)) * joint (P.prod P) j ≤
      prob (P.prod P) (j+1) - prob (P.prod P) (j+(k+2)+1) := by
  let M := j+(k+2)
  let E := check 0 (j+1) \ check 0 (M+1)
  have hd : (P.prod P).real E = prob (P.prod P) (j+1) - prob (P.prod P) (M+1) := by
    have he := measureReal_inter_add_sdiff₀ (s := check 0 (j+1))
      (check_meas (P.prod P) 0 (M+1))
    rw [inter_eq_self_of_subset_right (check_anti 0 (by unfold M; omega))] at he
    unfold E prob
    linarith
  have hz : ‖(0:ℂ)‖ < ρ j := by rw [norm_zero]; exact rho_pos j
  refine (mul_le_mul_of_nonneg_right (fail_inside hB j k)
    (show 0 ≤ joint (P.prod P) j from measureReal_nonneg)).trans (le_trans ?_ hd.le)
  refine outer_single (law hB hz) E _ measureReal_nonneg ?_
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB hz] with f hf hh hfail
  let t := first (rim (ρ j)) 0 f
  let w : ℂ := 0 + X f t
  have hw : ‖w‖ = ρ j := (first_mem (rim_closed _) hh).2
  refine (joint_rotate hB.toIsPreBrownianReal hw).trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB (hw.trans_lt (rho_one _))]
    with g hg hhit
  rintro ⟨hclean,hgoal⟩
  refine ⟨(paste_goal hf hz hh le_rfl (rho_lt _) hg hhit).mpr hgoal,?_⟩
  intro h
  apply hfail
  change cross (ρ M) (1/2) 2 (run 0 1 (paste t f g)) at h
  rw [split_run (fun s hs => (before_rim hf hz s hs).trans (rho_one _)) hg hhit] at h
  have hsmall : ρ M < ρ j / 2 := by rw [← rho_succ]; exact rho_anti (by unfold M; omega)
  refine h.clip le_rfl hsmall (by linarith [rho_one j]) ?_
  intro x hx _ hx'
  exact hx.resolve_right fun h' => (trace_away hclean x h').not_ge (by rwa [rho_succ])

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
