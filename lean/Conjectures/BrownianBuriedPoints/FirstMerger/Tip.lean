import Conjectures.BrownianBuriedPoints.FirstMerger.Records
import Conjectures.BrownianBuriedPoints.FiniteArms.WedgeProof

/-
SPDX-License-Identifier: Apache-2.0
Uses the community BrownianBuriedPoints modules under Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FirstMergerAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {f g : Ω} {s t a b u v w q d m r h : ℝ}

open InfiniteArmsAux FiniteArmsAux Real

def rays (b : ℝ) (S : Set ℂ) :=
  ∀ r : ℝ, 0 < r → r < b → cross r b 2 S

def blocked (f : Ω) :=
  ∀ t : ℝ, 0 ≤ t → ∀ b : ℝ, 0 < b → ¬ rays b (T f t)

lemma stopped_blocked (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, ∀ b : ℝ, 0 < b → ¬ rays b (run 0 (1/4) f) := by
  obtain ⟨c,hc⟩ := wedge_suffices hB (Cuts.wedge_estimate hB)
  have hz : Tendsto (fun r => (P.prod P).real (arms r 2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine ((hc 2 le_rfl).2.div_atTop factor_limit).congr' ?_
    filter_upwards [factor_limit.eventually (eventually_gt_atTop 0)] with r hr
    exact mul_div_cancel_left₀ _ (ne_of_gt hr)
  obtain ⟨C,_,hc'⟩ := prefix_bound hB hc (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have he : ∀ᶠ j : ℕ in atTop, ∀ᵐ f ∂P.prod P,
      ¬ rays (exp (-(j:ℝ))) (run 0 (1/4) f) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hc',
      (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with j hj hsmall
    let A := {f : Ω | rays (exp (-(j:ℝ))) (run 0 (1/4) f)}
    have hn : (P.prod P).real A ≤ 0 := by
      have ht := (hz.div_const ((1/2:ℝ)^4*c 2)).mul_const (log j+C)
      rw [zero_div,zero_mul] at ht
      apply ge_of_tendsto ht
      filter_upwards [small_pos (1/2) (by norm_num)] with r hr
      refine le_trans ?_ (hj _ hsmall (by norm_num) _ hr.1 hr.2)
      exact measureReal_mono (fun _ h x => h _ hr.1 x)
    have hn' : (P.prod P) A = 0 := nonpos_iff_eq_zero.mp (not_lt.mp fun h =>
      hn.not_gt (ENNReal.toReal_pos h.ne' (measure_ne_top _ _)))
    exact measure_eq_zero_iff_ae_notMem.mp hn'
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have ha := ae_all_iff.mpr fun j => ae_all_iff.mpr (hN j)
  filter_upwards [ha] with f hf b hb hr
  obtain ⟨j,hj,hb'⟩ := ((eventually_ge_atTop N).and
    ((tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds hb))).exists
  apply hf j hj
  intro r hr₀ hr'
  exact (hr r hr₀ (hr'.trans hb')).clip le_rfl hr' (le_of_lt hb') (fun _ hx _ _ => hx)

lemma scaled_blocked (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {k : ℝ} (hk : 0 < k) :
    ∀ᵐ f ∂P.prod P, ∀ t : ℝ, 0 ≤ t → (∀ s ∈ Icc 0 t, k*‖X f s‖ < 1/4) →
      ∀ b, 0 < b → ¬ rays b (T f t) := by
  have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
  obtain ⟨τ,hτ,φ,hφ,he⟩ := zoom hB.toIsPreBrownianReal hk'
  have hhit := FiniteContactAux.reach hB (by norm_num : ‖(0:ℂ)‖ < (1:ℝ)/4)
  filter_upwards [hφ.quasiMeasurePreserving.ae ((stopped_blocked hB).and hhit)]
    with f hf t _ ht b hb hr
  let u := (first (rim (1/4)) 0 (φ f) : ℝ)
  have hu : τ*t ≤ u := by
    by_contra! h
    have hv := (first_mem (rim_closed _) hf.2)
    have hs : u / τ ∈ Icc (0:ℝ) t :=
      ⟨div_nonneg hv.1 hτ.le,(div_le_iff₀ hτ).mpr (by rw [mul_comm]; exact h.le)⟩
    have ht' := ht _ hs
    have hm : ‖0 + X (φ f) u‖ = 1/4 := hv.2
    have hh := he f _ hs.1
    rw [mul_div_cancel₀ _ hτ.ne'] at hh
    rw [zero_add,hh,norm_mul,Complex.norm_real,Real.norm_of_nonneg hk.le] at hm
    exact ht'.ne hm
  have hmap : MapsTo (fun z => (k:ℂ)*z) (T f t) (run 0 (1/4) (φ f)) := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨τ*s,⟨mul_nonneg hτ.le hs.1,(mul_le_mul_of_nonneg_left hs.2 hτ.le).trans hu⟩,
      by simp only [zero_add,he f _ hs.1]⟩
  apply hf.1 (k*b) (mul_pos hk hb)
  intro r hr₀ hr'
  have hc := cross.scale hk' (hr (r/k) (div_pos hr₀ hk)
    ((div_lt_iff₀ hk).mpr (by rw [mul_comm];exact hr'))) hmap
  rwa [Complex.norm_real,Real.norm_of_nonneg hk.le,mul_div_cancel₀ _ hk.ne'] at hc

lemma blocked_ae (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, blocked f := by
  have he := ae_all_iff.mpr fun i : ℕ =>
    scaled_blocked hB (show (0:ℝ) < (1/2:ℝ)^i by positivity)
  filter_upwards [he] with f hf t ht
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (traceRadius t f)
  rw [zero_mul] at hlim
  obtain ⟨i,hi⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).exists
  exact hf i t ht fun _ hs => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (norm_le_traceRadius f hs) (by positivity)) hi


open DoubleApproachAux

-- The radial clipping argument of InfiniteArms.Cross, here with endpoints
-- allowed anywhere on opposite sides of the closed annulus.
variable {c : ℝ}
private lemma clip_one {γ : ℝ → ℂ} (hγ : ContinuousOn γ I_unit)
    (h0 : ‖γ 0‖ ≤ c) (h1 : d ≤ ‖γ 1‖) (hcd : c < d) :
    ∃ η : ℝ → ℂ, ContinuousOn η I_unit ∧ InjOn η I_unit ∧
      η '' I_unit ⊆ γ '' I_unit ∧ (∀ x ∈ η '' I_unit, c ≤ ‖x‖ ∧ ‖x‖ ≤ d) ∧
      ‖η 0‖ = c ∧ ‖η 1‖ = d := by
  let f := fun t => ‖γ t‖
  have hf : ContinuousOn f I_unit := hγ.norm
  let B := {t ∈ I_unit | f t = d}
  have hb : IsClosed B := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc zero_le_one hf
    (show d ∈ Icc (f 0) (f 1) from ⟨h0.trans hcd.le,h1⟩)
  let t := sInf B
  have ht : t ∈ B := hb.csInf_mem ⟨v,hv,hv'⟩ ⟨0,fun _ h => h.1.1⟩
  have ht0 : 0 ≤ t := ht.1.1
  have ht1 : t ≤ 1 := ht.1.2
  have ht' : f t = d := ht.2
  let A := {u ∈ Icc 0 t | f u = c}
  have hf' := hf.mono (Icc_subset_Icc_right ht1)
  have ha : IsClosed A := hf'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc ht0 hf'
    (show c ∈ Icc (f 0) (f t) from ⟨h0,ht'.symm ▸ hcd.le⟩)
  let s := sSup A
  have hs : s ∈ A := ha.csSup_mem ⟨w,hw,hw'⟩ ⟨t,fun _ h => h.1.2⟩
  have hs' : f s = c := hs.2
  have hsi : s ∈ I_unit := ⟨hs.1.1,hs.1.2.trans ht1⟩
  have hr (u : ℝ) (hu : u ∈ Icc s t) : c ≤ f u ∧ f u ≤ d := by
    have hu0 := hs.1.1.trans hu.1
    constructor
    · by_contra! hn
      obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hu.2
        (hf'.mono (Icc_subset_Icc_left hu0))
        (show c ∈ Icc (f u) (f t) from ⟨hn.le,ht'.symm ▸ hcd.le⟩)
      have hvle : v ≤ s := le_csSup (show BddAbove A from ⟨t,fun _ h => h.1.2⟩)
        (show v ∈ A from ⟨⟨hu0.trans hv.1,hv.2⟩,hv'⟩)
      exact hn.ne ((congrArg f (le_antisymm (hv.1.trans hvle) hu.1)).trans hs')
    · by_contra! hn
      obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hu0
        (hf'.mono (Icc_subset_Icc_right hu.2))
        (show d ∈ Icc (f 0) (f u) from ⟨h0.trans hcd.le,hn.le⟩)
      have htv : t ≤ v := csInf_le (show BddBelow B from ⟨0,fun _ h => h.1.1⟩)
        (show v ∈ B from ⟨⟨hv.1,hv.2.trans (hu.2.trans ht1)⟩,hv'⟩)
      exact hn.ne (ht'.symm.trans (congrArg f (le_antisymm (htv.trans hv.2) hu.2)))
  have he0 : ‖pathSub γ s t 0‖ = c := by simpa [pathSub] using (show ‖γ s‖ = c from hs')
  have he1 : ‖pathSub γ s t 1‖ = d := by simpa [pathSub] using (show ‖γ t‖ = d from ht')
  obtain ⟨η,hη,hi,hsub,hη0,hη1⟩ := exists_inj_arc_of_path
    (pathSub_continuousOn hsi ht.1 hγ)
    (fun he => hcd.ne (he0.symm.trans ((congrArg norm he).trans he1)))
  have hsub' : η '' I_unit ⊆ γ '' Icc s t := by
    apply hsub.trans
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨(1-u)*s+u*t,⟨by nlinarith [hs.1.2,hu.1],by nlinarith [hs.1.2,hu.2]⟩,rfl⟩
  refine ⟨η,hη,hi,hsub'.trans (image_mono (Icc_subset_Icc hs.1.1 ht1)),?_,
    by rwa [hη0],by rwa [hη1]⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := hsub' hx
  exact hr u hu

lemma thin_tip (ht : 0 ≤ t) (hb : blocked (revFull2 t.toNNReal f))
    (hd : 0 < d) : ∃ v, t < v ∧ HClass f v t ⊆ ball (X f t) d := by
  by_contra! hn
  apply hb t ht (d/2) (half_pos hd)
  intro r hr hr'
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp (continuous_X f |>.continuousAt (x := t)) r hr
  let v := t+δ/2
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (hn v (by unfold v;linarith))
  have hd' : d ≤ dist z (X f t) := le_of_not_gt hz'
  let φ := fun y => X f t - y
  have hz₀ : φ z ∈ RClass (φ '' T f v) 0 := by
    have hm := convey (φ := φ) (by unfold φ; fun_prop)
      (fun _ _ he => sub_right_inj.mp he) (mapsTo_image φ _) hz
    rwa [show φ (X f t) = 0 by unfold φ;ring] at hm
  have hzm : d ≤ ‖φ z‖ := by
    unfold φ
    rw [← dist_eq_norm,dist_comm]
    exact hd'
  have hne : (0:ℂ) ≠ φ z := (norm_pos_iff.mp (hd.trans_le hzm)).symm
  obtain ⟨γ,hγ,hm⟩ := hz₀.2.2.resolve_left hne r hr 2
  have h0 (i) : ‖γ i 0‖ ≤ r := by
    simpa only [dist_zero_right] using (mem_ball.mp (hγ i).2.2.2.1).le
  have h1 (i) : d/2 ≤ ‖γ i 1‖ := by
    have h := norm_le_norm_add_dist (φ z) (γ i 1)
    rw [dist_comm] at h
    linarith [mem_ball.mp (hγ i).2.2.2.2]
  choose η hη hi hsub hsize hη₀ hη₁ using fun i => clip_one (hγ i).1 (h0 i) (h1 i) hr'
  refine ⟨η, fun i => ⟨hη i,hi i,?_,onSphere.mpr (hη₀ i),onSphere.mpr (hη₁ i)⟩,
    fun i j hij => (hm i j hij).mono (hsub i) (hsub j)⟩
  intro x hx
  have hy := mem_image_of_mem (η i) hx
  have hnorm := (hsize i _ hy).1
  obtain ⟨_,⟨u,hu,rfl⟩,heq⟩ := (hγ i).2.2.1.image_subset (hsub i hy)
  rw [← heq] at hnorm ⊢
  have hut : u ≤ t := by
    by_contra! huv
    have hdist := he (show dist u t < δ by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr huv)]
      unfold v at hu
      linarith [hu.2])
    unfold φ at hnorm
    rw [← dist_eq_norm,dist_comm] at hnorm
    exact hnorm.not_gt hdist
  refine ⟨t-u,⟨sub_nonneg.mpr hut,sub_le_self _ hu.1⟩,?_⟩
  rw [X_revFull2_of_le _ _ (sub_nonneg.mpr hut) (by rw [Real.coe_toNNReal _ ht];linarith [hu.1]),
    Real.coe_toNNReal _ ht,sub_sub_cancel]

end
end Conjectures.BrownianBuriedPoints.FirstMergerAux
