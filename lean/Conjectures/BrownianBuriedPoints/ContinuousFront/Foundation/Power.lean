import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Trials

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

def success (h R : ℝ) := {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ guarded h (T f t) ∧
  ∀ u ∈ Icc (0:ℝ) t, ‖X f u‖ ≤ R}

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {h r R a b p : ℝ}

lemma from_center (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hp : 0 < p) (hp' : p ≤ 1) (hc : chance (P.prod P) p)
    (hh : 0 < h) (n : ℕ) (hR : 2^(n+1)*(4*h) ≤ R) :
    1-(1-p)^(n+1) ≤ (P.prod P).real (success h R) := by
  let r := 4*h
  let b := 2^(n+1)*r
  have hr : 0 < r := by unfold r; positivity
  have hrb : r < b := lt_mul_of_one_lt_left hr (one_lt_pow₀ (by norm_num) (by omega))
  have h0 : ‖(0:ℂ)‖ < r := by simpa
  have hb := h0.trans hrb
  have hnn : 0 ≤ 1-(1-p)^(n+1) := sub_nonneg.mpr
    (pow_le_one₀ (sub_nonneg.mpr hp') (sub_le_self _ hp.le))
  refine le_trans (b := (P.prod P).real (test 0 b (guarded h))) ?_ (outer_mono ?_)
  · refine uniform_section (law hB h0) _ hnn ?_
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal,FiniteContactAux.reach hB h0] with f hf hh'
    let t := first (rim r) 0 f
    have hw : ‖0 + X f t‖ = r := (first_mem (rim_closed _) hh').2
    refine after_hit hB (fun u hu => (before_rim hf h0 u hu).trans hrb)
      (hw.trans_lt hrb) ((repeat_chance hB hp' hc n r hr
        (by unfold r; linarith : h < r/2) _ hw).trans (measureReal_mono ?_))
    exact fun _ h' => guarded_mono h subset_union_right h'
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,FiniteContactAux.reach hB hb] with f hf hh' hg
  refine ⟨_,(first (rim b) 0 f).2,?_,fun u hu => ?_⟩
  · change guarded h (run 0 b f) at hg
    simpa only [run,trace,T,zero_add] using! hg
  have he := early hf hb hh' u hu
  rw [zero_add] at he
  exact he.trans hR

lemma choose_power (hp : 0 < p) :
    ∃ β : ℝ, 0 < β ∧ 1-p ≤ (2:ℝ)^(-β) := by
  have h : Continuous (fun x : ℝ => (2:ℝ)^(-x)) :=
    (Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).comp continuous_neg
  have he : ∀ᶠ x in 𝓝 (0:ℝ), 1-p < (2:ℝ)^(-x) :=
    h.continuousAt.eventually (lt_mem_nhds (show 1-p < (2:ℝ)^(-(0:ℝ)) by
      rw [neg_zero,Real.rpow_zero]; linarith))
  obtain ⟨β,hβ,hβ'⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨β,hβ,hβ'.le⟩

lemma power_est {M β : ℝ} (hm : 0 < M) (hβ : 0 < β) (hn : p ≤ 1)
    (hp : 1-p ≤ (2:ℝ)^(-β)) (n : ℕ) (hs : M ≤ 8*2^n) :
    (1-p)^n ≤ (8:ℝ)^β*M^(-β) := by
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hn) hp n).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num),mul_comm (-β),Real.rpow_natCast_mul (by norm_num)]
  have hs' : M/8 ≤ (2:ℝ)^n := by linarith
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hs' (neg_nonpos.mpr hβ.le)).trans_eq ?_
  rw [Real.div_rpow hm.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8),div_inv_eq_mul,mul_comm]

def estimate (μ : Measure Ω) (C β : ℝ) :=
  ∀ h : ℝ, 0 < h → ∀ M : ℝ, 2 ≤ M → 1-C*M^(-β) ≤ μ.real (success h (M*h))

theorem power_law (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hab : a < b) (h : 0 < (P.prod P) (happens a b)) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ estimate (P.prod P) C β := by
  obtain ⟨L⟩ := get_lock hB hab h
  obtain ⟨p,hp,hp',hc⟩ := trial_chance hB L
  obtain ⟨β,hβ,hb⟩ := choose_power hp
  refine ⟨8^β,β,by positivity,hβ,?_⟩
  intro h hh M hm
  have hm' : 0 < M := by linarith
  rcases le_or_gt M 8 with hl|hl
  · have hle := power_est hm' hβ hp' hb 0 (by simpa using hl)
    rw [pow_zero] at hle
    exact (sub_nonpos.mpr hle).trans measureReal_nonneg
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (show 1 ≤ M/8 by linarith) (by norm_num : (1:ℝ) < 2)
  have hR : 2^(n+1)*(4*h) ≤ M*h := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hn hh.le]
  exact (sub_le_sub_left (power_est hm' hβ hp' hb (n+1) (by linarith)) _).trans
    (from_center hB hp hp' hc hh n hR)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
