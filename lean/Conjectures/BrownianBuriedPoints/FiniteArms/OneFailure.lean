import Conjectures.BrownianBuriedPoints.FiniteArms.Asymptotic
import Conjectures.BrownianBuriedPoints.FiniteArms.Exact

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

open Real
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {c r : ℝ}
  {P : Measure F} [IsProbabilityMeasure P]

lemma shifted_limit (h : Tendsto (convProb μ) atTop (𝓝 c)) (b : ℝ) :
    Tendsto (fun n : ℕ => (log n + b) * prob μ (n+1)) atTop (𝓝 c) := by
  simpa only [mul_zero,add_zero,add_mul] using
    (deconvolve h).add ((prob_vanish h).const_mul b)

lemma locate {N : ℕ} (hr : 0 < r) (hr' : r < ρ N) :
    ∃ n : ℕ, N ≤ n ∧ ρ (n+1) ≤ r ∧ r ≤ ρ n := by
  have ht : Tendsto ρ atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
  have he : ∃ i, ρ i < r := (ht.eventually (gt_mem_nhds hr)).exists
  have hN : N < Nat.find he := by
    by_contra! h
    exact (Nat.find_spec he).not_ge (hr'.le.trans (rho_anti.antitone h))
  refine ⟨Nat.find he - 1,by omega,?_,le_of_not_gt (Nat.find_min he (by omega))⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact (Nat.find_spec he).le

lemma radial_bounds {n : ℕ} (hn : 1 ≤ n) (ha : ρ (n+1) ≤ r) (hb : r ≤ ρ n)
    (hp : 0 ≤ log (-log r)) :
    (log ((n+1:ℕ):ℝ) + log (log 2)) * prob μ (n+1+1) ≤ normalized μ 2 r ∧
      normalized μ 2 r ≤ (log n + log (4*log 2)) * prob μ (n+1) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hr := (rho_pos _).trans_le ha
  have hr' := hb.trans_lt (rho_lt _)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hpos : 0 < -log r := neg_pos.mpr (log_neg hr (hr'.trans (by norm_num)))
  have h₁ : log ((n+1:ℕ):ℝ) + log (log 2) ≤ log (-log r) := by
    rw [Nat.cast_succ,← log_mul (by positivity) hl.ne']
    apply log_le_log (by positivity)
    have h := log_le_log hr hb
    rw [rho_log] at h
    linarith
  have h₂ : log (-log r) ≤ log n + log (4*log 2) := by
    rw [← log_mul hn0.ne' (by positivity)]
    apply log_le_log hpos
    have h := log_le_log (rho_pos _) ha
    rw [rho_log,Nat.cast_succ] at h
    linarith [mul_le_mul_of_nonneg_right hn1 hl.le]
  rw [prob_eq,prob_eq,normalized]
  exact ⟨mul_le_mul h₁ (measureReal_mono (arms_mono ha hr')) measureReal_nonneg hp,
    mul_le_mul h₂ (measureReal_mono (arms_mono hb (rho_lt _))) measureReal_nonneg
      (hp.trans h₂)⟩

theorem radial_limit (h : Tendsto (convProb μ) atTop (𝓝 c)) :
    Tendsto (normalized μ 2) (𝓝[>] 0) (𝓝 c) := by
  have lo := (shifted_limit h (log (log 2))).comp (tendsto_add_atTop_nat 1)
  have hi := shifted_limit h (log (4*log 2))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨N,hN⟩ := eventually_atTop.mp (lo.eventually (lt_mem_nhds ha))
    filter_upwards [small_pos _ (rho_pos (N+1)),factor_limit.eventually (eventually_ge_atTop 0)]
      with r hr hp
    obtain ⟨n,hn,h₁,h₂⟩ := locate hr.1 hr.2
    exact (hN n (by omega)).trans_le (radial_bounds (by omega) h₁ h₂ hp).1
  intro b hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hi.eventually (gt_mem_nhds hb))
  filter_upwards [small_pos _ (rho_pos (N+1)),factor_limit.eventually (eventually_ge_atTop 0)]
    with r hr hp
  obtain ⟨n,hn,h₁,h₂⟩ := locate hr.1 hr.2
  exact lt_of_le_of_lt (radial_bounds (by omega) h₁ h₂ hp).2 (hN n (by omega))

theorem of_one_failure (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {k : ℕ} (h : prob (P.prod P) (k+1) < 1) :
    ∃ c : ℕ → ℝ, ok (P.prod P) c := by
  obtain ⟨c,hc⟩ := conv_limit hB h
  exact (finite_iff_two hB).mpr ⟨c,radial_limit hc⟩

theorem failure_iff (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    (∃ c : ℕ → ℝ, ok (P.prod P) c) ↔ ∃ k : ℕ, prob (P.prod P) (k+1) < 1 := by
  constructor
  · rintro ⟨c,hc⟩
    have ht : Tendsto ρ atTop (𝓝[>] 0) :=
      (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num : (0:ℝ) < 1/2)
        (by norm_num)).comp (tendsto_add_atTop_nat 2)
    obtain ⟨k,hk,hl⟩ := ((((hc 2 le_rfl).2.comp ht).eventually
      (gt_mem_nhds (show c 2 < c 2 + 1 by linarith))).and
      ((factor_limit.comp ht).eventually (eventually_gt_atTop (max 0 (c 2+1))))).exists
    refine ⟨k,?_⟩
    rw [prob_eq]
    change log (-log (ρ k)) * (P.prod P).real (arms (ρ k) 2) < c 2 + 1 at hk
    change max 0 (c 2+1) < log (-log (ρ k)) at hl
    rw [max_lt_iff] at hl
    exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact hk.trans hl.2) hl.1.le
  rintro ⟨k,h⟩
  exact of_one_failure hB h

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
