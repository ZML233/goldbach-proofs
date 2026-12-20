import Conjectures.BrownianBuriedPoints.FiniteArms.Convergence
import Conjectures.BrownianBuriedPoints.FiniteArms.Chain
import Conjectures.BrownianBuriedPoints.FiniteArms.Renewal

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, Intersection, FrozenTargets, Excursions, Splice and Avoidance.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

open Real InfiniteArmsAux
variable {P : Measure F} [IsProbabilityMeasure P] {b : ℝ}

/-- Uniform in radius, for each fixed order separately. -/
theorem positive_lower (hB : IsBrownianReal (fun t (x : F) => x t) P) (m : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), a ≤ normalized (P.prod P) m r := by
  obtain ⟨p,hp,hp',hw⟩ := walk_lower hB m
  obtain ⟨d,hd⟩ := exists_nat_ge (1/p)
  refine ⟨p^d*p/16,by positivity,?_⟩
  have hl : 0 < log 2 := log_pos (by norm_num)
  have ht := depth_limit.atTop_div_const hl
  filter_upwards [ht.eventually (eventually_ge_atTop 2), ht.eventually (eventually_ge_atTop (8/p)),
    factor_limit.eventually (eventually_ge_atTop (1+log (2/log 2))),
    small_pos _ (show (0:ℝ) < 1/2 by norm_num)] with r hr2 hrp hlog hr
  let k := ⌈-log r / log 2⌉₊
  have hk : -log r / log 2 ≤ k := Nat.le_ceil _
  have hk2 : 2 ≤ k := by exact_mod_cast hr2.trans hk
  have hk' : (2:ℝ) ≤ k := hr2.trans hk
  have hkr : -log r ≤ k*log 2 := (div_le_iff₀ hl).mp hk
  have hbd : p^d*p/8 ≤ (1 + log k) * (P.prod P).real (arms r m) := by
    refine renewal_lower hp hp' hd hk2 (hrp.trans hk) ?_
    intro n hn
    refine (hw n (hk2.trans hn)).trans (measureReal_mono (arms_mono ?_ hr.2))
    rw [← log_le_log_iff (by positivity) hr.1,log_pow,one_div,log_inv]
    have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hn' hl.le]
  have hpos : 0 < -log r := neg_pos.mpr (log_neg hr.1 (hr.2.trans (by norm_num)))
  have htop : (k:ℝ) ≤ 2/log 2 * (-log r) := by
    have hlt : (k:ℝ) < -log r / log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [show 2 / log 2 * -log r = 2 * (-log r / log 2) by ring]
    linarith
  have hle := log_le_log (show (0:ℝ) < k by linarith) htop
  rw [log_mul (by positivity) hpos.ne'] at hle
  have hfactor : 1+log k ≤ 2*log (-log r) := by linarith
  unfold normalized
  linarith only [hbd,mul_le_mul_of_nonneg_right hfactor
    (measureReal_nonneg (μ := P.prod P) (s := arms r m))]

theorem all_orders (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hc : Base (P.prod P) b) : ok (P.prod P) (peak (P.prod P)) := by
  intro n hn
  obtain ⟨a,ha,h⟩ := positive_lower hB n
  have ht := convergence hB hc hn
  exact ⟨ha.trans_le (ge_of_tendsto ht h),ht⟩

/-- The only remaining convergence statement is the two-arm case.
Its positivity is already a consequence of the marked construction. -/
theorem finite_iff_two (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    (∃ c : ℕ → ℝ, ok (P.prod P) c) ↔
      ∃ a : ℝ, Tendsto (normalized (P.prod P) 2) (𝓝[>] 0) (𝓝 a) := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨_,(hc 2 le_rfl).2⟩
  rintro ⟨a,ha⟩
  obtain ⟨l,hl,h⟩ := positive_lower hB 2
  exact ⟨_,all_orders hB (b := a) ⟨hl.trans_le (ge_of_tendsto ha h),ha⟩⟩

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
