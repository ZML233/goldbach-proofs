import Conjectures.BrownianBuriedPoints.InfiniteArms.Transfer

/-
SPDX-License-Identifier: Apache-2.0
Adapts the proofs in InfiniteArms.Prefix, Transfer and Limit.
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, Intersection, FrozenTargets, Excursions, Splice and Avoidance.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

open Real
variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
    {b q j k r C : ℝ} {n : ℕ}

def normalized (μ : Measure Ω) (n : ℕ) (r : ℝ) := log (-log r) * μ.real (arms r n)
def peak (μ : Measure Ω) (n : ℕ) := limsup (normalized μ n) (𝓝[>] 0)
def Base (μ : Measure Ω) (b : ℝ) := 0 < b ∧ Tendsto (normalized μ 2) (𝓝[>] 0) (𝓝 b)

lemma nonnegative (μ : Measure Ω) (n : ℕ) : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ normalized μ n r := by
  filter_upwards [factor_limit.eventually (eventually_ge_atTop 0)] with r hr
  exact mul_nonneg hr measureReal_nonneg

lemma bounded [IsProbabilityMeasure μ] (hc : Base μ b) (hn : 2 ≤ n) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (normalized μ n) := by
  apply hc.2.isBoundedUnder_le.mono_le
  filter_upwards [factor_limit.eventually (eventually_ge_atTop 0)] with r hr
  exact mul_le_mul_of_nonneg_left (measureReal_mono (arms_anti _ hn)) hr

/-- A bound for the inner two-arm test, uniform even when the inner radius is
smaller than every fixed scale used in the construction. -/
theorem prefix_from_base (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hc : Base (P.prod P) b) (hq : 0 < q) (hq' : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℝ in atTop, ∀ s : ℝ, exp (-j) < s → s < 1/2 →
      ∀ r : ℝ, 0 < r → r < 1/2 →
      (P.prod P).real (prefixEvent r s j) ≤
        (P.prod P).real (arms r 2) / (q^4*b) * (log j + C) := by
  let D := 2*q/(1-q)
  have hd : 0 < D := div_pos (by positivity) (by linarith)
  have hdp : 0 < D+2 := by linarith
  obtain ⟨L,hL,hloops⟩ := abundant hB hq'
  obtain ⟨h2,hl⟩ := hc
  have hlim := hl.comp (exp_down.comp (tendsto_id.const_mul_atTop hdp))
  have hlt : q*b < b := mul_lt_of_lt_one_left h2 hq'
  refine ⟨log (D+2),log_nonneg (by linarith),?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop (log L),
    hlim.eventually (lt_mem_nhds hlt)] with j hj hle hu s hs hs' r hr hr'
  have hj' : 0 < j := by linarith
  change q*b < log (-log (exp (-((D+2)*j)))) *
    (P.prod P).real (arms (exp (-((D+2)*j))) 2) at hu
  rw [log_exp,neg_neg,log_mul hdp.ne' hj'.ne',add_comm] at hu
  have h := ext_bound hB hq hq' rfl hL hloops hj' hle hs hs' hr hr'
  have hm := mul_le_mul_of_nonneg_right h
    (add_nonneg (log_nonneg hj.le) (log_nonneg (show 1 ≤ D+2 by linarith)))
  have hn := mul_le_mul_of_nonneg_left hu.le
    (mul_nonneg (show 0 ≤ (P.prod P).real (prefixEvent r s j) from measureReal_nonneg)
      (pow_nonneg hq.le 3))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hm,hn]



lemma peak_bound (hc : Base μ b) (hq : 0 < q) {A : ℝ}
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), μ.real (arms r n) ≤ μ.real (arms r 2) / (q^4*b) * A) :
    q^4 * peak μ n ≤ A := by
  obtain ⟨h2,hlim⟩ := hc
  have ht := (hlim.div_const (q^4*b)).mul_const A
  have hle : peak μ n ≤ b / (q^4*b) * A := by
    rw [← ht.limsup_eq]
    apply limsup_le_limsup _ (isBoundedUnder_of_eventually_ge
      (nonnegative μ n)).isCoboundedUnder_le ht.isBoundedUnder_le
    filter_upwards [h,factor_limit.eventually (eventually_ge_atTop 0)] with r hr hr'
    exact (mul_le_mul_of_nonneg_left hr hr').trans_eq (by unfold normalized; ring)
  have he : b / (q^4*b) * A = A/q^4 := by field_simp
  rw [he] at hle
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < q^4)).mp hle

/-- Only the two-arm limit is used. Take a limsup at the chosen fixed order
before removing the buffer between the stopped path and the outer test. -/
theorem transfer_peak (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hc : Base (P.prod P) b) (hn : 2 ≤ n) (hq : 0 < q) (hq' : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℝ in atTop, ∀ k : ℝ, 0 < k → k < j → exp (-k) < 1/2 →
      q^4 * peak (P.prod P) n ≤ (log j+C) * (P.prod P).real (arms (exp (-k)) n) +
        k/j * (2*(log j+C) + 4*log 2) := by
  obtain ⟨C,hC,hp⟩ := prefix_from_base hB hc hq hq'
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hp
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop 1] with j hj hj' k hk hkj hs
  apply peak_bound hc hq
  filter_upwards [small_pos _ (exp_pos (-k))] with r hr
  have h2 := hc.1
  refine split_estimate hB hk hs hr.1 hr.2 hn hj' hkj
    (div_nonneg measureReal_nonneg (by positivity)) hC ?_
  intro x hx
  exact hJ x (hj.trans hx) _ (exp_lt_exp.mpr (neg_lt_neg (hkj.trans_le hx)))
    hs r hr.1 (hr.2.trans hs)

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
