import Conjectures.BrownianBuriedPoints.FiniteArms.Comparison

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
variable {q a C b : ℝ} {μ : Measure Ω} {n : ℕ}

private lemma error_decay (hq : q < 1) (C : ℝ) :
    Tendsto (fun x : ℝ => exp (q*x) / exp x * (2*(x+C) + 4*log 2)) atTop (𝓝 0) := by
  have hd := sub_pos.mpr hq
  have ht : Tendsto (fun x : ℝ => (1-q)*x) atTop atTop := tendsto_id.const_mul_atTop hd
  have h₁ := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
  have h₂ := tendsto_exp_neg_atTop_nhds_zero.comp ht
  have he := (h₁.const_mul (2/(1-q))).add (h₂.const_mul (2*C + 4*log 2))
  simp only [mul_zero,add_zero] at he
  refine he.congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply,pow_one]
  rw [← exp_sub,show q*x-x = -((1-q)*x) by ring]
  field_simp
  ring

private lemma comparison_limit (hq : q < 1) (C a : ℝ) :
    Tendsto (fun x : ℝ => (1+C/x)*a + q*(exp (q*x)/exp x * (2*(x+C)+4*log 2)))
      atTop (𝓝 a) := by
  have ht : Tendsto (fun x : ℝ => C/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simpa only [add_zero,mul_zero,one_mul] using
    (((ht.const_add 1).mul_const a).add ((error_decay hq C).const_mul q))

private lemma from_transfer (hq : 0 < q) (hq' : q < 1) (hC : 0 ≤ C)
    (h : ∀ᶠ j : ℝ in atTop, ∀ k : ℝ, 0 < k → k < j → exp (-k) < 1/2 →
      q^4 * peak μ n ≤ (log j+C) * μ.real (arms (exp (-k)) n) +
        k/j * (2*(log j+C) + 4*log 2))
    (ha : a < q^5 * peak μ n) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), a < log (-log r) * μ.real (arms r n) := by
  have hx : Tendsto (fun r => log (-log r) / q) (𝓝[>] (0:ℝ)) atTop :=
    factor_limit.atTop_div_const hq
  filter_upwards [(tendsto_exp_atTop.comp hx).eventually h,
    hx.eventually ((comparison_limit hq' C a).eventually (gt_mem_nhds ha)),
    small_pos _ (by norm_num : (0:ℝ) < 1/2),hx.eventually (eventually_gt_atTop 0),
    depth_limit.eventually (eventually_gt_atTop 0)] with r hr hlt hr' hx' hd
  let x := log (-log r) / q
  have hpos : 0 < x := hx'
  have hid : q*x = log (-log r) := mul_div_cancel₀ _ hq.ne'
  have hrad : exp (-(exp (q*x))) = r := by rw [hid,exp_log hd,neg_neg,exp_log hr'.1]
  have hk : exp (q*x) < exp x := exp_lt_exp.mpr (mul_lt_of_lt_one_left hpos hq')
  have ht := hr _ (exp_pos _) hk (hrad.trans_lt hr'.2)
  change q^4 * peak μ n ≤ (log (exp x)+C)*μ.real (arms (exp (-(exp (q*x)))) n) +
    exp (q*x)/exp x*(2*(log (exp x)+C)+4*log 2) at ht
  rw [hrad,log_exp] at ht
  change (1+C/x)*a + q*(exp (q*x)/exp x * (2*(x+C)+4*log 2)) < q^5 * peak μ n at hlt
  by_contra! hn
  rw [← hid] at hn
  have hm := mul_le_mul_of_nonneg_left hn
    (add_nonneg zero_le_one (div_nonneg hC hpos.le))
  rw [show (1+C/x)*(q*x*μ.real (arms r n)) =
    q*((x+C)*μ.real (arms r n)) by field_simp] at hm
  linarith only [hm,hlt,mul_le_mul_of_nonneg_left ht hq.le]


theorem convergence {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (hc : Base (P.prod P) b) (hn : 2 ≤ n) :
    Tendsto (normalized (P.prod P) n) (𝓝[>] 0) (𝓝 (peak (P.prod P) n)) := by
  refine tendsto_order.mpr ⟨?_,fun _ ha => eventually_lt_of_limsup_lt ha (bounded hc hn)⟩
  intro a ha
  have ht : Tendsto (fun q : ℝ => q^5 * peak (P.prod P) n) (𝓝[<] (1:ℝ)) (𝓝 (peak (P.prod P) n)) := by
    have hi : Tendsto (fun q : ℝ => q) (𝓝[<] (1:ℝ)) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [one_pow,one_mul] using (hi.pow 5).mul_const (peak (P.prod P) n)
  obtain ⟨q,hq,hq',hqa⟩ :=
    (((eventually_gt_nhds zero_lt_one).filter_mono
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))).and
        ((show ∀ᶠ q in 𝓝[<] (1:ℝ), q < 1 from self_mem_nhdsWithin).and
          (ht.eventually (lt_mem_nhds ha)))).exists
  obtain ⟨C,hC,h⟩ := transfer_peak hB hc hn hq hq'
  exact from_transfer hq hq' hC h hqa

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
