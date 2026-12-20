import Conjectures.BrownianBuriedPoints.InfiniteArms.Transfer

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

open Real
variable {q a C : ℝ} {μ : Measure Ω} {c : ℕ → ℝ}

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

lemma upper_limit [IsProbabilityMeasure μ] (hc : ok μ c) (ha : low c < a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), log (-log r) * μ.real (allArms r) < a := by
  obtain ⟨_,⟨n,hn,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt
    (show (c '' Ici 2).Nonempty from ⟨_,2,by simp,rfl⟩) ha
  filter_upwards [(hc n hn).2.eventually (gt_mem_nhds hlt),
    factor_limit.eventually (eventually_ge_atTop 0)] with r hr hp
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (measureReal_mono (s₁ := allArms r) (s₂ := arms r n) (fun _ h => h n)) hp) hr

private lemma from_transfer (hq : 0 < q) (hq' : q < 1) (hC : 0 ≤ C)
    (h : ∀ᶠ j : ℝ in atTop, ∀ k : ℝ, 0 < k → k < j → exp (-k) < 1/2 →
      q^4 * low c ≤ (log j+C) * μ.real (allArms (exp (-k))) +
        k/j * (2*(log j+C) + 4*log 2))
    (ha : a < q^5 * low c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), a < log (-log r) * μ.real (allArms r) := by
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
  change q^4 * low c ≤ (log (exp x)+C)*μ.real (allArms (exp (-(exp (q*x))))) +
    exp (q*x)/exp x*(2*(log (exp x)+C)+4*log 2) at ht
  rw [hrad,log_exp] at ht
  change (1+C/x)*a + q*(exp (q*x)/exp x * (2*(x+C)+4*log 2)) < q^5 * low c at hlt
  by_contra! hn
  rw [← hid] at hn
  have hm := mul_le_mul_of_nonneg_left hn
    (add_nonneg zero_le_one (div_nonneg hC hpos.le))
  rw [show (1+C/x)*(q*x*μ.real (allArms r)) =
    q*((x+C)*μ.real (allArms r)) by field_simp] at hm
  linarith only [hm,hlt,mul_le_mul_of_nonneg_left ht hq.le]

theorem infinite_limit {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (hc : ok (P.prod P) c) :
    Tendsto (fun r => log (-log r) * (P.prod P).real (allArms r)) (𝓝[>] 0) (𝓝 (low c)) := by
  refine tendsto_order.mpr ⟨?_,fun _ ha => upper_limit hc ha⟩
  intro a ha
  have ht : Tendsto (fun q : ℝ => q^5 * low c) (𝓝[<] (1:ℝ)) (𝓝 (low c)) := by
    have hi : Tendsto (fun q : ℝ => q) (𝓝[<] (1:ℝ)) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [one_pow,one_mul] using (hi.pow 5).mul_const (low c)
  obtain ⟨q,hq,hq',hqa⟩ :=
    (((eventually_gt_nhds zero_lt_one).filter_mono
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))).and
        ((show ∀ᶠ q in 𝓝[<] (1:ℝ), q < 1 from self_mem_nhdsWithin).and
          (ht.eventually (lt_mem_nhds ha)))).exists
  obtain ⟨C,hC,h⟩ := transfer hB hc hq hq'
  exact from_transfer hq hq' hC h hqa

end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
