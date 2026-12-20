import Conjectures.BrownianBuriedPoints.InfiniteArms.Tail
import Conjectures.BrownianBuriedPoints.InfiniteArms.Returns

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

def low (c : ℕ → ℝ) := sInf (c '' Ici 2)

lemma depth_limit : Tendsto (fun r => -log r) (𝓝[>] (0:ℝ)) atTop :=
  tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero

lemma factor_limit : Tendsto (fun r => log (-log r)) (𝓝[>] (0:ℝ)) atTop :=
  tendsto_log_atTop.comp depth_limit

lemma small_pos (a : ℝ) (ha : 0 < a) : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < a :=
  (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds)

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} {c : ℕ → ℝ}
    {q j k r C : ℝ} {n : ℕ}

lemma low_le (hc : ok μ c) (hn : 2 ≤ n) : low c ≤ c n := by
  refine csInf_le ⟨0,?_⟩ ⟨n,hn,rfl⟩
  rintro _ ⟨m,hm,rfl⟩
  exact (hc _ hm).1.le

lemma split_estimate (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hk : 0 < k) (hs : exp (-k) < 1/2) (_hr : 0 < r) (hr' : r < exp (-k))
    (hn : 2 ≤ n) (hj : 1 ≤ j) (hkj : k < j)
    {B : ℝ} (hB' : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ x : ℝ, j ≤ x → (P.prod P).real (prefixEvent r (exp (-k)) x) ≤
      B * (log x + C)) :
    (P.prod P).real (arms r n) ≤ B * ((log j + C) * (P.prod P).real (arms (exp (-k)) n) +
      k/j * (2*(log j + C) + 4*log 2)) := by
  have h0 : ‖(0:ℂ)‖ < exp (-k) := by rw [norm_zero]; exact exp_pos _
  obtain ⟨v,hm,hi,hv,he⟩ := section_minorant (law hB h0)
    (measurable_arms (P.prod P) (hr'.trans hs) n)
  rw [← he]
  have hu := outer_cost hB (exp_pos _) hs hr'.le n
  refine cap_estimate hi hm hk hB' hC hj measureReal_nonneg
    (hu.mono fun f hf => (hv f).trans hf) ?_
  intro x hx
  refine le_trans (outer_mono ?_) (h x hx)
  filter_upwards [return_cost hB hk hs (hkj.trans_le hx) hn r] with f hf
  exact fun h' => hf (lt_of_lt_of_le h' (hv f))

lemma constant_bound (hc : ok μ c) (hn : 2 ≤ n) (hq : 0 < q) {A : ℝ}
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), μ.real (arms r n) ≤ μ.real (arms r 2) / (q^4*c 2) * A) :
    q^4 * low c ≤ A := by
  obtain ⟨h2,hlim⟩ := hc 2 le_rfl
  have ht := (hlim.div_const (q^4*c 2)).mul_const A
  have hle : c n ≤ c 2 / (q^4*c 2) * A := by
    apply le_of_tendsto_of_tendsto (hc n hn).2 ht
    filter_upwards [h,factor_limit.eventually (eventually_ge_atTop 0)] with r hr hr'
    exact (mul_le_mul_of_nonneg_left hr hr').trans_eq (by ring)
  have he : c 2 / (q^4*c 2) * A = A/q^4 := by field_simp
  rw [he] at hle
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < q^4)).mp ((low_le hc hn).trans hle)

/-- First take the small-radius limit for each fixed order. The resulting
comparison is uniform in the order, so the final intersection is at one
fixed positive radius. -/
theorem transfer (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hc : ok (P.prod P) c) (hq : 0 < q) (hq' : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℝ in atTop, ∀ k : ℝ, 0 < k → k < j → exp (-k) < 1/2 →
      q^4 * low c ≤ (log j+C) * (P.prod P).real (allArms (exp (-k))) +
        k/j * (2*(log j+C) + 4*log 2) := by
  obtain ⟨C,hC,hp⟩ := prefix_bound hB hc hq hq'
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hp
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop 1] with j hj hj' k hk hkj hs
  have hlim := ((tail_limit (P.prod P) hs).const_mul (log j + C)).add_const
    (k/j * (2*(log j+C) + 4*log 2))
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply constant_bound hc hn hq
  filter_upwards [small_pos _ (exp_pos (-k))] with r hr
  have h2 := (hc 2 le_rfl).1
  refine split_estimate hB hk hs hr.1 hr.2 hn hj' hkj
    (div_nonneg measureReal_nonneg (by positivity)) hC ?_
  intro x hx
  exact hJ x (hj.trans hx) _ (exp_lt_exp.mpr (neg_lt_neg (hkj.trans_le hx)))
    hs r hr.1 (hr.2.trans hs)

end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
