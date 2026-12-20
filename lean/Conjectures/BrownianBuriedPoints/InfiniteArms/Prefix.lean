import Conjectures.BrownianBuriedPoints.InfiniteArms.Extension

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

def ok (μ : Measure Ω) (c : ℕ → ℝ) := ∀ n : ℕ, 2 ≤ n → 0 < c n ∧
  Tendsto (fun r => log (-log r) * μ.real (arms r n)) (𝓝[>] 0) (𝓝 (c n))

/-- The implication makes the test vacuous below the inner endpoint. -/
def prefixEvent (r s j : ℝ) := test 0 s (fun S => r < exp (-j) → cross r (exp (-j)) 2 S)

variable {P : Measure F} [IsProbabilityMeasure P] {c : ℕ → ℝ}
    {D L j k r s q : ℝ}

lemma exp_down : Tendsto (fun x => exp (-x)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero,
    Eventually.of_forall fun _ => exp_pos _⟩

lemma deep_return (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hq : 0 < q) (hq' : q < 1) (hD : D = 2*q/(1-q)) (hj : 0 < j)
    {w : ℂ} (hw : exp (-(2*j)) < ‖w‖) (hw' : ‖w‖ ≤ 1) :
    q ≤ (P.prod P).real (AnnulusHitOuter (exp (-(2*j))) (exp (D*j)) w)ᶜ := by
  have hd : 0 < D := hD.symm ▸ div_pos (by positivity) (by linarith)
  have ht := Real.one_lt_exp_iff.mpr (mul_pos hd hj)
  rw [escape_prob hB (exp_pos _) hw (hw'.trans_lt ht),log_exp,log_exp]
  have he : D*(1-q) = 2*q := by rw [hD,div_mul_cancel₀ _ (by linarith : 1-q ≠ 0)]
  have hn := log_nonpos ((exp_pos _).trans hw).le hw'
  rw [le_sub_comm,div_le_iff₀ (by nlinarith : 0 < D*j - -(2*j))]
  linarith only [hn,congrArg (fun u => u*j) he]

lemma ext_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hq : 0 < q) (hq' : q < 1) (hD : D = 2*q/(1-q))
    (hL : 1 < L)
    (hloops : ∀ a : ℝ, 0 < a → ∀ z : ℂ, ‖z‖ = a →
      q ≤ (P.prod P).real (test z (L*a) (bridge a (L*a))))
    (hj : 0 < j) (hl : log L ≤ j) (hs : exp (-j) < s) (hs' : s < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) :
    (P.prod P).real (prefixEvent r s j) *
      (q^3 * (P.prod P).real (arms (exp (-((D+2)*j))) 2)) ≤
        (P.prod P).real (arms r 2) := by
  let a := exp (-(2*j))
  let b := exp (-j)
  let R := exp (D*j)
  have hd : 0 < D := hD.symm ▸ div_pos (by positivity) (by linarith)
  have hR : 1 < R := one_lt_exp_iff.mpr (mul_pos hd hj)
  have ha : 0 < a := exp_pos _
  have hab : a < b := exp_lt_exp.mpr (by linarith)
  have hb : b < s := hs
  have h1 : s < 1 := by linarith
  have hsmall : b < R/2 := by linarith
  have hL' := zero_lt_one.trans hL
  have hu : a < L*a := lt_mul_of_one_lt_left ha hL
  have hub : L*a ≤ b := by
    unfold a b
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul hL'.ne' (exp_pos _).ne',
      log_exp,log_exp]
    linarith
  rw [show exp (-((D+2)*j)) = a/R by
    unfold a R; rw [← exp_sub]; congr 1; ring]
  rcases lt_or_ge r (a/R) with h|h
  · have hra := h.trans_le (div_le_self ha.le hR.le)
    have hrb := hra.trans hab
    have hsub : prefixEvent r s j ⊆ test 0 s (cross r b 2) := fun _ hf => hf hrb
    have hp : 0 ≤ q^3 * (P.prod P).real (arms (a/R) 2) :=
      mul_nonneg (by positivity) measureReal_nonneg
    refine (mul_le_mul_of_nonneg_right (measureReal_mono hsub) hp).trans
      ((join_prob hB (ha.trans (hab.trans hb)) (h1.trans hR) hra.le hab hsmall.le hp ?_).trans
        (big_le hB hr hr' hR.le))
    intro z hz
    exact chain_prob hB ha hu hub hsmall hq (hloops _ ha)
      (fun _ hw hw' => deep_return hB hq hq' hD hj hw hw')
      ((hab.trans hb).trans_eq hz.symm) (hz.trans_le h1.le) hR (hb.trans h1).le
  · rw [← mul_assoc]
    exact (mul_le_of_le_one_left measureReal_nonneg
      ((mul_le_of_le_one_left (by positivity) measureReal_le_one).trans (pow_le_one₀ hq.le hq'.le))).trans
      (measureReal_mono (arms_mono h hr'))

/-- A bound for the inner two-arm test, uniform even when the inner radius is
smaller than every fixed scale used in the construction. -/
theorem prefix_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hc : ok (P.prod P) c) (hq : 0 < q) (hq' : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℝ in atTop, ∀ s : ℝ, exp (-j) < s → s < 1/2 →
      ∀ r : ℝ, 0 < r → r < 1/2 →
      (P.prod P).real (prefixEvent r s j) ≤
        (P.prod P).real (arms r 2) / (q^4*c 2) * (log j + C) := by
  let D := 2*q/(1-q)
  have hd : 0 < D := div_pos (by positivity) (by linarith)
  have hdp : 0 < D+2 := by linarith
  obtain ⟨L,hL,hloops⟩ := abundant hB hq'
  obtain ⟨h2,hl⟩ := hc 2 le_rfl
  have hlim := hl.comp (exp_down.comp (tendsto_id.const_mul_atTop hdp))
  have hlt : q*c 2 < c 2 := mul_lt_of_lt_one_left h2 hq'
  refine ⟨log (D+2),log_nonneg (by linarith),?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop (log L),
    hlim.eventually (lt_mem_nhds hlt)] with j hj hle hu s hs hs' r hr hr'
  have hj' : 0 < j := by linarith
  change q*c 2 < log (-log (exp (-((D+2)*j)))) *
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

end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
