import Conjectures.BrownianBuriedPoints.InfiniteArms.Restart
import Conjectures.BrownianBuriedPoints.InfiniteArms.Corridor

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

open ExcursionsPosLoop
variable {P : Measure F} [IsProbabilityMeasure P]

lemma repeated (hB : IsBrownianReal (fun t (x : F) => x t) P) (n : ℕ) :
    ∃ L : ℝ, 1 < L ∧ ∀ a : ℝ, 0 < a → ∀ z : ℂ, ‖z‖ = a →
      1 - (1-(P.prod P).real GoodLoop)^(n+1) ≤
        (P.prod P).real (test z (L*a) (containsBand a (L*a))) := by
  let μ := P.prod P
  let p := μ.real GoodLoop
  have hp : 0 ≤ 1-p := sub_nonneg.mpr measureReal_le_one
  induction n with
  | zero =>
    refine ⟨5000,by norm_num,fun a ha z hz => ?_⟩
    simpa only [zero_add,pow_one,sub_sub_cancel] using one_trial hB ha hz
  | succ n ih =>
    obtain ⟨L,hL,h⟩ := ih
    refine ⟨L * 5000,by linarith,fun a ha z hz => ?_⟩
    let b := 5000*a
    let R := L*b
    have hab : a < b := by unfold b; linarith
    have hb := ha.trans hab
    have hbr : b < R := lt_mul_of_one_lt_left hb hL
    have hzb := hz.trans_lt hab
    let q := 1-(1-p)^(n+1)
    have hq : q ≤ 1 := sub_le_self _ (pow_nonneg hp _)
    rw [mul_assoc]
    change 1-(1-p)^(n+1+1) ≤ μ.real (test z R (containsBand a R))
    rw [show 1-(1-p)^(n+1+1) = q + p*(1-q) by unfold q; rw [pow_succ]; ring]
    refine mixed_section (law hB hzb) _ _ hq (one_trial hB ha hz) ?_
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB hzb] with f hf hh
    let t := first (rim b) z f
    have he : ‖z + X f t‖ = b := (first_mem (rim_closed b) hh).2
    have hs := fun s h' => (before_rim hf hzb s h').trans hbr
    constructor
    · refine after_hit hB hs (he.trans_lt hbr) ((h b hb _ he).trans (measureReal_mono ?_))
      exact fun g hg => containsBand.mono hg subset_union_right hab.le le_rfl
    intro h'
    refine after_hit hB hs (he.trans_lt hbr) ?_
    rw [← probReal_univ (μ := P.prod P)]
    exact measureReal_mono fun _ _ => containsBand.mono h' subset_union_left le_rfl hbr.le

lemma abundant (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {q : ℝ} (hq : q < 1) :
    ∃ L : ℝ, 1 < L ∧ ∀ a : ℝ, 0 < a → ∀ z : ℂ, ‖z‖ = a →
      q ≤ (P.prod P).real (test z (L*a) (bridge a (L*a))) := by
  let p := (P.prod P).real GoodLoop
  have hp : 0 < p := ENNReal.toReal_pos (pos_prob_goodLoop hB.toIsPreBrownianReal).ne'
    (measure_ne_top _ _)
  have hle : p ≤ 1 := measureReal_le_one
  have hl : Tendsto (fun n : ℕ => 1 - (1-p)^(n+1)) atTop (𝓝 1) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hle)
      (sub_lt_self (1:ℝ) hp)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (h.comp (tendsto_add_atTop_nat 1))
  obtain ⟨n,hn,hn'⟩ := ((hl.eventually (lt_mem_nhds zero_lt_one)).and
    ((hl.mul hl).eventually (lt_mem_nhds (show q < 1*1 by simpa using hq)))).exists
  obtain ⟨L,hL,h⟩ := repeated hB n
  refine ⟨L*L,one_lt_mul_of_lt_of_le hL hL.le,fun a ha z hz => ?_⟩
  rw [mul_assoc]
  have hab : a < L*a := lt_mul_of_one_lt_left ha hL
  have hb := ha.trans hab
  have hbc : L*a < L*(L*a) := lt_mul_of_one_lt_left hb hL
  refine hn'.le.trans ((mul_le_mul_of_nonneg_right (h a ha z hz) hn.le).trans
    (outward hB (hz.trans_lt hab) hbc hn.le ?_))
  intro S hS w hw
  refine (h _ hb _ hw).trans (measureReal_mono ?_)
  exact fun _ hg => two_bands hab.le hbc.le
    (hS.mono subset_union_left le_rfl le_rfl)
    (containsBand.mono hg subset_union_right le_rfl le_rfl)

end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
