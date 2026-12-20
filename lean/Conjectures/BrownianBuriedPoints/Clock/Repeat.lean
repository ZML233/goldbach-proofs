import Conjectures.BrownianBuriedPoints.Clock.Grow
import Conjectures.BrownianBuriedPoints.Clock.Seed

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

variable {P : Measure F} [IsProbabilityMeasure P]
  {B R m p k b : ℝ} {z : ℂ} {a : ℝ≥0} {f : Ω}

lemma add_trial (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hf : ∀ s ∈ Icc (0:ℝ) a, ‖z + X f s‖ < R)
    (hc : p ≤ (P.prod P).real (paid (z+X f a) R m)) :
    p ≤ (P.prod P).real {g | paste a f g ∈ paid z R m} := by
  refine hc.trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB] with g hg h
  refine paid_move a.2 ?_ ?_ h
  · intro s hs
    rw [X_paste_before hs.2]; exact hf s hs
  intro s hs
  exact (congrArg (z + ·) (X_paste_after (t := a) hs f g hg)).trans (add_assoc _ _ _).symm

set_option maxHeartbeats 550000 in
lemma amplify (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hb : 1 < B) (hm : 0 < m) (hp : p ≤ 1)
    (hc : supply (P.prod P) B m p) (n : ℕ) :
    ∀ k : ℝ, 0 < k → ∀ z : ℂ, ‖z‖ = k →
      1-(1-p)^n ≤ (P.prod P).real (paid z (2*B^n*k) (m*k^2)) := by
  induction n with
  | zero =>
    intro k _ z _
    simp
  | succ n ih =>
    intro k hk z hz
    let b := B*k
    let R := 2*B^n*b
    have hkb : k < b := lt_mul_of_one_lt_left hk hb
    have hb₀ := hk.trans hkb
    have hbr : b < R := lt_mul_of_one_lt_left hb₀ (by linarith [one_le_pow₀ hb.le (n := n)])
    have hzb := hz.trans_lt hkb
    let q := 1-(1-p)^n
    have hq : q ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp) _)
    rw [show 2*B^(n+1)*k = R by unfold R b; rw [pow_succ]; ring]
    rw [show 1-(1-p)^(n+1) = q+p*(1-q) by unfold q; rw [pow_succ]; ring]
    refine mixed_section (law hB hzb) _ _ hq (hc k hk z hz) ?_
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal,FiniteContactAux.reach hB hzb]
      with f hf hh
    let a := first (rim b) z f
    have he : ‖z + X f a‖ = b := (first_mem (rim_closed _) hh).2
    have hs (s) (h : s ∈ Icc (0:ℝ) a) := (early hf hzb hh s h).trans_lt hbr
    constructor
    · refine add_trial hB.toIsPreBrownianReal hs ((ih b hb₀ _ he).trans (measureReal_mono ?_))
      exact paid_mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le hkb.le _) hm.le) le_rfl
    intro h
    rw [← probReal_univ (μ := P.prod P)]
    refine measureReal_mono fun g _ => paid_mono le_rfl hbr.le
      (paid_keep h (a := a) ?_ a.2 he)
    exact fun _ h' => X_paste_before h'.2 f g

lemma centered_trials (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hb : 1 < B) (hm : 0 < m) (hp : 0 < p) (hp' : p ≤ 1)
    (hc : supply (P.prod P) B m p) (n : ℕ) (hk : 0 < k)
    (hr : 2*B^n*k ≤ R) :
    1-(1-p)^n ≤ (P.prod P).real (paid 0 R (m*k^2)) := by
  have hk' : k < R := (lt_mul_of_one_lt_left hk
    (by linarith [one_le_pow₀ hb.le (n := n)] : 1 < 2*B^n)).trans_le hr
  have hz : ‖(0:ℂ)‖ < k := by simpa
  have hn : 0 ≤ 1-(1-p)^n := sub_nonneg.mpr (pow_le_one₀
    (sub_nonneg.mpr hp') (sub_le_self _ hp.le))
  refine uniform_section (law hB hz) _ hn ?_
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,FiniteContactAux.reach hB hz] with f hf hh
  let a := first (rim k) 0 f
  have he : ‖0 + X f a‖ = k := (first_mem (rim_closed _) hh).2
  exact add_trial hB.toIsPreBrownianReal (fun s hs => (early hf hz hh s hs).trans_lt hk')
    ((amplify hB hb hm hp' hc n k hk _ he).trans (measureReal_mono (paid_mono le_rfl hr)))

end
end Conjectures.BrownianBuriedPoints.ClockAux
