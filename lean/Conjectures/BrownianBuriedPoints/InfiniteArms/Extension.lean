import Conjectures.BrownianBuriedPoints.InfiniteArms.Loops
import Conjectures.BrownianBuriedPoints.InfiniteArms.Symmetry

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

variable {P : Measure F} [IsProbabilityMeasure P]
  {a b R s r p q : ℝ} {z : ℂ}

def finish (a b R : ℝ) (S : Set ℂ) := bridge a b S ∧ cross a (R/2) 2 S

lemma finish_mono (a b R : ℝ) : Monotone (finish a b R) :=
  fun _ _ hs h => ⟨h.1.mono hs,h.2.mono hs⟩

lemma join_prob (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : 0 < s) (hs' : s < R)
    (hr : r ≤ a) (hab : a < b) (hb : b ≤ R/2) (hp : 0 ≤ p)
    (hf : ∀ z : ℂ, ‖z‖ = s → p ≤ (P.prod P).real (test z R (finish a b R))) :
    (P.prod P).real (test 0 s (cross r b 2)) * p ≤ (P.prod P).real (goal 0 R r 2) := by
  have h0 : ‖(0:ℂ)‖ < s := by simpa
  refine outer_single (law hB h0) _ _ hp ?_
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB h0] with f he hh h
  let t := first (rim s) 0 f
  have hw : ‖0 + X f t‖ = s := (first_mem (rim_closed _) hh).2
  have hpre := fun u hu => (before_rim he h0 u hu).trans hs'
  refine (hf _ hw).trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB (hw.trans_lt hs')] with g hg hhit
  intro h'
  change cross r (R/2) 2 (run 0 R (paste t f g))
  have h1 : run 0 s f ⊆ run 0 R (paste t f g) := by
    rw [split_run hpre hg hhit]
    exact subset_union_left
  have h2 : run (0 + X f t) R g ⊆ run 0 R (paste t f g) := by
    rw [split_run hpre hg hhit]
    exact subset_union_right
  exact join_arms hr hab hb (cross.mono h h1) (h'.1.mono h2) (h'.2.mono h2)

lemma chain_prob (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {u : ℝ} (ha : 0 < a) (hu : a < u) (hub : u ≤ b) (hb : b < R/2) (hq : 0 < q)
    (hloops : ∀ z : ℂ, ‖z‖ = a → q ≤ (P.prod P).real (test z u (bridge a u)))
    (hreturn : ∀ w : ℂ, a < ‖w‖ → ‖w‖ ≤ 1 →
      q ≤ (P.prod P).real (AnnulusHitOuter a R w)ᶜ)
    (hz : a < ‖z‖) (hz' : ‖z‖ ≤ 1) (hR : 1 < R) (hb' : b ≤ 1) :
    q^3 * (P.prod P).real (arms (a/R) 2) ≤ (P.prod P).real (test z R (finish a b R)) := by
  let μ := P.prod P
  let v := μ.real (arms (a/R) 2)
  have hv : 0 ≤ v := measureReal_nonneg
  have ha' := (hu.trans_le hub).trans hb
  have huR := hub.trans_lt (hb'.trans_lt hR)
  have hfinal (w : ℂ) (hw : ‖w‖ = u) : q * v ≤ μ.real (goal w R a 2) := by
    have h1 := hu.trans_eq hw.symm
    exact (mul_le_mul_of_nonneg_right (hreturn w h1 (hw.trans_le (hub.trans hb'))) hv).trans
      (inward (Q := cross a (R/2) 2) hB h1 (hw.trans_lt huR) hv
        (fun _ _ h h' => h'.mono h) (fun _ h => fresh hB ha ha' h))
  have hmiddle (w : ℂ) (hw : ‖w‖ = a) : q * (q * v) ≤ μ.real (test w R (finish a b R)) := by
    have hv' := mul_nonneg hq.le hv
    refine (mul_le_mul_of_nonneg_right (hloops _ hw) hv').trans
      (outward hB (hw.trans_lt hu) huR hv' ?_)
    intro S hs y hy
    refine (hfinal y hy).trans (measureReal_mono ?_)
    intro f hf
    refine ⟨?_,cross.mono hf subset_union_right⟩
    intro F hF
    obtain ⟨C,hc,hbar⟩ := hs F hF
    exact ⟨C,hc.trans (sdiff_subset_sdiff subset_union_left Subset.rfl),
      hbar.1,fun D hd x hx hx' y hy hy' => hbar.2 D hd x hx hx' y hy (hub.trans hy')⟩
  rw [show q^3 * μ.real (arms (a/R) 2) = q*(q*(q*v)) by unfold v; ring]
  exact (mul_le_mul_of_nonneg_right (hreturn z hz hz') (show 0 ≤ q*(q*v) by positivity)).trans
    (inward hB hz (hz'.trans_lt hR) (by positivity) (finish_mono _ _ _) hmiddle)

end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
