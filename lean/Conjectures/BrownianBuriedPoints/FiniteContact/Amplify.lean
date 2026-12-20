import Conjectures.BrownianBuriedPoints.FiniteContact.Radial

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules Excursions, Avoidance and FrozenTargets, Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase AvoidanceRotationalTube AvoidanceAnnulusExit
noncomputable section
variable {P : Measure F} [IsProbabilityMeasure P] {r p : ℝ} {z : ℂ} {M : Marks}

private lemma step_ineq (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hm : ∀ i, Monotone (M i)) (D : Finset ℕ) {k n : ℕ} (hk : k < n)
    (he : r = rad n k) (hz : ‖z‖ = r)
    (hp : p/2 ≤ (P.prod P).real (trial (M k) r z)) :
    payoff (P.prod P) M D (rad n (k-1)) + (1-p)*payoff (P.prod P) M D (2*r) +
      p*payoff (P.prod P) M (D.erase k) (2*r) ≤ 2 * (P.prod P).real (ticket M D z) := by
  have hr : 0 < r := he.symm ▸ rad_pos n k
  have hr' : 2*r ≤ 1 := by rw [he,← rad_succ]; exact rad_le hk
  have law := first_law hB.toIsPreBrownianReal (shell_closed r) (reach_shell hB hr hz)
  refine outer_half law _ _ _ (up_meas hr z) (up_half hB hr hz)
    (pay_erase (by positivity) k) hp ?_
  filter_upwards [ae_annulusHitOuter_or_inner hB (show r/2 < ‖z‖ by linarith)
    (show ‖z‖ < 2*r by linarith)] with f hf
  let t := first (shell r) z f
  refine ⟨fun hu => ?_,fun hd => ?_,fun hb => ⟨hb.1,?_⟩⟩
  · have h := up_info hu
    exact ticket_section hB.toIsPreBrownianReal hm (t := t) (z := z) (f := f) (D' := D) (D := D)
      (fun s hs => (h.1 s hs).trans_le hr') (fun _ hi h' => (h' hi).elim) h.2
  · have h := down_info (hf.resolve_left hd)
    have hh : ‖z + X f t‖ = rad n k / 2 := h.2.trans (by rw [he])
    refine (down_pay hB hm D hk hh).trans ?_
    refine outer_mono (s := ticket M D (z + X f t)) ?_
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg
    intro hg'
    exact paste_ticket (f := f) (t := t) (z := z) (D := D) (D' := D) hm
      (fun s hs => (h.1 s hs).trans_le hr') (fun _ hi h' => (h' hi).elim) hg hg'
  · have h := up_info hb.1
    refine ticket_section hB.toIsPreBrownianReal hm (t := t) (z := z) (f := f)
      (D' := D.erase k) (D := D) (fun s hs => (h.1 s hs).trans_le hr') ?_ h.2
    intro i hi he'
    have hik : i = k := by
      by_contra hh
      exact he' (Finset.mem_erase.mpr ⟨hh,hi⟩)
    subst i
    exact marked_of_stay (hm k) hb.2 h.2 t.2

theorem marked_probability (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hm : ∀ i, Monotone (M i)) {n : ℕ} (hn : 0 < n)
    (hp : 0 < p) (hp' : p ≤ 1)
    (htrial : ∀ k < n, ∀ w : ℂ, ‖w‖ = rad n k →
      p/2 ≤ (P.prod P).real (trial (M k) (rad n k) w)) :
    Walk.success p n 1 ≤ (P.prod P).real (ticket M (Finset.range n) 0) := by
  let w (D : Finset ℕ) (k : ℕ) := payoff (P.prod P) M D (rad n k)
  have hstep : ∀ D ⊆ Finset.range n, ∀ k < n,
      w D (k-1) + (1-p) * w D (k+1) + p * w (D.erase k) (k+1) ≤ 2 * w D k := by
    intro D _ k hk
    rw [mul_comm (2:ℝ),← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    unfold w
    rw [rad_succ]
    refine le_pay (rad_pos n k).le fun z hz => ?_
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm _ 2]
    exact step_ineq hB hm D hk rfl hz (htrial k hk z hz)
  have hw : Walk.success p n 1 ≤ w (Finset.range n) 0 :=
    Walk.comparison hp hp' w hstep (fun _ _ => pay_top (rad_pos n n).le)
      (Finset.Subset.refl _) (Nat.zero_le _)
  exact hw.trans (inner_pay hB hm _ (by rw [norm_zero]; exact rad_pos n 0) (rad_le hn.le))

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
