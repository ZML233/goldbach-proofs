import Conjectures.BrownianBuriedPoints.FiniteContact.Radius
import Conjectures.BrownianBuriedPoints.FiniteContact.Stop

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules Excursions, Avoidance and FrozenTargets, Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase AvoidanceRotationalTube AvoidanceAnnulusExit
noncomputable section
variable {P : Measure F} [IsProbabilityMeasure P] {r : ℝ} {z : ℂ} {M : Marks}

def rim (r : ℝ) := {x : ℂ | ‖x‖ = r}
def shell (r : ℝ) := rim (r/2) ∪ rim (2*r)
lemma rim_closed (r : ℝ) : IsClosed (rim r) := isClosed_eq continuous_norm continuous_const
lemma shell_closed (r : ℝ) : IsClosed (shell r) := (rim_closed _).union (rim_closed _)

lemma reach (hB : IsBrownianReal (fun t (x : F) => x t) P) (hz : ‖z‖ < r) :
    ∀ᵐ f ∂(P.prod P), f ∈ hits (rim r) z := ae_hits_sphere hB z hz

lemma reach_shell (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hr : 0 < r) (hz : ‖z‖ = r) :
    ∀ᵐ f ∂(P.prod P), f ∈ hits (shell r) z := by
  filter_upwards [ae_hits_sphere hB z (show ‖z‖ < 2*r by linarith)] with f h
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,ht,Or.inr he⟩

lemma before_rim {f : Ω} (hf : X f 0 = 0) (hz : ‖z‖ < r) :
    ∀ s ∈ Ico (0:ℝ) (first (rim r) z f), ‖z + X f s‖ < r := by
  intro s hs
  by_contra! h
  have hc : Continuous (fun t => ‖z + X f t‖) :=
    (continuous_const.add (continuous_X f)).norm
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hs.1 hc.continuousOn
    (show r ∈ Icc ‖z + X f 0‖ ‖z + X f s‖ from ⟨by rw [hf,add_zero]; exact hz.le,h⟩)
  have hm : t ∈ times (rim r) z f := ⟨ht.1,he⟩
  exact hs.2.not_ge ((first_le hm).trans ht.2)

lemma shell_eq {f : Ω} {t : ℝ} (ht : 0 ≤ t)
    (hs : ∀ s ∈ Ico (0:ℝ) t, r/2 < ‖z + X f s‖ ∧ ‖z + X f s‖ < 2*r)
    (he : z + X f t ∈ shell r) : (first (shell r) z f : ℝ) = t := by
  have hm : t ∈ times (shell r) z f := ⟨ht,he⟩
  refine le_antisymm (first_le hm) (le_of_not_gt fun h => ?_)
  have hf := first_mem (shell_closed r) (show f ∈ hits (shell r) z from ⟨t,hm⟩)
  have h' := hs _ ⟨hf.1,h⟩
  exact hf.2.elim (fun h0 => h'.1.ne' h0) (fun h0 => h'.2.ne h0)

lemma up_info {f : Ω} (h : f ∈ up r z) :
    (∀ s ∈ Ico (0:ℝ) (first (shell r) z f), ‖z + X f s‖ < 2*r) ∧
    ‖z + X f (first (shell r) z f)‖ = 2*r := by
  obtain ⟨t,ht,hs,he⟩ := h
  rw [shell_eq ht.le hs (Or.inr he)]
  exact ⟨fun s h' => (hs s h').2,he⟩

lemma down_info {f : Ω} (h : f ∈ AnnulusHitInner (r/2) (2*r) z) :
    (∀ s ∈ Ico (0:ℝ) (first (shell r) z f), ‖z + X f s‖ < 2*r) ∧
    ‖z + X f (first (shell r) z f)‖ = r/2 := by
  obtain ⟨t,ht,hs,he⟩ := h
  rw [shell_eq ht.le hs (Or.inl he)]
  exact ⟨fun s h' => (hs s h').2,he⟩

lemma inner_pay (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hm : ∀ i, Monotone (M i)) (D : Finset ℕ) (hz : ‖z‖ < r) (hr : r ≤ 1) :
    payoff (P.prod P) M D r ≤ (P.prod P).real (ticket M D z) := by
  have h0 := (norm_nonneg z).trans hz.le
  have hl := first_law hB.toIsPreBrownianReal (rim_closed r) (reach hB hz)
  have hn : 0 ≤ payoff (P.prod P) M D r := le_pay h0 fun _ _ => measureReal_nonneg
  rw [← one_mul (payoff _ _ _ _), ← probReal_univ (μ := P.prod P)]
  refine outer_single hl _ _ hn ?_
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB hz] with f hf hh
  intro _
  exact ticket_section hB.toIsPreBrownianReal hm (t := first (rim r) z f) (f := f) (z := z)
    (D := D) (D' := D) (fun s hs => (before_rim hf hz s hs).trans_le hr)
    (fun _ hi h => (h hi).elim) (first_mem (rim_closed r) hh).2

lemma down_pay (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hm : ∀ i, Monotone (M i)) (D : Finset ℕ) {k n : ℕ} (hk : k < n)
    (hz : ‖z‖ = rad n k / 2) :
    payoff (P.prod P) M D (rad n (k-1)) ≤ (P.prod P).real (ticket M D z) := by
  cases k with
  | zero =>
    exact inner_pay hB hm D (by simpa only [Nat.zero_sub,hz] using half_lt_self (rad_pos n 0))
      (rad_le (Nat.zero_le _))
  | succ k =>
    rw [Nat.succ_sub_one]
    rw [rad_succ,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hz
    exact pay_le _ _ _ hz

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
