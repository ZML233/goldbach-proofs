import Conjectures.BrownianBuriedPoints.FiniteContact.Tickets

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules Excursions, Avoidance and FrozenTargets, Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase AvoidanceRotationalTube AvoidanceAnnulusExit
noncomputable section

def rad (n k : ℕ) := (1/2:ℝ)^n * (2:ℝ)^k
lemma rad_pos (n k : ℕ) : 0 < rad n k := by unfold rad; positivity
lemma rad_top (n : ℕ) : rad n n = 1 := by rw [rad,← mul_pow]; norm_num
lemma rad_zero (n : ℕ) : rad n 0 = (1/2:ℝ)^n := by simp [rad]
lemma rad_succ (n k : ℕ) : rad n (k+1) = 2 * rad n k := by unfold rad; rw [pow_succ]; ring
lemma rad_mono (n : ℕ) : StrictMono (rad n) :=
  strictMono_nat_of_lt_succ fun i => by rw [rad_succ]; linarith [rad_pos n i]
lemma rad_le {n k : ℕ} (hk : k ≤ n) : rad n k ≤ 1 :=
  ((rad_mono n).monotone hk).trans_eq (rad_top n)

def up (r : ℝ) (z : ℂ) := AnnulusHitOuter (r/2) (2*r) z

lemma upperMeas {a b : ℝ} (h : a < b) (z : ℂ) : MeasurableSet (AnnulusHitOuter a b z) := by
  have ht := (measurableSet_annulusHitOuter h).preimage
    (measurable_const.prodMk measurable_id : Measurable (fun f : Ω => (z,f)))
  exact ht

lemma up_meas {r : ℝ} (hr : 0 < r) (z : ℂ) : MeasurableSet (up r z) :=
  upperMeas (show r/2 < 2*r by linarith) z

lemma up_half {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z‖ = r) :
    (P.prod P).real (up r z) = 1/2 := by
  rw [up,annulusExitProb_eq_log hB (half_pos hr) (by linarith) (by linarith) (by linarith),
    hz,show r / (r/2) = 2 by field_simp, show 2*r / (r/2) = 2^2 by field_simp,
    Real.log_pow]
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num
  field_simp

def marked (m : Set ℂ → Prop) (r : ℝ) (z : ℂ) : Set Ω :=
  {f | ∃ u : ℝ, 0 ≤ u ∧ (∀ s ∈ Icc (0:ℝ) u, r/2 < ‖z+X f s‖ ∧ ‖z+X f s‖ < 2*r) ∧
    m (trace z f u) ∧ ‖z+X f u‖ > r}

def trial (m : Set ℂ → Prop) (r : ℝ) (z : ℂ) : Set Ω :=
  up r z ∩ marked m r z

lemma marked_of_stay {m : Set ℂ → Prop} (hm : Monotone m)
    {z : ℂ} {r t : ℝ} {f : Ω} (h : f ∈ marked m r z) (he : ‖z+X f t‖ = 2*r) (ht : 0 ≤ t) :
    m (trace z f t) := by
  obtain ⟨u,_,hs,hmu,_⟩ := h
  have hu : u ≤ t := le_of_not_gt fun ht' => (hs t ⟨ht,ht'.le⟩).2.ne he
  exact hm (image_mono (Icc_subset_Icc_right hu)) hmu

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
