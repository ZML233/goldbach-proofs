import Conjectures.BrownianBuriedPoints.ContinuousFront.HitLaw
import Conjectures.BrownianBuriedPoints.ContinuousFront.FastSkip

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
variable {f g : Ω} {b x h : ℝ} {N m : ℕ}

def exceptional (b h : ℝ) (N m : ℕ) := {z : Ω × ℝ | z.2 < b ∧
  candidate b N z < N ∧ passage z.1 b z.2 (candidate b N z) ∧ rich (passed z.1 b) h z.2 m}

lemma exceptional_meas (b h : ℝ) (N m : ℕ) : MeasurableSet (exceptional b h N m) :=
  (measurableSet_lt measurable_snd measurable_const).inter
    ((measurableSet_lt (candidate_meas b N) measurable_const).inter
      ((measurable_passage_at b (candidate_meas b N)).inter (measurable_rich b h m)))

lemma exceptional_tip (hf : sound f b) (hx : x < b)
    (he : (spliceAt (hit b x N) f g,x) ∈ exceptional b h N m) :
    let a := epoch (hit b x N) f
    (X f a).re = x ∧ front f b a = x ∧ X f a ∈ reach (T f a) (bank b) := by
  let σ := hit b x N
  let a := epoch σ f
  have ha : (a:ℝ) = σ f := Real.coe_toNNReal _ (hit_nonneg hx N f)
  have hpre : EqOn (X f) (X (paste a f g)) (Icc 0 (σ f)) :=
    fun _ hu => (X_paste_before (hu.2.trans_eq ha.symm) _ _).symm
  have hp := he.2.2.1
  have ht : candidate b N (spliceAt σ f g,x) = a :=
    (same_hit hf hx hpre he.2.1 hp).trans ha.symm
  change passage (paste a f g) b x (candidate b N (spliceAt σ f g,x)) at hp
  rw [ht] at hp
  have h₁ := hp.2.1
  have h₂ := hp.value
  have h₃ := hp.reached
  rw [X_paste_before le_rfl] at h₁ h₃
  unfold front at h₂
  rw [paste_trace f g le_rfl] at h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

def porous (f : Ω) (b h : ℝ) := ∀ t : ℝ,
  0 ≤ t → (X f t).re < b → (X f t).re = front f b t →
  X f t ∈ reach (T f t) (bank b) → holes f t (1000*h)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
