import Conjectures.BrownianBuriedPoints.Clock.Certain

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

def mirror (f : Ω) (x : ℂ) := X f 1 - x
def turn (d : Route) : Route := (1-d.1,-d.2)
def opposite (e : Option Route) := e.map turn

variable {f : Ω} {s t a b r : ℝ} {x y : ℂ} {e : Option Route}

lemma mirror_twice (f : Ω) (x : ℂ) : mirror f (mirror f x) = x := sub_sub_cancel _ _
lemma mirror_cont (f : Ω) : Continuous (mirror f) := continuous_const.sub continuous_id
lemma mirror_inj (f : Ω) : Function.Injective (mirror f) :=
  Function.LeftInverse.injective (g := mirror f) (mirror_twice f)

lemma mirror_dist (f : Ω) (x y : ℂ) : dist (mirror f x) (mirror f y) = dist x y := by
  rw [mirror,mirror,dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_left,norm_sub_rev]

lemma rev_time (ht : t ∈ I_unit) : 1-t ∈ I_unit :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

lemma back_X (f : Ω) (ht : t ∈ I_unit) : X (back f) (1-t) = mirror f (X f t) := by
  have h := X_revFull2_of_le 1 f (rev_time ht).1 (rev_time ht).2
  rw [NNReal.coe_one,sub_sub_cancel] at h
  exact h

lemma mirror_trace (f : Ω) : MapsTo (mirror f) (T f 1) (T (back f) 1) := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨1-u,rev_time hu,back_X f hu⟩

lemma mirror_back (f : Ω) : MapsTo (mirror f) (T (back f) 1) (T f 1) := by
  rintro _ ⟨u,hu,rfl⟩
  have he := X_revFull2_of_le 1 f hu.1 hu.2
  rw [NNReal.coe_one] at he
  refine ⟨1-u,rev_time hu,?_⟩
  change X f (1-u) = X f 1 - X (revFull2 1 f) u
  rw [he,sub_sub_cancel]

lemma mirror_related : mirror f y ∈ RClass (T (back f) 1) (mirror f x) ↔
    y ∈ RClass (T f 1) x := by
  refine ⟨fun h => ?_,convey (mirror_cont _) (mirror_inj _) (mirror_trace _)⟩
  simpa only [mirror_twice] using convey (mirror_cont _) (mirror_inj _) (mirror_back f) h

lemma mirror_cluster : mirror f y ∈ cluster (back f) (mirror f x) ↔ y ∈ cluster f x := by
  simp only [cluster,mem_insert_iff,(mirror_inj f).eq_iff,mirror_related]

lemma turned (d : Route) (t : ℝ) : walk (turn d) t = 1-walk d t := by
  unfold walk turn
  push_cast
  rw [show (1-(d.1:ℝ)) + -(d.2:ℝ)*t = 1-((d.1:ℝ)+(d.2:ℝ)*t) by ring]
  generalize (d.1:ℝ)+(d.2:ℝ)*t = v
  rcases le_total v 0 with h|h
  · rw [min_eq_right (by linarith : v ≤ 1),max_eq_left h,
      min_eq_left (by linarith : 1 ≤ 1-v),max_eq_right zero_le_one,sub_zero]
  rcases le_total v 1 with hv|hv
  · rw [min_eq_right hv,max_eq_right h,min_eq_right (by linarith : 1-v ≤ 1),
      max_eq_right (by linarith : 0 ≤ 1-v)]
  rw [min_eq_left hv,max_eq_right zero_le_one,min_eq_right (by linarith : 1-v ≤ 1),
    max_eq_left (by linarith : 1-v ≤ 0),sub_self]

lemma mark_back (f : Ω) (hs : s ∈ I_unit) (e : Option Route) :
    mark (back f) (1-s) (opposite e) = mirror f (mark f s e) := by
  cases e with
  | none => exact back_X f hs
  | some d =>
    change label (back f) (cluster (back f) (X (back f) (1-s))) (turn d) =
      mirror f (label f (cluster f (X f s)) d)
    have he : stops (back f) (cluster (back f) (mirror f (X f s))) (turn d) =
        stops f (cluster f (X f s)) d := by
      unfold stops
      congr 1
      ext u
      simp only [mem_ofPred_eq,turned,back_X f (walk_mem _ _),mirror_cluster]
    rw [back_X f hs,label,he,turned,back_X f (walk_mem _ _)]
    rfl

lemma mirror_mass (f : Ω) (x y : ℂ) (r : ℝ) :
    (occMass (back f) 1 (cluster (back f) (mirror f x) ∩ ball (mirror f y) r)).toReal ≤
      (occMass f 1 (cluster f x ∩ ball y r)).toReal := by
  apply ENNReal.toReal_mono (occ_finite _ _)
  let A := {t | t ∈ I_unit ∧ X (back f) t ∈ cluster (back f) (mirror f x) ∩ ball (mirror f y) r}
  change volume A ≤ _
  rw [← time_reflect 1 A]
  apply measure_mono
  rintro _ ⟨t,ht,rfl⟩
  have he := back_X f (rev_time ht.1)
  rw [sub_sub_cancel] at he
  have h := ht.2
  rw [he,mem_inter_iff,mirror_cluster,mem_ball,mirror_dist] at h
  exact ⟨rev_time ht.1,h.1,mem_ball.mpr h.2⟩

end
end Conjectures.BrownianBuriedPoints.ClockAux
