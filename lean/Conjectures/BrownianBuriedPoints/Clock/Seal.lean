import Conjectures.BrownianBuriedPoints.Clock.Paid
import Conjectures.BrownianBuriedPoints.Clock.Forward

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

variable {f v : Ω} {x p z : ℂ} {r a t R m d : ℝ}

lemma occ_finite (f : Ω) (C : Set ℂ) : occMass f 1 C ≠ ∞ :=
  ((measure_mono (show {s | s ∈ Icc (0:ℝ) 1 ∧ X f s ∈ C} ⊆ Icc 0 1 from
    fun _ h => h.1)).trans_lt (isCompact_Icc.measure_lt_top)).ne

lemma attach_pocket (hp : p ∈ RClass (T f 1) x) (hr : 0 < r)
    (hd : 2*r < dist x p) {S : Set ℂ}
    (hs : S ⊆ (fun u => X f u - p) '' I_unit)
    (hf : fence r S) {y : ℂ} (hy : pocket S r (y-p)) :
    y ∈ RClass (T f 1) x := by
  let U := (fun u => X f u - p) '' I_unit
  have hsep : RClass U (x-p) = RSep U (x-p) :=
    RClass_eq_RSep ((continuous_X _).sub continuous_const) zero_le_one _
  have h0 : (0:ℂ) ∈ RClass U (x-p) := by
    have he : MapsTo (fun w => w-p) (T f 1) U := by
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,hu,rfl⟩
    simpa only [sub_self] using convey (by fun_prop) (fun _ _ h => sub_left_injective h) he hp
  rw [dist_eq_norm] at hd
  have hh := join_barrier hsep hr h0 hd (fence_mono r hs hf) (pocket_mono hy hs)
  have he : MapsTo (fun w => w+p) U (T f 1) := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨u,hu,(sub_add_cancel _ _).symm⟩
  simpa only [sub_add_cancel] using convey (by fun_prop) (add_left_injective p) he hh

set_option maxHeartbeats 500000 in
lemma paid_seals (hR : R ≤ r/32)
    (hp : p ∈ RClass (T f 1) x) (hd : r/8 ≤ dist x z) (hpz : dist p z ≤ r/32)
    (ha : 0 ≤ a) (hu : a+d ≤ 1) (hv : v ∈ paid 0 R m)
    (he : R ≤ ‖X v d‖) (hd' : 0 ≤ d)
    (h : ∀ s ∈ Icc 0 d, X f (a+s) = p + X v s) :
    m ≤ (occMass f 1 (cluster f x ∩ ball z (r/4))).toReal := by
  obtain ⟨t,ht,hs,σ,hσ,hσ',hf,A,hA,hA',hc⟩ := hv
  have htd : t ≤ d := le_of_not_gt fun h' => by
    have hlt := hs d ⟨hd',h'.le⟩
    rw [zero_add] at hlt
    exact he.not_gt hlt
  have hi (s) (hs' : s ∈ Icc 0 t) : a+s ∈ I_unit :=
    ⟨add_nonneg ha hs'.1,by linarith [hs'.2]⟩
  have heq (s) (hs' : s ∈ Icc 0 t) : X f (a+s) - p = 0 + X v s := by
    rw [h s (Icc_subset_Icc_right htd hs')]; abel
  have hsub : trace 0 v t ⊆ (fun u => X f u - p) '' I_unit := by
    rintro _ ⟨s,hs',rfl⟩
    exact ⟨a+s,hi s hs',heq s hs'⟩
  have hdx : 2*σ < dist x p := by linarith [dist_triangle x p z]
  have hmass : (fun u => a+u) '' A ⊆
      {u | u ∈ I_unit ∧ X f u ∈ cluster f x ∩ ball z (r/4)} := by
    rintro _ ⟨s,hs',rfl⟩
    have hi' := hA hs'
    refine ⟨hi s hi',.inr (attach_pocket hp hσ hdx hsub hf ?_),?_⟩
    · rw [heq s hi']; exact hc s hs'
    have hle : dist (X f (a+s)) p ≤ σ/4 := by
      rw [dist_eq_norm,heq s hi']; exact (hc s hs').1
    exact mem_ball.mpr ((dist_triangle _ p _).trans_lt (by linarith))
  refine le_trans ?_ (ENNReal.toReal_mono (occ_finite f _) (measure_mono hmass))
  rwa [time_move]

end
end Conjectures.BrownianBuriedPoints.ClockAux
