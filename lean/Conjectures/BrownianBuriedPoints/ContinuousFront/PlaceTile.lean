import Conjectures.BrownianBuriedPoints.ContinuousFront.Within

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
variable {P : Measure F} [IsProbabilityMeasure P] {N r ε : ℝ}
  {Q : Set ℂ → Prop} {x y u w v c b : ℂ} {V S : Set ℂ}
  {f g : Ω} {t l : ℝ≥0}

lemma scaled_spot (hf : f ∈ runs N Q) (hb : b ≠ 0) (hw : w ∈ V)
    (h : MapsTo (fun z => x+w+b*z) (T f 1) S) :
    present (spot N Q x b V) S := by
  intro F
  have hi : Function.Injective (fun z => x+w+b*z) :=
    (add_right_injective _).comp (mul_right_injective₀ hb)
  obtain ⟨E,hE⟩ := pull_finite F hi
  obtain ⟨C,hc,hi',hk,hq⟩ := hf.2 E
  refine ⟨_,?_,w,hw,C,⟨hq,hi'⟩,hk,(hc.trans sdiff_subset).trans hf.1,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨h (hc hz).1,fun h' => (hc hz).2 (hE z h')⟩

lemma dist_bounded (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) (hr : r ≤ 1) :
    ‖y-x‖ ≤ 2 := by
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ c).trans (by linarith [mem_closedBall.mp hx,mem_closedBall.mp hy])

lemma add_spot (hstart : ∀ s ∈ Icc (0:ℝ) t, u+X f s ∈ closedBall c (r+ε))
    (hv : u + X f t - x ∈ V) (he : 0 < ε)
    (hs : ∀ w ∈ V, ∀ z ∈ closedBall (0:ℂ) N, x+w+b*z ∈ closedBall c r)
    (hb : b ≠ 0) (hl : 0 < (l:ℝ)) (hg : X g 0 = 0) {a : Ω} (ha : a ∈ runs N Q)
    (hz : ∀ s, 0 ≤ s → X g (l*s) = b * X a s) :
    paste t f g ∈ within (closedBall c (r+ε)) (closedBall c r) (present (spot N Q x b V)) u (t+l) := by
  have hh : trace (u+X f t) g l ⊆ closedBall c r := by
    rw [zoom_trace hl hz]
    rintro _ ⟨z,hz',rfl⟩
    simpa using hs _ hv z (ha.1 hz')
  refine ⟨prefix_control hg hstart (fun s hs' => closedBall_subset_closedBall
    (le_add_of_nonneg_right he.le) (hh ⟨s,hs',rfl⟩)),?_,scaled_spot ha hb hv ?_⟩
  · erw [NNReal.coe_add,X_paste_after l.2 f g hg,← add_assoc]
    exact hh ⟨l,⟨l.2,le_rfl⟩,rfl⟩
  intro z hz'
  have hmem := mem_image_of_mem (fun z => u+X f t+b*z) hz'
  rw [← zoom_trace (x := u+X f t) hl hz] at hmem
  simpa using (suffix_trace (z := u) (f := f) (u := (l:ℝ)) hg hmem)

set_option maxHeartbeats 500000 in
lemma spot_do (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hN : 0 < N) (hp : 0 < (P.prod P) (runs N Q)) (x : ℂ) (hb : b ≠ 0)
    (hv : V ∈ 𝓝 v) (hr : r ≤ 1) (he : 0 < ε)
    (hs : ∀ w ∈ V, ∀ z ∈ closedBall (0:ℂ) N, x+w+b*z ∈ closedBall c r) :
    canDo (P.prod P) (closedBall c (r+ε)) (closedBall c r) (present (spot N Q x b V)) := by
  obtain ⟨δ,hδ,hinc⟩ := nhds_basis_closedBall.mem_iff.mp hv
  have hcen : x+v ∈ closedBall c r := by
    simpa using hs v (mem_of_mem_nhds hv) 0 (mem_closedBall_self hN.le)
  obtain ⟨t,p,ht,hp'⟩ := travel_pos hB.toIsPreBrownianReal (lt_min hδ he)
  obtain ⟨l,hl,φ,hφ,hz⟩ := zoom hB.toIsPreBrownianReal hb
  have hp₀ : 0 < (P.prod P).real (runs N Q) :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  refine ⟨t+l,_,mul_pos ht hp₀,?_⟩
  intro u hu
  refine (mul_le_mul_of_nonneg_right (hp' _ (dist_bounded hu hcen hr)) hp₀.le).trans
    (outer_single (paste_preserving hB.toIsPreBrownianReal t) _ _ hp₀.le ?_)
  refine Eventually.of_forall fun f hf =>
    (image_probability hφ (mapsTo_image φ (runs N Q))).trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg ha
  obtain ⟨a,ha,rfl⟩ := ha
  refine add_spot (fun s hs' => closedBall_subset_closedBall
    (add_le_add_right (min_le_right _ _) r) (travel_in hf hu hcen hs')) ?_
      he hs hb hl hg ha (hz a)
  apply hinc
  rw [mem_closedBall,dist_eq_norm,sub_sub,← dist_eq_norm]
  exact (travel_end hf).trans (min_le_left _ _)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
