import Conjectures.BrownianBuriedPoints.ContinuousFront.Return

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
variable {P : Measure F} [IsProbabilityMeasure P] {h t : ℝ}
  {f g w : Ω} {a b : ℝ≥0} {S C : Set ℂ} {y : ℂ}

def package (h : ℝ) (C : Set ℂ) :=
  barrier (h/2) (5*h) C ∧ ∃ z ∈ C, 1+10*h ≤ z.re

def pattern (h : ℝ) := {f | ∃ t : ℝ, 0 ≤ t ∧ withdrawn h f t ∧ present (package h) (T f t)}

lemma shift_barrier (hh : 0 < h) (hy : ‖y‖ ≤ h/10)
    (hc : barrier (2*h/2) (2*(2*h)) C) :
    barrier (h/2) (5*h) ((fun z => y+z) '' C) := by
  refine ⟨hc.1.image _ (by fun_prop),?_⟩
  intro D hd u hu hu' v hv hv'
  have hn : ‖u-y‖ ≤ 2*h/2 := (norm_sub_le _ _).trans (by linarith)
  have hf : 2*(2*h) ≤ ‖v-y‖ := by linarith [norm_le_norm_sub_add v y]
  obtain ⟨_,⟨z,hz,rfl⟩,hz'⟩ := hc.2 _ (hd.image (fun w => w-y) (by fun_prop))
    _ (mem_image_of_mem _ hu) hn _ (mem_image_of_mem _ hv) hf
  exact ⟨z,hz,z-y,hz',add_sub_cancel _ _⟩

lemma seal_strand (hh : 0 < h) (hh' : h ≤ 1/64000) (hy : ‖y‖ ≤ h/10)
    (hs : present (strand h) S)
    (hf : fence (2*h) ((fun z => z-y) '' S)) : present (package h) S := by
  intro F
  obtain ⟨D,hd,hp,⟨u,hu,hu'⟩,v,hv,hv'⟩ := hs F
  obtain ⟨E,he⟩ := pull_finite F (show Function.Injective (fun z => y+z) from add_right_injective y)
  obtain ⟨C,hc,hb⟩ := hf E
  have hsub : (fun z => y+z) '' C ⊆ S \ (F : Set ℂ) := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨?_,fun h' => (hc hz).2 (he z h')⟩
    obtain ⟨w,hw,rfl⟩ := (hc hz).1
    dsimp only; rwa [add_sub_cancel]
  have hbar := shift_barrier hh hy hb
  have hhi : 5*h ≤ ‖v‖ := (show 5*h ≤ v.re by linarith).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hmeet := hbar.2 _ hp u hu (by linarith) v hv hhi
  refine ⟨_,union_subset hd hsub,⟨hp.union' hmeet hbar.1,?_⟩,v,.inl hv,hv'⟩
  intro A hA x hx hx' z hz hz'
  exact (hbar.2 _ hA x hx hx' z hz hz').mono (inter_subset_inter_right _ subset_union_right)

lemma close_pattern (hh : 0 < h) (hh' : h ≤ 1/64000)
    (hf : f ∈ poised h a) (hg : X g 0 = 0)
    (hw : w ∈ framed) (hb : 0 < (b:ℝ))
    (he : ∀ s, 0 ≤ s → X g (b*s) = ((2*h:ℝ):ℂ)*X w s) :
    paste a f g ∈ pattern h := by
  obtain ⟨_,t,ht,hband,hframe,_⟩ := hw
  let y := X f a - anchor h
  have hy : ‖y‖ ≤ h/10 := by rw [show y = X f a - anchor h from rfl,← dist_eq_norm]; exact hf.2.2
  have hx (s : ℝ) (hs : 0 ≤ s) :
      X f a + X g (b*s) - y = ((2*h:ℝ):ℂ)*(-1+X w s) := by
    rw [he _ hs]
    unfold y anchor
    push_cast
    ring
  have hc (s : ℝ) (hs : s ∈ Icc 0 ((b:ℝ)*t)) : (X f a+X g s).re < 1 := by
    obtain ⟨v,hv,he'⟩ := unscale (c := 0) (u := 0) hb
      (show s ∈ Icc (0+(b:ℝ)*0) (0+(b:ℝ)*t) by simpa using hs)
    rw [zero_add] at he'
    have ht' := norm_le_norm_sub_add (X f a+X g s) y
    rw [he',hx v hv.1,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at ht'
    rw [he']
    refine lt_of_le_of_lt ((le_abs_self _).trans (Complex.abs_re_le_norm _)) ?_
    linarith [mul_lt_mul_of_pos_left (hband v hv).2 hh]
  have hb' := mul_nonneg hb.le ht
  refine ⟨(a:ℝ)+b*t,add_nonneg a.2 hb',hf.1.extend hg hb' hc,
    seal_strand hh hh' hy (present_mono _ ?_ hf.2.1) (fence_scale (by positivity) ?_ hframe)⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,⟨hs.1,hs.2.trans (le_add_of_nonneg_right hb')⟩,X_paste_before hs.2 _ _⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨_,⟨(a:ℝ)+b*v,⟨add_nonneg a.2 (mul_nonneg hb.le hv.1), add_le_add_right (mul_le_mul_of_nonneg_left hv.2 hb.le) _⟩,rfl⟩,
    by dsimp only; rw [X_paste_after (mul_nonneg hb.le hv.1) f g hg,hx v hv.1]⟩

theorem pattern_pos (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (L : Lock (P.prod P)) (hh : 0 < h) (hh' : h ≤ 1/64000) :
    0 < (P.prod P).real (pattern h) := by
  obtain ⟨links⟩ := links_exist hB L (by positivity : 0 < h/10)
  obtain ⟨a,ha⟩ := poised_pos hB links hh hh'
  obtain ⟨b,hb,φ,hφ,he⟩ := zoom hB.toIsPreBrownianReal
    (show ((2*h:ℝ):ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (by positivity))
  have hp := framed_pos hB L
  refine (mul_pos ha hp).trans_le (outer_single (paste_preserving hB.toIsPreBrownianReal a)
    _ _ hp.le (Eventually.of_forall (fun f hf =>
      (image_probability hφ (mapsTo_image φ framed)).trans (outer_mono ?_))))
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg hw
  obtain ⟨w,hw,rfl⟩ := hw
  exact close_pattern hh hh' hf hg hw hb (he w)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
