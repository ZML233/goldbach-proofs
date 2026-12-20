import Conjectures.BrownianBuriedPoints.ContinuousFront.Inside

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
variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} {h t s : ℝ}
  {f g : Ω} {a b : ℝ≥0}

def withdrawn (h : ℝ) (f : Ω) (t : ℝ) :=
  ∃ u ∈ Icc 0 t, isolated h f u ∧ ∀ v ∈ Icc u t, (X f v).re < 1

lemma withdrawn.extend (hw : withdrawn h f a) (hg : X g 0 = 0)
    (ht : 0 ≤ t) (he : ∀ v ∈ Icc 0 t, (X f a + X g v).re < 1) :
    withdrawn h (paste a f g) (a+t) := by
  obtain ⟨u,hu,⟨v,hv,hc,hl,hr⟩,hs⟩ := hw
  refine ⟨u,⟨hu.1,hu.2.trans (le_add_of_nonneg_right ht)⟩,⟨v,hv,?_,?_,?_⟩,?_⟩
  · intro x hx y hy hxy
    rw [X_paste_before (hx.2.trans (hv.2.trans hu.2)),X_paste_before (hy.2.trans hu.2)] at hxy
    exact hc _ hx _ hy hxy
  · intro x hx
    rw [X_paste_before (hx.2.trans (hv.2.trans hu.2))]
    exact hl x hx
  · intro y hy
    rw [X_paste_before (hy.2.trans hu.2)]
    exact hr y hy
  intro y hy
  rcases le_total y (a:ℝ) with hy'|hy'
  · rw [X_paste_before hy']
    exact hs _ ⟨hy.1,hy'⟩
  rw [paste_value hg hy']
  exact he _ ⟨sub_nonneg.mpr hy',by linarith [hy.2]⟩

def strand (h : ℝ) (C : Set ℂ) :=
  IsPreconnected C ∧ (∃ z ∈ C, ‖z‖ < h/10) ∧ ∃ z ∈ C, 1+10*h ≤ z.re

lemma line_strand (L : Links μ (h/10)) {C : Set ℂ} (hh : 0 < h)
    (hline : L.line 0 (farSpot h) C) : strand h C := by
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := L.ends hline
  rw [mem_ball,dist_zero_right] at hx'
  have he := (re_le_dist (farSpot h) y).trans_lt ((dist_comm _ _).trans_lt (mem_ball.mp hy'))
  rw [farSpot,Complex.ofReal_re] at he
  exact ⟨hline.1,⟨x,hx,hx'⟩,y,hy,by linarith⟩

def returned (h : ℝ) (a : ℝ≥0) :=
  {f | withdrawn h f a ∧ present (strand h) (T f a) ∧ X f a ∈ corridor h}

lemma return_pos (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (L : Links (P.prod P) (h/10)) (hh : 0 < h) (hh' : h ≤ 1/64000) :
    staged (P.prod P) (returned h) := by
  have he : corridor h ⊆ wider h := closedBall_subset_closedBall (le_add_of_nonneg_right hh.le)
  have hplay : canDo (P.prod P) (wider h) (corridor h) (present (L.line 0 (joinSpot h))) :=
    L.play hB (corridor_le hh) hh (by rw [start_inside hh',corridorRadius]; linarith)
      (by rw [end_inside hh',corridorRadius]; linarith)
  refine staged.run hB (turn_pos hB L hh hh') hplay
    (fun _ _ hf => turn_inside hh hh' hf.2.2) ?_
  intro a b f g hf hg ht
  have hw : withdrawn h f a := by
    refine ⟨a,⟨a.2,le_rfl⟩,hf.1,?_⟩
    intro v hv
    rw [le_antisymm hv.2 hv.1]
    exact wider_re hh (he (turn_inside hh hh' hf.2.2))
  refine ⟨hw.extend hg b.2 (fun _ hv => wider_re hh (ht.1 _ hv)),?_,?_⟩
  · intro F
    obtain ⟨C,hc,hc'⟩ := present_mono _ (trace_extension hg a b) ht.2.2 F
    obtain ⟨D,hd,hd'⟩ := present_mono _ (trace_prefix f g a b) hf.2.1 F
    exact ⟨C ∪ D,union_subset hc hd,line_strand L hh (L.link hc' hd')⟩
  rw [NNReal.coe_add,paste_end hg]
  exact ht.2.1

def anchor (h : ℝ) := ((-2*h:ℝ):ℂ)

lemma anchor_norm (hh : 0 < h) : ‖anchor h‖ = 2*h := by
  rw [anchor,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
  ring

def poised (h : ℝ) (a : ℝ≥0) :=
  {f | withdrawn h f a ∧ present (strand h) (T f a) ∧ dist (X f a) (anchor h) ≤ h/10}

lemma poised_pos (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (L : Links (P.prod P) (h/10)) (hh : 0 < h) (hh' : h ≤ 1/64000) :
    staged (P.prod P) (poised h) := by
  have ha : anchor h ∈ corridor h :=
    norm_inside hh hh' (by rw [mem_closedBall,dist_zero_right,anchor_norm hh]; linarith)
  refine staged.move hB (return_pos hB L hh hh') (anchor h) (half_pos (by positivity : 0 < h/5))
    (fun _ _ hf => dist_bounded hf.2.2 ha (corridor_le hh)) ?_
  intro a b f g hf hg ht
  have heq : h/5/2 = h/10 := by ring
  rw [heq] at ht
  refine ⟨hf.1.extend hg b.2 (fun _ hv => wider_re hh (closedBall_subset_closedBall
      (by linarith : corridorRadius h + h/10 ≤ corridorRadius h+h) (travel_in ht hf.2.2 ha hv))),
    present_mono _ (trace_prefix f g a b) hf.2.1,?_⟩
  rw [NNReal.coe_add,paste_end hg]
  exact travel_end ht

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
