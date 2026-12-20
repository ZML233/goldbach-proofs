import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Span

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

def wall (d : Bool) (c : ℝ) (C : Set ℂ) : Prop :=
  IsCompact C ∧ IsPreconnected C ∧ (∀ z ∈ C, |(axis d z).im - c| < 1/100) ∧
    (∃ z ∈ C, (axis d z).re < -(64/100)) ∧ ∃ z ∈ C, 64/100 < (axis d z).re

variable {μ : Measure Ω} {d : Bool} {c : ℝ} {C D : Set ℂ}

lemma axis_square (d : Bool) (z : ℂ) :
    ‖z‖^2 = (axis d z).re^2 + (axis d z).im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  cases d <;> simp [axis,pow_two,add_comm]

lemma axis_close {x y : ℂ} (d : Bool) (h : y ∈ ball x (1/100)) :
    |(axis d y).re - (axis d x).re| < 1/100 ∧
    |(axis d y).im - (axis d x).im| < 1/100 := by
  rw [mem_ball,dist_eq_norm] at h
  have h₁ := (Complex.abs_re_le_norm _).trans_lt h
  have h₂ := (Complex.abs_im_le_norm _).trans_lt h
  cases d
  · exact ⟨h₁,h₂⟩
  simpa [axis] using And.intro h₂ h₁

lemma wall_plan (L : Lock μ) (d : Bool) (hc : |c| = 3/5) :
    Plan μ (present (wall d c)) := by
  let p (u : ℝ) := axis d ((u:ℂ)+(c:ℂ)*Complex.I)
  have hp : Continuous p := (axis_continuous d).comp (by fun_prop)
  have pr (u : ℝ) : (axis d (p u)).re = u := by simp [p,axis_inverse]
  have pi (u : ℝ) : (axis d (p u)).im = c := by simp [p,axis_inverse]
  let K := p '' Icc (-(2/3):ℝ) (2/3)
  have hk : IsPreconnected K := isPreconnected_Icc.image _ hp.continuousOn
  have hsafe : ∀ x ∈ K, ball x (1/100) ⊆ belt := by
    rintro _ ⟨u,⟨hu,hu'⟩,rfl⟩ z hz
    have sq := axis_square d (p u)
    rw [pr,pi,← sq_abs c,hc] at sq
    have hle : ‖p u‖ < 95/100 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu')]
    have hge : 3/5 ≤ ‖p u‖ := by nlinarith [norm_nonneg (p u),sq_nonneg u]
    have h := abs_lt.mp ((abs_norm_sub_norm_le z (p u)).trans_lt
      (by rw [← dist_eq_norm]; exact mem_ball.mp hz : ‖z-p u‖ < 1/100))
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  refine present_change (span_plan L hk
    (mem_image_of_mem p (left_mem_Icc.mpr (by norm_num : -(2/3:ℝ) ≤ 2/3)))
    (mem_image_of_mem p (right_mem_Icc.mpr (by norm_num : -(2/3:ℝ) ≤ 2/3)))
    (by norm_num : (0:ℝ) < 1/100) hsafe) ?_
  rintro C ⟨hk',hc',hs,⟨x,hx,hx'⟩,y,hy,hy'⟩
  refine ⟨hk',hc',?_,⟨x,hx,?_⟩,y,hy,?_⟩
  · intro z hz
    obtain ⟨_,⟨u,_,rfl⟩,hu⟩ := hs z hz
    simpa only [pi] using (axis_close d hu).2
  · have h := (abs_lt.mp (axis_close d hx').1).2
    rw [pr] at h
    linarith
  have h := (abs_lt.mp (axis_close d hy').1).1
  rw [pr] at h
  linarith

lemma wall.hit (h : wall d c C) (hd : IsPreconnected D)
    (hs : ∀ z ∈ D, |(axis d z).re| ≤ 63/100)
    {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D)
    (hl : (axis d x).im < c-1/100) (hr : c+1/100 < (axis d y).im) :
    (C ∩ D).Nonempty := by
  obtain ⟨hk,hp,hn,⟨p,hp',hpl⟩,q,hq,hqr⟩ := h
  have hblock : Blocks (strip d (-(64/100)) (64/100)) x y C :=
    strip_blocks hk hp hp' hq (by push_cast; exact hpl) (by push_cast; exact hqr)
      (fun z hz => by linarith [(abs_lt.mp (hn z hz)).1])
      (fun z hz => by linarith [(abs_lt.mp (hn z hz)).2])
  by_contra hno
  refine hblock (hd.subset_connectedComponentIn hx ?_ hy)
  intro z hz
  refine ⟨?_,fun hz' => hno ⟨z,hz',hz⟩⟩
  obtain ⟨h1,h2⟩ := abs_le.mp (hs z hz)
  unfold strip
  simp only [mem_ofPred_eq]
  push_cast
  constructor <;> linarith

lemma wall.meet {c' : ℝ} (h : wall false c C) (h' : wall true c' D)
    (hc : |c| = 3/5) (hc' : |c'| = 3/5) : (C ∩ D).Nonempty := by
  obtain ⟨_,hd,hs,⟨x,hx,hlo⟩,y,hy,hhi⟩ := h'
  simp [axis] at hs hlo hhi
  refine h.hit hd ?_ hx hy ?_ ?_
  · intro z hz
    change |z.re| ≤ _
    have hl := abs_lt.mp (hs z hz)
    exact abs_le.mpr ⟨by linarith [neg_le_abs c',hl.1],by linarith [le_abs_self c',hl.2]⟩
  · change x.im < _
    linarith [neg_le_abs c]
  change _ < y.im
  linarith [le_abs_self c]

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
