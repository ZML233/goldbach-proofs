import Conjectures.BrownianBuriedPoints.ContinuousFront.Stages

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
variable {P : Measure F} [IsProbabilityMeasure P] {h t s u : ℝ} {a b : ℝ≥0} {f g w : Ω}

def isolated (h : ℝ) (f : Ω) (t : ℝ) :=
  ∃ u ∈ Icc 0 t, bottleneck f 0 u t ∧
    (∀ s ∈ Icc 0 u, (X f s).re ≤ 1-90*h) ∧
    (∀ s ∈ Icc u t, dist (X f s) 1 ≤ 500*h)

def entered (h : ℝ) (a : ℝ≥0) :=
  {f | isolated h f a ∧ X f a ∈ closedBall 1 (30*h)}

lemma lower_re {x : ℂ} (hx : dist x 1 ≤ t) : 1-t ≤ x.re := by
  have he := re_le_dist 1 x
  rw [Complex.one_re,dist_comm] at he
  linarith

lemma isolated.extend (hh : 0 < h) (hf : isolated h f a) (hg : X g 0 = 0)
    (hseg : ∀ s ∈ Icc (0:ℝ) b, X f a+X g s ∈ closedBall 1 (40*h)) :
    isolated h (paste a f g) (a+b) := by
  obtain ⟨u,hu,hcut,hl,hr⟩ := hf
  have hpost (s : ℝ) (hs : s ∈ Icc (a:ℝ) (a+b)) :
      dist (X (paste a f g) s) 1 ≤ 40*h := by
    rw [paste_value hg hs.1]
    exact hseg _ ⟨sub_nonneg.mpr hs.1,by linarith [hs.2]⟩
  refine ⟨u,⟨hu.1,hu.2.trans (le_add_of_nonneg_right b.2)⟩,?_,?_,?_⟩
  · intro x hx y hy he
    rw [X_paste_before (hx.2.trans hu.2)] at he
    rcases le_total y (a:ℝ) with h'|h'
    · rw [X_paste_before h'] at he
      exact hcut x hx y ⟨hy.1,h'⟩ he
    have hle := lower_re (hpost y ⟨h',hy.2⟩)
    rw [← he] at hle
    linarith [hl _ hx]
  · intro x hx
    rw [X_paste_before (hx.2.trans hu.2)]
    exact hl _ hx
  intro y hy
  rcases le_total y (a:ℝ) with h'|h'
  · rw [X_paste_before h']
    exact hr y ⟨hy.1,h'⟩
  linarith [hpost y ⟨h',hy.2⟩]

def lead (h : ℝ) := ((1-400*h:ℝ):ℂ)

lemma lead_control (hh : 0 < h) (hh' : h ≤ 1/64000)
    (hf : f ∈ travel (lead h) h a) (hs : s ∈ Icc (0:ℝ) a) :
    (X f s).re ≤ 1-399*h := by
  obtain ⟨d,hd,hd'⟩ := hf.2 _ hs
  have hle := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hd')
  simp only [Complex.sub_re,lead,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hle
  linarith [mul_le_of_le_one_left (by linarith : 0 ≤ 1-400*h) hd.2]

lemma end_control (hf : f ∈ travel (lead h) h a) {z : ℂ} (hh : 0 < h) :
    dist (X f a + ((400*h:ℝ):ℂ)*z) 1 ≤ h + 400*h*‖z-1‖ := by
  rw [dist_eq_norm,show X f a + ((400*h:ℝ):ℂ)*z - 1 =
      (X f a-lead h) + ((400*h:ℝ):ℂ)*(z-1) by unfold lead; push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact add_le_add_left hf.1 _

set_option maxHeartbeats 600000 in
lemma enter (hh : 0 < h) (hh' : h ≤ 1/64000)
    (hf : f ∈ travel (lead h) h a) (hw : w ∈ approach b) (hg : X g 0 = 0)
    {l : ℝ≥0} (hl : 0 < (l:ℝ))
    (he : ∀ s, 0 ≤ s → X g (l*s) = ((400*h:ℝ):ℂ) * X w s) :
    paste a f g ∈ entered h (a + l*b) := by
  obtain ⟨u,hu,hc,hlft,hrgt,hz⟩ := hw
  have h₀ : (a:ℝ) ≤ a+l*u := le_add_of_nonneg_right (mul_nonneg hl.le hu.1)
  have hpath (s : ℝ) (hs : 0 ≤ s) :
      X (paste a f g) (a+l*s) = X f a + ((400*h:ℝ):ℂ)* X w s := by
    rw [X_paste_after (mul_nonneg hl.le hs) f g hg,he s hs]
  have hp (s : ℝ) (hs : s ∈ Icc (a+l*u) ((a:ℝ)+l*b)) :
      dist (X (paste a f g) s) 1 ≤ 321*h := by
    obtain ⟨v,hv,rfl⟩ := unscale hl hs
    rw [hpath v (hu.1.trans hv.1)]
    exact (end_control hf hh).trans (by
      linarith [mul_le_mul_of_nonneg_left (hrgt v hv) hh.le])
  refine ⟨⟨(a:ℝ)+l*u,⟨a.2.trans h₀,add_le_add_right
    (mul_le_mul_of_nonneg_left hu.2 hl.le) _⟩,?_,?_,?_⟩,?_⟩
  · intro x hx y hy hxy
    rcases le_total x (a:ℝ) with hx'|hx'
    · have he' := lower_re (hp y hy)
      rw [← hxy,X_paste_before hx'] at he'
      linarith [lead_control hh hh' hf (show x ∈ Icc (0:ℝ) a from ⟨hx.1,hx'⟩)]
    obtain ⟨v,hv,rfl⟩ := unscale (c := a) (u := 0) hl
      (show x ∈ Icc ((a:ℝ)+l*0) (a+l*u) from ⟨by simpa using hx',hx.2⟩)
    obtain ⟨z,hz',rfl⟩ := unscale hl (show y ∈ Icc (a+l*u) ((a:ℝ)+l*b) from hy)
    rw [hpath v hv.1,hpath z (hu.1.trans hz'.1)] at hxy
    have hk : ((400*h:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    obtain ⟨rfl,rfl⟩ := hc _ hv _ hz' (mul_left_cancel₀ hk (add_left_cancel hxy))
    exact ⟨rfl,rfl⟩
  · intro x hx
    rcases le_total x (a:ℝ) with hx'|hx'
    · rw [X_paste_before hx']
      linarith [lead_control hh hh' hf (show x ∈ Icc (0:ℝ) a from ⟨hx.1,hx'⟩)]
    obtain ⟨v,hv,rfl⟩ := unscale (c := a) (u := 0) hl
      (show x ∈ Icc ((a:ℝ)+l*0) (a+l*u) from ⟨by simpa using hx',hx.2⟩)
    rw [hpath v hv.1,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    have hm := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hlft _ hv))
    linarith [mul_le_mul_of_nonneg_left hm hh.le,
      lead_control hh hh' hf (right_mem_Icc.mpr (show (0:ℝ) ≤ a from a.2))]
  · intro y hy
    linarith [hp y hy]
  erw [mem_closedBall,NNReal.coe_add,NNReal.coe_mul,hpath (b:ℝ) (show 0 ≤ (b:ℝ) from b.2)]
  exact (end_control hf hh).trans (by linarith [mul_lt_mul_of_pos_left hz hh])

lemma entered_pos (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hh : 0 < h) (hh' : h ≤ 1/64000) : staged (P.prod P) (entered h) := by
  have hv : ‖lead h‖ ≤ 2 := by rw [lead,Complex.norm_real,Real.norm_eq_abs,abs_le]; constructor <;> linarith
  obtain ⟨b,hb⟩ := approach_pos hB
  obtain ⟨l,hl,φ,hφ,he⟩ := zoom hB.toIsPreBrownianReal
    (show ((400*h:ℝ):ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (by positivity))
  refine staged.append (b := l*b) hB (travel_staged hB hh hv) hb (fun a f hf =>
    (image_probability hφ (mapsTo_image φ (approach b))).trans (outer_mono ?_))
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg hw
  obtain ⟨w,hw,rfl⟩ := hw
  exact enter hh hh' hf hw hg hl (he w)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
