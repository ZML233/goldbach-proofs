import Conjectures.BrownianBuriedPoints.ContinuousFront.Porous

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
variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} {a t s : ℝ}
  {d r : ℝ} {x y z : ℂ} {f g : Ω} {U W : Set ℂ} {Q Q' R : Set ℂ → Prop} {b c : ℝ≥0}

lemma travel_in (hf : f ∈ travel (y-x) d t) (hx : x ∈ closedBall z r)
    (hy : y ∈ closedBall z r) (hs : s ∈ Icc 0 t) :
    x + X f s ∈ closedBall z (r+d) := by
  obtain ⟨w,hw,hg⟩ := hf.2 s hs
  have hw' : (1-w) • x + w • y ∈ closedBall z r :=
    convex_closedBall z r hx hy (sub_nonneg.mpr hw.2) hw.1 (sub_add_cancel _ _)
  have hm : x + (w:ℂ) * (y-x) ∈ closedBall z r := by
    rw [show x + (w:ℂ) * (y-x) = (1-w) • x + w • y by
      simp only [Complex.real_smul]; push_cast; ring]
    exact hw'
  have hle := dist_triangle (x + X f s) (x + (w:ℂ)*(y-x)) z
  rw [dist_add_left,dist_eq_norm (X f s)] at hle
  exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hm])

lemma travel_end (hf : f ∈ travel (y-x) d t) : dist (x+X f t) y ≤ d := by
  rw [dist_eq_norm,show x + X f t - y = X f t - (y-x) by abel]
  exact hf.1

def within (U W : Set ℂ) (Q : Set ℂ → Prop) (x : ℂ) (b : ℝ≥0) :=
  {f | (∀ s ∈ Icc (0:ℝ) b, x+X f s ∈ U) ∧ x+X f b ∈ W ∧ Q (trace x f b)}

def canDo (μ : Measure Ω) (U W : Set ℂ) (Q : Set ℂ → Prop) :=
  ∃ b : ℝ≥0, ∃ p : ℝ, 0 < p ∧ ∀ x ∈ W, p ≤ μ.real (within U W Q x b)

lemma prefix_control (hg : X g 0 = 0) (hf : ∀ t ∈ Icc (0:ℝ) b, x+X f t ∈ U)
    (hh : ∀ t ∈ Icc (0:ℝ) c, x+X f b+X g t ∈ U) :
    ∀ t ∈ Icc (0:ℝ) (b+c), x+X (paste b f g) t ∈ U := by
  intro t ht
  rcases le_total t (b:ℝ) with h|h
  · rw [X_paste_before h]
    exact hf _ ⟨ht.1,h⟩
  rw [paste_value hg h,← add_assoc]
  exact hh _ ⟨sub_nonneg.mpr h,by linarith [ht.2]⟩

lemma canDo.combine (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (h : canDo (P.prod P) U W Q) (h' : canDo (P.prod P) U W Q')
    (hq : Monotone Q) (hq' : Monotone Q') (hjoin : ∀ S, Q S → Q' S → R S) :
    canDo (P.prod P) U W R := by
  obtain ⟨b,p,hp,hb⟩ := h
  obtain ⟨c,q,hq₀,hc⟩ := h'
  refine ⟨b+c,p*q,mul_pos hp hq₀,fun x hx =>
    (mul_le_mul_of_nonneg_right (hb x hx) hq₀.le).trans
      (outer_single (paste_preserving hB.toIsPreBrownianReal b) _ _ hq₀.le ?_)⟩
  refine Eventually.of_forall fun f hf => (hc _ hf.2.1).trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg hh
  refine ⟨prefix_control hg hf.1 hh.1,?_,hjoin _
    (hq (prefix_trace (le_add_of_nonneg_right c.2)) hf.2.2)
    (hq' (suffix_trace hg) hh.2.2)⟩
  erw [NNReal.coe_add,X_paste_after c.2 f g hg,← add_assoc]
  exact hh.2.1

lemma zoom_trace (hd : 0 < (b:ℝ)) (he : ∀ s, 0 ≤ s → X g (b*s) = y * X f s) :
    trace x g b = (fun z => x + y*z) '' T f 1 := by
  ext z
  constructor
  · rintro ⟨s,hs,rfl⟩
    have h := he (s/b) (div_nonneg hs.1 hd.le)
    rw [mul_div_cancel₀ _ hd.ne'] at h
    exact ⟨_,⟨s/b,⟨div_nonneg hs.1 hd.le,(div_le_one hd).mpr hs.2⟩,rfl⟩,congrArg _ h.symm⟩
  rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
  exact ⟨b*s,⟨mul_nonneg hd.le hs.1,mul_le_of_le_one_right hd.le hs.2⟩,congrArg _ (he s hs.1)⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
