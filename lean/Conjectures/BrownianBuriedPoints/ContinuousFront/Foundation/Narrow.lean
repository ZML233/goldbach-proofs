import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.SmallBlock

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

variable {P : Measure F} [IsProbabilityMeasure P]
  {f g : Ω} {a b : ℝ≥0} {s t u r ε : ℝ}

def bottleneck (f : Ω) (a u b : ℝ) :=
  ∀ x ∈ Icc a u, ∀ y ∈ Icc u b, X f x = X f y → x = u ∧ y = u

lemma paste_value (hg : X g 0 = 0) (hs : (a:ℝ) ≤ s) (f : Ω) :
    X (paste a f g) s = X f a + X g (s-a) := by
  have h := X_paste_after (t := a) (sub_nonneg.mpr hs) f g hg
  rwa [add_sub_cancel] at h

def ramped (ε t : ℝ) := {f : Ω | ∃ u ∈ Icc (0:ℝ) t, bottleneck f 0 u t ∧
  (∀ x ∈ Icc 0 u, ‖X f x‖ ≤ 3/4 ∧ (X f x).re + 2*ε ≤ (X f t).re) ∧
  (∀ y ∈ Icc u t, ‖X f y - 1‖ ≤ 3/4)}

lemma first_stage (hf : f ∈ travel (1/2) ε a)
    (hs : s ∈ Icc (0:ℝ) a) :
    ‖X f s‖ ≤ 1/2 + ε ∧ 1/2-ε ≤ (X f a).re ∧ ‖X f a - 1‖ ≤ 1/2 + ε := by
  obtain ⟨c,hc,hz⟩ := hf.2 _ hs
  have h₁ := (neg_le_abs _).trans ((Complex.abs_re_le_norm (X f a - 1/2)).trans hf.1)
  have h₂ := norm_le_norm_sub_add (X f s) ((c:ℂ)*(1/2))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.1,
    show ‖(1/2:ℂ)‖ = 1/2 by norm_num] at h₂
  have h₃ := norm_add_le (X f a - 1/2) (-(1/2:ℂ))
  rw [show X f a - 1/2 + -(1/2:ℂ) = X f a-1 by ring,norm_neg,
    show ‖(1/2:ℂ)‖ = 1/2 by norm_num] at h₃
  have h₄ := hf.1
  rw [Complex.sub_re,show (1/2:ℂ).re = 1/2 by norm_num] at h₁
  exact ⟨by linarith [hc.2],by linarith,by linarith⟩

set_option maxHeartbeats 600000 in
lemma add_block (hf : f ∈ travel (1/2) ε a) (he : ε ≤ 1/100000)
    (hr : 4*ε ≤ r) (hg : X g 0 = 0) (hb : g ∈ smallBlock r b) (hp : 0 < ε) :
    paste a f g ∈ ramped ε (a+b) := by
  obtain ⟨⟨z,hz,hcut,hleft,hright⟩,hs⟩ := hb
  have h0 := first_stage hf (left_mem_Icc.mpr a.2)
  have hz' : (a:ℝ) ≤ a+z := le_add_of_nonneg_right hz.1
  have hrz (y : ℝ) (hy : y ∈ Icc (a+z) ((a:ℝ)+b)) :
      y-a ∈ Icc z (b:ℝ) := by constructor <;> linarith [hy.1,hy.2]
  have hlz (x : ℝ) (hx : x ≤ a+z) (ha : (a:ℝ) ≤ x) :
      x-a ∈ Icc 0 z := by constructor <;> linarith
  refine ⟨a+z,⟨a.2.trans hz',by linarith [hz.2]⟩,?_,?_,?_⟩
  · intro x hx y hy hxy
    have hyy := hrz y hy
    rw [paste_value hg (hz'.trans hy.1)] at hxy
    rcases le_total x (a:ℝ) with ha|ha
    · rw [X_paste_before ha] at hxy
      have hr' := hright _ hyy
      have hx' := (le_abs_self _).trans ((Complex.abs_re_le_norm (X f x)).trans
        (first_stage hf ⟨hx.1,ha⟩).1)
      rw [hxy,Complex.add_re] at hx'
      linarith [h0.2.1]
    rw [paste_value hg ha] at hxy
    obtain ⟨h₁,h₂⟩ := hcut _ (hlz x hx.2 ha) _ hyy (add_left_cancel hxy)
    constructor <;> linarith
  · intro x hx
    have he' := X_paste_after (t := a) (show (0:ℝ) ≤ (b:ℝ) from b.2) f g hg
    rw [he',Complex.add_re]
    rcases le_total x (a:ℝ) with ha|ha
    · rw [X_paste_before ha]
      have hh := (first_stage hf ⟨hx.1,ha⟩).1
      have hx' := (le_abs_self _).trans (Complex.abs_re_le_norm (X f x))
      constructor <;> linarith [h0.2.1,hright b ⟨hz.2,le_rfl⟩]
    rw [paste_value hg ha,Complex.add_re]
    have hh := hlz x hx.2 ha
    constructor
    · exact (norm_add_le _ _).trans (by linarith [hs (x-a) ⟨hh.1,hh.2.trans hz.2⟩, (first_stage hf (right_mem_Icc.mpr a.2)).1])
    linarith [hleft _ hh]
  intro y hy
  have hh := hrz y hy
  rw [paste_value hg (hz'.trans hy.1),add_sub_right_comm]
  have hn := hs (y-a) ⟨hz.1.trans hh.1,hh.2⟩
  exact (norm_add_le _ _).trans (by linarith [h0.2.2])

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
