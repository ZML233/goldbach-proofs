import Conjectures.BrownianBuriedPoints.ContinuousFront.Advance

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
variable {f g : Ω} {a b t u v s y h r d : ℝ}

def emptyDisk (f : Ω) (a h r : ℝ) :=
  ∀ w ∈ T f a, 1000*h*r < dist w (X f a - r)

def aligned (f g : Ω) (a r d t : ℝ) :=
  ∀ s ∈ Icc (0:ℝ) t, X f (a+d*s) = embed (X f a) r (X g s)

lemma isolated_edge (hiso : isolated h g u) (hh : 0 < h)
    (ha : 0 ≤ a) (hb : (X f a).re < b) (hr : 0 < r) (hd : 0 < d)
    (he : emptyDisk f a h r) (hm : aligned f g a r d u)
    (hs : s ∈ Icc 0 u) (hs' : 1 < (X g s).re) :
    X f (a+d*s) ∉ reach (T f (a+d*s)) (bank b) := by
  obtain ⟨v,hv,hcut,hpre,hpost⟩ := hiso
  have hv' : v < s := lt_of_not_ge fun h' =>
    hs'.not_ge ((hpre _ ⟨hs.1,h'⟩).trans (by linarith))
  have hv₀ : a ≤ a+d*v := le_add_of_nonneg_right (mul_nonneg hd.le hv.1)
  have haway (w : ℝ) (hw : w ∈ Icc v s) :
      X f (a+d*w) ∉ T f a ∧ X f (a+d*w) ∉ bank b := by
    have hw' : w ∈ Icc v u := ⟨hw.1,hw.2.trans hs.2⟩
    have h₀ := hpost w hw'
    rw [hm _ ⟨hv.1.trans hw.1,hw'.2⟩]
    constructor
    · intro h
      have h' := he _ h
      rw [embed_dist _ _ hr] at h'
      linarith [mul_le_mul_of_nonneg_left h₀ hr.le,mul_pos hh hr]
    change ¬ b ≤ (embed (X f a) r (X g w)).re
    rw [embed_re]
    have hww := lower_re h₀
    have hh' : 500*h < 1 := by
      have hball := he (X f a) ⟨a,⟨ha,le_rfl⟩,rfl⟩
      rw [dist_eq_norm,sub_sub_cancel,Complex.norm_real,Real.norm_of_nonneg hr.le] at hball
      exact lt_of_mul_lt_mul_right (by linarith) hr.le
    linarith [mul_pos hr (show 0 < (X g w).re by linarith)]
  have hcross (w : ℝ) (hw : w ∈ Icc v s) (hw' : X f (a+d*w) ∈ T f (a+d*v)) : w = v := by
    obtain ⟨x,hx,hx'⟩ := hw'
    have hax : a < x := lt_of_not_ge fun h' => (haway w hw).1 ⟨x,⟨hx.1,h'⟩,hx'⟩
    obtain ⟨z,hz,rfl⟩ := unscale (c := a) (u := 0) hd
      (show x ∈ Icc (a+d*0) (a+d*v) from ⟨by simpa using hax.le,hx.2⟩)
    rw [hm _ ⟨hz.1,hz.2.trans hv.2⟩,hm _ ⟨hv.1.trans hw.1,hw.2.trans hs.2⟩] at hx'
    exact (hcut z hz w ⟨hw.1,hw.2.trans hs.2⟩ (embed_inj _ hr hx')).2
  refine cut_excludes (x := X f (a+d*v)) (q := a+d*v)
    (add_le_add_right (mul_le_mul_of_nonneg_left hv'.le hd.le) _)
    (fun h' => hv'.ne (hcross s ⟨hv'.le,le_rfl⟩ h').symm) ?_ ?_
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := unscale hd hx
    exact (haway _ hw).2
  intro x hx hx'
  obtain ⟨w,hw,rfl⟩ := unscale hd hx
  rw [hcross w hw hx']

def passed (f : Ω) (b : ℝ) := {y | ∃ t, passage f b y t}

lemma skipped (hh : 0 < h) (ha : 0 ≤ a) (hb : (X f a).re < b)
    (hx : (X f a).re = front f b a) (hw : X f a ∈ reach (T f a) (bank b))
    (hr : 0 < r) (hd : 0 < d) (he : emptyDisk f a h r)
    (ht : 0 ≤ t) (hm : aligned f g a r d t)
    (hi : withdrawn h g t) (hp : present (package h) (T g t)) :
    Disjoint (Ioo ((X f a).re - r*(1+10*h)) ((X f a).re - r)) (passed f b) := by
  have hat : a ≤ a+d*t := le_add_of_nonneg_right (mul_nonneg hd.le ht)
  have hle : front f b (a+d*t) ≤ (X f a).re-r*(1+10*h) := by
    refine advance (ha.trans hat) (increasing (image_mono (Icc_subset_Icc_right hat)) hw)
      hb hh hr hp ?_
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨a+d*s,⟨add_nonneg ha (mul_nonneg hd.le hs.1), add_le_add_right (mul_le_mul_of_nonneg_left hs.2 hd.le) _⟩,hm s hs⟩
  apply disjoint_left.mpr
  rintro y ⟨hy,hy'⟩ ⟨v,hv⟩
  have hva : a < v := lt_of_not_ge fun h' =>
    (show y < front f b a by linarith).not_ge ((decreasing f b h').trans_eq hv.value)
  have hvt : v ≤ a+d*t := le_of_not_gt fun h' =>
    hy.not_ge ((hv.2.2.1 _ h').le.trans hle)
  obtain ⟨s,hs,rfl⟩ := unscale (c := a) (u := 0) hd
    (show v ∈ Icc (a+d*0) (a+d*t) from ⟨by simpa using hva.le,hvt⟩)
  have hsr : 1 < (X g s).re := by
    have hh' := hv.2.1
    rw [hm s hs,embed_re] at hh'
    exact lt_of_mul_lt_mul_left (by linarith) hr.le
  obtain ⟨u,hu,hi',hafter⟩ := hi
  have hsu : s ≤ u := le_of_not_gt (fun h' => hsr.not_ge (hafter _ ⟨h'.le,hs.2⟩).le)
  exact isolated_edge hi' hh ha hb hr hd he (fun _ hs' => hm _ (Icc_subset_Icc_right hu.2 hs'))
    ⟨hs.1,hsu⟩ hsr hv.reached

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
