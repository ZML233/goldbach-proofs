import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.FinalLeg
import Conjectures.BrownianBuriedPoints.DoubleApproach.Ratio

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the scratch reductions for DoubleApproach and RootDichotomy,
using community BrownianBuriedPoints lemmas under Apache-2.0.
-/

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {P : Measure F} [IsProbabilityMeasure P] {f g h : Ω}
  {a b s t v w d m : ℝ} {A B : Set Ω}

def shifted (f g : Ω) (a : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → X f (a+t) = X f a + X g t

def segment (f g : Ω) (a b : ℝ) :=
  ∀ t ∈ Icc 0 b, X f (a+t) = X f a + X g t

def word (t : ℝ) (A B : Set Ω) :=
  {f : Ω | ∃ g ∈ A, (∀ s ∈ Icc 0 t, X f s = X g s) ∧ ∃ h ∈ B, shifted f h t}

lemma word_pos (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (ht : 0 ≤ t) (ha : 0 < (P.prod P).real A) (hb : 0 < (P.prod P).real B) :
    0 < (P.prod P).real (word t A B) := by
  let a : ℝ≥0 := ⟨t,ht⟩
  refine (mul_pos ha hb).trans_le (outer_single (paste_preserving hB a) _ _ hb.le ?_)
  refine Eventually.of_forall fun f hf => outer_mono ?_
  filter_upwards [ae_X_zero hB] with g hg hgb
  exact ⟨f,hf,fun _ hs => X_paste_before (t := a) hs.2 f g,g,hgb,
    fun s hs => by rw [show t = (a:ℝ) from rfl,X_paste_after hs f g hg,X_paste_before le_rfl]⟩

lemma shifted.self (hf : X f 0 = 0) : shifted f f 0 := by
  intro t _
  rw [hf,zero_add,zero_add]

lemma shifted.seg (he : shifted f g a) (b : ℝ) : segment f g a b :=
  fun _ ht => he _ ht.1

lemma shifted.read (he : shifted f g a) (hb : 0 ≤ b) (hg : g ∈ word b A B) :
    (∃ h ∈ A, segment f h a b) ∧ (∃ h ∈ B, shifted f h (a+b)) := by
  obtain ⟨u,hu,hu',w,hw,hw'⟩ := hg
  refine ⟨⟨u,hu,fun t ht => by rw [he _ ht.1,hu' _ ht]⟩,w,hw,?_⟩
  intro t ht
  rw [add_assoc,he _ (add_nonneg hb ht),hw' _ ht,he _ hb,add_assoc]

lemma segment.val (he : segment f g a b) (ht : t ∈ Icc a (a+b)) :
    X f t = X f a + X g (t-a) := by
  simpa only [add_sub_cancel] using he (t-a) ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩

lemma segment.mark (he : segment f g a b) (ha : 0 ≤ a) (hb : a+b ≤ w)
    (hs : activeMark g b d m s) : activeMark f w d m (a+s) := by
  have hh := active_image (f := g) (g := f) (e := Homeomorph.addLeft (X f a))
    ha (c := 1) zero_lt_one (show a+1*b ≤ w by simpa using hb)
    (fun t ht => by rw [one_mul]; exact he t ht) (b := 1) zero_lt_one
    (fun x y => by simp) hs
  simpa only [one_mul] using hh

lemma activeMark.later (hs : activeMark f v d m s) (hvw : v ≤ w) :
    activeMark f w d m s := by
  have h := active_image (f := f) (g := f) (e := Homeomorph.refl ℂ)
    le_rfl zero_lt_one (show 0+1*v ≤ w by simpa using hvw)
    (fun t _ => by simp) zero_lt_one (fun x y => by simp) hs
  simpa only [zero_add,one_mul] using h


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {f g : Ω} {x y z : ℂ} {L R S : Set ℂ} {a b s t u v d : ℝ}

lemma side_of_sep (hl : IsClosed L) (hr : IsClosed R) (hc : S ⊆ L ∪ R)
    (hm : ∀ z ∈ L, z ∈ R → z = x) (hy : y ∉ R) (hz : z ∈ RClass S y) : z ∈ L := by
  by_contra h
  obtain ⟨ε,he,he'⟩ := Metric.isOpen_iff.mp hr.isOpen_compl y hy
  obtain ⟨δ,hd,hd'⟩ := Metric.isOpen_iff.mp hl.isOpen_compl z h
  have hn : y ≠ z := by rintro rfl; exact h ((hc hz.1).resolve_right hy)
  obtain ⟨q,hq,hs,hs₀,hs₁⟩ := avoid_cut {x} (hz.2.2.resolve_left hn _ (lt_min he hd) _)
  have hsub : q '' I_unit ⊆ L ∪ R := hs.trans (sdiff_subset.trans hc)
  have h₀ : q 0 ∈ q '' I_unit := mem_image_of_mem q zero_mem_I_unit
  have h₁ : q 1 ∈ q '' I_unit := mem_image_of_mem q one_mem_I_unit
  obtain ⟨w,hw,hw₁,hw₂⟩ := isPreconnected_closed_iff.mp (isPreconnected_Icc.image q hq)
    _ _ hl hr hsub
    ⟨_,h₀,(hsub h₀).resolve_right (he' (ball_subset_ball (min_le_left _ _) hs₀))⟩
    ⟨_,h₁,(hsub h₁).resolve_left (hd' (ball_subset_ball (min_le_right _ _) hs₁))⟩
  exact (hs hw).2 (by simp [hm w hw₁ hw₂])

lemma bottleneck.sides (h : bottleneck f 0 u v) (hu : u ∈ Icc 0 v) :
    T f v ⊆ T f u ∪ X f '' Icc u v ∧
    ∀ z ∈ T f u, z ∈ X f '' Icc u v → z = X f u := by
  refine ⟨by unfold T; rw [← image_union,Icc_union_Icc_eq_Icc hu.1 hu.2],?_⟩
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact congrArg (X f) (h x hx y hy he.symm).1

lemma left_class (h : bottleneck f 0 u v) (hu : u ∈ Icc 0 v)
    (hs : X f s ∉ X f '' Icc u v) : HClass f v s ⊆ T f u :=
  fun _ hy => side_of_sep (compact_trace _ _).isClosed (isCompact_Icc.image (continuous_X f)).isClosed
    (bottleneck.sides h hu).1 (bottleneck.sides h hu).2 hs hy

lemma right_class (h : bottleneck f 0 u v) (hu : u ∈ Icc 0 v)
    (hs : X f s ∉ T f u) : HClass f v s ⊆ X f '' Icc u v :=
  fun _ hy => side_of_sep (isCompact_Icc.image (continuous_X f)).isClosed
    (compact_trace _ _).isClosed ((bottleneck.sides h hu).1.trans (union_comm _ _).subset)
    (fun w hw hw' => (bottleneck.sides h hu).2 w hw' hw) hs hy

lemma paste_cut (he : segment f g a b)
    (hu : u ∈ Icc 0 b) (h : bottleneck g 0 u b)
    (hl : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc (a+u) v, (X f x).re < (X f y).re)
    (hr : ∀ x ∈ Icc 0 (a+u), ∀ y ∈ Icc (a+b) v, (X f x).re < (X f y).re) :
    bottleneck f 0 (a+u) v := by
  intro x hx y hy hxy
  rcases le_total x a with h'|h'
  · exact False.elim ((hl x ⟨hx.1,h'⟩ y hy).ne (congrArg Complex.re hxy))
  rcases le_total (a+b) y with h''|h''
  · exact False.elim ((hr x hx y ⟨h'',hy.2⟩).ne (congrArg Complex.re hxy))
  have hx' : x ∈ Icc a (a+b) := ⟨h',hx.2.trans (add_le_add_right hu.2 _)⟩
  have hy' : y ∈ Icc a (a+b) := ⟨(le_add_of_nonneg_right hu.1).trans hy.1,h''⟩
  rw [he.val hx',he.val hy'] at hxy
  obtain ⟨h₁,h₂⟩ := h (x-a) ⟨by linarith,by linarith [hx.2]⟩
    (y-a) ⟨by linarith [hy.1],by linarith⟩ (add_left_cancel hxy)
  constructor <;> linarith


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {f g : Ω} {a b c u v s t d m : ℝ} {z : ℂ}

lemma re_lt_of_small {r : ℝ} (h : ‖z‖ ≤ r) : -r ≤ z.re ∧ z.re ≤ r :=
  abs_le.mp ((Complex.abs_re_le_norm z).trans h)

def pitch (f : Ω) (t : ℝ) := (X f t).re

structure ramp (f : Ω) (a b : ℝ) : Prop where
  tip : pitch f (a+b) ∈ Icc (pitch f a+99/100) (pitch f a+101/100)
  body : ∀ t ∈ Icc a (a+b), pitch f t ∈ Icc (pitch f a-3/4) (pitch f a+9/5)
  pass : ∀ v, a+b ≤ v →
    (∀ t ∈ Icc 0 a, pitch f t ≤ pitch f a+1/10) →
    (∀ t ∈ Icc (a+b) v, pitch f a+9/10 ≤ pitch f t) →
    ∃ w ∈ Icc a (a+b), bottleneck f 0 w v ∧
      (∀ t ∈ Icc 0 w, pitch f t ≤ pitch f a+3/4) ∧
      (∀ t ∈ Icc w v, pitch f a+1/5 ≤ pitch f t)

lemma segment.level (he : segment f g a b) (ht : t ∈ Icc a (a+b)) :
    pitch f t = pitch f a + pitch g (t-a) := by
  unfold pitch
  rw [he.val ht,Complex.add_re]

lemma segment.ramp (he : segment f g a b) (hg : g ∈ approach b) :
    ramp f a b := by
  obtain ⟨u,hu,hcut,hl,hr,hz⟩ := hg
  have hu' : a+u ∈ Icc a (a+b) :=
    ⟨le_add_of_nonneg_right hu.1,add_le_add_right hu.2 _⟩
  have h₁ (t) (ht : t ∈ Icc a (a+u)) :
      pitch f t ∈ Icc (pitch f a-3/4) (pitch f a+3/4) := by
    rw [he.level ⟨ht.1,ht.2.trans hu'.2⟩]
    obtain ⟨p,q⟩ := re_lt_of_small (hl (t-a) ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩)
    unfold pitch
    constructor <;> linarith
  have h₂ (t) (ht : t ∈ Icc (a+u) (a+b)) :
      pitch f t ∈ Icc (pitch f a+1/5) (pitch f a+9/5) := by
    rw [he.level ⟨hu'.1.trans ht.1,ht.2⟩]
    have h := re_lt_of_small (hr (t-a) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    rw [Complex.sub_re,Complex.one_re] at h
    unfold pitch
    constructor <;> linarith [h.1,h.2]
  refine ⟨?_,?_,?_⟩
  · have h := re_lt_of_small hz.le
    rw [Complex.sub_re,Complex.one_re] at h
    unfold pitch
    rw [he b ⟨hu.1.trans hu.2,le_rfl⟩,Complex.add_re]
    constructor <;> linarith [h.1,h.2]
  · intro t ht
    rcases le_total t (a+u) with h|h
    · obtain ⟨p,q⟩ := h₁ t ⟨ht.1,h⟩
      exact ⟨p,by linarith⟩
    obtain ⟨p,q⟩ := h₂ t ⟨h,ht.2⟩
    exact ⟨by linarith,q⟩
  intro v _ hi ho
  have hp (t) (ht : t ∈ Icc 0 (a+u)) : pitch f t ≤ pitch f a+3/4 := by
    rcases le_total t a with h|h
    · linarith [hi t ⟨ht.1,h⟩]
    exact (h₁ t ⟨h,ht.2⟩).2
  have hq (t) (ht : t ∈ Icc (a+u) v) : pitch f a+1/5 ≤ pitch f t := by
    rcases le_total t (a+b) with h|h
    · exact (h₂ t ⟨ht.1,h⟩).1
    linarith [ho t ⟨h,ht.2⟩]
  refine ⟨a+u,hu',paste_cut he hu hcut ?_ ?_,hp,hq⟩
  · intro x hx y hy
    change pitch f x < pitch f y
    linarith [hi x hx,hq y hy]
  intro x hx y hy
  change pitch f x < pitch f y
  linarith [hp x hx,ho y hy]


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {f g : Ω} {a b c u v s t d m : ℝ}

def heavy := {f : Ω | ∃ d m : ℝ, 0 < d ∧ 0 < m ∧ ∃ s, activeMark f 1 d m s}

def tiny (a d m : ℝ) := {f : Ω | (∀ s ∈ Icc 0 a, ‖X f s‖ ≤ 1/100) ∧
  ∃ s, activeMark f a d m s}

def occupied (f : Ω) (a b d m : ℝ) :=
  ∀ w, a+b ≤ w → ∃ s ∈ Icc a (a+b), activeMark f w d m s

def horizontal (f : Ω) (a b : ℝ) := (∀ t ∈ Icc a (a+b),
  pitch f t ∈ Icc (pitch f a-1/100) (pitch f a+201/100)) ∧
  pitch f (a+b) ∈ Icc (pitch f a+199/100) (pitch f a+201/100)

lemma tiny_bounds (h : segment f g a b) (hg : g ∈ tiny b d m) (ha : 0 ≤ a) :
    occupied f a b d m ∧ ∀ t ∈ Icc a (a+b),
      pitch f t ∈ Icc (pitch f a-1/100) (pitch f a+1/100) := by
  obtain ⟨hh,s,hs⟩ := hg
  constructor
  · intro w hw
    exact ⟨a+s,⟨le_add_of_nonneg_right hs.1.1,add_le_add_right hs.1.2 _⟩,h.mark ha hw hs⟩
  intro t ht
  rw [h.level ht]
  have h' := re_lt_of_small (hh (t-a) ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩)
  unfold pitch
  constructor <;> linarith [h'.1,h'.2]

lemma horizontal_of_travel (h : segment f g a b) (hg : g ∈ travel 2 (1/100) b) (hb : 0 ≤ b) :
    horizontal f a b := by
  constructor
  · intro t ht
    rw [h.level ht]
    obtain ⟨k,hk,hk'⟩ := hg.2 (t-a) ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
    have h' := re_lt_of_small hk'
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.re_ofNat,zero_mul,sub_zero] at h'
    unfold pitch
    constructor <;> linarith [h'.1,h'.2,hk.1,hk.2]
  have h' := re_lt_of_small hg.1
  rw [Complex.sub_re,Complex.re_ofNat] at h'
  unfold pitch
  rw [h b ⟨hb,le_rfl⟩,Complex.add_re]
  constructor <;> linarith [h'.1,h'.2]

def separated (w v d m : ℝ) := {f : Ω | ∃ s t,
  activeMark f w d m s ∧ activeMark f w d m t ∧ apart f v d s t}

lemma from_cuts {x y p q : ℝ}
    (hs : activeMark f u d m s) (ht : activeMark f u d m t)
    (hx : x ∈ Icc 0 v) (hy : y ∈ Icc 0 v) (h₁ : bottleneck f 0 x v) (h₂ : bottleneck f 0 y v)
    (hl : ∀ t ∈ Icc 0 x, pitch f t ≤ p) (hr : ∀ t ∈ Icc y v, q ≤ pitch f t)
    (hs' : ∀ r ∈ Icc x v, pitch f s < pitch f r)
    (ht' : ∀ r ∈ Icc 0 y, pitch f r < pitch f t) (hd : d ≤ q-p) :
    f ∈ separated u v d m := by
  have hn : X f s ∉ X f '' Icc x v := by
    rintro ⟨r,hr',he⟩
    exact (hs' r hr').ne (congrArg Complex.re he.symm)
  have hn' : X f t ∉ T f y := by
    rintro ⟨r,hr',he⟩
    exact (ht' r hr').ne (congrArg Complex.re he)
  refine ⟨s,t,hs,ht,?_⟩
  intro z hz w hw
  obtain ⟨i,hi,rfl⟩ := left_class h₁ hx hn hz
  obtain ⟨j,hj,rfl⟩ := right_class h₂ hy hn' hw
  rw [dist_comm,dist_eq_norm]
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [Complex.sub_re]
  exact hd.trans (sub_le_sub (hr j hj) (hl i hi))


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {f : Ω} {a b c d m : ℝ}

set_option maxHeartbeats 900000 in
lemma widely_separated {e j k u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : d ≤ 1)
    (he : e = a+b) (hj : j = e+c) (hk : k = j+b) (hu : u = k+a) (hv : v = u+a)
    (h₁ : ∃ s ∈ Icc 0 a, activeMark f u d m s)
    (h₂ : ∃ t ∈ Icc k u, activeMark f u d m t)
    (hi : ∀ t ∈ Icc 0 a, pitch f t ∈ Icc (pitch f 0-1/100) (pitch f 0+1/100))
    (hr : ramp f a b) (hw : horizontal f e c) (hr' : ramp f j b)
    (ho : ∀ t ∈ Icc k u, pitch f t ∈ Icc (pitch f k-1/100) (pitch f k+1/100))
    (ho' : ∀ t ∈ Icc u v, pitch f t ∈ Icc (pitch f u-1/100) (pitch f u+1/100)) :
    f ∈ separated u v d m := by
  have he' := hr.tip
  have hj' := hw.2
  have hk' := hr'.tip
  rw [← he] at he'
  rw [← hj] at hj'
  rw [← hk] at hk'
  have hu' := ho u (right_mem_Icc.mpr (by linarith))
  have hend (t) (ht : t ∈ Icc k v) : pitch f k - 2/100 ≤ pitch f t := by
    rcases le_total t u with h|h
    · linarith only [(ho t ⟨ht.1,h⟩).1]
    linarith only [hu'.1,(ho' t ⟨h,ht.2⟩).1]
  have hstart (t) (ht : t ∈ Icc 0 a) : pitch f t ≤ pitch f a + 1/10 := by
    linarith only [(hi t ht).2,(hi a (right_mem_Icc.mpr ha)).1]
  have hp (t) (ht : t ∈ Icc (a+b) v) : pitch f a+9/10 ≤ pitch f t := by
    rcases le_total t j with h|h
    · have h' := hw.1 t ⟨he.symm ▸ ht.1,hj ▸ h⟩
      linarith only [he'.1,h'.1]
    rcases le_total t k with h'|h'
    · have h'' := hr'.body t ⟨h,hk ▸ h'⟩
      linarith only [he'.1,hj'.1,h''.1]
    linarith only [he'.1,hj'.1,hk'.1,hend t ⟨h',ht.2⟩]
  have hq (t) (ht : t ∈ Icc 0 j) : pitch f t ≤ pitch f j+1/10 := by
    rcases le_total t a with h|h
    · linarith only [hstart t ⟨ht.1,h⟩,he'.1,hj'.1]
    rcases le_total t e with h'|h'
    · have h'' := hr.body t ⟨h,he ▸ h'⟩
      linarith only [h''.2,he'.1,hj'.1]
    have h'' := hw.1 t ⟨h',hj ▸ ht.2⟩
    linarith only [h''.2,hj'.1]
  have hlast (t) (ht : t ∈ Icc (j+b) v) : pitch f j+9/10 ≤ pitch f t := by
    linarith only [hk'.1,hend t ⟨hk.symm ▸ ht.1,ht.2⟩]
  obtain ⟨x,hx,hx',hl,hx''⟩ := hr.pass v (by linarith) hstart hp
  obtain ⟨y,hy,hy',hy'',hr''⟩ := hr'.pass v (by linarith) hq hlast
  obtain ⟨s,hs,hs'⟩ := h₁
  obtain ⟨t,ht,ht'⟩ := h₂
  refine from_cuts hs' ht' ⟨ha.trans hx.1,hx.2.trans (by linarith)⟩
    ⟨le_trans (by linarith) hy.1,hy.2.trans (by linarith)⟩ hx' hy' hl hr'' ?_ ?_ ?_
  · intro r hr₁
    linarith only [hstart s hs,hx'' r hr₁]
  · intro r hr₁
    linarith only [hlast t ⟨hk ▸ ht.1,ht.2.trans (by linarith)⟩,hy'' r hr₁]
  linarith only [hd,he'.1,hj'.1]


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {P : Measure F} [IsProbabilityMeasure P] {f g : Ω}
  {a b c d m v s x y : ℝ}

lemma select_index {ι : Type*} [Countable ι] {μ : Measure Ω}
    {A : Set Ω} (ha : 0 < μ A) (B : ι → Set Ω) (h : ∀ f ∈ A, ∃ i, f ∈ B i) :
    ∃ i, 0 < μ (B i) := by
  by_contra! hn
  apply ha.ne'
  exact measure_mono_null (fun f hf => mem_iUnion.mpr (h f hf))
    (measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (hn n))

lemma activeMark.lower (hs : activeMark f v d m s) (hx : x ≤ d) (hy : y ≤ m) :
    activeMark f v x y s :=
  ⟨hs.1,hs.2.1,hy.trans hs.2.2.1,hx.trans hs.2.2.2⟩

def stock (q : ℕ × ℚ × ℚ) := {f : Ω | (∀ s ∈ I_unit, ‖X f s‖ ≤ q.1) ∧
  0 < q.2.1 ∧ 0 < q.2.2 ∧ ∃ s, activeMark f 1 q.2.1 q.2.2 s}

lemma stock_cover (hf : f ∈ heavy) : ∃ q, f ∈ stock q := by
  obtain ⟨d,m,hd,hm,s,hs⟩ := hf
  obtain ⟨M,hM⟩ := (isCompact_Icc.image (continuous_X f).norm (s := I_unit)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt M
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hd
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hm
  exact ⟨(n,q,p),fun t ht => (hM (mem_image_of_mem _ ht)).trans hn.le,by exact_mod_cast hq,
    by exact_mod_cast hp,s,hs.lower hq'.le hp'.le⟩

lemma tiny_pos (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (h : 0 < (P.prod P) heavy) :
    ∃ a d m : ℝ, 0 < a ∧ 0 < d ∧ d ≤ 1 ∧ 0 < m ∧ 0 < (P.prod P).real (tiny a d m) := by
  obtain ⟨⟨n,q,p⟩,hn⟩ := select_index h stock fun _ => stock_cover
  obtain ⟨_,⟨_,hq,hp,_⟩,_⟩ := sample_pos hn (ae_X_zero hB)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  let ε := 1/(100*((n:ℝ)+1))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨τ,ht,_,φ,hφ,hx⟩ := zoom_timed hB (Complex.ofReal_ne_zero.mpr he.ne')
  let d := min 1 (ε*q)
  refine ⟨τ,d,τ*p,ht,by unfold d; positivity,min_le_left _ _,mul_pos ht hp',?_⟩
  refine (ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)).trans_le (image_probability hφ ?_)
  rintro g ⟨hbound,_,_,s,hs⟩
  constructor
  · intro t hti
    have hle := hbound (t/τ) ⟨div_nonneg hti.1 ht.le,(div_le_one ht).mpr hti.2⟩
    have hf := hx g (t/τ) (div_nonneg hti.1 ht.le)
    rw [mul_div_cancel₀ _ ht.ne'] at hf
    rw [hf,norm_mul,Complex.norm_real,Real.norm_of_nonneg he.le]
    refine (mul_le_mul_of_nonneg_left hle he.le).trans ?_
    change ε*n ≤ 1/100
    unfold ε
    field_simp
    linarith
  let e := Homeomorph.mulLeft₀ (ε:ℂ) (Complex.ofReal_ne_zero.mpr he.ne')
  have hδ : Dilation g (φ g) τ ε e := by
    refine ⟨ht,he,hx g,?_⟩
    intro z w
    change dist ((ε:ℂ)*z) ((ε:ℂ)*w) = _
    rw [dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg he.le,dist_eq_norm]
  have ht' := hδ.heavy hs (show d ≤ ε*(q:ℝ) from min_le_right _ _) le_rfl
  rw [mul_one] at ht'
  exact ⟨_,ht'⟩


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {P : Measure F} [IsProbabilityMeasure P] {f g : Ω}
  {a b c d m v s x y : ℝ}

def pieces (a b c d m : ℝ) := word a (tiny a d m) (word b (approach b)
  (word c (travel 2 (1/100) c) (word b (approach b) (word a (tiny a d m) (tiny a d m)))))

lemma pieces_separated (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : d ≤ 1)
    (hf : X f 0 = 0) (hg : f ∈ pieces a b c d m) :
    f ∈ separated (a+b+c+b+a) (a+b+c+b+a+a) d m := by
  obtain ⟨⟨g,hg,hg'⟩,w,hw,hw'⟩ := (shifted.self hf).read ha hg
  obtain ⟨h₁,hi⟩ := tiny_bounds hg' hg le_rfl
  unfold occupied at h₁
  rw [zero_add] at hw' h₁ hi
  obtain ⟨⟨j,hj,hj'⟩,k,hk,hk'⟩ := hw'.read hb hw
  obtain ⟨⟨l,hl,hl'⟩,n,hn,hn'⟩ := hk'.read hc hk
  obtain ⟨⟨p,hp,hp'⟩,q,hq,hq'⟩ := hn'.read hb hn
  obtain ⟨⟨r,hr,hr'⟩,t,ht,ht'⟩ := hq'.read ha hq
  obtain ⟨h₂,ho⟩ := tiny_bounds hr' hr (by positivity)
  obtain ⟨_,ho'⟩ := tiny_bounds (ht'.seg a) ht (by positivity)
  refine widely_separated ha hb hc hd rfl rfl rfl rfl rfl ?_
    (h₂ _ le_rfl) hi (hj'.ramp hj) (horizontal_of_travel hl' hl hc) (hp'.ramp hp) ho ho'
  exact h₁ _ (by linarith)

lemma exists_spacing (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (h : 0 < (P.prod P) heavy) : ∃ u v d m : ℝ, 0 < u ∧ u < v ∧
      0 < d ∧ 0 < m ∧ 0 < (P.prod P).real (separated u v d m) := by
  have hP := hB.toIsPreBrownianReal
  obtain ⟨a,d,m,ha,hd,hd',hm,hA⟩ := tiny_pos hP h
  obtain ⟨b,hb⟩ := approach_pos hB
  obtain ⟨c,p,hp,hc⟩ := travel_pos hP (by norm_num : (0:ℝ) < 1/100)
  have hC := hp.trans_le (hc 2 (by norm_num))
  have hh : 0 < (P.prod P).real (pieces a b c d m) :=
    word_pos hP ha.le hA (word_pos hP b.2 hb (word_pos hP c.2 hC
      (word_pos hP b.2 hb (word_pos hP ha.le hA hA))))
  refine ⟨a+b+c+b+a,a+b+c+b+a+a,d,m,by positivity,lt_add_of_pos_right _ ha,hd,hm,
    hh.trans_le (outer_mono ?_)⟩
  filter_upwards [ae_X_zero hP] with f hf
  exact pieces_separated ha.le b.2 c.2 hd' hf

lemma separated_shrink {u t : ℝ} (h : f ∈ separated u v d m)
    {e : ℂ ≃ₜ ℂ} (he : Dilation f g c t e) :
    g ∈ separated (c*u) (c*v) (t*d) (c*m) := by
  obtain ⟨s,w,hs,hw,ha⟩ := h
  refine ⟨c*s,c*w,he.heavy hs le_rfl le_rfl,he.heavy hw le_rfl le_rfl,?_⟩
  unfold apart
  rw [he.group hs.1.1,he.group hw.1.1]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [he.geom]
  exact mul_le_mul_of_nonneg_left (ha _ hx _ hy) he.factor.le

lemma early_pair (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (h : 0 < (P.prod P) heavy) : ∃ u d m : ℝ, 0 < u ∧ u < 1 ∧
      0 < d ∧ 0 < m ∧ 0 < (P.prod P).real (separated u 1 d m) := by
  obtain ⟨u,v,d,m,hu,hv,hd,hm,hS⟩ := exists_spacing hB h
  have hv₀ := hu.trans hv
  have hv' := inv_pos.mpr hv₀
  obtain ⟨φ,e,hφ,he⟩ := rescaling hB.toIsPreBrownianReal hv'
  refine ⟨v⁻¹*u,Real.sqrt v⁻¹*d,v⁻¹*m,by positivity,?_,by positivity,by positivity,?_⟩
  · rw [← div_eq_inv_mul]
    exact (div_lt_one hv₀).mpr hv
  refine hS.trans_le (image_probability hφ ?_)
  intro f hf
  simpa only [inv_mul_cancel₀ hv₀.ne'] using separated_shrink hf (he f)


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x y z : ℂ} {r t : ℝ} {f g : Ω} {Q R : Set ℂ → Prop}

def eventuallySeen (z : ℂ) (Q : Set ℂ → Prop) :=
  {g : Ω | ∃ v : ℝ, 0 ≤ v ∧ Q (trace z g v)}

def attainable (μ : Measure Ω) (Q : Set ℂ → Prop) :=
  Monotone Q ∧ ∀ z, 0 < μ.real (eventuallySeen z Q)

lemma outer_join {A E : Set Ω} {G : Ω × Ω → Ω} (hg : MeasurePreserving G (μ.prod μ) μ)
    (ha : 0 < μ A) (hh : ∀ f ∈ A, 0 < μ.real {g | G (f,g) ∈ E}) : 0 < μ.real E := by
  obtain ⟨R,hR,hi,hle,he⟩ := outer_sections hg E
  have hn : ∀ᵐ f ∂μ, 0 ≤ R f := Eventually.of_forall fun f => measureReal_nonneg.trans (hle _)
  rw [← he]
  by_contra! h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (h.antisymm (integral_nonneg_of_ae hn))
  obtain ⟨f,hf,hf'⟩ := sample_pos ha hz
  exact (hh f hf).not_ge (le_trans (hle f) (le_of_eq hf'))

omit [IsProbabilityMeasure μ] in
lemma seen_fixed (hm : Monotone Q) (z : ℂ) (h : 0 < μ.real (eventuallySeen z Q)) :
    ∃ n : ℕ, 0 < μ {f | Q (trace z f n)} := by
  refine select_index (ENNReal.toReal_pos_iff.mp h).1 (fun n : ℕ => {f | Q (trace z f n)}) ?_
  rintro f ⟨t,_,ht⟩
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ⟨n,hm (image_mono (Icc_subset_Icc_right hn.le)) ht⟩

lemma attainable.join (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hq : attainable (P.prod P) Q) (hr : attainable (P.prod P) R) :
    attainable (P.prod P) (fun S => Q S ∧ R S) := by
  refine ⟨fun _ _ h hh => ⟨hq.1 h hh.1,hr.1 h hh.2⟩,fun z => ?_⟩
  obtain ⟨n,hn⟩ := seen_fixed hq.1 z (hq.2 z)
  let a : ℝ≥0 := n
  refine outer_join (paste_preserving hB a) hn ?_
  intro f hf
  refine (hr.2 (z+X f a)).trans_le (outer_mono ?_)
  filter_upwards [ae_X_zero hB] with g hg h
  obtain ⟨v,hv,hr'⟩ := h
  refine ⟨(a:ℝ)+v,add_nonneg a.2 hv,hq.1 ?_ hf,hr.1 (paste_late a z f hg v) hr'⟩
  rintro _ ⟨s,hs,rfl⟩
  have hs' : s ≤ (a:ℝ) := by simpa [a] using hs.2
  exact ⟨s,⟨hs.1,hs'.trans (le_add_of_nonneg_right hv)⟩,by
    dsimp only; rw [X_paste_before hs']⟩

def wallAt (x : ℂ) (r : ℝ) (S : Set ℂ) :=
  shield r ((fun z => z-x) '' S)

lemma attain_wall (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (lock : Lock (P.prod P)) (x : ℂ) (hr : 0 < r) :
    attainable (P.prod P) (wallAt x r) := by
  refine ⟨fun _ _ h => shield_mono (image_mono h),fun z => ?_⟩
  obtain ⟨p,hp,h⟩ := finish_prob hB lock (by positivity : 0 < 4*r) (le_max_right ‖z-x‖ _)
  refine (hp.trans_le (h _ (le_max_left _ _))).trans_le (measureReal_mono ?_)
  rintro g ⟨v,hv,_,σ,hσ,hf⟩
  refine ⟨v,hv,σ,⟨by linarith [hσ.1],by linarith [hσ.2]⟩,fence_mono _ ?_ hf⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨_,mem_image_of_mem _ hu,by dsimp only; abel⟩


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {P : Measure F} [IsProbabilityMeasure P] {x y z o : ℂ} {r D ε t : ℝ} {f g : Ω}

def traverse (x y : ℂ) (r : ℝ) (C : Set ℂ) :=
  IsPreconnected C ∧ (C ∩ ball x r).Nonempty ∧ (C ∩ ball y r).Nonempty

lemma traverse_small (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (lock : Lock (P.prod P)) (ho : ‖o‖ = 3/4) (he : 0 < ε) (he' : ε ≤ 1/16)
    (hx : x ∈ closedBall o (1/16)) (hy : y ∈ closedBall o (1/16)) :
    0 < (P.prod P).real (eventuallySeen o (present (traverse x y ε))) := by
  have hk : IsPreconnected (closedBall o (1/16)) :=
    (convex_closedBall o (1/16)).isPreconnected
  have hu (w : ℂ) (hw : w ∈ closedBall o (1/16)) : ball w ε ⊆ belt := by
    intro v hv
    have h : dist v o < 1/8 :=
      (dist_triangle v w o).trans_lt (by linarith [mem_ball.mp hv,mem_closedBall.mp hw])
    have h₁ := norm_le_norm_add_dist v o
    have h₂ := norm_le_norm_add_dist o v
    rw [dist_comm] at h₂
    exact ⟨by linarith,by linarith⟩
  have hp : Plan (P.prod P) (present (traverse x y ε)) :=
    present_change (span_plan lock hk hx hy he hu) fun _ h => ⟨h.2.1,h.2.2.2⟩
  obtain ⟨p,hp',hc⟩ := perform hB _ hp o ⟨by linarith,by linarith⟩
  refine (hp'.trans_le hc.self_of_nhds).trans_le (measureReal_mono ?_)
  rintro g ⟨_,t,ht,_,h,_⟩
  exact ⟨t,ht,h⟩

def behind (o z : ℂ) (D : ℝ) (x : ℂ) := o+(x-z)/(D:ℂ)
def ahead (o z : ℂ) (D : ℝ) (x : ℂ) := z+(D:ℂ)*(x-o)

lemma expand_ball (hD : 0 < D) :
    MapsTo (ahead o z D) (ball (behind o z D x) (r/D)) (ball x r) := by
  intro w hw
  rw [mem_ball,dist_eq_norm]
  have hi : ahead o z D w - x = (D:ℂ)*(w - behind o z D x) := by
    unfold ahead behind
    rw [mul_sub (D:ℂ) w,mul_sub (D:ℂ) w,mul_add,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hD.ne')]
    ring
  rw [hi,norm_mul,Complex.norm_real,Real.norm_of_nonneg hD.le,mul_comm,← dist_eq_norm]
  exact (lt_div_iff₀ hD).mp (mem_ball.mp hw)

lemma expand_visit (hD : 0 < D) (ht : 0 < t)
    (h : ∀ s : ℝ, 0 ≤ s → X g (t*s) = (D:ℂ)*X f s)
    (hf : f ∈ eventuallySeen o
      (present (traverse (behind o z D x) (behind o z D y) (r/D)))) :
    g ∈ eventuallySeen z (present (traverse x y r)) := by
  obtain ⟨v,hv,hf⟩ := hf
  have hi : Function.Injective (ahead o z D) := fun _ _ he =>
    sub_left_inj.mp (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hD.ne') (add_left_cancel he))
  have hm : MapsTo (ahead o z D) (trace o f v) (trace z g (t*v)) := by
    rintro _ ⟨s,hs,rfl⟩
    refine ⟨t*s,⟨mul_nonneg ht.le hs.1,mul_le_mul_of_nonneg_left hs.2 ht.le⟩,?_⟩
    simp [ahead,h _ hs.1]
  refine ⟨t*v,mul_nonneg ht.le hv,fun F => ?_⟩
  obtain ⟨E,he⟩ := pull_finite F hi
  obtain ⟨C,hc,hp,⟨a,ha,ha'⟩,b,hb,hb'⟩ := hf E
  refine ⟨ahead o z D '' C,?_,hp.image _ (by unfold ahead; fun_prop),
    ⟨_,mem_image_of_mem _ ha,expand_ball hD ha'⟩,_,mem_image_of_mem _ hb,expand_ball hD hb'⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨hm (hc hu).1,fun h₁ => (hc hu).2 (he _ h₁)⟩

lemma attain_traverse (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (lock : Lock (P.prod P)) (x y : ℂ) (hr : 0 < r) :
    attainable (P.prod P) (present (traverse x y r)) := by
  refine ⟨present_mono _,fun z => ?_⟩
  let D := 16*(‖x-z‖+‖y-z‖+r)
  have hD : 0 < D := by unfold D; positivity
  let o : ℂ := 3/4
  have ho : ‖o‖ = 3/4 := by unfold o; norm_num
  have hl (w : ℂ) (hw : ‖w-z‖ ≤ ‖x-z‖+‖y-z‖) : behind o z D w ∈ closedBall o (1/16) := by
    rw [mem_closedBall,behind,dist_self_add_left,norm_div,Complex.norm_real,
      Real.norm_of_nonneg hD.le,div_le_iff₀ hD]
    unfold D
    linarith
  have hh := traverse_small hB lock ho (div_pos hr hD)
    ((div_le_iff₀ hD).mpr (by unfold D; linarith [norm_nonneg (x-z),norm_nonneg (y-z)]))
    (hl x (le_add_of_nonneg_right (norm_nonneg _))) (hl y (le_add_of_nonneg_left (norm_nonneg _)))
  obtain ⟨t,ht,φ,hφ,hx⟩ := zoom hB.toIsPreBrownianReal (Complex.ofReal_ne_zero.mpr hD.ne')
  exact hh.trans_le (image_probability hφ fun f => expand_visit hD ht (hx f))


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {S U V C : Set ℂ} {x y z : ℂ} {D : Finset ℂ} {r δ : ℝ}

def surrounds (x : ℂ) (r : ℝ) (C : Set ℂ) :=
  IsPreconnected C ∧ ∀ Q : Set ℂ, IsPreconnected Q → ∀ a ∈ Q, dist a x ≤ r →
    ∀ b ∈ Q, 10*r ≤ dist b x → (Q ∩ C).Nonempty

lemma surround (hr : 0 < r) (hw : wallAt x r S) : present (surrounds x r) S := by
  obtain ⟨σ,hσ,hf⟩ := hw
  intro D
  obtain ⟨E,he⟩ := pull_finite D (g := fun z : ℂ => z+x) (add_left_injective x)
  obtain ⟨C,hc,hb⟩ := hf E
  refine ⟨(fun z => z+x) '' C,?_,hb.1.image _ (by fun_prop),?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨⟨w,hw',rfl⟩,hn⟩ := hc hz
    exact ⟨by simpa using hw',fun h => hn (he _ h)⟩
  intro Q hQ a ha ha' b hb' hb''
  rw [dist_eq_norm] at ha' hb''
  obtain ⟨_,⟨w,hw',rfl⟩,hmem⟩ := hb.2 _ (hQ.image (fun z => z-x) (by fun_prop))
    _ (mem_image_of_mem _ ha) (by linarith [hσ.1])
    _ (mem_image_of_mem _ hb') (by linarith [hσ.2])
  exact ⟨_,hw',_,hmem,sub_add_cancel _ _⟩

lemma forced_side (hr : 0 < r) (hw : wallAt x r S) (hc : Color S (ball x δ) U V D)
    (hδ : 0 < δ) (hz : z ∈ RClass S x) (hfar : 11*r < dist z x)
    (hp : IsPreconnected C) (hx : (C ∩ ball x r).Nonempty) (hy : (C ∩ ball y r).Nonempty)
    (hxy : 11*r ≤ dist x y) : (C ∩ U).Nonempty := by
  have hne : x ≠ z := by rintro rfl; rw [dist_self] at hfar; linarith
  obtain ⟨B,hB,hb,hb'⟩ := surround hr hw D
  obtain ⟨g,hg,hs,h₀,h₁⟩ := avoid_cut D (hz.2.2.resolve_left hne _ (lt_min hδ hr) _)
  have h₀' := mem_image_of_mem g zero_mem_I_unit
  have h₁' := mem_image_of_mem g one_mem_I_unit
  obtain ⟨w,hw',hw''⟩ := hb' _ (isPreconnected_Icc.image _ hg)
    _ h₀' ((lt_min_iff.mp (mem_ball.mp h₀)).2.le)
    _ h₁' (by linarith [(lt_min_iff.mp (mem_ball.mp h₁)).2,dist_triangle z (g 1) x,
      dist_comm z (g 1)])
  have hsub := hb.subset_left_of_subset_union hc.left hc.right hc.disj (hB.trans hc.cover)
    ⟨w,hw'',hc.avoid hg hs (ball_subset_ball (min_le_left _ _) h₀) hw'⟩
  obtain ⟨a,ha,ha'⟩ := hx
  obtain ⟨b,hb₁,hb₂⟩ := hy
  obtain ⟨t,ht,ht'⟩ := hb' C hp a ha (mem_ball.mp ha').le b hb₁
    (by linarith [dist_triangle x b y,dist_comm x b,mem_ball.mp hb₂])
  exact ⟨t,ht,hsub ht'⟩

def brace (x y : ℂ) (r : ℝ) (S : Set ℂ) :=
  present (traverse x y r) S ∧ wallAt x r S ∧ wallAt y r S

lemma close_brace {p q : ℂ} (hs : RClass S x = RSep S x)
    (hr : 0 < r) (hxy : 11*r ≤ dist x y) (h : brace x y r S)
    (hp : p ∈ RClass S x) (hq : q ∈ RClass S y)
    (hp' : 11*r < dist p x) (hq' : 11*r < dist q y) :
    y ∈ RClass S x := by
  rw [hs]
  refine ⟨hp.1,hq.1,.inr fun δ hδ _ => ?_⟩
  rintro ⟨F,_,hF⟩
  obtain ⟨E,_,U,V,hU,hV⟩ := sides hF y
  obtain ⟨C,hC,hc,hx,hy⟩ := h.1 E
  have hu := forced_side hr h.2.1 hU hδ hp hp' hc hx hy hxy
  obtain ⟨w,hw,hw'⟩ := forced_side hr h.2.2 hV hδ hq hq' hc hy hx ((dist_comm x y) ▸ hxy)
  exact disjoint_left.mp hU.disj
    (hc.subset_left_of_subset_union hU.left hU.right hU.disj (hC.trans hU.cover) hu hw) hw'


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {P : Measure F} [IsProbabilityMeasure P] {f g : Ω}
  {s t u v w d m r : ℝ} {x y : ℂ}

def rendezvous (u d m : ℝ) := {f : Ω | ∃ s t,
  activeMark f u d m s ∧ activeMark f u d m t ∧ apart f 1 d s t ∧
    ∃ w, 1 ≤ w ∧ HClass f w s = HClass f w t}

lemma attain_brace (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (lock : Lock (P.prod P)) (x y : ℂ) (hr : 0 < r) :
    attainable (P.prod P) (brace x y r) :=
  attainable.join hB.toIsPreBrownianReal (attain_traverse hB lock x y hr)
    (attainable.join hB.toIsPreBrownianReal (attain_wall hB lock x hr) (attain_wall hB lock y hr))

lemma meet_after (hu : u ≤ 1) (hw : 1 ≤ w) (hd : 0 < d)
    (hs : activeMark f u d m s) (ht : activeMark f u d m t) (ha : apart f 1 d s t)
    (h : brace (X f s) (X f t) (d/30) (T f w)) :
    f ∈ rendezvous u d m := by
  have hd' : 2*(11*(d/30)) < d := by linarith
  have hu' := hu.trans hw
  obtain ⟨p,hp,hp'⟩ := hs.distant hu' hd' (X f s)
  obtain ⟨q,hq,hq'⟩ := ht.distant hu' hd' (X f t)
  have hxy := ha _ (point_class (Icc_subset_Icc_right hu hs.1))
    _ (point_class (Icc_subset_Icc_right hu ht.1))
  have hw' := zero_le_one.trans hw
  have hk := SpliceAux.K_mono (sub_trace (f := f) hu')
  refine ⟨s,t,hs,ht,ha,w,hw,k_rule hw' (hk hs.2.1) (hk ht.2.1) ?_⟩
  exact close_brace (RClass_eq_RSep (continuous_X f) hw' _)
    (by positivity) (by linarith) h hp hq hp' hq'

lemma paste_mark (hu : u ≤ 1) (h : activeMark f u d m s) (g : Ω) :
    activeMark (paste 1 f g) u d m s := by
  have hs := active_image (f := f) (g := paste 1 f g) (e := Homeomorph.refl ℂ)
    le_rfl zero_lt_one (show 0+1*u ≤ u by simp)
    (fun t ht => by
      rw [one_mul,zero_add,X_paste_before (t := (1:ℝ≥0)) (by simpa using ht.2.trans hu)]
      rfl) zero_lt_one (fun x y => by simp) h
  simpa only [one_mul,zero_add] using hs

lemma at_one (hs : s ≤ 1) (f g : Ω) : X (paste 1 f g) s = X f s :=
  X_paste_before (t := (1:ℝ≥0)) (by simpa using hs) f g

lemma pasted_meeting (hu : u ≤ 1) (hd : 0 < d)
    (hs : activeMark f u d m s) (ht : activeMark f u d m t) (ha : apart f 1 d s t)
    (hg : X g 0 = 0) (h : g ∈ eventuallySeen (X f 1) (brace (X f s) (X f t) (d/30)))
    (hm : Monotone (brace (X f s) (X f t) (d/30))) :
    paste 1 f g ∈ rendezvous u d m := by
  obtain ⟨v,hv,hv'⟩ := h
  have he : T (paste 1 f g) 1 = T f 1 := image_congr fun _ h₁ => at_one h₁.2 _ _
  have h₁ := at_one (hs.1.2.trans hu) f g
  have h₂ := at_one (ht.1.2.trans hu) f g
  refine meet_after hu (le_add_of_nonneg_right hv) hd (paste_mark hu hs g) (paste_mark hu ht g) ?_ ?_
  · unfold apart HClass
    rw [he,h₁,h₂]
    exact ha
  rw [h₁,h₂]
  refine hm ?_ hv'
  simpa only [NNReal.coe_one,zero_add,trace,T] using paste_late 1 0 f hg v

lemma meeting_positive (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (lock : Lock (P.prod P)) (hu : u ≤ 1) (hd : 0 < d)
    (h : 0 < (P.prod P).real (separated u 1 d m)) :
    0 < (P.prod P).real (rendezvous u d m) := by
  refine outer_join (paste_preserving hB.toIsPreBrownianReal 1)
    (ENNReal.toReal_pos_iff.mp h).1 ?_
  rintro f ⟨s,t,hs,ht,ha⟩
  have hh := attain_brace hB lock (X f s) (X f t) (show 0 < d/30 by positivity)
  refine (hh.2 (X f 1)).trans_le (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg h'
  exact pasted_meeting hu hd hs ht ha hg h' hh.1


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation

variable {P : Measure F} [IsProbabilityMeasure P] {f : Ω}
  {s t u v w a b d m : ℝ}

lemma apart.different (hu : u ≤ 1) (hd : 0 < d)
    (hs : activeMark f u d m s) (h : apart f 1 d s t) :
    HClass f 1 s ≠ HClass f 1 t := by
  intro he
  have hx := point_class (f := f) (Icc_subset_Icc_right hu hs.1)
  exact hd.not_ge ((h _ hx _ (he ▸ hx)).trans_eq (dist_self _))

lemma choose_window (hu : 0 < u) (hu' : u < 1) (ha : 1 ≤ a) :
    ∃ v : ℚ, 0 < v ∧ v < 1 ∧ u ≤ a*v ∧ (a+(1-u))*v ≤ 1 := by
  have ha' := zero_lt_one.trans_le ha
  have hb : 0 < a+(1-u) := by linarith
  have hh : u/a < 1/(a+(1-u)) := by
    rw [div_lt_div_iff₀ ha' hb]
    nlinarith [mul_pos (sub_pos.mpr hu') (sub_pos.mpr (hu'.trans_le ha))]
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn hh
  have hv₁ := (div_pos hu ha').trans hv
  have hv₂ := hv'.trans_le ((div_le_one hb).mpr (by linarith))
  refine ⟨v,by exact_mod_cast hv₁,by exact_mod_cast hv₂,?_,?_⟩
  · rw [mul_comm]; exact ((div_lt_iff₀ ha').mp hv).le
  rw [mul_comm]; exact ((lt_div_iff₀ hb).mp hv').le

def intervalEvent (u d m : ℝ) (i : ℕ × ℚ) := {f : Ω |
  let a := tick 1 (1-u) i.1
  0 < i.2 ∧ i.2 < 1 ∧ (a+(1-u))*i.2 ≤ 1 ∧
  f ∈ episode a (a+(1-u)) i.2 d m}

lemma covered_event (hu : 0 < u) (hu' : u < 1) (hd : 0 < d)
    (h : f ∈ rendezvous u d m) : ∃ i, f ∈ intervalEvent u d m i := by
  obtain ⟨s,t,hs,ht,ha,b,hb,he⟩ := h
  have h₁ := ha.different hu'.le hd hs
  have hp := sub_pos.mpr hu'
  obtain ⟨i,hi,hne,he'⟩ := changes (fun x => HClass f x s ≠ HClass f x t)
    h₁ (not_not.mpr he) hb hp
  let a := tick 1 (1-u) i
  have htick : 1 ≤ a := tick_ge hp _ _
  obtain ⟨v,hv,hv',hvi,hvo⟩ := choose_window hu hu' htick
  refine ⟨(i,v),hv,hv',hvo,s,t,?_,hne,?_⟩
  · intro w hw
    have hv₀ : 0 < (v:ℝ) := by exact_mod_cast hv
    have hw₁ := hvi.trans (mul_le_mul_of_nonneg_right hw.1 hv₀.le)
    have hw₂ := (mul_le_mul_of_nonneg_right hw.2 hv₀.le).trans hvo
    refine ⟨hs.later hw₁,ht.later hw₁,?_⟩
    intro x hx y hy
    exact ha _ (related_mono hx (sub_trace hw₂)) _ (related_mono hy (sub_trace hw₂))
  have hm : 1 ≤ min (a+(1-u)) b := le_min (htick.trans (le_add_of_nonneg_right hp.le)) hb
  have hk := SpliceAux.K_mono (sub_trace (f := f) (hu'.le.trans hm))
  exact class_eq_later (zero_le_one.trans hm) (min_le_left _ _)
    (hk hs.2.1) (hk ht.2.1) (not_not.mp he')

def conclusion (μ : Measure Ω) := ∃ v : ℚ, 0 < v ∧ v < 1 ∧
  ∃ d m : ℝ, 0 < d ∧ 0 < m ∧ positiveRatio (pFun μ v 1 d m 0)

theorem of_heavy (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : 0 < (P.prod P) sourceEvent) (h : 0 < (P.prod P) heavy) :
    conclusion (P.prod P) := by
  obtain ⟨lock⟩ := lock_exists hB (he.trans_le (measure_mono (fun _ h h' =>
    h (disconnected_of_bounded h'))))
  obtain ⟨B,p,hs⟩ := get_supply hB he
  obtain ⟨u,d,m,hu,hu',hd,hm,hS⟩ := early_pair hB h
  have hh := meeting_positive hB lock hu'.le hd hS
  obtain ⟨⟨i,v⟩,hi⟩ := select_index (ENNReal.toReal_pos_iff.mp hh).1 (intervalEvent u d m)
    (fun _ => covered_event hu hu' hd)
  let a := tick 1 (1-u) i
  obtain ⟨_,⟨hv,hv',hb,_⟩,_⟩ := sample_pos hi (ae_X_zero hB.toIsPreBrownianReal)
  change 0 < v at hv
  change v < 1 at hv'
  change (a+(1-u))*(v:ℝ) ≤ 1 at hb
  have he' : 0 < (P.prod P) (episode a (a+(1-u)) v d m) :=
    hi.trans_le (measure_mono (fun _ h' => h'.2.2.2))
  refine ⟨v,hv,hv',from_episode hB hs (tick_ge (sub_pos.mpr hu') 1 i)
    (le_add_of_nonneg_right (sub_nonneg.mpr hu'.le)) (by exact_mod_cast hv)
    (by exact_mod_cast hv'.le) (hb.trans (by norm_num)) hd hm
    (ENNReal.toReal_pos he'.ne' (measure_ne_top _ _))⟩


end
end Conjectures.BrownianBuriedPoints.DoubleApproachAux
end
