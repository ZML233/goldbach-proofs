import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.FinalLeg
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Bands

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

variable {P : Measure F} [IsProbabilityMeasure P] {f g : Ω} {a : ℝ≥0}

def inbound := {f : Ω | ∃ t : ℝ, ∃ u ∈ Icc (0:ℝ) t, bottleneck f 0 u t ∧
    (∀ x ∈ Icc 0 u, ‖X f x‖ ≤ 3/4) ∧ (∀ y ∈ Icc u t, ‖X f y-1‖ < 1) ∧
    containsBand (1/50000) (1/10) ((fun s => X f s - 1) '' Icc 0 t)}

lemma inbound_paste (hf : f ∈ approach a) (hg : X g 0 = 0)
    (hh : g ∈ hits (rim (1/10)) (X f a-1))
    (ht : g ∈ test (X f a-1) (1/10) (containsBand (1/50000) (1/10))) :
    paste a f g ∈ inbound := by
  obtain ⟨u,hu,hcut,hl,hr,hz⟩ := hf
  let b := first (rim (1/10)) (X f a-1) g
  have hb : 0 ≤ (b:ℝ) := b.2
  have hpost (y : ℝ) (hy : y ∈ Icc (a:ℝ) (a+b)) :
      ‖X (paste a f g) y-1‖ ≤ 1/10 := by
    rw [paste_value hg hy.1,add_sub_right_comm]
    exact early hg (hz.trans (by norm_num)) hh (y-a)
      ⟨sub_nonneg.mpr hy.1,by change y-a ≤ (b:ℝ); linarith [hy.2]⟩
  refine ⟨(a:ℝ)+b,u,⟨hu.1,hu.2.trans (le_add_of_nonneg_right hb)⟩,?_,?_,?_,?_⟩
  · intro x hx y hy he
    rw [X_paste_before (hx.2.trans hu.2)] at he
    rcases le_total y (a:ℝ) with h|h
    · rw [X_paste_before h] at he
      exact hcut x hx y ⟨hy.1,h⟩ he
    have hv := hpost y ⟨h,hy.2⟩
    rw [← he,norm_sub_rev] at hv
    have hle := norm_le_norm_sub_add (1:ℂ) (X f x)
    rw [norm_one] at hle
    linarith [hl x hx]
  · intro x hx
    rw [X_paste_before (hx.2.trans hu.2)]
    exact hl x hx
  · intro y hy
    rcases le_total y (a:ℝ) with h|h
    · rw [X_paste_before h]
      exact (hr y ⟨hy.1,h⟩).trans_lt (by norm_num)
    exact (hpost y ⟨h,hy.2⟩).trans_lt (by norm_num)
  apply containsBand.mono ht _ le_rfl le_rfl
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨(a:ℝ)+s,⟨add_nonneg a.2 hs.1,add_le_add_right hs.2 _⟩,?_⟩
  dsimp only
  rw [X_paste_after hs.1 f g hg,add_sub_right_comm]

theorem inbound_pos (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    0 < (P.prod P).real inbound := by
  obtain ⟨a,ha⟩ := approach_pos hB
  have hp : 0 < 1 - miss (P.prod P)^(0+1) := by
    rw [zero_add,pow_one]; exact sub_pos.mpr (miss_lt hB)
  refine (mul_pos ha hp).trans_le (outer_single (paste_preserving hB.toIsPreBrownianReal a)
    _ _ hp.le ?_)
  refine Eventually.of_forall fun f hf => ?_
  have hz : ‖X f a-1‖ < 1/50000 := by obtain ⟨_,_,_,_,_,h⟩ := hf; exact h
  refine (repeat_inside hB (by norm_num) hz 0 (by norm_num : (1:ℝ)/10 =
    5000^(0+1)*(1/50000))).trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,FiniteContactAux.reach hB
    (hz.trans (by norm_num : (1:ℝ)/50000 < 1/10))] with g hg hh ht
  exact inbound_paste hf hg hh ht

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
