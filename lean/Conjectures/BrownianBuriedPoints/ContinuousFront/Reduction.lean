import Conjectures.BrownianBuriedPoints.ContinuousFront.Offsite
import Conjectures.BrownianBuriedPoints.ContinuousFront.Levels

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community FrozenTargets, Excursions and Intersection (Apache-2.0).
This is a conditional reduction. The three additional hypotheses are explicit.
-/
open Set Topology Filter MeasureTheory
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

def records (f : Ω) (b : ℝ) := {t | ∀ s < t, front f b t < front f b s}
def recordLevels (f : Ω) (b : ℝ) := front f b ''
  {t | 0 < t ∧ (X f t).re = front f b t ∧ t ∈ records f b}

theorem conditional {f : Ω} {b : ℝ}
    (hr : ∀ t, ContinuousWithinAt (disp f b) (Ici t) t)
    (hl : volume (recordLevels f b) = 0)
    (hf : ∀ q : ℚ, 0 < q → finite_exposed f q) :
    ∃ ν : Measure ℝ,
      (∀ t : ℝ, 0 ≤ t → ν (Ioc 0 t) = ENNReal.ofReal (b - front f b t)) ∧
      ν {t | 0 < t ∧ ν {t} = 0 ∧ (X f t).re = front f b t} = 0 ∧
      (0 < ν {t | 0 < t ∧ ν {t} = 0} → ∃ q : ℚ, 0 < q ∧ ¬thin (KSet (T f q))) := by
  let g : StieltjesFunction ℝ := ⟨disp f b,disp_mono f b,hr⟩
  let ν := g.measure
  let A := {t | 0 < t ∧ ν {t} = 0 ∧ (X f t).re = front f b t}
  let N := {t : ℝ | 0 < t ∧ ν {t} = 0}
  have he : ∀ᵐ t ∂ν, t ∈ records f b := by
    filter_upwards [strict_record g] with t ht
    intro s hs
    have hh : b - front f b s < b - front f b t := ht s hs
    linarith
  have hbad : ν (records f b)ᶜ = 0 := ae_iff.mp he
  have ha : ν (A ∩ records f b) = 0 := by
    apply le_zero_iff.mp
    refine (diffuse_le_volume g b (S := A ∩ records f b) (fun _ h => h.1.2.1)).trans ?_
    apply le_of_eq
    refine measure_mono_null ?_ hl
    rintro _ ⟨t,⟨⟨ht,_,hx⟩,ht'⟩,rfl⟩
    refine ⟨t,⟨ht,hx,ht'⟩,?_⟩
    exact (sub_sub_cancel b (front f b t)).symm
  have hA : ν A = 0 := by
    refine measure_mono_null ?_ (measure_union_null ha hbad)
    intro t ht
    by_cases hr' : t ∈ records f b
    · exact .inl ⟨ht,hr'⟩
    exact .inr hr'
  refine ⟨ν,?_,hA,?_⟩
  · intro t _
    rw [show ν = g.measure from rfl,g.measure_Ioc]
    change ENNReal.ofReal (b - front f b t - (b - front f b 0)) = _
    rw [initial f b le_rfl,sub_self,sub_zero]
  intro hpos
  by_contra hn
  push Not at hn
  have ho : ν (N ∩ offsite f b) = 0 :=
    (measure_null_iff_singleton ((countable_offsite b hf hn).mono inter_subset_right)).mpr
      (fun _ h => h.1.2)
  apply hpos.ne'
  refine measure_mono_null ?_ (measure_union_null (measure_union_null hA ho) hbad)
  intro t ht
  by_cases hr' : t ∈ records f b
  · by_cases hx : (X f t).re = front f b t
    · exact .inl (.inl ⟨ht.1,ht.2,hx⟩)
    exact .inl (.inr ⟨ht,ht.1,hx,hr'⟩)
  exact .inr hr'


end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
