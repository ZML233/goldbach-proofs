import Conjectures.BrownianBuriedPoints.Reunion.Integrate

/-
SPDX-License-Identifier: Apache-2.0

The two starting laws need only be absolutely continuous.
-/

open MeasureTheory ProbabilityTheory
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.ReunionAux

theorem Conjectures.BrownianBuriedPoints.Reunion : (by
  classical
  exact
    let F := ContinuousMap NNReal ℝ
    let Ω := F × F
    let X (f : Ω) (t : ℝ) : ℂ := (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I
    let I := Set.Icc (0:ℝ) 1
    let T (f : Ω) (u : ℝ) := X f '' Set.Icc 0 u
    let K (S : Set ℂ) := S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}
    let D (f : Ω) (u : ℝ) := connectedComponentIn (K (T f u))
    let E : Set Ω := {f | ¬IsTotallyDisconnected (K (T f 1))}
    let L := (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    ∀ P : MeasureTheory.Measure F, MeasureTheory.IsProbabilityMeasure P →
    ProbabilityTheory.IsBrownianReal (fun t (x : F) => x t) P →
    let μ := P.prod P
    let area := (MeasureTheory.volume : MeasureTheory.Measure ℂ)
    let bound (Q : MeasureTheory.Measure ℂ) (B : ℝ) := MeasureTheory.IsProbabilityMeasure Q ∧ 0 < B ∧ Q ≤ ENNReal.ofReal B • area
    let Y (z : ℂ × Ω) (t : ℝ) := z.1 + X z.2 t
    ∀ P₁ P₂ : MeasureTheory.Measure ℂ, (∃ b, bound P₁ b) → (∃ b, bound P₂ b) →
    ∀ᶠ z in MeasureTheory.ae ((P₁.prod μ).prod (P₂.prod μ)),
    ∀ t u : ℝ, 0 < t → 0 < u → let p := Y z.1 t
    Y z.2 u = p → (p ∈ Y z.1 '' Set.Ico 0 t ∨ p ∈ Y z.2 '' Set.Ico 0 u) →
    ∀ β : ℝ, 0 < β → β < 1 - 2 / ((78 + 6*Real.sqrt 73)/48) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ →
    ∃ q ∈ (Y z.1 '' Set.Icc 0 t) ∩ (Y z.2 '' Set.Icc 0 u), s ≤ dist q p ∧ dist q p ≤ s^β
      |> fun statement =>
        let _ : Set ℝ := I
        let _ : Ω → ℝ → ℂ → Set ℂ := D
        let _ : Set Ω := E
        let _ : Measure ℝ := L
        statement) := by
  dsimp only
  rintro P hP hb Q Q' ⟨_,hQ,_,h⟩ ⟨_,hQ',_,h'⟩
  let : IsProbabilityMeasure P := hP
  let : IsProbabilityMeasure Q := hQ
  let : IsProbabilityMeasure Q' := hQ'
  exact reunion_of_packet hb.toIsPreBrownianReal (packet_bound hb)
    ((Measure.absolutelyContinuous_of_le h).trans Measure.smul_absolutelyContinuous)
    ((Measure.absolutelyContinuous_of_le h').trans Measure.smul_absolutelyContinuous)
