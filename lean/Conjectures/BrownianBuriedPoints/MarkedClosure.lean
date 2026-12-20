import Conjectures.BrownianBuriedPoints.MarkedClosure.Envelope

-- SPDX-License-Identifier: Apache-2.0

open Conjectures.BrownianBuriedPoints.MarkedClosureAux

theorem Conjectures.BrownianBuriedPoints.MarkedClosure : (by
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
    let hit (Y : Set ℂ) (U : Set ℂ) := (Y ∩ U).Nonempty
    ∀ ν : MeasureTheory.Measure (Ω × ℂ), ν.map Prod.fst = μ →
    MeasureTheory.IsProbabilityMeasure ν →
    (∀ᶠ z in MeasureTheory.ae ν, z.2 ∈ K (T z.1 1)) →
    ∃ H : Ω × ℂ → Set ℂ, (∀ z, IsCompact (H z)) ∧
    (∀ U : Set ℂ, IsOpen U → MeasurableSet {z | hit (H z) U}) ∧
    (∀ᶠ z in MeasureTheory.ae ν, H z = closure (D z.1 1 z.2))
      -- Check the types of the otherwise unused shared definitions.
      |> fun conclusion =>
        let _ : Set ℝ := I
        let _ : Set Ω := E
        let _ : MeasureTheory.Measure ℝ := L
        conclusion) := by
  classical
  dsimp only
  intro P hP _ ν _ hν _
  exact marked_version ν
