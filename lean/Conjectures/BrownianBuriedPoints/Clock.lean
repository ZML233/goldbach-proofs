import Conjectures.BrownianBuriedPoints.Clock.Uniform

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Intersection, Excursions and Avoidance
(Apache-2.0).
-/

open Conjectures.BrownianBuriedPoints.ClockAux

set_option maxHeartbeats 800000 in
theorem Conjectures.BrownianBuriedPoints.Clock : (by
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
    let mass (f : Ω) (t : ℝ) (S : Set ℂ) := L {s | s ∈ Set.Icc 0 t ∧ X f s ∈ S}
    let arc (S A B : Set ℂ) (n : ℕ) := ∃ γ : Fin n → ℝ → ℂ,
    (∀ i, ContinuousOn (γ i) I ∧ Set.InjOn (γ i) I ∧ Set.MapsTo (γ i) I S ∧ γ i 0 ∈ A ∧ γ i 1 ∈ B) ∧
    (∀ i j, i ≠ j → Disjoint (γ i '' I) (γ j '' I))
    let R (S : Set ℂ) (x : ℂ) := {y | x ∈ S ∧ y ∈ S ∧ (x = y ∨ ∀ r : ℝ, 0 < r → ∀ n : ℕ, arc S (Metric.ball x r) (Metric.ball y r) n)}
    let H (f : Ω) (u s : ℝ) := R (T f u) (X f s)
    let dy (n : ℕ) := (1/2:ℝ)^n
    let lb (f : Ω) (C : Set ℂ) (c : ℝ) (M n : ℕ) (x : ℂ) :=
    c * (dy n)^(2*M) ≤ (mass f 1 (C ∩ Metric.ball x (dy n))).toReal
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, 0 < M ∧
    ∀ᶠ f in MeasureTheory.ae μ,
    ∀ x ∈ T f 1, let C := R (T f 1) x
    0 < mass f 1 C → ∃ n : ℕ, ∀ j ≥ n, ∀ y ∈ C, lb f C c M j y
      |> fun conclusion =>
        let _ : Ω → ℝ → ℂ → Set ℂ := D
        let _ : Set Ω := E
        let _ : Ω → ℝ → ℝ → Set ℂ := H
        conclusion) := by
  dsimp only
  intro P hP hB
  exact clock_bound hB
