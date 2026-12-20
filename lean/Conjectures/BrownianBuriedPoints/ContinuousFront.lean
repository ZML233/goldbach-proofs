import Conjectures.BrownianBuriedPoints.ContinuousFront.RecordsNull

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteArms,
FiniteContact, InfiniteArms, FrozenTargets, Intersection, Splice, Excursions
and Avoidance (Apache-2.0).
-/

open Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open MeasureTheory

set_option maxHeartbeats 800000 in
theorem Conjectures.BrownianBuriedPoints.ContinuousFront : (by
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
    let arc (S A B : Set ℂ) (n : ℕ) := ∃ γ : Fin n → ℝ → ℂ,
    (∀ i, ContinuousOn (γ i) I ∧ Set.InjOn (γ i) I ∧ Set.MapsTo (γ i) I S ∧ γ i 0 ∈ A ∧ γ i 1 ∈ B) ∧
    (∀ i j, i ≠ j → Disjoint (γ i '' I) (γ j '' I))
    let reach (S A : Set ℂ) := A ∪ {p : ℂ | ∀ r : ℝ, 0 < r → ∀ n : ℕ, arc S A (Metric.closedBall p r) n}
    let thin (S : Set ℂ) := ∀ A : Set ℂ, A ⊆ S → IsCompact A → IsConnected A → A.Subsingleton
    ∀ b : ℝ, ∀ᶠ f in MeasureTheory.ae μ,
    let V := {p : ℂ | b ≤ p.re}
    let m (t : ℝ) := sInf (Complex.re '' reach (T f t) V)
    ∃ ν : MeasureTheory.Measure ℝ,
    (∀ t : ℝ, 0 ≤ t → ν (Set.Ioc 0 t) = ENNReal.ofReal (b - m t)) ∧
    ν {t | 0 < t ∧ ν {t} = 0 ∧ (X f t).re = m t} = 0 ∧
    (0 < ν {t | 0 < t ∧ ν {t} = 0} → ∃ q : ℚ, 0 < q ∧ ¬thin (K (T f q)))
      |> fun conclusion =>
        let _ : Ω → ℝ → ℂ → Set ℂ := D
        let _ : Set Ω := E
        let _ : Measure ℝ := L
        conclusion) := by
  dsimp only
  intro P hP hB b
  filter_upwards [ae_sound hB b,records_null hB b,ae_finiteBoundary hB] with f hr hl hf
  exact conditional hr.right hl (finite_exposed_all hf)
