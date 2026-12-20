import Conjectures.BrownianBuriedPoints.FiniteArms.WedgeProof

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Intersection, Splice, Excursions and Avoidance
(Apache-2.0).
-/

open Conjectures.BrownianBuriedPoints.FiniteArmsAux

theorem Conjectures.BrownianBuriedPoints.FiniteArms : (by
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
    let stop (f : Ω) := sInf {t : ℝ | 0 ≤ t ∧ ‖X f t‖ = 1}
    let N (r : ℝ) (n : ℕ) (f : Ω) := arc (T f (stop f)) (Metric.sphere 0 r) (Metric.sphere 0 (1/2)) n
    let A (r : ℝ) (G : Set Ω) := Real.log (-Real.log r) * μ.real G
    let lim (g : ℝ → ℝ) (c : ℝ) := Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds c)
    let ok (c : ℕ → ℝ) := ∀ n : ℕ, 2 ≤ n → 0 < c n ∧ lim (fun r => A r {f | N r n f}) (c n)
    let low (c : ℕ → ℝ) := sInf (c '' Set.Ici 2)
    ∃ c : ℕ → ℝ, ok c
      -- Check the auxiliary definitions shared by the frozen statements.
      |> fun conclusion =>
        let _ : Ω → ℝ → ℂ → Set ℂ := D
        let _ : Set Ω := E
        let _ : MeasureTheory.Measure ℝ := L
        let _ : (ℕ → ℝ) → ℝ := low
        conclusion) := by
  apply qualitative_reduction.mpr
  intro P hP hB
  exact (failure_iff hB).mp (wedge_suffices hB (Cuts.wedge_estimate hB))
