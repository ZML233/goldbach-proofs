import Conjectures.BrownianBuriedPoints.FirstMerger.Grid
import Conjectures.BrownianBuriedPoints.FirstMerger.Station

/-
SPDX-License-Identifier: Apache-2.0

At a first merger, a one-sided class remains fixed until contact. In the
opposite direction a successful continuation joins two sets of sampled
times. Each pair contributes to only one mesh interval, so the lower bound
persists as the mesh shrinks.
-/

open Conjectures.BrownianBuriedPoints.FirstMergerAux

theorem Conjectures.BrownianBuriedPoints.FirstMerger : (by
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
    let ev (v w d m r : ℝ) (k : ℕ) : Set Ω := {f | ∃ s t : ℝ,
    s ∈ Set.Icc 0 v ∧ t ∈ Set.Icc 0 v ∧
    (∀ a ∈ ({s,t} : Set ℝ), X f a ∈ K (T f v) ∧ m ≤ (mass f v (D f v (X f a))).toReal ∧
    d ≤ Metric.diam (D f v (X f a)) ∧ (H f 1 a ∩ Metric.closedBall (X f 1) r).Nonempty) ∧
    (∀ x ∈ H f v s, ∀ y ∈ H f v t, d ≤ dist x y) ∧ H f 1 s ≠ H f 1 t ∧
    let cold (a : ℝ) := Disjoint (H f w a) (X f '' Set.Icc w 1)
    (k = 0 ∨ (k = 1 ∧ (cold s ∨ cold t)) ∨ (k = 2 ∧ cold s ∧ cold t))}
    let p (v w d m : ℝ) (k : ℕ) (r : ℝ) := μ.real (ev v w d m r k) / r^2
    let pos (g : ℝ → ℝ) := ∃ c C δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → c ≤ g r ∧ g r ≤ C
    let Λ := L.restrict (Set.Icc (0:ℝ) 2)
    let Rec : Set (Ω × (ℝ × ℝ)) := {z |
    let f := z.1
    let s := z.2.1
    let t := z.2.2
    let times := {u : ℝ | (∃ q : ℚ, u = q) ∧ max s t < u ∧ H f u s = H f u t}
    let a := sInf times
    times.Nonempty ∧ 1 < a ∧ a < 2 ∧ ∃ q : ℚ, max s t < (q:ℝ) ∧ (q:ℝ) < a ∧
    ∃ i ∈ ({s,t} : Set ℝ), X f a ∈ H f q i ∧ Disjoint (H f q i) (X f '' Set.Ico (q:ℝ) a)}
    μ E = 1 → ((0 < (μ.prod (Λ.prod Λ)) Rec) ↔
    ∃ v w : ℚ, 0 < v ∧ v < w ∧ w < 1 ∧ ∃ d m : ℝ, 0 < d ∧ 0 < m ∧ pos (p v w d m 1))) := by
  classical
  dsimp only
  intro P hP hB he
  have : MeasureTheory.IsProbabilityMeasure P := hP
  exact ⟨forward hB he,backward hB he⟩
