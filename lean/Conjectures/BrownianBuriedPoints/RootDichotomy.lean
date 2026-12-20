import Conjectures.BrownianBuriedPoints.RootDichotomy.TwoSides

/-
SPDX-License-Identifier: Apache-2.0

An unmarked connected piece with positive outer probability gives a
nontrivial midpoint component by the two-sided construction. The marked
closure theorem then allows a second crossing to force positive occupation.
-/
open Set Filter MeasureTheory ProbabilityTheory
open Conjectures.BrownianBuriedPoints
open ExcursionsBrownianBase FrozenTargets RootAux

theorem Conjectures.BrownianBuriedPoints.RootDichotomy : (by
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
    let big (f : Ω) (t : ℝ) := X f t ∈ K (T f 1) ∧ ¬(D f 1 (X f t)).Subsingleton ∧ 0 < mass f 1 (D f 1 (X f t))
    MeasureTheory.NullMeasurableSet E μ ∧ (μ E = 0 ∨ (μ E = 1 ∧
    (∀ t : ℝ, t ∈ Set.Ioo (0:ℝ) 1 → ∀ᶠ f in MeasureTheory.ae μ, big f t) ∧
    (∀ᶠ f in MeasureTheory.ae μ, ∀ᶠ t in MeasureTheory.ae (L.restrict I), big f t)))) := by
  classical
  dsimp only
  intro P hP hB
  have : IsProbabilityMeasure P := hP
  have hb := hB.toIsPreBrownianReal
  apply reduction hb
  intro he
  have hp := reach_root hB (by rw [he]; exact zero_lt_one)
  let g (f : Ω) := (f, X f (1/2))
  have hg : Measurable g := by unfold g X; fun_prop
  obtain ⟨H,hc,hit,hv⟩ := MarkedClosureAux.marked_version ((P.prod P).map g)
  have m : Marked (P.prod P) := ⟨fun f => H (g f), fun _ => (hc _).isClosed,
    fun U ho => (hit U ho).preimage hg, ae_of_ae_map hg.aemeasurable hv⟩
  exact (witness_iff hb).mp (witness_of_rooted hb m hp)
