import Conjectures.BrownianBuriedPoints.DoubleApproach.Coverage
import Conjectures.BrownianBuriedPoints.DoubleApproach.Windows

/-
SPDX-License-Identifier: Apache-2.0
An occupied nontrivial midpoint component gives the positive starting
mass for a pair of early marks. The first joining time then selects the
window used in the two-sided probability estimate.
-/
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal
open Conjectures.BrownianBuriedPoints
open ExcursionsBrownianBase FrozenTargets DoubleApproachAux ApproachRootAux

namespace Conjectures.BrownianBuriedPoints.DoubleApproachAux

lemma heavy_of_big {f : Ω} (h : big f (1/2)) : f ∈ heavy := by
  let C := DComp f 1 (X f (1/2))
  have hb : Bornology.IsBounded C := (isCompact_Icc.image (continuous_X f)).isBounded.subset
    ((connectedComponentIn_subset _ _).trans sdiff_subset)
  have hf : occMass f 1 C ≠ ∞ :=
    ((measure_mono (show {s | s ∈ Icc (0:ℝ) 1 ∧ X f s ∈ C} ⊆ Icc 0 1 from
      fun _ hs => hs.1)).trans_lt isCompact_Icc.measure_lt_top).ne
  exact ⟨diam C,(occMass f 1 C).toReal,diam_pos (Set.not_subsingleton_iff.mp h.2.1) hb,
    ENNReal.toReal_pos h.2.2.ne' hf,1/2,by norm_num,h.1,le_rfl,le_rfl⟩

end Conjectures.BrownianBuriedPoints.DoubleApproachAux

theorem Conjectures.BrownianBuriedPoints.DoubleApproach : (by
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
    μ E = 1 → ∃ v : ℚ, 0 < v ∧ v < 1 ∧ ∃ d m : ℝ, 0 < d ∧ 0 < m ∧ pos (p v 1 d m 0)) := by
  classical
  dsimp only
  intro P hP hB he
  have : IsProbabilityMeasure P := hP
  have hb := hB.toIsPreBrownianReal
  have he' : 0 < (P.prod P) sourceEvent := zero_lt_one.trans_eq he.symm
  apply of_heavy hB he'
  have hp := reach_root hB he'
  let g (f : Ω) := (f, X f (1/2))
  have hg : Measurable g := by unfold g X; fun_prop
  obtain ⟨H,hc,hit,hv⟩ := MarkedClosureAux.marked_version ((P.prod P).map g)
  have m : Marked (P.prod P) := ⟨fun f => H (g f), fun _ => (hc _).isClosed,
    fun U ho => (hit U ho).preimage hg, ae_of_ae_map hg.aemeasurable hv⟩
  have ht := (witness_iff hb).mp (witness_of_rooted hb m hp)
  by_contra! h
  obtain ⟨_,hf,hn⟩ := (ht.and (measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp h))).exists
  exact hn (heavy_of_big hf)
