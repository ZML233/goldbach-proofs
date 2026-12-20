import Conjectures.BrownianBuriedPoints.FrozenTargets.PeanoMenger

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the ContinuousFront scratch checks Basic, CompactCuts and Separation.
Uses the Goldbach community modules FrozenTargets.PeanoMenger and
Excursions.BrownianBase (Apache-2.0).
-/

open Set Topology Filter MeasureTheory
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets
noncomputable section

def bank (b : ℝ) : Set ℂ := {z | b ≤ z.re}

def reach (S A : Set ℂ) : Set ℂ :=
  A ∪ {p : ℂ | ∀ r : ℝ, 0 < r → ∀ n : ℕ, arc S A (Metric.closedBall p r) n}

def west (a : ℝ) : Set ℂ := {z | z.re ≤ a}

lemma closed_west (a : ℝ) : IsClosed (west a) :=
  isClosed_le Complex.continuous_re continuous_const

variable {A B B' S S' : Set ℂ} {b r t u : ℝ} {p : ℂ} {f : Ω}

lemma arcs_mono {n : ℕ} (hs : S ⊆ S') (hb : B ⊆ B') (h : arc S A B n) :
    arc S' A B' n := by
  obtain ⟨g,hg,hd⟩ := h
  exact ⟨g,fun i => ⟨(hg i).1,(hg i).2.1,fun _ ht => hs ((hg i).2.2.1 ht),
    (hg i).2.2.2.1,hb (hg i).2.2.2.2⟩,hd⟩

lemma increasing (hs : S ⊆ S') : reach S A ⊆ reach S' A :=
  fun _ h => Or.imp_right (fun h' r hr n => arcs_mono hs Subset.rfl (h' r hr n)) h

lemma closed_bank (b : ℝ) : IsClosed (bank b) :=
  isClosed_le continuous_const Complex.continuous_re

lemma closed_reach (S : Set ℂ) (ha : IsClosed A) : IsClosed (reach S A) := by
  apply ha.union
  apply isClosed_of_closure_subset
  intro p hp r hr n
  obtain ⟨q,hq,hd⟩ := Metric.mem_closure_iff.mp hp (r/2) (half_pos hr)
  apply arcs_mono Subset.rfl _ (hq (r/2) (half_pos hr) n)
  apply Metric.closedBall_subset_closedBall'
  rw [dist_comm]
  linarith

lemma in_trace (hs : IsClosed S) (h : p ∈ reach S A) (ha : p ∉ A) : p ∈ S := by
  apply hs.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g,hg,_⟩ := h.resolve_left ha (ε/2) (half_pos hε) 1
  refine ⟨g 0 1, (hg 0).2.2.1 one_mem_I_unit, ?_⟩
  rw [dist_comm]
  exact (Metric.mem_closedBall.mp (hg 0).2.2.2.2).trans_lt (half_lt_self hε)

lemma compact_trace (f : Ω) (t : ℝ) : IsCompact (T f t) :=
  isCompact_Icc.image (continuous_X f)

/-- Among sufficiently many disjoint arcs, one misses a prescribed finite set. -/
lemma avoid_cut {S A B : Set ℂ} (D : Finset ℂ) (ha : arc S A B (D.card + 1)) :
    ∃ g : ℝ → ℂ, ContinuousOn g I_unit ∧ g '' I_unit ⊆ S \ (D : Set ℂ) ∧
      g 0 ∈ A ∧ g 1 ∈ B := by
  classical
  obtain ⟨g,hg,hdis⟩ := ha
  have h : ∃ i, Disjoint (g i '' I_unit) (D : Set ℂ) := by
    by_contra! hn
    have hit (i : Fin (D.card+1)) : ∃ z : (D : Set ℂ), z.val ∈ g i '' I_unit := by
      obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp (hn i)
      exact ⟨⟨z,hz'⟩,hz⟩
    choose z hz using hit
    have hinj : Function.Injective z := by
      intro i j hij
      by_contra hne
      exact disjoint_left.mp (hdis i j hne) (hz i) (hij.symm ▸ hz j)
    have hcard := Fintype.card_le_of_injective z hinj
    simp at hcard
  obtain ⟨i,hi⟩ := h
  refine ⟨g i,(hg i).1,?_,(hg i).2.2.2⟩
  exact fun _ hz => ⟨(hg i).2.2.1.image_subset hz,disjoint_left.mp hi hz⟩


open Metric

lemma no_reach_sep (ha : IsClosed A) (ht : 0 ≤ t) (hp : p ∉ reach (T f t) A) :
    p ∉ A ∧ ∃ r > 0, ∃ D : Finset ℂ, FinSepSet (T f t) A (closedBall p r) D := by
  have hnb : p ∉ A := fun h => hp (Or.inl h)
  refine ⟨hnb, ?_⟩
  have hna : ¬ ∀ r : ℝ, 0 < r → ∀ n : ℕ, arc (T f t) A (closedBall p r) n :=
    fun h => hp (Or.inr h)
  push Not at hna
  obtain ⟨r,hr,n,hn⟩ := hna
  obtain ⟨s,hs,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((ha).isOpen_compl.mem_nhds hnb)
  have hd : Disjoint A (closedBall p (min s r)) :=
    disjoint_right.mpr fun _ hz => hsub (closedBall_subset_closedBall (min_le_left _ _) hz)
  obtain ⟨D,_,hD⟩ := (peano_menger_closed (continuous_X f) ht (ha)
    isClosed_closedBall hd n).mp (fun h => hn
      (arcs_mono Subset.rfl (closedBall_subset_closedBall (min_le_right _ _)) h))
  exact ⟨_, lt_min hs hr, D, hD⟩


lemma flip_sep {D : Finset ℂ} (h : FinSepSet S A B D) : FinSepSet S B A D := by
  obtain ⟨U,V,hu,hv,hd,hc,ha,hb⟩ := h
  exact ⟨V,U,hv,hu,hd.symm,fun _ hz => (hc hz).symm,hb,ha⟩


end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
