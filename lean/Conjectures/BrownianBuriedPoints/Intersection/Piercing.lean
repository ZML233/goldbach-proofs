import Conjectures.BrownianBuriedPoints.Intersection.Access
import Conjectures.BrownianBuriedPoints.Intersection.Minimal

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints.Splice modules
(MeasureZero, GridAccess, LocalAccess and LocalAccessMain), Apache-2.0.
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.IntersectionAux

open SpliceAux LocalAccessMain Metric

variable {U A T : Set ℂ} {p q : ℂ}

/-- Work in a slightly smaller open convex neighborhood of the segment to
avoid counting any points of the obstacle on the edge of U. -/
lemma no_buried_barrier (ho : IsOpen U) (hc : Convex ℝ U)
    (hp : p ∈ U \ A) (hq : q ∈ U \ A) (ha : IsClosed A)
    (htd : IsTotallyDisconnected (A ∩ U)) : ¬Blocks U p q A := by
  intro hb
  let S := segment ℝ p q
  have hs : IsCompact S := by
    unfold S
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨r, hr, hrU⟩ := hs.exists_cthickening_subset_open ho (hc.segment_subset hp.1 hq.1)
  let V := thickening r S
  have hvc : Convex ℝ V := (convex_segment p q).thickening r
  have hvo : IsOpen V := isOpen_thickening
  have hvu : closure V ⊆ U := (closure_thickening_subset_cthickening r S).trans hrU
  have hpv : p ∈ V := self_subset_thickening hr S (left_mem_segment ℝ p q)
  have hqv : q ∈ V := self_subset_thickening hr S (right_mem_segment ℝ p q)
  have hblock : Blocks V p q (A ∩ closure V) := by
    intro hm
    apply hb
    refine connectedComponentIn_mono p ?_ hm
    exact fun _ h => ⟨hvu (subset_closure h.1), fun e => h.2 ⟨e, subset_closure h.1⟩⟩
  obtain ⟨C, hca, hcc, hcb⟩ := connected_obstacle (A := A ∩ closure V) hvo hvc
    ⟨hpv, fun e => hp.2 e.1⟩ (ha.inter isClosed_closure) hblock
  have hsing := htd C (fun _ h => ⟨(hca h).1, hvu (hca h).2⟩) hcc
  have hcv : IsPreconnected (V \ C) := by
    rcases C.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simpa [he] using hvc.isPreconnected
    · rw [hsing.eq_singleton_of_mem hx]
      exact puncture hvo hvc x
  exact hcb (hcv.subset_connectedComponentIn ⟨hpv, fun e => hp.2 (hca e).1⟩
    Subset.rfl ⟨hqv, fun e => hq.2 (hca e).1⟩)

/-- Every closed separator in T meets a fixed countable set, for given U,p,q. -/
lemma pierce_blocks (ht : IsCompact T) (hs : PropertyS T) (htd : IsTotallyDisconnected (K T))
    (ho : IsOpen U) (hc : Convex ℝ U) (hp : p ∈ U \ T) (hq : q ∈ U \ T) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ A : Set ℂ, IsClosed A → A ⊆ T →
      Disjoint A D → ¬Blocks U p q A := by
  obtain ⟨D, hd, hf⟩ := exists_fresh U T p q ht
  refine ⟨D, hd, ?_⟩
  intro A ha hat had hb
  obtain ⟨B, hbc, hbt, hbb, hbk⟩ := buried_barrier ht hs ho hp hq hf
    ⟨A, ha, hat, subset_univ _, had, hb⟩
  exact no_buried_barrier ho hc ⟨hp.1, fun h => hp.2 (hbt h)⟩
    ⟨hq.1, fun h => hq.2 (hbt h)⟩ hbc
    (fun C hC hcc => htd C (hC.trans hbk) hcc) hbb

end Conjectures.BrownianBuriedPoints.IntersectionAux
