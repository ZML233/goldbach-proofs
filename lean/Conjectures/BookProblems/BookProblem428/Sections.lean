import Conjectures.BookProblems.BookProblem428.Base

noncomputable section
open Set Filter Topology Function MeasureTheory

namespace Squares428

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

theorem sigmaOfSquare (h : CompletelyNormalSpace (X × X)) : SigmaOpen X := by
  intro G hG
  cases finite_or_infinite X with
  | inl hfin =>
    exact ⟨fun _ => G, fun _ => (Set.toFinite G).isClosed, (iUnion_const G).symm⟩
  | inr hinf =>
    let e := Infinite.natEmbedding X
    obtain ⟨z, hz⟩ := (infinite_range_of_injective e.injective).exists_accPt_principal
    let S := range e \ {z}
    have hzS : z ∈ closure S :=
      mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp hz)
    have hcount : S.Countable := (countable_range e).mono sdiff_subset
    obtain ⟨x, hx⟩ := hcount.exists_eq_range (closure_nonempty_iff.mp ⟨z, hzS⟩)
    let A := ({z} : Set X) ×ˢ G
    let B := S ×ˢ Gᶜ
    have hAB : Disjoint (closure A) B := by
      unfold A
      rw [closure_prod_eq, isClosed_singleton.closure_eq]
      exact Set.disjoint_left.mpr fun _ ha hb => hb.1.2 ha.1
    have hBA : Disjoint A (closure B) := by
      unfold B
      rw [closure_prod_eq, hG.isClosed_compl.closure_eq]
      exact Set.disjoint_left.mpr fun _ ha hb => hb.2 ha.2
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
      separatedNhds_iff_disjoint.mpr (completely_normal hAB hBA)
    refine ⟨fun n => closure {y | (x n, y) ∈ U}, fun _ => isClosed_closure, ?_⟩
    apply Subset.antisymm
    · intro y hy
      have hop : IsOpen {a : X | (a, y) ∈ U} :=
        hU.preimage (continuous_id.prodMk continuous_const)
      obtain ⟨a, ha, has⟩ := mem_closure_iff.mp hzS _ hop (hAU ⟨rfl, hy⟩)
      rw [hx] at has
      obtain ⟨n, rfl⟩ := has
      exact mem_iUnion.mpr ⟨n, subset_closure ha⟩
    · refine iUnion_subset fun n => ?_
      have hxn : x n ∈ S := hx.symm ▸ mem_range_self n
      have hop : IsOpen {y : X | (x n, y) ∈ V} :=
        hV.preimage (continuous_const.prodMk continuous_id)
      intro y hy
      by_contra hny
      obtain ⟨b, hbV, hbU⟩ := mem_closure_iff.mp hy _ hop (hBV ⟨hxn, hny⟩)
      exact Set.disjoint_left.mp hUV hbU hbV

end Squares428
