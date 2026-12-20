import Conjectures.BrownianBuriedPoints.ContinuousFront.Pierce

/-
SPDX-License-Identifier: Apache-2.0
Uses Mathlib compactness and the Goldbach community Intersection library (Apache-2.0).
-/

open Set Topology Filter MeasureTheory Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets

lemma meet_closed {α ι : Type*} [TopologicalSpace α] [Nonempty ι]
    {G : ι → Set α} (hd : Directed (· ⊇ ·) G) (hk : ∀ i, IsCompact (G i))
    (hc : ∀ i, IsClosed (G i)) {A : Set α} (ha : IsClosed A)
    (hn : ∀ i, (G i ∩ A).Nonempty) : ((⋂ i, G i) ∩ A).Nonempty := by
  have hd' : Directed (· ⊇ ·) (fun i => G i ∩ A) := by
    intro i j
    obtain ⟨k,hki,hkj⟩ := hd i j
    exact ⟨k, inter_subset_inter hki Subset.rfl,inter_subset_inter hkj Subset.rfl⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    _ hd' hn (fun i => (hk i).inter_right ha) (fun i => (hc i).inter ha)
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨z,mem_iInter.mpr fun j => (mem_iInter.mp hz j).1, (mem_iInter.mp hz i).2⟩

lemma connected_limit {ι : Type*} [Nonempty ι] {G : ι → Set ℂ}
    (hd : Directed (· ⊇ ·) G) (hk : ∀ i, IsCompact (G i))
    (hp : ∀ i, IsPreconnected (G i)) : IsPreconnected (⋂ i, G i) := by
  have hcl := fun i => (hk i).isClosed
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter hcl)]
  intro A B ha hb hcov hd'
  obtain ⟨U,V,hu,hv,hau,hbv,huv⟩ := normal_separation ha hb hd'
  have he : ∃ i, G i ⊆ U ∪ V := by
    by_contra! h
    have hn (i : ι) : (G i ∩ (U ∪ V)ᶜ).Nonempty := by
      obtain ⟨z,hz,hnz⟩ := not_subset.mp (h i)
      exact ⟨z,hz,hnz⟩
    obtain ⟨z,hz,hz'⟩ := meet_closed hd hk hcl (hu.union hv).isClosed_compl hn
    exact hz' ((union_subset_union hau hbv) (hcov hz))
  obtain ⟨i,hi⟩ := he
  by_cases hh : (G i ∩ U).Nonempty
  · have hsu := (hp i).subset_left_of_subset_union hu hv huv hi hh
    exact Or.inl fun z hz => (hcov hz).resolve_right (fun h =>
      disjoint_left.mp huv (hsu (mem_iInter.mp hz i)) (hbv h))
  exact Or.inr fun z hz => (hcov hz).resolve_left (fun h =>
    hh ⟨z,mem_iInter.mp hz i,hau h⟩)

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

end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
