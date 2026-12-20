import Conjectures.BrownianBuriedPoints.Intersection.Avoid

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints.Splice modules
(MeasureZero, GridAccess, LocalAccess and LocalAccessMain), Apache-2.0.
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.IntersectionAux

open SpliceAux LocalAccessMain

/-- The nonburied points in an open region can be approached inside countably
many connected patches, each with closure still in the region. -/
lemma access_list {U T : Set ℂ} (hu : IsOpen U) (ht : IsClosed T) (hs : PropertyS T) :
    ∃ V : ℕ → Set ℂ, (∀ n, IsPreconnected (V n) ∧ closure (V n) ⊆ U ∧ Disjoint (V n) T) ∧
    ∀ x ∈ T, x ∈ U → (∀ n, x ∉ closure (V n)) → x ∈ K T := by
  classical
  let b := {O ∈ countableBasis ℂ | closure O ⊆ U}
  let f (z : Set ℂ × ℕ) := connectedComponentIn (z.1 \ T) (denseSeq ℂ z.2)
  let s := insert (∅ : Set ℂ) (f '' (b ×ˢ univ))
  have hb : b.Countable := (countable_countableBasis ℂ).mono (sep_subset _ _)
  have hsc : s.Countable := ((hb.prod (countable_univ : (univ : Set ℕ).Countable)).image f).insert _
  obtain ⟨V, he⟩ := hsc.exists_eq_range ⟨∅, mem_insert _ _⟩
  refine ⟨V, ?_, ?_⟩
  · intro n
    have hm : V n ∈ s := he.symm ▸ mem_range_self n
    rcases hm with hn | ⟨⟨O,k⟩, ⟨hc, _⟩, hn⟩
    · rw [show V n = ∅ from hn, closure_empty]
      exact ⟨isPreconnected_empty, empty_subset _, (disjoint_empty _).symm⟩
    · rw [← hn]
      have hsub : f (O,k) ⊆ O \ T := connectedComponentIn_subset _ _
      exact ⟨isPreconnected_connectedComponentIn,
        (closure_mono (hsub.trans sdiff_subset)).trans hc.2,
        disjoint_left.mpr fun _ h => (hsub h).2⟩
  · intro x hx hu' hn
    refine ⟨hx, ?_⟩
    rintro ⟨y, hy, hxy⟩
    obtain ⟨G, hgo, hxg, hgu⟩ := normal_exists_closure_subset isClosed_singleton hu
      (singleton_subset_iff.mpr hu')
    obtain ⟨O, ho, hxo, hog⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open
      (hxg (mem_singleton x)) hgo
    have hoo := (isBasis_countableBasis ℂ).isOpen ho
    obtain ⟨r, hr, hro⟩ := Metric.isOpen_iff.mp hoo x hxo
    obtain ⟨W, hw, hwsub, hxw⟩ := local_access_peano ht hs hy hxy hr
    have hwo : W ⊆ O \ T := fun _ h =>
      ⟨hro (hwsub h).2, connectedComponentIn_subset _ _ (hwsub h).1⟩
    obtain ⟨z, hz⟩ := hw.nonempty
    obtain ⟨k, hk⟩ := (denseRange_denseSeq ℂ).exists_mem_open
      (hoo.sdiff ht).connectedComponentIn ⟨z, mem_connectedComponentIn (hwo hz)⟩
    have hm : f (O,k) ∈ s := mem_insert_of_mem _
      ⟨(O,k), ⟨⟨ho, (closure_mono hog).trans hgu⟩, mem_univ k⟩, rfl⟩
    obtain ⟨n, hne⟩ := show f (O,k) ∈ range V from he ▸ hm
    apply hn n
    rw [hne]
    apply closure_mono _ hxw
    change W ⊆ connectedComponentIn (O \ T) (denseSeq ℂ k)
    rw [← connectedComponentIn_eq hk]
    exact hw.isPreconnected.subset_connectedComponentIn hz hwo

lemma buried_barrier {U T D : Set ℂ} {p q : ℂ}
    (ht : IsCompact T) (hs : PropertyS T) (ho : IsOpen U) (hp : p ∈ U \ T)
    (hq : q ∈ U \ T) (hf : Fresh U T p q D) (hg : Good U T p q D univ) :
    ∃ A : Set ℂ, IsClosed A ∧ A ⊆ T ∧ Blocks U p q A ∧ A ∩ U ⊆ K T := by
  obtain ⟨V, hv, hk⟩ := access_list ho ht.isClosed hs
  obtain ⟨A, ha, hat, hb, hd⟩ := limit_barrier ht ho hp hq hf hg V hv
  exact ⟨A, ha, hat, hb, fun x hx => hk x (hat hx.1) hx.2
    (fun n => disjoint_left.mp (hd n) hx.1)⟩

end Conjectures.BrownianBuriedPoints.IntersectionAux
