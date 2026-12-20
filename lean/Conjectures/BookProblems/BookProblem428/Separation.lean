import Conjectures.BookProblems.BookProblem428.Base

noncomputable section
open Set Filter Topology Function MeasureTheory

namespace Squares428

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

omit [T2Space X] [CompactSpace X] in
private theorem cloud_disjoint_swap_closure {s : O → Step X} (h : FiberSequence s) :
    Disjoint (Cloud s) (closure (Prod.swap ⁻¹' Cloud s)) := by
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨a, hx, hy⟩ hp
  change x = (s a).x at hx
  subst x
  rw [h.fiber a] at hy
  obtain ⟨V, hV, hHV, hxV⟩ := h.reverse a
  have ho : IsOpen ((closure V)ᶜ ×ˢ V) :=
    isClosed_closure.isOpen_compl.prod (h.op a V hV)
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, b, hb, huK⟩ :=
    mem_closure_iff.mp hp _ ho ⟨hxV, hHV hy.1⟩
  change v = (s b).x at hb
  change u ∈ (s b).K at huK
  rw [h.fiber b] at huK
  apply hu
  rcases lt_trichotomy b a with hba | rfl | hab
  · exact subset_closure (hHV ((h.earlier b a hba).2 huK.1))
  · exact subset_closure (hHV huK.1)
  · have hprev : V ∈ Prev s b := mem_iUnion₂.mpr ⟨a, hab, hV⟩
    subst v
    exact huK.2 V hprev hv

theorem cloudOpen (hn : CompletelyNormalSpace (X × X)) (s : O → Step X) (h : FiberSequence s) :
    ∃ D : Set (X × X), IsOpen D ∧ Cloud s ⊆ D ∧ ∀ x y, (x,y) ∈ D → (y,x) ∉ D := by
  have hd := cloud_disjoint_swap_closure h
  have hs : closure (Cloud s) ⊆ Prod.swap ⁻¹' closure (Prod.swap ⁻¹' Cloud s) := by
    apply closure_minimal _ (isClosed_closure.preimage continuous_swap)
    intro p hp
    exact subset_closure (show p.swap.swap ∈ Cloud s by simpa using hp)
  have hd' : Disjoint (closure (Cloud s)) (Prod.swap ⁻¹' Cloud s) := by
    rw [Set.disjoint_left]
    exact fun _ hp hq => hd.notMem_of_mem_left hq (hs hp)
  obtain ⟨U, V, hoU, hoV, hU, hV, hUV⟩ :=
    separatedNhds_iff_disjoint.mpr (hn.completely_normal hd' hd)
  refine ⟨U ∩ Prod.swap ⁻¹' V, hoU.inter (hoV.preimage continuous_swap), ?_, ?_⟩
  · intro p hp
    exact ⟨hU hp, hV (show p.swap.swap ∈ Cloud s by simpa using hp)⟩
  · intro x y hxy hyx
    exact hUV.notMem_of_mem_left hxy.1 hyx.2

end Squares428
