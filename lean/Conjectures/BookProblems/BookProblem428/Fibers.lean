import Conjectures.BookProblems.BookProblem428.Base

noncomputable section
open Set Filter Topology Function MeasureTheory

namespace Squares428

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] in
private theorem boundTests (s : O → Step X) {a : O} (ha : Limit a)
    (F : Finset (Set X)) (hF : (↑F : Set (Set X)) ⊆ Prev s a) :
    ∃ b < a, (↑F : Set (Set X)) ⊆ Prev s b := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨⊥, ha.1, by simp⟩
  | @insert U F _ ih =>
    obtain ⟨b, hb, hFb⟩ := ih fun W hW ↦ hF (Finset.mem_insert_of_mem hW)
    obtain ⟨i, hi, hU⟩ := mem_iUnion₂.mp (hF (Finset.mem_insert_self U F))
    obtain ⟨c, hc, hmax⟩ := ha.2 (max b i) (max_lt hb hi)
    refine ⟨c, hc, ?_⟩
    intro W hW
    rcases Finset.mem_insert.mp hW with rfl | hWF
    · exact mem_iUnion₂.mpr ⟨i, (le_max_right b i).trans_lt hmax, hU⟩
    obtain ⟨j, hj, hWj⟩ := mem_iUnion₂.mp (hFb hWF)
    exact mem_iUnion₂.mpr ⟨j, hj.trans ((le_max_left b i).trans_lt hmax), hWj⟩

theorem fiberFacts (s : O → Step X) (h : FiberSequence s) (a : O) :
    IsCompact (s a).K ∧ (s a).K.Nonempty ∧
    ∀ V : Set X, IsOpen V → (s a).K ⊆ V → Limit a →
      ∃ b < a, ∃ G ∈ Boxes s b, (s a).x ∈ G ∧ G ∩ (s a).H ⊆ V := by
  let T := {U ∈ Prev s a | (s a).x ∈ U}
  have hK : (s a).K = (s a).H ∩ ⋂ U ∈ T, closure U := by
    ext y
    simp [h.fiber a, Tracked, T]
  have finiteTests (V : Set X) (ho : IsOpen V) (hV : (s a).K ⊆ V) :
      ∃ F : Finset (Set X), (↑F : Set (Set X)) ⊆ Prev s a ∧
        (s a).x ∈ ⋂ U ∈ F, U ∧ (⋂ U ∈ F, U) ∩ (s a).H ⊆ V := by
    have cover : (s a).H \ V ⊆ ⋃ U ∈ T, (closure U)ᶜ := by
      intro y hy
      by_contra hn
      apply hy.2
      apply hV
      rw [hK]
      refine ⟨hy.1, mem_iInter₂.mpr fun U hU ↦ ?_⟩
      by_contra hmiss
      exact hn (mem_iUnion₂.mpr ⟨U, hU, hmiss⟩)
    obtain ⟨D, hDT, hD, hcover⟩ := ((h.closedH a).sdiff ho).isCompact.elim_finite_subcover_image
      (fun _ _ ↦ isClosed_closure.isOpen_compl) cover
    refine ⟨hD.toFinset, fun U hU ↦ (hDT (hD.mem_toFinset.mp hU)).1,
      mem_iInter₂.mpr fun U hU ↦ (hDT (hD.mem_toFinset.mp hU)).2, ?_⟩
    intro y hy
    by_contra hn
    obtain ⟨U, hU, hmiss⟩ := mem_iUnion₂.mp (hcover ⟨hy.2, hn⟩)
    exact hmiss (subset_closure (mem_iInter₂.mp hy.1 U (hD.mem_toFinset.mpr hU)))
  refine ⟨?_, ?_, ?_⟩
  · rw [hK]
    exact (h.closedH a).isCompact.inter (isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_closure).isCompact
  · by_contra hn
    obtain ⟨F, hF, hx, hsub⟩ := finiteTests ∅ isOpen_empty (fun y hy ↦ hn ⟨y, hy⟩)
    obtain ⟨y, hyH, hyF⟩ := h.hit a F hF (mem_iInter₂.mp hx)
    exact hsub ⟨hyF, hyH⟩
  · intro V ho hV ha
    obtain ⟨F, hF, hx, hsub⟩ := finiteTests V ho hV
    obtain ⟨b, hb, hFb⟩ := boundTests s ha F hF
    exact ⟨b, hb, _, ⟨F, hFb, rfl⟩, hx, hsub⟩

end Squares428
