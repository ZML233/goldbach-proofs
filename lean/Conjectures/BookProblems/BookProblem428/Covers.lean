import Conjectures.BookProblems.BookProblem428.Base

noncomputable section

open Set Filter Topology Function MeasureTheory

namespace Squares428

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

theorem hlOfSigma (h : SigmaOpen X) : HL X := by
  intro V hV
  obtain ⟨F, hF, hUnion⟩ := h _ (isOpen_iUnion hV)
  have cover (n : ℕ) : F n ⊆ ⋃ i, V i := by
    rw [hUnion]
    exact subset_iUnion F n
  choose t ht using fun n => (hF n).isCompact.elim_finite_subcover V hV (cover n)
  have hc : (⋃ n, (t n : Set O)).Countable :=
    countable_iUnion fun n => (t n).countable_toSet
  obtain ⟨b, hb⟩ := O.bddAbove_of_countable hc
  refine ⟨b, ?_⟩
  intro a x hx
  have hxF : x ∈ ⋃ n, F n := hUnion ▸ mem_iUnion.mpr ⟨a, hx⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hxF
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht n hn)
  exact mem_iUnion₂.mpr ⟨i, hb (mem_iUnion.mpr ⟨n, hi⟩), hxi⟩

theorem refineOfSigma (h : SigmaOpen X) (K : Set X) (hk : IsClosed K) :
    ∃ T : Set (Set X), T.Countable ∧ (∀ U ∈ T, IsOpen U) ∧ Refines T K := by
  obtain ⟨F, hF, hUnion⟩ := h Kᶜ hk.isOpen_compl
  have outside (n : ℕ) : F n ⊆ Kᶜ := by
    rw [hUnion]
    exact subset_iUnion F n
  choose U hU hFU hcl using fun n =>
    normal_exists_closure_subset (hF n) hk.isOpen_compl (outside n)
  refine ⟨range U, countable_range U, forall_mem_range.mpr hU, ?_⟩
  intro V hV hKV
  have cover : Vᶜ ⊆ ⋃ n, U n := by
    refine (compl_subset_compl.mpr hKV).trans ?_
    rw [hUnion]
    exact iUnion_mono hFU
  obtain ⟨s, hs⟩ := hV.isClosed_compl.isCompact.elim_finite_subcover U hU cover
  have closed : IsClosed (⋃ n ∈ s, closure (U n)) :=
    isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨_, closed.isOpen_compl, ?_, ?_⟩
  · intro x hx hxcl
    obtain ⟨n, _, hn⟩ := mem_iUnion₂.mp hxcl
    exact hcl n hn hx
  · intro x y hxy hy
    by_contra hx
    obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp (hs hx)
    exact hy (mem_iUnion₂.mpr ⟨n, hn, hxy (U n) (mem_range_self n) hxn⟩)

end Squares428
