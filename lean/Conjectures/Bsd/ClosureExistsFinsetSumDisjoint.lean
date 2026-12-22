import Mathlib

theorem Conjectures.Bsd.ClosureExistsFinsetSumDisjoint : (by classical exact ∀ {G : Type*} [AddCommGroup G] [Infinite G], (∀ (c : G), {x | (2 : ℤ) • x = c}.Finite) → ∀ (a : G) (d : ℕ), 2 ≤ d → ∀ (D : Finset G), ∃ S, S.card = d ∧ Disjoint S D ∧ ∑ x ∈ S, x = a) := by
  classical
  intro G inst infG h a d hd
  induction d,hd using Nat.le_induction generalizing a with
  | base =>
    intro D
    have hb := (D.finite_toSet.union (D.finite_toSet.image (fun y => a-y))).union (h a)
    obtain ⟨x,hx⟩ := hb.exists_notMem
    simp only [Set.mem_union,Set.mem_setOf_eq,not_or] at hx
    have hy : a-x ∉ D := fun hh => hx.1.2 ⟨a-x,hh,sub_sub_cancel _ _⟩
    have ne : x ≠ a-x := by
      intro he
      apply hx.2
      have hm := eq_sub_iff_add_eq.mp he
      simpa [two_zsmul] using hm
    refine ⟨{x,a-x},by simp [ne], Finset.disjoint_left.mpr ?_,?_⟩
    · intro y hmem
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hx.1.1
      · exact hy
    · rw [Finset.sum_pair ne]; abel
  | succ n hn ih =>
    intro D
    obtain ⟨x,hx⟩ := D.finite_toSet.exists_notMem
    obtain ⟨S,hc,hs,he⟩ := ih (a-x) (insert x D)
    have hxs : x ∉ S := fun hmem => Finset.disjoint_left.mp hs hmem (Finset.mem_insert_self _ _)
    refine ⟨insert x S, by rw [Finset.card_insert_of_notMem hxs,hc], Finset.disjoint_left.mpr ?_,?_⟩
    · intro y hmem hy
      rcases Finset.mem_insert.mp hmem with rfl|hh
      · exact hx hy
      · exact Finset.disjoint_left.mp hs hh (Finset.mem_insert_of_mem hy)
    · rw [Finset.sum_insert hxs,he]; abel

