import Mathlib

theorem Conjectures.Goldbach.Hpk18aPinSubmodular : (by
  classical
  exact
    ∀ (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (A : Finset ℕ),
    E ⊆ V ×ˢ V → A ⊆ V →
    let Q := fun f : ℕ → ℤ => ∑ e ∈ E, (f e.1 - f e.2)^2

    ∀ h : ℕ → ℕ,
    let U := V \ A
    let ok := fun (S : Finset ℕ) (f : ℕ → ℤ) =>
      (∀ i ∈ V, 0 ≤ f i) ∧ (∀ i ∈ A, f i = h i) ∧ ∀ i ∈ S, f i = 0
    ∀ F : Finset ℕ → ℤ,
    (∀ S : Finset ℕ, S ⊆ U →
      (∃ f, ok S f ∧ Q f = F S) ∧ (∀ g, ok S g → F S ≤ Q g)) →
    (∀ S T : Finset ℕ, S ⊆ U → T ⊆ U →
      (S ⊆ T → F S ≤ F T) ∧ F (S ∩ T) + F (S ∪ T) ≤ F S + F T) ∧
      ∀ r : ℕ → ℕ, Set.InjOn r (↑U : Set ℕ) →
      let P := fun i : ℕ => U.filter (fun j => r j < r i)
      ∀ S : Finset ℕ, S ⊆ U →
        (∑ i ∈ S, (F (insert i (P i)) - F (P i))) ≤ F S - F ∅) := by
  classical
  intro V E A _ _ Q h U ok F opt
  have edge (a b c d : ℤ) :
      (max a c - max b d)^2 + (min a c - min b d)^2 ≤ (a-b)^2 + (c-d)^2 := by
    rcases le_total a c with x|x <;> rcases le_total b d with y|y
    · rw [max_eq_right x, max_eq_right y, min_eq_left x, min_eq_left y, add_comm]
    · rw [max_eq_right x, max_eq_left y, min_eq_left x, min_eq_right y]
      nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)]
    · rw [max_eq_left x, max_eq_right y, min_eq_right x, min_eq_left y]
      nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)]
    · rw [max_eq_left x, max_eq_left y, min_eq_right x, min_eq_right y]
  have submod (S T : Finset ℕ) (hs : S ⊆ U) (ht : T ⊆ U) :
      F (S ∩ T) + F (S ∪ T) ≤ F S + F T := by
    obtain ⟨f,hf,ef⟩ := (opt S hs).1
    obtain ⟨g,hg,eg⟩ := (opt T ht).1
    have hu := (opt (S ∪ T) (Finset.union_subset hs ht)).2
      (fun i => min (f i) (g i)) (by
        refine ⟨fun i hi => le_min (hf.1 i hi) (hg.1 i hi), ?_, ?_⟩
        · intro i hi
          simp [hf.2.1 i hi,hg.2.1 i hi]
        · intro i hi
          rcases Finset.mem_union.mp hi with w|w
          · exact (congrArg (fun a => min a (g i)) (hf.2.2 i w)).trans
              (min_eq_left (hg.1 i (Finset.mem_sdiff.mp (hs w)).1))
          · exact (congrArg (min (f i)) (hg.2.2 i w)).trans
              (min_eq_right (hf.1 i (Finset.mem_sdiff.mp (ht w)).1)))
    have hi := (opt (S ∩ T) (Finset.inter_subset_left.trans hs)).2
      (fun i => max (f i) (g i)) (by
        refine ⟨fun i hi => (hf.1 i hi).trans (le_max_left _ _), ?_, ?_⟩
        · intro i ha
          simp [hf.2.1 i ha,hg.2.1 i ha]
        · intro i hw
          obtain ⟨a,b⟩ := Finset.mem_inter.mp hw
          simp [hf.2.2 i a,hg.2.2 i b])
    refine (add_le_add hi hu).trans ?_
    rw [← ef, ← eg]
    unfold Q
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => edge _ _ _ _
  constructor
  · intro S T hs ht
    refine ⟨?_, submod S T hs ht⟩
    intro hst
    obtain ⟨g,hg,eq⟩ := (opt T ht).1
    exact ((opt S hs).2 g ⟨hg.1,hg.2.1,fun i hi => hg.2.2 i (hst hi)⟩).trans_eq eq
  · intro r hr P S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hs
      by_cases hn : S.Nonempty
      · obtain ⟨i,hmem,hm⟩ := Finset.exists_max_image S r hn
        have small : S.erase i ⊆ P i := by
          intro j hj
          obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
          exact Finset.mem_filter.mpr ⟨hs hj,lt_of_le_of_ne (hm j hj)
            (fun eq => hne (hr (hs hj) (hs hmem) eq))⟩
        have ip : i ∉ P i := by simp [P]
        have sm := submod S (P i) hs (Finset.filter_subset _ _)
        have a : S ∩ P i = S.erase i := by
          ext j
          constructor
          · intro w
            obtain ⟨w1,w2⟩ := Finset.mem_inter.mp w
            exact Finset.mem_erase.mpr ⟨fun he => ip (he ▸ w2),w1⟩
          · intro w
            exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp w).2,small w⟩
        have b : S ∪ P i = insert i (P i) := by
          conv => lhs; lhs; rw [← Finset.insert_erase hmem]
          rw [Finset.insert_union, Finset.union_eq_right.mpr small]
        rw [a,b] at sm
        have prev := ih (S.erase i) (Finset.erase_ssubset hmem) ((Finset.erase_subset _ _).trans hs)
        rw [← Finset.sum_erase_add S _ hmem]
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
