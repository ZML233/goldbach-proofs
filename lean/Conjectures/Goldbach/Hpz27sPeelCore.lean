import Mathlib

theorem Conjectures.Goldbach.Hpz27sPeelCore : (by
  classical
  exact
    ∀ (p q : ℕ) (C : Matrix (Fin p) (Fin q) ℚ),
      let supp := fun (S : Finset (Fin q)) (i : Fin p) => S.filter (fun j => C i j ≠ 0)
      ∀ (N : ℕ) (A : ℕ → Finset (Fin q)), A 0 = Finset.univ →
      (∀ t < N, A (t+1) ⊆ A t ∧ ∀ j ∈ A t \ A (t+1), ∃ i, supp (A t) i = {j}) →
      let R := A N
      (∀ i, (supp R i).card ≠ 1) →
      (∀ T : Finset (Fin q), (∀ i, (supp T i).card ≠ 1) → T ⊆ R) ∧
      ∀ S : Finset (Fin q), S.Nonempty → Disjoint S R →
        ∃ i, (supp R i) = ∅ ∧ (supp S i).card = 1) := by
  classical
  intro p q C supp N A h0 hs R _
  have tail : ∀ t ≤ N, R ⊆ A t := by
    intro t ht
    suffices ∀ m, t ≤ m → m ≤ N → A m ⊆ A t from this N ht le_rfl
    intro m htm hm
    induction m with
    | zero =>
      have : t = 0 := by omega
      subst t
      exact fun _ h => h
    | succ m ih =>
      by_cases he : t = m+1
      · subst t
        exact fun _ h => h
      exact Finset.Subset.trans (hs m hm).1 (ih (by omega) (by omega))
  have step : ∀ S : Finset (Fin q), S ⊆ R ∨
      ∃ i, supp R i = ∅ ∧ (supp S i).card = 1 := by
    intro S
    suffices ∀ t ≤ N, S ⊆ A t ∨ ∃ i, supp R i = ∅ ∧ (supp S i).card = 1 from
      this N le_rfl
    intro t ht
    induction t with
    | zero => left; rw [h0]; exact Finset.subset_univ _
    | succ t ih =>
      rcases ih (by omega) with h | h
      · by_cases he : S ⊆ A (t+1)
        · exact Or.inl he
        rw [Finset.not_subset] at he
        obtain ⟨j, hj, hn⟩ := he
        obtain ⟨i, hi⟩ := (hs t ht).2 j (Finset.mem_sdiff.mpr ⟨h hj, hn⟩)
        have uniq : ∀ l ∈ A t, C i l ≠ 0 → l = j := by
          intro l hl hc
          have hm : l ∈ supp (A t) i := Finset.mem_filter.mpr ⟨hl,hc⟩
          rw [hi] at hm
          exact Finset.mem_singleton.mp hm
        have hc : C i j ≠ 0 := by
          have hm : j ∈ supp (A t) i := by rw [hi]; simp
          exact (Finset.mem_filter.mp hm).2
        right
        refine ⟨i, ?_, ?_⟩
        · apply Finset.eq_empty_iff_forall_notMem.mpr
          intro l hl
          obtain ⟨hr, hnz⟩ := Finset.mem_filter.mp hl
          have heq := uniq l (tail t (by omega) hr) hnz
          subst l
          exact hn (tail (t+1) ht hr)
        · have heq : supp S i = {j} := by
            ext l
            simp only [supp, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun hl => uniq l (h hl.1) hl.2, fun e => e.symm ▸
              (show j ∈ S ∧ C i j ≠ 0 from ⟨hj,hc⟩)⟩
          rw [heq, Finset.card_singleton]
      · exact Or.inr h
  constructor
  · intro T hT
    rcases step T with h | ⟨i, _, hi⟩
    · exact h
    · exact (hT i hi).elim
  · intro S hS hd
    rcases step S with h | h
    · obtain ⟨j,hj⟩ := hS
      exact (Finset.disjoint_left.mp hd hj (h hj)).elim
    · exact h
