import Mathlib

theorem Conjectures.Goldbach.ExplorepHProgressionStars : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let G := (Finset.range N).filter (fun x => 3 < x ∧ 2*x < N ∧ x.Prime ∧ (N-x).Prime)
    let T := G.powerset.filter (fun s => ∃ a h : ℕ, 0 < h ∧ s = {a,a+h,a+2*h})
    ∀ D : ℕ, 0 < D → (∀ x ∈ G, (T.filter (fun s => x ∈ s)).card ≤ D) →
    ∃ M ⊆ T, (∀ s ∈ M, ∀ t ∈ M, s ≠ t → Disjoint s t) ∧
      T.card ≤ M.card * (3*D-2)) := by
  classical
  intro N _ _ G T D hD hdeg
  let good : Finset (Finset (Finset ℕ)) :=
    T.powerset.filter (fun M => ∀ s ∈ M, ∀ t ∈ M, s ≠ t → Disjoint s t)
  have hempty : (∅ : Finset (Finset ℕ)) ∈ good := by
    simp [good]
  obtain ⟨M, hMgood, hMmax⟩ :=
    Finset.exists_max_image good Finset.card ⟨∅, hempty⟩
  have hMsub : M ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hMgood).1
  have hMdisj : ∀ s ∈ M, ∀ t ∈ M, s ≠ t → Disjoint s t :=
    (Finset.mem_filter.mp hMgood).2
  refine ⟨M, hMsub, hMdisj, ?_⟩
  let nbr (s : Finset ℕ) : Finset (Finset ℕ) :=
    T.filter (fun t => ¬ Disjoint s t)
  have hcover : T ⊆ M.biUnion nbr := by
    intro t ht
    rw [Finset.mem_biUnion]
    by_contra hno
    push_neg at hno
    have ht_not_mem : t ∉ M := by
      intro htm
      have hne : ¬ Disjoint t t := by
        obtain ⟨a, h, _, rfl⟩ := (Finset.mem_filter.mp ht).2
        rw [Finset.disjoint_left]
        push_neg
        exact ⟨a, by simp, by simp⟩
      exact hno t htm (Finset.mem_filter.mpr ⟨ht, hne⟩)
    have hins_good : insert t M ∈ good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · exact Finset.insert_subset ht hMsub
      · intro s1 hs1 s2 hs2 hne
        rcases Finset.mem_insert.mp hs1 with rfl | hs1M
        · rcases Finset.mem_insert.mp hs2 with rfl | hs2M
          · exact (hne rfl).elim
          · by_contra hnd
            have hnd' : ¬ Disjoint s2 s1 := by
              intro hd
              exact hnd hd.symm
            exact hno s2 hs2M (Finset.mem_filter.mpr ⟨ht, hnd'⟩)
        · rcases Finset.mem_insert.mp hs2 with rfl | hs2M
          · by_contra hnd
            exact hno s1 hs1M (Finset.mem_filter.mpr ⟨ht, hnd⟩)
          · exact hMdisj s1 hs1M s2 hs2M hne
    have hle := hMmax (insert t M) hins_good
    rw [Finset.card_insert_of_notMem ht_not_mem] at hle
    omega
  have hnbr_bound : ∀ s ∈ M, (nbr s).card ≤ 3 * D - 2 := by
    intro s hsM
    have hsT : s ∈ T := hMsub hsM
    have hsG : s ⊆ G := Finset.mem_powerset.mp (Finset.mem_filter.mp hsT).1
    obtain ⟨a, h, hh, hseq⟩ := (Finset.mem_filter.mp hsT).2
    have hscard : s.card = 3 := by
      rw [hseq]
      have h1 : a ∉ ({a + h, a + 2 * h} : Finset ℕ) := by simp; omega
      have h2 : a + h ∉ ({a + 2 * h} : Finset ℕ) := by simp; omega
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_singleton]
    have hsub : nbr s ⊆ insert s (s.biUnion (fun x => (T.filter (fun t => x ∈ t)).erase s)) := by
      intro t ht
      rw [Finset.mem_insert]
      by_cases hts : t = s
      · exact Or.inl hts
      · right
        have ⟨htT, hnd⟩ := Finset.mem_filter.mp ht
        rw [Finset.disjoint_left] at hnd
        push_neg at hnd
        obtain ⟨x, hxs, hxt⟩ := hnd
        rw [Finset.mem_biUnion]
        exact ⟨x, hxs, Finset.mem_erase.mpr ⟨hts, Finset.mem_filter.mpr ⟨htT, hxt⟩⟩⟩
    calc (nbr s).card
        ≤ (insert s (s.biUnion (fun x => (T.filter (fun t => x ∈ t)).erase s))).card :=
          Finset.card_le_card hsub
      _ ≤ (s.biUnion (fun x => (T.filter (fun t => x ∈ t)).erase s)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (∑ x ∈ s, ((T.filter (fun t => x ∈ t)).erase s).card) + 1 :=
          Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (∑ _x ∈ s, (D - 1)) + 1 := by
          refine Nat.add_le_add_right (Finset.sum_le_sum fun x hx => ?_) 1
          have hs_in : s ∈ T.filter (fun t => x ∈ t) := Finset.mem_filter.mpr ⟨hsT, hx⟩
          rw [Finset.card_erase_of_mem hs_in]
          exact Nat.sub_le_sub_right (hdeg x (hsG hx)) 1
      _ = 3 * D - 2 := by
          rw [Finset.sum_const, hscard, smul_eq_mul]
          omega
  calc T.card
      ≤ (M.biUnion nbr).card := Finset.card_le_card hcover
    _ ≤ ∑ s ∈ M, (nbr s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ M, (3 * D - 2) := Finset.sum_le_sum hnbr_bound
    _ = M.card * (3 * D - 2) := by rw [Finset.sum_const, smul_eq_mul]
