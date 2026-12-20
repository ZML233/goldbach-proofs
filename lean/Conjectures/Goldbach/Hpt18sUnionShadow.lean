import Mathlib

theorem Conjectures.Goldbach.Hpt18sUnionShadow : (by
  classical
  exact
    ∀ (X I : Finset ℕ) (F : ℕ → Finset ℕ) (m k r : ℕ),
      let N := fun t : ℕ => ((X.powersetCard t).filter (fun Y => ∀ i ∈ I, ¬ F i ⊆ Y)).card
      r ≤ k → m ≤ r+1 → m ≤ N k →
        (∑ j ∈ Finset.range m, Nat.choose (k-j) (r-j)) ≤ N r) := by
  classical
  intro X I F m k r
  let Lk : Finset (Finset ℕ) := (X.powersetCard k).filter (fun Y => ∀ i ∈ I, ¬ F i ⊆ Y)
  let Lr : Finset (Finset ℕ) := (X.powersetCard r).filter (fun Y => ∀ i ∈ I, ¬ F i ⊆ Y)
  change r ≤ k → m ≤ r + 1 → m ≤ Lk.card →
    (∑ j ∈ Finset.range m, Nat.choose (k - j) (r - j)) ≤ Lr.card
  intro hrk hmr hmN
  have shadow_card_ge : ∀ (C : Finset (Finset ℕ)),
      (∀ A ∈ C, A.card = k) → C.card ≤ r + 1 →
      (∑ j ∈ Finset.range C.card, Nat.choose (k - j) (r - j)) ≤
        (C.biUnion (fun A => A.powersetCard r)).card := by
    intro C
    induction C using Finset.induction_on with
    | empty =>
        intro hcard hle
        simp
    | insert a s ha ih =>
        intro hcard_all hs_card
        have hcard_a : a.card = k := hcard_all a (Finset.mem_insert_self a s)
        have hcard_s : ∀ A ∈ s, A.card = k := fun A hA =>
          hcard_all A (Finset.mem_insert_of_mem hA)
        have hs_card' : s.card + 1 ≤ r + 1 := by
          simpa [Finset.card_insert_of_notMem ha] using hs_card
        have hs_le_r : s.card ≤ r := by omega
        have hs_le_k : s.card ≤ k := le_trans hs_le_r hrk
        have ih_s : (∑ j ∈ Finset.range s.card, Nat.choose (k - j) (r - j)) ≤
            (s.biUnion (fun A => A.powersetCard r)).card :=
          ih hcard_s (by omega)
        let U : Finset (Finset ℕ) := s.biUnion (fun A => A.powersetCard r)
        have ih_sU : (∑ j ∈ Finset.range s.card, Nat.choose (k - j) (r - j)) ≤ U.card := by
          dsimp only [U]
          exact ih_s
        have hwit : ∀ A ∈ s, ∃ x, x ∈ a ∧ x ∉ A := by
          intro A hA
          by_contra hno
          have hsub : a ⊆ A := by
            intro x hx
            by_contra hxA
            exact hno ⟨x, hx, hxA⟩
          have hle : A.card ≤ a.card := by
            rw [hcard_s A hA, hcard_a]
          have heq : a = A := Finset.eq_of_subset_of_card_le hsub hle
          have has : a ∈ s := by
            rw [heq]
            exact hA
          exact ha has
        let w : ∀ A, A ∈ s → ℕ := fun A hA => Classical.choose (hwit A hA)
        have hw_mem : ∀ A hA, w A hA ∈ a := fun A hA =>
          (Classical.choose_spec (hwit A hA)).1
        have hw_not : ∀ A hA, w A hA ∉ A := fun A hA =>
          (Classical.choose_spec (hwit A hA)).2
        let W : Finset ℕ := (s.attach).image (fun A : {A // A ∈ s} => w A.1 A.2)
        have hW_sub : W ⊆ a := by
          intro x hx
          dsimp only [W] at hx
          rw [Finset.mem_image] at hx
          obtain ⟨A, hA, rfl⟩ := hx
          exact hw_mem A.1 A.2
        have hW_card : W.card ≤ s.card := by
          calc
            W.card ≤ (s.attach).card := by
              dsimp only [W]
              exact Finset.card_image_le
            _ = s.card := by simp
        obtain ⟨J, hWJ, hJa, hJcard⟩ :=
          Finset.exists_subsuperset_card_eq hW_sub hW_card (by
            rw [hcard_a]
            exact hs_le_k)
        have hJ_le_r : J.card ≤ r := by
          rw [hJcard]
          exact hs_le_r
        let Q : Finset (Finset ℕ) := (a.powersetCard r).filter (fun R => J ⊆ R)
        have hQcard : Q.card = Nat.choose (k - s.card) (r - s.card) := by
          have h := Finset.card_filter_powersetCard_subset J a r hJa hJ_le_r
          rw [hcard_a, hJcard] at h
          simpa only [Q] using h
        have hdisj : Disjoint Q U := by
          rw [Finset.disjoint_left]
          intro R hRQ hRU
          dsimp only [Q] at hRQ
          dsimp only [U] at hRU
          rw [Finset.mem_filter] at hRQ
          obtain ⟨_, hJR⟩ := hRQ
          rw [Finset.mem_biUnion] at hRU
          obtain ⟨A, hAs, hRA⟩ := hRU
          rw [Finset.mem_powersetCard] at hRA
          have hxW : w A hAs ∈ W := by
            dsimp only [W]
            rw [Finset.mem_image]
            exact ⟨⟨A, hAs⟩, by simp, rfl⟩
          have hxJ : w A hAs ∈ J := hWJ hxW
          have hxR : w A hAs ∈ R := hJR hxJ
          exact hw_not A hAs (hRA.1 hxR)
        have hshadow_insert : (insert a s).biUnion (fun A => A.powersetCard r) =
            a.powersetCard r ∪ U := by
          dsimp only [U]
          rw [Finset.biUnion_insert]
        have hQ_sub : Q ⊆ a.powersetCard r := by
          intro R hRQ
          dsimp only [Q] at hRQ
          rw [Finset.mem_filter] at hRQ
          exact hRQ.1
        have hQU_sub : Q ∪ U ⊆ (insert a s).biUnion (fun A => A.powersetCard r) := by
          rw [hshadow_insert]
          intro R hR
          rcases Finset.mem_union.mp hR with hRQ | hRU
          · exact Finset.mem_union_left _ (hQ_sub hRQ)
          · exact Finset.mem_union_right _ hRU
        have hbound : Q.card + U.card ≤
            ((insert a s).biUnion (fun A => A.powersetCard r)).card := by
          have h1 := Finset.card_le_card hQU_sub
          rwa [Finset.card_union_of_disjoint hdisj] at h1
        rw [Finset.card_insert_of_notMem ha]
        rw [Finset.sum_range_succ]
        calc
          (∑ j ∈ Finset.range s.card, Nat.choose (k - j) (r - j)) +
              Nat.choose (k - s.card) (r - s.card)
              ≤ U.card + Q.card := Nat.add_le_add ih_sU (le_of_eq hQcard.symm)
          _ = Q.card + U.card := Nat.add_comm _ _
          _ ≤ ((insert a s).biUnion (fun A => A.powersetCard r)).card := hbound
  obtain ⟨C, hCL, hCcard⟩ := Finset.exists_subset_card_eq hmN
  let shadow : Finset (Finset ℕ) := C.biUnion (fun A => A.powersetCard r)
  have hshadow_sub : shadow ⊆ Lr := by
    intro R hR
    dsimp only [shadow] at hR
    rw [Finset.mem_biUnion] at hR
    obtain ⟨A, hAC, hRA⟩ := hR
    have hALk : A ∈ Lk := hCL hAC
    dsimp only [Lk] at hALk
    rw [Finset.mem_filter] at hALk
    obtain ⟨hApow, hAleg⟩ := hALk
    rw [Finset.mem_powersetCard] at hApow
    obtain ⟨hAX, hAcard⟩ := hApow
    rw [Finset.mem_powersetCard] at hRA
    obtain ⟨hRA_sub, hRcard⟩ := hRA
    dsimp only [Lr]
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨fun x hx => hAX (hRA_sub hx), hRcard⟩
    · intro i hiI hFiR
      exact hAleg i hiI (fun x hx => hRA_sub (hFiR hx))
  have hCcard_k : ∀ A ∈ C, A.card = k := by
    intro A hAC
    have hALk : A ∈ Lk := hCL hAC
    dsimp only [Lk] at hALk
    rw [Finset.mem_filter] at hALk
    obtain ⟨hApow, _⟩ := hALk
    rw [Finset.mem_powersetCard] at hApow
    exact hApow.2
  have hlower : (∑ j ∈ Finset.range C.card, Nat.choose (k - j) (r - j)) ≤ shadow.card := by
    have hraw := shadow_card_ge C hCcard_k (by rw [hCcard]; exact hmr)
    simpa only [shadow] using hraw
  rw [← hCcard]
  exact le_trans hlower (Finset.card_le_card hshadow_sub)

