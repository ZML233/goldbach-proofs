import Mathlib

theorem Conjectures.Goldbach.Hpz83sBasins : (by
  classical
  exact
    ∀ (n : ℕ) (E : Fin n → Finset ℕ) (R : Finset (Fin n)) (f : Fin n → ℕ),
      (∀ S : Finset (Fin n), 2*S.card ≤ (S.biUnion E).card) →
      Set.InjOn f (↑(Finset.univ \ R) : Set (Fin n)) →
      (∀ i, i ∉ R → f i ∈ E i) →
      ∃ (C : Fin n → Finset (Fin n)) (B : Fin n → Finset ℕ),
        (∀ i, B i ⊆ E i ∧ (B i).card = 2) ∧
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
        (∀ r ∈ R, C r ∩ R = {r}) ∧
        (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (C r) (C s)) ∧
        ∀ r ∈ R, ∀ i ∈ C r, ∀ j, j ∉ R → f j ∈ B i → j ∈ C r) := by
  classical
  intro n E R f hHall _ _
  have hH : ∀ S : Finset (Fin n × Bool), S.card ≤ (S.biUnion fun p => E p.1).card := by
    intro S
    have h1 : (S.biUnion fun p => E p.1) = (S.image Prod.fst).biUnion E := by
      rw [Finset.image_biUnion]
    have h2 : S.card ≤ 2 * (S.image Prod.fst).card := by
      have hsub : S ⊆ (S.image Prod.fst) ×ˢ (Finset.univ : Finset Bool) := by
        intro p hp
        rw [Finset.mem_product]
        exact ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_product] at h3
      have hb : (Finset.univ : Finset Bool).card = 2 := by decide
      rw [hb] at h3
      omega
    rw [h1]
    exact le_trans h2 (hHall _)
  obtain ⟨g, hginj, hg⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun p : Fin n × Bool => E p.1)).mp hH
  let B : Fin n → Finset ℕ := fun i => {g (i, false), g (i, true)}
  let step : Fin n → Fin n → Prop := fun i j => j ∉ R ∧ f j ∈ B i
  have hBdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      · have h4 := hginj (hx.symm.trans hy)
        simp only [Prod.mk.injEq] at h4
        exact hij h4.1
  have hpar : ∀ b d c, step b c → step d c → b = d := by
    intro b d c h1 h2
    by_contra hne
    exact (Finset.disjoint_left.mp (hBdisj b d hne)) h1.2 h2.2
  have huniq : ∀ r s i, r ∈ R → s ∈ R → Relation.ReflTransGen step r i →
      Relation.ReflTransGen step s i → r = s := by
    intro r s i hr hs h1
    induction h1 with
    | refl =>
      intro h2
      rcases Relation.ReflTransGen.cases_tail h2 with h | ⟨c, _, hc⟩
      · exact h
      · exact absurd hr hc.1
    | tail hab hbc ih =>
      intro h2
      rcases Relation.ReflTransGen.cases_tail h2 with h | ⟨d, hd, hdc⟩
      · subst h
        exact absurd hs hbc.1
      · have h5 := hpar _ _ _ hbc hdc
        subst h5
        exact ih hd
  refine ⟨fun r => Finset.univ.filter (fun i => Relation.ReflTransGen step r i), B,
    ?_, hBdisj, ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro x hx
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hg (i, false)
      · exact hg (i, true)
    · apply Finset.card_pair
      intro h
      have h4 := hginj h
      simp at h4
  · intro r hr
    ext i
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h, hi⟩
      rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, _, hc⟩
      · exact h
      · exact absurd hi hc.1
    · rintro rfl
      exact ⟨Relation.ReflTransGen.refl, hr⟩
  · intro r hr s hs hne
    rw [Finset.disjoint_left]
    intro i hi hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi2
    exact hne (huniq r s i hr hs hi hi2)
  · intro r hr i hi j hj hfj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.tail ⟨hj, hfj⟩
