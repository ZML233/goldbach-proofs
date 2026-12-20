import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz35sBand : (by
  classical
  exact
    ∀ (Q M N : Finset ℕ) (A : ℕ → Finset ℕ) (b : ℕ),
      let ok := fun (T X : Finset ℕ) => ∀ t ∈ T, (X ∩ A t).Nonempty
      let C := Q.powerset.filter (fun X : Finset ℕ => X.card ≤ b ∧ ok M X ∧
        ∀ Y ⊆ X, ok M Y → X = Y)
      (∀ X ⊆ Q, X.card ≤ b → ok M X → ∃ Y ∈ C, Y ⊆ X ∧ ∀ Z : Finset ℕ, Y ⊆ Z → ok M Z) ∧
      (∀ X ⊆ Q, X.card ≤ b → (ok (M ∪ N) X ↔ (ok N X ∧ ∃ Y ∈ C, Y ⊆ X)))) := by
  classical
  intro Q M N A b
  dsimp only
  let ok : Finset ℕ → Finset ℕ → Prop := fun T X => ∀ t ∈ T, (X ∩ A t).Nonempty
  let C : Finset (Finset ℕ) := Q.powerset.filter (fun X =>
    X.card ≤ b ∧ ok M X ∧ ∀ Y ⊆ X, ok M Y → X = Y)
  change (∀ X ⊆ Q, X.card ≤ b → ok M X →
      ∃ Y ∈ C, Y ⊆ X ∧ ∀ Z : Finset ℕ, Y ⊆ Z → ok M Z) ∧
    (∀ X ⊆ Q, X.card ≤ b → (ok (M ∪ N) X ↔ (ok N X ∧ ∃ Y ∈ C, Y ⊆ X)))
  have hexmin : ∀ X ⊆ Q, X.card ≤ b → ok M X →
      ∃ Y ⊆ X, ok M Y ∧ ∀ Z ⊆ Y, ok M Z → Z = Y := by
    intro X hXQ hXb hXok
    let S : Finset (Finset ℕ) := X.powerset.filter (fun Y => ok M Y)
    have hSne : S.Nonempty := by
      refine ⟨X, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨subset_rfl, hXok⟩
    let nmem : (S.image Finset.card).Nonempty := hSne.image Finset.card
    let m : ℕ := (S.image Finset.card).min' nmem
    have hm_mem : m ∈ S.image Finset.card := Finset.min'_mem _ _
    obtain ⟨Y, hYS, hYm⟩ := Finset.mem_image.1 hm_mem
    have hYsub : Y ⊆ X := by
      exact (Finset.mem_powerset.1 (Finset.mem_filter.1 hYS).1)
    have hYok : ok M Y := (Finset.mem_filter.1 hYS).2
    refine ⟨Y, hYsub, hYok, ?_⟩
    intro Z hZY hZok
    have hZS : Z ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨subset_trans hZY hYsub, hZok⟩
    have hZmem : Z.card ∈ S.image Finset.card := Finset.mem_image.2 ⟨Z, hZS, rfl⟩
    have hle : m ≤ Z.card := Finset.min'_le _ _ hZmem
    have hYcard : Y.card = m := hYm
    have hYZcard : Y.card ≤ Z.card := by omega
    exact Finset.eq_of_subset_of_card_le hZY hYZcard
  have hpart1 : ∀ X ⊆ Q, X.card ≤ b → ok M X →
      ∃ Y ∈ C, Y ⊆ X ∧ ∀ Z : Finset ℕ, Y ⊆ Z → ok M Z := by
    intro X hXQ hXb hXok
    obtain ⟨Y, hYX, hYok, hYmin⟩ := hexmin X hXQ hXb hXok
    have hYQ : Y ⊆ Q := subset_trans hYX hXQ
    have hYb : Y.card ≤ b := le_trans (Finset.card_le_card hYX) hXb
    refine ⟨Y, ?_, hYX, ?_⟩
    · simp only [C, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hYQ, hYb, hYok, ?_⟩
      intro W hWY hWok
      exact (hYmin W hWY hWok).symm
    · intro Z hYZ t ht
      obtain ⟨z, hz⟩ := hYok t ht
      exact ⟨z, Finset.mem_inter.2 ⟨hYZ (Finset.mem_inter.1 hz).1,
        (Finset.mem_inter.1 hz).2⟩⟩
  constructor
  · exact hpart1
  · intro X hXQ hXb
    constructor
    · intro hMN
      have hM : ok M X := by
        intro t ht
        exact hMN t (Finset.mem_union.2 (Or.inl ht))
      have hN : ok N X := by
        intro t ht
        exact hMN t (Finset.mem_union.2 (Or.inr ht))
      obtain ⟨Y, hYC, hYX, _⟩ := hpart1 X hXQ hXb hM
      exact ⟨hN, Y, hYC, hYX⟩
    · rintro ⟨hN, Y, hYC, hYX⟩
      have hYok : ok M Y := by
        have h := (Finset.mem_filter.1 hYC).2
        exact h.2.1
      have hM : ok M X := by
        intro t ht
        obtain ⟨z, hz⟩ := hYok t ht
        exact ⟨z, Finset.mem_inter.2 ⟨hYX (Finset.mem_inter.1 hz).1,
          (Finset.mem_inter.1 hz).2⟩⟩
      intro t ht
      rcases Finset.mem_union.1 ht with htM | htN
      · exact hM t htM
      · exact hN t htN
