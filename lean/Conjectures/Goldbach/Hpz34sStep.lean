import Mathlib

open Finset

private lemma step_core :
    (by
      classical
      exact
        ∀ (I : Finset ℕ) (Q D : ℕ → Finset ℕ) (F : ℕ → Finset (Finset ℕ)) (k : ℕ),
          (∀ i ∈ I, D i ⊆ Q i ∧ ∀ X ∈ F i, X ⊆ Q i ∧ k ≤ X.card ∧
            ∀ x ∈ Q i, insert x X ∈ F i) →
          (∃ i ∈ I, ∃ X ∈ F i, X.card = k ∧ (D i).Nonempty) →
          let hit := fun i (X : Finset ℕ) => (X ∩ D i).Nonempty
          let m := if ∃ i ∈ I, ∃ X ∈ F i, X.card = k ∧ hit i X then k else k+1
          (∃ i ∈ I, ∃ X ∈ F i, X.card = m ∧ hit i X) ∧
            ∀ i ∈ I, ∀ X ∈ F i, hit i X → m ≤ X.card) := by
  classical
  intro I Q D F k hstruct hex
  intro hit m
  by_cases hA : ∃ i ∈ I, ∃ X ∈ F i, X.card = k ∧ hit i X
  · have hm : m = k := by
      dsimp only [m]
      rw [if_pos hA]
    constructor
    · rcases hA with ⟨i, hi, X, hX, hcard, hhit⟩
      exact ⟨i, hi, X, hX, by rw [hm, hcard], hhit⟩
    · intro i hi X hX hhit
      rw [hm]
      exact ((hstruct i hi).2 X hX).2.1
  · have hm : m = k + 1 := by
      dsimp only [m]
      rw [if_neg hA]
    constructor
    · rcases hex with ⟨i, hi, X0, hX0, hcard0, hDne⟩
      rcases hDne with ⟨d, hdD⟩
      have hdQ : d ∈ Q i := (hstruct i hi).1 hdD
      have hX0p := (hstruct i hi).2 X0 hX0
      have hinsF : insert d X0 ∈ F i := hX0p.2.2 d hdQ
      have hdnot : d ∉ X0 := by
        intro hdX0
        have hhit0 : hit i X0 := ⟨d, Finset.mem_inter.mpr ⟨hdX0, hdD⟩⟩
        exact hA ⟨i, hi, X0, hX0, hcard0, hhit0⟩
      have hcardins : (insert d X0).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hdnot, hcard0]
      have hhitins : hit i (insert d X0) := by
        refine ⟨d, Finset.mem_inter.mpr ⟨?_, hdD⟩⟩
        exact Finset.mem_insert_self d X0
      exact ⟨i, hi, insert d X0, hinsF, by rw [hm, hcardins], hhitins⟩
    · intro i hi X hX hhit
      rw [hm]
      have hkX : k ≤ X.card := ((hstruct i hi).2 X hX).2.1
      have hne : X.card ≠ k := by
        intro hXk
        exact hA ⟨i, hi, X, hX, hXk, hhit⟩
      omega

theorem Conjectures.Goldbach.Hpz34sStep : (by
  classical
  exact
    ∀ (I : Finset ℕ) (Q D : ℕ → Finset ℕ) (F : ℕ → Finset (Finset ℕ)) (k : ℕ),
      (∀ i ∈ I, D i ⊆ Q i ∧ ∀ X ∈ F i, X ⊆ Q i ∧ k ≤ X.card ∧
        ∀ x ∈ Q i, insert x X ∈ F i) →
      (∃ i ∈ I, ∃ X ∈ F i, X.card = k ∧ (D i).Nonempty) →
      let hit := fun i (X : Finset ℕ) => (X ∩ D i).Nonempty
      let m := if ∃ i ∈ I, ∃ X ∈ F i, X.card = k ∧ hit i X then k else k+1
      (∃ i ∈ I, ∃ X ∈ F i, X.card = m ∧ hit i X) ∧
        ∀ i ∈ I, ∀ X ∈ F i, hit i X → m ≤ X.card) := by
  exact step_core
