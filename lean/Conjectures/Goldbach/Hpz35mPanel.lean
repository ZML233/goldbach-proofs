import Mathlib

open Finset

private lemma panel_core :
    (by
      classical
      exact
        ∀ (F G C : Finset (Finset ℕ)) (a b : ℕ),
          C.Nonempty →
          let h := fun X : Finset ℕ => C.sup (fun D => (X ∩ D).card)
          (∀ X ∈ F, ∃ D ∈ C, a ≤ (X ∩ D).card) →
          (∀ Y ∈ G, ∀ D ∈ C, b ≤ (Y \ D).card) →
          ∀ X ∈ F, ∀ Y ∈ G, a+b ≤ h X + (Y.card - h Y) ∧
            h X + (Y.card - h Y) ≤ (X ∪ Y).card) := by
  classical
  intro F G C a b hC
  intro h
  intro hF hG X hXF Y hYG
  obtain ⟨DX, hDXC, hDXeq⟩ := Finset.exists_mem_eq_sup C hC
    (fun D => (X ∩ D).card)
  obtain ⟨DY, hDYC, hDYeq⟩ := Finset.exists_mem_eq_sup C hC
    (fun D => (Y ∩ D).card)
  have hXeq : h X = (X ∩ DX).card := by
    dsimp only [h]
    exact hDXeq
  have hYeq : h Y = (Y ∩ DY).card := by
    dsimp only [h]
    exact hDYeq
  have hYle : h Y ≤ Y.card := by
    rw [hYeq]
    exact Finset.card_le_card Finset.inter_subset_left
  have ha : a ≤ h X := by
    rcases hF X hXF with ⟨D, hDC, hle⟩
    have hsup : (X ∩ D).card ≤ h X := by
      dsimp only [h]
      exact Finset.le_sup (s := C) (f := fun D => (X ∩ D).card) hDC
    omega
  have hb : b ≤ Y.card - h Y := by
    have hb0 : b ≤ (Y \ DY).card := hG Y hYG DY hDYC
    have hsplit : (Y \ DY).card + (Y ∩ DY).card = Y.card :=
      Finset.card_sdiff_add_card_inter Y DY
    rw [hYeq]
    omega
  have hsum : h X + (Y.card - h Y) ≤ (X ∪ Y).card := by
    have hYge : (Y ∩ DX).card ≤ h Y := by
      have hsup := Finset.le_sup (s := C)
        (f := fun D => (Y ∩ D).card) hDXC
      dsimp only [h]
      exact hsup
    have hsubY : Y.card - h Y ≤ (Y \ DX).card := by
      have hsplit := Finset.card_sdiff_add_card_inter Y DX
      omega
    have hstep1 : h X + (Y.card - h Y) ≤
        (X ∩ DX).card + (Y \ DX).card := by
      omega
    have hdis : Disjoint (X ∩ DX) (Y \ DX) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hsub : (X ∩ DX) ∪ (Y \ DX) ⊆ X ∪ Y := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hx1).1)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hx2).1)
    have hcardle : ((X ∩ DX) ∪ (Y \ DX)).card ≤ (X ∪ Y).card :=
      Finset.card_le_card hsub
    have hcardeq := Finset.card_union_of_disjoint hdis
    omega
  exact ⟨add_le_add ha hb, hsum⟩

theorem Conjectures.Goldbach.Hpz35mPanel : (by
  classical
  exact
    ∀ (F G C : Finset (Finset ℕ)) (a b : ℕ),
      C.Nonempty →
      let h := fun X : Finset ℕ => C.sup (fun D => (X ∩ D).card)
      (∀ X ∈ F, ∃ D ∈ C, a ≤ (X ∩ D).card) →
      (∀ Y ∈ G, ∀ D ∈ C, b ≤ (Y \ D).card) →
      ∀ X ∈ F, ∀ Y ∈ G, a+b ≤ h X + (Y.card - h Y) ∧
        h X + (Y.card - h Y) ≤ (X ∪ Y).card) := by
  exact panel_core
