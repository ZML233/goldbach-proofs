import Mathlib

theorem Conjectures.ArxivProblems.CoverTwospans : (∀ n : ℕ,
letI := Classical.propDecidable
let rk := fun r : Finset (Fin n) → ℕ =>
 (∀ X Y, X ⊆ Y → r X ≤ r Y) ∧ (∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
let cl := fun (r : Finset (Fin n) → ℕ) (X : Finset (Fin n)) => Finset.univ.filter (fun i => r (insert i X) = r X)
∀ r s, rk r → rk s → ∀ A B F, F ⊆ cl r A ∪ cl s B →
(∀ X ⊆ F, r X = X.card ∧ s X = X.card) → F.card ≤ r A + s B) := by
  classical
  intro n
  dsimp only
  letI : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  letI := Classical.propDecidable
  intro r s hr hs A B F hF hfree
  have span (p : Finset (Fin n) → ℕ)
      (mp : ∀ X Y, X ⊆ Y → p X ≤ p Y)
      (sub : ∀ X Y, p (X ∪ Y) + p (X ∩ Y) ≤ p X + p Y)
      (D Y : Finset (Fin n)) (h : ∀ i ∈ Y, p (insert i D) = p D) :
      p Y ≤ p D := by
    have aux : p (D ∪ Y) ≤ p D := by
      induction Y using Finset.induction_on with
      | empty => simp
      | @insert a Y _ ih =>
        have e := h a (Finset.mem_insert_self ..)
        have hi := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
        have hm := sub (D ∪ Y) (insert a D)
        have hx : D ⊆ (D ∪ Y) ∩ insert a D := by
          intro x hx
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, Finset.mem_insert_of_mem hx⟩
        have hu : D ∪ insert a Y ⊆ (D ∪ Y) ∪ insert a D := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_insert] at *
          tauto
        have h₁ := mp _ _ hx
        have h₂ := mp _ _ hu
        exact Nat.le_of_add_le_add_right ((Nat.add_le_add h₂ h₁).trans
          (hm.trans (Nat.add_le_add hi e.le)))
    exact (mp _ _ Finset.subset_union_right).trans aux
  let R := Finset.univ.filter (fun i => r (insert i A) = r A)
  let S := Finset.univ.filter (fun i => s (insert i B) = s B)
  have hR : (F ∩ R).card ≤ r A := by
    rw [← (hfree (F ∩ R) Finset.inter_subset_left).1]
    exact span r hr.1 hr.2 A _ (fun i hi => (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2)
  have hS : (F ∩ S).card ≤ s B := by
    rw [← (hfree (F ∩ S) Finset.inter_subset_left).2]
    exact span s hs.1 hs.2 B _ (fun i hi => (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2)
  have hc : F ⊆ (F ∩ R) ∪ (F ∩ S) := by
    intro x hx
    rcases Finset.mem_union.mp (hF hx) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,h⟩)
  exact (Finset.card_le_card hc).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hR hS))

