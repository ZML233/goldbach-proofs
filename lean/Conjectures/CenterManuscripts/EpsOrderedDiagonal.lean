import Mathlib

theorem Conjectures.CenterManuscripts.EpsOrderedDiagonal :
    (by
  classical
  exact ∀ (N : ℕ) (f : ℕ → ℕ),
    (let I := Finset.Icc 1 N;
     let D := (I ×ˢ I).filter (fun p => f p.1 = f p.2);
     D.card = N + 2*(D.filter (fun p => p.1 < p.2)).card)) := by
  classical
  intro N f
  dsimp only
  let I := Finset.Icc 1 N
  let D := (I ×ˢ I).filter (fun p => f p.1 = f p.2)
  let H := D.filter (fun p => p.1 < p.2)
  let K := D.filter (fun p => p.2 < p.1)
  have hdiag : D.filter (fun p => p.1 = p.2) = I.diag := by
    ext p
    rcases p with ⟨a, b⟩
    constructor
    · intro hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_diag, D] at hp ⊢
      exact ⟨hp.1.1.1, hp.2⟩
    · intro hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_diag, D] at hp ⊢
      rcases hp with ⟨ha, hEq⟩
      subst b
      simp [ha]
  have hHK : D.filter (fun p => ¬ p.1 = p.2) = H ∪ K := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, H, K]
    constructor
    · rintro ⟨hp, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
    · rintro (⟨hp, hlt⟩ | ⟨hp, hgt⟩)
      · exact ⟨hp, by omega⟩
      · exact ⟨hp, by omega⟩
  have hdisj : Disjoint H K := by
    rw [Finset.disjoint_left]
    intro p hp hk
    simp only [Finset.mem_filter, H, K] at hp hk
    omega
  have hKcard : K.card = H.card := by
    refine Finset.card_equiv (Equiv.prodComm ℕ ℕ) ?_
    intro p
    change p ∈ K ↔ (p.2, p.1) ∈ H
    simp only [Finset.mem_filter, H, K, D, Finset.mem_product]
    constructor <;> rintro ⟨⟨⟨ha, hb⟩, heq⟩, hlt⟩
    · exact ⟨⟨⟨hb, ha⟩, heq.symm⟩, hlt⟩
    · exact ⟨⟨⟨hb, ha⟩, heq.symm⟩, hlt⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := D) (p := fun p : ℕ × ℕ => p.1 = p.2)
  have hresult : D.card = N + 2 * H.card := by
    rw [← hsplit, hdiag, Finset.diag_card, hHK, Finset.card_union_of_disjoint hdisj,
      hKcard]
    simp [I, two_mul]
  change D.card = N + 2 * (D.filter (fun p => p.1 < p.2)).card
  exact hresult
