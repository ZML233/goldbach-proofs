import Mathlib

theorem Conjectures.Goldbach.Hpz37mClamp : (by
  classical
  exact
    ∀ (G : Finset (Finset ℕ)) (X L U : Finset ℕ) (h : G.Nonempty), L ⊆ U →
      let v := fun D : Finset ℕ =>
        G.inf' h (fun Y => (D ∪ Y).card) - (D \ X).card
      let D := L ∪ (X ∩ U)
      v D = (X ∩ D).card + G.inf' h (fun Y => (Y \ D).card) ∧
        ∀ E : Finset ℕ, L ⊆ E → E ⊆ U → v E ≤ v D) := by
  classical
  intro G X L U h hLU v D
  have aux (E : Finset ℕ) :
      v E = (X ∩ E).card + G.inf' h (fun Y => (Y \ E).card) := by
    dsimp [v]
    obtain ⟨A,ha,ea⟩ := Finset.exists_mem_eq_inf' h (fun Y => (E ∪ Y).card)
    obtain ⟨B,hb,eb⟩ := Finset.exists_mem_eq_inf' h (fun Y => (Y \ E).card)
    have ka : (E ∪ A).card ≤ (E ∪ B).card := ea ▸ Finset.inf'_le (fun Y => (E ∪ Y).card) hb
    have kb : (B \ E).card ≤ (A \ E).card := eb ▸ Finset.inf'_le (fun Y => (Y \ E).card) ha
    have u (Y : Finset ℕ) : (Y \ E).card + E.card = (E ∪ Y).card := by
      rw [Finset.card_sdiff_add_card,Finset.union_comm]
    have w := Finset.card_sdiff_add_card_inter E X
    rw [Finset.inter_comm] at w
    rw [ea,eb]
    have ua := u A
    have ub := u B
    omega
  refine ⟨aux D, ?_⟩
  intro E he hu
  rw [aux E,aux D]
  obtain ⟨Y,hy,ey⟩ := Finset.exists_mem_eq_inf' h (fun Y => (Y \ D).card)
  rw [ey]
  refine le_trans (Nat.add_le_add_left (Finset.inf'_le (fun T => (T \ E).card) hy) _) ?_
  have eq (V : Finset ℕ) : (X ∩ V).card + (Y \ V).card = (X ∩ V ∪ Y \ V).card := by
    rw [Finset.card_union_of_disjoint]
    simp only [Finset.disjoint_left,Finset.mem_inter,Finset.mem_sdiff]
    grind
  rw [eq E,eq D]
  apply Finset.card_le_card
  dsimp [D]
  simp only [Finset.subset_iff,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff] at he hu ⊢
  grind
