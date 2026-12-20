import Mathlib

theorem Conjectures.Goldbach.Hpz53vBridge : (by
  classical
  exact
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (A B C : Finset (Fin n)),
      Disjoint A B → Disjoint (A.image σ) B → Disjoint B (B.image σ) →
      Disjoint B C → Disjoint (B.image σ) C →
      ((A.image σ) \ C).card +
        (Finset.univ \ (B ∪ B.image σ ∪ A.image σ ∪ C)).card +
        C.card + 2 * B.card = n) := by
  classical
  intro n σ A B C hAB hAσB hBBσ hBC hBσC
  let Aσ : Finset (Fin n) := A.image σ
  let Bσ : Finset (Fin n) := B.image σ
  let T : Finset (Fin n) := B ∪ Bσ ∪ Aσ ∪ C
  have hAσcard : Aσ.card = A.card := Finset.card_image_of_injective A σ.injective
  have hBσcard : Bσ.card = B.card := Finset.card_image_of_injective B σ.injective
  have hAσBσ : Disjoint Aσ Bσ := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_image] at hxA hxB
    rcases hxA with ⟨a, haA, hax⟩
    rcases hxB with ⟨b, hbB, hbx⟩
    have hab : a = b := σ.injective (hax.trans hbx.symm)
    subst b
    exact (Finset.disjoint_left.mp hAB haA) hbB
  have hAC_B : Disjoint (Aσ ∪ C) B := by
    rw [Finset.disjoint_union_left]
    constructor
    · simpa [Aσ] using hAσB
    · exact hBC.symm
  have hAC_Bσ : Disjoint (Aσ ∪ C) Bσ := by
    rw [Finset.disjoint_union_left]
    constructor
    · exact hAσBσ
    · exact hBσC.symm
  have hACcard : (Aσ ∪ C).card = (Aσ \ C).card + C.card := by
    have hsub : C ⊆ Aσ ∪ C := Finset.subset_union_right
    have h := (Finset.card_sdiff_add_card_eq_card hsub).symm
    have hsd : (Aσ ∪ C) \ C = Aσ \ C := by ext x; simp [Finset.mem_union]
    rw [hsd] at h
    exact h
  have hTcard : T.card = (Aσ ∪ C).card + B.card + Bσ.card := by
    have hTU : T = (Aσ ∪ C) ∪ B ∪ Bσ := by
      ext x
      simp [T, Aσ, Bσ, or_assoc, or_left_comm, or_comm]
    rw [hTU]
    have hd1 : Disjoint ((Aσ ∪ C) ∪ B) Bσ := by
      rw [Finset.disjoint_union_left]
      exact ⟨hAC_Bσ, hBBσ⟩
    have hd2 : Disjoint (Aσ ∪ C) B := hAC_B
    rw [Finset.card_union_of_disjoint hd1]
    rw [Finset.card_union_of_disjoint hd2]
  have hUniv : (Finset.univ : Finset (Fin n)).card = ((Finset.univ : Finset (Fin n)) \ T).card + T.card := by
    exact (Finset.card_sdiff_add_card_eq_card (show T ⊆ (Finset.univ : Finset (Fin n)) by intro x hx; simp)).symm
  have hfin : (Finset.univ : Finset (Fin n)).card = n := by simp
  change (Aσ \ C).card + ((Finset.univ : Finset (Fin n)) \ T).card + C.card + 2 * B.card = n
  have hmain : (Aσ \ C).card + ((Finset.univ : Finset (Fin n)) \ T).card + C.card + 2 * B.card =
      (Finset.univ : Finset (Fin n)).card := by
    rw [hUniv, hTcard]
    rw [hBσcard, hACcard]
    omega
  omega
