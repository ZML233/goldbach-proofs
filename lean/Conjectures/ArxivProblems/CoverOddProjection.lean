import Mathlib

theorem Conjectures.ArxivProblems.CoverOddProjection : (∀ (G : Type) [Fintype G] [DecidableEq G] [AddCommGroup G],
∀ (H : Type) [Fintype H] [DecidableEq H] [AddCommGroup H],
∀ f : G →+ H, Function.Surjective f → (∀ a : H, a + a = 0) →
∀ m : ℕ, Odd m → ∀ s : H,
let A := (Finset.univ : Finset G).powersetCard m
(A.filter (fun X => (∑ x ∈ X, f x) = s)).card * Fintype.card H =
  (Fintype.card G).choose m) := by
  intro G _ _ _ H _ _ _ f hf h2 m hm s A
  have hodd_nsmul : ∀ a : H, m • a = a := by
    intro a
    obtain ⟨k, rfl⟩ := hm
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h1, add_nsmul, ih, two_nsmul, h2 a, add_zero]
  have hfiber_eq : ∀ t : H,
      (A.filter (fun X => (∑ x ∈ X, f x) = t)).card =
      (A.filter (fun X => (∑ x ∈ X, f x) = s)).card := by
    intro t
    obtain ⟨g, hg⟩ := hf (s - t)
    apply Finset.card_bij (fun X _ => X.image (· + g))
    · intro X hX
      rw [Finset.mem_filter] at hX ⊢
      have hX_card : X.card = m := (Finset.mem_powersetCard.mp hX.1).2
      have hinj : Function.Injective (fun x : G => x + g) := add_left_injective g
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective X hinj, hX_card]
      · rw [Finset.sum_image (fun x _ y _ h => hinj h)]
        simp_rw [map_add, Finset.sum_add_distrib, Finset.sum_const, hX_card, hodd_nsmul,
          hX.2, hg, add_sub_cancel]
    · intro X₁ _ X₂ _ heq
      have hinj : Function.Injective (fun x : G => x + g) := add_left_injective g
      ext x
      have hmem := Finset.ext_iff.mp heq (x + g)
      simp only [Finset.mem_image] at hmem
      constructor
      · intro hx
        obtain ⟨y, hy, hyx⟩ := hmem.mp ⟨x, hx, rfl⟩
        rwa [hinj hyx] at hy
      · intro hx
        obtain ⟨y, hy, hyx⟩ := hmem.mpr ⟨x, hx, rfl⟩
        rwa [hinj hyx] at hy
    · intro Y hY
      rw [Finset.mem_filter] at hY
      have hY_card : Y.card = m := (Finset.mem_powersetCard.mp hY.1).2
      have hinj : Function.Injective (fun x : G => x + (-g)) := add_left_injective (-g)
      refine ⟨Y.image (· + (-g)), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective Y hinj, hY_card]
        · rw [Finset.sum_image (fun x _ y _ h => hinj h)]
          simp_rw [map_add, Finset.sum_add_distrib, Finset.sum_const, hY_card, hodd_nsmul,
            hY.2, map_neg, hg]
          abel
      · ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          simpa using hz
        · intro hy
          exact ⟨y + (-g), ⟨y, hy, rfl⟩, by simp⟩
  have hsum : A.card = ∑ t : H, (A.filter (fun X => (∑ x ∈ X, f x) = t)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  simp_rw [hfiber_eq] at hsum
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum
  rw [← hsum]
  simp [A, Finset.card_powersetCard]
