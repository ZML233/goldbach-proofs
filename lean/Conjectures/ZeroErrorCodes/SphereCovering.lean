import Mathlib

theorem Conjectures.ZeroErrorCodes.SphereCovering : (by
  classical
  exact
    let dist : (n q : ℕ) → (Fin n → Fin q) → (Fin n → Fin q) → ℕ :=
      fun n q x y => (Finset.univ.filter (fun i => x i ≠ y i)).card
    let Covers : (n q : ℕ) → Finset (Fin n → Fin q) → Prop :=
      fun n q C => ∀ x : Fin n → Fin q, ∃ c ∈ C, dist n q x c ≤ 1
    ∀ (n q : ℕ) (C : Finset (Fin n → Fin q)), Covers n q C → q ^ n ≤ C.card * (1 + n * (q - 1))) := by
  intro dist Covers n q C hC
  classical
  let E (c : Fin n → Fin q) (i : Fin n) :=
    (Finset.univ.erase (c i)).image (fun v => Function.update c i v)
  let B (c : Fin n → Fin q) := insert c (Finset.univ.biUnion (E c))
  have size (c : Fin n → Fin q) : (B c).card ≤ 1 + n * (q - 1) := by
    have hE (i : Fin n) : (E c i).card ≤ q - 1 := by
      unfold E
      exact Finset.card_image_le.trans (by simp)
    unfold B
    rw [Nat.add_comm]
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply Finset.card_biUnion_le.trans
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hE i))
  have sub : (Finset.univ : Finset (Fin n → Fin q)) ⊆ C.biUnion B := by
    intro x _
    obtain ⟨c, hc, hd⟩ := hC x
    refine Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩
    apply Finset.mem_insert.mpr
    by_cases he : x = c
    · exact Or.inl he
    right
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨x i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, ?_⟩⟩
    funext j
    by_cases h : j = i
    · subst j
      simp
    rw [Function.update_of_ne h]
    by_contra hj
    apply h
    exact Finset.card_le_one.mp hd j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hj⟩)
      i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun c _ => size c)))
  simpa [Fintype.card_fun] using h
