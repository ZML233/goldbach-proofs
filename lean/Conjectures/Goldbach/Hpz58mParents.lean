import Mathlib

theorem Conjectures.Goldbach.Hpz58mParents : (by
  classical
  exact
    ∀ (X : Finset (Finset ℕ)) (n H : ℕ) (L : Finset ℕ → ℕ → ℕ)
        (c : Finset ℕ → ℕ) (p : ℕ → ℕ → ℕ),
      (∀ S ∈ X, c S < n) →
      (∀ t < H, ∀ i < n, 0 < i → p t i < i) →
      let B := fun t i => X.filter (fun S => L S i ≤ t)
      (∑ t ∈ Finset.range H,
        (X.card + (∑ i ∈ Finset.range n, if i = 0 then 0 else (B t i ∩ B t (p t i)).card)
          - ∑ i ∈ Finset.range n, (B t i).card)) ≤ ∑ S ∈ X, L S (c S)) := by
  classical
  intro X n H L c p hc hp B
  let loss (S : Finset ℕ) := L S (c S)
  calc
    _ ≤ ∑ t ∈ Finset.range H, ∑ S ∈ X, if t < loss S then 1 else 0 := by
      refine Finset.sum_le_sum fun t ht => ?_
      let U (k : ℕ) := (Finset.range k).biUnion (B t)
      let overlap (i : ℕ) := if i = 0 then 0 else (B t i ∩ B t (p t i)).card
      -- A parent is already in the union when its child is added.
      have cover (k : ℕ) (hk : k ≤ n) :
          (U k).card + (∑ i ∈ Finset.range k, overlap i) ≤
            ∑ i ∈ Finset.range k, (B t i).card := by
        induction k with
        | zero => simp [U]
        | succ k ih =>
          have prev := ih (by omega)
          have sub : overlap k ≤ (B t k ∩ U k).card := by
            unfold overlap
            split_ifs with h
            · exact Nat.zero_le _
            have hpk := hp t (Finset.mem_range.mp ht) k (by omega) (by omega)
            apply Finset.card_le_card
            intro S hs
            obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hs
            exact Finset.mem_inter.mpr ⟨h₁, Finset.mem_biUnion.mpr
              ⟨p t k, Finset.mem_range.mpr hpk, h₂⟩⟩
          have e : U (k+1) = B t k ∪ U k := by
            unfold U
            rw [Finset.range_add_one, Finset.biUnion_insert]
          rw [e, Finset.sum_range_succ, Finset.sum_range_succ]
          have cnt := Finset.card_union_add_card_inter (B t k) (U k)
          omega
      have good : (X.filter (fun S => ¬ t < loss S)).card ≤ (U n).card := by
        apply Finset.card_le_card
        intro S hs
        obtain ⟨hx, hl⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_biUnion.mpr ⟨c S, Finset.mem_range.mpr (hc S hx),
          Finset.mem_filter.mpr ⟨hx, le_of_not_gt hl⟩⟩
      have part := Finset.card_filter_add_card_filter_not (s := X) (fun S => t < loss S)
      have bound := cover n le_rfl
      rw [← Finset.card_filter]
      change X.card + (∑ i ∈ Finset.range n, overlap i) -
        (∑ i ∈ Finset.range n, (B t i).card) ≤ _
      omega
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [← Finset.card_filter]
      calc
        _ ≤ (Finset.range (loss S)).card := Finset.card_le_card fun i hi =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        _ = _ := Finset.card_range _
