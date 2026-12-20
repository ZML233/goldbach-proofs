import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Hpy25sOrderWall : (by
  classical
  exact
    ∀ (X : Finset ℕ) (c : Finset ℕ → ℕ) (b : ℕ), c ∅ ≤ b →
      let step := fun (A B : Finset ℕ) => ∃ x ∈ X \ A, B = insert x A
      ((¬ ∃ P : ℕ → Finset ℕ, P 0 = ∅ ∧ P X.card = X ∧
        ∀ i < X.card, step (P i) (P (i+1)) ∧ c (P (i+1)) ≤ b) ↔
       (∃ F ⊆ X.powerset, ∅ ∈ F ∧ X ∉ F ∧
        ∀ A ∈ F, ∀ B, step A B → B ∉ F → b < c B))) := by
  classical
  intro X c b _ step
  let reach := fun A : Finset ℕ => ∃ P : ℕ → Finset ℕ, P 0 = ∅ ∧ P A.card = A ∧
    ∀ i < A.card, step (P i) (P (i+1)) ∧ c (P (i+1)) ≤ b
  constructor
  · intro hn
    refine ⟨X.powerset.filter reach, Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
      exact ⟨fun _ => ∅, rfl, rfl, fun i hi => False.elim (Nat.not_lt_zero i (by rw [Finset.card_empty] at hi; exact hi))⟩
    · exact fun h => hn (Finset.mem_filter.mp h).2
    · intro A ha B hs hno
      obtain ⟨hx, P, h0, hend, hp⟩ := Finset.mem_filter.mp ha
      obtain ⟨x, hx', rfl⟩ := hs
      obtain ⟨hxX, hxa⟩ := Finset.mem_sdiff.mp hx'
      by_contra h
      have hc : c (insert x A) ≤ b := Nat.le_of_not_lt h
      apply hno
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_iff.mpr ⟨hxX, Finset.mem_powerset.mp hx⟩), ?_⟩
      let R := fun i => if i ≤ A.card then P i else insert x A
      have he : (insert x A).card = A.card + 1 := Finset.card_insert_of_notMem hxa
      refine ⟨R, by simp [R,h0], by simp [R,he], ?_⟩
      intro i hi
      rw [he] at hi
      by_cases hl : i < A.card
      · dsimp only [R]
        rw [if_pos hl.le, if_pos (show i+1 ≤ A.card from hl)]
        exact hp i hl
      · have eq : i = A.card := by omega
        subst i
        have he' : R A.card = A := by simp [R,hend]
        have he'' : R (A.card+1) = insert x A := by simp [R]
        rw [he', he'']
        exact ⟨⟨x,hx',rfl⟩,hc⟩
  · rintro ⟨F, _, h0, hx, hw⟩ ⟨P, p0, pend, hp⟩
    have aux (i : ℕ) (hi : i ≤ X.card) : P i ∈ F := by
      induction i with
      | zero => rwa [p0]
      | succ i ih =>
        have hstep := hp i hi
        by_contra hn
        exact (not_lt_of_ge hstep.2) (hw (P i) (ih (by omega)) _ hstep.1 hn)
    exact hx (pend ▸ aux X.card le_rfl)
