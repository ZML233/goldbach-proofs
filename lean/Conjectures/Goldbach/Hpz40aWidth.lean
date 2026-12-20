import Mathlib

theorem Conjectures.Goldbach.Hpz40aWidth : (by
  classical
  exact
    ∀ (B : ℕ → ℕ) (h : ℕ),
      (∀ i : ℕ, 0 < i → B (2*i) + B (2*i+1) ≤ B i) →
      let L := fun d : ℕ => Finset.Ico (2^d : ℕ) (2^(d+1))
      let R := fun d => ∑ i ∈ L d, (B i - (B (2*i) + B (2*i+1)))
      (∑ d ∈ Finset.range h, ((L d).filter (fun i => 0 < B i)).card) ≤
        ∑ d ∈ Finset.range h, min (2^d) (B 1 - ∑ j ∈ Finset.range d, R j)) := by
  classical
  intro B h hb L R
  have step (d : ℕ) : (∑ i ∈ L (d+1), B i) + R d = ∑ i ∈ L d, B i := by
    have eq : L (d+1) = (L d).image (fun i => 2*i) ∪ (L d).image (fun i => 2*i+1) := by
      ext i
      simp only [L, Finset.mem_Ico, Finset.mem_union, Finset.mem_image, pow_succ]
      constructor
      · intro hi
        by_cases e : 2*(i/2) = i
        · exact Or.inl ⟨i/2,by omega,e⟩
        · exact Or.inr ⟨i/2,by omega,by omega⟩
      · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) <;> omega
    have dis : Disjoint ((L d).image (fun i => 2*i)) ((L d).image (fun i => 2*i+1)) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image]
      rintro _ ⟨i,_,rfl⟩ ⟨j,_,he⟩
      omega
    rw [eq, Finset.sum_union dis, Finset.sum_image (by intro i _ j _ he; dsimp at he; omega),
      Finset.sum_image (by intro i _ j _ he; dsimp at he; omega)]
    unfold R
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => Nat.add_sub_of_le
      (hb i (lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^d) (Finset.mem_Ico.mp hi).1))
  have tot (d : ℕ) : (∑ i ∈ L d, B i) + ∑ j ∈ Finset.range d, R j = B 1 := by
    induction d with
    | zero => simp [L, show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide]
    | succ d ih =>
      rw [Finset.sum_range_succ]
      have := step d
      omega
  refine Finset.sum_le_sum fun d _ => le_min ?_ ?_
  · apply (Finset.card_filter_le _ _).trans
    simp only [L, Nat.card_Ico, pow_succ]
    omega
  · have h₁ : ((L d).filter (fun i => 0 < B i)).card ≤ ∑ i ∈ L d, B i := by
      rw [Finset.card_filter]
      exact Finset.sum_le_sum fun i _ => by split <;> omega
    have := tot d
    omega
