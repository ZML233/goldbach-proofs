import Mathlib

theorem Conjectures.Goldbach.Hpz69aIntersection : (by
  classical
  exact
    ∀ (n t : ℕ) (U : Finset ℕ) (A : Fin n → Finset ℕ) (w : Fin n → ℚ) (c : Finset ℕ → ℚ),
      (∀ i, A i ⊆ U ∧ 0 ≤ w i) → (∑ i, w i) = 1 →
      let M := fun S : Finset ℕ => ∑ i, if S ⊆ A i then w i else 0
      let X := fun f : Fin t → Fin n => U.filter fun a => ∀ i, a ∈ A (f i)
      (∑ f : Fin t → Fin n, (∏ i, w (f i)) * ∑ S ∈ (X f).powerset, c S) =
        ∑ S ∈ U.powerset, c S * (M S)^t) := by
  classical
  intro n t U A w c hA hw
  dsimp only
  let M : Finset ℕ → ℚ := fun S => ∑ i : Fin n, if S ⊆ A i then w i else 0
  let X : (Fin t → Fin n) → Finset ℕ := fun f => U.filter (fun a => ∀ i : Fin t, a ∈ A (f i))
  change (∑ f : Fin t → Fin n, (∏ i : Fin t, w (f i)) * ∑ S ∈ (X f).powerset, c S) =
    ∑ S ∈ U.powerset, c S * (M S)^t
  have hXsub : ∀ f : Fin t → Fin n, X f ⊆ U := by
    intro f
    exact Finset.filter_subset _ _
  have hpowerset_eq : ∀ f : Fin t → Fin n,
      (X f).powerset = U.powerset.filter (fun S => S ⊆ X f) := by
    intro f
    ext S
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.trans (hXsub f), h⟩
    · rintro ⟨-, h⟩
      exact h
  have hStep1 : ∀ f : Fin t → Fin n,
      ∑ S ∈ (X f).powerset, c S = ∑ S ∈ U.powerset, (if S ⊆ X f then c S else 0) := by
    intro f
    rw [hpowerset_eq f, Finset.sum_filter]
  calc (∑ f : Fin t → Fin n, (∏ i : Fin t, w (f i)) * ∑ S ∈ (X f).powerset, c S)
      = ∑ f : Fin t → Fin n, ∑ S ∈ U.powerset,
          (if S ⊆ X f then (∏ i : Fin t, w (f i)) * c S else 0) := by
        apply Finset.sum_congr rfl
        intro f hf
        rw [hStep1 f, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        by_cases h : S ⊆ X f <;> simp [h]
    _ = ∑ S ∈ U.powerset, ∑ f : Fin t → Fin n,
          (if S ⊆ X f then (∏ i : Fin t, w (f i)) * c S else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ S ∈ U.powerset, c S * (M S)^t := by
        apply Finset.sum_congr rfl
        intro S hS
        have hSP : S ⊆ U := Finset.mem_powerset.mp hS
        have hcond : ∀ f : Fin t → Fin n, (S ⊆ X f ↔ ∀ i : Fin t, S ⊆ A (f i)) := by
          intro f
          constructor
          · intro h i a ha
            have haX : a ∈ X f := h ha
            exact (Finset.mem_filter.mp haX).2 i
          · intro h a ha
            simp only [X, Finset.mem_filter]
            exact ⟨hSP ha, fun i => h i ha⟩
        have h1 : ∀ f : Fin t → Fin n,
            (if S ⊆ X f then (∏ i : Fin t, w (f i)) * c S else 0)
            = (∏ i : Fin t, (if S ⊆ A (f i) then w (f i) else 0)) * c S := by
          intro f
          by_cases h : S ⊆ X f
          · have h' : ∀ i : Fin t, S ⊆ A (f i) := (hcond f).mp h
            simp [h, h']
          · have hnot : ¬ ∀ i : Fin t, S ⊆ A (f i) := fun hh => h ((hcond f).mpr hh)
            rw [if_neg h]
            have hex : ∃ i : Fin t, ¬ S ⊆ A (f i) := not_forall.mp hnot
            obtain ⟨i, hi⟩ := hex
            have hzero : (∏ i' : Fin t, (if S ⊆ A (f i') then w (f i') else 0)) = 0 := by
              apply Finset.prod_eq_zero (Finset.mem_univ i)
              simp [hi]
            rw [hzero, zero_mul]
        calc ∑ f : Fin t → Fin n, (if S ⊆ X f then (∏ i : Fin t, w (f i)) * c S else 0)
            = ∑ f : Fin t → Fin n,
                (∏ i : Fin t, (if S ⊆ A (f i) then w (f i) else 0)) * c S := by
              apply Finset.sum_congr rfl
              intro f hf
              exact h1 f
          _ = (∑ f : Fin t → Fin n, ∏ i : Fin t, (if S ⊆ A (f i) then w (f i) else 0)) * c S := by
              rw [Finset.sum_mul]
          _ = (M S)^t * c S := by
              have hp := Fintype.sum_pow (fun j : Fin n => if S ⊆ A j then w j else 0) t
              rw [← hp]
          _ = c S * (M S)^t := by ring
