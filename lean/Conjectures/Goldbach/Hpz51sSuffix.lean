import Mathlib

theorem Conjectures.Goldbach.Hpz51sSuffix : (by
  classical
  exact
    ∀ (n : ℕ) (A : ℕ → Set ℝ) (r : ℕ → ℝ),
      (A n).Nonempty → Monotone r →
      (∀ i ≤ n, 0 ≤ r i ∧ ∀ x ∈ A i, ∀ y ∈ A i, |x-y| ≤ 2*r i) →
      let fit := fun j (x : ℝ) => ∀ i : ℕ, j ≤ i → i ≤ n → x ∈ A i
      ∃ k ≤ n, ∃ y : ℝ, fit k y ∧
        ∀ j ≤ n, ∀ x : ℝ, fit j x → k ≤ j ∧ |y-x| ≤ 2*r j) := by
  classical
  intro n A r nonempty _monotone diameter fit
  obtain ⟨z,hz⟩ := nonempty
  have hn : ∃ y, fit n y := by
    refine ⟨z, fun i hni hin => ?_⟩
    have h : i = n := le_antisymm hin hni
    simpa only [h] using hz
  have hex : ∃ j, ∃ y, fit j y := ⟨n,hn⟩
  let k := Nat.find hex
  have hkn : k ≤ n := Nat.find_min' hex hn
  obtain ⟨y,hy⟩ := Nat.find_spec hex
  refine ⟨k,hkn,y,hy,?_⟩
  intro j hj x hx
  have hkj : k ≤ j := Nat.find_min' hex ⟨x,hx⟩
  exact ⟨hkj, (diameter j hj).2 y (hy j hkj hj) x (hx j le_rfl hj)⟩
