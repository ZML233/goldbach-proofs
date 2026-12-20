import Mathlib

theorem Conjectures.Goldbach.Hpz28sPairLine : (by
  classical
  exact
    ∀ (p n : ℕ) (C : Matrix (Fin p) (Fin n) ℚ),
      let link := fun (I : Finset (Fin p)) =>
        ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        ∃ i ∈ I, ∃ j ∈ S, ∃ k ∉ S, C i j ≠ 0 ∧ C i k ≠ 0 ∧
          ∀ l, l ≠ j → l ≠ k → C i l = 0
      ∀ I, link I →
      ∀ u : Fin n → ℚ, u ≠ 0 → (∀ i ∈ I, C.mulVec u i = 0) →
      (∀ j, u j ≠ 0) ∧
      (∀ x : Fin n → ℚ, (∀ i ∈ I, C.mulVec x i = 0) → ∃ t : ℚ, x = t • u)) := by
  classical
  intro p n C link I hI u hu hU
  have full : ∀ v : Fin n → ℚ, v ≠ 0 → (∀ i ∈ I, C.mulVec v i = 0) →
      ∀ j, v j ≠ 0 := by
    intro v hv hV a ha
    let S := Finset.univ.filter (fun j => v j = 0)
    have hS : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have hn : S ≠ Finset.univ := by
      intro he
      apply hv
      funext j
      have hj : j ∈ S := by rw [he]; exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2
    obtain ⟨i, hi, j, hj, k, hk, _, hc, hz⟩ := hI S hS hn
    have hzero := (Finset.mem_filter.mp hj).2
    have hne : v k ≠ 0 := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have he := hV i hi
    change (∑ l, C i l * v l) = 0 at he
    rw [Finset.sum_eq_single k] at he
    · exact mul_ne_zero hc hne he
    · intro l _ hl
      by_cases h : l = j
      · rw [h, hzero, mul_zero]
      · rw [hz l h hl, zero_mul]
    · simp
  have h := full u hu hU
  refine ⟨h, ?_⟩
  intro x hx
  have hex : ∃ j, u j ≠ 0 := by
    by_contra! he
    exact hu (funext he)
  obtain ⟨j, hj⟩ := hex
  let t := x j / u j
  refine ⟨t, sub_eq_zero.mp ?_⟩
  by_contra hn
  have hz : ∀ i ∈ I, C.mulVec (x - t • u) i = 0 := by
    intro i hi
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      hx i hi, hU i hi, smul_zero, sub_zero]
  apply full _ hn hz j
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [t]
  rw [div_mul_cancel₀ _ hj, sub_self]
