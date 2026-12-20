import Mathlib

set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.Hpz27sPeelLimit : by
  classical
  exact
    ∀ (p q : ℕ) (C : Matrix (Fin p) (Fin q) ℚ),
      let supp := fun (S : Finset (Fin q)) (i : Fin p) => S.filter (fun j => C i j ≠ 0)
      ∀ R : Finset (Fin q), R.Nonempty → (∀ i, (supp R i).card ≠ 1) →
      ∃ D : Matrix (Fin p) (Fin q) ℤ,
        (∀ i j, (D i j ≠ 0 ↔ C i j ≠ 0) ∧ |D i j| ≤ (R.card : ℤ)) ∧
        ∀ i, ∑ j ∈ R, D i j = 0 := by
  classical
  intro p q C
  dsimp only
  intro R hR hN
  have hRpos : (0 : ℤ) < (R.card : ℤ) := by
    exact_mod_cast Finset.card_pos.mpr hR
  have hrow : ∀ i : Fin p, ∃ d : Fin q → ℤ,
      (∀ j, (d j ≠ 0 ↔ C i j ≠ 0) ∧ |d j| ≤ (R.card : ℤ)) ∧
      ∑ j ∈ R, d j = 0 := by
    intro i
    let S := R.filter (fun j => C i j ≠ 0)
    let base : Fin q → ℤ := fun j => if C i j ≠ 0 then 1 else 0
    have hbase : ∑ j ∈ R, base j = (S.card : ℤ) := by
      calc
        ∑ j ∈ R, base j = ∑ j ∈ S, (1 : ℤ) := by
          change (∑ j ∈ R, if C i j ≠ 0 then (1 : ℤ) else 0) =
            ∑ j ∈ R.filter (fun j => C i j ≠ 0), (1 : ℤ)
          rw [Finset.sum_filter]
        _ = _ := by simp
    by_cases hS : S.Nonempty
    · obtain ⟨j0, hj0⟩ := hS
      have hjR : j0 ∈ R := (Finset.mem_filter.mp hj0).1
      have hjC : C i j0 ≠ 0 := (Finset.mem_filter.mp hj0).2
      have hcpos : 0 < S.card := Finset.card_pos.mpr ⟨j0, hj0⟩
      have hcne : S.card ≠ 1 := hN i
      have hc2 : (2 : ℤ) ≤ (S.card : ℤ) := by
        exact_mod_cast (show 2 ≤ S.card by omega)
      have hcle : (S.card : ℤ) ≤ (R.card : ℤ) := by
        exact_mod_cast Finset.card_filter_le R (fun j => C i j ≠ 0)
      let d : Fin q → ℤ := fun j => base j - if j = j0 then (S.card : ℤ) else 0
      refine ⟨d, ?_, ?_⟩
      · intro j
        by_cases hj : j = j0
        · subst j
          have hdval : d j0 = 1 - (S.card : ℤ) := by simp [d, base, hjC]
          rw [hdval]
          constructor
          · simp [hjC] <;> omega
          · exact abs_le.mpr ⟨by omega, by omega⟩
        · by_cases hz : C i j = 0
          · simp [d, base, hj, hz] <;> omega
          · simp [d, base, hj, hz] <;> omega
      · change (∑ j ∈ R, (base j - if j = j0 then (S.card : ℤ) else 0)) = 0
        rw [Finset.sum_sub_distrib, hbase]
        simp [hjR]
    · refine ⟨base, ?_, ?_⟩
      · intro j
        by_cases hz : C i j = 0
        · simp [base, hz] <;> omega
        · simp [base, hz] <;> omega
      · rw [hbase]
        have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        simp [hEmpty]
  choose D hD hs using hrow
  exact ⟨D, hD, hs⟩
