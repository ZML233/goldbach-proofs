import Mathlib

theorem Conjectures.Goldbach.Hpw23vReuseFloor : (by
  classical
  exact
    ∀ (Q : Finset ℕ) (D : Finset (Finset ℕ)), (∀ A ∈ D, A ⊆ Q) →

      ∀ (m d : ℕ) (F : Fin m → Finset (Finset ℕ)) (w : Fin m → Finset ℕ → ℚ),
      (∀ j, F j ⊆ D) → (∀ j, ∀ A ∈ F j, 0 ≤ w j A) →
      (∀ j, ∀ i ∈ Q, (∑ A ∈ (F j).filter (fun A => i ∈ A), w j A) ≤ 1) →
      (∀ i ∈ Q, (Finset.univ.filter (fun j => ∃ A ∈ F j, i ∈ A)).card ≤ d) →
      ∀ S ⊆ Q, (∀ A ∈ D, ∃ i ∈ A, i ∈ S) →
      (∑ j, ⌈∑ A ∈ F j, w j A⌉₊) ≤ d * S.card) := by
  classical
  intro Q D hD m d F w hFD hw hmass hdeg S hSQ hhit
  let active (j : Fin m) (i : ℕ) : Prop := ∃ A ∈ F j, i ∈ A
  have hcard (j : Fin m) :
      ⌈∑ A ∈ F j, w j A⌉₊ ≤ (S.filter (active j)).card := by
    apply Nat.ceil_le.mpr
    calc
      (∑ A ∈ F j, w j A) ≤ ∑ A ∈ F j, ∑ i ∈ S, if i ∈ A then w j A else 0 := by
        apply Finset.sum_le_sum
        intro A hA
        obtain ⟨i, hiA, hiS⟩ := hhit A (hFD j hA)
        have hN : (S.filter fun i => i ∈ A).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hiS, hiA⟩⟩
        have hc : 1 ≤ ((S.filter fun i => i ∈ A).card : ℚ) := by
          exact_mod_cast Finset.one_le_card.mpr hN
        calc
          w j A = 1 * w j A := (one_mul _).symm
          _ ≤ ((S.filter fun i => i ∈ A).card : ℚ) * w j A :=
            mul_le_mul_of_nonneg_right hc (hw j A hA)
          _ = ∑ i ∈ S, if i ∈ A then w j A else 0 := by
            rw [← Finset.sum_filter]
            simp [nsmul_eq_mul]
      _ = ∑ i ∈ S, ∑ A ∈ (F j).filter (fun A => i ∈ A), w j A := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_filter]
      _ ≤ ∑ i ∈ S, (if active j i then 1 else 0 : ℚ) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases h : active j i
        · simpa [h] using hmass j i (hSQ hi)
        · have he : (F j).filter (fun A => i ∈ A) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro A hA
            obtain ⟨hF, hiA⟩ := Finset.mem_filter.mp hA
            exact h ⟨A, hF, hiA⟩
          simp [he, h]
      _ = ((S.filter (active j)).card : ℚ) := by
        rw [← Finset.sum_filter]
        simp
  calc
    (∑ j, ⌈∑ A ∈ F j, w j A⌉₊) ≤ ∑ j, (S.filter (active j)).card :=
      Finset.sum_le_sum fun j _ => hcard j
    _ = ∑ j : Fin m, ∑ i ∈ S, (if active j i then 1 else 0 : ℕ) := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ i ∈ S, ∑ j : Fin m, (if active j i then 1 else 0 : ℕ) := Finset.sum_comm
    _ = ∑ i ∈ S, (Finset.univ.filter fun j => active j i).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ ≤ ∑ i ∈ S, d := Finset.sum_le_sum fun i hi => hdeg i (hSQ hi)
    _ = d * S.card := by simp [Nat.mul_comm]

