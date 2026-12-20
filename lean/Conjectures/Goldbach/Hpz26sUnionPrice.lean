import Mathlib.LinearAlgebra.Matrix.Rank

theorem Conjectures.Goldbach.Hpz26sUnionPrice : (by
  classical
  exact
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (C : Matrix ι κ ℚ) (w : κ → ℚ),
      (∀ j, 0 ≤ w j) → (∀ j, (∀ i, C i j = 0) → w j = 0) →
      (∀ i, (∑ j, if C i j ≠ 0 then w j else 0) ≤ 1) →
      (∑ j, w j) ≤ (C.rank : ℚ)) := by
  classical
  intro ι κ _ _ C w hw hz hrow
  obtain ⟨β, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ C.row
  letI := Fintype.ofInjective a ha
  let D := C.submatrix a id
  have hD : LinearIndependent ℚ D.row := hli
  have hcard : Fintype.card β ≤ C.rank := by
    rw [← hD.rank_matrix]
    exact C.rank_submatrix_le a id
  let f := fun (i : β) (j : κ) => if C (a i) j ≠ 0 then w j else 0
  have hf (i : β) (j : κ) : 0 ≤ f i j := by
    dsimp [f]
    split <;> simp_all only [le_refl]
  have cover (j : κ) : w j ≤ ∑ i, f i j := by
    by_cases H : ∃ i : β, C (a i) j ≠ 0
    · obtain ⟨i, hi⟩ := H
      calc
        w j = f i j := by simp [f, hi]
        _ ≤ ∑ t, f t j := Finset.single_le_sum (fun t _ => hf t j) (Finset.mem_univ i)
    · have hker : Submodule.span ℚ (Set.range (C.row ∘ a)) ≤
          LinearMap.ker (LinearMap.proj j : (κ → ℚ) →ₗ[ℚ] ℚ) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        change C (a i) j = 0
        exact not_not.mp (fun h => H ⟨i, h⟩)
      rw [hspan] at hker
      have hzero (i : ι) : C i j = 0 :=
        hker (Submodule.subset_span (Set.mem_range_self i : C.row i ∈ Set.range C.row))
      rw [hz j hzero]
      exact Finset.sum_nonneg (fun i _ => hf i j)
  calc
    ∑ j, w j ≤ ∑ j, ∑ i, f i j := Finset.sum_le_sum (fun j _ => cover j)
    _ = ∑ i, ∑ j, f i j := Finset.sum_comm
    _ ≤ ∑ _i : β, (1 : ℚ) := Finset.sum_le_sum (fun i _ => hrow (a i))
    _ = (Fintype.card β : ℚ) := by simp
    _ ≤ (C.rank : ℚ) := by exact_mod_cast hcard