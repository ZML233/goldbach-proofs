import Mathlib

theorem Conjectures.Bsd.ClosureSl2Surjective : (
by classical exact ∀ {T S : Type*} [EuclideanDomain T] [CommRing S] (f : T →+* S) (hf : Function.Surjective f), Function.Surjective (Matrix.SpecialLinearGroup.map f : Matrix.SpecialLinearGroup (Fin 2) T →* Matrix.SpecialLinearGroup (Fin 2) S)
) := by
  classical
  intro T S _ _ f hf
  have lift_mul : ∀ (A M : Matrix.SpecialLinearGroup (Fin 2) S),
      (∃ C, Matrix.SpecialLinearGroup.map f C = A * M) →
      (∃ D, Matrix.SpecialLinearGroup.map f D = M) →
      ∃ C, Matrix.SpecialLinearGroup.map f C = A := by
    rintro A M ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C * D⁻¹, by rw [map_mul, map_inv, hC, hD, mul_inv_cancel_right]⟩
  have lift_one : ∀ A : Matrix.SpecialLinearGroup (Fin 2) S,
      (A : Matrix (Fin 2) (Fin 2) S) 0 1 = 1 → ∃ C, Matrix.SpecialLinearGroup.map f C = A := by
    intro A hA
    obtain ⟨x, hx⟩ := hf ((A : Matrix (Fin 2) (Fin 2) S) 0 0)
    obtain ⟨w, hw⟩ := hf ((A : Matrix (Fin 2) (Fin 2) S) 1 1)
    have hdet : Matrix.det (A : Matrix (Fin 2) (Fin 2) S) = 1 := A.2
    rw [Matrix.det_fin_two, hA] at hdet
    refine ⟨⟨!![x, 1; x * w - 1, w], by rw [Matrix.det_fin_two_of]; ring⟩, Subtype.ext ?_⟩
    change f.mapMatrix !![x, 1; x * w - 1, w] = (A : Matrix (Fin 2) (Fin 2) S)
    ext i j
    fin_cases i <;> fin_cases j
    · simp [hx]
    · simp [hA]
    · simp [hx, hw]
      linear_combination hdet
    · simp [hw]
  have main : ∀ y : T, ∀ A : Matrix.SpecialLinearGroup (Fin 2) S,
      f y = (A : Matrix (Fin 2) (Fin 2) S) 0 1 → ∃ C, Matrix.SpecialLinearGroup.map f C = A := by
    intro y
    refine WellFounded.induction (C := fun y : T => ∀ A : Matrix.SpecialLinearGroup (Fin 2) S,
      f y = (A : Matrix (Fin 2) (Fin 2) S) 0 1 → ∃ C, Matrix.SpecialLinearGroup.map f C = A)
      EuclideanDomain.r_wellFounded y ?_
    intro y ih A hy
    by_cases hy0 : y = 0
    · subst hy0
      have hb : (A : Matrix (Fin 2) (Fin 2) S) 0 1 = 0 := by rw [← hy, map_zero]
      have hdet : Matrix.det (A : Matrix (Fin 2) (Fin 2) S) = 1 := A.2
      rw [Matrix.det_fin_two, hb] at hdet
      obtain ⟨t, ht⟩ := hf ((A : Matrix (Fin 2) (Fin 2) S) 1 1)
      let M : Matrix.SpecialLinearGroup (Fin 2) S :=
        ⟨!![1, (A : Matrix (Fin 2) (Fin 2) S) 1 1; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩
      apply lift_mul A M
      · apply lift_one
        change ((A : Matrix (Fin 2) (Fin 2) S) * !![1, (A : Matrix (Fin 2) (Fin 2) S) 1 1; 0, 1]) 0 1 = 1
        simp [Matrix.mul_apply, Fin.sum_univ_two, hb]
        linear_combination hdet
      · refine ⟨⟨!![1, t; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩, Subtype.ext ?_⟩
        change f.mapMatrix !![1, t; 0, 1] = !![1, (A : Matrix (Fin 2) (Fin 2) S) 1 1; 0, 1]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ht]
    · obtain ⟨x, hx⟩ := hf ((A : Matrix (Fin 2) (Fin 2) S) 0 0)
      let M : Matrix.SpecialLinearGroup (Fin 2) S :=
        ⟨!![0, 1; -1, -f (x / y)], by rw [Matrix.det_fin_two_of]; ring⟩
      apply lift_mul A M
      · apply ih (x % y) (EuclideanDomain.mod_lt x hy0)
        change _ = ((A : Matrix (Fin 2) (Fin 2) S) * !![0, 1; -1, -f (x / y)]) 0 1
        rw [EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul, hx, hy]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · refine ⟨⟨!![0, 1; -1, -(x / y)], by rw [Matrix.det_fin_two_of]; ring⟩, Subtype.ext ?_⟩
        change f.mapMatrix !![0, 1; -1, -(x / y)] = !![0, 1; -1, -f (x / y)]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
  intro A
  obtain ⟨y, hy⟩ := hf ((A : Matrix (Fin 2) (Fin 2) S) 0 1)
  exact main y A hy
