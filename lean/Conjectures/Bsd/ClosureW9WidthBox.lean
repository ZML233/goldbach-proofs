import Mathlib

theorem Conjectures.Bsd.ClosureW9WidthBox : (by classical exact ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ), (∀ (k : ι → ℝ) (i : ι), k i ≤ 0 → f k = 0) → (∀ (k : ι → ℝ) (i : ι) (s : ℝ), 0 ≤ s → f (k + (fun j => if j = i then s else 0)) - f k ∈ Set.Icc 0 (s * Real.exp (∑ j, (if j = i then (0 : ℝ) else k j - 1)))) → ∀ (k l u : ι → ℝ), k ≤ l → l ≤ u → f l - f k ∈ Set.Icc 0 ((∑ i, (l i - k i)) * (Real.exp (∑ i, (u i - 1)) * Real.exp 1))) := by
  classical
  intro ι _ _ f hzero hstep k l u hkl hlu
  by_cases hpos : ∀ i, 0 < l i
  · have hu_nonneg : ∀ i, 0 ≤ u i := fun i => le_trans (le_of_lt (hpos i)) (hlu i)
    let E : ℝ := Real.exp (∑ i, (u i - 1)) * Real.exp 1
    let m : Finset ι → (ι → ℝ) := fun T i => if i ∈ T then l i else k i
    have hT : ∀ T : Finset ι, f (m T) - f k ∈ Set.Icc 0 ((∑ i ∈ T, (l i - k i)) * E) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
          have h0 : m ∅ = k := by funext i; simp [m]
          rw [h0]
          simp
      | insert a T ha ih =>
          have hs : 0 ≤ l a - k a := sub_nonneg.mpr (hkl a)
          have heq : m (insert a T) = m T + (fun j => if j = a then (l a - k a) else 0) := by
            funext j
            by_cases hj : j = a
            · subst hj
              simp [m, ha]
            · simp [m, hj]
          rw [heq]
          have hst := hstep (m T) a (l a - k a) hs
          have hmTu : ∀ j, m T j ≤ u j := by
            intro j
            by_cases hj : j ∈ T
            · simp only [m, hj, if_true]
              exact hlu j
            · simp only [m, hj, if_false]
              exact le_trans (hkl j) (hlu j)
          have hSle : ∑ j, (if j = a then (0 : ℝ) else (m T) j - 1) ≤ ∑ j, (u j - 1) + 1 := by
            calc ∑ j, (if j = a then (0 : ℝ) else (m T) j - 1)
                ≤ ∑ j : ι, (u j - 1 + (if j = a then (1 : ℝ) else 0)) := by
                  apply Finset.sum_le_sum
                  intro j _
                  by_cases hj : j = a
                  · have h1 : (if j = a then (0 : ℝ) else (m T) j - 1) = 0 := by rw [if_pos hj]
                    have h2 : u j - 1 + (if j = a then (1 : ℝ) else 0) = u j := by rw [if_pos hj]; ring
                    rw [h1, h2]
                    linarith [hu_nonneg j]
                  · have h1 : (if j = a then (0 : ℝ) else (m T) j - 1) = (m T) j - 1 := by rw [if_neg hj]
                    have h2 : u j - 1 + (if j = a then (1 : ℝ) else 0) = u j - 1 := by rw [if_neg hj]; ring
                    rw [h1, h2]
                    linarith [hmTu j]
              _ = (∑ j, (u j - 1)) + 1 := by
                  rw [Finset.sum_add_distrib]
                  simp
          have hexp : Real.exp (∑ j, (if j = a then (0 : ℝ) else (m T) j - 1)) ≤ E := by
            have h := Real.exp_le_exp.mpr hSle
            simpa [E, Real.exp_add] using h
          have hbound : (l a - k a) * Real.exp (∑ j, (if j = a then (0 : ℝ) else (m T) j - 1)) ≤ (l a - k a) * E :=
            mul_le_mul_of_nonneg_left hexp hs
          have hlow : 0 ≤ f (m T + (fun j => if j = a then (l a - k a) else 0)) - f k := by
            have h1 : 0 ≤ f (m T + (fun j => if j = a then (l a - k a) else 0)) - f (m T) := hst.1
            have h2 : 0 ≤ f (m T) - f k := ih.1
            linarith
          have hup : f (m T + (fun j => if j = a then (l a - k a) else 0)) - f k ≤
              (∑ i ∈ insert a T, (l i - k i)) * E := by
            have h1 : f (m T + (fun j => if j = a then (l a - k a) else 0)) - f (m T) ≤ (l a - k a) * E :=
              le_trans hst.2 hbound
            have h2 : f (m T) - f k ≤ (∑ i ∈ T, (l i - k i)) * E := ih.2
            have h3 : f (m T + (fun j => if j = a then (l a - k a) else 0)) - f k =
                (f (m T + (fun j => if j = a then (l a - k a) else 0)) - f (m T)) + (f (m T) - f k) := by ring
            rw [h3, Finset.sum_insert ha, add_mul]
            linarith
          exact ⟨hlow, hup⟩
    have hfin := hT Finset.univ
    have hml : m Finset.univ = l := by funext i; simp [m]
    rw [hml] at hfin
    exact hfin
  · push_neg at hpos
    obtain ⟨i0, hi0⟩ := hpos
    have hfl : f l = 0 := hzero l i0 hi0
    have hfk : f k = 0 := hzero k i0 (le_trans (hkl i0) hi0)
    rw [hfl, hfk, sub_zero]
    have hnonneg : 0 ≤ (∑ i, (l i - k i)) * (Real.exp (∑ i, (u i - 1)) * Real.exp 1) := by
      apply mul_nonneg
      · apply Finset.sum_nonneg
        intro i _
        linarith [hkl i]
      · positivity
    exact ⟨le_rfl, hnonneg⟩
