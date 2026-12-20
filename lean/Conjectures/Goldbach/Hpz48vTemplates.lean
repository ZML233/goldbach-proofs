import Mathlib

theorem Conjectures.Goldbach.Hpz48vTemplates : (by
  classical
  exact
    ∀ (T R : Finset ℕ) (W : ℕ → ℕ → ℝ),
      let D := fun (u : ℕ → ℝ) (i : ℕ) => ∑ r ∈ R, W i r * u r
      ∃ S : Finset ℕ, S ⊆ T ∧
        IsGreatest {x : ℝ | ∃ u v : ℕ → ℝ, (∀ r ∈ R, |u r| = 1 ∧ |v r| = 1) ∧
          x = ∑ i ∈ T, max (D u i) (D v i)}
          (∑ r ∈ R, (|∑ i ∈ S, W i r| + |∑ i ∈ T \ S, W i r|))) := by
  classical
  intro T R W
  dsimp only
  let D : (ℕ → ℝ) → ℕ → ℝ := fun u i => ∑ r ∈ R, W i r * u r
  let F : Finset ℕ → ℝ := fun S => ∑ r ∈ R, (|∑ i ∈ S, W i r| + |∑ i ∈ T \ S, W i r|)
  have hPne : T.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset T⟩
  obtain ⟨S₀, hS₀P, hS₀max⟩ := Finset.exists_max_image T.powerset F hPne
  have hS₀sub : S₀ ⊆ T := Finset.mem_powerset.mp hS₀P
  have hupper : ∀ (u v : ℕ → ℝ), (∀ r ∈ R, |u r| = 1 ∧ |v r| = 1) →
      ∑ i ∈ T, max (D u i) (D v i) ≤ F S₀ := by
    intro u v huv
    let S : Finset ℕ := T.filter (fun i => D v i ≤ D u i)
    have hSsub : S ⊆ T := Finset.filter_subset _ _
    have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
    have hunion : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset hSsub
    have hsplit : ∑ i ∈ T, max (D u i) (D v i) =
        (∑ i ∈ S, D u i) + ∑ i ∈ T \ S, D v i := by
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        exact max_eq_left (Finset.mem_filter.mp hi).2
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hiT : i ∈ T := (Finset.mem_sdiff.mp hi).1
        have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have hlt : D u i < D v i := by
          by_contra hle
          push Not at hle
          exact hni (Finset.mem_filter.mpr ⟨hiT, hle⟩)
        exact max_eq_right (le_of_lt hlt)
    have hswap : (∑ i ∈ S, D u i) + ∑ i ∈ T \ S, D v i =
        ∑ r ∈ R, ((∑ i ∈ S, W i r) * u r + (∑ i ∈ T \ S, W i r) * v r) := by
      simp only [D]
      rw [Finset.sum_comm (s := S) (t := R), Finset.sum_comm (s := T \ S) (t := R),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
    have hleF : ∑ r ∈ R, ((∑ i ∈ S, W i r) * u r + (∑ i ∈ T \ S, W i r) * v r) ≤ F S := by
      refine Finset.sum_le_sum fun r hr => ?_
      rcases huv r hr with ⟨hu, hv⟩
      have h1 : (∑ i ∈ S, W i r) * u r ≤ |∑ i ∈ S, W i r| := by
        calc
          (∑ i ∈ S, W i r) * u r ≤ |(∑ i ∈ S, W i r) * u r| := le_abs_self _
          _ = |∑ i ∈ S, W i r| * |u r| := abs_mul _ _
          _ = |∑ i ∈ S, W i r| := by rw [hu, mul_one]
      have h2 : (∑ i ∈ T \ S, W i r) * v r ≤ |∑ i ∈ T \ S, W i r| := by
        calc
          (∑ i ∈ T \ S, W i r) * v r ≤ |(∑ i ∈ T \ S, W i r) * v r| := le_abs_self _
          _ = |∑ i ∈ T \ S, W i r| * |v r| := abs_mul _ _
          _ = |∑ i ∈ T \ S, W i r| := by rw [hv, mul_one]
      exact add_le_add h1 h2
    have hFmax : F S ≤ F S₀ := hS₀max S (Finset.mem_powerset.mpr hSsub)
    linarith
  refine ⟨S₀, hS₀sub, ?_, ?_⟩
  · let u₀ : ℕ → ℝ := fun r => if 0 ≤ ∑ i ∈ S₀, W i r then 1 else -1
    let v₀ : ℕ → ℝ := fun r => if 0 ≤ ∑ i ∈ T \ S₀, W i r then 1 else -1
    have huv₀ : ∀ r ∈ R, |u₀ r| = 1 ∧ |v₀ r| = 1 := by
      intro r _
      constructor
      · dsimp only [u₀]; split_ifs <;> norm_num
      · dsimp only [v₀]; split_ifs <;> norm_num
    refine ⟨u₀, v₀, huv₀, ?_⟩
    have hle_max : F S₀ ≤ ∑ i ∈ T, max (D u₀ i) (D v₀ i) := by
      have hdisj : Disjoint S₀ (T \ S₀) := Finset.disjoint_sdiff
      have hunion : S₀ ∪ (T \ S₀) = T := Finset.union_sdiff_of_subset hS₀sub
      have hF_eq : F S₀ = (∑ i ∈ S₀, D u₀ i) + ∑ i ∈ T \ S₀, D v₀ i := by
        simp only [D]
        rw [Finset.sum_comm (s := S₀) (t := R), Finset.sum_comm (s := T \ S₀) (t := R),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 1
        · dsimp only [u₀]
          split_ifs with h
          · rw [abs_of_nonneg h, mul_one]
          · rw [abs_of_neg (lt_of_not_ge h), mul_neg_one]
        · dsimp only [v₀]
          split_ifs with h
          · rw [abs_of_nonneg h, mul_one]
          · rw [abs_of_neg (lt_of_not_ge h), mul_neg_one]
      rw [hF_eq]
      conv_rhs => rw [← hunion]
      rw [Finset.sum_union hdisj]
      exact add_le_add
        (Finset.sum_le_sum fun i _ => le_max_left _ _)
        (Finset.sum_le_sum fun i _ => le_max_right _ _)
    exact le_antisymm hle_max (hupper u₀ v₀ huv₀)
  · rintro x ⟨u, v, huv, rfl⟩
    exact hupper u v huv
