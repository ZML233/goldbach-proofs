import Mathlib

theorem Conjectures.Goldbach.Hpz51aPivot : (by
  classical
  exact
    ∀ (J : Finset ℕ) (e u v : ℕ → ℝ) (a b A B : ℝ),
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ A → 0 ≤ B →
      (∑ j ∈ J, (u j - v j)^2) ≤ A+B →
      let F := fun t : ℝ => (∑ j ∈ J, (e j + t*(u j - v j))^2) +
        A*(a+t)*(1-(a+t)) + B*(b-t)*(1-(b-t))
      ∃ t : ℝ, 0 ≤ a+t ∧ a+t ≤ 1 ∧ 0 ≤ b-t ∧ b-t ≤ 1 ∧
        (a+t = 0 ∨ a+t = 1 ∨ b-t = 0 ∨ b-t = 1) ∧ F t ≤ F 0) := by
  classical
  intro J e u v a b A B ha₀ ha₁ hb₀ hb₁ _ _ hbound F
  let d (j : ℕ) := u j - v j
  let L := (∑ j ∈ J, 2*e j*d j) + A*(1-2*a) + B*(2*b-1)
  let Q := (∑ j ∈ J, (d j)^2) - A - B
  have hQ : Q ≤ 0 := by
    change (∑ j ∈ J, (u j-v j)^2) - A - B ≤ 0
    linarith only [hbound]
  have hs (t : ℝ) : (∑ j ∈ J, (e j+t*d j)^2) =
      (∑ j ∈ J, (e j)^2) + t*(∑ j ∈ J, 2*e j*d j) +
        t^2*(∑ j ∈ J, (d j)^2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hF (t : ℝ) : F t = F 0 + L*t + Q*t^2 := by
    change (∑ j ∈ J, (e j+t*d j)^2) + A*(a+t)*(1-(a+t)) + B*(b-t)*(1-(b-t)) =
      ((∑ j ∈ J, (e j+0*d j)^2) + A*(a+0)*(1-(a+0)) + B*(b-0)*(1-(b-0))) +
        L*t + Q*t^2
    rw [hs t]
    simp only [zero_mul,add_zero,sub_zero,L,Q]
    ring
  by_cases hL : 0 ≤ L
  · let m := min a (1-b)
    have hm₀ : 0 ≤ m := le_min ha₀ (by linarith)
    have hm₁ : m ≤ a := min_le_left _ _
    have hm₂ : m ≤ 1-b := min_le_right _ _
    refine ⟨-m,by linarith,by linarith,by linarith,by linarith,?_,?_⟩
    · rcases le_total a (1-b) with h | h
      · left
        simp [m,min_eq_left h]
      · exact Or.inr (Or.inr (Or.inr (by dsimp [m]; rw [min_eq_right h]; ring)))
    · rw [hF]
      have h1 := mul_nonpos_of_nonneg_of_nonpos hL (neg_nonpos.mpr hm₀)
      have h2 := mul_nonpos_of_nonpos_of_nonneg hQ (sq_nonneg (-m))
      linarith only [h1,h2]
  · let m := min (1-a) b
    have hm₀ : 0 ≤ m := le_min (by linarith) hb₀
    have hm₁ : m ≤ 1-a := min_le_left _ _
    have hm₂ : m ≤ b := min_le_right _ _
    refine ⟨m,by linarith,by linarith,by linarith,by linarith,?_,?_⟩
    · rcases le_total (1-a) b with h | h
      · exact Or.inr (Or.inl (by dsimp [m]; rw [min_eq_left h]; ring))
      · exact Or.inr (Or.inr (Or.inl (by simp [m,min_eq_right h])))
    · rw [hF]
      have h1 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hL) hm₀
      have h2 := mul_nonpos_of_nonpos_of_nonneg hQ (sq_nonneg m)
      linarith only [h1,h2]

