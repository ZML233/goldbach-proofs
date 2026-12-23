import Mathlib

theorem Conjectures.Goldbach.BsdClosurePlaceRoundAvoid : (by classical exact ∀ {ι : Type*} [Nonempty ι] {X : Type*} {f : (ι → ℤ) → X}, Function.Injective f → ∀ (x : X) (y : ι → ℝ), ∃ v : ι → ℤ, f v ≠ x ∧ ∀ i : ι, |(v i : ℝ) - y i| ≤ 1) := by
  classical
  intro ι _ X f hf x y
  obtain ⟨i0⟩ := ‹Nonempty ι›
  let g : ι → ℤ := fun i => ⌊y i⌋
  have hlow : ∀ i, (((g i : ℤ) : ℝ)) ≤ y i := fun i => Int.floor_le (y i)
  have hup : ∀ i, y i < ((g i : ℤ) : ℝ) + 1 := fun i => Int.lt_floor_add_one (y i)
  have hg1 : ∀ i, |(g i : ℝ) - y i| ≤ 1 := by
    intro i
    rw [abs_le]
    constructor <;> linarith [hlow i, hup i]
  let v2 : ι → ℤ := Function.update g i0 (g i0 + 1)
  have hv2 : ∀ i, |(v2 i : ℝ) - y i| ≤ 1 := by
    intro i
    by_cases hi : i = i0
    · subst hi
      simp only [v2, Function.update_self]
      have hcast : (((g i + 1 : ℤ)) : ℝ) = ((g i : ℤ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, abs_le]
      constructor <;> linarith [hlow i, hup i]
    · simp only [v2, Function.update_of_ne hi]
      exact hg1 i
  have hne : f g ≠ f v2 := by
    intro heq
    have h1 := congrFun (hf heq) i0
    simp only [v2, Function.update_self] at h1
    omega
  by_cases hx : f g = x
  · refine ⟨v2, ?_, hv2⟩
    intro h2
    exact hne (hx.trans h2.symm)
  · exact ⟨g, hx, hg1⟩
