import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomPairdataOffConstant : (
by classical exact ∀ {I : Type*} [Fintype I] {ε : ℝ}, 0 ≤ ε → ∀ (b : I → I → ℝ), (∀ i j, |b i j| ≤ ε) → (∀ e : Equiv.Perm I, ∀ i j, b (e i) (e j) = b i j) → ∃ c : ℝ, |c| ≤ ε ∧ ∀ i j, i ≠ j → b i j = c) := by
  intro I _ ε hε b hb hperm
  classical
  by_cases hex : ∃ i j : I, i ≠ j
  · rcases hex with ⟨i0, j0, hne0⟩
    refine ⟨b i0 j0, hb i0 j0, ?_⟩
    intro i j hij
    let π1 : Equiv.Perm I := Equiv.swap i i0
    let j1 : I := π1 j
    have hj1 : j1 ≠ i0 := by
      dsimp [j1, π1]
      by_cases hii : i = i0
      · subst hii
        simpa using hij.symm
      · by_cases hji : j = i0
        · subst hji
          simpa using hii
        · rw [Equiv.swap_apply_of_ne_of_ne hij.symm hji]
          exact hji
    let π2 : Equiv.Perm I := Equiv.swap j1 j0
    let e : Equiv.Perm I := π1.trans π2
    have hei : e i = i0 := by
      dsimp [e, π1, π2]
      rw [Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hj1.symm hne0
    have hej : e j = j0 := by
      dsimp [e, π1, π2, j1]
      rw [Equiv.swap_apply_left]
    have h := hperm e i j
    rw [hei, hej] at h
    exact h.symm
  · push_neg at hex
    refine ⟨0, by simpa using hε, ?_⟩
    intro i j hij
    exact absurd (hex i j) hij
