import Mathlib

theorem Conjectures.CenterManuscripts.QuadOddUnitResidues : (by
  classical
  exact ∀ p z : ℤ, (p=3 ∨ p=5 ∨ p=7) → ¬p ∣ z → p ∣ (z^2-1)*(z^2-9)*(9*z^2-1)) := by
  intro p z hp hz
  rcases hp with rfl | rfl | rfl
  · obtain ⟨q, hq⟩ : ∃ q, z = 3 * q + 1 ∨ z = 3 * q + 2 := ⟨z / 3, by omega⟩
    rcases hq with hq | hq
    · have e : z ^ 2 - 1 = 3 * (3 * q ^ 2 + 2 * q + 0) := by rw [hq]; ring
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right ⟨_, e⟩ _) _
    · have e : z ^ 2 - 1 = 3 * (3 * q ^ 2 + 4 * q + 1) := by rw [hq]; ring
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right ⟨_, e⟩ _) _
  · obtain ⟨q, hq⟩ : ∃ q, z = 5 * q + 1 ∨ z = 5 * q + 2 ∨ z = 5 * q + 3 ∨ z = 5 * q + 4 := ⟨z / 5, by omega⟩
    rcases hq with hq | hq | hq | hq
    · have e : z ^ 2 - 1 = 5 * (5 * q ^ 2 + 2 * q + 0) := by rw [hq]; ring
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right ⟨_, e⟩ _) _
    · have e : z ^ 2 - 9 = 5 * (5 * q ^ 2 + 4 * q + -1) := by rw [hq]; ring
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left ⟨_, e⟩ _) _
    · have e : z ^ 2 - 9 = 5 * (5 * q ^ 2 + 6 * q + 0) := by rw [hq]; ring
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left ⟨_, e⟩ _) _
    · have e : z ^ 2 - 1 = 5 * (5 * q ^ 2 + 8 * q + 3) := by rw [hq]; ring
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right ⟨_, e⟩ _) _
  · obtain ⟨q, hq⟩ : ∃ q, z = 7 * q + 1 ∨ z = 7 * q + 2 ∨ z = 7 * q + 3 ∨ z = 7 * q + 4 ∨ z = 7 * q + 5 ∨ z = 7 * q + 6 := ⟨z / 7, by omega⟩
    rcases hq with hq | hq | hq | hq | hq | hq
    · have e : z ^ 2 - 1 = 7 * (7 * q ^ 2 + 2 * q + 0) := by rw [hq]; ring
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right ⟨_, e⟩ _) _
    · have e : 9 * z ^ 2 - 1 = 7 * (63 * q ^ 2 + 36 * q + 5) := by rw [hq]; ring
      exact Dvd.dvd.mul_left ⟨_, e⟩ _
    · have e : z ^ 2 - 9 = 7 * (7 * q ^ 2 + 6 * q + 0) := by rw [hq]; ring
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left ⟨_, e⟩ _) _
    · have e : z ^ 2 - 9 = 7 * (7 * q ^ 2 + 8 * q + 1) := by rw [hq]; ring
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left ⟨_, e⟩ _) _
    · have e : 9 * z ^ 2 - 1 = 7 * (63 * q ^ 2 + 90 * q + 32) := by rw [hq]; ring
      exact Dvd.dvd.mul_left ⟨_, e⟩ _
    · have e : z ^ 2 - 1 = 7 * (7 * q ^ 2 + 12 * q + 5) := by rw [hq]; ring
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right ⟨_, e⟩ _) _
