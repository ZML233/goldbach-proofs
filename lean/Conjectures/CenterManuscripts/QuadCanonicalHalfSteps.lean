import Mathlib

theorem Conjectures.CenterManuscripts.QuadCanonicalHalfSteps : (by
  classical
  exact ((Finset.Icc 1 (840 : ℕ)).filter (fun m => 1 < m ∧ m ∣ 840 ∧ (Odd m ∨ 8 ∣ m))).card = 15) := by
  let I := Finset.Icc 1 (840 : ℕ)
  have eq : I.filter (fun m => 1 < m ∧ m ∣ 840 ∧ (Odd m ∨ 8 ∣ m)) =
      I.filter (fun m => 1 < m ∧ m ∣ 840 ∧ (m % 2 = 1 ∨ 8 ∣ m)) := by
    ext m
    simp only [Finset.mem_filter, Nat.odd_iff]
  rw [eq]
  decide +kernel
