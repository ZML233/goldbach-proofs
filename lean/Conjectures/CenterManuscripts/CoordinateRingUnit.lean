import Mathlib

theorem Conjectures.CenterManuscripts.CoordinateRingUnit : (by
  classical
  exact ∀ (R : Type) [CommRing R] (A B h g Q : R), A*h+B*g=1 → g+h*Q=0 → h*(A-B*Q)=1 ∧ IsUnit h) := by
  intro R _ A B h g Q h1 h2
  have hg : g = -h * Q := by linear_combination h2
  rw [hg] at h1
  have hinv : h * (A - B * Q) = 1 := by
    linear_combination h1
  refine ⟨hinv, ?_⟩
  exact ⟨⟨h, A - B * Q, hinv, by rw [mul_comm]; exact hinv⟩, rfl⟩
