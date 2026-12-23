import Mathlib

theorem Conjectures.CenterManuscripts.CoordinateRingInverse : (by
  classical
  exact ∀ (R : Type) [CommRing R] (c h u : R), h*u=1 → Function.LeftInverse (fun y => (y-c)*u) (fun z => c+h*z) ∧ Function.RightInverse (fun y => (y-c)*u) (fun z => c+h*z)) := by
  intro R _ c h u hu
  constructor
  · intro z
    dsimp
    calc (c + h * z - c) * u = (h * u) * z := by ring
      _ = z := by rw [hu, one_mul]
  · intro y
    dsimp
    calc c + h * ((y - c) * u) = c + (h * u) * (y - c) := by ring
      _ = y := by rw [hu]; ring
