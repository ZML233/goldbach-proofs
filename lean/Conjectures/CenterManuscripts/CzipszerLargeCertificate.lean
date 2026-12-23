import Mathlib

theorem Conjectures.CenterManuscripts.CzipszerLargeCertificate : (by
  classical
  exact ∃ A : Finset ℤ, A.card=22 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 22 → 8 ≤ (A.filter (fun x => x+(k:ℤ) ∈ A)).card) := by
  refine ⟨({(30:ℤ), (35:ℤ), (37:ℤ), (44:ℤ), (45:ℤ), (46:ℤ), (47:ℤ), (48:ℤ), (49:ℤ), (50:ℤ), (51:ℤ), (52:ℤ), (53:ℤ), (56:ℤ), (57:ℤ), (59:ℤ), (65:ℤ), (66:ℤ), (67:ℤ), (68:ℤ), (69:ℤ), (70:ℤ)} : Finset ℤ), ?_⟩
  constructor
  · decide +kernel
  · intro k hk1 hk22
    interval_cases k <;> decide +kernel
