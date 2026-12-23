import Mathlib

theorem Conjectures.CenterManuscripts.OrbitFiniteStrip :
    (by
  classical
  exact ∀ (V : Type) (X Y : ℕ → V) (s : Finset ℕ) (b : V → Bool),
    (∀ v, b v = true ↔ ∃ m, Y m = v) →
    (s.toList.any (fun n => b (X n)) = true ↔ ∃ n ∈ s, ∃ m, X n = Y m)) := by
  classical
  intro V X Y s b hb
  rw [List.any_eq_true]
  constructor
  · rintro ⟨n, hnl, hbn⟩
    have hns : n ∈ s := by simpa using hnl
    rcases (hb (X n)).mp hbn with ⟨m, hm⟩
    exact ⟨n, hns, m, hm.symm⟩
  · rintro ⟨n, hns, m, hm⟩
    exact ⟨n, by simpa using hns, (hb (X n)).mpr ⟨m, hm.symm⟩⟩
