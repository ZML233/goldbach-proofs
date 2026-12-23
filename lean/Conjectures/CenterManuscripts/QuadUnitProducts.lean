import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.CenterManuscripts.QuadUnitProducts : (by
  classical
  exact ∀ b : ℤ, 8 ∣ b-1 → 128 ∣ (b-1)*(b-9) ∧ 128 ∣ (9*b-1)*(b-1)) := by
  intro b hb
  obtain ⟨a, ha⟩ := hb
  let k := a / 2
  have h : b = 16*k + 1 ∨ b = 16*k + 9 := by unfold k; omega
  rcases h with h | h
  · rw [h]
    exact ⟨⟨k*(2*k-1), by ring⟩, ⟨k*(1+18*k), by ring⟩⟩
  · rw [h]
    exact ⟨⟨k*(2*k+1), by ring⟩, ⟨(2*k+1)*(5+9*k), by ring⟩⟩
