import Mathlib.Data.Nat.GCD.Basic

theorem Conjectures.CenterManuscripts.QuadForbiddenSplits : (by
  classical
  exact ∀ s t f : ℕ, 0<s → 0<t → (f=1 ∨ f=3) → Nat.Coprime s (f*t) → ((s=f*t ∨ f*t=3*s) ↔ ((s=1 ∧ t=1) ∨ (f=1 ∧ s=1 ∧ t=3)))) := by
  intro s t f hs ht hf hc
  constructor
  · intro h
    have hd : s ∣ f*t := by
      rcases h with h | h
      · rw [← h] <;> exact dvd_refl _
      · exact ⟨3, by rw [h, mul_comm]⟩
    have he := hc.eq_one_of_dvd hd
    rcases hf with rfl | rfl <;> omega
  · intro h
    rcases hf with rfl | rfl <;> omega
