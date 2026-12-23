import Mathlib

theorem Conjectures.CenterManuscripts.QuadSlopeParameters : (by
  classical
  exact ∀ k s t f u v : ℤ, 0<k → 0<s → 0<t → 0<f → 2*u=k*(s+f*t) → 2*v=k*(f*t-s) → u>|v| ∧ u^2-v^2=k^2*f*s*t ∧ (v=0 ↔ s=f*t) ∧ (u=2*v ↔ f*t=3*s)) := by
  intro k s t f u v hk hs ht hf hu hv
  have ha : 0 < k * s := mul_pos hk hs
  have hb : 0 < k * (f * t) := mul_pos hk (mul_pos hf ht)
  have hu' : 2 * u = k * s + k * (f * t) := by rw [hu]; ring
  have hv' : 2 * v = k * (f * t) - k * s := by rw [hv]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · show |v| < u
    rw [abs_lt]
    constructor <;> linarith
  · have e0 : (2 * u) ^ 2 - (2 * v) ^ 2 = 4 * (k ^ 2 * f * s * t) := by rw [hu, hv]; ring
    linarith
  · constructor
    · intro h0
      have e1 : k * (f * t - s) = 0 := by rw [← hv, h0]; ring
      rcases mul_eq_zero.mp e1 with h | h
      · omega
      · linarith
    · intro h0
      have e1 : 2 * v = 0 := by rw [hv, h0]; ring
      linarith
  · constructor
    · intro h0
      have e1 : k * (3 * s - f * t) = 0 := by linear_combination -hu + 2 * hv + 2 * h0
      rcases mul_eq_zero.mp e1 with h | h
      · omega
      · linarith
    · intro h0
      rw [h0] at hu hv
      have e1 : 2 * u = 2 * (2 * v) := by rw [hu, hv]; ring
      linarith
