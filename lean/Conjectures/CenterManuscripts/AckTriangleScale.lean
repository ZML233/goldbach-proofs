import Mathlib

theorem Conjectures.CenterManuscripts.AckTriangleScale : (by
  classical
  exact ∀ d k : ℚ, 0 < k → ((fun d : ℚ => ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a^2+b^2=c^2 ∧ a*b/2=d) (k^2*d) ↔ (fun d : ℚ => ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a^2+b^2=c^2 ∧ a*b/2=d) d)) := by
  intro d k hk
  have hk0 : k ≠ 0 := ne_of_gt hk
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hp, harea⟩
    refine ⟨a / k, b / k, c / k, div_pos ha hk, div_pos hb hk, div_pos hc hk, ?_, ?_⟩
    · field_simp; nlinarith [hp]
    · have harea' : a * b / 2 = k^2 * d := harea
      field_simp
      nlinarith [harea']
  · rintro ⟨a, b, c, ha, hb, hc, hp, harea⟩
    refine ⟨k * a, k * b, k * c, mul_pos hk ha, mul_pos hk hb, mul_pos hk hc, ?_, ?_⟩
    · nlinarith [hp, sq_nonneg k]
    · nlinarith [harea]
