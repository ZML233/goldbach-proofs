import Mathlib

theorem Conjectures.CenterManuscripts.FibrePointBijection : (by
  classical
  exact ∀ (K : Type) [Field K] (G : K → K → K) (h : K → K) (c : K), (∀ x, h x = 0 → G x c ≠ 0) → Set.BijOn (fun p : K × K => (p.1, c + h p.1 * p.2)) {p | G p.1 (c + h p.1 * p.2) = 0} {p | G p.1 p.2 = 0 ∧ h p.1 ≠ 0}) := by
  intro K _ G h c h0
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, t⟩ hG
    change G x (c + h x * t) = 0 at hG
    refine ⟨hG, ?_⟩
    intro hx
    rw [hx, zero_mul, add_zero] at hG
    exact h0 x hx hG
  · rintro ⟨x1, t1⟩ h1 ⟨x2, t2⟩ h2 heq
    change G x1 (c + h x1 * t1) = 0 at h1
    have hx : x1 = x2 := (Prod.mk.inj heq).1
    subst hx
    have hy : c + h x1 * t1 = c + h x1 * t2 := (Prod.mk.inj heq).2
    have hmul : h x1 * t1 = h x1 * t2 := add_left_cancel hy
    have hh : h x1 ≠ 0 := by
      intro hx0
      rw [hx0, zero_mul, add_zero] at h1
      exact h0 x1 hx0 h1
    have ht : t1 = t2 := mul_left_cancel₀ hh hmul
    subst ht
    rfl
  · rintro ⟨x, y⟩ ⟨hG, hh⟩
    change G x y = 0 at hG
    change h x ≠ 0 at hh
    refine ⟨(x, (y - c) / h x), ?_, ?_⟩
    · change G x (c + h x * ((y - c) / h x)) = 0
      rw [mul_div_cancel₀ _ hh, add_sub_cancel]
      exact hG
    · exact Prod.ext rfl (by show c + h x * ((y - c) / h x) = y; rw [mul_div_cancel₀ _ hh, add_sub_cancel])
