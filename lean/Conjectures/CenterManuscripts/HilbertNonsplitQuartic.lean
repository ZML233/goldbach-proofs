import Mathlib

theorem Conjectures.CenterManuscripts.HilbertNonsplitQuartic : (by
  classical
  exact (¬ ∃ x t : ℚ, x*t^2 = x^2+1) ∧ (∀ x v : ℚ, x*v^2 = (x+1)^2*(x^2+1) ↔ x = -1 ∧ v = 0) ∧ (∀ x y : ℚ, y^2 = x^3+x ↔ x = 0 ∧ y = 0)) := by
  have key : ¬ ∃ x t : ℚ, x * t ^ 2 = x ^ 2 + 1 := by
    rintro ⟨x, t, h⟩
    have hx : 0 < x := by
      by_contra hc
      have hx' : x ≤ 0 := not_lt.mp hc
      nlinarith [sq_nonneg t, sq_nonneg x, mul_nonneg (neg_nonneg.mpr hx') (sq_nonneg t)]
    obtain ⟨a, b, ha, hb, hcop, hxab⟩ : ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ IsCoprime a b ∧ x = (a:ℚ) / (b:ℚ) := by
      refine ⟨x.num, (x.den : ℤ), Rat.num_pos.mpr hx, by exact_mod_cast x.den_pos, ?_, ?_⟩
      · rw [Int.isCoprime_iff_gcd_eq_one]
        have hr := x.reduced
        simpa [Int.gcd] using hr
      · exact_mod_cast (Rat.num_div_den x).symm
    have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hxb : x * (b:ℚ) = (a:ℚ) := by
      rw [hxab]
      field_simp
    have hN : IsSquare (((a * b * (a ^ 2 + b ^ 2) : ℤ)) : ℚ) := by
      refine ⟨x * t * (b:ℚ) ^ 2, ?_⟩
      push_cast
      rw [← hxb]
      linear_combination (-(x * (b:ℚ) ^ 4)) * h
    rw [Rat.isSquare_intCast_iff] at hN
    obtain ⟨z, hz⟩ := hN
    have hz2 : a * b * (a ^ 2 + b ^ 2) = z ^ 2 := by
      rw [hz]
      ring
    have c1 : IsCoprime a (a ^ 2 + b ^ 2) := by
      have h1 : IsCoprime a (b ^ 2) := hcop.pow_right
      have h2 : IsCoprime a (b ^ 2 + a * a) := h1.add_mul_left_right a
      have e : a ^ 2 + b ^ 2 = b ^ 2 + a * a := by ring
      rw [e]
      exact h2
    have c2 : IsCoprime b (a ^ 2 + b ^ 2) := by
      have h1 : IsCoprime b (a ^ 2) := hcop.symm.pow_right
      have h2 : IsCoprime b (a ^ 2 + b * b) := h1.add_mul_left_right b
      have e : a ^ 2 + b ^ 2 = a ^ 2 + b * b := by ring
      rw [e]
      exact h2
    obtain ⟨a0, ha0⟩ := Int.sq_of_isCoprime (IsCoprime.mul_right hcop c1) (show a * (b * (a ^ 2 + b ^ 2)) = z ^ 2 by rw [← hz2]; ring)
    obtain ⟨b0, hb0⟩ := Int.sq_of_isCoprime (IsCoprime.mul_right hcop.symm c2) (show b * (a * (a ^ 2 + b ^ 2)) = z ^ 2 by rw [← hz2]; ring)
    obtain ⟨c0, hc0⟩ := Int.sq_of_isCoprime (IsCoprime.mul_right c1.symm c2.symm) (show (a ^ 2 + b ^ 2) * (a * b) = z ^ 2 by rw [← hz2]; ring)
    have ha1 : a = a0 ^ 2 := by
      rcases ha0 with h1 | h1
      · exact h1
      · exfalso
        nlinarith [sq_nonneg a0]
    have hb1 : b = b0 ^ 2 := by
      rcases hb0 with h1 | h1
      · exact h1
      · exfalso
        nlinarith [sq_nonneg b0]
    have hc1 : a ^ 2 + b ^ 2 = c0 ^ 2 := by
      rcases hc0 with h1 | h1
      · exact h1
      · exfalso
        nlinarith [sq_nonneg c0, sq_nonneg a, sq_nonneg b]
    have ha00 : a0 ≠ 0 := by
      rintro rfl
      rw [ha1] at ha
      norm_num at ha
    have hb00 : b0 ≠ 0 := by
      rintro rfl
      rw [hb1] at hb
      norm_num at hb
    apply not_fermat_42 ha00 hb00 (c := c0)
    rw [← hc1, ha1, hb1]
    ring
  refine ⟨key, ?_, ?_⟩
  · intro x v
    constructor
    · intro h
      by_cases hx : x = -1
      · subst hx
        have hv : v ^ 2 = 0 := by nlinarith
        exact ⟨rfl, pow_eq_zero_iff (two_ne_zero) |>.mp hv⟩
      · exfalso
        apply key
        have hx1 : x + 1 ≠ 0 := fun h0 => hx (by linarith)
        refine ⟨x, v / (x + 1), ?_⟩
        rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hx1)]
        linear_combination h
    · rintro ⟨rfl, rfl⟩
      norm_num
  · intro x y
    constructor
    · intro h
      by_cases hx : x = 0
      · subst hx
        have hy : y ^ 2 = 0 := by
          rw [h]
          ring
        exact ⟨rfl, pow_eq_zero_iff (two_ne_zero) |>.mp hy⟩
      · exfalso
        apply key
        refine ⟨x, y / x, ?_⟩
        rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hx)]
        linear_combination x * h
    · rintro ⟨rfl, rfl⟩
      norm_num
