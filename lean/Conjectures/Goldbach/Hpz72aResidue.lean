import Mathlib

namespace Hpz72R

theorem cop (c x y : ℕ) (h : Nat.Coprime x y) : Nat.Coprime y (x ^ 2 + c * y ^ 2) := by
  rw [show x ^ 2 + c * y ^ 2 = x ^ 2 + (c * y) * y by ring, Nat.coprime_add_mul_right_right]
  exact (Nat.Coprime.pow_right 2 h.symm)

end Hpz72R


theorem Conjectures.Goldbach.Hpz72aResidue : (by
  classical
  exact
    ∀ (c d : ℕ), 0 < c → 0 < d →
      let S := {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧ p.1^2+c*p.2^2 = d}
      let ok := fun (p : ℕ × ℕ) (r : ℕ) => r < d ∧
        Nat.ModEq d (r*p.2) p.1 ∧ d ∣ (r^2+c)
      ∃ f : ℕ × ℕ → ℕ, Set.InjOn f S ∧
        ∀ p ∈ S, ok p (f p) ∧ ∀ r, ok p r → r = f p) := by
  intro c d hc hd S ok
  haveI : NeZero d := ⟨hd.ne'⟩
  refine ⟨fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)⁻¹).val, ?_, ?_⟩
  · -- injectivity
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' heq
    obtain ⟨hx, hy, hxy, hdef⟩ := hp
    obtain ⟨hx', hy', hxy', hdef'⟩ := hp'
    simp only at hx hy hxy hdef hx' hy' hxy' hdef' heq
    have hc1 : Nat.Coprime y d := hdef ▸ Hpz72R.cop c x y hxy
    have hc2 : Nat.Coprime y' d := hdef' ▸ Hpz72R.cop c x' y' hxy'
    have hi1 := ZMod.coe_mul_inv_eq_one y hc1
    have hi2 := ZMod.coe_mul_inv_eq_one y' hc2
    set r : ZMod d := (x : ZMod d) * (y : ZMod d)⁻¹ with hr
    have hr' : (x' : ZMod d) * (y' : ZMod d)⁻¹ = r := by
      rw [← ZMod.natCast_zmod_val ((x' : ZMod d) * (y' : ZMod d)⁻¹), ← heq, ZMod.natCast_zmod_val]
    have e1 : r * y = x := by rw [hr, mul_assoc, mul_comm _ (y : ZMod d), hi1, mul_one]
    have e2 : r * y' = x' := by rw [← hr', mul_assoc, mul_comm _ (y' : ZMod d), hi2, mul_one]
    have hd0 : ((x : ZMod d)) ^ 2 + (c : ZMod d) * (y : ZMod d) ^ 2 = 0 := by
      have : ((x ^ 2 + c * y ^ 2 : ℕ) : ZMod d) = 0 := by rw [hdef]; exact ZMod.natCast_self d
      push_cast at this; exact this
    have hrr : r ^ 2 + (c : ZMod d) = 0 := by
      have := hd0
      rw [← e1] at this
      have hy0 : (y : ZMod d) * (y : ZMod d)⁻¹ = 1 := hi1
      linear_combination ((y : ZMod d)⁻¹) ^ 2 * this - (c : ZMod d) * (1 + (y : ZMod d) * (y : ZMod d)⁻¹) * hy0
        - r ^ 2 * (1 + (y : ZMod d) * (y : ZMod d)⁻¹) * hy0
    have hB : (d : ℤ) ∣ (x : ℤ) * y' - (x' : ℤ) * y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [← e1, ← e2]; ring
    have hA : (d : ℤ) ∣ (x : ℤ) * x' + (c : ℤ) * y * y' := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [← e1, ← e2]; linear_combination (y : ZMod d) * (y' : ZMod d) * hrr
    obtain ⟨A, hA⟩ := hA
    obtain ⟨B, hB⟩ := hB
    have hid : ((x : ℤ) * x' + (c : ℤ) * y * y') ^ 2 + (c : ℤ) * ((x : ℤ) * y' - (x' : ℤ) * y) ^ 2
        = (d : ℤ) * d := by
      have h1 : ((x : ℤ) ^ 2 + (c : ℤ) * y ^ 2) = d := by exact_mod_cast hdef
      have h2 : ((x' : ℤ) ^ 2 + (c : ℤ) * y' ^ 2) = d := by exact_mod_cast hdef'
      calc ((x : ℤ) * x' + (c : ℤ) * y * y') ^ 2 + (c : ℤ) * ((x : ℤ) * y' - (x' : ℤ) * y) ^ 2
          = ((x : ℤ) ^ 2 + (c : ℤ) * y ^ 2) * ((x' : ℤ) ^ 2 + (c : ℤ) * y' ^ 2) := by ring
        _ = (d : ℤ) * d := by rw [h1, h2]
    rw [hA, hB] at hid
    have hdpos : (0 : ℤ) < d := by exact_mod_cast hd
    have hAB : A ^ 2 + (c : ℤ) * B ^ 2 = 1 := by
      have : (d : ℤ) * d * (A ^ 2 + (c : ℤ) * B ^ 2) = (d : ℤ) * d * 1 := by linear_combination hid
      exact mul_left_cancel₀ (by positivity) this
    have hB0 : B = 0 := by
      by_contra hB0
      have hB2 : 1 ≤ B ^ 2 := by
        have := pow_pos (abs_pos.mpr hB0) 2
        rw [sq_abs] at this; omega
      have hc1' : (1 : ℤ) ≤ c := by exact_mod_cast hc
      have hA2 : A ^ 2 = 0 := by nlinarith [sq_nonneg A]
      have hA0 : A = 0 := pow_eq_zero_iff (by norm_num) |>.mp hA2
      rw [hA0, mul_zero] at hA
      have : (0 : ℤ) < (x : ℤ) * x' + (c : ℤ) * y * y' := by positivity
      linarith
    rw [hB0, mul_zero, sub_eq_zero] at hB
    have hnat : x * y' = x' * y := by exact_mod_cast hB
    have h1 : x ∣ x' := hxy.dvd_of_dvd_mul_right ⟨y', hnat.symm⟩
    have h2 : x' ∣ x := hxy'.dvd_of_dvd_mul_right ⟨y, hnat⟩
    have hxx : x = x' := Nat.dvd_antisymm h1 h2
    subst hxx
    have : y = y' := Nat.eq_of_mul_eq_mul_left hx (by linarith)
    rw [this]
  · rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy, hxy, hdef⟩ := hp
    simp only at hx hy hxy hdef ⊢
    have hc1 : Nat.Coprime y d := hdef ▸ Hpz72R.cop c x y hxy
    have hi1 := ZMod.coe_mul_inv_eq_one y hc1
    set r : ZMod d := (x : ZMod d) * (y : ZMod d)⁻¹ with hr
    have e1 : r * y = x := by rw [hr, mul_assoc, mul_comm _ (y : ZMod d), hi1, mul_one]
    have hd0 : ((x : ZMod d)) ^ 2 + (c : ZMod d) * (y : ZMod d) ^ 2 = 0 := by
      have : ((x ^ 2 + c * y ^ 2 : ℕ) : ZMod d) = 0 := by rw [hdef]; exact ZMod.natCast_self d
      push_cast at this; exact this
    have hrr : r ^ 2 + (c : ZMod d) = 0 := by
      have := hd0
      rw [← e1] at this
      linear_combination ((y : ZMod d)⁻¹) ^ 2 * this - (c : ZMod d) * (1 + (y : ZMod d) * (y : ZMod d)⁻¹) * hi1
        - r ^ 2 * (1 + (y : ZMod d) * (y : ZMod d)⁻¹) * hi1
    refine ⟨⟨ZMod.val_lt r, ?_, ?_⟩, ?_⟩
    · rw [← ZMod.natCast_eq_natCast_iff]; push_cast; rw [ZMod.natCast_zmod_val]; exact e1
    · rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]; exact hrr
    · rintro s ⟨hs, hs2, _⟩
      rw [← ZMod.natCast_eq_natCast_iff] at hs2
      push_cast at hs2
      have : (s : ZMod d) = r := by
        rw [hr, ← hs2, mul_assoc, hi1, mul_one]
      rw [← this, ZMod.val_cast_of_lt hs]
