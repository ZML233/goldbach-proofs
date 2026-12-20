import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaResidueFourierInflation.Definitions

/-
Adapted from OpenAI math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Licensed under the Apache License, Version 2.0. See LICENSE.
This file contains changes for the cubic theta prime-power submission.
Upstream source files:
  lean/OAI/NumberTheory/CubicGram/Coordinates.lean
-/

/-! Integral coordinates and the norm formula. -/

namespace OaiCubicThetaPrimePowerCases.CubicFirstMoment

noncomputable section

open scoped BigOperators Classical
open Module

lemma omega_eq : omega = (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  have harg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I / 3 =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [omega, harg, Complex.exp_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hcos, hsin]
  push_cast
  ring

@[simp] lemma omega_re : omega.re = -1 / 2 := by rw [omega_eq]; simp
@[simp] lemma omega_im : omega.im = Real.sqrt 3 / 2 := by rw [omega_eq]; simp

lemma omega_quadratic : omega ^ 2 + omega + 1 = 0 := by
  apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im]
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · ring

lemma exists_coordinates (z : Eisenstein) : ∃ a b : ℤ, (z : ℂ) = a + b * omega := by
  refine Algebra.adjoin_induction (p := fun z _ => ∃ a b : ℤ, z = a + b * omega)
    ?_ ?_ ?_ ?_ z.property
  · intro x hx
    obtain rfl : x = omega := Set.mem_singleton_iff.mp hx
    exact ⟨0, 1, by simp⟩
  · intro a
    exact ⟨a, 0, by simp⟩
  · rintro x y _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a+c,b+d,?_⟩
    push_cast
    ring
  · rintro x y _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c-b*d, a*d+b*c-b*d, ?_⟩
    have h : omega ^ 2 = -omega - 1 := by linear_combination omega_quadratic
    push_cast
    ring_nf
    rw [h]
    ring

lemma coordinates_norm (a b : ℤ) :
    Complex.normSq ((a : ℂ) + b * omega) = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, omega_re, omega_im]
  push_cast
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma coordinates_unique {a b c d : ℤ}
    (h : (a : ℂ) + b * omega = (c : ℂ) + d * omega) : a = c ∧ b = d := by
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, omega_im, omega_re, zero_mul, add_zero, zero_add] at him
  have hs : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
  have hb : b = d := by
    exact_mod_cast mul_right_cancel₀ hs him
  subst d
  have ha : (a : ℂ) = c := add_right_cancel h
  exact ⟨by exact_mod_cast ha, rfl⟩

lemma norm_nonneg (z : Eisenstein) : 0 ≤ norm z := Complex.normSq_nonneg _

lemma normNat_cast (z : Eisenstein) : (normNat z : ℝ) = norm z := by
  obtain ⟨a,b,hz⟩ := exists_coordinates z
  have hn : norm z = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
    rw [norm, hz, coordinates_norm]
  have hm : 0 ≤ a ^ 2 - a * b + b ^ 2 := by exact_mod_cast hn ▸ norm_nonneg z
  have hn' : norm z = ((a ^ 2 - a * b + b ^ 2).toNat : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm, hn]
  rw [normNat, hn', Nat.floor_natCast]

def ofCoords (a b : ℤ) : Eisenstein := a + b * omegaE

@[simp] lemma ofCoords_coe (a b : ℤ) : (ofCoords a b : ℂ) = a + b * omega := rfl

lemma ofCoords_surjective : Function.Surjective (fun p : ℤ × ℤ => ofCoords p.1 p.2) := by
  intro z
  obtain ⟨a,b,h⟩ := exists_coordinates z
  exact ⟨(a,b), Subtype.ext h.symm⟩

lemma ofCoords_injective : Function.Injective (fun p : ℤ × ℤ => ofCoords p.1 p.2) := by
  intro ⟨a,b⟩ ⟨c,d⟩ h
  have hh := coordinates_unique (congrArg (fun z : Eisenstein => (z : ℂ)) h)
  exact Prod.ext hh.1 hh.2

end

end OaiCubicThetaPrimePowerCases.CubicFirstMoment
