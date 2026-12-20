import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaResidueFourierInflation.EuclideanDomain

/-
Adapted from OpenAI math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Licensed under the Apache License, Version 2.0. See LICENSE.
This file contains changes for the cubic theta prime-power submission.
Upstream source files:
  lean/OAI/NumberTheory/CubicGram/LatticePoisson.lean
  lean/OAI/NumberTheory/CubicGram/GaussCharacters.lean
  lean/OAI/NumberTheory/CubicGram/PeriodicPoisson.lean
-/

/-! The trace pairing and the inverse different. -/

namespace OaiCubicThetaPrimePowerCases.CubicFirstMoment

noncomputable section

open scoped BigOperators Classical
open Module

def complexOfRealCoords : (Fin 2 → ℝ) →ₗ[ℝ] ℂ where
  toFun x := (x 0 : ℂ) + (x 1 : ℂ) * omega
  map_add' x y := by simp only [Pi.add_apply, Complex.ofReal_add]; ring
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul]
    ring

lemma complexOfRealCoords_injective : Function.Injective complexOfRealCoords := by
  intro x y h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  change ((x 0 : ℂ) + (x 1 : ℂ) * omega).im =
    ((y 0 : ℂ) + (y 1 : ℂ) * omega).im at him
  change ((x 0 : ℂ) + (x 1 : ℂ) * omega).re =
    ((y 0 : ℂ) + (y 1 : ℂ) * omega).re at hre
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    omega_im, omega_re, zero_mul, zero_add, add_zero] at him
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    omega_im, omega_re, zero_mul, sub_zero] at hre
  have hs : 0 < Real.sqrt (3 : ℝ) := by positivity
  have he : x 1 = y 1 := (mul_right_cancel₀ (by positivity : Real.sqrt (3 : ℝ) / 2 ≠ 0)) him
  ext i
  fin_cases i
  · change x 0 = y 0
    linarith
  · exact he

lemma complexOfRealCoords_surjective : Function.Surjective complexOfRealCoords := by
  intro z
  refine ⟨![z.re + z.im / Real.sqrt 3, 2 * z.im / Real.sqrt 3], ?_⟩
  exact (complex_coordinates z).symm

def eisensteinRealCoords : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  (LinearEquiv.ofBijective complexOfRealCoords
    ⟨complexOfRealCoords_injective, complexOfRealCoords_surjective⟩).toContinuousLinearEquiv

@[simp] lemma eisensteinRealCoords_apply (x : Fin 2 → ℝ) :
    eisensteinRealCoords x = (x 0 : ℂ) + (x 1 : ℂ) * omega := rfl

def traceLambda : ℂ := 1 + 2 * omega

lemma traceLambda_eq : traceLambda = (Real.sqrt 3 : ℂ) * Complex.I := by
  rw [traceLambda, omega_eq]
  push_cast
  ring

lemma traceLambda_ne_zero : traceLambda ≠ 0 := by
  rw [traceLambda_eq]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero

def tracePair (z w : ℂ) : ℝ := 2 * (z * w).re

def dualRealCoords (y : Fin 2 → ℝ) : ℂ :=
  ((y 0 / 2 : ℝ) : ℂ) - (((y 0 + 2 * y 1) / (2 * Real.sqrt 3) : ℝ) : ℂ) * Complex.I

lemma dualRealCoords_trace (x y : Fin 2 → ℝ) :
    tracePair (eisensteinRealCoords x) (dualRealCoords y) = ∑ i, x i * y i := by
  have hs : Real.sqrt (3 : ℝ) ≠ 0 := by positivity
  simp only [tracePair, eisensteinRealCoords_apply, dualRealCoords,
    Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.sub_im, Complex.mul_im, omega_re, omega_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, zero_add, add_zero,
    zero_sub, sub_zero, mul_one, Fin.sum_univ_two]
  field_simp
  ring

lemma dualRealCoords_eq (y : Fin 2 → ℝ) :
    dualRealCoords y =
      ((y 0 + y 1 : ℝ) + (y 0 : ℂ) * omega) / traceLambda := by
  apply (eq_div_iff traceLambda_ne_zero).mpr
  rw [traceLambda_eq, omega_eq]
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [dualRealCoords]
  push_cast
  field_simp
  linear_combination -(y 0 + 2 * y 1 : ℂ) * (Complex.I_sq)

lemma tracePair_add_left (z x w : ℂ) :
    tracePair (z + x) w = tracePair z w + tracePair x w := by
  simp only [tracePair, add_mul, Complex.add_re]
  ring

lemma omega_star : star omega = -1 - omega := by
  apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im]
  norm_num

lemma trace_pair_lattice {z : ℂ} {n k : ℤ}
    (h₁ : z + star z = n) (h₂ : omega*z + star (omega*z) = k) :
    3*z = ((n-k : ℤ) : ℂ) + ((-n-2*k : ℤ) : ℂ)*omega := by
  push_cast
  rw [star_mul, omega_star] at h₂
  linear_combination (1-omega)*h₁ - (1+2*omega)*h₂ + 2*(z-star z)*omega_quadratic

lemma tracePair_div_lambda_integral (z : Eisenstein) :
    ∃ n : ℤ, tracePair (z : ℂ) (1 / traceLambda) = (n : ℝ) := by
  obtain ⟨⟨a,b⟩, rfl⟩ := ofCoords_surjective z
  refine ⟨b, ?_⟩
  have hd : dualRealCoords ![0, 1] = 1 / traceLambda := by
    rw [dualRealCoords_eq]
    simp
  have hc : (ofCoords a b : ℂ) = eisensteinRealCoords ![(a : ℝ), (b : ℝ)] := by
    simp [eisensteinRealCoords_apply, ofCoords_coe]
  rw [hc, ← hd, dualRealCoords_trace]
  simp [Fin.sum_univ_two]

lemma fourierChar_int (n : ℤ) : (Real.fourierChar (n : ℝ) : ℂ) = 1 := by
  rw [Real.fourierChar_apply]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I n using 1
  congr 1
  ring

lemma tracePhase_div_lambda_one (z : Eisenstein) :
    (Real.fourierChar (tracePair (z : ℂ) (1 / traceLambda)) : ℂ) = 1 := by
  obtain ⟨n, hn⟩ := tracePair_div_lambda_integral z
  rw [hn, fourierChar_int]

lemma tracePhase_congr {c v w : Eisenstein} (hc : c ≠ 0) (h : Eisenstein)
    (he : Ideal.Quotient.mk (modulus c) v = Ideal.Quotient.mk (modulus c) w) :
    (Real.fourierChar (tracePair (v : ℂ) ((h : ℂ) / ((c : ℂ) * traceLambda))) : ℂ) =
      (Real.fourierChar (tracePair (w : ℂ) ((h : ℂ) / ((c : ℂ) * traceLambda))) : ℂ) := by
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  have hc' : (c : ℂ) ≠ 0 := fun h => hc (Subtype.ext h)
  have hv : (v : ℂ) = (w : ℂ) + (c : ℂ) * (k : ℂ) := by
    exact_mod_cast (show v = w+c*k by linear_combination hk)
  rw [hv, tracePair_add_left, AddChar.map_add_eq_mul, Circle.coe_mul]
  have hp : tracePair ((c : ℂ) * (k : ℂ)) ((h : ℂ) / ((c : ℂ) * traceLambda)) =
      tracePair ((k*h : Eisenstein) : ℂ) (1 / traceLambda) := by
    unfold tracePair
    congr 2
    push_cast
    field_simp
  rw [hp, tracePhase_div_lambda_one, mul_one]

end

end OaiCubicThetaPrimePowerCases.CubicFirstMoment
