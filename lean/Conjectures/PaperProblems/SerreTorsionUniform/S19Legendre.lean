import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S22OverValuationRing
import Conjectures.PaperProblems.SerreTorsionUniform.S23TorsionReduction

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Functions/Legendre.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane ModularForm Matrix Real PeriodPair SetLike
open scoped MatrixGroups CongruenceSubgroup

namespace Modular

noncomputable def modularLambda (τ : ℍ) : ℂ := ((torsionValue 2 ![1, 1]) τ - (torsionValue 2 ![1, 0]) τ) / ((torsionValue 2 ![0, 1]) τ - (torsionValue 2 ![1, 0]) τ)

def legendreJ {K : Type*} [Field K] (l : K) : K := 256 * (l ^ 2 - l + 1) ^ 3 / (l * (l - 1)) ^ 2

theorem map_legendreJ {K L F : Type*} [Field K] [Field L] [FunLike F K L] [RingHomClass F K L]
    (f : F) (l : K) : f (legendreJ l) = legendreJ (f l) := by
  simp [legendreJ, map_ofNat]

variable {N : ℕ} {τ τ' : ℍ} {O : ValuationSubring ℂ}

theorem torsionValue_two_sub_ne_zero (τ : ℍ) :
    (torsionValue 2 ![0, 1]) τ - (torsionValue 2 ![1, 0]) τ ≠ 0 ∧ (torsionValue 2 ![1, 1]) τ - (torsionValue 2 ![1, 0]) τ ≠ 0 ∧ (torsionValue 2 ![1, 1]) τ - (torsionValue 2 ![0, 1]) τ ≠ 0 := by
  simp (disch := decide) [sub_eq_zero, torsionValue_eq_iff]

open WeierstrassCurve in

theorem vieta_torsionValue_two (τ : ℍ) : (torsionValue 2 ![1, 0]) τ + (torsionValue 2 ![0, 1]) τ + (torsionValue 2 ![1, 1]) τ = 0 ∧
    E₄ τ = -48 * ((torsionValue 2 ![1, 0]) τ * (torsionValue 2 ![0, 1]) τ + (torsionValue 2 ![1, 0]) τ * (torsionValue 2 ![1, 1]) τ + (torsionValue 2 ![0, 1]) τ * (torsionValue 2 ![1, 1]) τ) ∧
    E₆ τ = 864 * ((torsionValue 2 ![1, 0]) τ * (torsionValue 2 ![0, 1]) τ * (torsionValue 2 ![1, 1]) τ) := by

  have root (a) (ha : a ≠ 0 := by decide) :
      864 * torsionValue 2 a τ ^ 3 = 18 * E₄ τ * torsionValue 2 a τ + E₆ τ := by
    obtain ⟨e, -, abscissa⟩ := exists_isTorsionBasis (one_smul _ (weierstrassCurve τ)) 2
    obtain ⟨y, hy, point⟩ := abscissa a ha
    have isRoot := Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hy <| by
      rw [← point, ← map_add, CharTwo.add_self_eq_zero, map_zero]
    rw [Polynomial.IsRoot, eval_toPoly_twoTorsionPolynomial] at isRoot
    simp only [weierstrassCurve, b₂, b₄, b₆, VariableChange.one_def, Units.val_one] at isRoot
    linear_combination 216 * isRoot

  grind only [torsionValue_two_sub_ne_zero τ, root ![1, 0], root ![0, 1], root ![1, 1]]

theorem discriminant_eq_prod_sub_sq (τ : ℍ) :
    discriminant τ = 16 * (((torsionValue 2 ![0, 1]) τ - (torsionValue 2 ![1, 0]) τ) * ((torsionValue 2 ![1, 1]) τ - (torsionValue 2 ![1, 0]) τ) * ((torsionValue 2 ![1, 1]) τ - (torsionValue 2 ![0, 1]) τ)) ^ 2 := by
  obtain ⟨sum, h₄, h₆⟩ := vieta_torsionValue_two τ
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, h₄, h₆, eq_neg_of_add_eq_zero_right sum]
  ring

theorem modularLambda_sub_one (τ : ℍ) : modularLambda τ - 1 = ((torsionValue 2 ![1, 1]) τ - (torsionValue 2 ![0, 1]) τ) / ((torsionValue 2 ![0, 1]) τ - (torsionValue 2 ![1, 0]) τ) := by
  rw [modularLambda, div_sub_one (torsionValue_two_sub_ne_zero τ).1, sub_sub_sub_cancel_right]

theorem modularLambda_ne_zero (τ : ℍ) : modularLambda τ ≠ 0 ∧ modularLambda τ - 1 ≠ 0 := by
  rw [modularLambda_sub_one, modularLambda]
  simp [torsionValue_two_sub_ne_zero]

theorem legendreJ_modularLambda (τ : ℍ) : legendreJ (modularLambda τ) = jInvariant τ := by

  obtain ⟨sum, h₄, -⟩ := vieta_torsionValue_two τ
  rw [legendreJ, modularLambda_sub_one, modularLambda, jInvariant, h₄, discriminant_eq_prod_sub_sq]
  field_simp [torsionValue_two_sub_ne_zero τ]
  rw [eq_neg_of_add_eq_zero_right sum]
  ring

theorem modularLambda_eq_iff : modularLambda τ = modularLambda τ' ↔ ∃ g ∈ Γ(2), g • τ = τ' := by
  constructor
  ·

    intro eq
    obtain ⟨sum, E₄_eq, E₆_eq⟩ := vieta_torsionValue_two τ
    obtain ⟨sum', E₄_eq', E₆_eq'⟩ := vieta_torsionValue_two τ'
    have ne := (torsionValue_two_sub_ne_zero τ).1
    have ne' := (torsionValue_two_sub_ne_zero τ').1
    obtain ⟨c, second⟩ : ∃ c, (torsionValue 2 ![0, 1]) τ' - (torsionValue 2 ![1, 0]) τ' = c ^ 2 * ((torsionValue 2 ![0, 1]) τ - (torsionValue 2 ![1, 0]) τ) :=
      (IsAlgClosed.exists_pow_nat_eq _ two_pos).imp fun _ h => (div_eq_iff ne).1 h.symm

    have third : (torsionValue 2 ![1, 1]) τ' - (torsionValue 2 ![1, 0]) τ' = c ^ 2 * ((torsionValue 2 ![1, 1]) τ - (torsionValue 2 ![1, 0]) τ) := by grind [modularLambda]
    have scales (a) : torsionValue 2 a τ' = c ^ 2 * torsionValue 2 a τ := by
      obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = ![1, 0] ∨ a = ![0, 1] ∨ a = ![1, 1] := by
        decide +revert
      · simp

      all_goals grind only
    obtain ⟨h₄, h₆⟩ : c ^ 4 * E₄ τ = E₄ τ' ∧ c ^ 6 * E₆ τ = E₆ τ' := by
      simp only [E₄_eq, E₄_eq', E₆_eq, E₆_eq', scales]
      constructor <;> ring
    obtain ⟨g, rfl, rfl⟩ := exists_smul_eq_and_denom_eq h₄ h₆

    have sign : reduce 2 g * 1 = 1 ∨ reduce 2 g * 1 = -1 :=
      eq_or_eq_neg_of_mulVec (mul_mulVec_eq_zero_iff · _ 1 (isUnit_reduce 2 g)) fun a ne ne' =>
        (torsionValue_eq_iff (τ := g • τ) ne ne').1
          (by rw [mul_one, one_mulVec, torsionValue_smul, scales])
    exact ⟨g, mem_Gamma_iff_reduce.2 (by simpa [CharTwo.neg_eq] using sign), rfl⟩
  ·
    rintro ⟨g, hg, rfl⟩
    have law (a) : torsionValue 2 a (g • τ) = denom g τ ^ 2 * torsionValue 2 a τ := by
      rw [← torsionValue_smul, mem_Gamma_iff_reduce.1 hg, one_mulVec]
    simp only [modularLambda, law, ← mul_sub]
    exact (mul_div_mul_left _ _ (pow_ne_zero 2 (denom_ne_zero g τ))).symm

theorem exists_apply_eq_mul_modularLambda [NeZero N] (even : 2 ∣ N) :
    ∃ f ∈ arithmeticForms N 0, ∀ τ, f 1 τ = 12 ^ 12 * modularLambda τ := by

  let d (a b : Fin 2 → ZMod 2) := torsionForm a - torsionForm b
  have power (a b) (n : ℕ) : d a b ^ n ∈ arithmeticForms 2 (n • 2) :=
    pow_mem_graded n
      (sub_mem (torsionForm_mem_arithmeticForms _) (torsionForm_mem_arithmeticForms _))
  let F := 16 • (d ![0, 1] ![1, 0] ^ 1 * d ![1, 1] ![1, 0] ^ 3 * d ![1, 1] ![0, 1] ^ 2)
  have form : F ∈ arithmeticForms 2 (1 • 2 + 3 • 2 + 2 • 2) :=
    nsmul_mem (mul_mem_graded (mul_mem_graded (power ..) (power ..)) (power ..)) 16
  have formula (τ) : F 1 τ = 12 ^ 12 * modularLambda τ * discriminant τ := by

    simp [F, d, modularLambda, discriminant_eq_prod_sub_sq, map_ofNat, -mulVec_fin_two]
    field [(torsionValue_two_sub_ne_zero τ).1]
  obtain ⟨f, hf, f_eq⟩ := form.exists_apply_eq_mul_div 0 0 1 rfl
  obtain ⟨f', hf', f'_eq⟩ := hf.exists_of_dvd even
  exact ⟨f', hf', fun τ => by simp [f'_eq, map_one, f_eq, formula, discriminant_ne_zero]⟩

theorem modularLambda_mem_modularFunctions [NeZero N] (even : 2 ∣ N)
    (hN : O.valuation (6 * N) = 1) : modularLambda ∈ modularFunctions N O := by

  obtain ⟨f, hf, f_eq⟩ := exists_apply_eq_mul_modularLambda even
  have unit : IsUnit (12 : O) :=
    (O.valuation_eq_one_iff _).2 (mod_cast valuation_six_mul_of_dvd hN even)
  have eq : (12 : O) ^ 12 • modularLambda = f 1 := (funext f_eq).symm
  rw [← Subalgebra.mem_toSubmodule, ← Submodule.smul_mem_iff_of_isUnit _ (unit.pow 12), eq]
  exact hf.mem_modularFunctions

theorem valuation_modularLambda (twelve : O.valuation 12 = 1) (hj : jInvariant τ ∈ O) :
    O.valuation (modularLambda τ) = 1 ∧ O.valuation (modularLambda τ - 1) = 1 := by

  let κ : ℂ := (6 * (2 : ℕ)) ^ 2 / η τ ^ 4
  have unit (a b) (ha : a ≠ 0) (hb : b ≠ 0) (distinct : ¬(a = b ∨ a = -b)) :
      O.valuation (κ * (torsionValue 2 a τ - torsionValue 2 b τ)) = 1 := by
    simpa only [κ, div_mul_eq_mul_div, O.valuation_eq_one_iff, AddSubgroupClass.coe_sub, abscissa,
      ← sub_div, ← mul_sub] using isUnit_abscissa_sub (mod_cast twelve) hj ha hb distinct

  have scale (x y : ℂ) : O.valuation (x / y) = O.valuation (κ * x) / O.valuation (κ * y) := by
    rw [← map_div₀, mul_div_mul_left _ _ (by simp [κ, eta_ne_zero τ.im_pos])]
  rw [modularLambda_sub_one, modularLambda]
  simp (disch := decide) only [scale, unit, div_one, and_self]

end Modular
