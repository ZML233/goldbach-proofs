import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S10Arithmetic
import Conjectures.PaperProblems.SerreTorsionUniform.S18InvariantDerivative

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Functions/OverValuationRing.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane LaurentSeries CongruenceSubgroup SetLike
open ModularGroup (sl_moeb)
open scoped MatrixGroups Manifold

namespace Modular

variable {N : ℕ} {O : ValuationSubring ℂ} {h : ℍ → ℂ} {τ : ℍ}

variable (N O) in

noncomputable def modularFunctions : Subalgebra O (ℍ → ℂ) where
  carrier := {h | ∃ f ∈ forms N SL(2, ZMod N) 0,
    (∀ g, (f g).series ∈ coeffSubring O.toSubring) ∧ f 1 = h}; add_mem' := by
    rintro _ _ ⟨f, form, mem, rfl⟩ ⟨f', form', mem', rfl⟩
    exact ⟨f + f', add_mem form form', fun g => add_mem (mem g) (mem' g), rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, form, mem, rfl⟩ ⟨f', form', mem', rfl⟩
    exact ⟨f * f', by simpa using mul_mem_graded form form',
      fun g => mul_mem (mem g) (mem' g), rfl⟩
  algebraMap_mem' c := ⟨_, algebraMap_mem_graded _ c.1,
    by simpa using single_mem_coeffSubring (S := O.toSubring) 0 c.2, rfl⟩

theorem modularFunctions.holo [NeZero N] (h : modularFunctions N O) : MDiff h.1 := by
  obtain ⟨-, f, -, -, rfl⟩ := h
  exact (f 1).mdifferentiable

section

variable (hh : h ∈ modularFunctions N O)
include hh

theorem apply_smul_of_mem_modularFunctions {γ : SL(2, ℤ)} (hγ : γ ∈ Γ(N)) (τ : ℍ) :
    h (γ • τ) = h τ := by
  obtain ⟨f, form, -, rfl⟩ := hh
  simpa [Gamma_mem'.1 hγ] using form γ 1 τ

theorem mem_modularFunctions_of_dvd {M : ℕ} [NeZero M] (dvd : N ∣ M) :
    h ∈ modularFunctions M O := by

  obtain ⟨f, form, mem, rfl⟩ := hh
  let π := Matrix.SpecialLinearGroup.map (n := Fin 2) (ZMod.castHom dvd (ZMod N))
  have reduces (γ : SL(2, ℤ)) : π γ = γ := Subtype.ext (mapMatrix_reduce dvd γ)
  obtain ⟨d, rfl⟩ := dvd
  have := NeZero.mk (right_ne_zero_of_mul (NeZero.ne (N * d)))

  let F (g) :=
    ((hasQExpansion_substXPow_iff (n := d) rfl).2 (f (π g)).hasQExpansion).toQSeriesFunction
  exact ⟨F, fun γ g => by simpa [F, reduces] using form γ (π g),
    fun _ => substXPow_mem_coeffSubring d (mem _), by simp [F]⟩

variable [NeZero N]

theorem apply_mem_of_mem_modularFunctions (hj : jInvariant τ ∈ O) : h τ ∈ O := by
  obtain ⟨f, form, mem, rfl⟩ := hh
  exact apply_mem_of_mem_forms form mem hj 1

theorem invariantDeriv_mem_modularFunctions (hN : (1 / N : ℂ) ∈ O) :
    invariantDeriv h ∈ modularFunctions N O := by
  obtain ⟨f, form, mem, rfl⟩ := hh
  refine ⟨_, invariantDeriv_mem_forms form, fun g => ?_, (f 1).coe_invariantDeriv⟩
  simpa using smul_invariantDeriv_mem_coeffSubring (mem g) hN

end

variable [NeZero N]

theorem mem_modularFunctions_of_mul_pow_mem {z : ℂ} {m : ℕ} (hz : z ∈ O) (hh : MDiff h)
    (mem : h * (fun τ => jInvariant τ - z) ^ m ∈ modularFunctions N O) :
    h ∈ modularFunctions N O := by

  let J := (jFunction N - algebraMap ℂ _ z) ^ m
  have monic : StartsWith J.series (m * -N) 1 := by
    simpa [J] using (startsWith_jFunction_sub N z).pow m
  have ne := monic.ne_zero one_ne_zero
  have J_mem : J.series ∈ coeffSubring O.toSubring := by
    simpa [J] using! pow_mem
      (sub_mem (levelOneMonomial_mem_coeffSubring O.toSubring) (single_mem_coeffSubring 0 hz)) m
  have inv_mem : J.series ^ (-1 : ℤ) ∈ coeffSubring O.toSubring :=
    monic.zpow_mem_coeffSubring J_mem (-1)

  obtain ⟨f, form, f_mem, first⟩ := mem
  replace first : f 1 = h * J := by simpa [J] using! first
  have invariant (γ : SL(2, ℤ)) (τ) : J (γ • τ) = J τ := by
    simp [J, jInvariant_smul, -sl_moeb]
  have dvd (g) : J ∣ f g := by
    obtain ⟨γ, hγ⟩ := exists_coe_eq g⁻¹
    refine (f g).dvd_of_coe_eq_mul (hh.comp_smul γ) ne (funext fun τ => ?_)
    simpa [hγ, first, invariant, -sl_moeb] using (form γ g τ).symm
  choose K f_eq using fun g => exists_eq_mul_left_of_dvd (dvd g)
  have law (γ : SL(2, ℤ)) (g) : (fun τ => K (γ * g) (γ • τ)) = K g :=
    J.hasQExpansion.mul_right_cancel ne ((K _).mdifferentiable.comp_smul γ) (K g).mdifferentiable <|
      funext fun τ => by simpa [f_eq, invariant, -sl_moeb] using form γ g τ
  refine ⟨K, mem_forms_zero.2 fun γ g => congrFun (law γ g), fun g => ?_,
    J.hasQExpansion.mul_right_cancel ne (K 1).mdifferentiable hh (by simpa [f_eq] using first)⟩
  simpa [f_eq, ne] using mul_mem (f_mem g) inv_mem

theorem IsArithmeticForm.mem_modularFunctions {f : MatMod N → QSeriesFunction N}
    (hf : IsArithmeticForm 0 f) : ⇑(f 1) ∈ modularFunctions N O :=
  ⟨_, hf.coe_mem_forms, fun g => hf.mem_coeffSubring_valuationSubring O g, rfl⟩

end Modular
