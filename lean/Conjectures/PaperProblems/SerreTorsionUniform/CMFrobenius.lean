import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMExpansion

/-
SPDX-License-Identifier: Apache-2.0
This proof uses the Serre uniformity library adapted from lsernau/abc-lean
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Copyright 2026 Anthropic, PBC. Proof by Alpöge et al. with Claude,
rewritten by Luke Sernau with Claude. Additional arguments for the rational
complex multiplication case and the task statement are supplied here.
Licensed under the Apache License, Version 2.0. See the root file
for the full license, notices and Mathlib credits.
-/

open UpperHalfPlane Modular LaurentSeries
open scoped MatrixGroups
noncomputable section
namespace CMJ

variable {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring ℂ}

theorem frobenius_coeff (ho : O.valuation p < 1) {φ ψ : ℂ⸨X⸩}
    (hf : φ ∈ coeffSubring O.toSubring) (hg : ψ ∈ coeffSubring ⊥)
    (he : ∀ n, (φ.coeff n) ^ p = (ψ.coeff n) ^ p) (n : ℤ) :
    O.valuation ((φ ^ p).coeff n - (substXPow p ψ).coeff n) ≤ O.valuation p := by
  have hg' : ψ ∈ coeffSubring O.toSubring := fun n => bot_le (a := O.toSubring) (hg n)
  obtain ⟨F,rfl⟩ := (coeffSubring_eq_range _).le hf
  obtain ⟨G,rfl⟩ := (coeffSubring_eq_range _).le hg'
  have := charP_quotient ho
  let π := Ideal.Quotient.mk (Ideal.span {(p : O)})
  have eqpow (m : ℤ) : (F.coeff m)^p = (G.coeff m)^p := Subtype.ext (by simpa using he m)
  have fixed (m : ℤ) : (π (G.coeff m))^p = π (G.coeff m) := by
    obtain ⟨t,ht⟩ := Subring.mem_bot.mp (hg m)
    have e : (t : O) = G.coeff m := Subtype.ext (by simpa using ht)
    rw [← e,map_intCast,← frobenius_def,map_intCast]
  have reduction : mapRingHom π (F^p) = mapRingHom π (substXPow p G) := by
    rw [map_pow, pow_char_eq, mapRingHom_substXPow, mapRingHom_substXPow]
    congr 1
    ext m
    simp only [coeff_mapRingHom, frobenius_def, ← map_pow, eqpow]
    rw [map_pow,fixed]
  simpa [← map_pow, ← mapRingHom_substXPow] using!
    valuation_sub_le_of_mk_eq congr(($reduction).coeff n)

omit hp in
theorem small_power {ξ : ℂˣ} (hξ : ξ ^ p = 1) (φ : ℂ⸨X⸩) (n : ℤ) :
    ((rescale ξ φ).coeff n) ^ p = (φ.coeff n) ^ p := by
  have e : ((ξ : ℂ) ^ n) ^ p = 1 := by
    have h : (ξ : ℂ) ^ p = 1 := by simpa using congrArg (fun x : ℂˣ => (x : ℂ)) hξ
    rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast, h, one_zpow]
  simp [mul_pow, e]

theorem Branch.mem (ho : O.valuation p < 1) {φ : ℂ⸨X⸩}
    (br : Branch p φ) (hf : φ ∈ coeffSubring O.toSubring) :
    (p : ℂ)⁻¹ • ((φ - (jFunction p).series ^ p) *
      (φ ^ p - (jFunction p).series)) ∈ coeffSubring O.toSubring := by
  have hj : (jFunction p).series ∈ coeffSubring O.toSubring := levelOneMonomial_mem_coeffSubring _
  rcases br with h|⟨ξ,hξ,h⟩
  · rw [mul_comm, ← mul_smul_comm, mul_comm]
    refine mul_mem ?_ (sub_mem (pow_mem hf _) hj)
    intro n
    have hl := frobenius_coeff ho hj (ψ := (jFunction p).series)
      (levelOneMonomial_mem_coeffSubring _) (fun _ => rfl) n
    rw [O.valuation.map_sub_swap, O.valuation_le_iff_div_mem (NeZero.ne (p : ℂ)), div_eq_inv_mul] at hl
    simpa [h] using hl
  · rw [← mul_smul_comm]
    refine mul_mem (sub_mem hf (pow_mem hj _)) ?_
    intro n
    have hl := frobenius_coeff ho hf (ψ := (jFunction 1).series)
      (levelOneMonomial_mem_coeffSubring _) (by rw [h]; exact small_power hξ _) n
    rw [← series_level, O.valuation_le_iff_div_mem (NeZero.ne (p : ℂ)), div_eq_inv_mul] at hl
    simpa using hl

set_option maxHeartbeats 460000 in
theorem modular_relation (ho : O.valuation p < 1) {z w : ℍ} {X : MatInt}
    (hX : IsIsogeny X z w) (hdet : X.det = p) (hj : jInvariant z ∈ O) :
    O.valuation ((jInvariant w - jInvariant z ^ p) * (jInvariant w ^ p - jInvariant z)) ≤
      O.valuation p := by
  obtain ⟨f, hf, ev, mem, branch⟩ := exists_neighbor hdet
  let J := fun _ : SL(2, ZMod p) => jFunction p
  let F := (p : ℂ)⁻¹ • ((f - J ^ p) * (f ^ p - J))
  have fm : F ∈ forms p SL(2, ZMod p) 0 := by
    apply mem_forms_zero.mpr
    intro γ i τ
    simp [F,J, -ModularGroup.sl_moeb, -smul_eq_mul, mem_forms_zero.mp hf γ i τ,jInvariant_smul]
  have integral (i) : (F i).series ∈ coeffSubring O.toSubring := by
    simpa [F,J] using (branch i).mem ho (mem O i)
  rw [O.valuation_le_iff_div_mem (NeZero.ne (p : ℂ)), div_eq_inv_mul]
  simpa [F,J,ev,hX.2] using apply_mem_of_mem_forms fm integral hj 1

end CMJ
