import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMLeading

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

variable {p m : ℕ} {z : ℍ} {X : MatInt} {c : ℂ} {O : ValuationSubring ℂ}

theorem valuation_of_vanishing [NeZero p] {G : QSeriesFunction p}
    (inv : ∀ (γ : SL(2, ℤ)) τ, G (γ • τ) = G τ) (hg : G z = 0)
    (mem : G.series ∈ coeffSubring O.toSubring) (hm : 0 < m) (hc : c^2 = 1)
    (lead : StartsWith G.series (m * (-p : ℤ)) c) : jInvariant z ∈ O := by
  have hcO : c ∈ O := by
    rcases sq_eq_one_iff.mp hc with rfl | rfl <;> simp
  have hcV : O.valuation c = 1 := by
    rcases sq_eq_one_iff.mp hc with rfl | rfl <;> simp
  let H := G - c • jFunction p ^ m
  have hs : StartsWith (c • jFunction p ^ m).series (m * (-p : ℤ)) c := by
    simpa using ((startsWith_jFunction p).pow m).smul c
  have hi : ∀ (γ : SL(2, ℤ)) τ, H (γ • τ) = H τ := by
    intro γ τ
    simp [H,inv,-ModularGroup.sl_moeb,jInvariant_smul]
  have hp := NeZero.pos p
  have hpos := Nat.mul_pos hm hp
  have hpole : (-(↑(m*p-1 : ℕ)) : ℤ) ≤ H.series.orderTop := by
    have hle : (-(↑(m*p-1 : ℕ)) : ℤ) ≤ (m : ℤ) * (-p : ℤ) + 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_one]
      ring_nf
      exact le_rfl
    simpa [H] using lead.le_orderTop_sub hs hle
  have hmem (n : ℤ) : H.series.coeff n ∈ O.toAddSubgroup := by
    simpa [H] using sub_mem (mem n) (coeff_smul_jFunction_pow_mem
      (S := O.toAddSubgroup) (N := p) hcO m n)
  obtain ⟨P,hdeg,hcoef,he⟩ := exists_eq_aeval_jFunction hi hpole (fun n _ => hmem n)
  have hlt : P.natDegree < m :=
    lt_of_le_of_lt hdeg ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))
  rw [← O.valuation_le_one_iff]
  by_contra! h
  have bound := O.valuation.map_eval_le_pow (p := P)
    (fun i => (O.valuation_le_one_iff _).mpr (hcoef i)) le_rfl (jInvariant z)
  have eq : P.eval (jInvariant z) = -(c * (jInvariant z)^m) := by
    calc
      _ = H z := by simp [he]
      _ = _ := by simp [H,hg]
  rw [eq, O.valuation.map_neg, map_mul, hcV, one_mul, map_pow, max_eq_right h.le] at bound
  exact (pow_lt_pow_right₀ h hlt).not_ge bound

theorem integral_of_self_isogeny [Fact p.Prime] (iso : IsIsogeny X z z) (det : X.det = p) :
    IsIntegral ℤ (jInvariant z) := by
  obtain ⟨f,hf,ev,mem,branch⟩ := exists_neighbor det
  obtain ⟨m,c,hm,hc,lead⟩ := leading_product branch
  let g := fun i => f i - jFunction p
  have hg : g ∈ forms p SL(2, ZMod p) 0 := by
    apply mem_forms_zero.mpr
    intro γ i τ
    simp [g,-ModularGroup.sl_moeb, -smul_eq_mul, mem_forms_zero.mp hf γ i τ,jInvariant_smul]
  have hz : (∏ i, g i) z = 0 := by
    have hzero : g 1 z = 0 := by simp [g,ev,iso.2]
    simpa using Finset.prod_eq_zero (f := fun i => g i z) (Finset.mem_univ 1) hzero
  apply isIntegral_iff_forall_mem_valuationSubring.mpr
  intro V _
  refine valuation_of_vanishing (prod_apply_smul hg) hz ?_ hm hc lead
  have hseries : (∏ i, (g i).series) ∈ coeffSubring V.toSubring :=
    Subring.prod_mem _ fun i _ => by
      simpa [g] using sub_mem (mem V i) (show (jFunction p).series ∈
        coeffSubring V.toSubring from levelOneMonomial_mem_coeffSubring _)
  simpa using hseries

end CMJ
