import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S29Expander
import Conjectures.PaperProblems.SerreTorsionUniform.S20LineUnit

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Forms/Igusa.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Matrix Finset LaurentSeries
open ZMod (stdAddChar)
open Matrix.SpecialLinearGroup (translation)
open scoped MatrixGroups Pointwise

namespace Modular.regularFunctions

variable {p a : ℕ} [Fact p.Prime] (O : ValuationSubring ℂ) (f : regularFunctions p)

variable {O f} in

theorem gaussNorm_le_one_iff {g : SL(2, ZMod p)} :
    gaussNorm O g f ≤ 1 ↔ (f g).series ∈ coeffSubring O.toSubring :=
  gaussNorm_le_iff.trans (forall_congr' fun _ => O.valuation_le_one_iff _)

theorem gaussNorm_le_translation (t : ZMod p) :
    gaussNorm O 1 f ≤ gaussNorm O (translation t) f := by
  refine gaussNorm_le_iff.2 fun n => ?_
  have coeff_eq : (f 1).series.coeff n = stdAddChar (t * n : ZMod p) *
      (f (translation t)).series.coeff n := by
    simpa using coeff_series_eq_stdAddChar_mul (regularFunctions.mem_forms f) t 1 n
  grw [coeff_eq, map_mul, valuation_coeff_le_gaussNorm,
    O.valuation_le_one ⟨_, cyclotomicIntegers_le O (stdAddChar_mem_cyclotomicIntegers _)⟩, one_mul]

variable (ha : 0 < a)
include ha

theorem exists_cusp_pow_mul_gaussNorm_le
    (pole_le : ∀ g, (-(a * p * p) : ℤ) ≤ (f g).series.orderTop) :
    ∃ d : SL(2, ZMod p), d 1 0 ≠ 0 ∧
      O.valuation p ^ (36 * a) * gaussNorm O 1 f ≤ gaussNorm O d f := by

  obtain ⟨d, hd, largest⟩ := Set.exists_max_image {d : SL(2, ZMod p) | d 1 0 ≠ 0} (gaussNorm O · f)
    (Set.toFinite _) ⟨ModularGroup.S, by simp [ModularGroup.coe_S]⟩
  have hU := lineUnit_mem_arithmeticForms (p := p) ![1, 0]
  let u : regularFunctions p := ⟨_, hU.mem_regularFunctions⟩
  have start (g : SL(2, ZMod p)) (hg : g 1 0 = 0) :
      StartsWith (u g).series (p ^ 2 - p) (p ^ 12) := by
    simpa [u, hg] using startsWith_lineUnit (mulVec_ne_zero (v := ![1, 0]) (by simp) g)
  have lower : O.valuation p ^ 12 ≤ gaussNorm O 1 u := by
    grw [← map_pow, ← (start 1 rfl).coeff_eq, valuation_coeff_le_gaussNorm]
  have upper (g) : gaussNorm O g u ≤ 1 :=
    gaussNorm_le_one_iff.2 (hU.mem_coeffSubring_valuationSubring O g)
  have maximum : gaussNorm O 1 (u ^ (3 * a) * f) ≤ gaussNorm O d f := by
    refine gaussNorm_le_of_forall_cusp fun g => ?_
    by_cases hg : g 1 0 = 0
    ·
      have zero : (p ^ 2 - p : ℤ) ≤ (u g).series.orderTop := (start g hg).le_orderTop
      have order_le : (1 : ℤ) ≤ (3 * a : ℕ) * (p ^ 2 - p) + -(a * p * p) := by
        push_cast
        nlinarith [mul_pos (NeZero.pos p) ha, (Fact.out : p.Prime).two_le]
      left
      simpa using le_orderTop_mul (le_orderTop_pow zero (3 * a) le_rfl) (pole_le g) order_le
    · right
      grw [map_mul, map_pow, upper, one_pow, one_mul, largest g hg]
  refine ⟨d, hd, ?_⟩
  grw [← maximum, map_mul, map_pow, ← lower, ← pow_mul, ← mul_assoc]
  rfl

theorem pow_mul_gaussNorm_le_one (pole_le : ∀ g, (-(a * p * p) : ℤ) ≤ (f g).series.orderTop)
    (prod_le : ∏ g, gaussNorm O g f ≤ 1) (g : SL(2, ZMod p)) :
    O.valuation p ^ (103680 * a * p) * gaussNorm O g f ≤ 1 := by

  let ν (g) := gaussNorm O g f
  obtain ⟨g₀, largest⟩ := Finite.exists_max ν
  let ε := O.valuation p ^ (36 * a)
  have step (e : SL(2, ZMod p) → ℕ) (he : 0 < ∑ h, e h) :
      {γ | ε ^ (∑ h, e h) * ∏ h, ν h ^ e h ≤
        min (∏ h, ν h ^ e h) (∏ h, ν (γ * h) ^ e h)} ^ 6 = Set.univ := by
    let F := ∏ h, translate f h ^ e h
    let μ (g) := gaussNorm O g F
    have poles (g) : (-((a * ∑ h, e h : ℕ) * p * p) : ℤ) ≤ (F g).series.orderTop := by
      simpa [F, mul_sum, sum_mul, mul_assoc, mul_left_comm] using le_orderTop_prod (s := univ)
        (fun h _ => le_orderTop_pow (pole_le (g * h)) (e h) le_rfl) le_rfl
    obtain ⟨d, lower, le⟩ : ∃ d : SL(2, ZMod p), d 1 0 ≠ 0 ∧ ε ^ (∑ h, e h) * μ 1 ≤ μ d := by
      rw [← pow_mul, mul_assoc]
      exact exists_cusp_pow_mul_gaussNorm_le O F (by positivity) poles
    have loss : ε ^ (∑ h, e h) * μ 1 ≤ μ 1 :=
      mul_le_of_le_one_left' (pow_le_one' (pow_le_one' (O.valuation_le_one p) _) _)
    have spread : {γ | ε ^ (∑ h, e h) * μ 1 ≤ min (μ 1) (μ γ)} ^ 6 = Set.univ :=
      pow_six_eq_univ_of_translation_mem (le_min loss le) lower fun t =>
        le_min loss (loss.trans (gaussNorm_le_translation O F t))
    simpa only [μ, F, map_prod, map_pow, gaussNorm_translate, one_mul] using spread

  have enough : 2 * (2 * 6) ^ 2 * Real.log (2 * Fintype.card SL(2, ZMod p)) ≤ (1440 * p : ℕ) := by
    push_cast
    linarith [log_two_mul_card_le (p := p), Real.log_le_self p.cast_nonneg]
  rw [show 103680 * a * p = 36 * a * (2 * (1440 * p)) by ring, pow_mul]
  exact pow_mul_le_of_prod_le (by norm_num) (ν := fun _ => ν) (w₀ := ()) (fun _ => largest)
    (step := fun e he _ => by simpa only [exists_const] using step e he) (hr := enough)
    (prod_le := fun _ => by rwa [one_pow]) () g

variable {O} in

theorem smul_mem_coeffSubring_of_prod_mem
    (pole_le : ∀ g, (-(a * p) : ℤ) ≤ (f g).series.orderTop)
    (prod_mem : (∏ g, f g).series ∈ coeffSubring O.toSubring) (g : SL(2, ZMod p)) :
    ((p : ℂ) ^ (103680 * a) • f g).series ∈ coeffSubring O.toSubring := by

  have prod_le : gaussNorm O 1 (∏ g, translate f g) ≤ 1 :=
    gaussNorm_le_one_iff.2 (by simpa using prod_mem)
  have prod_pow_le : ∏ g, gaussNorm O g (f ^ p) ≤ 1 := by
    simpa [prod_pow] using pow_le_one' prod_le p
  have pow_le : (O.valuation p ^ (103680 * a) * gaussNorm O g f) ^ p ≤ 1 := by
    simpa [mul_pow, ← pow_mul] using pow_mul_gaussNorm_le_one O (f ^ p) ha
      (fun g => le_orderTop_pow (pole_le g) p (by grind)) prod_pow_le g
  rw [pow_le_one_iff (NeZero.ne p)] at pow_le
  intro m
  grw [← valuation_coeff_le_gaussNorm O g f m] at pow_le
  simpa [← O.valuation_le_one_iff] using pow_le

end Modular.regularFunctions
