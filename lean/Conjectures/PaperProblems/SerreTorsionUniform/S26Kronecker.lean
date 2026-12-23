import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S13Hecke

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Galois/Kronecker.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Matrix Finset LaurentSeries
open ProfiniteInt (cyclotomic)
open ZMod (stdAddChar)
open scoped MatrixGroups

namespace Modular

variable {N l : ℕ} [NeZero N] {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} {τ : ℍ}
  {f : MatMod N → QSeriesFunction N}

theorem valuation_sub_le_of_mk_eq {a b c : O}
    (eq : Ideal.Quotient.mk (Ideal.span {c}) a = Ideal.Quotient.mk _ b) :
    O.valuation (a - b : O) ≤ O.valuation c :=
  O.dvd_iff_valuation_le.1 (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 eq))

variable [hl : Fact l.Prime] (hlO : O.valuation l < 1)
include hlO

theorem charP_quotient : CharP (O ⧸ Ideal.span {(l : O)}) l :=
  .quotient O l fun unit => hlO.ne ((O.valuation_eq_one_iff l).1 unit)

theorem valuation_coeff_pow_sub_frobenius_le
    (hσ : (cyclotomic σ).reduce N = l) {φ : ℂ⸨X⸩} (hφ : φ ∈ coeffSubring (cyclotomicIntegers N))
    (n : ℤ) : O.valuation ((φ ^ l).coeff n - (substXPow l (mapRingHom (σ : ℂ →+* ℂ) φ)).coeff n) ≤
      O.valuation l := by

  have := charP_quotient hlO
  let π := Ideal.Quotient.mk (Ideal.span {(l : O)})
  let ι : cyclotomicIntegers N →+* O := Subring.inclusion (cyclotomicIntegers_le O)
  let s : cyclotomicIntegers N →+* O :=
    σ.toRingHom.restrict _ _ fun _ mem => cyclotomicIntegers_le (O.comap σ) mem
  have root (z : ℂ) (hz : z ^ N = 1) : z ^ l = σ z := by
    rw [ProfiniteInt.map_eq_pow_cyclotomic σ hz, hσ, ZMod.val_natCast, ← pow_eq_pow_mod l hz]
  have frobenius_eq : (frobenius _ l).comp (π.comp ι) = π.comp s :=
    RingHom.toIntAlgHom_injective <| AlgHom.adjoin_ext fun z hz =>
      (map_pow π ..).symm.trans (congrArg π (Subtype.ext (root z hz)))

  obtain ⟨ψ, rfl⟩ := (coeffSubring_eq_range _).le hφ
  have reduction : mapRingHom (π.comp ι) (ψ ^ l) = mapRingHom (π.comp s) (substXPow l ψ) := by
    rw [map_pow, pow_char_eq, ← mapRingHom_substXPow, ← frobenius_eq]
    rfl
  simpa [← map_pow, ← mapRingHom_substXPow] using!
    valuation_sub_le_of_mk_eq congr(($reduction).coeff n)

theorem valuation_sum_sub_sum_pow_le {ι : Type*}
    [Fintype ι] {a : ι → ℂ} (mem : ∀ i, a i ∈ O) {t : ℚ} (sum_eq : t = ∑ i, a i) :
    O.valuation (∑ i, a i - ∑ i, a i ^ l) ≤ O.valuation l := by

  lift a to ι → O using mem
  have := charP_quotient hlO
  let π := Ideal.Quotient.mk (Ideal.span {(l : O)})
  let φ := (frobenius _ l).comp π
  have mul_eq : (∑ i, a i) * t.den = t.num := Subtype.ext (by simp [← sum_eq, Rat.cast_def])
  have unit : IsUnit (t.den : O) :=
    (t.isCoprime_num_den.intCast (R := O)).isUnit_of_dvd' (by simp [← mul_eq]) (by simp)
  have solves (ρ : O →+* O ⧸ Ideal.span {(l : O)}) : ρ (∑ i, a i) * π t.den = t.num := by
    simpa only [map_mul, map_natCast, map_intCast] using congr(ρ $mul_eq)
  have fixed : φ (∑ i, a i) = π (∑ i, a i) :=
    (unit.map π).mul_right_cancel (by rw [solves, solves])
  simpa using valuation_sub_le_of_mk_eq (a := ∑ i, a i) (b := ∑ i, a i ^ l) (c := l)
    (by simpa [φ, frobenius_def] using fixed.symm)

theorem valuation_pow_sub_heckeSum_le (hN : O.valuation N = 1) (hj : jInvariant τ ∈ O)
    (Y : MatMod N) (hf : f ∈ arithmeticForms N 0) :
    O.valuation
    (f Y τ ^ l - ∑ B ∈ heckeReps l, f (reduce N B * Y) (moebiusAct B τ)) ≤ O.valuation l := by

  have coprime : l.Coprime N :=
    hl.out.coprime_iff_not_dvd.2 ((O.valuation.map_natCast_eq_one_iff hl.out hlO).1 hN)
  obtain ⟨σ, exponent⟩ : ∃ σ : Gal(ℂ/ℚ), (cyclotomic σ).reduce N = l :=
    ProfiniteInt.exists_reduce_cyclotomic_eq
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N)) coprime
  let η := heckeOperator hf.mem_forms l
  have η_eq (Y n) : (η Y).series.coeff n =
      (substXPow l (f (!![(l : ZMod N), 0; 0, 1] * Y)).series).coeff n +
        heckeCoeff l 1 f n Y := by
    have diagonals (g : ℕ × ℕ → ℂ) : ∑ x ∈ l.divisorsAntidiagonal, g x = g (l, 1) + g (1, l) := by
      simpa [hl.out.sum_divisors, NeZero.pos] using l.sum_divisorsAntidiagonal g.curry

    simp [η, coeff_heckeOperator, sum_filter, diagonals, coeff_substXPow_eq_ite,
      heckeCoeff_eq hf.mem_forms, -cons_mul]
  have coeff_le (Y) (n : ℤ) :
      O.valuation (((f Y).series ^ l).coeff n - (η Y).series.coeff n) ≤ O.valuation l := by

    rw [η_eq, ← exponent, ← hf.isConjugate σ Y, ← sub_sub]
    refine O.valuation.map_sub_le
      (valuation_coeff_pow_sub_frobenius_le hlO exponent (hf.mem_coeffSubring Y) n) ?_

    rw [heckeCoeff, map_mul, map_div₀, hN, div_one]
    exact mul_le_of_le_one_right' <| (O.valuation_le_one_iff _).2 <| cyclotomicIntegers_le O <|
      sum_mem fun b _ => mul_mem (hf.mem_coeffSubring _ _) (stdAddChar_mem_cyclotomicIntegers _)

  simp only [O.valuation_le_iff_div_mem (NeZero.ne (l : ℂ)), div_eq_inv_mul] at coeff_le ⊢
  simpa [η, heckeOperator_apply, slash] using apply_mem_of_mem_forms (f := (l : ℂ)⁻¹ • (f ^ l - η))
    (Submodule.smul_mem _ _
      (sub_mem (SetLike.pow_mem_graded l hf.mem_forms) (heckeOperator_mem_forms _ l)))
    (fun Y n => by simpa using coeff_le Y n) hj Y

end Modular
