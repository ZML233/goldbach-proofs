import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S21LocalIntersection
import Conjectures.PaperProblems.SerreTorsionUniform.S05Dickson
import Conjectures.PaperProblems.SerreTorsionUniform.S30Height

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Galois/FewPoles.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Matrix Function Modular NumberField IsDedekindDomain Module Real AbsoluteValue
open scoped MatrixGroups

namespace Modular

variable {p : ℕ} {τ : ℍ}

section Multiplicative

variable [Fact p.Prime] {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {j y : K}
  {w : HeightOneSpectrum (𝓞 K)} {v : Fin 2 → ZMod p}

theorem absLogHeight₁_lineUnit_le (hv : v ≠ 0) (algebraic : IsAlgebraic ℚ (jInvariant τ)) :
    absLogHeight₁ (lineUnit v τ) ≤ absLogHeight₁ (jInvariant τ) + (14 * log p + 76) := by

  obtain ⟨Z, hZ, unit_eq, -⟩ := exists_lineUnit_eq hv
  suffices absLogHeight₁ (deltaQuotient Z τ) ≤
      (1 : ℕ) * affineAbsLogHeight (fun _ : Fin 1 ↦ jInvariant τ) + (14 * log p + 76) by
    simpa [unit_eq, ← absLogHeight₁_eq_affineAbsLogHeight]
  refine (isAlgebraic_and_absLogHeight₁_le (fun _ => algebraic) (by positivity)
    (fun O s hs clears => ?finite) fun σ l _ le => ?infinite).2
  case finite =>

    simpa [heckeCoordinate] using mul_heckeCoordinate_mem hZ 0 hs (clears 0)
  case infinite =>

    grw [← le 0]
    simpa [heckeCoordinate, add_assoc] using norm_map_heckeCoordinate_le hZ 0 σ τ

theorem le_ord_lineUnit_div (hj : algebraMap K ℂ j = jInvariant τ) (hv : v ≠ 0)
    (hy : algebraMap K ℂ y = lineUnit v τ) (pole : w.ord j < 0) {e : ℕ} (dvd : ↑e ∣ w.ord j)
    (tame : ¬p ∣ e) : e * p ≤ w.ord (y / j ^ 2) := by
  set ι := algebraMap K ℂ
  obtain ⟨O, hO⟩ := w.valuationRing.exists_liesOver (L := ℂ)
  have y_ne : y ≠ 0 := (map_ne_zero ι).1 (hy.trans_ne (lineUnit_ne_zero hv τ))
  have j_ne : j ≠ 0 := fun zero ↦ by simp [zero] at pole
  suffices e * p ≤ w.ord y - 2 * w.ord j by simpa [Valuation.ord_div, y_ne, j_ne]
  obtain small | large :
      ι (y * j ^ (p - 1)) ∈ O ∨ O.valuation (ι (y ^ p)) = O.valuation (ι (j ^ (p - 1))) := by
    simpa only [map_mul ι, map_pow ι, hy, hj] using lineUnit_dichotomy_of_jInvariant_notMem hv
      (by rwa [← hj, hO.algebraMap_mem_iff_ord_nonneg, not_le])
  ·
    have zero : 0 ≤ w.ord y + (p - 1) * w.ord j := by
      simpa [Valuation.ord_mul, y_ne, j_ne, NeZero.pos] using
        hO.algebraMap_mem_iff_ord_nonneg.1 small
    have le : e ≤ -w.ord j := Int.le_of_dvd (by omega) dvd.neg_right
    nlinarith [zero, le]
  ·
    have ord_eq : w.ord (y ^ p) = w.ord (j ^ (p - 1)) :=
      Valuation.ord_congr _ (hO.comap_isEquiv.eq_iff.1 large)
    have root : w.ord j = p * (w.ord j - w.ord y) := by
      simp [NeZero.pos] at ord_eq
      linarith
    have coprime : p.Coprime e := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 tame
    have le : e * p ≤ -w.ord j :=
      Int.le_of_dvd (by omega) (coprime.isCoprime.symm.mul_dvd dvd ⟨_, root⟩).neg_right
    have nonpos : w.ord j - w.ord y ≤ 0 := by nlinarith
    omega

variable (hj : algebraMap K ℂ j = jInvariant τ)
  (misses : ¬GeneralLinearGroup.det.ker ≤ galoisImage p τ)
include hj misses

omit [NumberField K] in

theorem exists_lineUnit_mem : ∃ v ≠ 0, ∃ L : IntermediateField K ℂ,
    IsGalois K L ∧ ¬p ∣ finrank K L ∧ lineUnit (p := p) v τ ∈ L := by

  let Γ := (galoisGraph p τ).comap ((MulSemiringAction.toRingAut Gal(ℂ/K) ℂ).prodMap (.id _))
  let aut : Γ →* Gal(ℂ/K) := (MonoidHom.fst ..).comp Γ.subtype
  let matrix : Γ →* GL (Fin 2) (ZMod p) := (MonoidHom.snd ..).comp Γ.subtype
  have surjective : Surjective aut := fun σ ↦ by
    obtain ⟨M, hM⟩ := exists_isGaloisMatrix (σ := σ.toRingEquiv) (hj ▸ σ.commutes j) p
    exact ⟨⟨(σ, hM.isUnit.unit), hM⟩, rfl⟩
  have range_le : matrix.range ≤ galoisImage p τ := fun _ ⟨x, eq⟩ ↦ ⟨_, x.2, eq⟩

  obtain ⟨y, N, normal, index, stable⟩ :=
    Dickson.exists_normal matrix (mt (·.trans range_le) misses)

  let H := N.map aut
  have dvd : H.index ∣ N.index := N.index_map_dvd surjective
  have : H.Normal := normal.map aut surjective
  have : H.FiniteIndex := ⟨fun zero ↦ index (by simp_all)⟩
  refine ⟨y.rep, y.rep_ne_zero, .fixedField H, inferInstance,
    mt (·.trans ((IntermediateField.finrank_fixedPoints_dvd_index H).trans dvd)) index, ?_⟩
  rintro ⟨_, ⟨⟨σ, g⟩, hσ⟩, hx, rfl⟩
  obtain ⟨t, ht : t • y.rep = g.1 *ᵥ y.rep⟩ :=
    Projectivization.smul_eq_iff_exists_smul_rep.1 (stable hx)
  have t_ne : t ≠ 0 :=
    left_ne_zero_of_smul (ht.trans_ne ((smul_ne_zero_iff_ne g).2 y.rep_ne_zero))

  calc σ (lineUnit y.rep τ) = lineUnit (g.1 *ᵥ y.rep) τ := by
        simpa only [one_mulVec] using! hσ _ (lineUnit_mem_arithmeticForms y.rep)
    _ = lineUnit y.rep τ := by simp [lineUnit_apply, ← ht, mulVec_smul, t_ne, -mulVec_fin_two]

theorem mul_truncatedCount_le : p * truncatedCount {w : HeightOneSpectrum (𝓞 K) | w.ord j < 0} ≤
    3 * absLogHeight₁ (jInvariant τ) + (14 * log p + 76) := by

  obtain ⟨v, hv, L, _, degree, mem⟩ := exists_lineUnit_mem hj misses
  have : FiniteDimensional K L := .of_finrank_pos (pos_of_ne_zero fun zero ↦ by simp_all)
  have : NumberField L := .of_module_finite K L
  obtain ⟨y, hy⟩ : ∃ y, algebraMap L ℂ y = lineUnit v τ := ⟨⟨_, mem⟩, rfl⟩
  have algebraic : IsAlgebraic ℚ (jInvariant τ) :=
    hj ▸ (Algebra.IsAlgebraic.isAlgebraic j).algebraMap

  let x := y / algebraMap K L j ^ 2
  have order (Q : HeightOneSpectrum (𝓞 L)) (pole : (Q.under (𝓞 K)).ord j < 0) :
      Q.asIdeal.ramificationIdx (𝓞 K) * p ≤ Q.ord x :=
    le_ord_lineUnit_div (K := L) hj hv hy
      (by simp [Q.ord_algebraMap, mul_neg_iff, pole, Q.asIdeal.ramificationIdx_pos (𝓞 K)])
      ⟨_, Q.ord_algebraMap j⟩ (mt (·.trans Q.ramificationIdx_dvd_finrank) degree)
  calc _ ≤ absLogHeight₁ x := by
        rw [truncatedCount_eq_primeAverage, ← primeAverage_const_mul]
        refine primeAverage_le_absLogHeight₁ (.fun_mul_right _ <|
          (HeightOneSpectrum.finite_setOf_ord_neg j).subset Set.support_indicator_subset)
          fun Q pos ↦ ?_
        have pole := Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul pos.ne')
        simpa [pole.out] using mod_cast order Q pole
    _ ≤ absLogHeight₁ (lineUnit v τ) + 2 * absLogHeight₁ (jInvariant τ) := by
        grw [absLogHeight₁_div_le, ← hy, ← hj]
        simp [absLogHeight₁_pow, absLogHeight₁_map]
    _ ≤ _ := by
        grw [absLogHeight₁_lineUnit_le hv algebraic]
        exact le_of_eq (by ring)

theorem exists_jInvariant_integral_away_log_le :
    ∃ m : ℕ, m ≠ 0 ∧ (∀ O : ValuationSubring ℂ, O.valuation m = 1 → jInvariant τ ∈ O) ∧
      log m ≤ finrank ℚ K / p * (3 * absLogHeight₁ (jInvariant τ) + (14 * log p + 76)) := by

  obtain ⟨m, ne, dvd, log_le⟩ :=
    exists_p_dvd_log_le (HeightOneSpectrum.finite_setOf_ord_neg (R := 𝓞 K) j)
  refine ⟨m, ne, fun O unit ↦ by_contra fun pole ↦ ?_, ?_⟩
  ·
    rw [← hj] at pole
    obtain ⟨w, hO : O.LiesOver w.valuationRing⟩ := O.exists_comap_eq_valuationRing pole
    rw [hO.algebraMap_mem_iff_ord_nonneg, not_le] at pole
    exact hO.valuation_natCast_eq_one_iff.1 unit (dvd w pole)
  · grw [log_le, ← mul_truncatedCount_le hj misses, ← mul_assoc, div_mul_cancel₀ _ (NeZero.ne _)]

end Multiplicative

end Modular
