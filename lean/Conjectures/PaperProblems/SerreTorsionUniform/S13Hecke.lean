import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S10Arithmetic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Forms/Hecke.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

private theorem integerPowerProduct {G : Type*} [GroupWithZero G] (a : G) (m n : ℤ) :
    a ^ (m * n) = (a ^ m) ^ n := zpow_mul _ _ _

open UpperHalfPlane Matrix Finset Function.Periodic
open ProfiniteInt (cyclotomic isUnit_cyclotomic)
open ZMod (stdAddChar)
open scoped MatrixGroups LaurentSeries

namespace Modular

variable {N a k : ℕ} {w : ℤ} [NeZero N] {f : MatMod N → QSeriesFunction N}

noncomputable def heckeCoeff (a : ℕ) (k : ZMod N) (f : MatMod N → QSeriesFunction N) (n : ℤ)
    (Y : MatMod N) : ℂ :=
  a / N * ∑ b, (f (!![k, b; 0, a] * Y)).series.coeff (a * n) * stdAddChar (b * n : ZMod N)

theorem sum_heckeCoeff_eq_zero {A M : ℕ} (pole_le : ∀ Y, (-A : ℤ) ≤ (f Y).series.orderTop)
    (Y : MatMod N) {l : ℤ} (hl : l < -(A * M)) :
    ∑ x ∈ M.divisorsAntidiagonal with (x.1 : ℤ) ∣ l,
      x.1 ^ w * heckeCoeff x.2 x.1 f (l / x.1) Y = 0 := by

  refine sum_eq_zero fun (k, a) hx => ?_
  have mem := (mem_filter.1 hx).1
  obtain ⟨hk, ha⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal mem
  have k_le : k ≤ M := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal mem)
  have lt : l / k < -A := Int.ediv_lt_of_lt_mul (by positivity) (by nlinarith)
  have zero (X : MatMod N) : (f X).series.coeff (a * (l / k)) = 0 :=
    LaurentSeries.le_orderTop_iff.1 (pole_le X) _ (by nlinarith [ha.bot_lt])
  simp [heckeCoeff, zero]

section Coefficients

variable (hf : f ∈ forms N (MatMod N) w) (Y : MatMod N)
include hf

theorem periodic_coeff_mul_pow (k : ZMod N) {m : ℤ} {ξ : ℂ}
    (root : ξ ^ a = stdAddChar (m : ZMod N)) :
    Function.Periodic (fun b : ℕ => (f (!![k, b; 0, a] * Y)).series.coeff m * ξ ^ b) a := by
  intro b
  have shift : !![k, b + a; 0, a] * Y = !![1, 1; 0, 1] * (!![k, b; 0, a] * Y) := by
    simp [← mul_assoc, mul_fin_two, -cons_mul]
  have law : (f (!![k, b; 0, a] * Y)).series.coeff m =
      ξ ^ a * (f (!![k, b + a; 0, a] * Y)).series.coeff m := by
    simpa only [shift, root, one_mul] using! coeff_series_eq_stdAddChar_mul hf 1 _ m
  simp only [law, Nat.cast_add]
  ring

theorem heckeCoeff_eq (k : ZMod N) (n : ℤ) : heckeCoeff a k f n Y =
    ∑ b ∈ range a, (f (!![k, b; 0, a] * Y)).series.coeff (a * n) * stdAddChar (n : ZMod N) ^ b := by

  rw [heckeCoeff, div_mul_eq_mul_div, div_eq_iff (NeZero.ne _), ← nsmul_eq_mul, ← nsmul_eq_mul',
    ← nsmul_sum_range_zmod]
  ·
    simp only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  ·
    simp only [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    exact periodic_coeff_mul_pow hf Y k (by simp [← AddChar.map_nsmul_eq_pow])

theorem hasSum_heckeCoeff (hk : 0 < k) (ha : 0 < a) (τ : ℍ) :
    HasSum (fun n : ℤ => heckeCoeff a k f n Y * qParam N τ ^ (k * n))
      (∑ b ∈ range a,
      f (reduce N !![(k : ℤ), b; 0, a] * Y) (moebiusAct !![(k : ℤ), b; 0, a] τ)) := by

  have := NeZero.of_pos ha
  let y := qParam (N * a : ℕ) τ ^ k
  let ξ (m : ℤ) := stdAddChar (m : ZMod (N * a))
  let c (m : ℤ) (b : ℕ) := (f (!![(k : ZMod N), b; 0, a] * Y)).series.coeff m * ξ m ^ b
  let value (b : ℕ) := f (reduce N !![(k : ℤ), b; 0, a] * Y) (moebiusAct !![(k : ℤ), b; 0, a] τ)
  have term (b) : HasSum (fun m : ℤ => c m b * y ^ m) (value b) := by
    refine ((f _).hasQExpansion _).congr_fun fun m => ?_
    rw [qParam_moebiusAct_upperTriangular (e := 1) (M := N * a) (by positivity) (by simp),
      eta_fin_two (reduce N _)]
    simp [c, y, ξ, mul_zpow, ← AddChar.map_zsmul_eq_zpow, ← AddChar.map_nsmul_eq_pow,
      mul_comm (m : ZMod (N * a)), mul_assoc, -cons_mul]

  have periodic (m) : (c m).Periodic a := periodic_coeff_mul_pow hf Y k <| by
    simp [ξ, ← AddChar.map_nsmul_eq_pow, stdAddChar_natCast_mul]
  have rotate (m b) : c m (N + b) = ξ (N * m) * c m b := by
    simp [c, ξ, ← AddChar.map_nsmul_eq_pow, add_mul, AddChar.map_add_eq_mul, -cons_mul]
    ring
  have vanishes (m) (hm : ¬(a : ℤ) ∣ m) : ∑ b ∈ range a, c m b = 0 := by
    have fixed : ∑ b ∈ range a, c m b = ∑ b ∈ range a, c m (N + b) :=
      ((periodic m).sum_range_add_left N).symm
    refine eq_zero_of_eq_stdAddChar_mul ?_ (by simpa only [rotate, ← mul_sum] using fixed)
    simpa [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, mul_dvd_mul_iff_left, NeZero.ne]

  have total : HasSum (fun m : ℤ => if (a : ℤ) ∣ m then (∑ b ∈ range a, c m b) * y ^ m else 0)
      (∑ b ∈ range a, value b) :=
    (hasSum_sum fun b _ => term b).congr_fun (by simp +contextual [← sum_mul, vanishes])
  have y_pow : y ^ a = qParam N τ ^ k := by rw [pow_right_comm, qParam_pow_of_mul_eq rfl]
  simpa [heckeCoeff_eq hf, c, ξ, integerPowerProduct, y_pow, stdAddChar_natCast_mul, -cons_mul] using
    (hasSum_ite_dvd_iff (NeZero.ne (a : ℤ))).1 total

end Coefficients

noncomputable def slash (w : ℤ) (X : MatInt) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (X.det / rowValue X 1 τ) ^ w * f (moebiusAct X τ)

theorem slash_mul (X : MatInt) {Y : MatInt} (hY : 0 < Y.det) (f : ℍ → ℂ) :
    slash w (X * Y) f = slash w Y (slash w X f) := by
  ext τ
  simp only [slash, row_mul_of_det_pos _ hY, moebiusAct_mul _ hY, det_mul, Int.cast_mul,
    mul_div_mul_comm, mul_zpow]
  ring

theorem slash_coe_eq_iff {γ : SL(2, ℤ)} {f g : ℍ → ℂ} :
    slash w γ f = g ↔ ∀ τ, f (γ • τ) = denom γ τ ^ w * g τ := by
  simp [funext_iff, slash, moebiusAct_coe, ← ModularGroup.denom_apply, inv_mul_eq_iff_eq_mul₀,
    zpow_ne_zero, denom_ne_zero]

section Operator

variable (hf : f ∈ forms N (MatMod N) w) (M : ℕ) (Y : MatMod N)

include hf in

theorem hasSum_sum_slash (τ : ℍ) :
    HasSum (fun l : ℤ => (∑ x ∈ M.divisorsAntidiagonal with (x.1 : ℤ) ∣ l,
      x.1 ^ w * heckeCoeff x.2 x.1 f (l / x.1) Y) * qParam N τ ^ l)
      (∑ Z ∈ heckeReps M, slash w Z (f (reduce N Z * Y)) τ) := by

  simp only [sum_heckeReps, sum_filter, sum_mul, ite_mul, zero_mul]
  refine hasSum_sum fun (k, a) mem => ?_
  obtain ⟨hk, ha⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal mem
  have slash_eq (b : ℕ) (g : ℍ → ℂ) :
      slash w !![k, b; 0, a] g τ = k ^ w * g (moebiusAct !![k, b; 0, a] τ) := by
    simp [slash, show a ≠ 0 from ha]
  have k_ne : (k : ℤ) ≠ 0 := mod_cast hk
  rw [hasSum_ite_dvd_iff k_ne]
  simpa only [slash_eq, Int.mul_ediv_cancel_left _ k_ne, ← mul_sum, mul_assoc] using
    (hasSum_heckeCoeff hf Y hk.bot_lt ha.bot_lt τ).mul_left ((k : ℂ) ^ w)

noncomputable def heckeOperator : QSeriesFunction N :=
  HasQExpansion.toQSeriesFunction (φ := .ofSuppBddBelow _ <| by

    obtain ⟨A, pole_le⟩ := LaurentSeries.exists_neg_le_orderTop_of_finite fun Y => (f Y).series
    exact ⟨_, fun l hl => not_lt.1 (mt (sum_heckeCoeff_eq_zero pole_le Y) hl)⟩)
    (hasSum_sum_slash hf M Y)

theorem heckeOperator_apply (τ : ℍ) :
    heckeOperator hf M Y τ = ∑ Z ∈ heckeReps M, slash w Z (f (reduce N Z * Y)) τ :=
  (rfl)

theorem coeff_heckeOperator (l : ℤ) : (heckeOperator hf M Y).series.coeff l =
    ∑ x ∈ M.divisorsAntidiagonal with (x.1 : ℤ) ∣ l, x.1 ^ w * heckeCoeff x.2 x.1 f (l / x.1) Y :=
  (rfl)

theorem zero_le_orderTop_heckeOperator (no_pole : ∀ Y, 0 ≤ (f Y).series.orderTop) :
    0 ≤ (heckeOperator hf M Y).series.orderTop :=
  LaurentSeries.le_orderTop_iff.2 fun _ hl =>
    sum_heckeCoeff_eq_zero (A := 0) no_pole Y (by simpa using hl)

theorem heckeOperator_mem_forms : heckeOperator hf M ∈ forms N (MatMod N) w := by

  refine fun g Y => slash_coe_eq_iff.1 (funext fun τ => ?_)
  let Φ (Z : MatInt) := slash w Z (f (reduce N Z * Y)) τ
  have fixed (γ : SL(2, ℤ)) (X) : slash w γ (f (reduce N γ * X)) = f X :=
    slash_coe_eq_iff.2 (hf γ X)
  have coset (γ : SL(2, ℤ)) (Z) (hZ : Z ∈ heckeReps M) : Φ (γ * Z) = Φ Z := by
    simp only [Φ, slash_mul γ (det_pos_of_mem_heckeReps hZ), map_mul, mul_assoc, fixed]
  calc _ = ∑ Z ∈ heckeReps M, Φ (Z * g) := by
        simp only [Φ, slash_mul _ (Y := g) (by simp), map_mul, mul_assoc]
        exact (congrArg _ (heckeOperator_apply ..)).trans (mul_sum ..)
    _ = ∑ Z ∈ heckeReps M, Φ Z := sum_heckeReps_mul coset g
    _ = _ := (heckeOperator_apply ..).symm

end Operator

theorem map_heckeCoeff (hf : f ∈ arithmeticForms N w) (σ : ℂ ≃+* ℂ) (k : ZMod N) (n : ℤ)
    (Y : MatMod N) : σ (heckeCoeff a k f n Y) = heckeCoeff a k f n (cyclotomicMatrix N σ * Y) := by

  set s := (cyclotomic σ).reduce N
  simp only [heckeCoeff, map_mul, map_div₀, map_sum, map_natCast, (hf.isConjugate σ _).map_coeff,
    map_stdAddChar, ← mul_assoc]
  refine congrArg (_ * ·) <|
    Fintype.sum_bijective (s • ·) ((isUnit_cyclotomic σ).map _).smul_bijective _ _ fun b => ?_
  simp [s, mul_comm]

theorem IsArithmeticForm.heckeOperator (hf : IsArithmeticForm w f) (M : ℕ)
    (hw : 0 ≤ w := by norm_num) : IsArithmeticForm w (heckeOperator hf.mem_forms M) where
  mem_forms := heckeOperator_mem_forms hf.mem_forms M
  mem_coeffSubring Y l := by

    lift w to ℕ using hw
    simp only [coeff_heckeOperator, heckeCoeff_eq hf.mem_forms, zpow_natCast]
    exact sum_mem fun _ _ => mul_mem (pow_mem (natCast_mem _ _) w) <| sum_mem fun b _ =>
      mul_mem (hf.mem_coeffSubring _ _) (pow_mem (stdAddChar_mem_cyclotomicIntegers _) b)
  isConjugate σ Y := by

    ext l
    simp [coeff_heckeOperator, map_heckeCoeff hf, -cons_mul]

variable {m : ℕ}

theorem exists_apply_eq_moebiusAct (hf : f ∈ arithmeticForms N 0) {Y : MatInt}
    (det_eq : Y.det = m) (dvd : m ∣ N) :
    ∃ F ∈ arithmeticForms N 0, ∀ τ, F 1 τ = f (reduce N Y) (moebiusAct Y τ) := by

  obtain ⟨Z, hZ, γ, rfl⟩ := exists_eq_mul_heckeReps (m.pos_of_dvd_of_pos dvd (NeZero.pos N)) det_eq
  let π := (ZMod.castHom dvd (ZMod m)).mapMatrix (m := Fin 2)
  let φ (W) := if π W * reduce m Z.adjugate = 0 then f W else 0
  have φ_mem : φ ∈ arithmeticForms N 0 := hf.ite_zero _ fun g W hg => by
    rw [map_mul, mul_assoc, (hg.map π).mul_right_eq_zero]
  refine ⟨_, φ_mem.heckeOperator m, fun τ => ?_⟩
  calc _ = ∑ X ∈ heckeReps m, φ (reduce N X) (moebiusAct X τ) := by
        simp [heckeOperator_apply, slash]
    _ = ∑ X ∈ heckeReps m with reduce m X * reduce m Z.adjugate = 0,
          f (reduce N X) (moebiusAct X τ) := by
        simp [φ, π, mapMatrix_reduce, sum_filter, apply_ite, ite_apply, -RingHom.mapMatrix_apply]
    _ = f (reduce N Z) (moebiusAct Z τ) := sum_heckeReps_adjugate hZ _
    _ = _ := by rw [map_mul, moebiusAct_coe_mul γ (det_pos_of_mem_heckeReps hZ), hf.apply_smul]

theorem IsIsogeny.jInvariant_mem {Z : MatInt} {τ τ' : ℍ} (hZ : IsIsogeny Z τ τ')
    {O : ValuationSubring ℂ} (hj : jInvariant τ ∈ O) : jInvariant τ' ∈ O := by
  obtain ⟨m, det_eq⟩ := Int.eq_succ_of_zero_lt hZ.1
  obtain ⟨F, hF, F_eq⟩ :=
    exists_apply_eq_moebiusAct (m := m + 1) jFunction_mem_arithmeticForms det_eq dvd_rfl
  simpa only [F_eq, hZ.2, coe_jFunction] using hF.apply_mem 1 hj

end Modular
