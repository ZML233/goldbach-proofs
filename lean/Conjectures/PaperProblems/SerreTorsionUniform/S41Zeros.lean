import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S38Pole
import Conjectures.PaperProblems.SerreTorsionUniform.S15Specialization
import Conjectures.PaperProblems.SerreTorsionUniform.S30Height

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/Abel/Zeros.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Matrix Modular Finset LaurentSeries regularFunctions
open ZMod (stdAddChar)
open scoped MatrixGroups Manifold

namespace Serre.BorcherdsInput

variable {p T : ℕ} [Fact p.Prime] {ψ : MatMod p} (F : BorcherdsInput T ψ) (g : SL(2, ZMod p))

def isogenyMultiplicity (X : MatInt) : ℕ := F.c X.det.natAbs (g⁻¹.1 * reduce p X)

open Classical in

noncomputable def expectedOrder (X : MatInt) (P τ : ℍ) : ℕ :=
  if IsIsogeny X P τ then ∑ k ∈ Icc 1 F.m₀, F.isogenyMultiplicity g (k • X) else 0

def normExponent (Z : MatInt) : ℕ := ∑ g, F.isogenyMultiplicity g Z

abbrev heckeMatrices : Finset (Σ _ : ℕ, MatInt) := (Icc 1 F.m₀).sigma heckeReps

def normDegree : ℕ := ∑ x ∈ F.heckeMatrices, F.normExponent x.2

noncomputable def expectedNorm (P : ℍ) : QSeriesFunction p :=
  ∏ x ∈ F.heckeMatrices, modularPolynomialFactor p x.2 P ^ F.normExponent x.2

variable {P τ : ℍ} {X : MatInt} {f : regularFunctions p}

theorem isogenyMultiplicity_triangular (a d : ℕ) (b : ℤ) :
    F.isogenyMultiplicity g !![a, b; 0, d] = F.graphMultiplicity g a d b := by
  rw [isogenyMultiplicity, eta_fin_two (reduce p _)]
  simp [graphMultiplicity, Int.natAbs_mul]

theorem isogenyMultiplicity_coe_mul (γ : SL(2, ℤ)) (X : MatInt) :
    F.isogenyMultiplicity (γ * g) (γ * X) = F.isogenyMultiplicity g X := by
  have cancel : (γ * g : SL(2, ZMod p))⁻¹.1 * reduce p γ = g⁻¹.1 :=
    congrArg Subtype.val (show (γ * g : SL(2, ZMod p))⁻¹ * γ = g⁻¹ by group)
  simp only [isogenyMultiplicity, map_mul, ← mul_assoc, cancel, det_mul, γ.det_coe, one_mul]

theorem normExponent_coe_mul (γ : SL(2, ℤ)) (X : MatInt) :
    F.normExponent (γ * X) = F.normExponent X :=
  (Fintype.sum_equiv (.mulLeft (γ : SL(2, ZMod p))) _ _ fun g =>
    (F.isogenyMultiplicity_coe_mul g γ X).symm).symm

theorem exists_expectedOrder_le_orderAt (P : ℍ) : ∃ f ∈ riemannRochSpace p (F.cuspOrder ·), f ≠ 0 ∧
    ∀ g X τ, F.expectedOrder g X P τ ≤ orderAt (f g) τ := by

  obtain ⟨S, S_ne, dvd, mem⟩ := F.exists_series_binomialProduct_dvd
  have := NeZero.mk F.m₀.factorial_ne_zero
  obtain ⟨f, hf, ne_zero, le_order⟩ :=
    exists_le_orderAt_of_formal_solution F.m₀.factorial P S_ne mem

  have triangular (g) {m Z} (hZ : Z ∈ heckeReps m) :
      ∑ k ∈ Icc 1 F.m₀, F.isogenyMultiplicity g (k • Z) ≤ orderAt (f g) (moebiusAct Z P) := by
    obtain ⟨a, b, d, ha, hb, -, rfl⟩ := mem_heckeReps.1 hZ
    let β : ZMod p := (b : ℤ)
    let e (k : ℕ) := F.graphMultiplicity g (a * k) (d * k) (k • β)
    have e_eq (k : ℕ) : F.isogenyMultiplicity g (k • !![(a : ℤ), b; 0, d]) = e k := by
      simpa [e, β, mul_comm] using F.isogenyMultiplicity_triangular g (a * k) (d * k) (k * b)
    simp only [e_eq]
    obtain small | large := le_or_gt d F.m₀
    ·

      have divides : (.C .X ^ d - .C (.C (stdAddChar β)) * .X ^ a) ^ ∑ k ∈ Icc 1 F.m₀, e k ∣ S g :=
        (PowerSeries.pow_dvd_binomialProduct
          (F.graphMultiplicity_eq_zero g) stdAddChar ha hb.pos _ _).trans (dvd g)
      exact le_order g a d _ b ha (Nat.dvd_factorial hb.pos small) divides
    ·
      have zero (k) (hk : k ∈ Icc 1 F.m₀) : e k = 0 := by
        refine F.graphMultiplicity_eq_zero g _ _ _ ?_
        grw [← (mem_Icc.1 hk).1, ← Nat.succ_le_of_lt ha]
        simpa
      simp [sum_eq_zero zero]

  refine ⟨f, hf, ne_zero, fun g' X τ => ?_⟩
  obtain none | isogeny := em' (IsIsogeny X P τ)
  · simp [expectedOrder, none]
  obtain ⟨m, Z, hZ : Z ∈ heckeReps m, γ, rfl, rfl⟩ := isogeny.exists_mem_heckeReps
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ZMod p), γ * g = g' := mul_left_surjective _ g'
  calc (F.expectedOrder (γ * g) (γ * Z) P (γ • moebiusAct Z P) : ℕ∞)
      = ∑ k ∈ Icc 1 F.m₀, F.isogenyMultiplicity g (k • Z) := by
        rw [expectedOrder, ite_eq_left isogeny]
        simp only [← Matrix.mul_smul, isogenyMultiplicity_coe_mul, Nat.cast_sum]
    _ ≤ orderAt (f g) (moebiusAct Z P) := mod_cast triangular g hZ
    _ = orderAt (f (γ * g)) (γ • moebiusAct Z P) := by
        simp only [← orderAt_comp_smul (f _), apply_smul f]

theorem sum_cuspOrder : ∑ g, F.cuspOrder g = F.normDegree * p := by

  let μ (a d : ℕ) (b : ZMod p) := ∑ g, F.graphMultiplicity g a d b
  have μ_eq (a d b : ℕ) : μ a d b = F.normExponent !![a, b; 0, d] := by
    simp [μ, normExponent, isogenyMultiplicity_triangular]
  have periodic (a d : ℕ) : Function.Periodic (fun b : ℕ => μ a d b) d := fun b =>
    calc μ a d (b + d : ℕ) = F.normExponent !![a, (b + d : ℕ); 0, d] := μ_eq ..
      _ = F.normExponent (ModularGroup.T * !![(a : ℤ), b; 0, d]) := by simp [ModularGroup.coe_T]
      _ = μ a d b := by rw [normExponent_coe_mul, μ_eq]
  calc _ = ∑ x ∈ F.m₀.underHyperbola, x.2 • ∑ b, μ x.1 x.2 b := by
        simp only [cuspOrder, μ, smul_eq_mul, mul_sum, sum_comm (γ := SL(2, ZMod p))]
    _ = ∑ x ∈ F.m₀.underHyperbola, p • ∑ b ∈ range x.2, μ x.1 x.2 b := by
        simp only [(periodic _ _).nsmul_sum_range_zmod]
    _ = _ := by
        simp only [μ_eq, smul_eq_mul, ← mul_sum, Nat.sum_underHyperbola, normDegree,
          sum_sigma, sum_heckeReps, mul_comm]

theorem orderTop_expectedNorm_le (P : ℍ) :
    (F.expectedNorm P).series.orderTop ≤ (-(F.normDegree * p) : ℤ) := by

  have factor (Z) : StartsWith (modularPolynomialFactor p Z P).series (-p) (deltaQuotient Z P) := by
    simpa [modularPolynomialFactor, -map_sub] using
      (startsWith_jFunction_sub p _).smul (deltaQuotient Z P)
  have start : StartsWith (F.expectedNorm P).series (-(F.normDegree * p))
      (∏ x ∈ F.heckeMatrices, deltaQuotient x.2 P ^ F.normExponent x.2) := by
    simpa [expectedNorm, normDegree, sum_mul] using StartsWith.prod fun _ _ => (factor _).pow _
  exact HahnSeries.orderTop_le_of_coeff_ne_zero <| start.coeff_eq.trans_ne <|
    prod_ne_zero_iff.2 fun x hx => pow_ne_zero _ (deltaQuotient_ne_zero (mem_sigma.1 hx).2 P)

open Classical in

theorem orderAt_expectedNorm_le (hP : NonCM P) (generator : GeneratesIsogenies X P τ) :
    orderAt (F.expectedNorm P) τ ≤ ∑ g, (F.expectedOrder g X P τ : ℕ∞) := by

  have holo := QSeriesFunction.mdifferentiable (N := p)
  have factor (x) (hx : x ∈ F.heckeMatrices) : orderAt (modularPolynomialFactor p x.2 P) τ =
      if jInvariant (moebiusAct x.2 P) = jInvariant τ then 1 else 0 := by
    rw [modularPolynomialFactor, Algebra.smul_def, map_mul, orderAt_mul_of_ne_zero (holo _) (holo _)
      (by simpa using deltaQuotient_ne_zero (mem_sigma.1 hx).2 P)]
    simpa using!
      (hP.of_isIsogeny (isIsogeny_moebiusAct (mem_sigma.1 hx).2 P)).orderAt_jInvariant_sub τ

  have order_eq : orderAt (F.expectedNorm P) τ = (∑ x ∈ F.heckeMatrices
      with jInvariant (moebiusAct x.2 P) = jInvariant τ, F.normExponent x.2 : ℕ) := by
    simp +contextual only [expectedNorm, QSeriesFunction.orderAt_prod, map_pow,
      orderAt_pow (holo _), factor]
    simp [sum_filter]
  rw [order_eq]
  norm_cast

  calc _ ≤ if IsIsogeny X P τ then ∑ k ∈ Icc 1 F.m₀, F.normExponent (k • X) else 0 :=
        generator.sum_heckeReps_le_sum_multiples _ F.normExponent_coe_mul
    _ = ∑ g, F.expectedOrder g X P τ := by
        simp only [normExponent, expectedOrder, sum_ite_irrel, sum_const_zero, sum_comm (γ := ℕ)]

theorem exists_prod_eq_smul_expectedNorm (hP : NonCM P)
    (hf : f ∈ riemannRochSpace p (F.cuspOrder ·)) (ne : f ≠ 0)
    (le_order : ∀ g X τ, F.expectedOrder g X P τ ≤ orderAt (f g) τ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∏ g, f g = c • F.expectedNorm P := by

  set R := F.expectedNorm P
  have order_le (τ) : orderAt R τ ≤ orderAt (∏ g, f g :) τ := by
    obtain ⟨X, generator⟩ := hP.exists_generatesIsogenies τ
    grw [F.orderAt_expectedNorm_le hP generator, le_order, QSeriesFunction.orderAt_prod]
  have pole_le : (-(F.normDegree * p) : ℤ) ≤ (∏ g, f g).series.orderTop := by
    rw [map_prod]
    exact le_orderTop_prod (fun g _ => hf g) (by simp [← Nat.cast_sum, F.sum_cuspOrder])
  have R_smul (γ : SL(2, ℤ)) (τ) : R (γ • τ) = R τ := by
    simp [R, expectedNorm, modularPolynomialFactor, jInvariant_smul, -ModularGroup.sl_moeb]
  obtain ⟨c, norm_eq⟩ : ∃ c : ℂ, ∏ g, f g = c • R :=
    exists_eq_smul_of_orderAt_le (prod_apply_smul (regularFunctions.mem_forms f)) R_smul
      (F.orderTop_expectedNorm_le P) pole_le order_le
  refine ⟨c, fun zero => ?_, norm_eq⟩
  simp [zero, Finset.prod_eq_zero_iff, apply_ne_zero f ne] at norm_eq

variable (P f) in

structure HasHeckeDivisor : Prop where

  mem : f ∈ riemannRochSpace p fun _ => F.poleOrderBound * p

  le_orderAt (g : SL(2, ZMod p)) (X : MatInt) (τ : ℍ) : F.expectedOrder g X P τ ≤ orderAt (f g) τ

  prod_eq : ∏ g, f g = F.expectedNorm P

theorem exists_prod_eq_algebraMap_and_poleLE (hψ : ψ ≠ 0) :
    ∃ u ∈ riemannRochSpace p fun g => 2 * p - p * triangularExcess (g.1 * ψ),
      ∃ c ≠ 0, ∏ g, u g = algebraMap ℂ _ c := by

  obtain ⟨v, hv, excess_eq⟩ := exists_triangularExcess_eq_one hψ
  let u : regularFunctions p :=
    ⟨fun g => lineUnit (g.1 *ᵥ v), (lineUnit_mem_arithmeticForms v).mem_regularFunctions⟩
  have u_ne (τ) : (∏ g, u g) τ ≠ 0 := by
    simpa [u, Finset.prod_eq_zero_iff] using
      fun g : SL(2, ZMod p) => lineUnit_ne_zero (mulVec_ne_zero hv g) τ
  obtain ⟨c, norm_u⟩ : ∃ c, ∏ g, u g = algebraMap ℂ _ c :=
    exists_eq_algebraMap_of_ne_zero (prod_apply_smul (regularFunctions.mem_forms u)) u_ne
  refine ⟨u, fun g => ?_, c, by simpa [norm_u] using u_ne I, norm_u⟩

  have start := startsWith_lineUnit (mulVec_ne_zero hv g)
  split_ifs at start with lower
  ·
    refine start.le_orderTop ?_
    grw [neg_sub, triangularExcess, ite_le_sup, sup_of_le_right NeZero.one_le]
    linarith [p.cast_nonneg (α := ℤ)]
  ·
    obtain ⟨b, start⟩ := start
    exact start.le_orderTop (by grind [excess_eq _ lower])

theorem sum_mul_normExponent_le : ∑ x ∈ F.heckeMatrices, x.1 * F.normExponent x.2 ≤
    p ^ 10 * (Fintype.card SL(2, ZMod p) * F.poleOrderBound) := by

  let C : ℝ := p ^ 10 * (Fintype.card SL(2, ZMod p) * (F.poleOrderBound / 25))
  have exponent_le {m Z} (hZ : Z ∈ heckeReps m) : F.normExponent Z ≤ C / m ^ 5 := by
    push_cast [normExponent, isogenyMultiplicity, det_of_mem_heckeReps hZ, Int.natAbs_natCast]
    grw [F.c_le_poleOrderBound_div_mul, isogenyWeight_le F.one_le F.le_p (pos_of_mem_heckeReps hZ),
      sum_const, card_univ]
    exact le_of_eq (by ring)
  rify
  calc _ ≤ ∑ m ∈ Icc 1 F.m₀, C * (1 / m ^ 2) := by
        rw [sum_sigma]
        gcongr with m hm
        grw [sum_le_sum fun Z hZ => mul_le_mul_of_nonneg_left (exponent_le hZ) m.cast_nonneg,
          sum_const, nsmul_eq_mul, card_heckeReps_le]
        exact le_of_eq (by push_cast; field)
    _ ≤ C * (4 ^ 2 / 6) := by
        grw [← mul_sum, sum_le_hasSum _ (fun _ _ => by positivity) hasSum_zeta_two, Real.pi_le_four]
    _ ≤ C * 25 := by
        gcongr
        norm_num
    _ = _ := by ring

theorem exists_hasHeckeDivisor (hP : NonCM P) : ∃ f, F.HasHeckeDivisor P f := by

  obtain ⟨f, hf, ne, le_order⟩ := F.exists_expectedOrder_le_orderAt P
  obtain ⟨c, hc, norm_f⟩ := F.exists_prod_eq_smul_expectedNorm hP hf ne le_order
  obtain ⟨u, hu, c', hc', norm_u⟩ := exists_prod_eq_algebraMap_and_poleLE F.ne_zero
  let e := 5 * 10 ^ 5 * F.L
  obtain ⟨κ, hκ⟩ : ∃ κ, κ ^ Fintype.card SL(2, ZMod p) = (c * c' ^ e)⁻¹ :=
    IsAlgClosed.exists_pow_nat_eq _ Fintype.card_pos
  refine ⟨κ • (u ^ e * f), Submodule.smul_mem _ κ fun g => ?pole, fun g X τ => ?zeros, ?norm⟩
  case pole =>
    refine le_orderTop_mul (le_orderTop_pow (hu g) e le_rfl) (hf g) ?_
    have le := F.cuspOrder_le g
    unfold poleOrderBound at le ⊢
    push_cast [e]
    linarith
  case zeros =>
    grw [le_order, ← smul_mul_assoc, MulMemClass.coe_mul, Pi.mul_apply, map_mul,
      orderAt_mul (QSeriesFunction.mdifferentiable _) (f g).mdifferentiable]
    exact le_add_self
  case norm =>
    calc _ = (κ ^ Fintype.card SL(2, ZMod p) * (c * c' ^ e)) • F.expectedNorm P := by
          simp [prod_smul, prod_mul_distrib, prod_pow, norm_u, norm_f, ← map_pow,
            ← Algebra.smul_def, smul_smul]
      _ = _ := by rw [hκ, inv_mul_cancel₀ (by simp [hc, hc']), one_smul]

theorem expectedOrder_one (hX : IsIsogeny X P τ) : F.expectedOrder 1 X P τ =
    ∑ k ∈ Icc 1 F.m₀, F.c (k ^ 2 * X.det.natAbs) (k • reduce p X) := by
  simp [expectedOrder, hX, isogenyMultiplicity, ↓det_smul_of_tower, Int.natAbs_mul, Int.natAbs_pow]

namespace HasHeckeDivisor

variable {F} (hf : F.HasHeckeDivisor P f)
include hf

theorem normDegree_le : F.normDegree ≤ Fintype.card SL(2, ZMod p) * F.poleOrderBound := by

  have pole : (-(Fintype.card SL(2, ZMod p) * F.poleOrderBound * p) : ℤ) ≤
      (F.expectedNorm P).series.orderTop := by
    rw [← hf.prod_eq, map_prod]
    exact le_orderTop_prod (fun g _ => hf.mem g) (by simp [mul_assoc])
  have le : (F.normDegree * p : ℤ) ≤ Fintype.card SL(2, ZMod p) * F.poleOrderBound * p :=
    le_of_neg_le_neg (WithTop.coe_le_coe.1 (pole.trans (F.orderTop_expectedNorm_le P)))
  exact Nat.le_of_mul_le_mul_right (mod_cast le) (NeZero.pos p)

theorem orderAt_le (hP : NonCM P) (generator : GeneratesIsogenies X P τ) :
    orderAt (f 1) τ ≤ F.expectedOrder 1 X P τ := by

  rw [← ENat.add_le_add_iff_right (k := ∑ g ∈ univ.erase 1, F.expectedOrder g X P τ) (by simp)]
  calc _ ≤ ∑ g, orderAt (f g) τ := by grw [← add_sum_erase _ _ (mem_univ 1), hf.le_orderAt]
    _ = orderAt (F.expectedNorm P) τ := by rw [← hf.prod_eq, QSeriesFunction.orderAt_prod]
    _ ≤ _ := (F.orderAt_expectedNorm_le hP generator).trans_eq (add_sum_erase _ _ (mem_univ 1)).symm

theorem mul_le_orderAt (hX : IsIsogeny X P τ) (orthogonal : detPairing ψ (reduce p X) = 0) {k : ℕ}
    (det_le : k ^ 2 * X.det ≤ T) : (F.L * k : ℕ) ≤ orderAt (f 1) τ := by
  grw [← hf.le_orderAt 1 X τ, Nat.cast_le, F.expectedOrder_one hX]
  have d_pos := hX.1
  lift X.det to ℕ using d_pos.le with d
  norm_cast at d_pos det_le
  have le_c (i) (hi : i ≤ k) : F.L ≤ F.c (i ^ 2 * d) (i • reduce p X) :=
    F.le_c (by grw [hi, det_le]) (by rw [map_nsmul, orthogonal, smul_zero])

  have k_le : k ≤ F.m₀ :=
    calc k ≤ k ^ 2 * d := le_mul_of_le_of_one_le (Nat.le_self_pow two_ne_zero k) d_pos
      _ ≤ F.m₀ := le_of_not_gt fun lt => (F.L_pos.trans_le (le_c k le_rfl)).ne' (F.eq_zero lt _)

  grw [← k_le]
  simpa [mul_comm k] using card_nsmul_le_sum (Icc 1 k) _ _ fun i hi => le_c i (mem_Icc.1 hi).2

theorem orderAt_le_mul (hP : NonCM P) (generator : GeneratesIsogenies X P τ) {W : ℕ} (hW : 1 ≤ W)
    (orthogonal : IsIsogeny X P τ → detPairing ψ (reduce p X) = 0 → T ≤ W ^ 2 * X.det.natAbs)
    (parallel : IsIsogeny X P τ → reduce p X ∈ ZMod p ∙ ψ → T ^ 3 ≤ W ^ 2 * X.det.natAbs) :
    orderAt (f 1) τ ≤ (F.poleOrderBound * W : ℕ) := by
  grw [hf.orderAt_le hP generator, Nat.cast_le]
  obtain none | hX := em' (IsIsogeny X P τ)
  · simp [expectedOrder, none]

  rw [F.expectedOrder_one hX]
  rify
  grw [F.c_le_poleOrderBound_div_mul, ← mul_sum, sum_isogenyWeight_multiples_le F.one_le F.le_p hW
    (Int.natAbs_pos.2 hX.1.ne') (orthogonal hX) (parallel hX),
    div_le_self (by positivity) (by norm_num)]

end HasHeckeDivisor

end Serre.BorcherdsInput
