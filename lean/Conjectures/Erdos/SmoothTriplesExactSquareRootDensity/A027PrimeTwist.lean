import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A001PrimeTwist
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A005PrimeTwist

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.PrimeTwist.PrimeSum
/-!
# Uniform twisted Dirichlet character sums over dyadic prime intervals

All moduli, imprimitive characters and real frequencies are allowed.
Only a principal character contributes a main term. The logarithmic loss
in the error is cubic, including when the endpoints are sharp.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist
open ErdosGRH

open Finset

variable {N : ℕ} [NeZero N]

/-- The archimedean character times a Dirichlet character. -/
def twistedChar (χ : DirichletCharacter ℂ N) (u : ℝ) (n : ℕ) : ℂ :=
  χ n * phase u n

/-- Uniform estimate for log-weighted prefixes, with an arbitrary upper envelope. -/
theorem norm_log_prime_sum (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ N) (u : ℝ) {x : ℕ} {X : ℝ} (hx : 1 ≤ x) (hxX : (x : ℝ) ≤ X) :
    ‖∑ n ∈ Icc 1 x with n.Prime, twistedChar χ u n * (Real.log n : ℂ)‖ ≤
      (if χ = 1 then 2 * (X + 2) / (1 + |u|) else 0) +
      9000 * Real.sqrt (X + 1) * (conductorLog N u X) ^ 3 * Real.log (X + 6) := by
  have hI := bridgeInput_entireL χ (fun _ hs => entireL_ne_zero_of_GRH hGRH χ hs)
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hL := two_le_conductorLog (N := N) u (hx'.trans hxX)
  have hδ : 0 < (conductorLog N u X)⁻¹ := inv_pos.mpr (by linarith)
  have hδ₂ : (conductorLog N u X)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hL
  have hS := norm_twisted_sum hI u hx hδ hδ₂
  let a := fun n : ℕ => χ n * (Λ n : ℂ)
  have heq : (∑ n ∈ Icc 1 x with n.Prime, twistedChar χ u n * (Real.log n : ℂ)) =
      ∑ n ∈ Icc 1 x with n.Prime, twist a u n := by
    refine sum_congr rfl (fun n hn => ?_)
    simp only [twistedChar, twist, a, ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2]
    ring
  rw [heq]
  refine (norm_prime_sum_le_full (coeff_twist hI.coeff_le u) hx).trans ?_
  refine (add_le_add hS le_rfl).trans ?_
  rw [add_assoc]
  refine add_le_add ?_ (conductorLog_prefix u hx' hxX)
  split_ifs with hχ
  · rw [norm_one, one_mul]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · simp

/-- Bound the square root and short logarithm after summation by parts. -/
theorem dyadic_error_le {Q : ℝ} (hQ : 2 ≤ Q) (u : ℝ) (N : ℕ) [NeZero N] :
    2 * (9000 * Real.sqrt (2 * Q + 1) * (conductorLog N u (2 * Q)) ^ 3 *
      Real.log (2 * Q + 6)) / Real.log Q ≤
      144000 * Real.sqrt Q * (conductorLog N u (2 * Q)) ^ 3 := by
  have hQ0 : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  have hsqrt : Real.sqrt (2 * Q + 1) ≤ 2 * Real.sqrt Q := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by linarith),
      mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hL : 0 < conductorLog N u (2 * Q) :=
    lt_of_lt_of_le (by norm_num) (two_le_conductorLog u (by linarith))
  have hlog' : 0 ≤ Real.log (2 * Q + 6) := Real.log_nonneg (by linarith)
  rw [div_le_iff₀ hlog]
  calc
    _ ≤ 2 * (9000 * (2 * Real.sqrt Q) * (conductorLog N u (2 * Q)) ^ 3 *
        (4 * Real.log Q)) := by
      gcongr
      exact dyadic_log_le hQ
    _ = _ := by ring

/-- A sharp cutoff on any nonempty subinterval of the dyadic range. -/
theorem norm_twisted_prime_interval (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ N) (u : ℝ) {Q : ℝ} (hQ : 2 ≤ Q)
    {a b : ℕ} (ha : Q ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2 * Q) :
    ‖∑ p ∈ Icc a b with p.Prime, χ p * (p : ℂ) ^ ((u : ℂ) * I)‖ ≤
      (if χ = 1 then 12 * Q / (Real.log Q * (1 + |u|)) else 0) +
      144000 * Real.sqrt Q * (conductorLog N u (2 * Q)) ^ 3 := by
  have ha' : 2 ≤ a := by exact_mod_cast hQ.trans ha
  have hQ0 : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  have hL : 0 < conductorLog N u (2 * Q) :=
    lt_of_lt_of_le (by norm_num) (two_le_conductorLog u (by linarith))
  have hlog' : 0 ≤ Real.log (2 * Q + 6) := Real.log_nonneg (by linarith)
  let B := (if χ = 1 then 2 * (2 * Q + 2) / (1 + |u|) else 0) +
    9000 * Real.sqrt (2 * Q + 1) * (conductorLog N u (2 * Q)) ^ 3 * Real.log (2 * Q + 6)
  have hB : 0 ≤ B := by unfold B; split <;> positivity
  have h := norm_prime_sum_of_log (twistedChar χ u) (B := 2 * B) ha' hab (by
    intro n han hnb
    refine norm_prime_sum_interval (fun k => twistedChar χ u k * (Real.log k : ℂ)) ha' han ?_
    intro x hx hxn
    exact norm_log_prime_sum hGRH χ u hx
      (le_trans (by exact_mod_cast hxn.trans hnb : (x : ℝ) ≤ b) hb))
  refine h.trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) hlog (Real.log_le_log (by linarith) ha)).trans ?_
  unfold B
  rw [mul_add, add_div]
  refine add_le_add ?_ (dyadic_error_le hQ u N)
  split_ifs with hχ
  · rw [← mul_div_assoc, div_div, mul_comm (1 + |u|) (Real.log Q)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · simp

/-- Dyadic half-open interval with real endpoints. -/
theorem norm_twisted_prime_dyadic (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ N) (u : ℝ) {Q : ℝ} (hQ : 2 ≤ Q) :
    ‖∑ p ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊ with p.Prime, χ p * (p : ℂ) ^ ((u : ℂ) * I)‖ ≤
      (if χ = 1 then 12 * Q / (Real.log Q * (1 + |u|)) else 0) +
      144000 * Real.sqrt Q * (conductorLog N u (2 * Q)) ^ 3 := by
  have hab : ⌈Q⌉₊ < ⌈2 * Q⌉₊ :=
    Nat.lt_ceil.mpr ((Nat.ceil_lt_add_one (by linarith : 0 ≤ Q)).trans (by linarith))
  have hb : ((⌈2 * Q⌉₊ - 1 : ℕ) : ℝ) ≤ 2 * Q :=
    (Nat.lt_ceil.mp (show ⌈2 * Q⌉₊ - 1 < ⌈2 * Q⌉₊ by omega)).le
  rw [show Ico ⌈Q⌉₊ ⌈2 * Q⌉₊ = Icc ⌈Q⌉₊ (⌈2 * Q⌉₊ - 1) by ext; simp; omega]
  exact norm_twisted_prime_interval hGRH χ u hQ (Nat.le_ceil Q) (by omega) hb

end ArrayChowla.PrimeTwist
end

-- Chowla.PrimeTwist.Expansion
/-!
# Prime sums for the expansion argument

Uniformity holds for all polynomially bounded moduli and frequencies.
Only the prime-sum input to expansion is treated here. Its lower cutoff
on the prime scale is a 44th power of the logarithm.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist
open ErdosGRH

/-- Transfer the square-root error to a power of the actual prime count. -/
theorem error_le_card_rpow {Q L n : ℝ} (hQ : 2 ≤ Q) (hn : 0 ≤ n)
    (hnQ : Q / Real.log Q ≤ 8 * n) (hlog : Real.log Q ≤ L) (hL : L ^ 22 ≤ Q) :
    Real.sqrt Q * L ^ 3 ≤ 4 * n ^ ((2 : ℝ) / 3) := by
  have hQ0 : 0 < Q := by linarith
  have hlog0 : 0 < Real.log Q := Real.log_pos (by linarith)
  have hL0 : 0 < L := hlog0.trans_le hlog
  have hs : L ^ 11 ≤ Real.sqrt Q := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hL)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0 : ℕ))).mp
  calc
    _ ≤ (Q / Real.log Q) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      calc
        _ ≤ (Real.sqrt Q * L ^ 3) ^ 3 * L ^ 2 := by gcongr
        _ = (Real.sqrt Q) ^ 3 * L ^ 11 := by ring
        _ ≤ (Real.sqrt Q) ^ 3 * Real.sqrt Q := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = Q ^ 2 := by
          rw [show (Real.sqrt Q) ^ 3 * Real.sqrt Q = ((Real.sqrt Q) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hQ0.le]
    _ ≤ (8 * n) ^ 2 := by gcongr
    _ = (4 * n ^ ((2 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow 4, ← Real.rpow_mul_natCast hn,
        show (2 : ℝ) / 3 * (3 : ℕ) = 2 by norm_num, Real.rpow_two]
      ring

/-- A single exponent works for any fixed polynomial height once the main scale is large. -/
theorem conductorLog_pow_le {N : ℕ} [NeZero N] {u Q Y C : ℝ} (hY : 2 ≤ Y) (hC : 0 ≤ C)
    (hYlog : 2 * C + 7 ≤ Real.log Y) (hQ : 2 ≤ Q)
    (hQmin : Real.log Y ^ 44 ≤ Q) (hQmax : Q ≤ Y)
    (hN : (N : ℝ) ≤ Y ^ C) (hu : |u| ≤ Y ^ C) :
    (conductorLog N u (2 * Q)) ^ 22 ≤ Q := by
  have hY0 : 0 < Y := by linarith
  have hQ0 : 0 < Q := by linarith
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hlog0 : 0 < Real.log Y := by linarith
  have hYY : 1 ≤ Y ^ C := Real.one_le_rpow (by linarith) hC
  have h6 : 40 ≤ Y ^ 6 := by
    have : (2 : ℝ) ^ 6 ≤ Y ^ 6 := by gcongr
    linarith
  have hb : 4 * (N : ℝ) * (1 + |u|) * (2 * Q + 6) ≤ Y ^ (2 * C + 7) := by
    calc
      _ ≤ 4 * Y ^ C * (2 * Y ^ C) * (5 * Y) := by
        have h₁ : 1 + |u| ≤ 2 * Y ^ C := by linarith
        have h₂ : 2 * Q + 6 ≤ 5 * Y := by linarith
        gcongr
      _ = 40 * (Y ^ C * Y ^ C * Y) := by ring
      _ ≤ Y ^ 6 * (Y ^ C * Y ^ C * Y) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := by
        rw [show 2 * C + 7 = (↑(6 : ℕ) : ℝ) + (C + C + 1) by push_cast; ring,
          Real.rpow_add hY0, Real.rpow_natCast, Real.rpow_add hY0,
          Real.rpow_add hY0, Real.rpow_one]
  have hL : conductorLog N u (2 * Q) ≤ Real.log Y ^ 2 := by
    refine (Real.log_le_log (by positivity) hb).trans ?_
    rw [Real.log_rpow hY0, sq]
    exact mul_le_mul_of_nonneg_right hYlog hlog0.le
  have hL0 : 0 ≤ conductorLog N u (2 * Q) := by
    linarith [two_le_conductorLog (N := N) u (X := 2 * Q) (by linarith)]
  calc
    _ ≤ (Real.log Y ^ 2) ^ 22 := by gcongr
    _ ≤ Q := by rw [← pow_mul]; exact hQmin

/-- The uniform estimate in the expansion lemma with the error expressed as
the two-thirds power of the number of primes. -/
theorem eventually_norm_twisted_prime_expansion (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      ∀ (N : ℕ) [NeZero N], (N : ℝ) ≤ Y ^ C →
      ∀ (χ : DirichletCharacter ℂ N) (u : ℝ), |u| ≤ Y ^ C →
      ‖∑ p ∈ dyadicPrimes Q, χ p * (p : ℂ) ^ ((u : ℂ) * I)‖ ≤
        (if χ = 1 then 96 * ((dyadicPrimes Q).card : ℝ) / (1 + |u|) else 0) +
        576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.1 (eventually_dyadic_lower hGRH)
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * C + 7)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀)] with Y hY hYlog hY₀
  intro Q hQmin hQmax N _ hN χ u hu
  have hQlog : Real.log Y ≤ Q := by
    refine le_trans ?_ hQmin
    simpa using pow_le_pow_right₀ (show 1 ≤ Real.log Y by linarith) (show 1 ≤ 44 by decide)
  have hQ : 2 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hcard := hQ₀ Q (hY₀.trans hQlog)
  have hlog : Real.log Q ≤ conductorLog N u (2 * Q) := by
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    have hNu : 4 ≤ 4 * (N : ℝ) * (1 + |u|) := by nlinarith [abs_nonneg u]
    exact Real.log_le_log hQ0 (by nlinarith)
  have hpow := conductorLog_pow_le hY hC hYlog hQ hQmin hQmax hN hu
  have herr := error_le_card_rpow hQ (by positivity) hcard hlog hpow
  refine (norm_twisted_prime_dyadic hGRH χ u hQ).trans (add_le_add ?_ ?_)
  · split_ifs with hχ
    · rw [← div_div, mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · exact le_rfl
  · rw [mul_assoc]
    linarith

end ArrayChowla.PrimeTwist
end

-- Chowla.PrimeTwist.Mixing
/-!
# Expansion for labelled points and primes

The discrepancy exponent in the normalized edge bound is two thirds.
Both constants are explicit. All dependence on the polynomial height
of the modulus is confined to the threshold on the ambient scale.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ErdosGRH

/-- Constant in the secondary term of the edge estimate. -/
def discrepancyConst : ℝ := 8 * 5121 ^ 2 * 4 * 576000 ^ 2

/-- Constant in the main term of the edge estimate. -/
def arithmeticConst : ℝ := 4 * 18432 * 131072

theorem discrepancyConst_pos : 0 < discrepancyConst := by unfold discrepancyConst; positivity

theorem arithmeticConst_pos : 0 < arithmeticConst := by unfold arithmeticConst; positivity

theorem square_prime_error {n : ℝ} (hn : 0 < n) :
    (576000 * n ^ ((2 : ℝ) / 3)) ^ 2 =
    (576000 : ℝ) ^ 2 * n ^ 2 * n ^ (-(2 : ℝ) / 3) := by
  rw [mul_pow, ← Real.rpow_mul_natCast hn.le, mul_assoc, ← Real.rpow_two n,
    ← Real.rpow_add hn]
  congr 2
  norm_num

/-- Scale and frequency bounds for the chosen grid. -/
theorem grid_control {Y ε : ℝ} (hY : 1 ≤ Y) (hε₀ : Y⁻¹ ≤ ε) (hε₁ : ε ≤ 1) :
    let m := ⌈Y / ε⌉₊
    Y ≤ (m : ℝ) ∧ Y ≤ (m : ℝ) * ε ∧ (m : ℝ) * ε ≤ 2 * Y ∧
      ∀ z ∈ grid m, |time z| ≤ Y ^ 2 := by
  let m := ⌈Y / ε⌉₊
  have hY0 : 0 < Y := by linarith
  have he : 0 < ε := (inv_pos.mpr hY0).trans_le hε₀
  have hlo : Y ≤ (m : ℝ) * ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hhi : (m : ℝ) * ε ≤ 2 * Y := by
    have hceil : (m : ℝ) < Y / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h := (lt_div_iff₀ he).mp (show (m : ℝ) - 1 < Y / ε by linarith)
    linarith
  have hm : Y ≤ (m : ℝ) := hlo.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hε₁)
  have hm₂ : (m : ℝ) ≤ 2 * Y ^ 2 := by
    have h := (mul_le_mul_of_nonneg_left hε₀ (Nat.cast_nonneg m)).trans hhi
    rw [← div_eq_mul_inv, div_le_iff₀ hY0] at h
    linarith
  refine ⟨hm, hlo, hhi, ?_⟩
  intro z hz
  obtain ⟨hk, hl⟩ := mem_product.mp hz
  have hk' : (z.1 : ℝ) < m := by exact_mod_cast mem_range.mp hk
  have hl' : (z.2 : ℝ) < m := by exact_mod_cast mem_range.mp hl
  rw [time, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128),
    div_le_iff₀ (by norm_num), abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) z.1, Nat.cast_nonneg (α := ℝ) z.2]

variable {ι κ : Type*} {S : Finset ι} {T : Finset κ} {P : Finset ℕ}
  {x : ι → ℝ} {y : κ → ℝ} {Y Q ε M : ℝ} {m : ℕ}

theorem mixing_of_prime_bound {b : ℕ} [NeZero b] (d : ℕ)
    (a : ι → ZMod b) {c : κ → ZMod b} (hc : ∀ j ∈ T, IsUnit (c j))
    (hQ : 0 < Q) (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hm₁ : Y ≤ (m : ℝ) * ε) (hm₂ : (m : ℝ) * ε ≤ 2 * Y)
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hP : ∀ p ∈ P, Q ≤ (p : ℝ)) (hN : 0 < (P.card : ℝ))
    (h : PrimeBound b m P (576000 * (P.card : ℝ) ^ ((2 : ℝ) / 3))) :
    ((incidences S T P x y a c d Q ε).card : ℝ) / (P.card : ℝ) ^ 2 ≤
      discrepancyConst * M * (P.card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      arithmeticConst * ((rootCount b d : ℝ) / b.totient) *
        (ε * S.card * T.card / Y) := by
  have hφ : 0 < (b.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos b)
  have hm₀ : 0 < (m : ℝ) := hY.trans_le hm
  have hs := spectrum_bound hY hm hS hT a c d h
  have hi := incidence_le_spectrum d a hc hQ hY hm₂ hS hT hP
  rw [div_le_iff₀ (by positivity), ← mul_le_mul_iff_of_pos_right
    (show 0 < (b.totient : ℝ) * (m : ℝ) ^ 2 by positivity)]
  refine hi.trans ((mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)).trans ?_)
  rw [square_prime_error hN, mul_add (4 : ℝ), add_mul _ _ ((P.card : ℝ) ^ 2),
    (add_mul) _ _ ((b.totient : ℝ) * (m : ℝ) ^ 2)]
  refine add_le_add ?_ ?_
  · unfold discrepancyConst
    exact le_of_eq (by ring)
  · let A := arithmeticConst * (rootCount b d : ℝ) * (P.card : ℝ) ^ 2 *
      S.card * T.card * m
    have hA : 0 ≤ A := by unfold A; have := arithmeticConst_pos; positivity
    calc
      _ = A * Y / Y := by rw [mul_div_cancel_right₀ _ hY.ne']; unfold A arithmeticConst; ring
      _ ≤ A * ((m : ℝ) * ε) / Y :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm₁ hA) hY.le
      _ = _ := by unfold A; field_simp

/-- The normalized edge bound. Only the second label family needs to
be explicitly unit-valued, since matching forces it for the first. -/
theorem eventually_mixing (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ (b : ℕ) [NeZero b], (b : ℝ) ≤ Y ^ C → ∀ (d : ℕ)
        {ι κ : Type*} (S : Finset ι) (T : Finset κ) (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b)
        (c : κ → ZMod b), Configuration S x Y M → Configuration T y Y M →
      (∀ j ∈ T, IsUnit (c j)) →
      ((incidences S T (dyadicPrimes Q) x y a c d Q ε).card : ℝ) /
        ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      arithmeticConst * ((rootCount b d : ℝ) / b.totient) * (ε * S.card * T.card / Y) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (eventually_dyadic_lower hGRH)
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀),
    eventually_norm_twisted_prime_expansion hGRH (max C 2) (le_max_of_le_left hC)]
    with Y hY hYlog hY₀ hprime
  intro Q ε M hQmin hQmax hε₀ hε₁ b _ hb d ι κ S T x y a c hS hT hc
  have hQlog : Real.log Y ≤ Q := by
    refine le_trans ?_ hQmin
    simpa using pow_le_pow_right₀ (show 1 ≤ Real.log Y by linarith) (show 1 ≤ 44 by decide)
  have hQ : 2 ≤ Q := hYlog.trans hQlog
  have hN : 0 < ((dyadicPrimes Q).card : ℝ) := by
    have hp : 0 < Q / Real.log Q := div_pos (by linarith) (Real.log_pos (by linarith))
    linarith [hQ₀ Q (hY₀.trans hQlog)]
  obtain ⟨hm, hm₁, hm₂, htime⟩ := grid_control (by linarith : 1 ≤ Y) hε₀ hε₁
  refine mixing_of_prime_bound d a hc (by linarith) (by linarith) hm hm₁ hm₂ hS hT
    (fun p hp => (mem_dyadicPrimes.mp hp).1) hN ?_
  intro χ z hz
  have hb' : (b : ℝ) ≤ Y ^ (max C 2) :=
    hb.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _))
  have hu : |time z| ≤ Y ^ (max C 2) := by
    refine (htime z hz).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
  exact hprime Q hQmin hQmax b hb' χ (time z) hu

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Labels
/-!
# Edge-set versions of the expansion theorem

These statements allow an arbitrary subcollection of labelled edges,
including restrictions that depend on both endpoints. The label count
keeps multiplicities of distinct prime pairs on each edge.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ErdosGRH

variable {ι κ : Type*} {b : ℕ} [NeZero b]

/-- Each retained edge has its two prime labels and satisfies the location constraint. -/
def Located (S : Finset ι) (T : Finset κ) (E : ι → κ → Finset (ℕ × ℕ))
    (x : ι → ℝ) (y : κ → ℝ) (Q ε : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q : ℕ⦄, (p,q) ∈ E i j →
    p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q ∧
      |(p : ℝ) * x i - q * y j| ≤ ε * Q

/-- Both primes are units modulo \(b\) and the power congruence holds. -/
def Compatible (S : Finset ι) (T : Finset κ) (E : ι → κ → Finset (ℕ × ℕ))
    (a : ι → ZMod b) (c : κ → ZMod b) (d : ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q : ℕ⦄, (p,q) ∈ E i j → Matches d (a i) (c j) p q

omit [NeZero b] in
theorem label_count_le {S : Finset ι} {T : Finset κ} {E : ι → κ → Finset (ℕ × ℕ)}
    {x : ι → ℝ} {y : κ → ℝ} {a : ι → ZMod b} {c : κ → ZMod b}
    {d : ℕ} {Q ε : ℝ} (hE : Located S T E x y Q ε) (hcon : Compatible S T E a c d) :
    (∑ i ∈ S, ∑ j ∈ T, (E i j).card) ≤ (incidences S T (dyadicPrimes Q) x y a c d Q ε).card := by
  let P := dyadicPrimes Q
  let A := fun i j => (P ×ˢ P).filter (fun e =>
    Matches d (a i) (c j) e.1 e.2 ∧ |(e.1 : ℝ) * x i - e.2 * y j| ≤ ε * Q)
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ T, (A i j).card := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => card_le_card ?_
      rintro ⟨p,q⟩ hpq
      obtain ⟨hp, hq, hloc⟩ := hE i hi j hj hpq
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, hcon i hi j hj hpq, hloc⟩
    _ = _ := by
      simp only [incidences, A, P, card_eq_sum_ones, sum_filter, sum_product]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]

theorem eventually_labelled_mixing (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ (b : ℕ) [NeZero b], (b : ℝ) ≤ Y ^ C → ∀ (d : ℕ)
        {ι κ : Type*} (S : Finset ι) (T : Finset κ) (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b)
        (c : κ → ZMod b) (E : ι → κ → Finset (ℕ × ℕ)),
      Configuration S x Y M → Configuration T y Y M → (∀ j ∈ T, IsUnit (c j)) →
      Located S T E x y Q ε → Compatible S T E a c d →
      ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      arithmeticConst * ((rootCount b d : ℝ) / b.totient) * (ε * S.card * T.card / Y) := by
  filter_upwards [eventually_mixing hGRH C hC] with Y h
  intro Q ε M hQ₁ hQ₂ hε₁ hε₂ b _ hb d ι κ S T x y a c E hS hT hc hE hcon
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (label_count_le hE hcon))
    (by positivity)).trans (h Q ε M hQ₁ hQ₂ hε₁ hε₂ b hb d S T x y a c hS hT hc)

theorem eventually_self_mixing (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ (b : ℕ) [NeZero b], (b : ℝ) ≤ Y ^ C → ∀ (d : ℕ), 0 < d →
      ∀ {ι : Type*} (S : Finset ι) (x : ι → ℝ) (a : ι → ZMod b) (E : ι → ι → Finset (ℕ × ℕ)),
      Configuration S x Y M → (∀ i ∈ S, IsUnit (a i)) →
      Located S S E x x Q ε → Compatible S S E a a d →
      ((∑ i ∈ S, ∑ j ∈ S, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) * S.card +
      arithmeticConst * (rootLoss d / Real.sqrt b) * (ε * S.card * S.card / Y) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_labelled_mixing hGRH C hC] with Y hY h
  intro Q ε M hQ₁ hQ₂ hε₁ hε₂ b _ hb d hd ι S x a E hS ha hE hcon
  have hY₀ : 0 < Y := by linarith
  have hε : 0 < ε := (inv_pos.mpr hY₀).trans_le hε₁
  have H := h Q ε M hQ₁ hQ₂ hε₁ hε₂ b hb d S S x x a a E hS hS ha hE hcon
  rw [← sq (S.card : ℝ), Real.sqrt_sq (Nat.cast_nonneg _)] at H
  exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rootCount_ratio hd b) arithmeticConst_pos.le) (by positivity)))

theorem eventually_location_mixing (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ {ι κ : Type*} (S : Finset ι) (T : Finset κ) (x : ι → ℝ) (y : κ → ℝ)
        (E : ι → κ → Finset (ℕ × ℕ)),
      Configuration S x Y M → Configuration T y Y M → Located S T E x y Q ε →
      ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      arithmeticConst * (ε * S.card * T.card / Y) := by
  filter_upwards [eventually_labelled_mixing hGRH 0 le_rfl] with Y h
  intro Q ε M hQ₁ hQ₂ hε₁ hε₂ ι κ S T x y E hS hT hE
  have hcon : Compatible S T E (fun _ => (1 : ZMod 1)) (fun _ => 1) 1 := by
    intro i hi j hj p q _
    exact ⟨by rw [Subsingleton.elim (p : ZMod 1) 1]; exact isUnit_one,
      by rw [Subsingleton.elim (q : ZMod 1) 1]; exact isUnit_one, Subsingleton.elim _ _⟩
  have H := h Q ε M hQ₁ hQ₂ hε₁ hε₂ 1 (by simp) 1 S T x y (fun _ => 1)
    (fun _ => 1) E hS hT (fun _ _ => isUnit_one) hE hcon
  simpa only [rootCount_one, Nat.totient_one, Nat.cast_one, div_one, mul_one] using H

theorem eventually_location_self (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ {ι : Type*} (S : Finset ι) (x : ι → ℝ) (E : ι → ι → Finset (ℕ × ℕ)),
      Configuration S x Y M → Located S S E x x Q ε →
      ((∑ i ∈ S, ∑ j ∈ S, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) * S.card +
      arithmeticConst * (ε * S.card * S.card / Y) := by
  filter_upwards [eventually_location_mixing hGRH] with Y h
  intro Q ε M hQ₁ hQ₂ hε₁ hε₂ ι S x E hS hE
  have H := h Q ε M hQ₁ hQ₂ hε₁ hε₂ S S x x E hS hS hE
  rwa [← sq (S.card : ℝ), Real.sqrt_sq (Nat.cast_nonneg _)] at H

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.PrimeKernel
/-!
# Pointwise majorization of the prescribed prime edges

For each pair of positions the grid kernel counts every retained prime
pair with positive weight. Splitting off the summable principal tail
leaves a nonnegative spectral weight controlled by the prime error.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {P : Finset ℕ} {m : ℕ} {Y Q : ℝ}

/-- Spectral weight of the entire prime band. -/
def primeWeight (P : Finset ℕ) (z : ℕ × ℕ) : ℝ :=
  ‖primeSum P (1 : DirichletCharacter ℂ 1) (time z)‖ ^ 2

/-- Residual weight after removal of the summable part. -/
def residual (P : Finset ℕ) (z : ℕ × ℕ) : ℝ :=
  max (primeWeight P z - 18432 * (P.card : ℝ) ^ 2 * tailWeight (time z)) 0

theorem residual_nonneg (P : Finset ℕ) (z : ℕ × ℕ) : 0 ≤ residual P z := le_max_right _ _

theorem residual_le {E : ℝ} (h : PrimeBound 1 m P E) {z : ℕ × ℕ} (hz : z ∈ grid m) :
    residual P z ≤ 2 * E ^ 2 := by
  have hb := h.squared (1 : DirichletCharacter ℂ 1) 1 hz
  simp only [one_pow, inv_one, principalCoeff, ite_true] at hb
  exact max_le (sub_le_iff_le_add.mpr hb) (by positivity)

theorem weight_split (P : Finset ℕ) (z : ℕ × ℕ) {r : ℝ} (hr : r ≤ 1) :
    primeWeight P z * r ≤ residual P z * r + 18432 * (P.card : ℝ) ^ 2 * tailWeight (time z) := by
  have hw : 0 ≤ primeWeight P z := sq_nonneg _
  have hdiff : 0 ≤ primeWeight P z - residual P z := by
    exact sub_nonneg.mpr (max_le (sub_le_self _ (mul_nonneg (by positivity)
      (tailWeight_nonneg _))) hw)
  have ht := le_max_left (primeWeight P z - 18432 * (P.card : ℝ) ^ 2 * tailWeight (time z)) 0
  change _ ≤ residual P z at ht
  nlinarith [mul_le_of_le_one_right hdiff hr]

theorem shifted_prime_series (hP : ∀ p ∈ P, p ≠ 0) (a t : ℝ) :
    series P (fun _ => 1) (fun p => a + Real.log p) t =
      osc t a * primeSum P (1 : DirichletCharacter ℂ 1) t := by
  rw [series, primeSum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hu : IsUnit (p : ZMod 1) := by rw [Subsingleton.elim (p : ZMod 1) 1]; exact isUnit_one
  rw [one_mul, osc_add, osc_log_nat t (hP p hp), MulChar.one_apply hu, one_mul]

theorem prime_grid_identity (hP : ∀ p ∈ P, p ≠ 0) (m : ℕ) (a c : ℝ) :
    (∑ p ∈ P, ∑ q ∈ P, fejer m (a + Real.log p - (c + Real.log q))) =
      ∑ z ∈ grid m, primeWeight P z * (osc (time z) (a - c)).re := by
  have h := congrArg Complex.re (grid_series m P P (fun _ => 1) (fun _ => 1)
    (fun p => a + Real.log p) (fun q => c + Real.log q))
  simp only [Complex.re_sum, map_one, one_mul, ofReal_re] at h
  rw [← h]
  refine sum_congr rfl fun z _ => ?_
  rw [shifted_prime_series hP, shifted_prime_series hP, map_mul, mul_mul_mul_comm,
    ← osc_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero, primeWeight, mul_comm]

theorem prime_edge_majorant {x y : ℝ} (hQ : 0 < Q) (hY : 0 < Y) (hm : (m : ℝ) ≤ 2 * Y)
    (hx : Y / 10 ≤ x) (hy : Y / 10 ≤ y) (E : Finset (ℕ × ℕ))
    (hE : ∀ ⦃p q : ℕ⦄, (p,q) ∈ E → p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q ∧
      |(p : ℝ) * x - q * y| ≤ Q) :
    (E.card : ℝ) * (m : ℝ) ^ 2 ≤ 4 * ∑ z ∈ grid m, primeWeight (dyadicPrimes Q) z *
      (osc (time z) (Real.log x - Real.log y)).re := by
  have hp₀ : ∀ p ∈ dyadicPrimes Q, p ≠ 0 := fun p hp => (mem_dyadicPrimes.mp hp).2.2.ne_zero
  have hsub : E ⊆ dyadicPrimes Q ×ˢ dyadicPrimes Q := fun _ he =>
    mem_product.mpr ⟨(hE he).1, (hE he).2.1⟩
  rw [← prime_grid_identity hp₀, ← nsmul_eq_mul, ← sum_const]
  let F := fun pq : ℕ × ℕ =>
    fejer m (Real.log x + Real.log pq.1 - (Real.log y + Real.log pq.2))
  calc
    _ ≤ 4 * ∑ pq ∈ E, F pq := by
      rw [mul_sum]
      refine sum_le_sum fun pq hpq => ?_
      obtain ⟨hp, hq, hloc⟩ := hE hpq
      exact kernel_large_on_edge hQ hY (ε := 1) (by simpa using hm) hx hy
        (mem_dyadicPrimes.mp hp).1 (mem_dyadicPrimes.mp hq).1 (by simpa using hloc)
    _ ≤ 4 * ∑ pq ∈ dyadicPrimes Q ×ˢ dyadicPrimes Q, F pq :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => fejer_nonneg _ _)) (by norm_num)
    _ = _ := by rw [sum_product]

theorem prime_edge_split {x y : ℝ} (hQ : 0 < Q) (hY : 0 < Y) (hm : (m : ℝ) ≤ 2 * Y)
    (hx : Y / 10 ≤ x) (hy : Y / 10 ≤ y) (E : Finset (ℕ × ℕ))
    (hE : ∀ ⦃p q : ℕ⦄, (p,q) ∈ E → p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q ∧
      |(p : ℝ) * x - q * y| ≤ Q) :
    (E.card : ℝ) * (m : ℝ) ^ 2 ≤ 4 * ((∑ z ∈ grid m, residual (dyadicPrimes Q) z *
      (osc (time z) (Real.log x - Real.log y)).re) +
        18432 * ((dyadicPrimes Q).card : ℝ) ^ 2 * (131072 * (m : ℝ))) := by
  refine (prime_edge_majorant hQ hY hm hx hy E hE).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hbound : ∀ z, (osc (time z) (Real.log x - Real.log y)).re ≤ 1 :=
    fun z => (Complex.re_le_norm _).trans (norm_osc _ _).le
  refine (sum_le_sum (fun z _ => weight_split (dyadicPrimes Q) z (hbound z))).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (grid_tail m) (by positivity))

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.FrequencyGrid
/-!
# Detecting displacement and simultaneous phases on a finite grid

A short displacement interval contributes a Fejér kernel. An arbitrary
finite set of additional frequencies contributes a squared norm. The
coefficients of its exponential sum can depend on the marked vertices.
Expansion translates the earlier grid by every frequency difference.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι κ γ : Type*}

theorem osc_add_left (s t a : ℝ) : osc (s + t) a = osc s a * osc t a := by
  rw [osc, osc, osc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

def diffTime (u : γ → ℝ) (k l : γ) (z : ℕ × ℕ) : ℝ := time z + u k - u l

def diffWeight (v : γ → ι → ℂ) (k l : γ) (i : ι) : ℂ := v k i * conj (v l i)

def markPhase (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ)
    (w : γ → κ → ℂ) (k : γ) (r : ι × ℕ) (s : κ × ℕ) : ℂ :=
  (v k r.1 * osc (u k) (pairLog x r)) * conj (w k s.1 * osc (u k) (pairLog y s))

/-- Simultaneous detection of a displacement and several phase constraints. -/
def testKernel (m : ℕ) (L : Finset γ) (θ : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ)
    (r : ι × ℕ) (s : κ × ℕ) : ℝ :=
  fejer m (pairLog x r - pairLog y s - θ) *
    ‖∑ k ∈ L, markPhase x y u v w k r s‖ ^ 2

theorem testKernel_nonneg (m : ℕ) (L : Finset γ) (θ : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ)
    (r : ι × ℕ) (s : κ × ℕ) : 0 ≤ testKernel m L θ x y u v w r s :=
  mul_nonneg (fejer_nonneg _ _) (sq_nonneg _)

theorem testKernel_large {m : ℕ} {L : Finset γ} {θ : ℝ}
    {x : ι → ℝ} {y : κ → ℝ} {u : γ → ℝ} {v : γ → ι → ℂ} {w : γ → κ → ℂ}
    {r : ι × ℕ} {s : κ × ℕ} (hd : (m : ℝ) * |pairLog x r - pairLog y s - θ| ≤ 64)
    (hφ : ∀ k ∈ L, 1 / 2 ≤ (markPhase x y u v w k r s).re) :
    (m : ℝ) ^ 2 * (L.card : ℝ) ^ 2 ≤ 16 * testKernel m L θ x y u v w r s := by
  have hsum := sum_le_sum hφ
  rw [sum_const, nsmul_eq_mul, ← Complex.re_sum] at hsum
  have hn := hsum.trans (Complex.re_le_norm _)
  have hsq : (L.card : ℝ) ^ 2 ≤ 4 * ‖∑ k ∈ L, markPhase x y u v w k r s‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hn 2]
  refine (mul_le_mul (fejer_large hd) hsq (sq_nonneg _)
    (mul_nonneg (by norm_num) (fejer_nonneg _ _))).trans ?_
  unfold testKernel
  exact le_of_eq (by ring)

theorem phase_pair_identity (θ : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ)
    (r : ι × ℕ) (s : κ × ℕ) (k l : γ) (z : ℕ × ℕ) :
    osc (time z) (pairLog x r - pairLog y s - θ) *
      (markPhase x y u v w k r s * conj (markPhase x y u v w l r s)) =
      conj (osc (time z) θ) *
        ((diffWeight v k l r.1 * osc (diffTime u k l z) (pairLog x r)) *
        conj (diffWeight w k l s.1 * osc (diffTime u k l z) (pairLog y s))) := by
  simp only [markPhase, diffWeight, diffTime, osc_sub, osc_sub_left, osc_add_left,
    map_mul, starRingEnd_self_apply]
  ring

/-- Frequency index and grid index together. -/
def tests (L : Finset γ) (m : ℕ) := (L ×ˢ L) ×ˢ grid m

theorem testKernel_expand (m : ℕ) (L : Finset γ) (θ : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ)
    (r : ι × ℕ) (s : κ × ℕ) :
    (testKernel m L θ x y u v w r s : ℂ) =
      ∑ t ∈ tests L m, conj (osc (time t.2) θ) *
        ((diffWeight v t.1.1 t.1.2 r.1 * osc (diffTime u t.1.1 t.1.2 t.2) (pairLog x r)) *
        conj (diffWeight w t.1.1 t.1.2 s.1 * osc (diffTime u t.1.1 t.1.2 t.2) (pairLog y s))) := by
  rw [testKernel, ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    sum_mul, mul_sum, tests, sum_product, sum_product]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← grid_sum_osc, sum_mul]
  exact sum_congr rfl fun z _ => phase_pair_identity θ x y u v w r s k l z

theorem series_prime_product {P : Finset ℕ} (hP : ∀ p ∈ P, p ≠ 0)
    (S : Finset ι) (x : ι → ℝ) (v : ι → ℂ) (t : ℝ) :
    series (S ×ˢ P) (fun r => v r.1) (pairLog x) t =
      series S v (Real.log ∘ x) t * primeSum P (1 : DirichletCharacter ℂ 1) t := by
  rw [series, series, sum_product, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← shifted_prime_series hP]
  simp [series, pairLog, mul_sum]

theorem testKernel_sum_le {P : Finset ℕ} (hP : ∀ p ∈ P, p ≠ 0)
    (m : ℕ) (L : Finset γ) (θ : ℝ) (S : Finset ι) (T : Finset κ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ) :
    (∑ e ∈ (S ×ˢ P) ×ˢ (T ×ˢ P), testKernel m L θ x y u v w e.1 e.2) ≤
      ∑ k ∈ L, ∑ l ∈ L, ∑ z ∈ grid m,
        ‖series S (diffWeight v k l) (Real.log ∘ x) (diffTime u k l z)‖ *
        ‖series T (diffWeight w k l) (Real.log ∘ y) (diffTime u k l z)‖ *
        ‖primeSum P (1 : DirichletCharacter ℂ 1) (diffTime u k l z)‖ ^ 2 := by
  let F := fun t : (γ × γ) × (ℕ × ℕ) =>
    ‖series S (diffWeight v t.1.1 t.1.2) (Real.log ∘ x) (diffTime u t.1.1 t.1.2 t.2)‖ *
    ‖series T (diffWeight w t.1.1 t.1.2) (Real.log ∘ y) (diffTime u t.1.1 t.1.2 t.2)‖ *
    ‖primeSum P (1 : DirichletCharacter ℂ 1) (diffTime u t.1.1 t.1.2 t.2)‖ ^ 2
  refine le_trans ?_ (le_of_eq (show ∑ t ∈ tests L m, F t = _ by
    rw [tests, sum_product, sum_product]))
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
  simp_rw [testKernel_expand]
  rw [sum_comm]
  refine norm_sum_le_of_le _ fun t _ => ?_
  rw [← mul_sum, norm_mul, norm_conj, norm_osc, one_mul, sum_product]
  let τ := diffTime u t.1.1 t.1.2 t.2
  let A := fun r : ι × ℕ => diffWeight v t.1.1 t.1.2 r.1 * osc τ (pairLog x r)
  let B := fun s : κ × ℕ => diffWeight w t.1.1 t.1.2 s.1 * osc τ (pairLog y s)
  change ‖∑ r ∈ S ×ˢ P, ∑ s ∈ T ×ˢ P, A r * conj (B s)‖ ≤ F t
  simp_rw [← mul_sum, ← map_sum]
  rw [← sum_mul]
  change ‖series (S ×ˢ P) (fun r => diffWeight v t.1.1 t.1.2 r.1) (pairLog x) τ *
    conj (series (T ×ˢ P) (fun s => diffWeight w t.1.1 t.1.2 s.1) (pairLog y) τ)‖ ≤ F t
  rw [series_prime_product hP, series_prime_product hP, norm_mul, norm_conj, norm_mul, norm_mul]
  unfold F τ
  exact le_of_eq (by ring)

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.Mellin.Nodes
/-! # A finite Mellin grid with an exact partition of unity -/

noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace ArrayChowla.Mellin

open Real

def node (m j : ℕ) : ℝ := 256 * π * j / m

variable {m k l : ℕ}

private theorem node_eval (m k l j : ℕ) :
    osc (time (k,l)) (node m j) =
      (Complex.exp (2 * (π:ℂ) * Complex.I / m)^k /
       Complex.exp (2 * (π:ℂ) * Complex.I / m)^l)^j := by
  rw [osc, node, time, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_sub, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem node_sum (hk : k < m) (hl : l < m) :
    (∑ j ∈ range m, osc (time (k,l)) (node m j)) =
      if k = l then (m:ℂ) else 0 := by
  by_cases h : k = l
  · simp [time, h, osc]
  rw [ite_eq_right h]
  simp_rw [node_eval]
  let z := Complex.exp (2 * (π:ℂ) * Complex.I / m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m (by omega)
  have hne : z^k / z^l ≠ 1 :=
    fun he => h (hz.pow_inj hk hl ((div_eq_one_iff_eq
      (pow_ne_zero l (Complex.exp_ne_zero _))).mp he))
  have hp : (z^k/z^l)^m = 1 := by
    rw [div_pow, pow_right_comm z k m, pow_right_comm z l m, hz.pow_eq_one]
    simp
  exact (mul_eq_zero.mp ((geom_sum_mul (z^k/z^l) m).trans
    (by rw [hp, sub_self]))).resolve_right (sub_ne_zero.mpr hne)

theorem node_sum_dual (hk : k < m) (hl : l < m) :
    wave m (node m k - node m l) = if k = l then (m:ℂ) else 0 := by
  rw [← node_sum hk hl]
  refine sum_congr rfl fun j _ => ?_
  rw [osc, osc, node, node, node, time]
  congr 1
  push_cast
  ring

theorem node_kernel (hk : k < m) (hl : l < m) :
    fejer m (node m k - node m l) = if k = l then (m:ℝ)^2 else 0 := by
  rw [fejer, node_sum_dual hk hl]
  split <;> simp

theorem kernel_sum (m : ℕ) (x : ℝ) :
    (∑ j ∈ range m, fejer m (x - node m j)) = (m:ℝ)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← grid_sum_osc, osc_sub]
  rw [sum_comm, grid, sum_product]
  have he (k) (hk : k ∈ range m) :
      (∑ l ∈ range m, ∑ j ∈ range m, osc (time (k,l)) x *
        conj (osc (time (k,l)) (node m j))) = (m:ℂ) := by
    rw [sum_eq_single_of_mem k hk, ← mul_sum, ← map_sum,
      node_sum (mem_range.mp hk) (mem_range.mp hk)]
    · simp [time, osc]
    intro l hl hne
    rw [← mul_sum, ← map_sum, node_sum (mem_range.mp hk) (mem_range.mp hl)]
    simp [Ne.symm hne]
  rw [sum_congr rfl he, sum_const, card_range]
  simp [nsmul_eq_mul, sq]

theorem coeff_energy (m : ℕ) (w : ℕ → ℂ) (hw : ∀ j ∈ range m, ‖w j‖ ≤ 1) :
    ∑ z ∈ grid m, ‖series (range m) w (node m) (time z)‖ ^ 2 ≤ (m:ℝ)^3 := by
  refine (grid_norm_sq_le m hw (node m)).trans ?_
  have he (k) (hk : k ∈ range m) :
      (∑ l ∈ range m, fejer m (node m k - node m l)) = (m:ℝ)^2 := by
    rw [sum_eq_single_of_mem k hk, node_kernel (mem_range.mp hk) (mem_range.mp hk)]
    · simp
    intro l hl hne
    rw [node_kernel (mem_range.mp hk) (mem_range.mp hl), ite_eq_right hne.symm]
  rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

end ArrayChowla.Mellin
end

-- Chowla.Mellin.Tail
/-! # Tail of the finite Mellin kernel -/

noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace ArrayChowla.Mellin

open Real

variable {m j : ℕ} {x Q : ℝ}

private theorem lower_osc_wide (hx : |x| ≤ 128*π + 16) :
    |x| / 512 ≤ ‖osc (1 / 128) x - 1‖ := by
  rw [osc, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : |x * (1 / 128) / 2| = |x| / 256 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hp : 1 / 2 ≤ 2 / π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  let a := x * (1 / 128) / 2
  have ha : |a| = |x| / 256 := hs
  by_cases h : |a| ≤ π/2
  · have hsin := Real.mul_abs_le_abs_sin h
    change _ ≤ 2 * |Real.sin a|
    linarith only [ha, hsin, mul_le_mul_of_nonneg_right hp (abs_nonneg a), abs_nonneg x]
  have hu : |π - (|a|)| ≤ π/2 := by
    rw [abs_le]
    constructor <;> linarith [Real.pi_gt_three]
  have hsin := Real.mul_abs_le_abs_sin hu
  rw [Real.sin_pi_sub] at hsin
  have hsa : |Real.sin (|a|)| = |Real.sin a| := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, Real.sin_neg, abs_neg]
  rw [hsa] at hsin
  change _ ≤ 2 * |Real.sin a|
  linarith only [ha, hsin, hx, Real.pi_gt_three, le_abs_self (π - |a|),
    mul_le_mul_of_nonneg_right hp (abs_nonneg (π - |a|))]

theorem wave_decay_wide (m : ℕ) (hx : |x| ≤ 128*π + 16) :
    ‖wave m x‖ * |x| ≤ 1024 := by
  have hmul : ‖wave m x‖ * ‖osc (1 / 128) x - 1‖ ≤ 2 := by
    rw [← norm_mul, wave_geom, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_osc, one_pow, norm_one]
    norm_num
  linarith only [mul_le_mul_of_nonneg_left (lower_osc_wide hx) (norm_nonneg (wave m x)), hmul]

theorem node_bounds (hj : j < m) : 0 ≤ node m j ∧ node m j ≤ 256*π := by
  have hm : 0 < m := by omega
  unfold node
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) (by positivity))⟩

theorem scaled_bound (m : ℕ) (hQ : 1 ≤ Q) :
    LocalBound (range m) (fun i => (i:ℝ)/Q) (2*Q) := by
  intro a
  have hq : 0 < Q := by linarith
  let U := (range m).filter (fun i : ℕ => a ≤ (i:ℝ)/Q ∧ (i:ℝ)/Q ≤ a+1)
  have hsub : U ⊆ Icc ⌈a*Q⌉₊ (⌈a*Q⌉₊ + ⌊Q⌋₊) := by
    intro i hi
    obtain ⟨_, hl, hu⟩ := mem_filter.mp hi
    have hle := Nat.ceil_le.mpr ((le_div_iff₀ hq).mp hl)
    refine mem_Icc.mpr ⟨hle, Nat.sub_le_iff_le_add'.mp ?_⟩
    apply Nat.le_floor
    rw [Nat.cast_sub hle]
    linarith [(div_le_iff₀ hq).mp hu, Nat.le_ceil (a*Q)]
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hi : U.card ≤ ⌊Q⌋₊ + 1 := by omega
  refine (Nat.cast_le.mpr hi).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le hq.le]

private theorem far_node (hQ : 1 ≤ Q) (hx : |x - 128*π| ≤ 16) (hj : j < m)
    (h : Q ≤ (m:ℝ) * |x - node m j|) :
    fejer m (x - node m j) ≤ (2048 * m / Q)^2 *
      tailWeight (m * x / (256*π*Q) - j/Q) := by
  have hm : 0 < m := by omega
  have hq : 0 < Q := by linarith
  have hb := node_bounds hj
  have hd : |x - node m j| ≤ 128*π + 16 := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  have he : |(m:ℝ) * x / (256*π*Q) - j/Q| =
      m * |x - node m j| / (256*π*Q) := by
    rw [show (m:ℝ)*x / (256*π*Q) - j/Q = m*(x-node m j)/(256*π*Q) by
      unfold node; field_simp, abs_div, abs_mul, abs_of_pos (by positivity :
        (0:ℝ) < 256*π*Q), abs_of_pos (by positivity : (0:ℝ) < m)]
  rw [fejer, tailWeight, he, ← mul_div_assoc, mul_one,
    le_div_iff₀ (by positivity), ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  let w := ‖wave m (x - node m j)‖
  have hw : 0 ≤ w := norm_nonneg _
  have hd' : (m:ℝ) * |x - node m j| / (256*π*Q) ≤
      (m:ℝ) * |x - node m j| / Q :=
    div_le_div_of_nonneg_left (by positivity) hq
      (by nlinarith [Real.pi_gt_three])
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hd' 1) hw).trans ?_
  rw [mul_add, mul_one, ← mul_div_assoc, le_div_iff₀ hq, add_mul, div_mul_cancel₀ _ hq.ne']
  linarith only [mul_le_mul_of_nonneg_left h hw,
    mul_le_mul_of_nonneg_left (wave_decay_wide m hd) (Nat.cast_nonneg (α := ℝ) m)]

theorem far_mass (hQ : 1 ≤ Q) (hx : |x - 128*π| ≤ 16) (m : ℕ) :
    (∑ j ∈ (range m).filter (fun j => Q ≤ (m:ℝ) * |x - node m j|),
       fejer m (x - node m j)) ≤ 33554432 * (m:ℝ)^2 / Q := by
  let a : ℝ := m * x / (256*π*Q)
  have hq : 0 < Q := by linarith
  calc
    _ ≤ ∑ j ∈ (range m).filter (fun j => Q ≤ (m:ℝ) * |x - node m j|),
        (2048 * m / Q)^2 * tailWeight (a - j/Q) := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hj, h⟩ := mem_filter.mp hj
          exact far_node hQ hx (mem_range.mp hj) h
    _ ≤ ∑ j ∈ range m, (2048 * m / Q)^2 * tailWeight (a - j/Q) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
        intro i _ _; unfold tailWeight; positivity)
    _ ≤ (2048 * m / Q)^2 * (4 * (2*Q)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((scaled_bound m hQ).sum_tail a) (by positivity)
    _ = _ := by field_simp; ring

end ArrayChowla.Mellin
end

-- Chowla.Mellin.Smoothing
/-! # Mellin smoothing and exact finite adjoint -/

noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace ArrayChowla.Mellin

open Real

/-- Interpolation in logarithmic coordinates. -/
def smooth (m : ℕ) (v : ℕ → ℂ) (x : ℝ) : ℂ :=
  (∑ j ∈ range m, v j * (fejer m (x - node m j) : ℂ)) / (m:ℂ)^2

variable {m : ℕ} {v : ℕ → ℂ} {x Q : ℝ}

theorem smooth_norm (m : ℕ) (hv : ∀ j ∈ range m, ‖v j‖ ≤ 1) (x : ℝ) :
    ‖smooth m v x‖ ≤ 1 := by
  by_cases hm : m = 0
  · simp [hm, smooth]
  rw [smooth, norm_div, norm_pow, Complex.norm_natCast,
    div_le_iff₀ (by positivity), one_mul, ← kernel_sum m x]
  refine norm_sum_le_of_le _ fun j hj => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejer_nonneg _ _)]
  exact mul_le_of_le_one_left (fejer_nonneg _ _) (hv j hj)

theorem smooth_close (hm : 0 < m) (hQ : 1 ≤ Q) (hx : |x - 128*π| ≤ 16)
    (hv : ∀ j ∈ range m, ‖v j‖ ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1)
    (he : ∀ j ∈ range m, (m:ℝ) * |x - node m j| < Q → v j = b) :
    ‖b - smooth m v x‖ ≤ 67108864 / Q := by
  have hq : 0 < Q := by linarith
  let F := fun j => (b - v j) * (fejer m (x - node m j) : ℂ)
  have heq : b - smooth m v x = (∑ j ∈ range m, F j) / (m:ℂ)^2 := by
    dsimp only [F]
    simp_rw [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, ← Complex.ofReal_sum, kernel_sum,
      Complex.ofReal_pow, Complex.ofReal_natCast, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne'))]
    rfl
  let R := (range m).filter (fun j => Q ≤ (m:ℝ) * |x - node m j|)
  have hr : (∑ j ∈ R, F j) = ∑ j ∈ range m, F j := by
    refine sum_subset (filter_subset _ _) fun j hj h' => ?_
    have hl : (m:ℝ) * |x - node m j| < Q := lt_of_not_ge fun h =>
      h' (mem_filter.mpr ⟨hj, h⟩)
    simp [F, he j hj hl]
  rw [heq, ← hr, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ j ∈ R, 2 * fejer m (x - node m j) := by
      refine norm_sum_le_of_le _ fun j hj => ?_
      dsimp only [F]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (fejer_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans <| by linarith [hv j (mem_filter.mp hj).1])
        (fejer_nonneg _ _)
    _ ≤ 2 * (33554432 * (m:ℝ)^2 / Q) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (far_mass hQ hx m) (by norm_num)
    _ = _ := by ring

variable {ι : Type*}

theorem norm_sum_product_sq_le (S : Finset ι) (a b : ι → ℂ) :
    ‖∑ n ∈ S, a n * b n‖^2 ≤
      (∑ n ∈ S, ‖a n‖^2) * (∑ n ∈ S, ‖b n‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun n => a n * b n)) 2).trans ?_
  simp_rw [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq S (fun i => ‖a i‖) (fun i => ‖b i‖)

/-- The discrete interpolation identity only uses the first `m` harmonics. -/
theorem adjoint (m : ℕ) (S : Finset ι) (a : ι → ℂ) (f : ι → ℝ) (v : ℕ → ℂ) :
    (∑ n ∈ S, a n * smooth m v (f n)) =
      (∑ z ∈ grid m, series S a f (time z) *
        conj (series (range m) (fun j => conj (v j)) (node m) (time z))) / (m:ℂ)^2 := by
  rw [grid_series, sum_div]
  refine sum_congr rfl fun n _ => ?_
  simp only [smooth, ← mul_div_assoc, mul_sum, mul_assoc, starRingEnd_self_apply]

theorem adjoint_bound (hm : 0 < m) (S : Finset ι) (a : ι → ℂ) (f : ι → ℝ)
    (hv : ∀ j ∈ range m, ‖v j‖ ≤ 1) {E : ℝ} (hE : 0 ≤ E)
    (h : ∑ z ∈ grid m, ‖series S a f (time z)‖^2 ≤ m*E^2) :
    ‖∑ n ∈ S, a n * smooth m v (f n)‖ ≤ E := by
  rw [adjoint, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  have hc := coeff_energy m (fun j => conj (v j)) (by
    intro j hj; rw [Complex.norm_conj]; exact hv j hj)
  apply le_of_sq_le_sq _ (by positivity)
  refine (norm_sum_product_sq_le (grid m) (fun z => series S a f (time z))
    (fun z => conj (series (range m) (fun j => conj (v j)) (node m) (time z)))).trans ?_
  simp_rw [Complex.norm_conj]
  refine (mul_le_mul h hc (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end ArrayChowla.Mellin
end

-- Chowla.Tuning.Isolate
/-! # Extracting one Fourier coefficient on a bounded interval

Half-period translation followed by averaging kills one nonzero frequency
at a time. The resulting interval is uniform in all the coefficients.
-/
noncomputable section
open Finset Filter
open scoped ComplexConjugate
namespace ArrayChowla.Tuning
open PrimeTwist.Spectrum

lemma osc_add_time (x y a : ℝ) : osc (x+y) a = osc x a * osc y a := by
  rw [osc,osc,osc,← Complex.exp_add]
  push_cast
  ring_nf

lemma osc_half {a : ℝ} (ha : a ≠ 0) : osc (Real.pi/a) a = -1 := by
  rw [osc,mul_div_cancel₀ Real.pi ha,mul_comm,Complex.exp_pi_mul_I]

variable {ι : Type*}

/-- The constant term is controlled on a bounded interval. -/
theorem isolate (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, w i ≠ 0) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (c : ι → ℂ) (z : ℂ) (M : ℝ),
      (∀ t : ℝ, |t| ≤ T → ‖z + ∑ i ∈ s, c i * osc t (w i)‖ ≤ M) → ‖z‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,le_rfl,fun _ _ _ h => by simpa using h 0 (by simp)⟩
  | @insert j s hj ih =>
    obtain ⟨T,hT,h⟩ := ih (fun i hi => hw i (mem_insert_of_mem hi))
    let a := Real.pi / w j
    have ha : osc a (w j) = -1 := osc_half (hw j (mem_insert_self ..))
    refine ⟨T+|a|,by positivity,fun c z M hb => ?_⟩
    let f := fun t => z + ∑ i ∈ insert j s, c i * osc t (w i)
    apply h (fun i => c i * ((1 + osc a (w i))/2)) z M
    intro t ht
    have e : z + ∑ i ∈ s, c i * ((1 + osc a (w i))/2) * osc t (w i) =
        (f t + f (t+a))/2 := by
      simp only [f, sum_insert hj,osc_add_time,ha]
      rw [show (∑ i ∈ s, c i * ((1 + osc a (w i))/2) * osc t (w i)) =
          ((∑ i ∈ s, c i * osc t (w i)) +
          ∑ i ∈ s, c i * (osc t (w i) * osc a (w i)))/2 by
        rw [← sum_add_distrib,sum_div]
        exact sum_congr rfl fun _ _ => by ring]
      ring
    rw [e,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_add_le _ _).trans ((add_le_add (hb t (by linarith [abs_nonneg a]))
      (hb (t+a) ((abs_add_le ..).trans (by linarith)))).trans_eq (by ring))

theorem coefficient (s : Finset ι) (w : ι → ℝ) (hw : Function.Injective w) :
    ∀ᶠ T : ℝ in atTop, ∀ i ∈ s, ∀ (c : ι → ℂ) (M : ℝ),
      (∀ t : ℝ, |t| ≤ T → ‖∑ j ∈ s, c j * osc t (w j)‖ ≤ M) → ‖c i‖ ≤ M := by
  classical
  refine s.eventually_all.mpr fun i hi => ?_
  obtain ⟨T,_,h⟩ := isolate (s.erase i) (fun j => w j - w i)
    fun j hj => sub_ne_zero.mpr (hw.ne (mem_erase.mp hj).1)
  filter_upwards [eventually_ge_atTop T] with B hb c M hm
  apply h c _ M
  intro t ht
  have e : c i + ∑ j ∈ s.erase i, c j * osc t (w j - w i) =
      (∑ j ∈ s, c j * osc t (w j)) * conj (osc t (w i)) := by
    rw [sum_mul,← add_sum_erase _ _ hi]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_osc]
      simp
    exact sum_congr rfl fun j _ => by rw [osc_sub, mul_assoc]
  rw [e,norm_mul,Complex.norm_conj,norm_osc,mul_one]
  exact hm t (ht.trans hb)

end ArrayChowla.Tuning
end

-- Chowla.Tuning.Spectrum
/-! # The spectrum of a product over a finite set of primes -/
noncomputable section
open Finset Real
namespace ArrayChowla.Tuning
open PrimeTwist.Spectrum

variable {P : Finset ℕ}

/-- Multi-indices are encoded by integers using unique factorization. -/
def integer (v : ↥P → ℕ) := ∏ p : P, p.val ^ v p

lemma integer_pos (hp : ∀ p ∈ P, Nat.Prime p) (v : ↥P → ℕ) :
    0 < integer v :=
  prod_pos fun p _ => pow_pos (hp _ p.property).pos _

lemma integer_read (hp : ∀ p ∈ P, Nat.Prime p) (v : ↥P → ℕ) (q : P) :
    (integer v).factorization q = v q := by
  unfold integer
  rw [Nat.factorization_prod_apply (fun p _ => pow_ne_zero _ (hp _ p.property).ne_zero),
    sum_eq_single_of_mem q (mem_univ q)]
  · simp [(hp _ q.property).factorization_pow]
  intro p _ hn
  rw [(hp _ p.property).factorization_pow,Finsupp.single_eq_of_ne]
  exact fun he => hn (Subtype.ext he.symm)

def frequency (v : ↥P → ℕ) := Real.log (integer v)

theorem frequency_inj (hp : ∀ p ∈ P, Nat.Prime p) :
    Function.Injective (frequency (P := P)) := by
  intro v w h
  have hv : 0 < (integer v:ℝ) := by exact_mod_cast integer_pos hp v
  have hw : 0 < (integer w:ℝ) := by exact_mod_cast integer_pos hp w
  have e : integer v = integer w := by
    exact_mod_cast Real.log_injOn_pos hv hw h
  funext q
  rw [← integer_read hp v q, e, integer_read hp]

lemma frequency_eq (hp : ∀ p ∈ P, Nat.Prime p) (v : ↥P → ℕ) :
    frequency v = ∑ p : P, (v p:ℝ) * Real.log p.val := by
  rw [frequency,integer,Nat.cast_prod, Real.log_prod
    (fun p _ => Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp _ p.property).ne_zero))]
  simp_rw [Nat.cast_pow, Real.log_pow]

lemma osc_pow (t x : ℝ) (n : ℕ) : osc t ((n:ℝ)*x) = osc t x ^ n := by
  induction n with
  | zero => simp [osc]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,osc_add,ih,pow_succ]

lemma osc_sum {ι : Type*} (s : Finset ι) (t : ℝ) (f : ι → ℝ) :
    osc t (∑ i ∈ s, f i) = ∏ i ∈ s, osc t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [osc]
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, osc_add, ih]

def indices (P : Finset ℕ) (k : ℕ) : Finset (↥P → ℕ) :=
  Fintype.piFinset fun _ => range (k+1)

lemma indices_card (P : Finset ℕ) (k : ℕ) : (indices P k).card = (k+1)^P.card := by
  simp [indices,Fintype.card_piFinset]

def coeff (z : ℕ → ℂ) (k : ℕ) (v : ↥P → ℕ) : ℂ :=
  ∏ p : P, z p ^ (k-v p) * (k.choose (v p):ℂ)

def amplitude (P : Finset ℕ) (z : ℕ → ℂ) (k : ℕ) (t : ℝ) :=
  ∏ p : P, (osc t (Real.log p.val) + z p)^k

theorem expand (hp : ∀ p ∈ P, Nat.Prime p) (z : ℕ → ℂ) (k : ℕ) (t : ℝ) :
    amplitude P z k t = ∑ v ∈ indices P k, coeff z k v * osc t (frequency v) := by
  simp only [amplitude,add_pow,prod_univ_sum,indices]
  apply sum_congr rfl
  intro v _
  rw [frequency_eq hp, osc_sum, coeff,← prod_mul_distrib]
  exact prod_congr rfl fun p _ => by rw [osc_pow]; ring

lemma coeff_mass (hp : ∀ p ∈ P, Nat.Prime p) (z : ℕ → ℂ) (hz : ∀ p ∈ P, ‖z p‖ = 1)
    (k : ℕ) : ((2:ℝ)^k)^P.card ≤ ∑ v ∈ indices P k, ‖coeff z k v‖ := by
  have h := norm_sum_le (indices P k) (fun v => coeff (fun _ => 1) k v * osc 0 (frequency v))
  rw [← expand hp (fun _ => 1)] at h
  have he : ‖amplitude P (fun _ => 1) k 0‖ = ((2:ℝ)^k)^P.card := by
    simp [amplitude,osc,one_add_one_eq_two]
  rw [he] at h
  refine h.trans_eq (sum_congr rfl fun v _ => ?_)
  rw [norm_mul,norm_osc,mul_one,coeff,coeff,norm_prod,norm_prod]
  exact prod_congr rfl fun p _ => by simp only [norm_mul,norm_pow,hz _ p.property,norm_one]

end ArrayChowla.Tuning
end

-- Chowla.Tuning.Uniform
/-! # Uniform simultaneous approximation on finitely many primes

The time bound can be extremely large. It is independent of the target
phases, which is essential when the row changes at every cutoff.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace ArrayChowla.Tuning
open PrimeTwist.Spectrum

private lemma choose_power (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ k : ℕ, ((k:ℝ)+1)^d * r^k < 1 := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one d hr hr').const_mul ((2:ℝ)^d)
  rw [mul_zero] at h
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 1).and (h.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨k,lt_of_le_of_lt ?_ hk'⟩
  have hx : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity)

private lemma miss {x y : ℂ} {δ : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) (h : δ ≤ ‖x-y‖) : ‖x+y‖ ≤ (1-δ^2/8)*2 := by
  have e := parallelogram_law_with_norm ℂ x y
  rw [hx,hy] at e
  have ht : 0 ≤ 1-δ^2/8 := by nlinarith
  have he : ‖x+y‖^2 ≤ ((1-δ^2/8)*2)^2 := by
    nlinarith only [e,pow_le_pow_left₀ hd.le h 2,sq_nonneg (δ^2)]
  nlinarith only [he,ht,norm_nonneg (x+y)]

private lemma small_amplitude {P : Finset ℕ} {z : ℕ → ℂ} {δ : ℝ}
    (hz : ∀ p ∈ P, ‖z p‖ = 1) (hd : 0 < δ) (hd' : δ ≤ 1) (k : ℕ) (t : ℝ)
    (h : ∃ p ∈ P, δ ≤ ‖osc t (Real.log p) - z p‖) :
    ‖amplitude P z k t‖ ≤ (1-δ^2/8)^k * ((2:ℝ)^k)^P.card := by
  obtain ⟨p,hp,he⟩ := h
  let q : P := ⟨p,hp⟩
  have hr : 0 ≤ 1-δ^2/8 := by nlinarith
  rw [amplitude,norm_prod, ← mul_prod_erase _ _ (mem_univ q)]
  have hb : ((2:ℝ)^k)^P.card = ∏ _ : P, (2:ℝ)^k := by simp
  rw [hb, ← mul_prod_erase _ (fun _ => (2:ℝ)^k) (mem_univ q), ← mul_assoc]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (miss (norm_osc ..) (hz _ hp) hd hd' he) k
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (by positivity) ((norm_add_le ..).trans (by rw [norm_osc,hz _ i.property]; norm_num)) _

/-- Kronecker approximation at logarithms of primes with a common height
threshold for *all* assignments of unit complex values. -/
theorem uniform {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ z : ℕ → ℂ, (∀ p ∈ P, ‖z p‖ = 1) →
      ∃ t : ℝ, |t| ≤ T ∧ ∀ p ∈ P, ‖osc t (Real.log p) - z p‖ < δ := by
  let r := 1-δ^2/8
  have hr : 0 ≤ r := by dsimp [r]; nlinarith
  have hr' : r < 1 := by dsimp [r]; nlinarith
  obtain ⟨k,hk⟩ := choose_power P.card hr hr'
  obtain ⟨T,hT,h⟩ := ((eventually_ge_atTop 0).and
    (coefficient (indices P k) frequency (frequency_inj hp))).exists
  refine ⟨T,hT,fun z hz => ?_⟩
  by_contra! hw
  let B := ((2:ℝ)^k)^P.card
  have hb (t : ℝ) (ht : |t| ≤ T) :
      ‖∑ v ∈ indices P k, coeff z k v * osc t (frequency v)‖ ≤ r^k * B := by
    rw [← expand hp]
    exact small_amplitude hz hd hd' k t (hw t ht)
  have hh : B ≤ ∑ _ ∈ indices P k, r^k * B :=
    (coeff_mass hp z hz k).trans (sum_le_sum fun i hi => h i hi (coeff z k) _ hb)
  rw [sum_const,indices_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,← mul_assoc] at hh
  exact (not_lt_of_ge hh) (mul_lt_of_lt_one_left (by dsimp [B]; positivity) hk)

end ArrayChowla.Tuning
end

-- Chowla.Tuning.Correction
/-! # Exact phase correction on a finite prime set

The aggregate error is controlled using the valuations of a factorial.
No upper bound on any individual valuation is needed.
-/
noncomputable section
open Finset
namespace ArrayChowla.Tuning
open PrimeTwist.Spectrum

def base (t : ℝ) (n : ℕ) : ℂ := osc t (Real.log n)

@[simp] theorem norm_base (t : ℝ) (n : ℕ) : ‖base t n‖ = 1 := norm_osc ..

def correction (P : Finset ℕ) (r : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∏ p ∈ P, (r p)^n.factorization p

def tuned (P : Finset ℕ) (z : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  base t n * correction P (fun p => z p / base t p) n

variable {P : Finset ℕ} {r z : ℕ → ℂ} {p n : ℕ} {t δ : ℝ}

theorem correction_unit (hr : ∀ p ∈ P, ‖r p‖ = 1) (n : ℕ) :
    ‖correction P r n‖ = 1 := by
  rw [correction,norm_prod]
  exact prod_eq_one fun i hi => by rw [norm_pow,hr i hi,one_pow]

theorem tuned_unit (hz : ∀ p ∈ P, ‖z p‖ = 1) (t : ℝ) (n : ℕ) :
    ‖tuned P z t n‖ = 1 := by
  rw [tuned,norm_mul,norm_base,one_mul]
  exact correction_unit (fun p hp => by simp [hz p hp]) n

theorem correction_prime (hp : p.Prime) (h : p ∈ P) (hn : 0 < n) (r : ℕ → ℂ) :
    correction P r (p*n) = r p * correction P r n := by
  simp only [correction, Nat.factorization_mul hp.ne_zero hn.ne',Finsupp.add_apply,pow_add,
    prod_mul_distrib]
  congr 1
  rw [prod_eq_single_of_mem p h]
  · simp [hp.factorization_self]
  intro q _ hnq
  rw [hp.factorization,Finsupp.single_eq_of_ne hnq,pow_zero]

theorem tuned_prime (hp : p.Prime) (h : p ∈ P) (hn : 0 < n) (z : ℕ → ℂ) (t : ℝ) :
    tuned P z t (p*n) = z p * tuned P z t n := by
  have he : base t (p*n) = base t p * base t n := by
    rw [base, Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero)
      (Nat.cast_ne_zero.mpr hn.ne'),osc_add]
    rfl
  have h₀ : base t p ≠ 0 := norm_ne_zero_iff.mp (by simp)
  rw [tuned,he,correction_prime hp h hn,tuned]
  field_simp

lemma mul_unit_diff {x y : ℂ} (hx : ‖x‖ = 1) :
    ‖x*y-1‖ ≤ ‖x-1‖ + ‖y-1‖ := by
  have h := dist_triangle (x*y) x 1
  simp only [dist_eq_norm] at h
  refine h.trans ?_
  rw [show x*y-x = x*(y-1) by ring, norm_mul,hx,one_mul,add_comm]

lemma pow_unit_diff {x : ℂ} (hx : ‖x‖ = 1) (n : ℕ) :
    ‖x^n-1‖ ≤ n*‖x-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (mul_unit_diff hx).trans (add_le_add le_rfl ih)

lemma correction_diff (hr : ∀ p ∈ P, ‖r p‖ = 1) (he : ∀ p ∈ P, ‖r p - 1‖ ≤ δ)
    (n : ℕ) : ‖correction P r n - 1‖ ≤ ∑ p ∈ P, (n.factorization p:ℝ)*δ := by
  induction P using Finset.induction_on with
  | empty => simp [correction]
  | @insert p P hp ih =>
    have hu := hr p (mem_insert_self ..)
    rw [sum_insert hp,correction,prod_insert hp]
    apply (mul_unit_diff (by rw [norm_pow,hu,one_pow])).trans
    exact add_le_add ((pow_unit_diff hu _).trans
      (mul_le_mul_of_nonneg_left (he _ (mem_insert_self ..)) (Nat.cast_nonneg _)))
      (ih (fun _ h => hr _ (mem_insert_of_mem h)) (fun _ h => he _ (mem_insert_of_mem h)))

theorem total_valuation (hp : p.Prime) (M : ℕ) :
    ∑ n ∈ Ioc 0 M, (n.factorization p:ℝ) ≤ M := by
  have hs : Ioc 0 M = Ico 1 (M+1) := by ext; simp; omega
  have h := (Nat.factorization_factorial_le_div_pred hp M).trans (Nat.div_le_self ..)
  rw [← Finset.prod_Ico_id_eq_factorial,
    Nat.factorization_prod_apply (fun n hn => Nat.ne_of_gt (mem_Ico.mp hn).1)] at h
  rw [hs]
  exact_mod_cast h

theorem tuned_total (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, ‖z p‖ = 1)
    (hd : 0 ≤ δ) (he : ∀ p ∈ P, ‖base t p - z p‖ ≤ δ) (M : ℕ) :
    ∑ n ∈ Ioc 0 M, ‖tuned P z t n - base t n‖ ≤ P.card * ((M:ℝ)*δ) := by
  let r := fun p => z p / base t p
  have hr (p) (h : p ∈ P) : ‖r p‖ = 1 := by simp [r,hz p h]
  have hv (p) (h : p ∈ P) : ‖r p - 1‖ ≤ δ := by
    have hn : base t p ≠ 0 := norm_ne_zero_iff.mp (by simp)
    rw [show r p = _ from rfl,div_sub_one hn,norm_div,norm_base,div_one,norm_sub_rev]
    exact he p h
  refine (sum_le_sum (s := Ioc 0 M) (g := fun n => ∑ p ∈ P, (n.factorization p:ℝ)*δ)
    (fun n _ => ?_)).trans ?_
  · change ‖base t n * correction P r n - base t n‖ ≤ _
    rw [show base t n * correction P r n - base t n = base t n * (correction P r n-1) by ring,
      norm_mul,norm_base,one_mul]
    exact correction_diff hr hv n
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => (M:ℝ)*δ) fun p hh => ?_).trans_eq (by simp)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (total_valuation (hp p hh) M) hd

end ArrayChowla.Tuning
end

-- Chowla.Tuning.Variation
/-! # Mean variation of a corrected character -/
noncomputable section
open Finset Filter
namespace ArrayChowla.Tuning
open PrimeTwist.Spectrum

lemma shift_majorant (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    {M L a : ℕ} (h : M+a ≤ L) :
    ∑ n ∈ Ioc 0 M, g (n+a) ≤ ∑ n ∈ Ioc 0 L, g n := by
  rw [← sum_image (f := g)
    (show Set.InjOn (fun n => n+a) (↑(Ioc 0 M)) from fun _ _ _ _ e => Nat.add_right_cancel e)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hg i)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  simp only [mem_Ioc] at hj ⊢
  omega

lemma norm_telescope (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

lemma base_step (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖base t (n+1) - base t n‖ ≤
      |t| * (Real.log (n+1 : ℕ) - Real.log n) := by
  let x := Real.log (n+1 : ℕ) - Real.log n
  have hx : 0 ≤ x := sub_nonneg.mpr (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (Nat.le_succ n)))
  have e : base t (n+1) - base t n = (osc t x - 1)*base t n := by
    rw [sub_mul,one_mul,base,base,← osc_add]
    simp [x]
  rw [e,norm_mul,norm_base,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hx,mul_comm]

lemma base_variation (t : ℝ) (M : ℕ) :
    ∑ n ∈ Ioc 0 M, ‖base t (n+1)-base t n‖ ≤ |t| * Real.log (M+1:ℕ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le M)]
    exact (add_le_add ih (base_step t (Nat.succ_pos M))).trans_eq (by rw [← mul_add,add_sub_cancel])

def variation (w : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 M, ‖w (n+1) - w n‖

theorem tuned_variation {P : Finset ℕ} {z : ℕ → ℂ} {δ t : ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, ‖z p‖ = 1)
    (hd : 0 ≤ δ) (he : ∀ p ∈ P, ‖base t p - z p‖ ≤ δ) (M : ℕ) :
    variation (tuned P z t) M ≤ 2 * (P.card * (((M:ℝ)+1)*δ)) +
        |t| * Real.log (M+1:ℕ) := by
  let f := tuned P z t
  let g := fun n => ‖f n - base t n‖
  have hT := tuned_total hp hz hd he (M+1)
  rw [Nat.cast_add,Nat.cast_one] at hT
  have h₁ : (∑ n ∈ Ioc 0 M, g (n+1)) ≤ P.card * (((M:ℝ)+1)*δ) :=
    (shift_majorant g (fun _ => norm_nonneg _) le_rfl).trans hT
  have h₂ : (∑ n ∈ Ioc 0 M, g n) ≤ P.card * (((M:ℝ)+1)*δ) :=
    (shift_majorant g (fun _ => norm_nonneg _) (a := 0) (Nat.le_succ M)).trans hT
  have h (n) : ‖f (n+1) - f n‖ ≤ g (n+1) + (‖base t (n+1)-base t n‖ + g n) := by
    refine (norm_telescope _ (base t (n+1)) _).trans (add_le_add le_rfl ?_)
    exact (norm_telescope _ (base t n) _).trans_eq (by rw [norm_sub_rev (base t n) (f n)])
  refine (sum_le_sum (s := Ioc 0 M) fun n _ => h n).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [h₁,h₂,base_variation t M]

lemma variation_shift (w : ℕ → ℂ) {M L a : ℕ} (h : M+a ≤ L) :
    ∑ n ∈ Ioc 0 M, ‖w (n+a) - w n‖ ≤ a * variation w L := by
  induction a with
  | zero => simp
  | succ a ih =>
    refine (sum_le_sum (s := Ioc 0 M) fun n _ =>
      norm_telescope (w (n+(a+1))) (w (n+a)) (w n)).trans ?_
    rw [sum_add_distrib,Nat.cast_succ,add_mul,one_mul,add_comm ((a:ℝ)*_)]
    refine add_le_add ?_ (ih (by omega))
    simp only [← Nat.add_assoc]
    exact shift_majorant (fun m => ‖w (m+1)-w m‖) (fun _ => norm_nonneg _)
      (a := a) (by omega)

end ArrayChowla.Tuning
end
