import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C001ErdosGRH

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.PrimeTwist.PartialSummation
/-!
# Partial summation at a sharp cutoff

The total variation of a nonnegative nonincreasing weight telescopes.
This lets us remove the factor `log p` from all dyadic prime sums.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist
open Finset

theorem norm_sum_Icc_antitone (c : ℕ → ℂ) (f : ℕ → ℝ) {a b : ℕ} {B : ℝ}
    (hab : a ≤ b) (hf : 0 ≤ f b) (hmono : ∀ n, a ≤ n → n < b → f (n + 1) ≤ f n)
    (hS : ∀ n, a ≤ n → n ≤ b → ‖∑ k ∈ Icc a n, c k‖ ≤ B) :
    ‖∑ k ∈ Icc a b, (f k : ℂ) * c k‖ ≤ f a * B := by
  have herr : ∀ n, a ≤ n → n ≤ b →
      ‖(∑ k ∈ Icc a n, (f k : ℂ) * c k) - (f n : ℂ) * ∑ k ∈ Icc a n, c k‖ ≤
        (f a - f n) * B := by
    intro n han
    induction n, han using Nat.le_induction with
    | base => simp
    | succ n han ih =>
      intro hnb
      have hdiff : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hmono n han hnb)
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
      calc
        _ = ‖((∑ k ∈ Icc a n, (f k : ℂ) * c k) - (f n : ℂ) * ∑ k ∈ Icc a n, c k) +
              ((f n - f (n + 1) : ℝ) : ℂ) * ∑ k ∈ Icc a n, c k‖ := by
              rw [ofReal_sub]
              congr 1
              ring
        _ ≤ (f a - f n) * B + (f n - f (n + 1)) * B := by
              refine (norm_add_le _ _).trans (add_le_add (ih (by omega)) ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff]
              exact mul_le_mul_of_nonneg_left (hS n han (by omega)) hdiff
        _ = _ := by ring
  calc
    _ ≤ (f a - f b) * B + f b * B := by
        refine (norm_le_norm_sub_add _ _).trans (add_le_add (herr b hab le_rfl) ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hf]
        exact mul_le_mul_of_nonneg_left (hS b hab le_rfl) hf
    _ = _ := by ring

/-- Remove logarithmic weights on any interval with left endpoint at least two. -/
theorem norm_prime_sum_of_log (c : ℕ → ℂ) {a b : ℕ} {B : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hS : ∀ n, a ≤ n → n ≤ b →
      ‖∑ k ∈ Icc a n with k.Prime, c k * (Real.log k : ℂ)‖ ≤ B) :
    ‖∑ k ∈ Icc a b with k.Prime, c k‖ ≤ B / Real.log a := by
  have hp : ∀ n : ℕ, a ≤ n → 0 < Real.log n := by
    intro n hn
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let d := fun k : ℕ => if k.Prime then c k * (Real.log k : ℂ) else 0
  have hmono : ∀ n : ℕ, a ≤ n → n < b → 1 / Real.log (n + 1 : ℕ) ≤ 1 / Real.log n := by
    intro n han _
    exact one_div_le_one_div_of_le (hp n han)
      (Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
        (by exact_mod_cast Nat.le_succ n))
  have h := norm_sum_Icc_antitone d (fun n => 1 / Real.log n) (B := B) hab
    (one_div_nonneg.mpr (hp b hab).le) hmono (fun n hn hn' => by
      simpa only [sum_filter, d] using hS n hn hn')
  rw [sum_filter, div_eq_inv_mul]
  rw [one_div] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr rfl (fun k hk => ?_)
  dsimp only [d]
  split_ifs with hpr
  · have hk0 : (Real.log k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hp k (mem_Icc.mp hk).1).ne'
    rw [ofReal_div, ofReal_one]
    field_simp
  · simp

/-- A uniform initial segment bound gives at most twice as much on every subinterval. -/
theorem norm_prime_sum_interval (f : ℕ → ℂ) {a b : ℕ} {B : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hS : ∀ n, 1 ≤ n → n ≤ b → ‖∑ k ∈ Icc 1 n with k.Prime, f k‖ ≤ B) :
    ‖∑ k ∈ Icc a b with k.Prime, f k‖ ≤ 2 * B := by
  let g := fun k : ℕ => if k.Prime then f k else 0
  have hSplit : (∑ k ∈ Icc 1 (a - 1), g k) + (∑ k ∈ Icc a b, g k) = ∑ k ∈ Icc 1 b, g k := by
    rw [show Icc 1 (a - 1) = Ioc 0 (a - 1) by rfl,
      show Icc a b = Ioc (a - 1) b by ext; simp; omega,
      show Icc 1 b = Ioc 0 b by rfl]
    exact sum_Ioc_consecutive g (Nat.zero_le _) (by omega)
  simp only [sum_filter] at hS ⊢
  change ‖∑ k ∈ Icc a b, g k‖ ≤ _
  rw [eq_sub_of_add_eq' hSplit, two_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (hS b (by omega) le_rfl) (hS (a - 1) (by omega) (by omega)))

end ArrayChowla.PrimeTwist
end

-- Chowla.PrimeTwist.Uniform
/-!
# Uniform estimates for prefixes inside a dyadic prime sum

Choose the distance from the critical line as the reciprocal of the logarithm
of the enlarged conductor. The last logarithm in the Perron error is kept
separate and absorbed in summation by parts.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist
open Finset

/-- A coefficient dominated by von Mangoldt loses at most the total weight of higher
prime powers when the sum is restricted to primes. -/
theorem norm_prime_sum_le_full {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ Λ n)
    {x : ℕ} (hx : 1 ≤ x) :
    ‖∑ n ∈ Icc 1 x with n.Prime, c n‖ ≤
      ‖∑ n ∈ Icc 1 x, c n‖ + 2 * Real.sqrt x * Real.log x := by
  have h := Chebyshev.psi_sub_theta_le (x := (x : ℝ)) (by exact_mod_cast hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  have hSplit := sum_filter_add_sum_filter_not (Icc 1 x) Nat.Prime c
  rw [eq_sub_of_add_eq hSplit]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  exact (norm_sum_le_of_le _ fun n _ => hc n).trans h

/-- The logarithm controlling conductor, archimedean twist and endpoint together. -/
def conductorLog (N : ℕ) (u X : ℝ) : ℝ := Real.log (4 * (N : ℝ) * (1 + |u|) * (X + 6))

theorem conductorLog_base {N : ℕ} [NeZero N] (u : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    16 ≤ 4 * (N : ℝ) * (1 + |u|) * (X + 6) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hNu : 4 ≤ 4 * (N : ℝ) * (1 + |u|) := by nlinarith [abs_nonneg u]
  nlinarith

theorem two_le_conductorLog {N : ℕ} [NeZero N] (u : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    2 ≤ conductorLog N u X := by
  have h16 : Real.log 16 ≤ conductorLog N u X :=
    Real.log_le_log (by norm_num) (conductorLog_base u hX)
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h16
  norm_num at h16
  linarith [Real.log_two_gt_d9]

theorem conductorLog_prefix {N : ℕ} [NeZero N] (u : ℝ) {x X : ℝ} (hx : 1 ≤ x) (hxX : x ≤ X) :
    2880 / (conductorLog N u X)⁻¹ ^ 2 * (x + 1) ^ (1 / 2 + (conductorLog N u X)⁻¹) *
        Real.log (4 * (N : ℝ) * (1 + |u|) * (x + 1 + 5)) * Real.log (x + 1 + 5) +
      2 * Real.sqrt x * Real.log x ≤
      9000 * Real.sqrt (X + 1) * (conductorLog N u X) ^ 3 * Real.log (X + 6) := by
  have hx0 : 0 < x := by linarith
  have hX0 : 0 < X := by linarith
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  set U := 4 * (N : ℝ) * (1 + |u|) * (X + 6)
  set L := conductorLog N u X
  have hL : 2 ≤ L := two_le_conductorLog u (hx.trans hxX)
  have hL0 : 0 < L := by linarith
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hNu : 4 ≤ 4 * (N : ℝ) * (1 + |u|) := by nlinarith [abs_nonneg u]
  have hxU : x + 1 ≤ U := by unfold U; nlinarith
  have hpow : (x + 1) ^ (1 / 2 + L⁻¹) ≤ Real.sqrt (X + 1) * 3 := by
    rw [Real.rpow_add (by linarith), ← Real.sqrt_eq_rpow]
    refine mul_le_mul (Real.sqrt_le_sqrt (by linarith)) ?_ (by positivity) (by positivity)
    exact (Real.rpow_le_rpow (by linarith) hxU (by positivity)).trans
      (Real.rpow_inv_log_le_exp_one.trans Real.exp_one_lt_three.le)
  have hlog : Real.log (4 * (N : ℝ) * (1 + |u|) * (x + 1 + 5)) ≤ L :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hlog₀ : 0 ≤ Real.log (4 * (N : ℝ) * (1 + |u|) * (x + 1 + 5)) :=
    Real.log_nonneg (by nlinarith)
  have hlog₁ : 0 ≤ Real.log (x + 1 + 5) := Real.log_nonneg (by linarith)
  have hlog₂ : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog₃ : 0 ≤ Real.log (X + 6) := Real.log_nonneg (by linarith)
  have hmain : 2880 / L⁻¹ ^ 2 * (x + 1) ^ (1 / 2 + L⁻¹) *
        Real.log (4 * (N : ℝ) * (1 + |u|) * (x + 1 + 5)) * Real.log (x + 1 + 5) ≤
      8640 * Real.sqrt (X + 1) * L ^ 3 * Real.log (X + 6) := by
    calc
      _ ≤ 2880 / L⁻¹ ^ 2 * (Real.sqrt (X + 1) * 3) * L * Real.log (X + 6) := by
        refine mul_le_mul ?_ (Real.log_le_log (by linarith) (by linarith)) hlog₁ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hlog hlog₀ (by positivity)
      _ = _ := by rw [inv_pow, div_inv_eq_mul]; ring
  have hpowers : 2 * Real.sqrt x * Real.log x ≤
      360 * Real.sqrt (X + 1) * L ^ 3 * Real.log (X + 6) := by
    have hc : 2 ≤ 360 * L ^ 3 := by
      have hL₃ : (2 : ℝ) ^ 3 ≤ L ^ 3 := by gcongr
      linarith
    rw [mul_right_comm (360 : ℝ)]
    exact mul_le_mul (mul_le_mul hc (Real.sqrt_le_sqrt (by linarith)) (by positivity)
      (by positivity)) (Real.log_le_log (by linarith) (by linarith)) hlog₂ (by positivity)
  exact le_trans (add_le_add hmain hpowers) (le_of_eq (by ring))

theorem dyadic_log_le {Q : ℝ} (hQ : 2 ≤ Q) : Real.log (2 * Q + 6) ≤ 4 * Real.log Q := by
  have hQ0 : 0 < Q := by linarith
  have hp : 2 * Q + 6 ≤ Q ^ 4 := by
    have h2 : 4 ≤ Q ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Q ^ 2 - 4)]
  have h := Real.log_le_log (by linarith) hp
  rw [Real.log_pow] at h
  norm_num at h
  exact h

end ArrayChowla.PrimeTwist
end

-- Chowla.PrimeTwist.PrimeCount
/-!
# Counting primes in a real dyadic range

The GRH bridge gives the needed dyadic cardinality comparison even with
the half-open endpoint convention. An interior interval keeps endpoint
rounding out of the lower bound.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist
open ErdosGRH

open Finset

/-- Primes in the half-open dyadic range. -/
def dyadicPrimes (Q : ℝ) : Finset ℕ := (Ico ⌈Q⌉₊ ⌈2 * Q⌉₊).filter Nat.Prime

theorem mem_dyadicPrimes {Q : ℝ} {p : ℕ} :
    p ∈ dyadicPrimes Q ↔ Q ≤ p ∧ (p : ℝ) < 2 * Q ∧ p.Prime := by
  simp only [dyadicPrimes, mem_filter, mem_Ico, Nat.ceil_le, Nat.lt_ceil, and_assoc]

theorem eventually_theta_close (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ x / 16 := by
  obtain ⟨C, hC⟩ := chebyshev_psi_of_zeta (zetaNonvanishing_of_GRH hGRH)
  have hlim := isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hC0 : 0 < |C| + 2 := by positivity
  have hsmall := hlim.def (show 0 < (1 / 16 : ℝ) / (|C| + 2) by positivity)
  filter_upwards [eventually_ge_atTop 4, hsmall] with x hx hs
  have hx0 : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.exp_le_exp, Real.exp_log hx0]
    linarith [Real.exp_one_lt_three]
  have hlog0 : 0 ≤ Real.log x := by linarith
  have hlog4 : Real.log x ≤ Real.log x ^ 4 := by
    simpa using pow_le_pow_right₀ hlog (show 1 ≤ 4 by norm_num)
  change ‖Real.log x ^ (4 : ℝ)‖ ≤ _ * ‖x ^ ((1 : ℝ) / 2)‖ at hs
  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hs
  have hθ := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := x) (by linarith)
  calc
    _ ≤ |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_sub_le _ _ _
    _ ≤ 2 * Real.sqrt x * Real.log x ^ 4 + |C| * Real.sqrt x * Real.log x ^ 4 := by
      rw [abs_sub_comm (Chebyshev.theta x)]
      exact add_le_add (hθ.trans (mul_le_mul_of_nonneg_left hlog4 (by positivity)))
        ((hC x (by linarith)).trans (by gcongr; exact le_abs_self _))
    _ = (|C| + 2) * Real.sqrt x * Real.log x ^ 4 := by ring
    _ ≤ (|C| + 2) * Real.sqrt x * ((1 / 16 : ℝ) / (|C| + 2) * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = x / 16 := by
      field_simp
      nlinarith [Real.sq_sqrt hx0.le]

/-- The lower bound needed to express the principal contribution using the actual
number of primes in the interval. -/
theorem eventually_dyadic_lower (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Q : ℝ in atTop, Q / Real.log Q ≤ 8 * (dyadicPrimes Q).card := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (eventually_theta_close hGRH)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop x₀] with Q hQ h₀
  have hQ0 : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  let x := 3 * Q / 2
  have hQx : Q ≤ x := by unfold x; linarith
  have hx2 : x < 2 * Q := by unfold x; linarith
  have hθ : Q / 4 ≤ Chebyshev.theta x - Chebyshev.theta Q := by
    have h₁ := (abs_le.mp (hx₀ Q h₀)).2
    have h₂ := (abs_le.mp (hx₀ x (h₀.trans hQx))).1
    unfold x at *
    linarith
  let S := (Ioc 0 ⌊Q⌋₊).filter Nat.Prime
  let T := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  have hST : S ⊆ T := by
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,
      (mem_Ioc.mp hp).2.trans (Nat.floor_mono hQx)⟩, hp'⟩
  have hsub : T \ S ⊆ dyadicPrimes Q := by
    intro p hp
    obtain ⟨hpt, hps⟩ := mem_sdiff.mp hp
    obtain ⟨hpt, hp'⟩ := mem_filter.mp hpt
    obtain ⟨hp₀, hpx⟩ := mem_Ioc.mp hpt
    have hqp : ⌊Q⌋₊ < p := lt_of_not_ge (fun h => hps (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hp₀, h⟩, hp'⟩))
    exact mem_dyadicPrimes.mpr ⟨(Nat.floor_lt hQ0.le |>.mp hqp).le,
      lt_of_le_of_lt ((Nat.le_floor_iff (hQ0.le.trans hQx)).mp hpx) hx2, hp'⟩
  have hu : Chebyshev.theta x - Chebyshev.theta Q ≤
      (dyadicPrimes Q).card * (2 * Real.log Q) := by
    change (∑ p ∈ T, Real.log p) - (∑ p ∈ S, Real.log p) ≤ _
    rw [← sum_sdiff_eq_sub hST, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_dyadicPrimes.mp hp).2.2.one_lt.le))).trans ?_
    refine sum_le_sum (fun p hp => ?_)
    obtain ⟨hpQ, hp₂, _⟩ := mem_dyadicPrimes.mp hp
    have hp0 : 0 < (p : ℝ) := hQ0.trans_le hpQ
    have := Real.log_le_log hp0 (show (p : ℝ) ≤ Q ^ 2 by nlinarith)
    rw [Real.log_pow] at this
    norm_num at this
    exact this
  rw [div_le_iff₀ hlog]
  linarith

end ArrayChowla.PrimeTwist
end

-- Chowla.PrimeTwist.Simultaneous
/-!
# Families of simultaneous approximations

Partition fractional parts into cells and subtract one common anchor.
The multipliers remain one-separated even when different multipliers
give the same vector of integer coefficients.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α] {B J : ℕ} {R a b : ℝ} {ℓ : α → ℝ}

/-- Simultaneous approximations with unit-separated multipliers. -/
structure Approximations (L : Finset ℕ) (h : ℕ → ℝ) (k : ℕ → α → ℤ)
    (ℓ : α → ℝ) (B : ℕ) (R : ℝ) : Prop where
  sep : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → 1 ≤ |h i - h j|
  height : ∀ i ∈ L, |h i| ≤ R
  close : ∀ i ∈ L, ∀ t, (B : ℝ) * |h i * ℓ t - (k i t : ℝ)| ≤ 1

def fractCell (hB : 0 < B) (a : ℝ) : Fin B :=
  ⟨⌊(B : ℝ) * Int.fract a⌋₊, (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _)
    (Int.fract_nonneg _))).mpr
    (mul_lt_of_lt_one_right (by exact_mod_cast hB) (Int.fract_lt_one _))⟩

theorem fractCell_dist (hB : 0 < B) (h : fractCell hB a = fractCell hB b) :
    (B : ℝ) * |(a - b) - ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)| ≤ 1 := by
  have h₁ : ⌊(B : ℝ) * Int.fract a⌋₊ = ⌊(B : ℝ) * Int.fract b⌋₊ := congrArg Fin.val h
  have ha := Nat.floor_le (mul_nonneg (Nat.cast_nonneg B) (Int.fract_nonneg a))
  have hb := Nat.floor_le (mul_nonneg (Nat.cast_nonneg B) (Int.fract_nonneg b))
  have ha' := Nat.lt_floor_add_one ((B : ℝ) * Int.fract a)
  have hb' := Nat.lt_floor_add_one ((B : ℝ) * Int.fract b)
  rw [h₁] at ha ha'
  have hid : (a - b) - ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) = Int.fract a - Int.fract b := by
    rw [Int.cast_sub]
    linarith [Int.floor_add_fract a, Int.floor_add_fract b]
  rw [hid, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B), ← abs_mul, abs_le]
  constructor <;> linarith

theorem exists_approximations (ℓ : α → ℝ) (hB : 0 < B) (hJ : 0 < J) :
    ∃ (L : Finset ℕ) (h : ℕ → ℝ) (k : ℕ → α → ℤ), J ≤ L.card ∧
      Approximations L h k ℓ B ((B : ℝ) ^ Fintype.card α * J) := by
  let R := B ^ Fintype.card α * J
  let f := fun n : ℕ => fun t => fractCell hB ((n : ℝ) * ℓ t)
  have hcard : (univ : Finset (α → Fin B)).card * J ≤ (range R).card := by
    simp [R]
  obtain ⟨c, _, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (fun n _ => mem_univ _) ⟨f 0, mem_univ _⟩ hcard
  let L := (range R).filter fun n => f n = c
  obtain ⟨n₀, hn₀⟩ := card_pos.mp (hJ.trans_le hc)
  let h := fun n : ℕ => (n : ℝ) - n₀
  let k := fun (n : ℕ) (t : α) => ⌊(n : ℝ) * ℓ t⌋ - ⌊(n₀ : ℝ) * ℓ t⌋
  refine ⟨L, h, k, hc, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    unfold h
    rw [sub_sub_sub_cancel_right]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [abs_sub_comm]
      have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [le_abs_self ((j : ℝ) - i)]
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [le_abs_self ((i : ℝ) - j)]
  · intro i hi
    have h₀ : (n₀ : ℝ) < (R : ℝ) := by
      exact_mod_cast mem_range.mp (mem_filter.mp hn₀).1
    have h₁ : (i : ℝ) < (R : ℝ) := by
      exact_mod_cast mem_range.mp (mem_filter.mp hi).1
    unfold R at h₀ h₁
    push_cast at h₀ h₁
    unfold h
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n₀, Nat.cast_nonneg (α := ℝ) i]
  · intro i hi t
    have he : f i = f n₀ := (mem_filter.mp hi).2.trans (mem_filter.mp hn₀).2.symm
    unfold h k
    rw [sub_mul]
    exact fractCell_dist hB (congrFun he t)

variable {L : Finset ℕ} {h : ℕ → ℝ} {k : ℕ → α → ℤ}

omit [Fintype α] in
theorem Approximations.coord (H : Approximations L h k ℓ B R) (hB : 0 < B)
    (hℓ : ∀ t, |ℓ t| ≤ 1) {i : ℕ} (hi : i ∈ L) (t : α) :
    |(k i t : ℝ)| ≤ R + 1 := by
  have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hs : |h i * ℓ t - (k i t : ℝ)| ≤ 1 :=
    (le_mul_of_one_le_left (abs_nonneg _) hB₁).trans (H.close i hi t)
  have hm : |h i * ℓ t| ≤ R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hℓ t)).trans (H.height i hi)
  rw [abs_le] at hs hm ⊢
  constructor <;> linarith

omit [Fintype α] in
theorem Approximations.same_coord (H : Approximations L h k ℓ B R) {i j : ℕ}
    (hi : i ∈ L) (hj : j ∈ L) (hij : i ≠ j) (he : k i = k j) (t : α) :
    (B : ℝ) * |ℓ t| ≤ 2 := by
  have hi' := H.close i hi t
  have hj' := H.close j hj t
  rw [he] at hi'
  have h₁ := H.sep i hi j hj hij
  calc
    _ ≤ (B : ℝ) * (|h i - h j| * |ℓ t|) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) h₁) (Nat.cast_nonneg _)
    _ = (B : ℝ) * |(h i * ℓ t - k j t) - (h j * ℓ t - k j t)| := by
      rw [← abs_mul, sub_mul, sub_sub_sub_cancel_right]
    _ ≤ (B : ℝ) * (|h i * ℓ t - k j t| + |h j * ℓ t - k j t|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg _)
    _ ≤ _ := by linarith

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartInterpolation
/-!
# Top two coefficients of translated charts

Values at consecutive integers suffice to recover the error in both
leading coefficients. The corresponding constants depend only on degree.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {d : ℕ} {p q : ℝ[X]} {F Δ s b : ℝ}

/-- Sum of absolute values of one row of the fixed interpolation matrix. -/
def rowWeight (d k : ℕ) : ℝ :=
  ∑ i ∈ range (d + 1), |(Lagrange.basis (range (d + 1))
    (fun i : ℕ => (i : ℝ)) i).coeff k|

theorem rowWeight_nonneg (d k : ℕ) : 0 ≤ rowWeight d k := by
  exact sum_nonneg fun _ _ => abs_nonneg _

theorem interpolate_coeff (hp : p.natDegree ≤ d)
    (h : ∀ i ∈ range (d+1), |p.eval (i : ℝ)| ≤ F) (k : ℕ) :
    |p.coeff k| ≤ rowWeight d k * F := by
  have hin : Set.InjOn (fun i : ℕ => (i : ℝ)) (range (d+1) : Set ℕ) :=
    fun i _ j _ he => Nat.cast_injective (R := ℝ) he
  have hd : p.degree < ((range (d+1)).card : WithBot ℕ) := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  rw [Lagrange.eq_interpolate hin hd, Lagrange.interpolate_apply, finsetSum_coeff,
    rowWeight, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [coeff_C_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem shift_top (hp : p.natDegree ≤ d) (x : ℝ) :
    (taylor x p).coeff d = p.coeff d := by
  have hd : (hasseDeriv d p).natDegree < 1 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le _ _) (by omega)
  rw [taylor_coeff, eval_eq_sum_range' hd]
  simp [hasseDeriv_coeff]

theorem shift_next (hd : 1 ≤ d) (hp : p.natDegree ≤ d) (x : ℝ) :
    (taylor x p).coeff (d-1) = p.coeff (d-1) + d * p.coeff d * x := by
  have hn : (hasseDeriv (d-1) p).natDegree < 2 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le _ _) (by omega)
  have he : d.choose (d-1) = d := by
    have h := Nat.choose_succ_self_right (d-1)
    rw [Nat.sub_add_cancel hd] at h
    exact h
  rw [taylor_coeff, eval_eq_sum_range' hn]
  simp [sum_range_succ, hasseDeriv_coeff, show 1 + (d-1) = d by omega, he]

/-- Error polynomial after removing the prescribed affine drift. -/
def chartError (p q : ℝ[X]) (Δ s b : ℝ) : ℝ[X] :=
  p - taylor (-Δ) q - C b - C s * X

theorem chartError_eval (p q : ℝ[X]) (Δ s b x : ℝ) :
    (chartError p q Δ s b).eval x = p.eval x - q.eval (x - Δ) - b - s * x := by
  simp only [chartError, eval_sub, taylor_eval, eval_C, eval_mul, eval_X, ← sub_eq_add_neg]

theorem chartError_degree (hd : 2 ≤ d) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (chartError p q Δ s b).natDegree ≤ d := by
  have hlin : (C s * X : ℝ[X]).natDegree ≤ d := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X]
    omega
  have hc : (C b).natDegree ≤ d := by simp
  have ht : (taylor (-Δ) q).natDegree ≤ d := by rwa [natDegree_taylor]
  rw [chartError, natDegree_sub_le_iff_left hlin, natDegree_sub_le_iff_left hc,
    natDegree_sub_le_iff_left ht]
  exact hp

theorem chartError_top (hd : 2 ≤ d) (hq : q.natDegree ≤ d) :
    (chartError p q Δ s b).coeff d = p.coeff d - q.coeff d := by
  simp [chartError, shift_top hq, coeff_C, coeff_C_mul, coeff_X,
    show d ≠ 0 by omega, show 1 ≠ d by omega]

theorem chartError_next (hd : 2 ≤ d) (hq : q.natDegree ≤ d) :
    (chartError p q Δ s b).coeff (d-1) =
      p.coeff (d-1) - q.coeff (d-1) + d * q.coeff d * Δ - (if d = 2 then s else 0) := by
  rw [chartError, coeff_sub, coeff_sub, coeff_sub, shift_next (by omega) hq,
    coeff_C_mul, coeff_X, coeff_C]
  by_cases h : d = 2
  · subst d
    norm_num
    ring
  · simp only [ite_eq_right h, ite_eq_right (show d - 1 ≠ 0 by omega),
      ite_eq_right (show 1 ≠ d - 1 by omega)]
    ring

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.WindowExtension
/-!
# Extending real polynomial bounds from a short window

Lagrange interpolation controls both bounded enlargements and the
physical coefficients. The latter bound keeps the dependence on the
center explicit.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N : ℕ} {p : ℝ[X]} {K c r t Z : ℝ}

def windowCost (N : ℕ) : ℝ := 1 + ∑ i ∈ range (N+1), rowWeight N i

theorem windowCost_pos (N : ℕ) : 0 < windowCost N := by
  have h : 0 ≤ ∑ i ∈ range (N+1), rowWeight N i := sum_nonneg fun i _ => rowWeight_nonneg N i
  unfold windowCost
  linarith

theorem rowWeight_le {i : ℕ} (hi : i ≤ N) : rowWeight N i ≤ windowCost N := by
  have hh := single_le_sum (f := rowWeight N) (fun i _ => rowWeight_nonneg N i)
    (mem_range.mpr (Nat.lt_succ_of_le hi))
  unfold windowCost
  linarith

theorem eval_integer_extension (hp : p.natDegree ≤ N) (hK : 0 ≤ K)
    (hv : ∀ i ∈ range (N+1), |p.eval (i : ℝ)| ≤ K) (ht : |t| ≤ Z) (hZ : 1 ≤ Z) :
    |p.eval t| ≤ windowCost N * K * Z ^ N := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (N+1), rowWeight N i * K * Z ^ N := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_pow]
      exact mul_le_mul (interpolate_coeff hp hv i)
        ((pow_le_pow_left₀ (abs_nonneg _) ht i).trans
          (pow_le_pow_right₀ hZ (Nat.le_of_lt_succ (mem_range.mp hi)))) (by positivity)
        (mul_nonneg (rowWeight_nonneg _ _) hK)
    _ ≤ _ := by
      rw [← sum_mul, ← sum_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hK)
        (pow_nonneg (zero_le_one.trans hZ) _)
      unfold windowCost
      linarith

/-- A polynomial bounded on a short window stays polynomially bounded
on an enlarged window. The center and radius are arbitrary. -/
theorem window_extension (hp : p.natDegree ≤ N) (hK : 0 ≤ K) (hr : 0 < r)
    (hv : ∀ s : ℝ, |s - c| ≤ r → |p.eval s| ≤ K)
    (ht : |t - c| ≤ Z * r) (hZ : 1 ≤ Z) :
    |p.eval t| ≤ windowCost N * K * (((N : ℝ) + 1) * Z) ^ N := by
  let a := (N : ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  have ha' : 1 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) N]
  let q := p.comp (C c + C (r / a) * X)
  have hq : q.natDegree ≤ N := by
    have h₁ : (C c + C (r / a) * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    refine natDegree_comp_le.trans ((Nat.mul_le_mul hp h₁).trans ?_)
    simp
  have hu : ∀ i ∈ range (N+1), |q.eval (i : ℝ)| ≤ K := by
    intro i hi
    unfold q
    rw [eval_comp]
    refine hv _ ?_
    simp only [eval_add, eval_C, eval_mul, eval_X, add_sub_cancel_left]
    have hi' : (i : ℝ) ≤ a := by unfold a; exact_mod_cast (mem_range.mp hi).le
    rw [abs_of_nonneg (by positivity : 0 ≤ r / a * i), div_mul_eq_mul_div, div_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_left hi' hr.le
  let u := a * ((t - c) / r)
  have ht' : |u| ≤ a * Z := by
    rw [show |u| = _ from abs_mul a ((t-c)/r), abs_of_pos ha, abs_div, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr ht) ha.le
  have ht'' : q.eval u = p.eval t := by
    simp only [q, eval_comp, eval_add, eval_C, eval_mul, eval_X]
    congr 1
    unfold u
    field_simp
    ring
  rw [← ht'']
  exact eval_integer_extension hq hK hu ht' (one_le_mul_of_one_le_of_one_le ha' hZ)

def remoteCost (N : ℕ) (Z K : ℝ) :=
  windowCost N * (windowCost N * K * (((N : ℝ) + 1) * Z) ^ N)

/-- Every coefficient in physical coordinates is controlled by the
polynomial bound on a window of radius at least one. -/
theorem window_coeff (hp : p.natDegree ≤ N) (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hv : ∀ s : ℝ, |s - c| ≤ r → |p.eval s| ≤ K)
    (hc : (N : ℝ) + |c| ≤ Z) (hZ : 1 ≤ Z) {i : ℕ} (hi : i ≤ N) :
    |p.coeff i| ≤ remoteCost N Z K := by
  have hz : 0 ≤ Z := zero_le_one.trans hZ
  have hw := windowCost_pos N
  refine (interpolate_coeff hp (F := windowCost N * K * (((N : ℝ) + 1) * Z) ^ N) ?_ i).trans ?_
  · intro j hj
    refine window_extension hp hK (zero_lt_one.trans_le hr) hv ?_ hZ
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    exact (abs_sub _ _).trans <| (add_le_add
      (by simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)] using hj' : |(j : ℝ)| ≤ N) le_rfl).trans <|
      hc.trans (le_mul_of_one_le_right hz hr)
  · exact mul_le_mul_of_nonneg_right (rowWeight_le hi) (by positivity)

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ExpPoly
/-!
# Polynomial approximation in the logarithmic variable

An affine multiple of exp(i u/Y) with coefficients of size Y^A admits
a degree A+2 approximation on the required fixed interval. For i=0 the
formula is exact with arbitrary coefficients.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N A i : ℕ} {Y u a b : ℝ}

/-- The degree A+1 truncation of exp(y u) as a polynomial in u. -/
def expPoly (A : ℕ) (y : ℝ) : ℝ[X] :=
  ∑ j ∈ range (A + 2), C (y ^ j / j.factorial) * X ^ j

theorem expPoly_degree (A : ℕ) (y : ℝ) : (expPoly A y).natDegree ≤ A+1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hj)

theorem expPoly_eval (A : ℕ) (y u : ℝ) :
    (expPoly A y).eval u = ∑ j ∈ range (A+2), (y * u) ^ j / j.factorial := by
  rw [expPoly, eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow, div_mul_eq_mul_div]

theorem expPoly_zero (A : ℕ) (u : ℝ) : (expPoly A 0).eval u = 1 := by
  rw [expPoly_eval, zero_mul, sum_eq_single 0]
  · simp
  · exact fun j _ hj => by simp [zero_pow hj]
  · simp

def affineExpPoly (A : ℕ) (a b y : ℝ) : ℝ[X] := (C a + C b * X) * expPoly A y

theorem affineExpPoly_degree (A : ℕ) (a b y : ℝ) :
    (affineExpPoly A a b y).natDegree ≤ A+2 := by
  have h : (C a + C b * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans ?_
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  refine natDegree_mul_le.trans ((Nat.add_le_add h (expPoly_degree _ _)).trans ?_)
  omega

theorem affineExpPoly_eval (A : ℕ) (a b y u : ℝ) :
    (affineExpPoly A a b y).eval u = (a + b * u) * (expPoly A y).eval u := by
  simp only [affineExpPoly, eval_mul, eval_add, eval_C, eval_X]

/-- A fixed bound for the Taylor error on one chart term. -/
def expPolyCost (N A : ℕ) : ℝ :=
  (1 + ((A + 3 : ℕ) : ℝ)) * ((N : ℝ) * ((A + 3 : ℕ) : ℝ)) ^ (A+2) *
    (((A + 2).succ : ℕ) / (((A + 2).factorial : ℝ) * (A + 2 : ℕ)))

theorem expPolyCost_nonneg (N A : ℕ) : 0 ≤ expPolyCost N A := by
  unfold expPolyCost
  positivity

theorem affineExp_error (hY : 1 ≤ Y) (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y)
    (hi : i ≤ N) (ha : i ≠ 0 → |a| ≤ Y ^ A) (hb : i ≠ 0 → |b| ≤ Y ^ A)
    (hu : |u| ≤ ((A + 3 : ℕ) : ℝ)) :
    |(a + b * u) * Real.exp ((i : ℝ) / Y * u) -
      (affineExpPoly A a b ((i : ℝ) / Y)).eval u| ≤ expPolyCost N A := by
  rw [affineExpPoly_eval]
  by_cases hz : i = 0
  · subst i
    simpa only [Nat.cast_zero, zero_div, zero_mul, Real.exp_zero, expPoly_zero,
      sub_self, abs_zero] using expPolyCost_nonneg N A
  have hY₀ : 0 < Y := by linarith
  let M : ℝ := ((A + 3 : ℕ) : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hv : |(i : ℝ) / Y * u| ≤ (N : ℝ) * M / Y := by
    rw [div_mul_eq_mul_div, abs_div, abs_of_pos hY₀, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr hi) hu
      (abs_nonneg _) (Nat.cast_nonneg _)) hY₀.le
  have h₁ : |(i : ℝ) / Y * u| ≤ 1 := hv.trans ((div_le_one hY₀).mpr hN)
  have hcoef : |a + b * u| ≤ (1 + M) * Y ^ A := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul, one_mul, mul_comm M]
    exact add_le_add (ha hz) (mul_le_mul (hb hz) hu (abs_nonneg _) (by positivity))
  have hpow : Y ^ A * |(i : ℝ) / Y * u| ^ (A+2) ≤ ((N : ℝ) * M) ^ (A+2) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv (A+2))
      (by positivity)).trans ?_
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by omega)) (by positivity)
  rw [← mul_sub, abs_mul, expPoly_eval]
  refine (mul_le_mul hcoef (Real.exp_bound h₁ (show 0 < A+2 by omega))
    (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc, mul_assoc (1 + M)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
    (by positivity)

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ExpChart
/-!
# Replacing exponential charts by polynomial charts

Taylor truncation at the coefficient growth exponent gives an error
depending only on that exponent and the number of frequencies.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N A : ℕ} {Y u : ℝ} {f : ℝ → ℝ}

/-- A finite sum of affine multiples of real exponentials with
polynomially bounded coefficients away from the zero frequency. -/
def ExpChart (N A : ℕ) (Y : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℕ → ℝ,
    (∀ i ∈ range (N+1), i ≠ 0 → |a i| ≤ Y ^ A ∧ |b i| ≤ Y ^ A) ∧
    ∀ u, f u = ∑ i ∈ range (N+1), (a i + b i * u) * Real.exp ((i : ℝ) / Y * u)

def chartApproxError (N A : ℕ) : ℝ := ((N+1 : ℕ) : ℝ) * expPolyCost N A

theorem chartApproxError_nonneg (N A : ℕ) : 0 ≤ chartApproxError N A :=
  mul_nonneg (Nat.cast_nonneg _) (expPolyCost_nonneg _ _)

theorem ExpChart.approximate (h : ExpChart N A Y f) (hY : 1 ≤ Y)
    (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) :
    ∃ p : ℝ[X], p.natDegree ≤ A+2 ∧ ∀ u, |u| ≤ ((A + 3 : ℕ) : ℝ) →
      |f u - p.eval u| ≤ chartApproxError N A := by
  obtain ⟨a, b, hab, he⟩ := h
  let g := fun i : ℕ => affineExpPoly A (a i) (b i) ((i : ℝ) / Y)
  refine ⟨∑ i ∈ range (N+1), g i, ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun _ _ => affineExpPoly_degree _ _ _ _
  · intro u hu
    rw [he, eval_finsetSum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range (N+1), expPolyCost N A := by
        refine sum_le_sum fun i hi => affineExp_error hY hN
          (Nat.le_of_lt_succ (mem_range.mp hi)) ?_ ?_ hu
        · exact fun h => (hab i hi h).1
        · exact fun h => (hab i hi h).2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, chartApproxError]

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.Lift.Interpolate
/-! # Interpolation on arbitrary real intervals -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset ArrayChowla.PrimeTwist.Spectrum
noncomputable section
namespace Poly

/-- A single interpolation constant for all coefficients of order ≤ d. -/
def interpolation (d : ℕ) : ℝ :=
  1 + ∑ i ∈ range (d+1), rowWeight d i * ((d:ℝ)+1)^i

theorem interpolation_ge (d : ℕ) : 1 ≤ interpolation d :=
  le_add_of_nonneg_right (sum_nonneg fun i _ =>
    mul_nonneg (rowWeight_nonneg _ _) (by positivity))

theorem row_le {d i : ℕ} (hi : i ≤ d) :
    rowWeight d i * ((d:ℝ)+1)^i ≤ interpolation d := by
  refine (single_le_sum (f := fun i => rowWeight d i * ((d:ℝ)+1)^i)
    (fun j _ => mul_nonneg (rowWeight_nonneg _ _) (by positivity))
    (mem_range.mpr (Nat.lt_succ_of_le hi))).trans ?_
  exact le_add_of_nonneg_left zero_le_one

variable {p : ℝ[X]} {d i : ℕ} {c R K : ℝ}

theorem dilation_degree (p : ℝ[X]) (s : ℝ) : (p.comp (C s * X)).natDegree ≤ p.natDegree := by
  apply natDegree_comp_le.trans
  exact (Nat.mul_le_mul_left _ (natDegree_C_mul_le _ _)).trans (by simp)

theorem translated_bound (hd : p.natDegree ≤ d) (hR : 0 < R)
    (h : ∀ t : ℝ, |t-c| ≤ R → |p.eval t| ≤ K) (hi : i ≤ d) :
    |(taylor c p).coeff i| * R^i ≤ interpolation d * K := by
  let s := R / (d+1 : ℝ)
  have hs : 0 < s := by unfold s; positivity
  let q := (taylor c p).comp (C s * X)
  have hq : q.natDegree ≤ d := (dilation_degree _ _).trans (by rwa [natDegree_taylor])
  have hK : 0 ≤ K := (abs_nonneg _).trans (h c (by simpa using hR.le))
  have hval (j : ℕ) (hj : j ∈ range (d+1)) : |q.eval (j : ℝ)| ≤ K := by
    rw [show q = _ from rfl, eval_comp,eval_mul,eval_C,eval_X,taylor_eval]
    apply h
    rw [add_sub_cancel_right,abs_of_nonneg (by positivity : 0 ≤ s*(j:ℝ)),mul_comm]
    have hj' : (j:ℝ) ≤ d+1 := by exact_mod_cast (mem_range.mp hj).le
    exact (mul_le_mul_of_nonneg_right hj' hs.le).trans
      (le_of_eq (mul_div_cancel₀ _ (by positivity : (d:ℝ)+1 ≠ 0)))
  have hcoef := interpolate_coeff hq hval i
  unfold q at hcoef
  rw [comp_C_mul_X_coeff,abs_mul,abs_of_pos (pow_pos hs _)] at hcoef
  calc
    _ = |(taylor c p).coeff i| * s^i * ((d:ℝ)+1)^i := by
      rw [mul_assoc,← mul_pow,show s*((d:ℝ)+1) = R from div_mul_cancel₀ _ (by positivity)]
    _ ≤ rowWeight d i * K * ((d:ℝ)+1)^i := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (row_le hi) hK

theorem top_bound (hd : p.natDegree ≤ d) (hR : 0 < R)
    (h : ∀ t : ℝ, |t-c| ≤ R → |p.eval t| ≤ K) :
    |p.coeff d| * R^d ≤ interpolation d * K := by
  simpa only [shift_top hd] using translated_bound hd hR h (i := d) le_rfl

end Poly
end
end ArrayChowla.Lift
end

-- Chowla.Lift.Rigidity
/-! # Rigidity of an integral polynomial on a long interval -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {p : ℝ[X]} {d i : ℕ} {c R K B : ℝ}

/-- If B^i clears each coefficient of positive order i, a bounded polynomial
on an interval of length much larger than BK is constant. -/
theorem const_of_clear (hd : p.natDegree ≤ d) (hB : 0 < B)
    (hc : ∀ i, 0 < i → i ≤ d → ∃ z : ℤ, p.coeff i * B^i = z)
    (h : ∀ t : ℝ, |t-c| ≤ R → |p.eval t| ≤ K)
    (hr : B * max 1 (interpolation d * K) < R) : p.natDegree = 0 := by
  have hr' := (lt_div_iff₀' hB).mpr hr
  have h1 := (le_max_left _ _).trans_lt hr'
  have hR := (mul_pos hB (zero_lt_one.trans_le (le_max_left _ _))).trans hr
  by_contra hne
  have hp : p ≠ 0 := by
    rintro rfl
    exact hne natDegree_zero
  have hn : 1 ≤ p.natDegree := Nat.pos_of_ne_zero hne
  obtain ⟨z,hz⟩ := hc p.natDegree hn hd
  have hz0 : z ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hz
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ hB.ne') hz
  have hz1 : (1:ℝ) ≤ |(z:ℝ)| := by
    have h1 : (1:ℤ) ≤ |z| := by simpa using Int.add_one_le_of_lt (abs_pos.mpr hz0)
    exact_mod_cast h1
  rw [← hz,abs_mul,abs_of_pos (pow_pos hB _)] at hz1
  have hu := translated_bound hd hR h hd
  rw [coeff_taylor_natDegree, ← coeff_natDegree] at hu
  have hlt := (le_max_right _ _).trans_lt hr'
  exact hlt.not_ge (calc
    R/B ≤ (R/B)^p.natDegree := by
      simpa only [pow_one] using pow_le_pow_right₀ h1.le hn
    _ ≤ |p.coeff p.natDegree| * B^p.natDegree * (R/B)^p.natDegree :=
      le_mul_of_one_le_left (by positivity) hz1
    _ = |p.coeff p.natDegree| * R^p.natDegree := by rw [div_pow]; field_simp
    _ ≤ _ := hu)

theorem pos_coeff_zero (hd : p.natDegree ≤ d) (hB : 0 < B)
    (hc : ∀ i, 0 < i → i ≤ d → ∃ z : ℤ, p.coeff i * B^i = z)
    (h : ∀ t : ℝ, |t-c| ≤ R → |p.eval t| ≤ K)
    (hr : B * max 1 (interpolation d * K) < R) (hi : 0 < i) :
    p.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt ((const_of_clear hd hB hc h hr).trans_lt hi)

end Poly
end
end ArrayChowla.Lift
end

-- Chowla.Horizontal.Variation
/-! # Freezing scalar polynomials on short integer intervals

The interpolation uses only integer sample values. Thus a horizontal
approximation on a block suffices, even without an ambient real window.
-/

noncomputable section

open Finset Polynomial
namespace ArrayChowla.Horizontal
open PrimeTwist.Spectrum

variable {A h u : ℕ} {V Z : ℝ}

def slope (A : ℕ) (Z : ℝ) : ℝ :=
  ∑ i ∈ range (A+1), rowWeight A i * i * Z^(i-1)

theorem slope_nonneg (A : ℕ) (hZ : 0 ≤ Z) : 0 ≤ slope A Z :=
  sum_nonneg fun i _ => mul_nonneg (mul_nonneg (rowWeight_nonneg A i)
    (Nat.cast_nonneg _)) (pow_nonneg hZ _)

theorem eval_diff {P : ℝ[X]} (hP : P.natDegree ≤ A)
    (hV : 0 ≤ V) (hv : ∀ i ∈ range (A+1), |P.eval (i:ℝ)| ≤ V)
    {x y : ℝ} (hx : |x| ≤ Z) (hy : |y| ≤ Z) :
    |P.eval x - P.eval y| ≤ slope A Z * V * |x-y| := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP),eval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← sum_sub_distrib,slope,sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub,abs_mul]
  calc
    _ ≤ rowWeight A i * V * (|x-y| * i * Z^(i-1)) := by
      apply mul_le_mul (interpolate_coeff hP hv i) _ (abs_nonneg _)
        (mul_nonneg (rowWeight_nonneg _ _) hV)
      exact (abs_pow_sub_pow_le x y i).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hx hy) _) (by positivity))
    _ = _ := by ring

def freezeCost (A : ℕ) : ℝ :=
  (1 + slope A (2 * (A+1))) * (2 * (A+1))

theorem freezeCost_ge (A : ℕ) : 2 * ((A:ℝ)+1) ≤ freezeCost A := by
  apply le_mul_of_one_le_left (by positivity : 0 ≤ 2 * ((A:ℝ)+1))
  exact le_add_of_nonneg_right (slope_nonneg _ (by positivity))

theorem freezeCost_pos (A : ℕ) : 0 < freezeCost A :=
  (by positivity : 0 < 2 * ((A:ℝ)+1)).trans_le (freezeCost_ge _)

theorem osc_long {P : ℝ[X]} (hP : P.natDegree ≤ A)
    (hh : A+1 ≤ h) (hV : 0 ≤ V) (hv : ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ V)
    {n m : ℕ} (hn : n ∈ Ico u (u+h)) (hm : m ∈ Ico u (u+h)) :
    |P.eval (n:ℝ) - P.eval (m:ℝ)| * h ≤ freezeCost A * V * |(n:ℝ) - m| := by
  let a := h/(A+1)
  have ha : 0 < a := Nat.div_pos hh (Nat.succ_pos _)
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have ha1 : a*(A+1) ≤ h := Nat.div_mul_le_self _ _
  have ha2 : h ≤ a*(2*(A+1)) := calc
    _ ≤ (a+1)*(A+1) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self a) |>.le
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  let Q := P.comp (C (u:ℝ) + C (a:ℝ) * X)
  have hQ : Q.natDegree ≤ A := by
    have hd : (C (u:ℝ) + C (a:ℝ)*X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hP hd).trans (by simp))
  have hq : ∀ i ∈ range (A+1), |Q.eval (i:ℝ)| ≤ V := by
    intro i hi
    have hin : u+a*i ∈ Ico u (u+h) :=
      mem_Ico.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left
        ((Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) ha).trans_le ha1) u⟩
    simpa [Q,eval_comp] using hv _ hin
  let Z : ℝ := 2*((A:ℝ)+1)
  have hZ : (h:ℝ) ≤ a*Z := by unfold Z; exact_mod_cast ha2
  let v := fun n : ℕ => ((n:ℝ)-u)/a
  have vb (n : ℕ) (hn : n ∈ Ico u (u+h)) : |v n| ≤ Z := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hn
    have h₁ : (u:ℝ) ≤ n := by exact_mod_cast hl
    have h₂ : (n:ℝ) < (u:ℝ)+h := by exact_mod_cast hr
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₁) ha'.le),div_le_iff₀ ha']
    linarith
  have ve (n : ℕ) : Q.eval (v n) = P.eval (n:ℝ) := by
    simp only [Q,v,eval_comp,eval_add,eval_mul,eval_C,eval_X]
    congr 1
    field_simp
    ring
  have e := eval_diff hQ hV hq (vb _ hn) (vb _ hm)
  have eq : |v n - v m| = |(n:ℝ) - m|/a := by
    rw [show v n - v m = ((n:ℝ) - m)/a by unfold v; ring,abs_div,abs_of_pos ha']
  rw [ve,ve,eq] at e
  have hs := slope_nonneg A (by unfold Z; positivity : 0 ≤ Z)
  calc
    _ ≤ (slope A Z * V * (|(n:ℝ) - m|/a)) * (a*Z) :=
      mul_le_mul e hZ (by positivity) (by positivity)
    _ = slope A Z * Z * V * |(n:ℝ) - m| := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hV
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (by unfold Z; positivity : 0 ≤ Z)

theorem oscillation {P : ℝ[X]} (hP : P.natDegree ≤ A)
    (hV : 0 ≤ V) (hv : ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ V)
    {n m : ℕ} (hn : n ∈ Ico u (u+h)) (hm : m ∈ Ico u (u+h)) :
    |P.eval (n:ℝ) - P.eval (m:ℝ)| * h ≤ freezeCost A * V * |(n:ℝ) - m| := by
  by_cases hh : A+1 ≤ h
  · exact osc_long hP hh hV hv hn hm
  by_cases he : n = m
  · simp [he]
  have h1 : 1 ≤ |(n:ℝ) - m| := by
    rcases lt_or_gt_of_ne he with hl | hl
    · have hi : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hl
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hi : (m:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hl
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hh' : (h:ℝ) ≤ (A:ℝ)+1 := by exact_mod_cast (lt_of_not_ge hh).le
  calc
    _ ≤ (V+V) * h :=
      mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hv _ hn) (hv _ hm)))
        (Nat.cast_nonneg _)
    _ = (2*(h:ℝ))*V := by ring
    _ ≤ freezeCost A * V := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 2)).trans (freezeCost_ge A)) hV
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (freezeCost_pos _).le hV) h1

end ArrayChowla.Horizontal
end

-- Chowla.Horizontal.Bucket
/-! # Cutting a block into uniform time cells -/

noncomputable section

open Finset Polynomial
namespace ArrayChowla.Horizontal

variable {J u h l r i : ℕ}

def bucket (u h J n : ℕ) : ℕ := ((n-u)*J)/h

theorem bucket_mono (u h J : ℕ) : Monotone (bucket u h J) :=
  fun _ _ he => Nat.div_le_div_right (Nat.mul_le_mul_right J (Nat.sub_le_sub_right he u))

theorem bucket_lt {n : ℕ} (hJ : 0 < J) (hn : n ∈ Ico u (u+h)) :
    bucket u h J n < J := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hn
  rw [bucket,Nat.div_lt_iff_lt_mul (by omega : 0 < h),mul_comm J]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hJ

theorem bucket_width {n m : ℕ} (hn : n ∈ Ico u (u+h)) (hm : m ∈ Ico u (u+h))
    (he : bucket u h J n = bucket u h J m) :
    |(n:ℝ)-m| * J ≤ h := by
  obtain ⟨hna,hnb⟩ := mem_Ico.mp hn
  obtain ⟨hma,hmb⟩ := mem_Ico.mp hm
  have hh : 0 < h := by omega
  let i := bucket u h J n
  have aux (a : ℕ) (ha : u ≤ a) (hb : bucket u h J a = i) :
      (i:ℝ)*h ≤ ((a:ℝ)-u)*J ∧ ((a:ℝ)-u)*J < ((i:ℝ)+1)*h := by
    rw [← Nat.cast_sub ha]
    constructor
    · exact_mod_cast (Nat.le_div_iff_mul_le hh).mp hb.ge
    · exact_mod_cast (Nat.div_lt_iff_lt_mul hh).mp (hb.trans_lt (Nat.lt_succ_self _))
  have h₁ := aux n hna rfl
  have h₂ := aux m hma he.symm
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) J),← abs_mul,abs_le]
  constructor <;> linarith

theorem bucket_interval (hL : u ≤ l) (_hR : l ≤ r) (hT : r ≤ u+h) (J i : ℕ) :
    ∃ l' r' : ℕ, u ≤ l' ∧ l' ≤ r' ∧ r' ≤ u+h ∧
      ∀ n, n ∈ Ico l' r' ↔ n ∈ Ico l r ∧ bucket u h J n = i := by
  let I := (Ico l r).filter (fun n => bucket u h J n = i)
  by_cases hi : I.Nonempty
  · let a := I.min' hi
    let b := I.max' hi
    obtain ⟨ha,ha'⟩ := mem_filter.mp (show a ∈ I from min'_mem I hi)
    obtain ⟨hb,hb'⟩ := mem_filter.mp (show b ∈ I from max'_mem I hi)
    have hab : a ≤ b := min'_le I _ (max'_mem I hi)
    rw [mem_Ico] at ha hb
    refine ⟨a,b+1,by omega,by omega,by omega,fun n => ?_⟩
    constructor
    · intro hn
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
      refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩,le_antisymm ?_ ?_⟩
      · exact (bucket_mono u h J (Nat.le_of_lt_succ h₂)).trans_eq hb'
      · exact ha'.symm.trans_le (bucket_mono u h J h₁)
    · intro hn
      have hn' : n ∈ I := mem_filter.mpr hn
      exact mem_Ico.mpr ⟨min'_le I n hn',Nat.lt_succ_of_le (le_max' I n hn')⟩
  · refine ⟨u,u,le_rfl,le_rfl,Nat.le_add_right _ _,fun n => ?_⟩
    exact iff_of_false (by simp) (fun hn => hi ⟨n,mem_filter.mpr hn⟩)

theorem freeze {P : ℝ[X]} {A : ℕ} {V δ : ℝ} (hP : P.natDegree ≤ A)
    (hV : 0 ≤ V) (hv : ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ V)
    (hδ : 0 < δ) (hcost : freezeCost A * V ≤ δ * J)
    (i : ℕ) :
    ∃ c : ℝ, |c| ≤ V ∧ ∀ n ∈ Ico u (u+h), bucket u h J n = i →
      |P.eval (n:ℝ) - c| ≤ δ := by
  by_cases hi : ∃ m ∈ Ico u (u+h), bucket u h J m = i
  · obtain ⟨m,hm,he⟩ := hi
    refine ⟨_,hv m hm,fun n hn hn' => ?_⟩
    have hw := bucket_width hn hm (hn'.trans he.symm)
    have hh : (0:ℝ) < h := by
      rw [mem_Ico] at hm
      exact_mod_cast (by omega : 0 < h)
    apply le_of_mul_le_mul_right _ hh
    calc
      _ ≤ freezeCost A * V * |(n:ℝ) - m| := oscillation hP hV hv hn hm
      _ ≤ δ * J * |(n:ℝ) - m| :=
        mul_le_mul_of_nonneg_right hcost (abs_nonneg _)
      _ = δ * (|(n:ℝ)-m| * J) := by ring
      _ ≤ δ * h := mul_le_mul_of_nonneg_left hw hδ.le
  · exact ⟨0,by simpa using hV,fun n hn he => False.elim (hi ⟨n,hn,he⟩)⟩

end ArrayChowla.Horizontal
end

-- Chowla.Sieve.Bonferroni
/-! # Even Bonferroni truncations for a block of primes

The only counting variable here is the number of divisors in one block.
The exponential remainder bound applies jointly to a finite family of
integers, without any assumption about independence between them.
-/

noncomputable section
noncomputable section

open Finset
namespace ArrayChowla.Sieve

/-- Inclusion-exclusion through degree `2 * r`. -/
def trunc (r n : ℕ) : ℝ :=
  ∑ a ∈ range (2 * r + 1), (-1 : ℝ) ^ a * (n.choose a : ℝ)

@[simp] theorem trunc_zero (r : ℕ) : trunc r 0 = 1 := by
  unfold trunc
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
    simp

theorem trunc_succ (r n : ℕ) : trunc r (n + 1) = (n.choose (2 * r) : ℝ) := by
  have h := congrArg (fun z : ℤ => (z : ℝ))
    (Int.alternating_sum_range_choose_eq_choose (n := n) (m := 2 * r))
  push_cast at h
  simpa [trunc, pow_mul] using h

theorem trunc_nonneg (r n : ℕ) : 0 ≤ trunc r n := by
  cases n with
  | zero => simp
  | succ n => rw [trunc_succ]; positivity

theorem trunc_le (r n : ℕ) : trunc r n ≤ (2 : ℝ) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [trunc_succ]
    exact_mod_cast (Nat.choose_le_two_pow n (2 * r)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n))

theorem trunc_eq_indicator {r n : ℕ} (h : n ≤ 2 * r) :
    trunc r n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [trunc_succ, Nat.choose_eq_zero_of_lt (show n < 2 * r by omega)]
    simp

variable {ι : Type*}

theorem trunc_prod_le (S : Finset ι) (n : ι → ℕ) (r : ℕ) :
    (∏ i ∈ S, trunc r (n i)) ≤ (2 : ℝ) ^ (∑ i ∈ S, n i) := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun i _ => trunc_nonneg _ _) (fun i _ => trunc_le _ _)

theorem trunc_prod_indicator (S : Finset ι) (n : ι → ℕ) (r : ℕ)
    (h : ∑ i ∈ S, n i ≤ 2 * r) :
    (∏ i ∈ S, trunc r (n i)) = if ∑ i ∈ S, n i = 0 then 1 else 0 := by
  split
  next h0 =>
    exact prod_eq_one fun i hi =>
      by rw [show n i = 0 from Nat.eq_zero_of_le_zero
        ((single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hi).trans h0.le), trunc_zero]
  next h0 =>
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero h0
    refine prod_eq_zero hi ?_
    rw [trunc_eq_indicator ((single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hi).trans h)]
    simp [hne]

/-- The numerator error is zero below the truncation threshold. Above
it a factor of two per hit absorbs the entire product. -/
theorem trunc_prod_error (S : Finset ι) (n : ι → ℕ) (r : ℕ) :
    |(∏ i ∈ S, trunc r (n i)) - (if ∑ i ∈ S, n i = 0 then 1 else 0)|
      ≤ (4 : ℝ) ^ (∑ i ∈ S, n i) / 2 ^ (2 * r) := by
  by_cases h : ∑ i ∈ S, n i ≤ 2 * r
  · rw [trunc_prod_indicator S n r h, sub_self, abs_zero]
    positivity
  have hn : ∑ i ∈ S, n i ≠ 0 := by omega
  rw [ite_eq_right hn, sub_zero, abs_of_nonneg (prod_nonneg fun i _ => trunc_nonneg _ _)]
  refine (trunc_prod_le S n r).trans ?_
  rw [le_div_iff₀ (by positivity), ← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Cylinder
/-! # From cylinder discrepancy to divisor polynomials

A cylinder of modulus Q uses only the coordinates indexed by the
prime divisors of Q. Its discrepancy is at most δ Q. A finite sum
of products of these tests inherits this bound with an explicit
cost obtained by addition and multiplication of moduli. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve

variable {κ V : Type*}

/-- The test only reads the indicated coordinates. -/
def Reads (S : Finset κ) (f : (κ → V) → ℝ) : Prop :=
  ∀ x y, (∀ p ∈ S, x p = y p) → f x = f y

/-- A proof of a finite expansion costing at most c. -/
inductive Expansion (q : κ → ℕ) : ((κ → V) → ℝ) → ℝ → Prop
  | atom (S : Finset κ) (f : (κ → V) → ℝ)
      (hdep : Reads S f) (hbd : ∀ x, |f x| ≤ 1) :
      Expansion q f (∏ p ∈ S, (q p : ℝ))
  | add {f g : (κ → V) → ℝ} {a b : ℝ}
      (hf : Expansion q f a) (hg : Expansion q g b) :
      Expansion q (fun x => f x + g x) (a + b)
  | scale (b : ℝ) {f : (κ → V) → ℝ} {a : ℝ} (hf : Expansion q f a) :
      Expansion q (fun x => b * f x) (|b| * a)
  | mono {f : (κ → V) → ℝ} {a b : ℝ} (hf : Expansion q f a) (hle : a ≤ b) :
      Expansion q f b

namespace Expansion
variable {q : κ → ℕ} {f g : (κ → V) → ℝ} {a b : ℝ}

lemma nonneg (hf : Expansion q f a) : 0 ≤ a := by
  induction hf with
  | atom S f hdep hbd => exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  | add _ _ ih jh => exact add_nonneg ih jh
  | scale _ _ ih => exact mul_nonneg (abs_nonneg _) ih
  | mono _ h ih => exact ih.trans h

lemma one (q : κ → ℕ) : Expansion q (fun _ : κ → V => (1 : ℝ)) 1 := by
  simpa using atom (q := q) ∅ (fun _ : κ → V => (1 : ℝ))
    (fun _ _ _ => rfl) (by simp)

lemma zero (q : κ → ℕ) : Expansion q (fun _ : κ → V => (0 : ℝ)) 0 := by
  simpa using scale (0 : ℝ) (one (V := V) q)

lemma mul_atom (hq : ∀ p, 1 ≤ q p) (hf : Expansion q f a)
    (S : Finset κ) (hdep : Reads S g) (hbd : ∀ x, |g x| ≤ 1) :
    Expansion q (fun x => f x * g x) (a * ∏ p ∈ S, (q p : ℝ)) := by
  classical
  induction hf with
  | atom T f hdep' hbd' =>
    refine (atom (q := q) (T ∪ S) (fun x => f x * g x) ?_ ?_).mono ?_
    · intro x y h
      dsimp only
      rw [hdep' x y (fun i hi => h i (mem_union_left S hi)),
        hdep x y (fun i hi => h i (mem_union_right T hi))]
    · intro x
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hbd' x)).trans (hbd x)
    · rw [← prod_union_inter]
      exact le_mul_of_one_le_right (prod_nonneg fun _ _ => Nat.cast_nonneg _)
        (one_le_prod₀ fun i _ => by exact_mod_cast hq i)
  | add _ _ ih jh =>
    simpa only [add_mul] using ih.add jh
  | scale b _ ih =>
    simpa only [mul_assoc] using ih.scale b
  | mono _ h ih =>
    exact ih.mono (mul_le_mul_of_nonneg_right h (prod_nonneg fun _ _ => Nat.cast_nonneg _))

lemma mul (hq : ∀ p, 1 ≤ q p) (hf : Expansion q f a) (hg : Expansion q g b) :
    Expansion q (fun x => f x * g x) (a * b) := by
  induction hg with
  | atom S g hdep hbd => exact hf.mul_atom hq S hdep hbd
  | add _ _ ih jh => simpa only [mul_add] using ih.add jh
  | scale b _ ih => simpa only [mul_left_comm b, mul_left_comm |b|] using ih.scale b
  | mono _ h ih => exact ih.mono (mul_le_mul_of_nonneg_left h hf.nonneg)

lemma sum {ι : Type*} (S : Finset ι) (f : ι → (κ → V) → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, Expansion q (f i) (a i)) :
    Expansion q (fun x => ∑ i ∈ S, f i x) (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero (V := V) q
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma prod {ι : Type*} (hq : ∀ p, 1 ≤ q p) (S : Finset ι)
    (f : ι → (κ → V) → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, Expansion q (f i) (a i)) :
    Expansion q (fun x => ∏ i ∈ S, f i x) (∏ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one (V := V) q
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact mul hq (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Comparison by testing the two linear functionals on cylinders. -/
lemma compare (hf : Expansion q f a) (A B : ((κ → V) → ℝ) → ℝ)
    (hA : ∀ f g, A (fun x => f x + g x) = A f + A g)
    (hB : ∀ f g, B (fun x => f x + g x) = B f + B g)
    (mA : ∀ (c : ℝ) f, A (fun x => c * f x) = c * A f)
    (mB : ∀ (c : ℝ) f, B (fun x => c * f x) = c * B f)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ S f, Reads S f → (∀ x, |f x| ≤ 1) →
      |A f - B f| ≤ δ * ∏ p ∈ S, (q p : ℝ)) :
    |A f - B f| ≤ δ * a := by
  induction hf with
  | atom S f hdep hbd => exact h S f hdep hbd
  | add hf hg ih jh =>
    rw [hA, hB, add_sub_add_comm, mul_add]
    exact (abs_add_le _ _).trans (add_le_add ih jh)
  | scale c hf ih =>
    rw [mA, mB, ← mul_sub, abs_mul, mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | mono hf hle ih => exact ih.trans (mul_le_mul_of_nonneg_left hle hδ)

end Expansion
end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Model
/-! # The block sieve and its divisor expansion -/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Sieve

variable {κ ι J : Type*} [DecidableEq ι] [Fintype J]

/-- Fraction of residues that avoid the primes of the block in one coordinate. -/
def density (q : κ → ℕ) (B : Finset κ) : ℝ :=
  ∏ p ∈ B, (1 - (q p : ℝ)⁻¹)

lemma density_pos {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p) (B : Finset κ) :
    0 < density q B := by
  refine prod_pos fun p _ => sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)
  exact_mod_cast show 1 < q p from hq p

/-- Number of hits at the vertex i in the block B. -/
def hits (B : Finset κ) (x : κ → Finset ι) (i : ι) : ℕ :=
  (B.filter fun p => i ∈ x p).card

/-- The block product evaluated on a table of divisibility events. -/
def block (q : κ → ℕ) (B : Finset κ) (r : ℕ) (S : Finset ι)
    (x : κ → Finset ι) : ℝ :=
  (density q B ^ S.card)⁻¹ * ∏ i ∈ S, trunc r (hits B x i)

/-- The real majorant on natural arguments. A row uses ordinary divisibility. -/
def majorant (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ) (n : ℕ) : ℝ :=
  ∏ j, (density q (B j))⁻¹ * trunc (r j) ((B j).filter fun p => q p ∣ n).card

lemma majorant_nonneg {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p) (B : J → Finset κ)
    (r : J → ℕ) (n : ℕ) : 0 ≤ majorant q B r n := by
  exact prod_nonneg fun _ _ =>
    mul_nonneg (inv_nonneg.mpr (density_pos hq _).le) (trunc_nonneg _ _)

lemma majorant_eq_of_avoids {q : κ → ℕ} {B : J → Finset κ} (r : J → ℕ) {n : ℕ}
    (h : ∀ j, ∀ p ∈ B j, ¬ q p ∣ n) :
    majorant q B r n = (∏ j, density q (B j))⁻¹ := by
  rw [majorant, ← prod_inv_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [filter_eq_empty_iff.mpr (h j)]
  simp

lemma majorant_prime {q : κ → ℕ} {B : J → Finset κ} (r : J → ℕ)
    (hq : ∀ p, 2 ≤ q p) {n : ℕ} (hn : n.Prime)
    (h : ∀ j, ∀ p ∈ B j, q p < n) :
    majorant q B r n = (∏ j, density q (B j))⁻¹ := by
  apply majorant_eq_of_avoids
  intro j p hp hd
  rcases (Nat.dvd_prime hn).mp hd with h1 | h2
  · have := hq p
    omega
  · exact (h j p hp).ne h2

lemma prod_majorant_eq {q : κ → ℕ} {B : J → Finset κ} {r : J → ℕ}
    (S : Finset ι) (n : ι → ℕ) :
    (∏ i ∈ S, majorant q B r (n i)) =
    ∏ j, block q (B j) (r j) S (fun p => S.filter fun i => q p ∣ n i) := by
  simp only [majorant]
  rw [prod_comm]
  refine prod_congr rfl fun j _ => ?_
  rw [block, prod_mul_distrib, prod_const, inv_pow]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  simp [hits, hi]

/-- The size of a divisor expansion weighted by the modulus of each term. -/
def cost (q : κ → ℕ) (B : Finset κ) (r : ℕ) : ℝ :=
  ∑ a ∈ range (2 * r + 1), ∑ T ∈ B.powersetCard a, ∏ p ∈ T, (q p : ℝ)

lemma cost_nonneg (q : κ → ℕ) (B : Finset κ) (r : ℕ) : 0 ≤ cost q B r :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _

private lemma geom_le {w : ℝ} (hw : 0 ≤ w) (d : ℕ) :
    (∑ a ∈ range (d+1), w ^ a) ≤ (1 + w) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, pow_succ (1+w), pow_succ w]
    have hpow := pow_le_pow_left₀ hw (show w ≤ 1 + w by linarith) d
    have hh := mul_le_mul_of_nonneg_right hpow hw
    linarith

lemma cost_le {q : κ → ℕ} {B : Finset κ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ p ∈ B, (q p : ℝ) ≤ L) (r : ℕ) :
    cost q B r ≤ (1 + B.card * L) ^ (2 * r) := by
  refine le_trans ?_ (geom_le (w := B.card * L) (by positivity) (2*r))
  refine sum_le_sum fun a _ => ?_
  calc
    _ ≤ ∑ _ ∈ B.powersetCard a, L ^ a := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨ht, hcard⟩ := mem_powersetCard.mp hT
      rw [← hcard, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p hp => h p (ht hp))
    _ = ((B.card.choose a : ℕ) : ℝ) * L ^ a := by
      rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow B.card a)
        (pow_nonneg hL _)

lemma hits_choose (B : Finset κ) (x : κ → Finset ι) (i : ι) (a : ℕ) :
    ((hits B x i).choose a : ℝ) =
      ∑ T ∈ B.powersetCard a, if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0 := by
  classical
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hits, ← card_powersetCard]
  congr 2
  ext T
  simp only [mem_filter, mem_powersetCard, subset_iff]
  grind

theorem expansion_trunc (q : κ → ℕ) (B : Finset κ) (r : ℕ) (i : ι) :
    Expansion q (fun x => trunc r (hits B x i)) (cost q B r) := by
  classical
  simp only [trunc, hits_choose, cost]
  refine Expansion.sum _ (fun a x => (-1 : ℝ) ^ a *
    ∑ T ∈ B.powersetCard a, if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0) _ ?_
  intro a _
  have ht : Expansion q
      (fun x : κ → Finset ι => ∑ T ∈ B.powersetCard a, if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0)
      (∑ T ∈ B.powersetCard a, ∏ p ∈ T, (q p : ℝ)) := by
    refine Expansion.sum _ (fun T x => if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0) _ ?_
    intro T _
    refine Expansion.atom T _ ?_ ?_
    · intro x y h
      dsimp only
      have hi : (∀ p ∈ T, i ∈ x p) ↔ ∀ p ∈ T, i ∈ y p :=
        forall_congr' fun p => forall_congr' fun hp => by rw [h p hp]
      simp only [hi]
    · intro x
      split <;> simp
  simpa only [abs_pow, abs_neg, abs_one, one_pow, one_mul] using ht.scale ((-1 : ℝ)^a)

theorem expansion_block {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p)
    (B : Finset κ) (r : ℕ) (S : Finset ι) :
    Expansion q (block q B r S) ((density q B ^ S.card)⁻¹ * cost q B r ^ S.card) := by
  have he := Expansion.prod (q := q) (fun p => (show 1 ≤ 2 by decide).trans (hq p)) S
    (fun i x => trunc r (hits B x i)) (fun _ => cost q B r)
    (fun i _ => expansion_trunc q B r i)
  have hp := density_pos hq B
  unfold block
  simpa only [prod_const, abs_of_pos (show 0 < (density q B ^ S.card)⁻¹ by positivity)]
    using he.scale ((density q B ^ S.card)⁻¹)

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Local
/-! # One prime in the independent residue experiment

A first and a second moment for the number of hits suffice.
No independence between three or more forms is required. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.Sieve
variable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]

def hit (i : ι) (A : Finset ι) : ℝ := if i ∈ A then 1 else 0

def number (S A : Finset ι) : ℕ := (S.filter fun i => i ∈ A).card

def miss (S A : Finset ι) : ℝ := if number S A = 0 then 1 else 0

lemma number_le (S A : Finset ι) : number S A ≤ S.card := card_filter_le _ _

lemma number_eq (S A : Finset ι) : (number S A : ℝ) = ∑ i ∈ S, hit i A := by
  unfold number hit
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma number_insert {i : ι} {S : Finset ι} (hi : i ∉ S) (A : Finset ι) :
    (number (insert i S) A : ℝ) = hit i A + number S A := by
  rw [number_eq, sum_insert hi, number_eq]

lemma hit_sq (i : ι) (A : Finset ι) : hit i A ^ 2 = hit i A := by
  unfold hit
  split <;> simp

lemma miss_bounds (S A : Finset ι) :
    1 - (number S A : ℝ) ≤ miss S A ∧
    miss S A ≤ 1 - (number S A : ℝ) + number S A * ((number S A : ℝ) - 1) := by
  unfold miss
  cases number S A with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.cast_succ]
    constructor
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · nlinarith [sq_nonneg (n : ℝ)]

lemma bernoulli_bounds {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (n : ℕ) :
    1 - n * u ≤ (1-u)^n ∧ (1-u)^n ≤ 1 - n * u + (n : ℝ)^2 * u^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := sub_nonneg.mpr hu'
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ih.1 h, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (sq_nonneg u)]
    · have hn := Nat.cast_nonneg (α := ℝ) n
      nlinarith [mul_le_mul_of_nonneg_right ih.2 h,
        mul_nonneg (sq_nonneg (n : ℝ)) (pow_nonneg hu 3), mul_nonneg hn (sq_nonneg u),
        sq_nonneg u]

section
variable {S : Finset ι} {X : Ω → Finset ι} {u : ℝ}

lemma expect_number (h1 : ∀ i ∈ S, (𝔼 x, hit i (X x)) = u) :
    (𝔼 x, (number S (X x) : ℝ)) = S.card * u := by
  simp only [number_eq]
  rw [expect_sum_comm]
  exact (sum_congr rfl h1).trans (by rw [sum_const, nsmul_eq_mul])

lemma expect_number_pairs (h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (𝔼 x, hit i (X x) * hit j (X x)) = u ^ 2) :
    (𝔼 x, (number S (X x) : ℝ) * ((number S (X x) : ℝ) - 1)) =
      S.card * ((S.card : ℝ) - 1) * u ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [number]
  | @insert i S hi ih =>
    have hp : (𝔼 x, hit i (X x) * (number S (X x) : ℝ)) = S.card * u ^ 2 := by
      simp only [number_eq, mul_sum]
      rw [expect_sum_comm]
      have hij : ∀ j ∈ S, (𝔼 x, hit i (X x) * hit j (X x)) = u ^ 2 :=
        fun j hj => h2 i (mem_insert_self _ _) j (mem_insert_of_mem hj)
          (fun h => hi (h.symm ▸ hj))
      rw [sum_congr rfl hij, sum_const, nsmul_eq_mul]
    have he (x : Ω) :
        (number (insert i S) (X x) : ℝ) * ((number (insert i S) (X x) : ℝ) - 1) =
        number S (X x) * ((number S (X x) : ℝ) - 1) +
          2 * (hit i (X x) * number S (X x)) := by
      rw [number_insert hi]
      nlinarith [hit_sq i (X x)]
    simp only [he]
    rw [expect_add_distrib, ← mul_expect, hp, ih, card_insert_of_notMem hi, Nat.cast_succ]
    · ring
    · exact fun j hj k hk => h2 j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)

variable [Nonempty Ω]

theorem miss_error (hu : 0 ≤ u) (hu' : u ≤ 1) (h1 : ∀ i ∈ S, (𝔼 x, hit i (X x)) = u)
    (h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (𝔼 x, hit i (X x) * hit j (X x)) = u ^ 2) :
    |(𝔼 x, miss S (X x)) - (1-u)^S.card| ≤ (S.card : ℝ)^2 * u^2 := by
  have hle := expect_le_expect (s := univ) fun x _ => (miss_bounds S (X x)).1
  have hge := expect_le_expect (s := univ) fun x _ => (miss_bounds S (X x)).2
  rw [expect_sub_distrib, Fintype.expect_const, expect_number h1] at hle
  rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    expect_number h1, expect_number_pairs h2] at hge
  obtain ⟨hl, hr⟩ := bernoulli_bounds hu hu' S.card
  rw [abs_le]
  constructor
  · linarith
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (sq_nonneg u)]

theorem exponential_moment (h1 : ∀ i ∈ S, (𝔼 x, hit i (X x)) = u) :
    (𝔼 x, (4 : ℝ) ^ number S (X x)) ≤ 1 + 4 ^ S.card * (S.card * u) := by
  rw [← expect_number h1, mul_expect, ← Fintype.expect_const (ι := Ω) (1 : ℝ),
    ← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases h : number S (X x) = 0
  · simp [h]
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (number_le S (X x))
  have hn : (1 : ℝ) ≤ number S (X x) := by exact_mod_cast Nat.pos_of_ne_zero h
  exact hpow.trans ((le_mul_of_one_le_right (by positivity) hn).trans
    (le_add_of_nonneg_left zero_le_one))

end
end ArrayChowla.Sieve
end
end
