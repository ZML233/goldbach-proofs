import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Conjectures.TriangleLogSaving.Pv06.SmoothFourier

namespace Conjectures.TriangleLogSaving.Pv06

open Finset Real MeasureTheory
open scoped BigOperators ArithmeticFunction

noncomputable section

/-- Complex Möbius twist `∑_{d ∣ n} μ(d) exp(i θ log d)`. -/
def mobiusTwist (n : ℕ) (θ : ℝ) : ℂ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) *
    Complex.exp (Complex.I * ((θ * Real.log (d : ℝ) : ℝ) : ℂ))

/-- Pointwise prime weight `min 4 (θ log p)^2`. -/
def primeWeight (θ : ℝ) (p : ℕ) : ℝ :=
  min (4 : ℝ) ((θ * Real.log (p : ℝ)) ^ 2)

/-- Product of prime weights over `n.primeFactors`. -/
def weightProd (θ : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, primeWeight θ p

lemma primeWeight_nonneg (θ : ℝ) (p : ℕ) : 0 ≤ primeWeight θ p :=
  le_min (by norm_num) (sq_nonneg _)

lemma weightProd_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ weightProd θ n :=
  Finset.prod_nonneg (fun p _ => primeWeight_nonneg θ p)

private lemma prod_le_prod_nn {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have ha : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul ha hs hs0 (ha0.trans ha)

lemma norm_one_sub_exp_I_sq_le (α : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (α : ℂ))‖ ^ 2 ≤ min (4 : ℝ) (α ^ 2) := by
  have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * (α : ℂ))‖ ^ 2 =
      4 * Real.sin (α / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) - Complex.exp (Complex.I * (α : ℂ))).re = 1 - Real.cos α := by
      rw [Complex.sub_re, Complex.one_re, mul_comm Complex.I (α : ℂ), Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) - Complex.exp (Complex.I * (α : ℂ))).im = -Real.sin α := by
      rw [Complex.sub_im, Complex.one_im, mul_comm Complex.I (α : ℂ), Complex.exp_ofReal_mul_I_im]
      ring
    rw [hre, him]
    have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (α / 2)
      rw [show 2 * (α / 2) = α by ring] at h1
      have h2 := Real.sin_sq_add_cos_sq (α / 2)
      nlinarith
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith
  rw [hsq]
  refine le_min ?_ ?_
  · have h1 : Real.sin (α / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one (α / 2)
    linarith
  · have h1 : |Real.sin (α / 2)| ≤ |α / 2| := Real.abs_sin_le_abs
    have h2 : Real.sin (α / 2) ^ 2 ≤ (α / 2) ^ 2 := by
      have := sq_le_sq.mpr h1
      exact this
    nlinarith

/-- Multiplicativity of `mobiusTwist` on coprime positive integers. -/
lemma mobiusTwist_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) (θ : ℝ) :
    mobiusTwist (a * b) θ = mobiusTwist a θ * mobiusTwist b θ := by
  unfold mobiusTwist
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun d hd => (Nat.gcd d a, Nat.gcd d b)) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right d a, ha⟩, ⟨Nat.gcd_dvd_right d b, hb⟩⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 : d₁ ∣ a * b := (Nat.mem_divisors.mp hd₁).1
    have h2 : d₂ ∣ a * b := (Nat.mem_divisors.mp hd₂).1
    have hmul₁ : Nat.gcd d₁ a * Nat.gcd d₁ b = d₁ := by
      rw [← hcop.gcd_mul d₁, Nat.gcd_eq_left h1]
    have hmul₂ : Nat.gcd d₂ a * Nat.gcd d₂ b = d₂ := by
      rw [← hcop.gcd_mul d₂, Nat.gcd_eq_left h2]
    have hg1 : Nat.gcd d₁ a = Nat.gcd d₂ a := congrArg Prod.fst heq
    have hg2 : Nat.gcd d₁ b = Nat.gcd d₂ b := congrArg Prod.snd heq
    rw [← hmul₁, ← hmul₂, hg1, hg2]
  · intro p hp
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    refine ⟨p.1 * p.2, Nat.mem_divisors.mpr ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero ha hb⟩, ?_⟩
    have hcop_2a : Nat.Coprime p.2 a := hcop.symm.coprime_dvd_left hp.2.1
    have hcop_1b : Nat.Coprime p.1 b := hcop.coprime_dvd_left hp.1.1
    ext
    · dsimp only
      rw [hcop_2a.gcd_mul_right_cancel p.1, Nat.gcd_eq_left hp.1.1]
    · dsimp only
      rw [hcop_1b.gcd_mul_left_cancel p.2, Nat.gcd_eq_left hp.2.1]
  · intro d hd
    have h1 : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    have hd_pos : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos h1 (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)))
    have hmul : Nat.gcd d a * Nat.gcd d b = d := by
      rw [← hcop.gcd_mul d, Nat.gcd_eq_left h1]
    have hcop_g : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
    have hga_pos : Nat.gcd d a ≠ 0 := left_ne_zero_of_mul (by rwa [hmul])
    have hgb_pos : Nat.gcd d b ≠ 0 := right_ne_zero_of_mul (by rwa [hmul])
    have hmu : (ArithmeticFunction.moebius d : ℂ) =
        (ArithmeticFunction.moebius (Nat.gcd d a) : ℂ) * (ArithmeticFunction.moebius (Nat.gcd d b) : ℂ) := by
      conv_lhs => rw [← hmul]
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_g
    have hlog : Real.log (d : ℝ) = Real.log (Nat.gcd d a : ℝ) + Real.log (Nat.gcd d b : ℝ) := by
      conv_lhs => rw [← hmul]
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hga_pos) (by exact_mod_cast hgb_pos)]
    rw [hmu, hlog]
    have hexp : Complex.exp (Complex.I * ((θ * (Real.log (Nat.gcd d a : ℝ) + Real.log (Nat.gcd d b : ℝ)) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((θ * Real.log (Nat.gcd d a : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((θ * Real.log (Nat.gcd d b : ℝ) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp]
    ring

/-- On a prime power `p^k` (`k ≥ 1`), `mobiusTwist (p^k) θ = 1 - exp(i θ log p)`. -/
lemma mobiusTwist_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (θ : ℝ) :
    mobiusTwist (p ^ k) θ = 1 - Complex.exp (Complex.I * ((θ * Real.log (p : ℝ) : ℝ) : ℂ)) := by
  unfold mobiusTwist
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ']
  simp only [Function.Embedding.coeFn_mk, pow_zero, Nat.cast_one, Real.log_one, mul_zero,
    Complex.ofReal_zero, Complex.exp_zero, mul_one, ArithmeticFunction.moebius_apply_one, Int.cast_one]
  rw [Finset.sum_range_succ']
  simp only [zero_add, pow_one,
    ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  have hrest : ∑ x ∈ Finset.range m,
      (ArithmeticFunction.moebius (p ^ (x + 1 + 1)) : ℂ) *
        Complex.exp (Complex.I * ((θ * Real.log ((p ^ (x + 1 + 1) : ℕ) : ℝ) : ℝ) : ℂ)) = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    have hnsq : ¬ Squarefree (p ^ (x + 1 + 1)) := by
      intro hsq
      have hdvd : p * p ∣ p ^ (x + 1 + 1) := by
        rw [← sq]
        exact pow_dvd_pow p (by omega)
      exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hdvd))
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    simp
  rw [hrest, zero_add]
  ring

/-- Euler product formula for `mobiusTwist n θ` when `n ≥ 1`. -/
lemma mobiusTwist_eq_prod {n : ℕ} (hn : n ≠ 0) (θ : ℝ) :
    mobiusTwist n θ = ∏ p ∈ n.primeFactors,
      (1 - Complex.exp (Complex.I * ((θ * Real.log (p : ℝ) : ℝ) : ℂ))) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hn
  | one =>
      simp [mobiusTwist]
  | prime_pow p k hp hk =>
      rw [mobiusTwist_prime_pow hp hk θ, Nat.primeFactors_pow p (by omega), hp.primeFactors]
      simp
  | coprime a b ha hb hcop iha ihb =>
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      rw [mobiusTwist_mul_coprime ha0 hb0 hcop θ, iha ha0, ihb hb0,
        hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]

/-- Norm-squared bound `‖mobiusTwist n θ‖^2 ≤ weightProd θ n` for `n ≥ 1`. -/
lemma norm_mobiusTwist_sq_le {n : ℕ} (hn : n ≠ 0) (θ : ℝ) :
    ‖mobiusTwist n θ‖ ^ 2 ≤ weightProd θ n := by
  rw [mobiusTwist_eq_prod hn θ, norm_prod, ← Finset.prod_pow]
  unfold weightProd primeWeight
  refine prod_le_prod_nn (fun _ _ => sq_nonneg _) (fun p _ => ?_)
  exact norm_one_sub_exp_I_sq_le (θ * Real.log (p : ℝ))

/-- Elementary bound `∑_{k=2}^D (1 / p^k) ≤ 2 / p^2` for `p ≥ 2`. -/
lemma sum_inv_pow_ge_two_le {p : ℕ} (hp : 2 ≤ p) (D : ℕ) :
    ∑ k ∈ Finset.Icc 2 D, (1 : ℝ) / (p : ℝ) ^ k ≤ 2 / (p : ℝ) ^ 2 := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have h1 : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((1 : ℝ) / (p : ℝ)) ^ j ≤ 2 := by
    intro m
    have hgeom := geom_sum_eq (x := (1 : ℝ) / (p : ℝ)) (by
      intro h; have : (p : ℝ) = 1 := by field_simp at h; linarith
      linarith) m
    rw [hgeom]
    have hnum : ((1 : ℝ) / (p : ℝ)) ^ m - 1 ≥ -1 := by
      have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ m := by positivity
      linarith
    have hden : (1 : ℝ) / (p : ℝ) - 1 ≤ -(1 / 2 : ℝ) := by
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpR
      linarith
    rw [div_le_iff_of_neg (by linarith)]
    linarith
  by_cases hD : D < 2
  · have hemp : Finset.Icc 2 D = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hshift : ∑ k ∈ Finset.Icc 2 D, (1 : ℝ) / (p : ℝ) ^ k =
        (1 / (p : ℝ) ^ 2) * ∑ j ∈ Finset.range (D - 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hk2 : k = 2 + (k - 2) := by omega
        conv_lhs => rw [hk2, pow_add]
        rw [one_div_pow]
        ring
    rw [hshift]
    calc (1 / (p : ℝ) ^ 2) * ∑ j ∈ Finset.range (D - 1), ((1 : ℝ) / (p : ℝ)) ^ j
        ≤ (1 / (p : ℝ) ^ 2) * 2 := mul_le_mul_of_nonneg_left (h1 (D - 1)) (by positivity)
      _ = 2 / (p : ℝ) ^ 2 := by ring

/-- Elementary bound `∑_{k=1}^D (1 / p^k) ≤ 2 / p` for `p ≥ 2`. -/
lemma sum_inv_pow_ge_one_le {p : ℕ} (hp : 2 ≤ p) (D : ℕ) :
    ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (p : ℝ) ^ k ≤ 2 / (p : ℝ) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  by_cases hD : D = 0
  · simp [hD]; positivity
  · have hsplit : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h2 := sum_inv_pow_ge_two_le hp D
    have h2p : 2 / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hp0]
      nlinarith
    simp only [pow_one]
    linarith [show (2 : ℝ) / (p : ℝ) = 1 / (p : ℝ) + 1 / (p : ℝ) by ring]

/-- Elementary prime-squared sum bound `∑_{p ∈ Icc 1 D, p.Prime} (log p)^2 / p^2 ≤ C`. -/
lemma sum_prime_log_sq_div_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ,
      ∑ p ∈ (Finset.Icc 1 D).filter Nat.Prime, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ^ 2 ≤ C := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine ⟨16 * (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) + 1, by
    have : 0 ≤ ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := tsum_nonneg (fun _ => by positivity)
    linarith, ?_⟩
  intro D
  have hle_all : ∑ p ∈ (Finset.Icc 1 D).filter Nat.Prime, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 D, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have hterm : ∀ n ∈ Finset.Icc 1 D,
      (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 ≤ 16 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 (1 / 4 : ℝ))
      rw [Real.log_rpow hn0] at h1
      linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hsq : (Real.log (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 := pow_le_pow_left₀ hlog_nn hlog 2
      have h2 : (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn0.le]
        norm_num
      linarith
    have hpow : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 2 = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [div_eq_iff (by positivity)]
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
      norm_num
    calc (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2
        ≤ (16 * (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = 16 * ((n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 2) := by ring
      _ = 16 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [hpow]
  calc ∑ p ∈ (Finset.Icc 1 D).filter Nat.Prime, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 D, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := hle_all
    _ ≤ ∑ n ∈ Finset.Icc 1 D, 16 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := Finset.sum_le_sum hterm
    _ = 16 * ∑ n ∈ Finset.Icc 1 D, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ 16 * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun _ _ => by positivity)) (by norm_num)
    _ ≤ 16 * (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) + 1 := by linarith

/-- Finite Euler product upper bound: `∑_{r ∈ Icc 1 D} weightProd θ r / r ≤ ∏_{p ≤ D, prime} (1 + 2 * primeWeight θ p / p)`. -/
lemma sum_weightProd_div_le_euler (θ : ℝ) (D : ℕ) :
    ∑ r ∈ Finset.Icc 1 D, weightProd θ r / (r : ℝ) ≤
      ∏ p ∈ (Finset.Icc 1 D).filter Nat.Prime, (1 + 2 * primeWeight θ p / (p : ℝ)) := by
  let P := (Finset.Icc 1 D).filter Nat.Prime
  have hprod_ge : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ r ∈ (Finset.Icc 1 D).filter (fun r => r.primeFactors ⊆ S), weightProd θ r / (r : ℝ) ≤
        ∏ p ∈ S, (1 + primeWeight θ p * ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (p : ℝ) ^ k) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        rw [Finset.prod_empty]
        have hsub : (Finset.Icc 1 D).filter (fun r => r.primeFactors ⊆ ∅) ⊆ {1} := by
          intro r hr
          rw [Finset.mem_filter, Finset.mem_Icc] at hr
          rw [Finset.mem_singleton]
          have hemp : r.primeFactors = ∅ := Finset.subset_empty.mp hr.2
          by_contra hr1
          have hgt : 2 ≤ r := by omega
          obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
          have hmem : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty p hmem
        calc ∑ r ∈ (Finset.Icc 1 D).filter (fun r => r.primeFactors ⊆ ∅), weightProd θ r / (r : ℝ)
            ≤ ∑ r ∈ ({1} : Finset ℕ), weightProd θ r / (r : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => div_nonneg (weightProd_nonneg θ r) (Nat.cast_nonneg r))
          _ = 1 := by simp [weightProd]
    | @insert p S hpS ih =>
        intro hprim
        have hp : p.Prime := hprim p (Finset.mem_insert_self p S)
        have hS : ∀ q ∈ S, q.Prime := fun q hq => hprim q (Finset.mem_insert_of_mem hq)
        rw [Finset.prod_insert hpS]
        let A := (Finset.Icc 1 D).filter (fun r => r.primeFactors ⊆ insert p S)
        let A0 := (Finset.Icc 1 D).filter (fun r => r.primeFactors ⊆ S)
        have hsplit : ∑ r ∈ A, weightProd θ r / (r : ℝ) =
            (∑ r ∈ A.filter (fun r => ¬ p ∣ r), weightProd θ r / (r : ℝ)) +
            (∑ r ∈ A.filter (fun r => p ∣ r), weightProd θ r / (r : ℝ)) :=
          (Finset.sum_filter_add_sum_filter_not A (fun r => ¬ p ∣ r) _).symm.trans (by
            congr 1; apply Finset.sum_congr (by ext r; simp) (fun _ _ => rfl))
        have hA0_sub : A.filter (fun r => ¬ p ∣ r) ⊆ A0 := by
          intro r hr
          rw [Finset.mem_filter] at hr
          rw [Finset.mem_filter] at hr ⊢
          refine ⟨hr.1.1, fun q hq => ?_⟩
          have hq' := hr.1.2 hq
          rcases Finset.mem_insert.mp hq' with rfl | hqS
          · exact absurd (Nat.dvd_of_mem_primeFactors hq) hr.2
          · exact hqS
        have hpart0 : ∑ r ∈ A.filter (fun r => ¬ p ∣ r), weightProd θ r / (r : ℝ) ≤
            ∑ r ∈ A0, weightProd θ r / (r : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hA0_sub (fun r _ _ => div_nonneg (weightProd_nonneg θ r) (Nat.cast_nonneg r))
        have hpart1 : ∑ r ∈ A.filter (fun r => p ∣ r), weightProd θ r / (r : ℝ) ≤
            (primeWeight θ p * ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (p : ℝ) ^ k) *
              ∑ m ∈ A0, weightProd θ m / (m : ℝ) := by
          have hrhs_eq : (primeWeight θ p * ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (p : ℝ) ^ k) *
              ∑ m ∈ A0, weightProd θ m / (m : ℝ) =
              ∑ x ∈ Finset.Icc 1 D ×ˢ A0,
                primeWeight θ p * ((1 : ℝ) / (p : ℝ) ^ x.1) * (weightProd θ x.2 / (x.2 : ℝ)) := by
            rw [Finset.mul_sum (s := Finset.Icc 1 D), Finset.sum_mul, Finset.sum_product]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum]
          rw [hrhs_eq]
          let f : ℕ → ℕ × ℕ := fun r => (r.factorization p, r / p ^ (r.factorization p))
          have hmap : ∀ r ∈ A.filter (fun r => p ∣ r), f r ∈ Finset.Icc 1 D ×ˢ A0 := by
            intro r hr
            rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hr
            have hr0 : r ≠ 0 := by omega
            have hk1 : 1 ≤ r.factorization p := Nat.Prime.factorization_pos_of_dvd hp hr0 hr.2
            have hpk_dvd : p ^ (r.factorization p) ∣ r := Nat.ordProj_dvd r p
            have hpk_le : p ^ (r.factorization p) ≤ r := Nat.le_of_dvd (by omega) hpk_dvd
            have hk_le : r.factorization p ≤ D := by
              have h1 : r.factorization p < 2 ^ (r.factorization p) := Nat.lt_two_pow_self
              have h2 : 2 ^ (r.factorization p) ≤ p ^ (r.factorization p) := Nat.pow_le_pow_left hp.two_le _
              omega
            let m := r / p ^ (r.factorization p)
            have hm_mul : p ^ (r.factorization p) * m = r := Nat.mul_div_cancel' hpk_dvd
            have hm_pos : 1 ≤ m := Nat.div_pos hpk_le (pow_pos hp.pos _)
            have hm_le : m ≤ D := by
              have : m ≤ r := Nat.div_le_self r _
              omega
            have hnotp : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hr0
            have hm_pf : m.primeFactors ⊆ S := by
              intro q hq
              have hqdvd : q ∣ r := dvd_trans (Nat.dvd_of_mem_primeFactors hq) ⟨p ^ (r.factorization p), by linarith⟩
              have hqr : q ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hqdvd, hr0⟩
              rcases Finset.mem_insert.mp (hr.1.2 hqr) with rfl | hqS
              · exact absurd (Nat.dvd_of_mem_primeFactors hq) hnotp
              · exact hqS
            exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_pf⟩⟩
          have hinj : Set.InjOn f (A.filter (fun r => p ∣ r) : Set ℕ) := by
            intro r₁ hr₁ r₂ hr₂ heq
            have hr₁' := Finset.mem_coe.mp hr₁
            have hr₂' := Finset.mem_coe.mp hr₂
            have hk : r₁.factorization p = r₂.factorization p := congrArg Prod.fst heq
            have hm : r₁ / p ^ (r₁.factorization p) = r₂ / p ^ (r₂.factorization p) := congrArg Prod.snd heq
            have h1 : p ^ (r₁.factorization p) * (r₁ / p ^ (r₁.factorization p)) = r₁ := Nat.mul_div_cancel' (Nat.ordProj_dvd r₁ p)
            have h2 : p ^ (r₂.factorization p) * (r₂ / p ^ (r₂.factorization p)) = r₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd r₂ p)
            rw [← h1, ← h2, hm, hk]
          have hval : ∀ r ∈ A.filter (fun r => p ∣ r),
              weightProd θ r / (r : ℝ) =
                primeWeight θ p * ((1 : ℝ) / (p : ℝ) ^ (f r).1) * (weightProd θ (f r).2 / ((f r).2 : ℝ)) := by
            intro r hr
            rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hr
            have hr0 : r ≠ 0 := by omega
            have hk1 : 1 ≤ r.factorization p := Nat.Prime.factorization_pos_of_dvd hp hr0 hr.2
            let k := r.factorization p
            let m := r / p ^ k
            have hpk_dvd : p ^ k ∣ r := Nat.ordProj_dvd r p
            have hmul : p ^ k * m = r := Nat.mul_div_cancel' hpk_dvd
            have hnotp : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hr0
            have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
            have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hnotp).pow_left k
            have hpf : r.primeFactors = insert p m.primeFactors := by
              rw [← hmul, hcop.primeFactors_mul,
                Nat.primeFactors_pow p (by omega), hp.primeFactors]
              ext q; simp
            have hp_notm : p ∉ m.primeFactors := fun h => hnotp (Nat.dvd_of_mem_primeFactors h)
            have hw : weightProd θ r = primeWeight θ p * weightProd θ m := by
              unfold weightProd
              rw [hpf, Finset.prod_insert hp_notm]
            have hrR : (r : ℝ) = (p : ℝ) ^ k * (m : ℝ) := by
              rw [← hmul]; push_cast; ring
            change weightProd θ r / (r : ℝ) = primeWeight θ p * (1 / (p : ℝ) ^ k) * (weightProd θ m / (m : ℝ))
            rw [hw, hrR]
            ring
          let G : ℕ × ℕ → ℝ := fun x => primeWeight θ p * ((1 : ℝ) / (p : ℝ) ^ x.1) * (weightProd θ x.2 / (x.2 : ℝ))
          calc ∑ r ∈ A.filter (fun r => p ∣ r), weightProd θ r / (r : ℝ)
              = ∑ r ∈ A.filter (fun r => p ∣ r), G (f r) :=
                Finset.sum_congr rfl hval
            _ = ∑ x ∈ (A.filter (fun r => p ∣ r)).image f, G x :=
                (Finset.sum_image (f := G) (fun a ha b hb h => hinj ha hb h)).symm
            _ ≤ ∑ x ∈ Finset.Icc 1 D ×ˢ A0, G x :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
                  (fun x _ _ => mul_nonneg (mul_nonneg (primeWeight_nonneg θ p) (by positivity))
                    (div_nonneg (weightProd_nonneg θ x.2) (Nat.cast_nonneg x.2)))
        have htot : ∑ r ∈ A, weightProd θ r / (r : ℝ) ≤
            (1 + primeWeight θ p * ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (p : ℝ) ^ k) *
              ∑ m ∈ A0, weightProd θ m / (m : ℝ) := by
          rw [hsplit]; linarith
        exact htot.trans (mul_le_mul_of_nonneg_left (ih hS)
          (add_nonneg zero_le_one (mul_nonneg (primeWeight_nonneg θ p)
            (Finset.sum_nonneg (fun _ _ => by positivity)))))
  have hall : (Finset.Icc 1 D).filter (fun r => r.primeFactors ⊆ P) = Finset.Icc 1 D := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    intro hr p hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hprim := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    exact ⟨⟨hprim.one_lt.le, (Nat.le_of_dvd (by omega) hdvd).trans hr.2⟩, hprim⟩
  have h1 := hprod_ge P (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [hall] at h1
  refine h1.trans (prod_le_prod_nn ?_ ?_)
  · intro p _
    exact add_nonneg zero_le_one (mul_nonneg (primeWeight_nonneg θ p) (Finset.sum_nonneg (fun _ _ => by positivity)))
  · intro p hp
    have hprim : p.Prime := (Finset.mem_filter.mp hp).2
    have hsum_le := sum_inv_pow_ge_one_le hprim.two_le D
    have hw_nn := primeWeight_nonneg θ p
    have hmul : primeWeight θ p * ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (p : ℝ) ^ k ≤ 2 * primeWeight θ p / (p : ℝ) := by
      calc primeWeight θ p * ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (p : ℝ) ^ k
          ≤ primeWeight θ p * (2 / (p : ℝ)) := mul_le_mul_of_nonneg_left hsum_le hw_nn
        _ = 2 * primeWeight θ p / (p : ℝ) := by ring
    linarith

/-- Dyadic prime block bound via `Chebyshev.theta_le_log4_mul_x`:
`∑_{2^j ≤ p < 2^(j+1), p.Prime} (log p) / p ≤ 4 * log 2`. -/
lemma dyadic_prime_log_div_le (j : ℕ) :
    ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      4 * Real.log 2 := by
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hle : ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      (1 / (2 : ℝ) ^ j) * ∑ p ∈ (Finset.Icc 1 (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 / (2 : ℝ) ^ j) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          rw [Finset.mem_filter, Finset.mem_Ico] at hp
          have hp_ge : (2 : ℝ) ^ j ≤ (p : ℝ) := by exact_mod_cast hp.1.1
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left hlog_nn h2j_pos hp_ge
      _ ≤ ∑ p ∈ (Finset.Icc 1 (2 ^ (j + 1))).filter Nat.Prime, (1 / (2 : ℝ) ^ j) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
          · rw [Finset.mem_filter, Finset.mem_Ico] at hp
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨hp.2.one_lt.le, hp.1.2.le⟩, hp.2⟩
          · rw [Finset.mem_filter] at hp
            exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le))
  have hth := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) by positivity)
  have hth_eq : Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) =
      ∑ p ∈ (Finset.Icc 1 (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨hp.one_lt.le, h2⟩, hp⟩
    · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨Nat.zero_le p, h2⟩, hp⟩
  rw [hth_eq] at hth
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  calc ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
      ≤ (1 / (2 : ℝ) ^ j) * (Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ)) :=
        hle.trans (mul_le_mul_of_nonneg_left hth (by positivity))
    _ = 4 * Real.log 2 := by
        rw [hlog4]; push_cast; rw [pow_succ]; field_simp [h2j_pos.ne']; ring

/-- Elementary harmonic tail bound: for `1 ≤ a ≤ b`, `∑_{j ∈ Icc a b} 1 / j ≤ 1 + log (b / a)`. -/
lemma sum_inv_Icc_le_one_add_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log ((b : ℝ) / (a : ℝ)) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  induction b, hab using Nat.le_induction with
  | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, div_self ha0.ne', Real.log_one, add_zero]
      exact div_le_one_of_le₀ (by exact_mod_cast ha) ha0.le
  | succ k hak ih =>
      have hsplit : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1 hk0)
        have heq : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk0.ne', hk1.ne']; ring
        linarith
      have hlog_add : Real.log (((k + 1 : ℕ) : ℝ) / (a : ℝ)) =
          Real.log ((k : ℝ) / (a : ℝ)) + Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [← Real.log_mul (div_pos hk0 ha0).ne' (div_pos hk1 hk0).ne']
        congr 1; field_simp [hk0.ne', ha0.ne']
      linarith

/-- Uniform exponential bound on the Euler product for `θ = ± 2π u / L`. -/
lemma sum_weightProd_div_le_poly {T : ℝ} (hT : 3 ≤ T) {D : ℕ} (hD : (D : ℝ) ≤ T) (u : ℝ) (s : ℝ)
    (hs : |s| = 1) :
    let L := Real.log T
    let θ := s * (2 * Real.pi * u / L)
    ∑ r ∈ Finset.Icc 1 D, weightProd θ r / (r : ℝ) ≤
      Real.exp 2000 * (1 + |u|) ^ 32 := by
  intro L θ
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (sum_weightProd_div_le_euler θ D).trans ?_
  have hexp_prod : ∏ p ∈ (Finset.Icc 1 D).filter Nat.Prime, (1 + 2 * primeWeight θ p / (p : ℝ)) ≤
      Real.exp (∑ p ∈ (Finset.Icc 1 D).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ)) := by
    rw [Real.exp_sum]
    refine prod_le_prod_nn ?_ ?_
    · intro p _
      exact add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (primeWeight_nonneg θ p)) (Nat.cast_nonneg p))
    · intro p _
      linarith [Real.add_one_le_exp (2 * primeWeight θ p / (p : ℝ))]
  refine hexp_prod.trans ?_
  have hrhs : Real.exp 2000 * (1 + |u|) ^ 32 = Real.exp (2000 + 32 * Real.log (1 + |u|)) := by
    rw [Real.exp_add, show 32 * Real.log (1 + |u|) = Real.log ((1 + |u|) ^ 32) by
      rw [Real.log_pow]; ring, Real.exp_log (by positivity)]
  rw [hrhs]
  apply Real.exp_le_exp.mpr
  -- Group primes `p ≤ D` by `j = Nat.log 2 p ∈ Icc 1 J_max` where `J_max = Nat.log 2 D`.
  let J_max := Nat.log 2 D
  let J_cut := ⌊L / ((1 + |u|) * Real.log 2)⌋₊
  have hprime_cover : (Finset.Icc 1 D).filter Nat.Prime ⊆
      (Finset.Icc 1 J_max).biUnion (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 p, Finset.mem_Icc.mpr ⟨?_, Nat.log_mono_right hp.1.2⟩, ?_⟩
    · have h2p : 2 ^ 1 ≤ p := by simpa using hp.2.two_le
      exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h2p
    · rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.pow_log_le_self 2 hp.2.ne_zero, Nat.lt_pow_succ_log_self (by norm_num) p⟩, hp.2⟩
  have hsum_dyadic : ∑ p ∈ (Finset.Icc 1 D).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 J_max,
        ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ) := by
    calc ∑ p ∈ (Finset.Icc 1 D).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 J_max).biUnion (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime),
            2 * primeWeight θ p / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hprime_cover (fun p _ _ =>
            div_nonneg (mul_nonneg (by norm_num) (primeWeight_nonneg θ p)) (Nat.cast_nonneg p))
      _ = ∑ j ∈ Finset.Icc 1 J_max,
            ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ) := by
          refine Finset.sum_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr (fun p hpi hpj => ?_))
          rw [Finset.mem_filter, Finset.mem_Ico] at hpi hpj
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
            omega
          · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
            omega
  -- Split `j ∈ Icc 1 J_max` into `j ≤ J_cut` and `J_cut < j`.
  have hsplit_j : ∑ j ∈ Finset.Icc 1 J_max,
        ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ) =
      (∑ j ∈ (Finset.Icc 1 J_max).filter (fun j => j ≤ J_cut),
        ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ)) +
      (∑ j ∈ (Finset.Icc 1 J_max).filter (fun j => ¬ j ≤ J_cut),
        ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Low blocks `j ≤ J_cut`: each block ≤ `16 * θ^2 * (log 2)^2 * j`, sum ≤ `16 * θ^2 * (log 2)^2 * J_cut^2 ≤ 16 * 4π^2 ≤ 1000`.
  have hlow_block : ∀ j : ℕ, 1 ≤ j →
      ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ) ≤
        16 * θ ^ 2 * (Real.log 2) ^ 2 * (j : ℝ) := by
    intro j hj
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hpt : ∀ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
        2 * primeWeight θ p / (p : ℝ) ≤
          (4 * θ ^ 2 * (Real.log 2) * (j : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ico] at hp
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
      have hlog_le : Real.log (p : ℝ) ≤ 2 * (j : ℝ) * Real.log 2 := by
        have hlt : (p : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hp.1.2
        have h1 : Real.log (p : ℝ) ≤ Real.log ((2 : ℝ) ^ (j + 1)) := Real.log_le_log hp0 hlt.le
        rw [Real.log_pow] at h1
        push_cast at h1
        nlinarith
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
      have hw : primeWeight θ p ≤ θ ^ 2 * (Real.log (p : ℝ)) ^ 2 := by
        unfold primeWeight; rw [mul_pow]; exact min_le_right _ _
      calc 2 * primeWeight θ p / (p : ℝ)
          ≤ 2 * (θ ^ 2 * (Real.log (p : ℝ)) ^ 2) / (p : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) hp0.le
        _ = (2 * θ ^ 2 * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
        _ ≤ (2 * θ ^ 2 * (2 * (j : ℝ) * Real.log 2)) * (Real.log (p : ℝ) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity))
              (div_nonneg hlog_nn hp0.le)
        _ = (4 * θ ^ 2 * Real.log 2 * (j : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
    calc ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
            (4 * θ ^ 2 * Real.log 2 * (j : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) := Finset.sum_le_sum hpt
      _ = (4 * θ ^ 2 * Real.log 2 * (j : ℝ)) *
            ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (4 * θ ^ 2 * Real.log 2 * (j : ℝ)) * (4 * Real.log 2) :=
          mul_le_mul_of_nonneg_left (dyadic_prime_log_div_le j) (by positivity)
      _ = 16 * θ ^ 2 * (Real.log 2) ^ 2 * (j : ℝ) := by ring
  have hlow_sum : ∑ j ∈ (Finset.Icc 1 J_max).filter (fun j => j ≤ J_cut),
      ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ) ≤ 1000 := by
    have hsub : (Finset.Icc 1 J_max).filter (fun j => j ≤ J_cut) ⊆ Finset.Icc 1 J_cut := by
      intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; exact Finset.mem_Icc.mpr ⟨hj.1.1, hj.2⟩
    have hsum_j : ∑ j ∈ Finset.Icc 1 J_cut, (j : ℝ) ≤ (J_cut : ℝ) ^ 2 := by
      calc ∑ j ∈ Finset.Icc 1 J_cut, (j : ℝ)
          ≤ ∑ _j ∈ Finset.Icc 1 J_cut, (J_cut : ℝ) :=
            Finset.sum_le_sum (fun j hj => by exact_mod_cast (Finset.mem_Icc.mp hj).2)
        _ = ((Finset.Icc 1 J_cut).card : ℝ) * (J_cut : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (J_cut : ℝ) ^ 2 := by rw [Nat.card_Icc]; simp [sq]
    have hJcut_le : (J_cut : ℝ) ≤ L / ((1 + |u|) * Real.log 2) :=
      Nat.floor_le (by positivity)
    have hθ_sq : θ ^ 2 = (2 * Real.pi * u / L) ^ 2 := by
      dsimp only [θ]
      rw [mul_pow, ← sq_abs s, hs, one_pow, one_mul]
    have hu_rat : u ^ 2 / (1 + |u|) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), ← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg u) (by linarith) 2
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    calc ∑ j ∈ (Finset.Icc 1 J_max).filter (fun j => j ≤ J_cut),
            ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ)
        ≤ ∑ j ∈ (Finset.Icc 1 J_max).filter (fun j => j ≤ J_cut),
            16 * θ ^ 2 * (Real.log 2) ^ 2 * (j : ℝ) :=
          Finset.sum_le_sum (fun j hj => hlow_block j (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1)
      _ ≤ ∑ j ∈ Finset.Icc 1 J_cut, 16 * θ ^ 2 * (Real.log 2) ^ 2 * (j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 16 * θ ^ 2 * (Real.log 2) ^ 2 * ∑ j ∈ Finset.Icc 1 J_cut, (j : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ 16 * θ ^ 2 * (Real.log 2) ^ 2 * (J_cut : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_j (by positivity)
      _ ≤ 16 * θ ^ 2 * (Real.log 2) ^ 2 * (L / ((1 + |u|) * Real.log 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hJcut_le 2) (by positivity)
      _ = 64 * Real.pi ^ 2 * (u ^ 2 / (1 + |u|) ^ 2) := by
          rw [hθ_sq]; field_simp [hL_pos.ne', hlog2_pos.ne', (show (1 + |u|) ≠ 0 by positivity)]; ring
      _ ≤ 64 * Real.pi ^ 2 * 1 := mul_le_mul_of_nonneg_left hu_rat (by positivity)
      _ ≤ 1000 := by
          have hpi32 : Real.pi ≤ 3.2 := by linarith [Real.pi_lt_d2]
          nlinarith [Real.pi_pos]
  -- High blocks `j > J_cut`: each block ≤ `32 / j`, sum ≤ `32 * (1 + log (1 + |u|))`.
  have hhigh_block : ∀ j : ℕ, 1 ≤ j →
      ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ) ≤
        32 / (j : ℝ) := by
    intro j hj
    have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hpt : ∀ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
        2 * primeWeight θ p / (p : ℝ) ≤
          (8 / ((j : ℝ) * Real.log 2)) * (Real.log (p : ℝ) / (p : ℝ)) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ico] at hp
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
      have hlog_ge : (j : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
        have hge : (2 : ℝ) ^ j ≤ (p : ℝ) := by exact_mod_cast hp.1.1
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ j) hge
        rw [Real.log_pow] at h1
        exact h1
      have hw : primeWeight θ p ≤ 4 := min_le_left _ _
      calc 2 * primeWeight θ p / (p : ℝ)
          ≤ 8 / (p : ℝ) := div_le_div_of_nonneg_right (by linarith) hp0.le
        _ = (8 / ((j : ℝ) * Real.log 2)) * (((j : ℝ) * Real.log 2) / (p : ℝ)) := by
            field_simp [hj0.ne', hlog2_pos.ne', hp0.ne']
        _ ≤ (8 / ((j : ℝ) * Real.log 2)) * (Real.log (p : ℝ) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_ge hp0.le) (by positivity)
    calc ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
            (8 / ((j : ℝ) * Real.log 2)) * (Real.log (p : ℝ) / (p : ℝ)) := Finset.sum_le_sum hpt
      _ = (8 / ((j : ℝ) * Real.log 2)) *
            ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (8 / ((j : ℝ) * Real.log 2)) * (4 * Real.log 2) :=
          mul_le_mul_of_nonneg_left (dyadic_prime_log_div_le j) (by positivity)
      _ = 32 / (j : ℝ) := by field_simp [hj0.ne', hlog2_pos.ne']; ring
  have hhigh_sum : ∑ j ∈ (Finset.Icc 1 J_max).filter (fun j => ¬ j ≤ J_cut),
      ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ) ≤
        32 + 32 * Real.log (1 + |u|) := by
    by_cases hle : J_cut + 1 ≤ J_max
    · have hsub : (Finset.Icc 1 J_max).filter (fun j => ¬ j ≤ J_cut) ⊆ Finset.Icc (J_cut + 1) J_max := by
        intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj
        exact Finset.mem_Icc.mpr ⟨by omega, hj.1.2⟩
      have hJmax_le : (J_max : ℝ) ≤ L / Real.log 2 := by
        by_cases hD0 : D = 0
        · simp [J_max, hD0]; positivity
        · have h2 : (2 : ℝ) ^ J_max ≤ (D : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hD0
          have hlog : Real.log ((2 : ℝ) ^ J_max) ≤ L := Real.log_le_log (by positivity) (h2.trans hD)
          rw [Real.log_pow] at hlog
          exact (le_div_iff₀ hlog2_pos).mpr hlog
      have hJcut_gt : L / ((1 + |u|) * Real.log 2) < ((J_cut + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have hrat : (J_max : ℝ) / ((J_cut + 1 : ℕ) : ℝ) ≤ 1 + |u| := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (L / Real.log 2) ≤ (1 + |u|) * ((J_cut + 1 : ℕ) : ℝ) := by
          have := (div_lt_iff₀ (by positivity : 0 < (1 + |u|) * Real.log 2)).mp hJcut_gt
          have h2 : L / Real.log 2 < (1 + |u|) * ((J_cut + 1 : ℕ) : ℝ) := by
            rw [div_lt_iff₀ hlog2_pos]; nlinarith
          linarith
        linarith
      have hlog_rat : Real.log ((J_max : ℝ) / ((J_cut + 1 : ℕ) : ℝ)) ≤ Real.log (1 + |u|) := by
        have hJmax_pos : (0 : ℝ) < (J_max : ℝ) := by exact_mod_cast (show 1 ≤ J_max by omega)
        exact Real.log_le_log (div_pos hJmax_pos (by positivity)) hrat
      calc ∑ j ∈ (Finset.Icc 1 J_max).filter (fun j => ¬ j ≤ J_cut),
              ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, 2 * primeWeight θ p / (p : ℝ)
          ≤ ∑ j ∈ (Finset.Icc 1 J_max).filter (fun j => ¬ j ≤ J_cut), 32 / (j : ℝ) :=
            Finset.sum_le_sum (fun j hj => hhigh_block j (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1)
        _ ≤ ∑ j ∈ Finset.Icc (J_cut + 1) J_max, 32 / (j : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = 32 * ∑ j ∈ Finset.Icc (J_cut + 1) J_max, (1 : ℝ) / (j : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        _ ≤ 32 * (1 + Real.log ((J_max : ℝ) / ((J_cut + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log (by omega) hle) (by norm_num)
        _ ≤ 32 * (1 + Real.log (1 + |u|)) := by linarith
        _ = 32 + 32 * Real.log (1 + |u|) := by ring
    · have hemp : (Finset.Icc 1 J_max).filter (fun j => ¬ j ≤ J_cut) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty]
      have : 0 ≤ Real.log (1 + |u|) := Real.log_nonneg (by linarith [abs_nonneg u])
      linarith
  linarith [hsum_dyadic, hsplit_j, hlow_sum, hhigh_sum]

/-- Nonsquarefree `L^2` bound for fixed `θ = ± 2π u / L`:
`∑_{n ∈ Icc 1 D, ¬ Squarefree n} ‖mobiusTwist n θ‖^2 / n ≤ C * (1 + |u|)^34 / L^2`. -/
lemma nonsquarefree_mobiusTwist_L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (D : ℕ) (u s : ℝ), 3 ≤ T → (D : ℝ) ≤ T → |s| = 1 →
      let L := Real.log T
      let θ := s * (2 * Real.pi * u / L)
      ∑ n ∈ (Finset.Icc 1 D).filter (fun n => ¬ Squarefree n),
        ‖mobiusTwist n θ‖ ^ 2 / (n : ℝ) ≤ C * (1 + |u|) ^ 34 / L ^ 2 := by
  obtain ⟨Cp, hCp, hCp_bd⟩ := sum_prime_log_sq_div_sq_le
  refine ⟨8 * Real.pi ^ 2 * Cp * Real.exp 2000, by positivity, ?_⟩
  intro T D u s hT hD hs L θ
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have h1 : ∑ n ∈ (Finset.Icc 1 D).filter (fun n => ¬ Squarefree n),
      ‖mobiusTwist n θ‖ ^ 2 / (n : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 D).filter (fun n => ¬ Squarefree n), weightProd θ n / (n : ℝ) :=
    Finset.sum_le_sum (fun n hn =>
      div_le_div_of_nonneg_right (norm_mobiusTwist_sq_le (by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega) θ) (Nat.cast_nonneg n))
  -- Factor every nonsquarefree `n ∈ Icc 1 D` as `n = p^k * r` with `p.Prime`, `k = n.factorization p ≥ 2`, `¬ p ∣ r`.
  let S_nsq := (Finset.Icc 1 D).filter (fun n => ¬ Squarefree n)
  let P_D := (Finset.Icc 1 D).filter Nat.Prime
  have hfactor : ∑ n ∈ S_nsq, weightProd θ n / (n : ℝ) ≤
      (∑ p ∈ P_D, primeWeight θ p * ∑ k ∈ Finset.Icc 2 D, (1 : ℝ) / (p : ℝ) ^ k) *
        (∑ r ∈ Finset.Icc 1 D, weightProd θ r / (r : ℝ)) := by
    let T3 := P_D ×ˢ (Finset.Icc 2 D ×ˢ Finset.Icc 1 D)
    have hrhs_eq : ∑ p ∈ P_D, ∑ k ∈ Finset.Icc 2 D, ∑ r ∈ Finset.Icc 1 D,
        primeWeight θ p * ((1 : ℝ) / (p : ℝ) ^ k) * (weightProd θ r / (r : ℝ)) =
        ∑ x ∈ T3, primeWeight θ x.1 * ((1 : ℝ) / (x.1 : ℝ) ^ x.2.1) * (weightProd θ x.2.2 / (x.2.2 : ℝ)) := by
      symm
      dsimp only [T3]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_product]
    have hprod_eq : (∑ p ∈ P_D, primeWeight θ p * ∑ k ∈ Finset.Icc 2 D, (1 : ℝ) / (p : ℝ) ^ k) *
        (∑ r ∈ Finset.Icc 1 D, weightProd θ r / (r : ℝ)) =
        ∑ x ∈ T3, primeWeight θ x.1 * ((1 : ℝ) / (x.1 : ℝ) ^ x.2.1) * (weightProd θ x.2.2 / (x.2.2 : ℝ)) := by
      rw [← hrhs_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    -- Choose for each `n ∈ S_nsq` a prime `p` with `p^2 ∣ n`.
    have hexp : ∀ n : ℕ, n ∈ S_nsq → ∃ p : ℕ, p.Prime ∧ p * p ∣ n := by
      intro n hn
      have hnsq : ¬ Squarefree n := (Finset.mem_filter.mp hn).2
      rw [Nat.squarefree_iff_prime_squarefree] at hnsq
      push Not at hnsq
      obtain ⟨p, hp, hdvd⟩ := hnsq
      exact ⟨p, hp, hdvd⟩
    let pickP : ℕ → ℕ := fun n => if h : n ∈ S_nsq then Classical.choose (hexp n h) else 2
    let emb : ℕ → ℕ × ℕ × ℕ := fun n =>
      let p := pickP n
      let k := n.factorization p
      (p, (k, n / p ^ k))
    have hmap : ∀ n ∈ S_nsq, emb n ∈ T3 := by
      intro n hn
      have hnIcc := (Finset.mem_filter.mp hn).1
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnIcc).1; omega
      have hp_spec : (pickP n).Prime ∧ pickP n * pickP n ∣ n := by
        dsimp only [pickP]; rw [dite_eq_left hn]; exact Classical.choose_spec (hexp n hn)
      let p := pickP n
      have hp : p.Prime := hp_spec.1
      have hk2 : 2 ≤ n.factorization p := by
        have hsq : p ^ 2 ∣ n := by simpa [sq] using hp_spec.2
        exact (hp.pow_dvd_iff_le_factorization hn0).mp hsq
      have hpk_le : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
      have hk_le : n.factorization p ≤ D := by
        have h1 : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
        have h2 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) := Nat.pow_le_pow_left hp.two_le _
        have h3 := (Finset.mem_Icc.mp hnIcc).2
        omega
      have hp_le : p ≤ D := by
        have : p ≤ n := Nat.le_of_dvd (by omega) (dvd_trans (dvd_mul_left p p) hp_spec.2)
        have h3 := (Finset.mem_Icc.mp hnIcc).2
        omega
      let r := n / p ^ (n.factorization p)
      have hmul : p ^ (n.factorization p) * r = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hr1 : 1 ≤ r := Nat.div_pos hpk_le (pow_pos hp.pos _)
      have hr_le : r ≤ D := (Nat.div_le_self n _).trans (Finset.mem_Icc.mp hnIcc).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp_le⟩, hp⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk2, hk_le⟩, Finset.mem_Icc.mpr ⟨hr1, hr_le⟩⟩⟩
    have hinj : Set.InjOn emb (S_nsq : Set ℕ) := by
      intro n₁ _ n₂ _ heq
      have hp_eq : pickP n₁ = pickP n₂ := congrArg Prod.fst heq
      have hk_eq : n₁.factorization (pickP n₁) = n₂.factorization (pickP n₂) := congrArg (fun x => x.2.1) heq
      have hr_eq : n₁ / (pickP n₁) ^ (n₁.factorization (pickP n₁)) =
          n₂ / (pickP n₂) ^ (n₂.factorization (pickP n₂)) := congrArg (fun x => x.2.2) heq
      have h1 : (pickP n₁) ^ (n₁.factorization (pickP n₁)) *
          (n₁ / (pickP n₁) ^ (n₁.factorization (pickP n₁))) = n₁ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ (pickP n₁))
      have h2 : (pickP n₂) ^ (n₂.factorization (pickP n₂)) *
          (n₂ / (pickP n₂) ^ (n₂.factorization (pickP n₂))) = n₂ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ (pickP n₂))
      rw [← h1, ← h2, hr_eq, hk_eq, hp_eq]
    have hval : ∀ n ∈ S_nsq,
        weightProd θ n / (n : ℝ) =
          primeWeight θ (emb n).1 * ((1 : ℝ) / ((emb n).1 : ℝ) ^ (emb n).2.1) *
            (weightProd θ (emb n).2.2 / ((emb n).2.2 : ℝ)) := by
      intro n hn
      have hnIcc := (Finset.mem_filter.mp hn).1
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnIcc).1; omega
      have hp_spec : (pickP n).Prime ∧ pickP n * pickP n ∣ n := by
        dsimp only [pickP]; rw [dite_eq_left hn]; exact Classical.choose_spec (hexp n hn)
      let p := pickP n
      let k := n.factorization p
      let r := n / p ^ k
      have hp : p.Prime := hp_spec.1
      have hk2 : 2 ≤ k := (hp.pow_dvd_iff_le_factorization hn0).mp (by simpa [sq] using hp_spec.2)
      have hmul : p ^ k * r = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hnotp : ¬ p ∣ r := Nat.not_dvd_ordCompl hp hn0
      have hcop : Nat.Coprime (p ^ k) r := (hp.coprime_iff_not_dvd.mpr hnotp).pow_left k
      have hpf : n.primeFactors = insert p r.primeFactors := by
        rw [← hmul, hcop.primeFactors_mul,
          Nat.primeFactors_pow p (by omega), hp.primeFactors]
        ext q; simp
      have hp_notr : p ∉ r.primeFactors := fun h => hnotp (Nat.dvd_of_mem_primeFactors h)
      have hw : weightProd θ n = primeWeight θ p * weightProd θ r := by
        unfold weightProd; rw [hpf, Finset.prod_insert hp_notr]
      have hnR : (n : ℝ) = (p : ℝ) ^ k * (r : ℝ) := by rw [← hmul]; push_cast; ring
      change weightProd θ n / (n : ℝ) = primeWeight θ p * (1 / (p : ℝ) ^ k) * (weightProd θ r / (r : ℝ))
      rw [hw, hnR]; ring
    have hsum_emb : ∑ n ∈ S_nsq, weightProd θ n / (n : ℝ) ≤
        ∑ x ∈ T3, primeWeight θ x.1 * ((1 : ℝ) / (x.1 : ℝ) ^ x.2.1) * (weightProd θ x.2.2 / (x.2.2 : ℝ)) := by
      let F3 : ℕ × ℕ × ℕ → ℝ := fun x => primeWeight θ x.1 * ((1 : ℝ) / (x.1 : ℝ) ^ x.2.1) * (weightProd θ x.2.2 / (x.2.2 : ℝ))
      calc ∑ n ∈ S_nsq, weightProd θ n / (n : ℝ)
          = ∑ n ∈ S_nsq, F3 (emb n) := Finset.sum_congr rfl hval
        _ = ∑ x ∈ S_nsq.image emb, F3 x :=
            (Finset.sum_image (f := F3) (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ x ∈ T3, primeWeight θ x.1 * ((1 : ℝ) / (x.1 : ℝ) ^ x.2.1) *
              (weightProd θ x.2.2 / (x.2.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
              (fun x _ _ => mul_nonneg (mul_nonneg (primeWeight_nonneg θ x.1) (by positivity))
                (div_nonneg (weightProd_nonneg θ x.2.2) (Nat.cast_nonneg x.2.2)))
    exact hsum_emb.trans_eq hprod_eq.symm
  -- Bound the first factor `≤ 2 * θ^2 * Cp = 8 * π^2 * u^2 * Cp / L^2 ≤ 8 * π^2 * Cp * (1 + |u|)^2 / L^2`.
  have hfac1 : ∑ p ∈ P_D, primeWeight θ p * ∑ k ∈ Finset.Icc 2 D, (1 : ℝ) / (p : ℝ) ^ k ≤
      8 * Real.pi ^ 2 * Cp * (1 + |u|) ^ 2 / L ^ 2 := by
    have hθ_sq : θ ^ 2 = 4 * Real.pi ^ 2 * u ^ 2 / L ^ 2 := by
      dsimp only [θ]; rw [mul_pow, ← sq_abs s, hs, one_pow, one_mul]; ring
    have hpt : ∀ p ∈ P_D,
        primeWeight θ p * ∑ k ∈ Finset.Icc 2 D, (1 : ℝ) / (p : ℝ) ^ k ≤
          (2 * θ ^ 2) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ) ^ 2) := by
      intro p hp
      have hprim : p.Prime := (Finset.mem_filter.mp hp).2
      have hw : primeWeight θ p ≤ θ ^ 2 * (Real.log (p : ℝ)) ^ 2 := by
        unfold primeWeight; rw [mul_pow]; exact min_le_right _ _
      calc primeWeight θ p * ∑ k ∈ Finset.Icc 2 D, (1 : ℝ) / (p : ℝ) ^ k
          ≤ (θ ^ 2 * (Real.log (p : ℝ)) ^ 2) * (2 / (p : ℝ) ^ 2) :=
            mul_le_mul hw (sum_inv_pow_ge_two_le hprim.two_le D)
              (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
        _ = (2 * θ ^ 2) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ) ^ 2) := by ring
    have hu2 : u ^ 2 ≤ (1 + |u|) ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) (by linarith) 2
    calc ∑ p ∈ P_D, primeWeight θ p * ∑ k ∈ Finset.Icc 2 D, (1 : ℝ) / (p : ℝ) ^ k
        ≤ ∑ p ∈ P_D, (2 * θ ^ 2) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ) ^ 2) := Finset.sum_le_sum hpt
      _ = (2 * θ ^ 2) * ∑ p ∈ P_D, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (2 * θ ^ 2) * Cp := mul_le_mul_of_nonneg_left (hCp_bd D) (by positivity)
      _ = 8 * Real.pi ^ 2 * Cp * u ^ 2 / L ^ 2 := by rw [hθ_sq]; ring
      _ ≤ 8 * Real.pi ^ 2 * Cp * (1 + |u|) ^ 2 / L ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 (by positivity)) (by positivity)
  have hfac2 := sum_weightProd_div_le_poly hT hD u s hs
  calc ∑ n ∈ S_nsq, ‖mobiusTwist n θ‖ ^ 2 / (n : ℝ)
      ≤ ∑ n ∈ S_nsq, weightProd θ n / (n : ℝ) := h1
    _ ≤ (∑ p ∈ P_D, primeWeight θ p * ∑ k ∈ Finset.Icc 2 D, (1 : ℝ) / (p : ℝ) ^ k) *
          (∑ r ∈ Finset.Icc 1 D, weightProd θ r / (r : ℝ)) := hfactor
    _ ≤ (8 * Real.pi ^ 2 * Cp * (1 + |u|) ^ 2 / L ^ 2) * (Real.exp 2000 * (1 + |u|) ^ 32) :=
        mul_le_mul hfac1 hfac2 (Finset.sum_nonneg (fun r _ => div_nonneg (weightProd_nonneg θ r) (Nat.cast_nonneg r)))
          (by positivity)
    _ = 8 * Real.pi ^ 2 * Cp * Real.exp 2000 * (1 + |u|) ^ 34 / L ^ 2 := by ring

/-- Elementary Cauchy-Schwarz for nonnegative Bochner integrals on `ℝ`:
`(∫ f * g)^2 ≤ (∫ f^2) * (∫ g^2)`. -/
lemma integral_mul_sq_le {f g : ℝ → ℝ} (hf2 : Integrable (fun u => (f u) ^ 2))
    (hg2 : Integrable (fun u => (g u) ^ 2)) (hfg : Integrable (fun u => f u * g u)) :
    (∫ u : ℝ, f u * g u) ^ 2 ≤ (∫ u : ℝ, (f u) ^ 2) * (∫ u : ℝ, (g u) ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ u : ℝ, (f u) ^ 2) + 2 * t * (∫ u : ℝ, f u * g u) +
      (∫ u : ℝ, (g u) ^ 2) := by
    intro t
    have hnn : 0 ≤ ∫ u : ℝ, (t * f u + g u) ^ 2 := integral_nonneg (fun u => sq_nonneg _)
    have hexp : (fun u : ℝ => (t * f u + g u) ^ 2) =
        fun u : ℝ => (t ^ 2 * (f u) ^ 2 + 2 * t * (f u * g u)) + (g u) ^ 2 := by
      ext u; ring
    have h1 : Integrable (fun u => t ^ 2 * (f u) ^ 2) := hf2.const_mul (t ^ 2)
    have h2 : Integrable (fun u => 2 * t * (f u * g u)) := hfg.const_mul (2 * t)
    have h12 : Integrable (fun u => t ^ 2 * (f u) ^ 2 + 2 * t * (f u * g u)) := h1.add h2
    rw [hexp, integral_add h12 hg2, integral_add h1 h2, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  set A := ∫ u : ℝ, (f u) ^ 2
  set B := ∫ u : ℝ, f u * g u
  set C := ∫ u : ℝ, (g u) ^ 2
  have hA : 0 ≤ A := integral_nonneg (fun u => sq_nonneg _)
  by_cases hA0 : A = 0
  · -- If `A = 0`, then `2 * t * B + C ≥ 0` for all `t`, so `B = 0`.
    have hB0 : B = 0 := by
      by_contra hne
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_add] at h1
      have hsimp : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
        field_simp [hne]; ring
      linarith
    rw [hB0, hA0]; simp
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h1 := hquad (-B / A)
    have hsimp : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hsimp, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hneg⟩
    · linarith
    · linarith

private lemma abs_moebius_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := by
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp

private lemma norm_mobiusTwist_le_divisors_card (n : ℕ) (θ : ℝ) :
    ‖mobiusTwist n θ‖ ≤ (n.divisors.card : ℝ) := by
  unfold mobiusTwist
  calc ‖∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) *
          Complex.exp (Complex.I * ((θ * Real.log (d : ℝ) : ℝ) : ℂ))‖
      ≤ ∑ d ∈ n.divisors, ‖(ArithmeticFunction.moebius d : ℂ) *
          Complex.exp (Complex.I * ((θ * Real.log (d : ℝ) : ℝ) : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun d _ => ?_)
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast abs_moebius_le_one d
    _ = (n.divisors.card : ℝ) := by simp

private lemma continuous_mobiusTwist_mul (n : ℕ) (c : ℝ) :
    Continuous (fun u : ℝ => ‖mobiusTwist n (c * u)‖) := by
  have hc : Continuous (fun u : ℝ => mobiusTwist n (c * u)) := by
    unfold mobiusTwist
    fun_prop
  exact hc.norm

private lemma inv_one_add_abs_pow_le_inv_sq {k : ℕ} (hk : 2 ≤ k) (u : ℝ) :
    (1 : ℝ) / (1 + |u|) ^ k ≤ (1 + u ^ 2)⁻¹ := by
  rw [one_div]
  refine inv_anti₀ (by positivity) ?_
  have h2 : 1 + u ^ 2 ≤ (1 + |u|) ^ 2 := by
    have : (1 + |u|) ^ 2 = 1 + 2 * |u| + u ^ 2 := by rw [← sq_abs u]; ring
    linarith [abs_nonneg u]
  exact h2.trans (pow_le_pow_right₀ (by linarith [abs_nonneg u]) hk)

private lemma nonsquarefree_A_sq_le_integral
    {ψ ξ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0)
    (hξ_bd : ∀ x : ℝ, 0 ≤ x → 0 ≤ ξ x ∧ ξ x ≤ 1)
    {M20 : ℝ} (hM20 : 0 < M20) (hb20 : ∀ u : ℝ, ‖psiHat ψ u‖ ≤ M20 / (1 + |u|) ^ 20)
    {L : ℝ} (hL_pos : 0 < L) {n : ℕ} (hn1 : 1 ≤ n) (hnsq : ¬ Squarefree n) (flag : Bool) :
    let x := fun m : ℕ => Real.log (m : ℝ) / L
    let A := (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
      (1 - ψ (if flag then x (n / d) else x d))) * ξ (x n)
    let s : ℝ := if flag then -1 else 1
    A ^ 2 ≤ Real.pi * ∫ u : ℝ, ‖psiHat ψ u‖ ^ 2 * (1 + |u|) ^ 2 *
      ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖ ^ 2 := by
  intro x A s
  have hn2 : n ≠ 1 := fun h => hnsq (by rw [h]; exact squarefree_one)
  have hn0 : n ≠ 0 := by omega
  have hxn : 0 ≤ x n := div_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) hL_pos.le
  have hξ_le : |ξ (x n)| ≤ 1 := by
    have h := hξ_bd (x n) hxn
    rw [abs_of_nonneg h.1]; exact h.2
  have hmu0 : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = 0 := by
    have hz := ArithmeticFunction.moebius_mul_coe_zeta
    have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n = 0 := by
      rw [hz, ArithmeticFunction.one_apply_ne hn2]
    rw [ArithmeticFunction.mul_apply] at h1
    have h2 : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = 0 := by
      rw [← Nat.sum_divisorsAntidiagonal (fun d _ => ArithmeticFunction.moebius d)]
      simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hx2 : x.2 ≠ 0 := by
        have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
        intro h0; rw [h0, mul_zero] at hmul; exact hn0 hmul.symm
      simp [hx2]
    exact_mod_cast h2
  have hsum_eq : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (1 - ψ (if flag then x (n / d) else x d)) =
      -(∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ψ (if flag then x (n / d) else x d)) := by
    have : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
          (1 - ψ (if flag then x (n / d) else x d)) =
        (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) -
        (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
          ψ (if flag then x (n / d) else x d)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun d _ => by ring)
    rw [this, hmu0, zero_sub]
  have hint_term : ∀ d ∈ n.divisors,
      Integrable (fun u : ℝ => (ArithmeticFunction.moebius d : ℂ) *
        (psiHat ψ u * Complex.exp (Complex.I * ((2 * Real.pi * (if flag then x (n / d) else x d) * u : ℝ) : ℂ)))) := by
    intro d _
    have hcont : Continuous (fun u : ℝ => (ArithmeticFunction.moebius d : ℂ) *
        (psiHat ψ u * Complex.exp (Complex.I * ((2 * Real.pi * (if flag then x (n / d) else x d) * u : ℝ) : ℂ)))) := by
      have h1 := psiHat_continuous hψ_smooth hψ1 hψ0
      fun_prop
    have hint0 := (psiHat_integrable_weighted hψ_smooth hψ1 hψ0 0).const_mul ‖(ArithmeticFunction.moebius d : ℂ)‖
    refine hint0.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => ?_))
    rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, pow_zero, mul_one]
  have hcomplex_eq : ((∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ψ (if flag then x (n / d) else x d) : ℝ) : ℂ) =
      ∫ u : ℝ, psiHat ψ u *
        (if flag then Complex.exp (Complex.I * ((2 * Real.pi * x n * u : ℝ) : ℂ)) else 1) *
        mobiusTwist n (s * (2 * Real.pi * u / L)) := by
    rw [Complex.ofReal_sum]
    have hinv_d : ∀ d ∈ n.divisors,
        (((ArithmeticFunction.moebius d : ℝ) * ψ (if flag then x (n / d) else x d) : ℝ) : ℂ) =
        ∫ u : ℝ, (ArithmeticFunction.moebius d : ℂ) *
          (psiHat ψ u * Complex.exp (Complex.I * ((2 * Real.pi * (if flag then x (n / d) else x d) * u : ℝ) : ℂ))) := by
      intro d hd
      have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hnd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hd_pos
      have hx_nn : 0 ≤ (if flag then x (n / d) else x d) := by
        cases flag <;> exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by assumption))) hL_pos.le
      rw [Complex.ofReal_mul, Complex.ofReal_intCast, ← psiExt_eq_of_nonneg ψ hx_nn,
        psiExt_fourier_inversion hψ_smooth hψ1 hψ0, integral_const_mul]
    rw [Finset.sum_congr rfl hinv_d, ← MeasureTheory.integral_finsetSum _ hint_term]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    dsimp only
    unfold mobiusTwist
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    cases flag with
    | false =>
        dsimp only [s, x]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : 2 * Real.pi * (Real.log (d : ℝ) / L) * u =
            1 * (2 * Real.pi * u / L) * Real.log (d : ℝ) := by ring
        rw [heq]; ring
    | true =>
        dsimp only [s, x]
        simp only [↓reduceIte]
        have hlog_div : Real.log ((n / d : ℕ) : ℝ) = Real.log (n : ℝ) - Real.log (d : ℝ) := by
          rw [Nat.cast_div hdvd (by exact_mod_cast hd_pos.ne'),
            Real.log_div (by exact_mod_cast hn0) (by exact_mod_cast hd_pos.ne')]
        rw [hlog_div]
        have hexp : Complex.exp (Complex.I * ((2 * Real.pi * ((Real.log (n : ℝ) - Real.log (d : ℝ)) / L) * u : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((2 * Real.pi * (Real.log (n : ℝ) / L) * u : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((-1 * (2 * Real.pi * u / L) * Real.log (d : ℝ) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
  have hA_norm : |A| ≤
      ∫ u : ℝ, ‖psiHat ψ u‖ * ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖ := by
    have h1 : |A| ≤ |∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ψ (if flag then x (n / d) else x d)| := by
      dsimp only [A]; rw [hsum_eq, abs_mul, abs_neg]
      calc |∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
            ψ (if flag then x (n / d) else x d)| * |ξ (x n)|
          ≤ |∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
            ψ (if flag then x (n / d) else x d)| * 1 :=
            mul_le_mul_of_nonneg_left hξ_le (abs_nonneg _)
        _ = _ := mul_one _
    refine h1.trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hcomplex_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    dsimp only
    rw [norm_mul, norm_mul]
    have hunit : ‖(if flag then Complex.exp (Complex.I * ((2 * Real.pi * x n * u : ℝ) : ℂ)) else (1 : ℂ))‖ = 1 := by
      cases flag
      · simp
      · simp only [↓reduceIte]
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, mul_one]
  let f : ℝ → ℝ := fun u => 1 / (1 + |u|)
  let g : ℝ → ℝ := fun u => ‖psiHat ψ u‖ * (1 + |u|) * ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖
  have hf2_le : ∀ u : ℝ, (f u) ^ 2 ≤ (1 + u ^ 2)⁻¹ := fun u => by
    dsimp only [f]; rw [div_pow, one_pow]; exact inv_one_add_abs_pow_le_inv_sq le_rfl u
  have hf2_int : Integrable (fun u => (f u) ^ 2) := by
    have hcont : Continuous (fun u => (f u) ^ 2) :=
      (continuous_const.div (continuous_const.add continuous_abs) (fun u => ne_of_gt (by show (0 : ℝ) < 1 + |u|; linarith [abs_nonneg u]))).pow 2
    exact integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hf2_le u))
  have hf2_val : (∫ u : ℝ, (f u) ^ 2) ≤ Real.pi :=
    (integral_mono hf2_int integrable_inv_one_add_sq hf2_le).trans_eq integral_univ_inv_one_add_sq
  have htwist_cont : Continuous (fun u : ℝ => ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖) := by
    have heq : (fun u : ℝ => ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖) =
        fun u : ℝ => ‖mobiusTwist n ((s * (2 * Real.pi / L)) * u)‖ := by
      ext u; congr 2; ring
    rw [heq]; exact continuous_mobiusTwist_mul n (s * (2 * Real.pi / L))
  have hg2_int : Integrable (fun u => (g u) ^ 2) := by
    have hcont : Continuous (fun u => (g u) ^ 2) :=
      (((psiHat_continuous hψ_smooth hψ1 hψ0).norm.mul (continuous_const.add continuous_abs)).mul htwist_cont).pow 2
    refine (integrable_inv_one_add_sq.const_mul (M20 ^ 2 * (n.divisors.card : ℝ) ^ 2)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : ‖psiHat ψ u‖ * (1 + |u|) ≤ M20 / (1 + |u|) := by
      have hb := hb20 u
      have hge1 : (1 : ℝ) ≤ (1 + |u|) ^ 18 := one_le_pow₀ (by linarith [abs_nonneg u])
      calc ‖psiHat ψ u‖ * (1 + |u|)
          ≤ (M20 / (1 + |u|) ^ 20) * (1 + |u|) := mul_le_mul_of_nonneg_right hb (by positivity)
        _ = M20 / ((1 + |u|) * (1 + |u|) ^ 18) := by
            have hne : (1 + |u|) ≠ 0 := by positivity
            field_simp [hne]
        _ ≤ M20 / (1 + |u|) := div_le_div_of_nonneg_left hM20.le (by positivity)
            (by nlinarith [show 0 < 1 + |u| by positivity])
    have h2 : (g u) ^ 2 ≤ (M20 / (1 + |u|)) ^ 2 * (n.divisors.card : ℝ) ^ 2 := by
      dsimp only [g]
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_mobiusTwist_le_divisors_card n _) 2) (sq_nonneg _) (by positivity)
    have h3 : (M20 / (1 + |u|)) ^ 2 * (n.divisors.card : ℝ) ^ 2 =
        (M20 ^ 2 * (n.divisors.card : ℝ) ^ 2) * (f u) ^ 2 := by
      dsimp only [f]; ring
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hf2_le u) (mul_nonneg (sq_nonneg M20) (sq_nonneg _)))
  have hfg_eq : (fun u : ℝ => f u * g u) =
      fun u : ℝ => ‖psiHat ψ u‖ * ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖ := by
    ext u; dsimp only [f, g]
    have hne : (1 + |u|) ≠ 0 := by positivity
    field_simp [hne]
  have hfg_int : Integrable (fun u : ℝ => f u * g u) := by
    rw [hfg_eq]
    have hcont : Continuous (fun u : ℝ => ‖psiHat ψ u‖ * ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖) :=
      (psiHat_continuous hψ_smooth hψ1 hψ0).norm.mul htwist_cont
    refine ((psiHat_integrable_weighted hψ_smooth hψ1 hψ0 0).const_mul (n.divisors.card : ℝ)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hrw : (n.divisors.card : ℝ) * (‖psiHat ψ u‖ * (1 + |u|) ^ 0) =
        ‖psiHat ψ u‖ * (n.divisors.card : ℝ) := by rw [pow_zero, mul_one, mul_comm]
    rw [hrw]
    exact mul_le_mul_of_nonneg_left (norm_mobiusTwist_le_divisors_card n _) (norm_nonneg _)
  have hcs := integral_mul_sq_le hf2_int hg2_int hfg_int
  rw [hfg_eq] at hcs
  have hg2_eq : (fun u : ℝ => (g u) ^ 2) =
      fun u : ℝ => ‖psiHat ψ u‖ ^ 2 * (1 + |u|) ^ 2 * ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖ ^ 2 := by
    ext u; dsimp only [g]; ring
  rw [hg2_eq] at hcs
  calc A ^ 2 = |A| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ u : ℝ, ‖psiHat ψ u‖ * ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hA_norm 2
    _ ≤ (∫ u : ℝ, (f u) ^ 2) *
          (∫ u : ℝ, ‖psiHat ψ u‖ ^ 2 * (1 + |u|) ^ 2 * ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖ ^ 2) := hcs
    _ ≤ Real.pi *
          (∫ u : ℝ, ‖psiHat ψ u‖ ^ 2 * (1 + |u|) ^ 2 * ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hf2_val (integral_nonneg (fun _ => by positivity))

/-- Main Part-1 theorem: nonsquarefree `L^2` saving `∑_{n ∈ Icc 1 D} (coeff n b)^2 / n ≤ C₁ / L^2`. -/
theorem nonsquarefree_coeff_L2
    {ψ ξ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0)
    (hξ_bd : ∀ x : ℝ, 0 ≤ x → 0 ≤ ξ x ∧ ξ x ≤ 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ T : ℝ, 3 ≤ T →
      let L := Real.log T
      let D := ⌊T ^ (0.965 : ℝ)⌋₊
      let x := fun n : ℕ => Real.log (n : ℝ) / L
      let A := fun (n : ℕ) (b : Bool) =>
        (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
          (1 - ψ (if b then x (n / d) else x d))) * ξ (x n)
      let coeff := fun (n : ℕ) (b : Bool) =>
        if ¬ Squarefree n then A n false + (if b then -(A n true) else A n true) else 0
      ∀ b : Bool, (∑ n ∈ Finset.Icc 1 D, (coeff n b) ^ 2 / (n : ℝ)) ≤ C₁ / L ^ 2 := by
  obtain ⟨C0, hC0, htwist⟩ := nonsquarefree_mobiusTwist_L2
  obtain ⟨M20, hM20, hb20⟩ := psiHat_decay hψ_smooth hψ1 hψ0 20
  refine ⟨4 * Real.pi ^ 2 * M20 ^ 2 * C0 + 1, by positivity, ?_⟩
  intro T hT L D x A coeff b
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hD_le : (D : ℝ) ≤ T := by
    have h1 : (D : ℝ) ≤ T ^ (0.965 : ℝ) := Nat.floor_le (by positivity)
    have h2 : T ^ (0.965 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    simpa using h1.trans h2
  have hred : ∑ n ∈ Finset.Icc 1 D, (coeff n b) ^ 2 / (n : ℝ) ≤
      2 * (∑ n ∈ (Finset.Icc 1 D).filter (fun n => ¬ Squarefree n), (A n false) ^ 2 / (n : ℝ)) +
      2 * (∑ n ∈ (Finset.Icc 1 D).filter (fun n => ¬ Squarefree n), (A n true) ^ 2 / (n : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 D) (fun n => ¬ Squarefree n)]
    have hsqf0 : ∑ n ∈ (Finset.Icc 1 D).filter (fun n => ¬ ¬ Squarefree n), (coeff n b) ^ 2 / (n : ℝ) = 0 := by
      refine Finset.sum_eq_zero (fun n hn => ?_)
      have hsq : Squarefree n := not_not.mp (Finset.mem_filter.mp hn).2
      simp [coeff, hsq]
    rw [hsqf0, add_zero]
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hnsq : ¬ Squarefree n := (Finset.mem_filter.mp hn).2
    have hcn : coeff n b = A n false + (if b then -(A n true) else A n true) := by simp [coeff, hnsq]
    rw [hcn]
    have hsq_le : (A n false + (if b then -(A n true) else A n true)) ^ 2 ≤
        2 * (A n false) ^ 2 + 2 * (A n true) ^ 2 := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith [sq_nonneg (A n false - A n true)]
      · simp only [↓reduceIte]; nlinarith [sq_nonneg (A n false + A n true)]
    have hdiv := div_le_div_of_nonneg_right hsq_le (Nat.cast_nonneg n)
    linarith [show (2 * A n false ^ 2 + 2 * A n true ^ 2) / (n : ℝ) =
      2 * (A n false ^ 2 / (n : ℝ)) + 2 * (A n true ^ 2 / (n : ℝ)) by ring]
  have hA_bound : ∀ flag : Bool,
      ∑ n ∈ (Finset.Icc 1 D).filter (fun n => ¬ Squarefree n), (A n flag) ^ 2 / (n : ℝ) ≤
        Real.pi ^ 2 * M20 ^ 2 * C0 / L ^ 2 := by
    intro flag
    let s : ℝ := if flag then -1 else 1
    have hs : |s| = 1 := by cases flag <;> simp [s]
    let S_nsq := (Finset.Icc 1 D).filter (fun n => ¬ Squarefree n)
    have hint_n : ∀ n ∈ S_nsq, Integrable (fun u : ℝ =>
        ‖psiHat ψ u‖ ^ 2 * (1 + |u|) ^ 2 * (‖mobiusTwist n (s * (2 * Real.pi * u / L))‖ ^ 2 / (n : ℝ))) := by
      intro n _
      have htwist_cont : Continuous (fun u : ℝ => ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖) := by
        have heq : (fun u : ℝ => ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖) =
            fun u : ℝ => ‖mobiusTwist n ((s * (2 * Real.pi / L)) * u)‖ := by
          ext u; congr 2; ring
        rw [heq]; exact continuous_mobiusTwist_mul n (s * (2 * Real.pi / L))
      have hcont : Continuous (fun u : ℝ =>
          ‖psiHat ψ u‖ ^ 2 * (1 + |u|) ^ 2 * (‖mobiusTwist n (s * (2 * Real.pi * u / L))‖ ^ 2 / (n : ℝ))) :=
        (((psiHat_continuous hψ_smooth hψ1 hψ0).norm.pow 2).mul ((continuous_const.add continuous_abs).pow 2)).mul
          ((htwist_cont.pow 2).div_const (n : ℝ))
      have hdom : Integrable (fun u : ℝ =>
          (M20 ^ 2 * (n.divisors.card : ℝ) ^ 2 / (n : ℝ)) * (1 + u ^ 2)⁻¹) :=
        integrable_inv_one_add_sq.const_mul _
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsq : ‖psiHat ψ u‖ ^ 2 ≤ M20 ^ 2 / (1 + |u|) ^ 40 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hb20 u) 2
        rw [div_pow, ← pow_mul] at this; exact this
      have h1 : ‖psiHat ψ u‖ ^ 2 * (1 + |u|) ^ 2 ≤ M20 ^ 2 * (1 + u ^ 2)⁻¹ := by
        calc ‖psiHat ψ u‖ ^ 2 * (1 + |u|) ^ 2
            ≤ (M20 ^ 2 / (1 + |u|) ^ 40) * (1 + |u|) ^ 2 := mul_le_mul_of_nonneg_right hsq (by positivity)
          _ = M20 ^ 2 * (1 / (1 + |u|) ^ 38) := by
              have hne : (1 + |u|) ≠ 0 := by positivity
              field_simp [hne]
          _ ≤ M20 ^ 2 * (1 + u ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_one_add_abs_pow_le_inv_sq (by norm_num) u) (by positivity)
      have htw : ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_mobiusTwist_le_divisors_card n _) 2
      calc ‖psiHat ψ u‖ ^ 2 * (1 + |u|) ^ 2 * (‖mobiusTwist n (s * (2 * Real.pi * u / L))‖ ^ 2 / (n : ℝ))
          ≤ (M20 ^ 2 * (1 + u ^ 2)⁻¹) * ((n.divisors.card : ℝ) ^ 2 / (n : ℝ)) :=
            mul_le_mul h1 (div_le_div_of_nonneg_right htw (Nat.cast_nonneg n)) (by positivity) (by positivity)
        _ = (M20 ^ 2 * (n.divisors.card : ℝ) ^ 2 / (n : ℝ)) * (1 + u ^ 2)⁻¹ := by ring
    have hdom_final : Integrable (fun u : ℝ => (M20 ^ 2 * C0 / L ^ 2) * (1 + u ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    calc ∑ n ∈ S_nsq, (A n flag) ^ 2 / (n : ℝ)
        ≤ ∑ n ∈ S_nsq, Real.pi * ∫ u : ℝ, ‖psiHat ψ u‖ ^ 2 * (1 + |u|) ^ 2 *
            (‖mobiusTwist n (s * (2 * Real.pi * u / L))‖ ^ 2 / (n : ℝ)) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hpt := nonsquarefree_A_sq_le_integral hψ_smooth hψ1 hψ0 hξ_bd hM20 hb20 hL_pos
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1 (Finset.mem_filter.mp hn).2 flag
          have h1 := div_le_div_of_nonneg_right hpt (Nat.cast_nonneg n)
          rw [mul_div_assoc, ← integral_div] at h1
          refine h1.trans_eq ?_
          congr 1; refine integral_congr_ae (Filter.Eventually.of_forall (fun u => by ring))
      _ = Real.pi * ∫ u : ℝ, ∑ n ∈ S_nsq,
            ‖psiHat ψ u‖ ^ 2 * (1 + |u|) ^ 2 * (‖mobiusTwist n (s * (2 * Real.pi * u / L))‖ ^ 2 / (n : ℝ)) := by
          rw [← Finset.mul_sum, MeasureTheory.integral_finsetSum _ hint_n]
      _ ≤ Real.pi * ∫ u : ℝ, (M20 ^ 2 * C0 / L ^ 2) * (1 + u ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono (MeasureTheory.integrable_finsetSum _ hint_n) hdom_final (fun u => ?_)) Real.pi_pos.le
          rw [← Finset.mul_sum]
          have htw := htwist T D u s hT hD_le hs
          have hsq : ‖psiHat ψ u‖ ^ 2 ≤ M20 ^ 2 / (1 + |u|) ^ 40 := by
            have := pow_le_pow_left₀ (norm_nonneg _) (hb20 u) 2
            rw [div_pow, ← pow_mul] at this; exact this
          calc ‖psiHat ψ u‖ ^ 2 * (1 + |u|) ^ 2 *
                ∑ n ∈ S_nsq, ‖mobiusTwist n (s * (2 * Real.pi * u / L))‖ ^ 2 / (n : ℝ)
              ≤ (M20 ^ 2 / (1 + |u|) ^ 40) * (1 + |u|) ^ 2 * (C0 * (1 + |u|) ^ 34 / L ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hsq (by positivity)) htw
                  (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
            _ = (M20 ^ 2 * C0 / L ^ 2) * (1 / (1 + |u|) ^ 4) := by
                have hne : (1 + |u|) ≠ 0 := by positivity
                field_simp [hne, hL_pos.ne']
            _ ≤ (M20 ^ 2 * C0 / L ^ 2) * (1 + u ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_left (inv_one_add_abs_pow_le_inv_sq (by norm_num) u) (by positivity)
      _ = Real.pi ^ 2 * M20 ^ 2 * C0 / L ^ 2 := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring
  calc ∑ n ∈ Finset.Icc 1 D, (coeff n b) ^ 2 / (n : ℝ)
      ≤ 2 * (Real.pi ^ 2 * M20 ^ 2 * C0 / L ^ 2) + 2 * (Real.pi ^ 2 * M20 ^ 2 * C0 / L ^ 2) :=
        hred.trans (add_le_add (mul_le_mul_of_nonneg_left (hA_bound false) (by norm_num))
          (mul_le_mul_of_nonneg_left (hA_bound true) (by norm_num)))
    _ = 4 * Real.pi ^ 2 * M20 ^ 2 * C0 / L ^ 2 := by ring
    _ ≤ (4 * Real.pi ^ 2 * M20 ^ 2 * C0 + 1) / L ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)

end
end Conjectures.TriangleLogSaving.Pv06
