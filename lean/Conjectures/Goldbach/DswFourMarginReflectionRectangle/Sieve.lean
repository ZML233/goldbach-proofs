import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Divisors
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bonferroni
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Helpers
import Mathlib.Tactic

/-
Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
Released under the MIT License (prime-counting and dyadic Bonferroni block-sieve
infrastructure adapted from 429349613/fq-char3-two-point-chowla,
commit d994ebab3f4e2baceafb299592dad49486b52fb1).
-/

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough

namespace Conjectures.Goldbach.DswProp26Sieve

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-! ## Section 1: Monic Irreducible Polynomial Counts and Euler Product Bounds -/

/-- The finite set of monic irreducible polynomials of exact degree `d` over `F`. -/
def primesAtDegree (F : Type*) [Field F] [Fintype F] (d : ℕ) : Finset F[X] :=
  ((Finset.univ : Finset (M F d)).image Subtype.val).filter Irreducible

theorem mem_primesAtDegree_iff {d : ℕ} {P : F[X]} :
    P ∈ primesAtDegree F d ↔ P.Monic ∧ P.natDegree = d ∧ Irreducible P := by
  simp only [primesAtDegree, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨Q, hQm, hQd⟩, rfl⟩, hQi⟩
    exact ⟨hQm, hQd, hQi⟩
  · rintro ⟨hPm, hPd, hPi⟩
    exact ⟨⟨⟨P, hPm, hPd⟩, rfl⟩, hPi⟩

theorem card_primesAtDegree_one :
    (primesAtDegree F 1).card = Fintype.card F := by
  have h : primesAtDegree F 1 = (Finset.univ : Finset (M F 1)).image Subtype.val := by
    ext P
    simp only [mem_primesAtDegree_iff, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hPm, hPd, _⟩
      exact ⟨⟨P, hPm, hPd⟩, rfl⟩
    · rintro ⟨⟨Q, hQm, hQd⟩, rfl⟩
      exact ⟨hQm, hQd, Polynomial.irreducible_of_degree_eq_one
        (by rw [Polynomial.degree_eq_natDegree hQm.ne_zero, hQd]; rfl)⟩
  rw [h, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, card_M, pow_one]

theorem smallPrimes_eq_biUnion (y : ℕ) :
    smallPrimes (F := F) y = (Finset.Icc 1 y).biUnion (primesAtDegree F) := by
  ext P
  simp only [mem_smallPrimes, mem_biUnion, mem_Icc, mem_primesAtDegree_iff]
  constructor
  · rintro ⟨hPm, hPi, hle⟩
    exact ⟨P.natDegree, ⟨hPi.natDegree_pos, hle⟩, hPm, rfl, hPi⟩
  · rintro ⟨d, ⟨_, hle⟩, hPm, rfl, hPi⟩
    exact ⟨hPm, hPi, hle⟩

theorem pairwiseDisjoint_primesAtDegree :
    Pairwise (Function.onFun Disjoint (primesAtDegree F)) := by
  intro d₁ d₂ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro P h1 h2
  exact hne ((mem_primesAtDegree_iff.mp h1).2.1.symm.trans (mem_primesAtDegree_iff.mp h2).2.1)

/-- Exact degree-weighted prime polynomial identity `q^n = ∑_{d ∣ n} d * π_q(d)`. -/
theorem prime_divisor_degree_count {n : ℕ} (hn : 0 < n) :
    Fintype.card F ^ n = ∑ d ∈ n.divisors, d * (primesAtDegree F d).card := by
  let f : F[X] := X ^ (Fintype.card F ^ n) - X
  have hqn1 : 1 < Fintype.card F ^ n := Nat.one_lt_pow hn.ne' Fintype.one_lt_card
  have hfm : f.Monic := Polynomial.monic_X_pow_sub (by
    rw [Polynomial.degree_X]; exact_mod_cast hqn1)
  have hdeg : f.natDegree = Fintype.card F ^ n := Polynomial.natDegree_X_pow_sub_X hqn1
  have hSQ : Squarefree f := by
    apply Polynomial.Separable.squarefree
    have hpow : ((Fintype.card F ^ n : ℕ) : F) = 0 := by
      rw [Nat.cast_pow, FiniteField.cast_card_eq_zero F, zero_pow hn.ne']
    rw [Polynomial.separable_def, derivative_sub, derivative_X_pow, derivative_X,
      hpow, C_0, zero_mul, zero_sub]
    exact isCoprime_one_right.neg_right
  let S := (normalizedFactors f).toFinset
  have hfp : ∀ P ∈ S, Irreducible P ∧ P.Monic ∧ P ∣ f := fun P hp =>
    (Polynomial.mem_normalizedFactors_iff hfm.ne_zero).mp (Multiset.mem_toFinset.mp hp)
  have hnd := (squarefree_iff_nodup_normalizedFactors hfm.ne_zero).mp hSQ
  have hprod : (∏ P ∈ S, P) = f := by
    rw [show (∏ P ∈ S, P) = S.val.prod by simp [Finset.prod_val]]
    dsimp only [S]
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
      prod_normalizedFactors_eq hfm.ne_zero, hfm.normalize_eq_self]
  have hmap : ∀ A ∈ S, A.natDegree ∈ n.divisors := fun A ha => by
    have h := hfp A ha
    exact Nat.mem_divisors.mpr
      ⟨(h.1.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)).mpr
        (by simpa only [f, Nat.card_eq_fintype_card] using h.2.2), hn.ne'⟩
  have hfib : ∀ d ∈ n.divisors, S.filter (fun A => A.natDegree = d) = primesAtDegree F d := by
    intro d hd
    ext A
    simp only [mem_filter, mem_primesAtDegree_iff]
    constructor
    · rintro ⟨hA, hAd⟩
      have h := hfp A hA
      exact ⟨h.2.1, hAd, h.1⟩
    · rintro ⟨hAm, hAd, hAi⟩
      have hdv : A ∣ f := by
        have hdn : A.natDegree ∣ n := hAd ▸ Nat.dvd_of_mem_divisors hd
        simpa only [f, Nat.card_eq_fintype_card] using
          (hAi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)).mp hdn
      exact ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hfm.ne_zero).mpr
        ⟨hAi, hAm, hdv⟩), hAd⟩
  calc
    Fintype.card F ^ n = (∏ A ∈ S, A).natDegree := by rw [hprod, hdeg]
    _ = ∑ A ∈ S, A.natDegree := natDegree_prod_of_monic _ _ fun A ha => (hfp A ha).2.1
    _ = ∑ d ∈ n.divisors, ∑ A ∈ S.filter (fun A => A.natDegree = d), A.natDegree :=
        (sum_fiberwise_of_maps_to hmap (fun A : F[X] => A.natDegree)).symm
    _ = ∑ d ∈ n.divisors, d * (primesAtDegree F d).card := by
        refine sum_congr rfl fun d hd => ?_
        rw [hfib d hd]
        have hcongr : ∀ A ∈ primesAtDegree F d, A.natDegree = d := fun A hA =>
          (mem_primesAtDegree_iff.mp hA).2.1
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]

private theorem twice_geom_sum_le (q m : ℕ) (hq : 3 ≤ q) :
    2 * ∑ d ∈ Finset.Icc 1 m, q ^ d ≤ q ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    rw [hI, Finset.sum_insert (show m + 1 ∉ Finset.Icc 1 m by simp)]
    calc
      2 * (q ^ (m + 1) + ∑ d ∈ Finset.Icc 1 m, q ^ d) ≤ 3 * q ^ (m + 1) := by omega
      _ ≤ q ^ (m + 1 + 1) := by
        rw [pow_succ, mul_comm 3]
        exact Nat.mul_le_mul_left _ hq

/-- Two-sided prime-polynomial counting bound for `q ≥ 3` and `d ≥ 1`:
`d * π_q(d) ≤ q^d ≤ d * π_q(d) + q^(d/2 + 1)`. -/
theorem card_primesAtDegree_bounds (hq : 3 ≤ Fintype.card F) {d : ℕ} (hd : 0 < d) :
    d * (primesAtDegree F d).card ≤ Fintype.card F ^ d ∧
      Fintype.card F ^ d ≤ d * (primesAtDegree F d).card + Fintype.card F ^ (d / 2 + 1) := by
  have hup : ∀ k : ℕ, 0 < k → k * (primesAtDegree F k).card ≤ Fintype.card F ^ k := fun k hk => by
    rw [prime_divisor_degree_count (F := F) hk]
    exact Finset.single_le_sum (f := fun m => m * (primesAtDegree F m).card)
      (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl k, hk.ne'⟩)
  refine ⟨hup d hd, ?_⟩
  let q := Fintype.card F
  let S := d.divisors.erase d
  have hsub : S ⊆ Finset.Icc 1 (d / 2) := by
    intro k hk
    obtain ⟨hne, hkd⟩ := mem_erase.mp hk
    have hdv := Nat.dvd_of_mem_divisors hkd
    have hpos := Nat.pos_of_mem_divisors hkd
    obtain ⟨m, hm⟩ := hdv
    have hm2 : 2 ≤ m := by
      by_contra h
      have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; exact hd.ne' hm
      have hm1 : m = 1 := by omega
      rw [hm1, mul_one] at hm
      exact hne hm.symm
    have hle : k * 2 ≤ d := (Nat.mul_le_mul_left k hm2).trans_eq hm.symm
    exact mem_Icc.mpr ⟨hpos, (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hle⟩
  have he := prime_divisor_degree_count (F := F) hd
  have hdmem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hd.ne'⟩
  rw [← Finset.sum_erase_add d.divisors (fun k => k * (primesAtDegree F k).card) hdmem] at he
  have hS : (∑ k ∈ S, k * (primesAtDegree F k).card) ≤ ∑ k ∈ Finset.Icc 1 (d / 2), q ^ k := by
    calc
      ∑ k ∈ S, k * (primesAtDegree F k).card
        ≤ ∑ k ∈ S, q ^ k := Finset.sum_le_sum fun k hk =>
            hup k (Nat.pos_of_mem_divisors (mem_of_mem_erase hk))
      _ ≤ ∑ k ∈ Finset.Icc 1 (d / 2), q ^ k := Finset.sum_le_sum_of_subset hsub
  have hg := twice_geom_sum_le q (d / 2) hq
  change q ^ d = (∑ k ∈ S, k * (primesAtDegree F k).card) + d * (primesAtDegree F d).card at he
  change q ^ d ≤ d * (primesAtDegree F d).card + q ^ (d / 2 + 1)
  omega

private theorem harmonic_sum_ge_log_succ (y : ℕ) :
    Real.log ((y : ℝ) + 1) ≤ ∑ d ∈ Finset.Icc 1 y, ((d : ℝ))⁻¹ := by
  induction y with
  | zero => simp
  | succ y ih =>
    have hI : Finset.Icc 1 (y + 1) = insert (y + 1) (Finset.Icc 1 y) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    rw [hI, Finset.sum_insert (show y + 1 ∉ Finset.Icc 1 y by simp)]
    have hy1pos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
    have hy2pos : (0 : ℝ) < (y : ℝ) + 2 := by positivity
    have hstep : Real.log ((y : ℝ) + 2) - Real.log ((y : ℝ) + 1) ≤ (((y + 1 : ℕ) : ℝ))⁻¹ := by
      rw [← Real.log_div hy2pos.ne' hy1pos.ne']
      have hdiv : ((y : ℝ) + 2) / ((y : ℝ) + 1) = 1 + (((y + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast; field_simp; ring
      rw [hdiv]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    push_cast at hstep ⊢
    rw [show (y : ℝ) + 1 + 1 = (y : ℝ) + 2 by ring]
    linarith

/-- Upper bound `∑_{d=1}^y 1/d ≤ 1 + log(y + 1)`. -/
theorem harmonic_sum_le_log (y : ℕ) :
    (∑ d ∈ Finset.Icc 1 y, ((d : ℝ))⁻¹) ≤ 1 + Real.log ((y : ℝ) + 1) := by
  have hmain : ∀ m : ℕ, 1 ≤ m → (∑ d ∈ Finset.Icc 1 m, ((d : ℝ))⁻¹) ≤ 1 + Real.log (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext d; simp only [mem_Icc, mem_insert]; omega
      rw [hI, Finset.sum_insert (show k + 1 ∉ Finset.Icc 1 k by simp)]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hstep : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hneg : 1 - (((k + 1 : ℕ) : ℝ))⁻¹ = (k : ℝ) / ((k : ℝ) + 1) := by
          push_cast; field_simp; ring
        have hexp := Real.add_one_le_exp (-(((k + 1 : ℕ) : ℝ))⁻¹)
        have hlog := Real.log_le_log (div_pos hkpos hk1pos) (by linarith [hexp, hneg])
        rw [Real.log_exp, Real.log_div hkpos.ne' hk1pos.ne'] at hlog
        push_cast at hlog ⊢
        linarith
      linarith
  cases y with
  | zero => simp
  | succ m =>
    have h1 := hmain (m + 1) (Nat.succ_pos m)
    have hlog : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith

/-- Elementary upper bound on the one-sided rough Euler product:
`∏_{P ∈ smallPrimes F y} (1 - q^{-deg P}) ≤ exp(2 q) / (y + 1)`. -/
theorem prod_one_sub_inv_le (hq : 3 ≤ Fintype.card F) (y : ℕ) :
    (∏ P ∈ smallPrimes (F := F) y, (1 - ((Fintype.card F : ℝ) ^ P.natDegree)⁻¹)) ≤
      Real.exp (2 * (Fintype.card F : ℝ)) / ((y : ℝ) + 1) := by
  let q : ℝ := Fintype.card F
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hterm : ∀ P ∈ smallPrimes (F := F) y,
      0 ≤ 1 - (q ^ P.natDegree)⁻¹ ∧ 1 - (q ^ P.natDegree)⁻¹ ≤ Real.exp (-(q ^ P.natDegree)⁻¹) := by
    intro P hP
    have hPdeg := (mem_smallPrimes.mp hP).2.1.natDegree_pos
    have hqP : (1 : ℝ) < q ^ P.natDegree :=
      (show (1 : ℝ) < q by linarith).trans_le (le_self_pow₀ (by linarith) hPdeg.ne')
    refine ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hqP.le), ?_⟩
    linarith [Real.add_one_le_exp (-(q ^ P.natDegree)⁻¹)]
  have hprod_le :
      (∏ P ∈ smallPrimes (F := F) y, (1 - (q ^ P.natDegree)⁻¹)) ≤
        Real.exp (-(∑ P ∈ smallPrimes (F := F) y, (q ^ P.natDegree)⁻¹)) := by
    calc
      (∏ P ∈ smallPrimes (F := F) y, (1 - (q ^ P.natDegree)⁻¹))
        ≤ ∏ P ∈ smallPrimes (F := F) y, Real.exp (-(q ^ P.natDegree)⁻¹) :=
          Finset.prod_le_prod₀ (fun P hP => (hterm P hP).1) (fun P hP => (hterm P hP).2)
      _ = Real.exp (∑ P ∈ smallPrimes (F := F) y, -(q ^ P.natDegree)⁻¹) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(∑ P ∈ smallPrimes (F := F) y, (q ^ P.natDegree)⁻¹)) := by
          rw [Finset.sum_neg_distrib]
  have hsum_eq :
      (∑ P ∈ smallPrimes (F := F) y, (q ^ P.natDegree)⁻¹) =
        ∑ d ∈ Finset.Icc 1 y, ((primesAtDegree F d).card : ℝ) / q ^ d := by
    rw [smallPrimes_eq_biUnion, Finset.sum_biUnion (fun _ _ _ _ hne => pairwiseDisjoint_primesAtDegree hne)]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hcongr : ∀ P ∈ primesAtDegree F d, (q ^ P.natDegree)⁻¹ = (q ^ d)⁻¹ := fun P hP => by
      rw [(mem_primesAtDegree_iff.mp hP).2.1]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  let r : ℝ := (Real.sqrt q)⁻¹
  have hsqrt_ge : (3 / 2 : ℝ) ≤ Real.sqrt q := by
    have h1 : ((3 / 2 : ℝ) ^ 2) ≤ q := by norm_num; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_le : r ≤ 2 / 3 := by
    dsimp only [r]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hgeom : (∑ d ∈ Finset.Icc 1 y, r ^ d) ≤ 2 := by
    have h1 : (∑ d ∈ Finset.Icc 1 y, r ^ d) = (∑ d ∈ Finset.range (y + 1), r ^ d) - 1 := by
      have h0 : 0 ∈ Finset.range (y + 1) := Finset.mem_range.mpr (Nat.succ_pos y)
      have heq : (Finset.range (y + 1)).erase 0 = Finset.Icc 1 y := by
        ext d; simp only [mem_erase, mem_range, mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ h0, heq, pow_zero]; ring
    have h2 : (∑ d ∈ Finset.range (y + 1), r ^ d) ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq (by linarith : r ≠ 1)]
      have hden : 0 < 1 - r := by linarith
      rw [show (r ^ (y + 1) - 1) / (r - 1) = (1 - r ^ (y + 1)) / (1 - r) by
        have : r - 1 ≠ 0 := by linarith
        field_simp; ring]
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hden.le) (by linarith [pow_nonneg hr_pos.le (y + 1)])
    have h3 : (1 - r)⁻¹ ≤ 3 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hsum_ge : Real.log ((y : ℝ) + 1) - 2 * q ≤ ∑ P ∈ smallPrimes (F := F) y, (q ^ P.natDegree)⁻¹ := by
    rw [hsum_eq]
    have hdeg_ge : ∀ d ∈ Finset.Icc 1 y,
        ((d : ℝ))⁻¹ - q * r ^ d ≤ ((primesAtDegree F d).card : ℝ) / q ^ d := by
      intro d hd
      have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hbdR : q ^ d ≤ (d : ℝ) * ((primesAtDegree F d).card : ℝ) + q ^ (d / 2 + 1) := by
        dsimp only [q]; exact_mod_cast (card_primesAtDegree_bounds (F := F) hq hdpos).2
      have hpow_le : q ^ (d / 2 + 1) / q ^ d ≤ q * r ^ d := by
        rw [pow_succ, mul_comm (q ^ (d / 2)) q, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hqpos.le
        have hsqrt_sq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hqpos.le
        rw [show q ^ d = (Real.sqrt q) ^ (2 * d) by rw [pow_mul, hsqrt_sq],
          show q ^ (d / 2) = (Real.sqrt q) ^ (2 * (d / 2)) by rw [pow_mul, hsqrt_sq]]
        have hnum : (Real.sqrt q) ^ (2 * (d / 2)) ≤ (Real.sqrt q) ^ d :=
          pow_le_pow_right₀ (by linarith) (Nat.mul_div_le d 2)
        have hden : (Real.sqrt q) ^ (2 * d) = (Real.sqrt q) ^ d * (Real.sqrt q) ^ d := by
          rw [← pow_add, two_mul]
        rw [hden, show r ^ d = ((Real.sqrt q) ^ d)⁻¹ by simp [r, inv_pow]]
        have hsp : 0 < (Real.sqrt q) ^ d := pow_pos (by linarith) d
        calc
          (Real.sqrt q) ^ (2 * (d / 2)) / ((Real.sqrt q) ^ d * (Real.sqrt q) ^ d)
            ≤ (Real.sqrt q) ^ d / ((Real.sqrt q) ^ d * (Real.sqrt q) ^ d) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = ((Real.sqrt q) ^ d)⁻¹ := by field_simp
      have hdiv := div_le_div_of_nonneg_right hbdR (by positivity : (0 : ℝ) ≤ (d : ℝ) * q ^ d)
      have hL : q ^ d / ((d : ℝ) * q ^ d) = ((d : ℝ))⁻¹ := by
        have hqn : q ^ d ≠ 0 := by positivity
        field_simp
      have hR : ((d : ℝ) * ((primesAtDegree F d).card : ℝ) + q ^ (d / 2 + 1)) / ((d : ℝ) * q ^ d) =
          ((primesAtDegree F d).card : ℝ) / q ^ d + (q ^ (d / 2 + 1) / q ^ d) / (d : ℝ) := by
        field_simp
      rw [hL, hR] at hdiv
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
      have hdiv_d : (q ^ (d / 2 + 1) / q ^ d) / (d : ℝ) ≤ q ^ (d / 2 + 1) / q ^ d :=
        div_le_self (by positivity) hd1
      linarith
    have hsum1 := Finset.sum_le_sum hdeg_ge
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum1
    have hharm := harmonic_sum_ge_log_succ y
    have hqg : q * ∑ d ∈ Finset.Icc 1 y, r ^ d ≤ 2 * q := by nlinarith
    linarith
  calc
    (∏ P ∈ smallPrimes (F := F) y, (1 - (q ^ P.natDegree)⁻¹))
      ≤ Real.exp (-(∑ P ∈ smallPrimes (F := F) y, (q ^ P.natDegree)⁻¹)) := hprod_le
    _ ≤ Real.exp (2 * q - Real.log ((y : ℝ) + 1)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (2 * q) / ((y : ℝ) + 1) := by
        rw [Real.exp_sub, Real.exp_log (by positivity)]

/-- Polynomial lower bound on the twin-prime local density factor `density y h`:
`(1/3)^(q + 3) / (y + 1)^3 ≤ ∏_{P ∈ smallPrimes F y} (1 - (if P ∣ h then 1 else 2) / q^{deg P})`. -/
theorem density_lower_bound (hq : 3 ≤ Fintype.card F) (y : ℕ) (h : F[X]) :
    (1 / 3 : ℝ) ^ (Fintype.card F + 3) / ((y : ℝ) + 1) ^ 3 ≤
      ∏ P ∈ smallPrimes (F := F) y,
        (1 - (if P ∣ h then 1 else 2 : ℝ) / (Fintype.card F : ℝ) ^ P.natDegree) := by
  let q : ℝ := Fintype.card F
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  let P1 := (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1)
  let P2 := (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)
  have hpart : smallPrimes (F := F) y = P1 ∪ P2 := by
    ext P
    simp only [P1, P2, mem_union, mem_filter]
    constructor
    · intro hP
      have hd := (mem_smallPrimes.mp hP).2.1.natDegree_pos
      by_cases h1 : P.natDegree = 1
      · exact Or.inl ⟨hP, h1⟩
      · exact Or.inr ⟨hP, by omega⟩
    · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  rw [hpart, Finset.prod_union hdisj]
  have hP1 : (1 / 3 : ℝ) ^ Fintype.card F ≤
      ∏ P ∈ P1, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree) := by
    have hcard : P1.card ≤ Fintype.card F := by
      have hsub : P1 ⊆ primesAtDegree F 1 := fun P hP => by
        obtain ⟨hPs, hPd⟩ := mem_filter.mp hP
        have h := mem_smallPrimes.mp hPs
        exact mem_primesAtDegree_iff.mpr ⟨h.1, hPd, h.2.1⟩
      exact (Finset.card_le_card hsub).trans_eq card_primesAtDegree_one
    calc
      (1 / 3 : ℝ) ^ Fintype.card F ≤ (1 / 3 : ℝ) ^ P1.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
      _ = ∏ _P ∈ P1, (1 / 3 : ℝ) := by simp
      _ ≤ ∏ P ∈ P1, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun P hP => ?_
          have hPd : P.natDegree = 1 := (mem_filter.mp hP).2
          rw [hPd, pow_one]
          have hnum : (if P ∣ h then 1 else 2 : ℝ) ≤ 2 := by split_ifs <;> norm_num
          have hdiv : (if P ∣ h then 1 else 2 : ℝ) / q ≤ 2 / 3 :=
            (div_le_div_of_nonneg_right hnum (by linarith)).trans
              (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq3)
          linarith
  have hP2 : (1 / 3 : ℝ) ^ 3 / ((y : ℝ) + 1) ^ 3 ≤
      ∏ P ∈ P2, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree) := by
    have hexp_pt : ∀ P ∈ P2,
        Real.exp (-(3 / q ^ P.natDegree)) ≤ 1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree := by
      intro P hP
      have hPd : 2 ≤ P.natDegree := (mem_filter.mp hP).2
      have hqd9 : (9 : ℝ) ≤ q ^ P.natDegree := by
        have h9 : (3 : ℝ) ^ 2 ≤ q ^ 2 := by nlinarith
        have h2 : q ^ 2 ≤ q ^ P.natDegree := pow_le_pow_right₀ (by linarith) hPd
        linarith
      have hnum : (if P ∣ h then 1 else 2 : ℝ) ≤ 2 := by split_ifs <;> norm_num
      have h1 : 1 - 2 / q ^ P.natDegree ≤ 1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree := by
        have := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ q ^ P.natDegree)
        linarith
      have h2 : Real.exp (-(3 / q ^ P.natDegree)) ≤ 1 - 2 / q ^ P.natDegree := by
        rw [Real.exp_neg]
        refine (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr ?_
        have he := Real.add_one_le_exp (3 / q ^ P.natDegree)
        have hpos : 0 ≤ 1 - 2 / q ^ P.natDegree := by
          have : 2 / q ^ P.natDegree ≤ 2 / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqd9
          linarith
        have hprod : 1 ≤ (1 + 3 / q ^ P.natDegree) * (1 - 2 / q ^ P.natDegree) := by
          have hNne : q ^ P.natDegree ≠ 0 := by positivity
          have heq : (1 + 3 / q ^ P.natDegree) * (1 - 2 / q ^ P.natDegree) - 1 =
              (q ^ P.natDegree - 6) / (q ^ P.natDegree) ^ 2 := by
            field_simp; ring
          have hnonneg : 0 ≤ (q ^ P.natDegree - 6) / (q ^ P.natDegree) ^ 2 :=
            div_nonneg (by linarith) (by positivity)
          linarith
        exact hprod.trans (mul_le_mul_of_nonneg_right (by linarith [he]) hpos)
      exact h2.trans h1
    have hsum_le : (∑ P ∈ P2, 3 / q ^ P.natDegree) ≤ 3 * (1 + Real.log ((y : ℝ) + 1)) := by
      calc
        (∑ P ∈ P2, 3 / q ^ P.natDegree)
          ≤ ∑ P ∈ smallPrimes (F := F) y, 3 / q ^ P.natDegree :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = 3 * ∑ P ∈ smallPrimes (F := F) y, (q ^ P.natDegree)⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 3 * ∑ d ∈ Finset.Icc 1 y, ((primesAtDegree F d).card : ℝ) / q ^ d := by
            congr 1
            rw [smallPrimes_eq_biUnion, Finset.sum_biUnion (fun _ _ _ _ hne => pairwiseDisjoint_primesAtDegree hne)]
            refine Finset.sum_congr rfl fun d _ => ?_
            have hcongr : ∀ P ∈ primesAtDegree F d, (q ^ P.natDegree)⁻¹ = (q ^ d)⁻¹ := fun P hP => by
              rw [(mem_primesAtDegree_iff.mp hP).2.1]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ 3 * ∑ d ∈ Finset.Icc 1 y, ((d : ℝ))⁻¹ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => ?_) (by norm_num)
            have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
            have hbd : (d : ℝ) * ((primesAtDegree F d).card : ℝ) ≤ q ^ d := by
              dsimp only [q]; exact_mod_cast (card_primesAtDegree_bounds (F := F) hq hdpos).1
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < q ^ d)]
            have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
            have := (le_inv_mul_iff₀ hdR).mpr (by linarith : (d : ℝ) * ((primesAtDegree F d).card : ℝ) ≤ q ^ d)
            linarith
        _ ≤ 3 * (1 + Real.log ((y : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (harmonic_sum_le_log y) (by norm_num)
    have hexp3 : (1 / 3 : ℝ) ^ 3 ≤ Real.exp (-3) := by
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have he3 : Real.exp 3 ≤ (3 : ℝ) ^ 3 := by
        rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        simpa using pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
      rw [Real.exp_neg, one_div, inv_pow]
      exact inv_anti₀ (Real.exp_pos 3) he3
    calc
      (1 / 3 : ℝ) ^ 3 / ((y : ℝ) + 1) ^ 3
        ≤ Real.exp (-3) / ((y : ℝ) + 1) ^ 3 := div_le_div_of_nonneg_right hexp3 (by positivity)
      _ = Real.exp (-(3 * (1 + Real.log ((y : ℝ) + 1)))) := by
          rw [show -(3 * (1 + Real.log ((y : ℝ) + 1))) = -3 - 3 * Real.log ((y : ℝ) + 1) by ring,
            Real.exp_sub, show (3 : ℝ) * Real.log ((y : ℝ) + 1) = (3 : ℕ) * Real.log ((y : ℝ) + 1) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by positivity)]
      _ ≤ Real.exp (-(∑ P ∈ P2, 3 / q ^ P.natDegree)) := Real.exp_le_exp.mpr (by linarith)
      _ = ∏ P ∈ P2, Real.exp (-(3 / q ^ P.natDegree)) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ ∏ P ∈ P2, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree) :=
          Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hexp_pt
  calc
    (1 / 3 : ℝ) ^ (Fintype.card F + 3) / ((y : ℝ) + 1) ^ 3
      = (1 / 3 : ℝ) ^ Fintype.card F * ((1 / 3 : ℝ) ^ 3 / ((y : ℝ) + 1) ^ 3) := by
        rw [pow_add]; ring
    _ ≤ (∏ P ∈ P1, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)) *
        (∏ P ∈ P2, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)) :=
        mul_le_mul hP1 hP2 (by positivity) (Finset.prod_nonneg fun P hP => by
          have hPd : P.natDegree = 1 := (mem_filter.mp hP).2
          rw [hPd, pow_one]
          have hnum : (if P ∣ h then 1 else 2 : ℝ) ≤ 2 := by split_ifs <;> norm_num
          have hdiv : (if P ∣ h then 1 else 2 : ℝ) / q ≤ 2 / 3 :=
            (div_le_div_of_nonneg_right hnum (by linarith)).trans
              (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq3)
          linarith)

/-! ## Section 2: Dyadic Blocks and General Event Bonferroni Sieve -/

/-- Upper degree cap of dyadic block `i` starting from `y`. -/
def dyadicCap (y : ℕ) : ℕ → ℕ
  | 0 => y
  | i + 1 => dyadicCap y i / 2

theorem dyadicCap_antitone (y : ℕ) : Antitone (dyadicCap y) :=
  antitone_nat_of_succ_le fun i => Nat.div_le_self _ 2

theorem dyadicCap_le_div_two_pow (y i : ℕ) : (dyadicCap y i : ℝ) ≤ (y : ℝ) * (1 / 2 : ℝ) ^ i := by
  induction i with
  | zero => simp [dyadicCap]
  | succ i ih =>
    have h2 : (dyadicCap y (i + 1) : ℝ) ≤ (dyadicCap y i : ℝ) / 2 := by
      have : 2 * (dyadicCap y i / 2) ≤ dyadicCap y i := Nat.mul_div_le _ 2
      have hR : (2 : ℝ) * ((dyadicCap y i / 2 : ℕ) : ℝ) ≤ (dyadicCap y i : ℝ) := by exact_mod_cast this
      simp only [dyadicCap]; linarith
    calc
      (dyadicCap y (i + 1) : ℝ) ≤ (dyadicCap y i : ℝ) / 2 := h2
      _ ≤ (y : ℝ) * (1 / 2 : ℝ) ^ i / 2 := by linarith
      _ = (y : ℝ) * (1 / 2 : ℝ) ^ (i + 1) := by rw [pow_succ]; ring

theorem dyadicCap_eq_zero_of_ge (y : ℕ) : dyadicCap y (y + 1) = 0 := by
  have hle : ∀ i m : ℕ, dyadicCap m i ≤ m / 2 ^ i := by
    intro i
    induction i with
    | zero => intro m; simp [dyadicCap]
    | succ i ih =>
      intro m
      simp only [dyadicCap]
      calc
        dyadicCap m i / 2 ≤ (m / 2 ^ i) / 2 := Nat.div_le_div_right (ih m)
        _ = m / (2 ^ i * 2) := Nat.div_div_eq_div_mul _ _ _
        _ = m / 2 ^ (i + 1) := by rw [pow_succ]
  have hlt : y < 2 ^ (y + 1) := (Nat.lt_two_pow_self (n := y)).trans
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self y))
  exact Nat.eq_zero_of_le_zero ((hle (y + 1) y).trans_eq (Nat.div_eq_of_lt hlt))

/-- The `i`-th dyadic block of a finite set of polynomials `T`. -/
def dyadicBlock (T : Finset F[X]) (y i : ℕ) : Finset F[X] :=
  T.filter fun P => dyadicCap y (i + 1) < P.natDegree ∧ P.natDegree ≤ dyadicCap y i

theorem dyadicBlock_disjoint (T : Finset F[X]) (y : ℕ) :
    Pairwise (Function.onFun Disjoint (dyadicBlock T y)) := by
  intro i j hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro P hi hj
  obtain ⟨_, hil, hiu⟩ := mem_filter.mp hi
  obtain ⟨_, hjl, hju⟩ := mem_filter.mp hj
  rcases lt_or_gt_of_ne hne with hij | hji
  · have : dyadicCap y j ≤ dyadicCap y (i + 1) := dyadicCap_antitone y hij
    omega
  · have : dyadicCap y i ≤ dyadicCap y (j + 1) := dyadicCap_antitone y hji
    omega

theorem dyadicBlock_cover (T : Finset F[X]) (y : ℕ)
    (hT : ∀ P ∈ T, 0 < P.natDegree ∧ P.natDegree ≤ y) :
    (Finset.range (y + 1)).biUnion (dyadicBlock T y) = T := by
  ext P
  simp only [mem_biUnion, mem_range, dyadicBlock, mem_filter]
  constructor
  · rintro ⟨_, _, hP, _, _⟩; exact hP
  · intro hP
    obtain ⟨hpos, hle⟩ := hT P hP
    have hex : ∃ i, i < y + 1 ∧ dyadicCap y (i + 1) < P.natDegree := by
      refine ⟨y, Nat.lt_succ_self y, ?_⟩
      rw [dyadicCap_eq_zero_of_ge]; exact hpos
    let i := Nat.find hex
    have hi := Nat.find_spec hex
    refine ⟨i, hi.1, hP, hi.2, ?_⟩
    cases hi0 : i with
    | zero => simpa [dyadicCap] using hle
    | succ k =>
      have hmin := Nat.find_min hex (show k < i by omega)
      have hk : k < y + 1 := by omega
      push_neg at hmin
      exact hmin hk

/-- Model avoidance product `∏_{P ∈ B} (1 - u P)`. -/
def sieveAvoid (u : F[X] → ℝ) (B : Finset F[X]) : ℝ :=
  ∏ P ∈ B, (1 - u P)

/-- Model even-order Bonferroni upper sum on block `B`. -/
def sieveUpper (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ r * ∑ L ∈ B.powersetCard r, ∏ P ∈ L, u P

/-- Model odd-order Bonferroni tail on block `B`. -/
def sieveTail (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ) : ℝ :=
  ∑ L ∈ B.powersetCard (2 * k + 1), ∏ P ∈ L, u P

theorem sieveUpper_eq_filter_powerset (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ) :
    sieveUpper u B k =
      ∑ L ∈ B.powerset.filter (fun L => L.card ≤ 2 * k), (-1 : ℝ) ^ L.card * ∏ P ∈ L, u P := by
  unfold sieveUpper
  have hpart : B.powerset.filter (fun L => L.card ≤ 2 * k) =
      (Finset.range (2 * k + 1)).biUnion (fun r => B.powersetCard r) := by
    ext L
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hsub, hcard⟩; exact ⟨L.card, by omega, hsub, rfl⟩
    · rintro ⟨r, hr, hsub, hcard⟩; exact ⟨hsub, by omega⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun L hL => by rw [(mem_powersetCard.mp hL).2]
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro L h1 h2
    exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)

theorem sieveBlock_bounds (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ)
    (hu0 : ∀ P ∈ B, 0 ≤ u P) (hu1 : ∀ P ∈ B, u P ≤ 1) :
    sieveAvoid u B ≤ sieveUpper u B k ∧
      sieveUpper u B k - sieveAvoid u B ≤ sieveTail u B k := by
  let w (S : Finset F[X]) : ℝ := (∏ P ∈ S, u P) * (∏ P ∈ B \ S, (1 - u P))
  have hw0 : ∀ S ∈ B.powerset, 0 ≤ w S := fun S hS =>
    mul_nonneg (Finset.prod_nonneg fun P hP => hu0 P (mem_powerset.mp hS hP))
      (Finset.prod_nonneg fun P hP => sub_nonneg.mpr (hu1 P (mem_sdiff.mp hP).1))
  have hpow_id : ∀ L ⊆ B, (∏ P ∈ L, u P) = ∑ S ∈ B.powerset.filter (fun S => L ⊆ S), w S := by
    intro L hLB
    have h1 : (∑ S ∈ B.powerset.filter (fun S => L ⊆ S), w S) =
        (∏ P ∈ L, u P) * ∑ T ∈ (B \ L).powerset, (∏ P ∈ T, u P) * (∏ P ∈ (B \ L) \ T, (1 - u P)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => S \ L) ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSB, _⟩ := mem_filter.mp hS
        exact mem_powerset.mpr (Finset.sdiff_subset_sdiff (mem_powerset.mp hSB) Subset.rfl)
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1L := (mem_filter.mp hS₁).2
        have h2L := (mem_filter.mp hS₂).2
        rw [← Finset.sdiff_union_of_subset h1L, ← Finset.sdiff_union_of_subset h2L, heq]
      · intro T hT
        have hTBL := mem_powerset.mp hT
        refine ⟨T ∪ L, mem_filter.mpr ⟨mem_powerset.mpr
          (Finset.union_subset (hTBL.trans Finset.sdiff_subset) hLB), Finset.subset_union_right⟩, ?_⟩
        ext x; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hxT | hxL, hxnL⟩
          · exact hxT
          · exact absurd hxL hxnL
        · intro hxT
          exact ⟨Or.inl hxT, (mem_sdiff.mp (hTBL hxT)).2⟩
      · intro S hS
        obtain ⟨hSB, hLS⟩ := mem_filter.mp hS
        have hdisj : Disjoint L (S \ L) := disjoint_sdiff_self_right
        have hU : L ∪ (S \ L) = S := Finset.union_sdiff_of_subset hLS
        have hsd : (B \ L) \ (S \ L) = B \ S := by
          ext x; simp only [mem_sdiff]
          constructor
          · rintro ⟨⟨hxB, hxnL⟩, hxn⟩
            exact ⟨hxB, fun hxS => hxn ⟨hxS, hxnL⟩⟩
          · rintro ⟨hxB, hxnS⟩
            exact ⟨⟨hxB, fun hxL => hxnS (hLS hxL)⟩, fun h => hxnS h.1⟩
        dsimp only [w]
        rw [hsd, ← mul_assoc, ← Finset.prod_union hdisj, hU]
    have h2 : (∑ T ∈ (B \ L).powerset, (∏ P ∈ T, u P) * (∏ P ∈ (B \ L) \ T, (1 - u P))) =
        ∏ P ∈ B \ L, (u P + (1 - u P)) := (Finset.prod_add u (fun P => 1 - u P) (B \ L)).symm
    have h3 : (∏ P ∈ B \ L, (u P + (1 - u P))) = 1 :=
      Finset.prod_eq_one fun P _ => by ring
    rw [h1, h2, h3, mul_one]
  have hAvoid_eq : sieveAvoid u B = ∑ S ∈ B.powerset, w S * OddTwin.Bonferroni.avoid S.card := by
    rw [Finset.sum_eq_single ∅]
    · simp [w, sieveAvoid, OddTwin.Bonferroni.avoid]
    · intro S _ hne
      have hpos : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      simp [OddTwin.Bonferroni.avoid, hpos]
    · intro h; exact absurd (mem_powerset.mpr (empty_subset B)) h
  have hUpper_eq : sieveUpper u B k = ∑ S ∈ B.powerset, w S * OddTwin.Bonferroni.upper S.card k := by
    rw [sieveUpper_eq_filter_powerset]
    calc
      ∑ L ∈ B.powerset.filter (fun L => L.card ≤ 2 * k), (-1 : ℝ) ^ L.card * ∏ P ∈ L, u P
        = ∑ L ∈ B.powerset.filter (fun L => L.card ≤ 2 * k),
            ∑ S ∈ B.powerset.filter (fun S => L ⊆ S), (-1 : ℝ) ^ L.card * w S := by
          refine Finset.sum_congr rfl fun L hL => ?_
          rw [hpow_id L (mem_powerset.mp (mem_filter.mp hL).1), Finset.mul_sum]
      _ = ∑ S ∈ B.powerset, w S * ∑ L ∈ S.powerset.filter (fun L => L.card ≤ 2 * k), (-1 : ℝ) ^ L.card := by
          trans (∑ L ∈ B.powerset, ∑ S ∈ B.powerset,
              if L.card ≤ 2 * k ∧ L ⊆ S then (-1 : ℝ) ^ L.card * w S else 0)
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun L _ => ?_
            by_cases hLc : L.card ≤ 2 * k
            · rw [if_pos hLc, Finset.sum_filter]
              refine Finset.sum_congr rfl fun S _ => by by_cases hLS : L ⊆ S <;> simp [hLc, hLS]
            · rw [if_neg hLc]
              exact (Finset.sum_eq_zero fun S _ => if_neg fun h => hLc h.1).symm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S hS => ?_
            have hSB := mem_powerset.mp hS
            rw [Finset.mul_sum, Finset.sum_filter]
            have hsub_eq : (∑ L ∈ S.powerset, if L.card ≤ 2 * k then w S * (-1 : ℝ) ^ L.card else 0) =
                ∑ L ∈ B.powerset, if L.card ≤ 2 * k ∧ L ⊆ S then (-1 : ℝ) ^ L.card * w S else 0 := by
              rw [← Finset.sum_filter, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun L _ => by ring
              ext L; simp only [mem_filter, mem_powerset]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1.trans hSB, h2, h1⟩, fun ⟨_, h2, h1⟩ => ⟨h1, h2⟩⟩
            exact hsub_eq.symm
      _ = ∑ S ∈ B.powerset, w S * OddTwin.Bonferroni.upper S.card k := by
          refine Finset.sum_congr rfl fun S _ => ?_
          congr 1
          have hpart : S.powerset.filter (fun L => L.card ≤ 2 * k) =
              (Finset.range (2 * k + 1)).biUnion (fun r => S.powersetCard r) := by
            ext L; simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨L.card, by omega, h1, rfl⟩
            · rintro ⟨r, hr, h1, h2⟩; exact ⟨h1, by omega⟩
          rw [hpart, Finset.sum_biUnion]
          · unfold OddTwin.Bonferroni.upper
            refine Finset.sum_congr rfl fun r _ => ?_
            have hc : ∀ L ∈ S.powersetCard r, (-1 : ℝ) ^ L.card = (-1 : ℝ) ^ r := fun L hL => by
              rw [(mem_powersetCard.mp hL).2]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]
          · intro r₁ _ r₂ _ hne
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro L h1 h2; exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
  have hTail_eq : sieveTail u B k = ∑ S ∈ B.powerset, w S * (S.card.choose (2 * k + 1) : ℝ) := by
    unfold sieveTail
    calc
      ∑ L ∈ B.powersetCard (2 * k + 1), ∏ P ∈ L, u P
        = ∑ L ∈ B.powersetCard (2 * k + 1), ∑ S ∈ B.powerset.filter (fun S => L ⊆ S), w S := by
          refine Finset.sum_congr rfl fun L hL => hpow_id L (mem_powersetCard.mp hL).1
      _ = ∑ S ∈ B.powerset, ∑ L ∈ S.powersetCard (2 * k + 1), w S := by
          trans (∑ L ∈ B.powerset, ∑ S ∈ B.powerset,
              if L.card = 2 * k + 1 ∧ L ⊆ S then w S else 0)
          · have hf : B.powerset.filter (fun L => L.card = 2 * k + 1) = B.powersetCard (2 * k + 1) := by
              ext L; simp [mem_powersetCard]
            rw [← hf, Finset.sum_filter]
            refine Finset.sum_congr rfl fun L _ => ?_
            by_cases hLc : L.card = 2 * k + 1
            · rw [if_pos hLc, Finset.sum_filter]
              refine Finset.sum_congr rfl fun S _ => by by_cases hLS : L ⊆ S <;> simp [hLc, hLS]
            · rw [if_neg hLc]
              exact (Finset.sum_eq_zero fun S _ => if_neg fun h => hLc h.1).symm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S hS => ?_
            have hSB := mem_powerset.mp hS
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext L; simp only [mem_filter, mem_powerset, mem_powersetCard]
            exact ⟨fun ⟨_, h2, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.trans hSB, h2, h1⟩⟩
      _ = ∑ S ∈ B.powerset, w S * (S.card.choose (2 * k + 1) : ℝ) := by
          refine Finset.sum_congr rfl fun S _ => by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]
  rw [hAvoid_eq, hUpper_eq, hTail_eq, ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_le_sum fun S hS =>
      mul_le_mul_of_nonneg_left (OddTwin.Bonferroni.block_bounds S.card k).2.1 (hw0 S hS),
    Finset.sum_le_sum fun S hS => ?_⟩
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (OddTwin.Bonferroni.block_bounds S.card k).2.2 (hw0 S hS)

theorem dyadicBlock_u_hitMass_le_three (hq : 3 ≤ Fintype.card F)
    (u : F[X] → ℝ) (T : Finset F[X]) (y i : ℕ)
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P)
    (hu : ∀ P ∈ T, u P ≤ 3 / (Fintype.card F : ℝ) ^ P.natDegree) :
    (∑ P ∈ dyadicBlock T y i, u P) ≤ 3 := by
  let q : ℝ := Fintype.card F
  let b := dyadicCap y i
  let a := dyadicCap y (i + 1) + 1
  have hb_eq : dyadicCap y (i + 1) = b / 2 := rfl
  let S := dyadicBlock T y i
  have hS_sub : S ⊆ (Finset.Icc a b).biUnion (primesAtDegree F) := fun P hP => by
    obtain ⟨hPT, hl, hu'⟩ := mem_filter.mp hP
    exact mem_biUnion.mpr ⟨P.natDegree, mem_Icc.mpr ⟨hl, hu'⟩,
      mem_primesAtDegree_iff.mpr ⟨(hT P hPT).1, rfl, (hT P hPT).2⟩⟩
  calc
    (∑ P ∈ S, u P) ≤ ∑ P ∈ S, 3 / q ^ P.natDegree :=
      Finset.sum_le_sum fun P hP => hu P (mem_filter.mp hP).1
    _ ≤ ∑ P ∈ (Finset.Icc a b).biUnion (primesAtDegree F), 3 / q ^ P.natDegree :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by positivity
    _ = ∑ d ∈ Finset.Icc a b, ∑ P ∈ primesAtDegree F d, 3 / q ^ P.natDegree :=
      Finset.sum_biUnion fun _ _ _ _ hne => pairwiseDisjoint_primesAtDegree hne
    _ ≤ ∑ d ∈ Finset.Icc a b, 3 / (d : ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hdpos : 0 < d := by have := (mem_Icc.mp hd).1; dsimp only [a] at this; omega
      have hcongr : ∀ P ∈ primesAtDegree F d, 3 / q ^ P.natDegree = 3 / q ^ d := fun P hP => by
        rw [(mem_primesAtDegree_iff.mp hP).2.1]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      have hbd : (d : ℝ) * ((primesAtDegree F d).card : ℝ) ≤ q ^ d := by
        dsimp only [q]; exact_mod_cast (card_primesAtDegree_bounds (F := F) hq hdpos).1
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
      have hqd : (0 : ℝ) < q ^ d := by positivity
      rw [show ((primesAtDegree F d).card : ℝ) * (3 / q ^ d) =
          3 * ((primesAtDegree F d).card : ℝ) / q ^ d by ring,
        div_le_div_iff₀ hqd hdR]
      nlinarith
    _ ≤ ∑ _d ∈ Finset.Icc a b, 3 / (a : ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have had : (a : ℝ) ≤ (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by dsimp only [a]; positivity
      exact div_le_div_of_nonneg_left (by norm_num) ha_pos had
    _ = ((Finset.Icc a b).card : ℝ) * (3 / (a : ℝ)) := by simp
    _ ≤ 3 := by
      have hcard : (Finset.Icc a b).card ≤ a := by
        rw [Nat.card_Icc]; dsimp only [a]; rw [hb_eq]; omega
      have hcardR : ((Finset.Icc a b).card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hcard
      have ha_pos : (0 : ℝ) < (a : ℝ) := by dsimp only [a]; positivity
      rw [show ((Finset.Icc a b).card : ℝ) * (3 / (a : ℝ)) =
          3 * ((Finset.Icc a b).card : ℝ) / (a : ℝ) by ring, div_le_iff₀ ha_pos]
      nlinarith

theorem sieveAvoid_ge_exp_neg_six_three (u : F[X] → ℝ) (B : Finset F[X])
    (hu0 : ∀ P ∈ B, 0 ≤ u P) (hu13 : ∀ P ∈ B, u P ≤ 1 / 3)
    (hMass : (∑ P ∈ B, u P) ≤ 3) :
    Real.exp (-6) ≤ sieveAvoid u B := by
  have hpt : ∀ P ∈ B, Real.exp (-2 * u P) ≤ 1 - u P := fun P hP => by
    have h0 := hu0 P hP
    have h1 := hu13 P hP
    rw [show -2 * u P = -(2 * u P) by ring, Real.exp_neg]
    refine (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr ?_
    have he := Real.add_one_le_exp (2 * u P)
    have hprod : 1 ≤ (1 + 2 * u P) * (1 - u P) := by nlinarith
    exact hprod.trans (mul_le_mul_of_nonneg_right (by linarith [he]) (by linarith))
  calc
    Real.exp (-6) ≤ Real.exp (-2 * ∑ P ∈ B, u P) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (∑ P ∈ B, (-2 * u P)) := by rw [Finset.mul_sum]
    _ = ∏ P ∈ B, Real.exp (-2 * u P) := Real.exp_sum _ _
    _ ≤ ∏ P ∈ B, (1 - u P) := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hpt

theorem sieveTail_le_exp_six_div (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ)
    (hu0 : ∀ P ∈ B, 0 ≤ u P) (hMass : (∑ P ∈ B, u P) ≤ 3) :
    sieveTail u B k ≤ Real.exp 6 / (2 : ℝ) ^ (2 * k + 1) := by
  let r := 2 * k + 1
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)).2
  calc
    sieveTail u B k * (2 : ℝ) ^ r
      = ∑ L ∈ B.powersetCard r, ∏ P ∈ L, (2 * u P) := by
        unfold sieveTail
        rw [mul_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L hL => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, (mem_powersetCard.mp hL).2]
    _ ≤ ∑ L ∈ B.powerset, ∏ P ∈ L, (2 * u P) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun L hL => mem_powerset.mpr (mem_powersetCard.mp hL).1)
          (fun L hL _ => Finset.prod_nonneg fun P hP => mul_nonneg (by norm_num) (hu0 P (mem_powerset.mp hL hP)))
    _ = ∏ P ∈ B, (1 + 2 * u P) := by
        rw [Finset.prod_one_add]
    _ ≤ ∏ P ∈ B, Real.exp (2 * u P) :=
        Finset.prod_le_prod₀ (fun P hP => by linarith [hu0 P hP])
          (fun P _ => by linarith [Real.add_one_le_exp (2 * u P)])
    _ = Real.exp (∑ P ∈ B, 2 * u P) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 6 := Real.exp_le_exp.mpr (by rw [← Finset.mul_sum]; linarith)

/-- Exponential relative bounds for the dyadic Bonferroni sieve over `P2 = {P ∈ smallPrimes F y : 2 ≤ deg P}`
with hit weights `0 ≤ u P ≤ 3 / q^{deg P}` and rank `K + i` (`K ≥ 10`). -/
theorem sieve_dyadic_exp_bounds_three (hq : 3 ≤ Fintype.card F) (u : F[X] → ℝ) (y K : ℕ) (hK : 10 ≤ K)
    (hu0 : ∀ P ∈ smallPrimes (F := F) y, 0 ≤ u P)
    (hu : ∀ P ∈ smallPrimes (F := F) y, 2 ≤ P.natDegree → u P ≤ 3 / (Fintype.card F : ℝ) ^ P.natDegree) :
    let P2 := (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)
    let J := Finset.range (y + 1)
    let B := dyadicBlock P2 y
    let V := ∏ P ∈ P2, (1 - u P)
    V ≤ (∏ i ∈ J, sieveUpper u (B i) (K + i)) ∧
    (∏ i ∈ J, sieveUpper u (B i) (K + i)) - V ≤ V * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K) ∧
    (∑ i ∈ J, sieveTail u (B i) (K + i) * ∏ j ∈ J.erase i, sieveUpper u (B j) (K + j)) ≤
      V * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K) := by
  dsimp only
  let P2 := (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)
  let J := Finset.range (y + 1)
  let B := dyadicBlock P2 y
  let v (i : ℕ) := sieveAvoid u (B i)
  let U (i : ℕ) := sieveUpper u (B i) (K + i)
  let E (i : ℕ) := sieveTail u (B i) (K + i)
  let δ (i : ℕ) : ℝ := Real.exp 12 / (2 : ℝ) ^ (2 * (K + i) + 1)
  have hP2_sub : P2 ⊆ smallPrimes (F := F) y := Finset.filter_subset _ _
  have hP2_props : ∀ P ∈ P2, P.Monic ∧ Irreducible P := fun P hP =>
    let h := mem_smallPrimes.mp (hP2_sub hP); ⟨h.1, h.2.1⟩
  have hB_sub : ∀ i, B i ⊆ P2 := fun i => Finset.filter_subset _ _
  have hu13 : ∀ P ∈ P2, u P ≤ 1 / 3 := fun P hP => by
    have hPd : 2 ≤ P.natDegree := (mem_filter.mp hP).2
    have hq9 : (9 : ℝ) ≤ (Fintype.card F : ℝ) ^ P.natDegree := by
      have hq3 : (3 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
      have h1 : (9 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by nlinarith
      exact h1.trans (pow_le_pow_right₀ (by linarith) hPd)
    exact (hu P (hP2_sub hP) hPd).trans
      ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq9).trans (by norm_num))
  have hV_eq : (∏ P ∈ P2, (1 - u P)) = ∏ i ∈ J, v i := by
    have hcov := dyadicBlock_cover P2 y fun P hP =>
      ⟨(mem_smallPrimes.mp (hP2_sub hP)).2.1.natDegree_pos, (mem_smallPrimes.mp (hP2_sub hP)).2.2⟩
    have hdisj : (J : Set ℕ).PairwiseDisjoint B := fun i _ j _ hne => dyadicBlock_disjoint P2 y hne
    conv_lhs => rw [← hcov, Finset.prod_biUnion hdisj]
    rfl
  have hv0 : ∀ i ∈ J, 0 ≤ v i := fun i _ =>
    Finset.prod_nonneg fun P hP => by linarith [hu13 P (hB_sub i hP)]
  have hMass : ∀ i ∈ J, (∑ P ∈ B i, u P) ≤ 3 := fun i _ =>
    dyadicBlock_u_hitMass_le_three hq u P2 y i hP2_props (fun P hP => hu P (hP2_sub hP) (mem_filter.mp hP).2)
  have hblk : ∀ i ∈ J, v i ≤ U i ∧ U i - v i ≤ E i := fun i _ =>
    sieveBlock_bounds u (B i) (K + i) (fun P hP => hu0 P (hP2_sub (hB_sub i hP)))
      (fun P hP => by linarith [hu13 P (hB_sub i hP)])
  have hrel : ∀ i ∈ J, E i ≤ δ i * v i := fun i hi => by
    have hE := sieveTail_le_exp_six_div u (B i) (K + i) (fun P hP => hu0 P (hP2_sub (hB_sub i hP))) (hMass i hi)
    have hv := sieveAvoid_ge_exp_neg_six_three u (B i) (fun P hP => hu0 P (hP2_sub (hB_sub i hP)))
      (fun P hP => hu13 P (hB_sub i hP)) (hMass i hi)
    calc
      E i ≤ Real.exp 6 / (2 : ℝ) ^ (2 * (K + i) + 1) := hE
      _ = (Real.exp 12 / (2 : ℝ) ^ (2 * (K + i) + 1)) * Real.exp (-6) := by
          rw [show (12 : ℝ) = 6 + 6 by norm_num, Real.exp_add, mul_div_right_comm, mul_assoc,
            ← Real.exp_add, show (6 : ℝ) + -6 = 0 by norm_num, Real.exp_zero, mul_one]
      _ ≤ δ i * v i := mul_le_mul_of_nonneg_left hv (by positivity)
  have hU_exp : ∀ i ∈ J, U i ≤ v i * Real.exp (δ i) := fun i hi => by
    have h1 : U i ≤ v i * (1 + δ i) := by linarith [(hblk i hi).2, hrel i hi]
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (δ i)]) (hv0 i hi))
  have hexp12_le : Real.exp 12 ≤ (2 : ℝ) ^ 18 := by
    have he1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h12 : Real.exp 12 = (Real.exp 1) ^ 12 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h12]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 12).trans (by norm_num)
  have hδ_sum : (∑ i ∈ J, δ i) ≤ (2 : ℝ) ^ 18 / (4 : ℝ) ^ K := by
    have hpt : ∀ i ∈ J, δ i ≤ ((2 : ℝ) ^ 18 / (2 * (4 : ℝ) ^ K)) * (1 / 4 : ℝ) ^ i := fun i _ => by
      dsimp only [δ]
      rw [show 2 * (K + i) + 1 = 2 * K + 2 * i + 1 by omega, pow_succ, pow_add,
        show (2 : ℝ) ^ (2 * K) = (4 : ℝ) ^ K by rw [pow_mul]; norm_num,
        show (2 : ℝ) ^ (2 * i) = (4 : ℝ) ^ i by rw [pow_mul]; norm_num,
        one_div, inv_pow]
      have hpos : (0 : ℝ) < (4 : ℝ) ^ K * (4 : ℝ) ^ i * 2 := by positivity
      calc
        Real.exp 12 / ((4 : ℝ) ^ K * (4 : ℝ) ^ i * 2)
          ≤ (2 : ℝ) ^ 18 / ((4 : ℝ) ^ K * (4 : ℝ) ^ i * 2) := div_le_div_of_nonneg_right hexp12_le hpos.le
        _ = ((2 : ℝ) ^ 18 / (2 * (4 : ℝ) ^ K)) * ((4 : ℝ) ^ i)⁻¹ := by ring
    have hgeom : (∑ i ∈ J, (1 / 4 : ℝ) ^ i) ≤ 4 / 3 := by
      rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      have hnonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (y + 1) := by positivity
      have heq : ((1 / 4 : ℝ) ^ (y + 1) - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ (y + 1)) := by ring
      rw [heq]; linarith
    calc
      (∑ i ∈ J, δ i) ≤ ∑ i ∈ J, ((2 : ℝ) ^ 18 / (2 * (4 : ℝ) ^ K)) * (1 / 4 : ℝ) ^ i := Finset.sum_le_sum hpt
      _ = ((2 : ℝ) ^ 18 / (2 * (4 : ℝ) ^ K)) * ∑ i ∈ J, (1 / 4 : ℝ) ^ i := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ 18 / (2 * (4 : ℝ) ^ K)) * (4 / 3) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ (2 : ℝ) ^ 18 / (4 : ℝ) ^ K := by
          have : (0 : ℝ) < (4 : ℝ) ^ K := by positivity
          rw [show (2 : ℝ) ^ 18 / (2 * (4 : ℝ) ^ K) * (4 / 3) = (2 / 3) * ((2 : ℝ) ^ 18 / (4 : ℝ) ^ K) by ring]
          linarith [div_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ 18 by positivity) this.le]
  have hδ_le_half : (∑ i ∈ J, δ i) ≤ 1 / 2 := by
    have h4K : (2 : ℝ) ^ 20 ≤ (4 : ℝ) ^ K := by
      rw [show (4 : ℝ) ^ K = (2 : ℝ) ^ (2 * K) by rw [pow_mul]; norm_num]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (∑ i ∈ J, δ i) ≤ (2 : ℝ) ^ 18 / (4 : ℝ) ^ K := hδ_sum
      _ ≤ (2 : ℝ) ^ 18 / (2 : ℝ) ^ 20 := div_le_div_of_nonneg_left (by positivity) (by positivity) h4K
      _ = 1 / 4 := by norm_num
      _ ≤ 1 / 2 := by norm_num
  have hexp_σ : Real.exp (∑ i ∈ J, δ i) ≤ 2 := by
    calc
      Real.exp (∑ i ∈ J, δ i) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hδ_le_half
      _ ≤ 2 := by
          have h1 := Real.exp_one_lt_d9.le
          have h2 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2)]
  have hE_bound : (∑ i ∈ J, E i * ∏ j ∈ J.erase i, U j) ≤
      (∏ P ∈ P2, (1 - u P)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K) := by
    rw [hV_eq]
    have hterm : ∀ i ∈ J, E i * ∏ j ∈ J.erase i, U j ≤
        δ i * (∏ j ∈ J, v j) * Real.exp (∑ j ∈ J, δ j) := fun i hi => by
      have hprod_U : (∏ j ∈ J.erase i, U j) ≤ (∏ j ∈ J.erase i, v j) * Real.exp (∑ j ∈ J.erase i, δ j) := by
        calc
          (∏ j ∈ J.erase i, U j) ≤ ∏ j ∈ J.erase i, (v j * Real.exp (δ j)) :=
            Finset.prod_le_prod₀ (fun j hj => (hv0 j (mem_of_mem_erase hj)).trans (hblk j (mem_of_mem_erase hj)).1)
              (fun j hj => hU_exp j (mem_of_mem_erase hj))
          _ = (∏ j ∈ J.erase i, v j) * ∏ j ∈ J.erase i, Real.exp (δ j) := Finset.prod_mul_distrib
          _ = (∏ j ∈ J.erase i, v j) * Real.exp (∑ j ∈ J.erase i, δ j) := by rw [Real.exp_sum]
      have hδ_sub : (∑ j ∈ J.erase i, δ j) ≤ ∑ j ∈ J, δ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i J) fun _ _ _ => by positivity
      calc
        E i * ∏ j ∈ J.erase i, U j
          ≤ (δ i * v i) * ((∏ j ∈ J.erase i, v j) * Real.exp (∑ j ∈ J.erase i, δ j)) :=
            mul_le_mul (hrel i hi) hprod_U (Finset.prod_nonneg fun j hj =>
              (hv0 j (mem_of_mem_erase hj)).trans (hblk j (mem_of_mem_erase hj)).1)
              (mul_nonneg (by positivity) (hv0 i hi))
        _ = δ i * (v i * ∏ j ∈ J.erase i, v j) * Real.exp (∑ j ∈ J.erase i, δ j) := by ring
        _ = δ i * (∏ j ∈ J, v j) * Real.exp (∑ j ∈ J.erase i, δ j) := by rw [Finset.mul_prod_erase _ _ hi]
        _ ≤ δ i * (∏ j ∈ J, v j) * Real.exp (∑ j ∈ J, δ j) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hδ_sub)
              (mul_nonneg (by positivity) (Finset.prod_nonneg hv0))
    calc
      ∑ i ∈ J, E i * ∏ j ∈ J.erase i, U j
        ≤ ∑ i ∈ J, δ i * (∏ j ∈ J, v j) * Real.exp (∑ j ∈ J, δ j) := Finset.sum_le_sum hterm
      _ = (∑ i ∈ J, δ i) * ((∏ j ∈ J, v j) * Real.exp (∑ j ∈ J, δ j)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ((2 : ℝ) ^ 18 / (4 : ℝ) ^ K) * ((∏ j ∈ J, v j) * 2) :=
          mul_le_mul hδ_sum (mul_le_mul_of_nonneg_left hexp_σ (Finset.prod_nonneg hv0))
            (mul_nonneg (Finset.prod_nonneg hv0) (Real.exp_pos _).le) (by positivity)
      _ = (∏ j ∈ J, v j) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K) := by ring
  have hpb := OddTwin.Bonferroni.product_bounds J v U E hv0 (fun i hi => (hblk i hi).1) (fun i hi => (hblk i hi).2)
  refine ⟨by rw [hV_eq]; linarith [hpb.1], ?_, hE_bound⟩
  rw [hV_eq] at hE_bound ⊢
  exact hpb.2.trans hE_bound

/-! ## Section 3: General Event Dyadic Sieve (Exact on Degree 1 + Dyadic Bonferroni on Degree ≥ 2) -/

/-- Exact degree-1 avoidance indicator times dyadic Bonferroni upper indicator on `deg ≥ 2`. -/
def eventUpperInd (y K : ℕ) {α : Type*} (bad : α → F[X] → Prop) (x : α) : ℝ :=
  let P1 := (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1)
  let P2 := (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)
  let J := Finset.range (y + 1)
  let B := dyadicBlock P2 y
  (∏ P ∈ P1, if bad x P then (0 : ℝ) else 1) *
    ∏ i ∈ J, OddTwin.Bonferroni.upper ((B i).filter (bad x)).card (K + i)

/-- Indicator that `x` avoids every small prime `P ∈ smallPrimes F y`. -/
def eventAvoidInd (y : ℕ) {α : Type*} (bad : α → F[X] → Prop) (x : α) : ℝ :=
  if ∀ P ∈ smallPrimes (F := F) y, ¬ bad x P then (1 : ℝ) else 0

/-- Tail witness indicator `E_act(x)` for `eventUpperInd x - eventAvoidInd x`. -/
def eventTailInd (y K : ℕ) {α : Type*} (bad : α → F[X] → Prop) (x : α) : ℝ :=
  let P1 := (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1)
  let P2 := (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)
  let J := Finset.range (y + 1)
  let B := dyadicBlock P2 y
  (∏ P ∈ P1, if bad x P then (0 : ℝ) else 1) *
    ∑ i ∈ J,
      (∑ L ∈ (B i).powersetCard (2 * (K + i) + 1), if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) *
      ∏ j ∈ J.erase i, OddTwin.Bonferroni.upper ((B j).filter (bad x)).card (K + j)

/-- Pointwise Bonferroni sandwich: `0 ≤ eventUpperInd - eventAvoidInd ≤ eventTailInd`. -/
theorem eventUpperInd_bounds (y K : ℕ) {α : Type*} (bad : α → F[X] → Prop) (x : α) :
    0 ≤ eventUpperInd (F := F) y K bad x - eventAvoidInd (F := F) y bad x ∧
      eventUpperInd (F := F) y K bad x - eventAvoidInd (F := F) y bad x ≤
        eventTailInd (F := F) y K bad x := by
  let P1 := (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1)
  let P2 := (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)
  let J := Finset.range (y + 1)
  let B := dyadicBlock P2 y
  have hcov : J.biUnion B = P2 := dyadicBlock_cover P2 y fun P hP =>
    ⟨(mem_smallPrimes.mp (mem_filter.mp hP).1).2.1.natDegree_pos,
      (mem_smallPrimes.mp (mem_filter.mp hP).1).2.2⟩
  let f1 : ℝ := ∏ P ∈ P1, if bad x P then (0 : ℝ) else 1
  have hf1_0 : 0 ≤ f1 := Finset.prod_nonneg fun P _ => by split_ifs <;> norm_num
  have hAvoid_eq : eventAvoidInd (F := F) y bad x =
      f1 * ∏ i ∈ J, OddTwin.Bonferroni.avoid ((B i).filter (bad x)).card := by
    unfold eventAvoidInd
    by_cases hav : ∀ P ∈ smallPrimes (F := F) y, ¬ bad x P
    · rw [if_pos hav]
      have h1 : f1 = 1 := Finset.prod_eq_one fun P hP => if_neg (hav P (mem_filter.mp hP).1)
      have h2 : (∏ i ∈ J, OddTwin.Bonferroni.avoid ((B i).filter (bad x)).card) = 1 :=
        Finset.prod_eq_one fun i _ => by
          have hemp : (B i).filter (bad x) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun P hP => hav P (mem_filter.mp (mem_filter.mp hP).1).1
          simp [hemp, OddTwin.Bonferroni.avoid]
      rw [h1, h2, mul_one]
    · rw [if_neg hav]
      push_neg at hav
      obtain ⟨P, hPs, hPbad⟩ := hav
      by_cases h1 : P.natDegree = 1
      · have hP1 : P ∈ P1 := mem_filter.mpr ⟨hPs, h1⟩
        have hf1z : f1 = 0 := Finset.prod_eq_zero hP1 (if_pos hPbad)
        rw [hf1z, zero_mul]
      · have hP2 : P ∈ P2 := mem_filter.mpr ⟨hPs, by have := (mem_smallPrimes.mp hPs).2.1.natDegree_pos; omega⟩
        rw [← hcov] at hP2
        obtain ⟨i, hiJ, hPBi⟩ := mem_biUnion.mp hP2
        have hne : ((B i).filter (bad x)).card ≠ 0 :=
          Finset.card_ne_zero.mpr ⟨P, mem_filter.mpr ⟨hPBi, hPbad⟩⟩
        have h2z : (∏ j ∈ J, OddTwin.Bonferroni.avoid ((B j).filter (bad x)).card) = 0 :=
          Finset.prod_eq_zero hiJ (by simp [OddTwin.Bonferroni.avoid, hne])
        rw [h2z, mul_zero]
  have hbpe := OddTwin.Bonferroni.block_product_error J
    (fun i => ((B i).filter (bad x)).card) (fun i => K + i)
  have htail_eq :
      (∑ i ∈ J, ((((B i).filter (bad x)).card.choose (2 * (K + i) + 1) : ℕ) : ℝ) *
          ∏ j ∈ J.erase i, OddTwin.Bonferroni.upper ((B j).filter (bad x)).card (K + j)) =
        ∑ i ∈ J,
          (∑ L ∈ (B i).powersetCard (2 * (K + i) + 1), if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) *
          ∏ j ∈ J.erase i, OddTwin.Bonferroni.upper ((B j).filter (bad x)).card (K + j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [OddTwin.Bonferroni.choose_eq_subset_witness]
  unfold eventUpperInd eventTailInd
  dsimp only
  rw [hAvoid_eq, ← mul_sub]
  refine ⟨mul_nonneg hf1_0 hbpe.1, ?_⟩
  rw [← htail_eq]
  exact mul_le_mul_of_nonneg_left hbpe.2 hf1_0

/-- General disjoint-block product expansion lemma: expanding a product of subset sums over
pairwise-disjoint blocks gives a single sum over combined subsets `L ⊆ ⋃ blocks`. -/
private theorem prod_disjoint_block_sum {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (blk : ι → Finset F[X])
    (hdisj : (I : Set ι).PairwiseDisjoint blk)
    (allow : ι → Finset (Finset F[X]))
    (hallow : ∀ i ∈ I, ∀ L ∈ allow i, L ⊆ blk i)
    (g : F[X] → ℝ) (sgn : ι → ℕ → ℝ) :
    (∏ i ∈ I, ∑ Li ∈ allow i, sgn i Li.card * ∏ P ∈ Li, g P) =
      ∑ L ∈ (I.biUnion blk).powerset.filter (fun L => ∀ i ∈ I, L ∩ blk i ∈ allow i),
        (∏ i ∈ I, sgn i (L ∩ blk i).card) * ∏ P ∈ L, g P := by
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun f _ => I.biUnion (fun i => if h : i ∈ I then f i h else ∅)) ?_ ?_ ?_ ?_
  · intro f hf
    have hfm := Finset.mem_pi.mp hf
    have hdisj_f : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (if h : i ∈ I then f i h else ∅) (if h : j ∈ I then f j h else ∅) := by
      intro i hi j hj hne
      rw [dif_pos hi, dif_pos hj]
      exact Disjoint.mono (hallow i hi _ (hfm i hi)) (hallow j hj _ (hfm j hj)) (hdisj hi hj hne)
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, fun i hi => ?_⟩
    · intro P hP
      obtain ⟨j, hj, hPj⟩ := mem_biUnion.mp hP
      rw [dif_pos hj] at hPj
      exact mem_biUnion.mpr ⟨j, hj, hallow j hj _ (hfm j hj) hPj⟩
    · have hinter : (I.biUnion (fun j => if h : j ∈ I then f j h else ∅)) ∩ blk i = f i hi := by
        ext P
        simp only [mem_inter, mem_biUnion]
        constructor
        · rintro ⟨⟨j, hj, hPj⟩, hPi⟩
          rw [dif_pos hj] at hPj
          have hjeq : j = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hj hi hne) (hallow j hj _ (hfm j hj) hPj) hPi
          subst hjeq; exact hPj
        · intro hPi
          exact ⟨⟨i, hi, by rw [dif_pos hi]; exact hPi⟩, hallow i hi _ (hfm i hi) hPi⟩
      rw [hinter]
      exact hfm i hi
  · intro f₁ hf₁ f₂ hf₂ heq
    have h1 := Finset.mem_pi.mp hf₁
    have h2 := Finset.mem_pi.mp hf₂
    funext i hi
    have hinter : ∀ (f : ∀ j ∈ I, Finset F[X]), (∀ j (hj : j ∈ I), f j hj ∈ allow j) →
        (I.biUnion (fun j => if h : j ∈ I then f j h else ∅)) ∩ blk i = f i hi := fun f hf => by
      ext P; simp only [mem_inter, mem_biUnion]
      constructor
      · rintro ⟨⟨j, hj, hPj⟩, hPi⟩
        rw [dif_pos hj] at hPj
        have hjeq : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hj hi hne) (hallow j hj _ (hf j hj) hPj) hPi
        subst hjeq; exact hPj
      · intro hPi
        exact ⟨⟨i, hi, by rw [dif_pos hi]; exact hPi⟩, hallow i hi _ (hf i hi) hPi⟩
    have e1 := hinter f₁ h1
    have e2 := hinter f₂ h2
    rw [← e1, ← e2, heq]
  · intro L hL
    obtain ⟨hLsub, hLallow⟩ := mem_filter.mp hL
    refine ⟨fun i _ => L ∩ blk i, Finset.mem_pi.mpr fun i hi => hLallow i hi, ?_⟩
    ext P
    simp only [mem_biUnion]
    constructor
    · rintro ⟨i, hi, hPi⟩
      rw [dif_pos hi] at hPi
      exact (mem_inter.mp hPi).1
    · intro hPL
      obtain ⟨i, hi, hPi⟩ := mem_biUnion.mp (mem_powerset.mp hLsub hPL)
      exact ⟨i, hi, by rw [dif_pos hi]; exact mem_inter.mpr ⟨hPL, hPi⟩⟩
  · intro f hf
    have hfm := Finset.mem_pi.mp hf
    have hinter : ∀ i (hi : i ∈ I), (I.biUnion (fun j => if h : j ∈ I then f j h else ∅)) ∩ blk i = f i hi := fun i hi => by
      ext P; simp only [mem_inter, mem_biUnion]
      constructor
      · rintro ⟨⟨j, hj, hPj⟩, hPi⟩
        rw [dif_pos hj] at hPj
        have hjeq : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hj hi hne) (hallow j hj _ (hfm j hj) hPj) hPi
        subst hjeq; exact hPj
      · intro hPi
        exact ⟨⟨i, hi, by rw [dif_pos hi]; exact hPi⟩, hallow i hi _ (hfm i hi) hPi⟩
    have hdisj_f : (I : Set ι).PairwiseDisjoint (fun j => if h : j ∈ I then f j h else ∅) := by
      intro i hi j hj hne
      have hi' : i ∈ I := Finset.mem_coe.mp hi
      have hj' : j ∈ I := Finset.mem_coe.mp hj
      change Disjoint _ _
      dsimp only
      rw [dif_pos hi', dif_pos hj']
      exact Disjoint.mono (hallow i hi' _ (hfm i hi')) (hallow j hj' _ (hfm j hj')) (hdisj hi hj hne)
    rw [Finset.prod_mul_distrib, Finset.prod_biUnion hdisj_f]
    congr 1
    · rw [← Finset.prod_attach I (fun i => sgn i _)]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      rw [hinter i hi]
    · rw [← Finset.prod_attach I (fun i => ∏ P ∈ if h : i ∈ I then f i h else ∅, g P)]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      rw [dif_pos hi]

/-- Valid subsets `L ⊆ smallPrimes F y` produced by expanding `eventUpperInd`. -/
def validUpperSubsets (F : Type*) [Field F] [Fintype F] (y K : ℕ) : Finset (Finset F[X]) :=
  let P2 := (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)
  let B := dyadicBlock P2 y
  (smallPrimes (F := F) y).powerset.filter fun L =>
    ∀ i ∈ Finset.range (y + 1), (L ∩ B i).card ≤ 2 * (K + i)

/-- Valid subsets `L ⊆ smallPrimes F y` produced by expanding the `i₀`-th block tail of `eventTailInd`. -/
def validTailSubsets (F : Type*) [Field F] [Fintype F] (y K i₀ : ℕ) : Finset (Finset F[X]) :=
  let P2 := (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)
  let B := dyadicBlock P2 y
  (smallPrimes (F := F) y).powerset.filter fun L =>
    (L ∩ B i₀).card = 2 * (K + i₀) + 1 ∧
      ∀ j ∈ (Finset.range (y + 1)).erase i₀, (L ∩ B j).card ≤ 2 * (K + j)

theorem natDegree_prod_subset_le_of_block_cards {y K : ℕ} {L : Finset F[X]}
    (hLsub : L ⊆ smallPrimes (F := F) y)
    (hcard : ∀ i ∈ Finset.range (y + 1),
      (L ∩ dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y i).card ≤
        2 * (K + i) + 1) :
    (∏ P ∈ L, P).natDegree ≤ Fintype.card F + (4 * K + 6) * y := by
  let P1 := (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1)
  let P2 := (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)
  let J := Finset.range (y + 1)
  let B := dyadicBlock P2 y
  have hmon : ∀ P ∈ L, P.Monic := fun P hP => (mem_smallPrimes.mp (hLsub hP)).1
  rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
  have hsplit : L = (L ∩ P1) ∪ (L ∩ P2) := by
    ext P; simp only [P1, P2, mem_union, mem_inter, mem_filter]
    constructor
    · intro hP
      have hd := (mem_smallPrimes.mp (hLsub hP)).2.1.natDegree_pos
      by_cases h1 : P.natDegree = 1
      · exact Or.inl ⟨hP, hLsub hP, h1⟩
      · exact Or.inr ⟨hP, hLsub hP, by omega⟩
    · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
  have hdisj12 : Disjoint (L ∩ P1) (L ∩ P2) := by
    rw [Finset.disjoint_left]; intro P h1 h2
    have := (mem_filter.mp (mem_inter.mp h1).2).2
    have := (mem_filter.mp (mem_inter.mp h2).2).2
    omega
  rw [hsplit, Finset.sum_union hdisj12]
  have hdeg1 : (∑ P ∈ L ∩ P1, P.natDegree) ≤ Fintype.card F := by
    have h1 : ∀ P ∈ L ∩ P1, P.natDegree = 1 := fun P hP => (mem_filter.mp (mem_inter.mp hP).2).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hsub : L ∩ P1 ⊆ primesAtDegree F 1 := fun P hP => by
      have hP1 := (mem_inter.mp hP).2
      have h := mem_smallPrimes.mp (mem_filter.mp hP1).1
      exact mem_primesAtDegree_iff.mpr ⟨h.1, (mem_filter.mp hP1).2, h.2.1⟩
    exact (Finset.card_le_card hsub).trans_eq card_primesAtDegree_one
  have hdeg2 : (∑ P ∈ L ∩ P2, P.natDegree) ≤ (4 * K + 6) * y := by
    have hcov : L ∩ P2 = J.biUnion (fun i => L ∩ B i) := by
      have hP2cov := dyadicBlock_cover P2 y fun P hP =>
        ⟨(mem_smallPrimes.mp (mem_filter.mp hP).1).2.1.natDegree_pos,
          (mem_smallPrimes.mp (mem_filter.mp hP).1).2.2⟩
      rw [← hP2cov, Finset.inter_biUnion]
    have hdisjB : (J : Set ℕ).PairwiseDisjoint (fun i => L ∩ B i) := fun i _ j _ hne =>
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (dyadicBlock_disjoint P2 y hne)
    rw [hcov, Finset.sum_biUnion hdisjB]
    have hR : ((∑ i ∈ J, ∑ P ∈ L ∩ B i, P.natDegree : ℕ) : ℝ) ≤ ((4 * K + 6) * y : ℝ) := by
      rw [Nat.cast_sum]
      have hstep : ∀ i ∈ J, ((∑ P ∈ L ∩ B i, P.natDegree : ℕ) : ℝ) ≤
          ((2 * (K : ℝ)) + 2 * (i : ℝ) + 1) * (dyadicCap y i : ℝ) := fun i hi => by
        have hsum_le : (∑ P ∈ L ∩ B i, P.natDegree) ≤ (L ∩ B i).card * dyadicCap y i := by
          calc
            (∑ P ∈ L ∩ B i, P.natDegree) ≤ ∑ _P ∈ L ∩ B i, dyadicCap y i :=
              Finset.sum_le_sum fun P hP => (mem_filter.mp (mem_inter.mp hP).2).2.2
            _ = (L ∩ B i).card * dyadicCap y i := by simp
        have hc : ((L ∩ B i).card : ℝ) ≤ 2 * (K : ℝ) + 2 * (i : ℝ) + 1 := by
          have := hcard i hi
          have hR' : ((L ∩ B i).card : ℝ) ≤ (2 * (K + i) + 1 : ℕ) := by exact_mod_cast this
          push_cast at hR'; linarith
        have hsumR : ((∑ P ∈ L ∩ B i, P.natDegree : ℕ) : ℝ) ≤ ((L ∩ B i).card : ℝ) * (dyadicCap y i : ℝ) := by
          exact_mod_cast hsum_le
        exact hsumR.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
      calc
        ∑ i ∈ J, ((∑ P ∈ L ∩ B i, P.natDegree : ℕ) : ℝ)
          ≤ ∑ i ∈ J, ((2 * (K : ℝ)) + 2 * (i : ℝ) + 1) * (dyadicCap y i : ℝ) := Finset.sum_le_sum hstep
        _ ≤ (2 * (2 * (K : ℝ)) + 6) * (y : ℝ) :=
            OddTwin.Bonferroni.dyadic_degree_allowance (2 * (K : ℝ)) (y : ℝ) (by positivity)
              (Nat.cast_nonneg _) (y + 1) (fun i => (dyadicCap y i : ℝ))
              (fun i _ => dyadicCap_le_div_two_pow y i)
        _ = ((4 * K + 6) * y : ℝ) := by ring
    exact_mod_cast hR
  omega

theorem mem_validUpperSubsets {y K : ℕ} {L : Finset F[X]} :
    L ∈ validUpperSubsets F y K ↔
      L ⊆ smallPrimes (F := F) y ∧
        ∀ i ∈ Finset.range (y + 1),
          (L ∩ dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y i).card ≤
            2 * (K + i) := by
  unfold validUpperSubsets
  simp only [mem_filter, mem_powerset]

theorem mem_validTailSubsets {y K i₀ : ℕ} {L : Finset F[X]} :
    L ∈ validTailSubsets F y K i₀ ↔
      L ⊆ smallPrimes (F := F) y ∧
        (L ∩ dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y i₀).card =
          2 * (K + i₀) + 1 ∧
        ∀ j ∈ (Finset.range (y + 1)).erase i₀,
          (L ∩ dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y j).card ≤
            2 * (K + j) := by
  unfold validTailSubsets
  simp only [mem_filter, mem_powerset]

theorem validUpperSubsets_natDegree_le {y K : ℕ} {L : Finset F[X]}
    (hL : L ∈ validUpperSubsets F y K) :
    (∏ P ∈ L, P).natDegree ≤ Fintype.card F + (4 * K + 6) * y := by
  obtain ⟨hLsub, hLcard⟩ := mem_validUpperSubsets.mp hL
  exact natDegree_prod_subset_le_of_block_cards hLsub fun i hi =>
    (hLcard i hi).trans (Nat.le_succ _)

theorem validTailSubsets_natDegree_le {y K i₀ : ℕ} {L : Finset F[X]}
    (hL : L ∈ validTailSubsets F y K i₀) :
    (∏ P ∈ L, P).natDegree ≤ Fintype.card F + (4 * K + 6) * y := by
  obtain ⟨hLsub, hi0, hother⟩ := mem_validTailSubsets.mp hL
  exact natDegree_prod_subset_le_of_block_cards hLsub fun i hi => by
    by_cases h : i = i₀
    · subst h; exact hi0.le
    · exact (hother i (mem_erase.mpr ⟨h, hi⟩)).trans (Nat.le_succ _)

/-- Number of subsets `L ⊆ smallPrimes F y` with `deg(∏ L) ≤ D` is at most `2 * q^D` (for `q ≥ 2`). -/
theorem card_smallPrimes_subsets_deg_le {y D : ℕ} :
    (((smallPrimes (F := F) y).powerset.filter (fun L => (∏ P ∈ L, P).natDegree ≤ D)).card : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ D := by
  let S := (smallPrimes (F := F) y).powerset.filter (fun L => (∏ P ∈ L, P).natDegree ≤ D)
  let T : Finset F[X] := (Finset.range (D + 1)).biUnion fun d => (Finset.univ : Finset (M F d)).image Subtype.val
  have hinj : Set.InjOn (fun L : Finset F[X] => ∏ P ∈ L, P) (S : Set (Finset F[X])) := by
    intro L₁ hL₁ L₂ hL₂ heq
    have hs1 : ∀ P ∈ L₁, P.Monic ∧ Irreducible P := fun P hP => by
      have h := mem_smallPrimes.mp (mem_powerset.mp (mem_filter.mp hL₁).1 hP); exact ⟨h.1, h.2.1⟩
    have hs2 : ∀ P ∈ L₂, P.Monic ∧ Irreducible P := fun P hP => by
      have h := mem_smallPrimes.mp (mem_powerset.mp (mem_filter.mp hL₂).1 hP); exact ⟨h.1, h.2.1⟩
    have hnf : ∀ L : Finset F[X], (∀ P ∈ L, P.Monic ∧ Irreducible P) →
        normalizedFactors (∏ P ∈ L, P) = L.val := fun L hL => by
      induction L using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        have ha := hL a (mem_cons_self a s)
        have hs : ∀ P ∈ s, P.Monic ∧ Irreducible P := fun P hP => hL P (mem_cons_of_mem hP)
        have hsm : (∏ P ∈ s, P).Monic := monic_prod_of_monic _ _ fun P hP => (hs P hP).1
        rw [Finset.prod_cons, normalizedFactors_mul ha.1.ne_zero hsm.ne_zero,
          normalizedFactors_irreducible ha.2, ha.1.normalize_eq_self, ih hs,
          Finset.cons_val, Multiset.singleton_add]
    have heq' : (∏ P ∈ L₁, P) = ∏ P ∈ L₂, P := heq
    have hv : L₁.val = L₂.val := by rw [← hnf L₁ hs1, ← hnf L₂ hs2, heq']
    exact Finset.val_injective hv
  have hmaps : Set.MapsTo (fun L : Finset F[X] => ∏ P ∈ L, P) (S : Set (Finset F[X])) (T : Set F[X]) := by
    intro L hL
    have hLsub := mem_powerset.mp (mem_filter.mp hL).1
    have hLdeg := (mem_filter.mp hL).2
    have hmon : (∏ P ∈ L, P).Monic := monic_prod_of_monic _ _ fun P hP => (mem_smallPrimes.mp (hLsub hP)).1
    exact mem_biUnion.mpr ⟨(∏ P ∈ L, P).natDegree, mem_range.mpr (Nat.lt_succ_of_le hLdeg),
      mem_image.mpr ⟨⟨∏ P ∈ L, P, hmon, rfl⟩, mem_univ _, rfl⟩⟩
  have hcardS : S.card ≤ T.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hcardT : T.card ≤ ∑ d ∈ Finset.range (D + 1), (Fintype.card F) ^ d := by
    calc
      T.card ≤ ∑ d ∈ Finset.range (D + 1), ((Finset.univ : Finset (M F d)).image Subtype.val).card :=
        Finset.card_biUnion_le
      _ = ∑ d ∈ Finset.range (D + 1), (Fintype.card F) ^ d := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, card_M]
  have hq2 : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hgeom : (∑ d ∈ Finset.range (D + 1), (Fintype.card F : ℝ) ^ d) ≤ 2 * (Fintype.card F : ℝ) ^ D := by
    rw [geom_sum_eq (by linarith : (Fintype.card F : ℝ) ≠ 1)]
    have hden : (1 : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by linarith
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ D := by positivity
    rw [div_le_iff₀ (by linarith)]
    rw [pow_succ]
    nlinarith
  have h1 : (S.card : ℝ) ≤ (∑ d ∈ Finset.range (D + 1), (Fintype.card F : ℝ) ^ d) := by
    exact_mod_cast hcardS.trans hcardT
  exact h1.trans hgeom

/-- Unified expansion of the degree-1 exact + degree-≥2 dyadic upper/tail products into a single
sum over subsets `L ⊆ smallPrimes F y`. -/
private theorem expand_P1_P2_product (y K : ℕ) (g : F[X] → ℝ) :
    let P1 := (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1)
    let P2 := (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)
    let J := Finset.range (y + 1)
    let B := dyadicBlock P2 y
    (∏ P ∈ P1, (1 - g P)) *
        (∏ i ∈ J, ∑ Li ∈ (B i).powerset.filter (fun L => L.card ≤ 2 * (K + i)),
          (-1 : ℝ) ^ Li.card * ∏ P ∈ Li, g P) =
      ∑ L ∈ validUpperSubsets F y K, (-1 : ℝ) ^ L.card * ∏ P ∈ L, g P := by
  dsimp only
  let P1 := (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1)
  let P2 := (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)
  let J := Finset.range (y + 1)
  let B := dyadicBlock P2 y
  -- Index `I := Option ℕ` where `none` is `P1` and `some i` (`i ∈ J`) is `B i`.
  let I : Finset (Option ℕ) := insert none (J.image some)
  let blk : Option ℕ → Finset F[X]
    | none => P1
    | some i => B i
  let allow : Option ℕ → Finset (Finset F[X])
    | none => P1.powerset
    | some i => (B i).powerset.filter (fun L => L.card ≤ 2 * (K + i))
  have hcov_P2 : J.biUnion B = P2 := dyadicBlock_cover P2 y fun P hP =>
    ⟨(mem_smallPrimes.mp (mem_filter.mp hP).1).2.1.natDegree_pos,
      (mem_smallPrimes.mp (mem_filter.mp hP).1).2.2⟩
  have hcov : I.biUnion blk = smallPrimes (F := F) y := by
    ext P
    simp only [I, mem_biUnion, mem_insert, mem_image]
    constructor
    · rintro ⟨o, rfl | ⟨i, hi, rfl⟩, hP⟩
      · exact (mem_filter.mp hP).1
      · exact (mem_filter.mp (mem_filter.mp hP).1).1
    · intro hP
      have hd := (mem_smallPrimes.mp hP).2.1.natDegree_pos
      by_cases h1 : P.natDegree = 1
      · exact ⟨none, Or.inl rfl, mem_filter.mpr ⟨hP, h1⟩⟩
      · have hP2 : P ∈ P2 := mem_filter.mpr ⟨hP, by omega⟩
        rw [← hcov_P2] at hP2
        obtain ⟨i, hi, hPi⟩ := mem_biUnion.mp hP2
        exact ⟨some i, Or.inr ⟨i, hi, rfl⟩, hPi⟩
  have hdisj : (I : Set (Option ℕ)).PairwiseDisjoint blk := by
    intro o₁ ho₁ o₂ ho₂ hne
    cases o₁ with
    | none =>
      cases o₂ with
      | none => exact absurd rfl hne
      | some j =>
        change Disjoint P1 (B j)
        rw [Finset.disjoint_left]; intro P h1 h2
        have := (mem_filter.mp h1).2
        have := (mem_filter.mp (mem_filter.mp h2).1).2
        omega
    | some i =>
      cases o₂ with
      | none =>
        change Disjoint (B i) P1
        rw [Finset.disjoint_left]; intro P h1 h2
        have := (mem_filter.mp (mem_filter.mp h1).1).2
        have := (mem_filter.mp h2).2
        omega
      | some j =>
        exact dyadicBlock_disjoint P2 y (fun h => hne (congrArg some h))
  have hallow : ∀ o ∈ I, ∀ L ∈ allow o, L ⊆ blk o := by
    intro o _ L hL
    cases o with
    | none => exact mem_powerset.mp hL
    | some i => exact mem_powerset.mp (mem_filter.mp hL).1
  have hP1 : (∏ P ∈ P1, (1 - g P)) = ∑ L1 ∈ P1.powerset, (-1 : ℝ) ^ L1.card * ∏ P ∈ L1, g P := by
    have hrw : (∏ P ∈ P1, (1 - g P)) = ∏ P ∈ P1, (1 + (-g P)) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [hrw, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun L1 _ => by rw [Finset.prod_neg]
  have hLHS : (∏ P ∈ P1, (1 - g P)) *
      (∏ i ∈ J, ∑ Li ∈ (B i).powerset.filter (fun L => L.card ≤ 2 * (K + i)),
        (-1 : ℝ) ^ Li.card * ∏ P ∈ Li, g P) =
      ∏ o ∈ I, ∑ Lo ∈ allow o, (-1 : ℝ) ^ Lo.card * ∏ P ∈ Lo, g P := by
    rw [Finset.prod_insert (by simp [I]), Finset.prod_image (fun _ _ _ _ h => Option.some.inj h), hP1]
  rw [hLHS, prod_disjoint_block_sum I blk hdisj allow hallow g (fun _ c => (-1 : ℝ) ^ c)]
  refine Finset.sum_congr ?_ fun L hL => ?_
  · ext L
    rw [mem_filter, mem_powerset, mem_validUpperSubsets, hcov]
    constructor
    · rintro ⟨hsub, hall⟩
      refine ⟨hsub, fun i hi => ?_⟩
      have h := hall (some i) (mem_insert_of_mem (mem_image_of_mem some hi))
      exact (mem_filter.mp h).2
    · rintro ⟨hsub, hcard⟩
      refine ⟨hsub, fun o ho => ?_⟩
      rcases mem_insert.mp ho with rfl | hmem
      · exact mem_powerset.mpr Finset.inter_subset_right
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hmem
        exact mem_filter.mpr ⟨mem_powerset.mpr Finset.inter_subset_right, hcard i hi⟩
  · congr 1
    have hLsub : L ⊆ I.biUnion blk := hcov ▸ (mem_validUpperSubsets.mp hL).1
    have hLpart : L = I.biUnion (fun o => L ∩ blk o) := by
      rw [← Finset.inter_biUnion, Finset.inter_eq_left.mpr hLsub]
    have hLdisj : (I : Set (Option ℕ)).PairwiseDisjoint (fun o => L ∩ blk o) := fun o₁ ho₁ o₂ ho₂ hne =>
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj ho₁ ho₂ hne)
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    conv_rhs => rw [hLpart, Finset.card_biUnion hLdisj]

private theorem expand_P1_P2_tail (y K i₀ : ℕ) (hi₀ : i₀ ∈ Finset.range (y + 1)) (g : F[X] → ℝ) :
    let P1 := (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1)
    let P2 := (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)
    let J := Finset.range (y + 1)
    let B := dyadicBlock P2 y
    (∏ P ∈ P1, (1 - g P)) *
        ((∑ Li ∈ (B i₀).powersetCard (2 * (K + i₀) + 1), ∏ P ∈ Li, g P) *
          ∏ j ∈ J.erase i₀, ∑ Lj ∈ (B j).powerset.filter (fun L => L.card ≤ 2 * (K + j)),
            (-1 : ℝ) ^ Lj.card * ∏ P ∈ Lj, g P) =
      ∑ L ∈ validTailSubsets F y K i₀,
        (-1 : ℝ) ^ (L.card - (2 * (K + i₀) + 1)) * ∏ P ∈ L, g P := by
  dsimp only
  let P1 := (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1)
  let P2 := (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)
  let J := Finset.range (y + 1)
  let B := dyadicBlock P2 y
  let I : Finset (Option ℕ) := insert none (J.image some)
  let blk : Option ℕ → Finset F[X]
    | none => P1
    | some i => B i
  let allow : Option ℕ → Finset (Finset F[X])
    | none => P1.powerset
    | some i => if i = i₀ then (B i).powersetCard (2 * (K + i) + 1)
        else (B i).powerset.filter (fun L => L.card ≤ 2 * (K + i))
  let sgn : Option ℕ → ℕ → ℝ
    | none, c => (-1 : ℝ) ^ c
    | some i, c => if i = i₀ then 1 else (-1 : ℝ) ^ c
  have hcov_P2 : J.biUnion B = P2 := dyadicBlock_cover P2 y fun P hP =>
    ⟨(mem_smallPrimes.mp (mem_filter.mp hP).1).2.1.natDegree_pos,
      (mem_smallPrimes.mp (mem_filter.mp hP).1).2.2⟩
  have hcov : I.biUnion blk = smallPrimes (F := F) y := by
    ext P
    simp only [I, mem_biUnion, mem_insert, mem_image]
    constructor
    · rintro ⟨o, rfl | ⟨i, hi, rfl⟩, hP⟩
      · exact (mem_filter.mp hP).1
      · exact (mem_filter.mp (mem_filter.mp hP).1).1
    · intro hP
      have hd := (mem_smallPrimes.mp hP).2.1.natDegree_pos
      by_cases h1 : P.natDegree = 1
      · exact ⟨none, Or.inl rfl, mem_filter.mpr ⟨hP, h1⟩⟩
      · have hP2 : P ∈ P2 := mem_filter.mpr ⟨hP, by omega⟩
        rw [← hcov_P2] at hP2
        obtain ⟨i, hi, hPi⟩ := mem_biUnion.mp hP2
        exact ⟨some i, Or.inr ⟨i, hi, rfl⟩, hPi⟩
  have hdisj : (I : Set (Option ℕ)).PairwiseDisjoint blk := by
    intro o₁ ho₁ o₂ ho₂ hne
    cases o₁ with
    | none =>
      cases o₂ with
      | none => exact absurd rfl hne
      | some j =>
        change Disjoint P1 (B j)
        rw [Finset.disjoint_left]; intro P h1 h2
        have := (mem_filter.mp h1).2
        have := (mem_filter.mp (mem_filter.mp h2).1).2
        omega
    | some i =>
      cases o₂ with
      | none =>
        change Disjoint (B i) P1
        rw [Finset.disjoint_left]; intro P h1 h2
        have := (mem_filter.mp (mem_filter.mp h1).1).2
        have := (mem_filter.mp h2).2
        omega
      | some j =>
        exact dyadicBlock_disjoint P2 y (fun h => hne (congrArg some h))
  have hallow : ∀ o ∈ I, ∀ L ∈ allow o, L ⊆ blk o := by
    intro o _ L hL
    cases o with
    | none => exact mem_powerset.mp hL
    | some i =>
      dsimp only [allow] at hL
      split_ifs at hL
      · exact (mem_powersetCard.mp hL).1
      · exact mem_powerset.mp (mem_filter.mp hL).1
  have hP1 : (∏ P ∈ P1, (1 - g P)) = ∑ L1 ∈ P1.powerset, (-1 : ℝ) ^ L1.card * ∏ P ∈ L1, g P := by
    have hrw : (∏ P ∈ P1, (1 - g P)) = ∏ P ∈ P1, (1 + (-g P)) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [hrw, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun L1 _ => by rw [Finset.prod_neg]
  have hLHS : (∏ P ∈ P1, (1 - g P)) *
      ((∑ Li ∈ (B i₀).powersetCard (2 * (K + i₀) + 1), ∏ P ∈ Li, g P) *
        ∏ j ∈ J.erase i₀, ∑ Lj ∈ (B j).powerset.filter (fun L => L.card ≤ 2 * (K + j)),
          (-1 : ℝ) ^ Lj.card * ∏ P ∈ Lj, g P) =
      ∏ o ∈ I, ∑ Lo ∈ allow o, sgn o Lo.card * ∏ P ∈ Lo, g P := by
    rw [Finset.prod_insert (by simp [I]), Finset.prod_image (fun _ _ _ _ h => Option.some.inj h),
      ← Finset.mul_prod_erase J _ hi₀, hP1]
    congr 1
    congr 1
    · dsimp only [allow, sgn]
      rw [if_pos rfl]
      refine Finset.sum_congr rfl fun Li _ => by rw [if_pos rfl, one_mul]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i₀ := (mem_erase.mp hj).1
      dsimp only [allow, sgn]
      rw [if_neg hne]
      refine Finset.sum_congr rfl fun Lj _ => by rw [if_neg hne]
  rw [hLHS, prod_disjoint_block_sum I blk hdisj allow hallow g sgn]
  refine Finset.sum_congr ?_ fun L hL => ?_
  · ext L
    rw [mem_filter, mem_powerset, mem_validTailSubsets, hcov]
    constructor
    · rintro ⟨hsub, hall⟩
      refine ⟨hsub, ?_, fun j hj => ?_⟩
      · have h := hall (some i₀) (mem_insert_of_mem (mem_image_of_mem some hi₀))
        dsimp only [allow] at h; rw [if_pos rfl] at h
        exact (mem_powersetCard.mp h).2
      · have h := hall (some j) (mem_insert_of_mem (mem_image_of_mem some (mem_of_mem_erase hj)))
        dsimp only [allow] at h; rw [if_neg (mem_erase.mp hj).1] at h
        exact (mem_filter.mp h).2
    · rintro ⟨hsub, hi0c, hother⟩
      refine ⟨hsub, fun o ho => ?_⟩
      rcases mem_insert.mp ho with rfl | hmem
      · exact mem_powerset.mpr Finset.inter_subset_right
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp hmem
        dsimp only [allow]
        by_cases hje : j = i₀
        · subst hje; rw [if_pos rfl]
          exact mem_powersetCard.mpr ⟨Finset.inter_subset_right, hi0c⟩
        · rw [if_neg hje]
          exact mem_filter.mpr ⟨mem_powerset.mpr Finset.inter_subset_right, hother j (mem_erase.mpr ⟨hje, hj⟩)⟩
  · congr 1
    have hLsub : L ⊆ I.biUnion blk := hcov ▸ (mem_validTailSubsets.mp hL).1
    have hLpart : L = I.biUnion (fun o => L ∩ blk o) := by
      rw [← Finset.inter_biUnion, Finset.inter_eq_left.mpr hLsub]
    have hLdisj : (I : Set (Option ℕ)).PairwiseDisjoint (fun o => L ∩ blk o) := fun o₁ ho₁ o₂ ho₂ hne =>
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj ho₁ ho₂ hne)
    have hsome_mem : some i₀ ∈ I := mem_insert_of_mem (mem_image_of_mem some hi₀)
    have hi0_card : (L ∩ blk (some i₀)).card = 2 * (K + i₀) + 1 :=
      (mem_validTailSubsets.mp hL).2.1
    rw [← Finset.mul_prod_erase I _ hsome_mem]
    have hs0 : sgn (some i₀) (L ∩ blk (some i₀)).card = 1 := by dsimp only [sgn]; rw [if_pos rfl]
    rw [hs0, one_mul]
    have hrest : (∏ x ∈ I.erase (some i₀), sgn x (L ∩ blk x).card) =
        ∏ x ∈ I.erase (some i₀), (-1 : ℝ) ^ (L ∩ blk x).card := by
      refine Finset.prod_congr rfl fun x hx => ?_
      cases x with
      | none => rfl
      | some j =>
        have hne : j ≠ i₀ := fun h => (mem_erase.mp hx).1 (congrArg some h)
        dsimp only [sgn]; rw [if_neg hne]
    rw [hrest, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hcard_sum : L.card = (L ∩ blk (some i₀)).card + ∑ x ∈ I.erase (some i₀), (L ∩ blk x).card := by
      conv_lhs => rw [hLpart, Finset.card_biUnion hLdisj, ← Finset.add_sum_erase I _ hsome_mem]
    omega

/-- **Signed Expansion of `eventUpperInd`** over `validUpperSubsets F y K` (every subset has coefficient `±1`). -/
theorem norm_sum_eventUpperInd_le (y K : ℕ) {α : Type*} (Ω : Finset α)
    (bad : α → F[X] → Prop) (c : α → ℂ) :
    ‖∑ x ∈ Ω, c x * (eventUpperInd (F := F) y K bad x : ℂ)‖ ≤
      ∑ L ∈ validUpperSubsets F y K, ‖∑ x ∈ Ω, if ∀ P ∈ L, bad x P then c x else 0‖ := by
  have hexp : ∀ x : α, eventUpperInd (F := F) y K bad x =
      ∑ L ∈ validUpperSubsets F y K, (-1 : ℝ) ^ L.card * (if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) := fun x => by
    let g : F[X] → ℝ := fun P => if bad x P then 1 else 0
    have hprod_g : ∀ L : Finset F[X], (∏ P ∈ L, g P) = if ∀ P ∈ L, bad x P then (1 : ℝ) else 0 := fun L => by
      by_cases hall : ∀ P ∈ L, bad x P
      · rw [if_pos hall]; exact Finset.prod_eq_one fun P hP => if_pos (hall P hP)
      · rw [if_neg hall]; push_neg at hall; obtain ⟨P, hPL, hnot⟩ := hall
        exact Finset.prod_eq_zero hPL (if_neg hnot)
    have hP1 : (∏ P ∈ (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1),
          if bad x P then (0 : ℝ) else 1) =
        ∏ P ∈ (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1), (1 - g P) :=
      Finset.prod_congr rfl fun P _ => by dsimp only [g]; split_ifs <;> ring
    have hBi : ∀ i ∈ Finset.range (y + 1),
        OddTwin.Bonferroni.upper ((dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y i).filter (bad x)).card (K + i) =
          ∑ Li ∈ (dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y i).powerset.filter (fun L => L.card ≤ 2 * (K + i)),
            (-1 : ℝ) ^ Li.card * ∏ P ∈ Li, g P := fun i _ => by
      rw [OddTwin.Bonferroni.upper_eq_subset_sum]
      let Bi := dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y i
      have hpart : Bi.powerset.filter (fun L => L.card ≤ 2 * (K + i)) =
          (Finset.range (2 * (K + i) + 1)).biUnion (fun r => Bi.powersetCard r) := by
        ext L; simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨L.card, by omega, h1, rfl⟩
        · rintro ⟨r, hr, h1, h2⟩; exact ⟨h1, by omega⟩
      rw [hpart, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.sum_congr rfl fun L hL => ?_
        rw [(mem_powersetCard.mp hL).2, hprod_g L]
        by_cases hall : ∀ P ∈ L, bad x P <;> simp [hall]
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro L h1 h2; exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
    unfold eventUpperInd; dsimp only
    rw [hP1, Finset.prod_congr rfl hBi, expand_P1_P2_product (F := F) y K g]
    exact Finset.sum_congr rfl fun L _ => by rw [hprod_g L]
  have hswap :
      (∑ x ∈ Ω, c x * (eventUpperInd (F := F) y K bad x : ℂ)) =
        ∑ L ∈ validUpperSubsets F y K,
          ((-1 : ℂ) ^ L.card) * ∑ x ∈ Ω, if ∀ P ∈ L, bad x P then c x else 0 := by
    calc
      (∑ x ∈ Ω, c x * (eventUpperInd (F := F) y K bad x : ℂ))
        = ∑ x ∈ Ω, ∑ L ∈ validUpperSubsets F y K,
            ((-1 : ℂ) ^ L.card) * (if ∀ P ∈ L, bad x P then c x else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hexp x, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun L _ => ?_
          by_cases hall : ∀ P ∈ L, bad x P
          · simp only [if_pos hall, mul_one, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
            ring
          · simp only [if_neg hall, mul_zero, Complex.ofReal_zero]
      _ = ∑ L ∈ validUpperSubsets F y K, ∑ x ∈ Ω,
            ((-1 : ℂ) ^ L.card) * (if ∀ P ∈ L, bad x P then c x else 0) := Finset.sum_comm
      _ = ∑ L ∈ validUpperSubsets F y K,
            ((-1 : ℂ) ^ L.card) * ∑ x ∈ Ω, if ∀ P ∈ L, bad x P then c x else 0 :=
          Finset.sum_congr rfl fun L _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun L _ => ?_)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- **General Event Dyadic Sieve Unsigned Tail Bound**:
Given an AP approximation on all subsets `L ⊆ smallPrimes F y` with `deg(∏ L) ≤ D_max`
(`D_max ≥ q + (4 K + 6) y`, `K ≥ 10`), the total nonnegative Bonferroni overshoot
`∑ x ∈ Ω, (eventUpperInd x - eventAvoidInd x)` is bounded by the relative tail
`M_W * (∏_{P ∈ smallPrimes F y} (1 - u P)) * (2^19 / 4^K)` plus `2 * (y + 1) * q^{D_max} * ε_abs`. -/
theorem dyadic_event_sieve_upper_tail (hq : 3 ≤ Fintype.card F)
    {y K D_max : ℕ} (hK : 10 ≤ K) (hDmax : Fintype.card F + (4 * K + 6) * y ≤ D_max)
    {α : Type*} (Ω : Finset α) (bad : α → F[X] → Prop)
    (u : F[X] → ℝ)
    (hu0 : ∀ P ∈ smallPrimes (F := F) y, 0 ≤ u P)
    (hu1 : ∀ P ∈ smallPrimes (F := F) y, u P ≤ 1)
    (hu2 : ∀ P ∈ smallPrimes (F := F) y, 2 ≤ P.natDegree → u P ≤ 3 / (Fintype.card F : ℝ) ^ P.natDegree)
    {M_W ε_abs : ℝ} (hMW0 : 0 ≤ M_W) (hε0 : 0 ≤ ε_abs)
    (hAP : ∀ L ⊆ smallPrimes (F := F) y, (∏ P ∈ L, P).natDegree ≤ D_max →
      |(∑ x ∈ Ω, if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) - M_W * ∏ P ∈ L, u P| ≤ ε_abs) :
    0 ≤ (∑ x ∈ Ω, (eventUpperInd (F := F) y K bad x - eventAvoidInd (F := F) y bad x)) ∧
      (∑ x ∈ Ω, (eventUpperInd (F := F) y K bad x - eventAvoidInd (F := F) y bad x)) ≤
        M_W * (∏ P ∈ smallPrimes (F := F) y, (1 - u P)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K) +
          2 * ((y : ℝ) + 1) * (Fintype.card F : ℝ) ^ D_max * ε_abs := by
  let P1 := (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1)
  let P2 := (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)
  let J := Finset.range (y + 1)
  let B := dyadicBlock P2 y
  have hnonneg : 0 ≤ ∑ x ∈ Ω, (eventUpperInd (F := F) y K bad x - eventAvoidInd (F := F) y bad x) :=
    Finset.sum_nonneg fun x _ => (eventUpperInd_bounds (F := F) y K bad x).1
  have hle_tail :
      (∑ x ∈ Ω, (eventUpperInd (F := F) y K bad x - eventAvoidInd (F := F) y bad x)) ≤
        ∑ x ∈ Ω, eventTailInd (F := F) y K bad x :=
    Finset.sum_le_sum fun x _ => (eventUpperInd_bounds (F := F) y K bad x).2
  -- Expand `∑ x ∈ Ω, eventTailInd x` block-by-block over `i₀ ∈ J`.
  have hTail_act_eq :
      (∑ x ∈ Ω, eventTailInd (F := F) y K bad x) =
        ∑ i₀ ∈ J, ∑ L ∈ validTailSubsets F y K i₀,
          (-1 : ℝ) ^ (L.card - (2 * (K + i₀) + 1)) *
            (∑ x ∈ Ω, if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) := by
    have hpt : ∀ x : α, eventTailInd (F := F) y K bad x =
        ∑ i₀ ∈ J, ∑ L ∈ validTailSubsets F y K i₀,
          (-1 : ℝ) ^ (L.card - (2 * (K + i₀) + 1)) * (if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) := fun x => by
      let g : F[X] → ℝ := fun P => if bad x P then 1 else 0
      have hprod_g : ∀ L : Finset F[X], (∏ P ∈ L, g P) = if ∀ P ∈ L, bad x P then (1 : ℝ) else 0 := fun L => by
        by_cases hall : ∀ P ∈ L, bad x P
        · rw [if_pos hall]; exact Finset.prod_eq_one fun P hP => if_pos (hall P hP)
        · rw [if_neg hall]; push_neg at hall; obtain ⟨P, hPL, hnot⟩ := hall
          exact Finset.prod_eq_zero hPL (if_neg hnot)
      have hP1 : (∏ P ∈ P1, if bad x P then (0 : ℝ) else 1) = ∏ P ∈ P1, (1 - g P) :=
        Finset.prod_congr rfl fun P _ => by dsimp only [g]; split_ifs <;> ring
      unfold eventTailInd; dsimp only
      rw [hP1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₀ hi₀ => ?_
      have hBj : ∀ j ∈ J.erase i₀,
          OddTwin.Bonferroni.upper ((B j).filter (bad x)).card (K + j) =
            ∑ Lj ∈ (B j).powerset.filter (fun L => L.card ≤ 2 * (K + j)),
              (-1 : ℝ) ^ Lj.card * ∏ P ∈ Lj, g P := fun j _ => by
        rw [OddTwin.Bonferroni.upper_eq_subset_sum]
        have hpart : (B j).powerset.filter (fun L => L.card ≤ 2 * (K + j)) =
            (Finset.range (2 * (K + j) + 1)).biUnion (fun r => (B j).powersetCard r) := by
          ext L; simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨L.card, by omega, h1, rfl⟩
          · rintro ⟨r, hr, h1, h2⟩; exact ⟨h1, by omega⟩
        rw [hpart, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun r _ => ?_
          refine Finset.sum_congr rfl fun L hL => ?_
          rw [(mem_powersetCard.mp hL).2, hprod_g L]
          by_cases hall : ∀ P ∈ L, bad x P <;> simp [hall]
        · intro r₁ _ r₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro L h1 h2; exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
      have hBi0 : (∑ Li ∈ (B i₀).powersetCard (2 * (K + i₀) + 1), if ∀ P ∈ Li, bad x P then (1 : ℝ) else 0) =
          ∑ Li ∈ (B i₀).powersetCard (2 * (K + i₀) + 1), ∏ P ∈ Li, g P :=
        Finset.sum_congr rfl fun Li _ => (hprod_g Li).symm
      rw [hBi0, Finset.prod_congr rfl hBj, expand_P1_P2_tail (F := F) y K i₀ hi₀ g]
      exact Finset.sum_congr rfl fun L _ => by rw [hprod_g L]
    calc
      ∑ x ∈ Ω, eventTailInd (F := F) y K bad x
        = ∑ x ∈ Ω, ∑ i₀ ∈ J, ∑ L ∈ validTailSubsets F y K i₀,
            (-1 : ℝ) ^ (L.card - (2 * (K + i₀) + 1)) * (if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun x _ => hpt x
      _ = ∑ i₀ ∈ J, ∑ x ∈ Ω, ∑ L ∈ validTailSubsets F y K i₀,
            (-1 : ℝ) ^ (L.card - (2 * (K + i₀) + 1)) * (if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ i₀ ∈ J, ∑ L ∈ validTailSubsets F y K i₀,
            (-1 : ℝ) ^ (L.card - (2 * (K + i₀) + 1)) *
              (∑ x ∈ Ω, if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i₀ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun L _ => (Finset.mul_sum _ _ _).symm
  -- Model tail `E_mod`.
  let E_mod : ℝ :=
    M_W * ((∏ P ∈ P1, (1 - u P)) *
      ∑ i₀ ∈ J, sieveTail u (B i₀) (K + i₀) * ∏ j ∈ J.erase i₀, sieveUpper u (B j) (K + j))
  have hTail_mod_eq :
      E_mod = ∑ i₀ ∈ J, ∑ L ∈ validTailSubsets F y K i₀,
          (-1 : ℝ) ^ (L.card - (2 * (K + i₀) + 1)) * (M_W * ∏ P ∈ L, u P) := by
    dsimp only [E_mod]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₀ hi₀ => ?_
    have hBj : ∀ j ∈ J.erase i₀, sieveUpper u (B j) (K + j) =
        ∑ Lj ∈ (B j).powerset.filter (fun L => L.card ≤ 2 * (K + j)),
          (-1 : ℝ) ^ Lj.card * ∏ P ∈ Lj, u P := fun j _ => sieveUpper_eq_filter_powerset u (B j) (K + j)
    rw [Finset.prod_congr rfl hBj]
    have hex := expand_P1_P2_tail (F := F) y K i₀ hi₀ u
    dsimp only at hex
    unfold sieveTail
    rw [hex, Finset.mul_sum]
    exact Finset.sum_congr rfl fun L _ => by ring
  -- Bound `|E_act - E_mod|`.
  have hDiff : |(∑ x ∈ Ω, eventTailInd (F := F) y K bad x) - E_mod| ≤
      2 * ((y : ℝ) + 1) * (Fintype.card F : ℝ) ^ D_max * ε_abs := by
    rw [hTail_act_eq, hTail_mod_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∀ i₀ ∈ J,
        |(∑ L ∈ validTailSubsets F y K i₀, (-1 : ℝ) ^ (L.card - (2 * (K + i₀) + 1)) *
            (∑ x ∈ Ω, if ∀ P ∈ L, bad x P then (1 : ℝ) else 0)) -
          ∑ L ∈ validTailSubsets F y K i₀, (-1 : ℝ) ^ (L.card - (2 * (K + i₀) + 1)) *
            (M_W * ∏ P ∈ L, u P)| ≤
          2 * (Fintype.card F : ℝ) ^ D_max * ε_abs := fun i₀ _ => by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ L ∈ validTailSubsets F y K i₀,
          |(-1 : ℝ) ^ (L.card - (2 * (K + i₀) + 1)) *
              (∑ x ∈ Ω, if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) -
            (-1 : ℝ) ^ (L.card - (2 * (K + i₀) + 1)) * (M_W * ∏ P ∈ L, u P)| ≤ ε_abs := fun L hL => by
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hAP L (mem_validTailSubsets.mp hL).1
          ((validTailSubsets_natDegree_le hL).trans hDmax)
      calc
        ∑ L ∈ validTailSubsets F y K i₀, _
          ≤ ∑ _L ∈ validTailSubsets F y K i₀, ε_abs := Finset.sum_le_sum hterm
        _ = ((validTailSubsets F y K i₀).card : ℝ) * ε_abs := by simp
        _ ≤ (2 * (Fintype.card F : ℝ) ^ D_max) * ε_abs := by
            refine mul_le_mul_of_nonneg_right ?_ hε0
            have hsub : validTailSubsets F y K i₀ ⊆
                (smallPrimes (F := F) y).powerset.filter (fun L => (∏ P ∈ L, P).natDegree ≤ D_max) :=
              fun L hL => mem_filter.mpr ⟨mem_powerset.mpr (mem_validTailSubsets.mp hL).1,
                (validTailSubsets_natDegree_le hL).trans hDmax⟩
            have hc : ((validTailSubsets F y K i₀).card : ℝ) ≤
                (((smallPrimes (F := F) y).powerset.filter (fun L => (∏ P ∈ L, P).natDegree ≤ D_max)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            exact hc.trans card_smallPrimes_subsets_deg_le
    calc
      ∑ i₀ ∈ J, _ ≤ ∑ _i₀ ∈ J, (2 * (Fintype.card F : ℝ) ^ D_max * ε_abs) := Finset.sum_le_sum hstep
      _ = ((y + 1 : ℕ) : ℝ) * (2 * (Fintype.card F : ℝ) ^ D_max * ε_abs) := by simp [J]
      _ = 2 * ((y : ℝ) + 1) * (Fintype.card F : ℝ) ^ D_max * ε_abs := by push_cast; ring
  -- Bound `E_mod` using `sieve_dyadic_exp_bounds_three`.
  have hEmod_le : E_mod ≤
      M_W * (∏ P ∈ smallPrimes (F := F) y, (1 - u P)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K) := by
    have hP1_nonneg : 0 ≤ ∏ P ∈ P1, (1 - u P) :=
      Finset.prod_nonneg fun P hP => sub_nonneg.mpr (hu1 P (mem_filter.mp hP).1)
    have hpart : smallPrimes (F := F) y = P1 ∪ P2 := by
      ext P; simp only [P1, P2, mem_union, mem_filter]
      constructor
      · intro hP
        have hd := (mem_smallPrimes.mp hP).2.1.natDegree_pos
        by_cases h1 : P.natDegree = 1
        · exact Or.inl ⟨hP, h1⟩
        · exact Or.inr ⟨hP, by omega⟩
      · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]; intro P h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hdy := (sieve_dyadic_exp_bounds_three hq u y K hK hu0 hu2).2.2
    dsimp only [E_mod]
    calc
      M_W * ((∏ P ∈ P1, (1 - u P)) *
          ∑ i₀ ∈ J, sieveTail u (B i₀) (K + i₀) * ∏ j ∈ J.erase i₀, sieveUpper u (B j) (K + j))
        ≤ M_W * ((∏ P ∈ P1, (1 - u P)) *
            ((∏ P ∈ P2, (1 - u P)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdy hP1_nonneg) hMW0
      _ = M_W * ((∏ P ∈ P1, (1 - u P)) * (∏ P ∈ P2, (1 - u P))) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K) := by ring
      _ = M_W * (∏ P ∈ smallPrimes (F := F) y, (1 - u P)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K) := by
          rw [hpart, Finset.prod_union hdisj]
  refine ⟨hnonneg, hle_tail.trans ?_⟩
  have h1 := (abs_le.mp hDiff).2
  linarith

/-- Instant corollary: upper bound on the number of `y`-rough monic polynomials of degree `R₀`
when `q + 46 * y ≤ R₀`: at most `2 * exp(2 q) * q^{R₀} / (y + 1)`. -/
theorem card_rough_monic_le (hq : 3 ≤ Fintype.card F) {R₀ y : ℕ}
    (hR₀ : Fintype.card F + 46 * y ≤ R₀) :
    (((Finset.univ : Finset (M F R₀)).filter (fun A => ∀ P ∈ smallPrimes (F := F) y, ¬ P ∣ A.val)).card : ℝ) ≤
      2 * Real.exp (2 * (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) ^ R₀ / ((y : ℝ) + 1) := by
  let Ω : Finset (M F R₀) := Finset.univ
  let bad : M F R₀ → F[X] → Prop := fun A P => P ∣ A.val
  let u : F[X] → ℝ := fun P => ((Fintype.card F : ℝ) ^ P.natDegree)⁻¹
  have hq3 : (3 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have hu0 : ∀ P ∈ smallPrimes (F := F) y, 0 ≤ u P := fun _ _ => by positivity
  have hu1 : ∀ P ∈ smallPrimes (F := F) y, u P ≤ 1 := fun P hP => by
    have hd := (mem_smallPrimes.mp hP).2.1.natDegree_pos
    have hqP : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ P.natDegree :=
      one_le_pow₀ (by linarith)
    exact inv_le_one_of_one_le₀ hqP
  have hu2 : ∀ P ∈ smallPrimes (F := F) y, 2 ≤ P.natDegree → u P ≤ 3 / (Fintype.card F : ℝ) ^ P.natDegree :=
    fun P _ _ => by dsimp only [u]; rw [div_eq_mul_inv]; linarith [show (0 : ℝ) ≤ ((Fintype.card F : ℝ) ^ P.natDegree)⁻¹ by positivity]
  have hAP : ∀ L ⊆ smallPrimes (F := F) y, (∏ P ∈ L, P).natDegree ≤ R₀ →
      (∑ x ∈ Ω, if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) =
        (Fintype.card F : ℝ) ^ R₀ * ∏ P ∈ L, u P := by
    intro L hLsub hLdeg
    let D := ∏ P ∈ L, P
    have hDm : D.Monic := monic_prod_of_monic _ _ fun P hP => (mem_smallPrimes.mp (hLsub hP)).1
    have hDdeg : D.natDegree = ∑ P ∈ L, P.natDegree :=
      Polynomial.natDegree_prod_of_monic _ _ fun P hP => (mem_smallPrimes.mp (hLsub hP)).1
    have hiff : ∀ A : M F R₀, (∀ P ∈ L, P ∣ A.val) ↔ D ∣ A.val := fun A => by
      constructor
      · intro hall
        have hcop : (L : Set F[X]).Pairwise (fun P Q => IsCoprime P Q) := fun P hP Q hQ hne => by
          have hPm := (mem_smallPrimes.mp (hLsub hP)).1
          have hPi := (mem_smallPrimes.mp (hLsub hP)).2.1
          have hQm := (mem_smallPrimes.mp (hLsub hQ)).1
          have hQi := (mem_smallPrimes.mp (hLsub hQ)).2.1
          exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi).coprime_iff_not_dvd.mpr fun hdvd => by
            obtain ⟨u, hu⟩ := hdvd
            rcases hQi.isUnit_or_isUnit hu with h | h
            · exact absurd h hPi.not_isUnit
            · exact hne (Polynomial.eq_of_monic_of_associated hPm hQm (hu ▸ associated_mul_unit_right P u h))
        exact Finset.prod_dvd_of_coprime hcop hall
      · intro hDA P hP
        exact (Finset.dvd_prod_of_mem _ hP).trans hDA
    have hcount : ((Ω.filter (fun A => D ∣ A.val)).card : ℝ) = (Fintype.card F : ℝ) ^ (R₀ - D.natDegree) := by
      have hbij : (Ω.filter (fun A => D ∣ A.val)).card = Fintype.card (M F (R₀ - D.natDegree)) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun A hA => ⟨A.val / D, ?_, ?_⟩) ?_ ?_ ?_
        · have hDA := (mem_filter.mp hA).2
          have hmul := EuclideanDomain.mul_div_cancel' hDm.ne_zero hDA
          have hne : A.val / D ≠ 0 := fun hz => A.2.1.ne_zero (by rw [← hmul, hz, mul_zero])
          have hlc : (D * (A.val / D)).leadingCoeff = 1 := by rw [hmul]; exact A.2.1.leadingCoeff
          rw [Polynomial.leadingCoeff_mul, hDm.leadingCoeff, one_mul] at hlc
          exact hlc
        · have hDA := (mem_filter.mp hA).2
          have hmul := EuclideanDomain.mul_div_cancel' hDm.ne_zero hDA
          have hne : A.val / D ≠ 0 := fun hz => A.2.1.ne_zero (by rw [← hmul, hz, mul_zero])
          have hd := congrArg natDegree hmul
          rw [natDegree_mul hDm.ne_zero hne, A.2.2] at hd
          omega
        · intro _ _; exact mem_univ _
        · intro A₁ h₁ A₂ h₂ heq
          have h1 := EuclideanDomain.mul_div_cancel' hDm.ne_zero (mem_filter.mp h₁).2
          have h2 := EuclideanDomain.mul_div_cancel' hDm.ne_zero (mem_filter.mp h₂).2
          have hval : A₁.val / D = A₂.val / D := congrArg Subtype.val heq
          exact Subtype.ext (by rw [← h1, ← h2, hval])
        · intro B _
          have hBm := B.2.1; have hBd := B.2.2
          have hprodm : (D * B.val).Monic := hDm.mul hBm
          have hprodd : (D * B.val).natDegree = R₀ := by
            have hDle : D.natDegree ≤ R₀ := hLdeg
            rw [hDm.natDegree_mul hBm, hBd]; omega
          refine ⟨⟨D * B.val, hprodm, hprodd⟩, mem_filter.mpr ⟨mem_univ _, dvd_mul_right D B.val⟩, ?_⟩
          exact Subtype.ext (mul_left_cancel₀ hDm.ne_zero
            (EuclideanDomain.mul_div_cancel' hDm.ne_zero (dvd_mul_right D B.val)))
      rw [hbij, card_M]; norm_cast
    have hsum_eq : (∑ x ∈ Ω, if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) = ((Ω.filter (fun A => D ∣ A.val)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext A; simp [hiff A, bad]
    rw [hsum_eq, hcount]
    have hprod_u : (∏ P ∈ L, u P) = ((Fintype.card F : ℝ) ^ D.natDegree)⁻¹ := by
      dsimp only [u]
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hDdeg]
    rw [hprod_u]
    have hqpos : (Fintype.card F : ℝ) ^ D.natDegree ≠ 0 := by positivity
    rw [← div_eq_mul_inv, eq_div_iff hqpos, ← pow_add, Nat.sub_add_cancel hLdeg]
  have hAvoid_card : (((Finset.univ : Finset (M F R₀)).filter (fun A => ∀ P ∈ smallPrimes (F := F) y, ¬ P ∣ A.val)).card : ℝ) =
      ∑ x ∈ Ω, eventAvoidInd (F := F) y bad x := by
    unfold eventAvoidInd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hUpper_le : (∑ x ∈ Ω, eventAvoidInd (F := F) y bad x) ≤ ∑ x ∈ Ω, eventUpperInd (F := F) y 10 bad x :=
    Finset.sum_le_sum fun x _ => by linarith [(eventUpperInd_bounds (F := F) y 10 bad x).1]
  have hUpper_eq : (∑ x ∈ Ω, eventUpperInd (F := F) y 10 bad x) =
      (Fintype.card F : ℝ) ^ R₀ * ((∏ P ∈ (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1), (1 - u P)) *
        ∏ i ∈ Finset.range (y + 1), sieveUpper u (dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y i) (10 + i)) := by
    have hpt : ∀ x : M F R₀, eventUpperInd (F := F) y 10 bad x =
        ∑ L ∈ validUpperSubsets F y 10, (-1 : ℝ) ^ L.card * (if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) := fun x => by
      let g : F[X] → ℝ := fun P => if bad x P then 1 else 0
      have hprod_g : ∀ L : Finset F[X], (∏ P ∈ L, g P) = if ∀ P ∈ L, bad x P then (1 : ℝ) else 0 := fun L => by
        by_cases hall : ∀ P ∈ L, bad x P
        · rw [if_pos hall]; exact Finset.prod_eq_one fun P hP => if_pos (hall P hP)
        · rw [if_neg hall]; push_neg at hall; obtain ⟨P, hPL, hnot⟩ := hall
          exact Finset.prod_eq_zero hPL (if_neg hnot)
      have hP1 : (∏ P ∈ (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1),
            if bad x P then (0 : ℝ) else 1) =
          ∏ P ∈ (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1), (1 - g P) :=
        Finset.prod_congr rfl fun P _ => by dsimp only [g]; split_ifs <;> ring
      have hBi : ∀ i ∈ Finset.range (y + 1),
          OddTwin.Bonferroni.upper ((dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y i).filter (bad x)).card (10 + i) =
            ∑ Li ∈ (dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y i).powerset.filter (fun L => L.card ≤ 2 * (10 + i)),
              (-1 : ℝ) ^ Li.card * ∏ P ∈ Li, g P := fun i _ => by
        rw [OddTwin.Bonferroni.upper_eq_subset_sum]
        let Bi := dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y i
        have hpart : Bi.powerset.filter (fun L => L.card ≤ 2 * (10 + i)) =
            (Finset.range (2 * (10 + i) + 1)).biUnion (fun r => Bi.powersetCard r) := by
          ext L; simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨L.card, by omega, h1, rfl⟩
          · rintro ⟨r, hr, h1, h2⟩; exact ⟨h1, by omega⟩
        rw [hpart, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun r _ => ?_
          refine Finset.sum_congr rfl fun L hL => ?_
          rw [(mem_powersetCard.mp hL).2, hprod_g L]
          by_cases hall : ∀ P ∈ L, bad x P <;> simp [hall]
        · intro r₁ _ r₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro L h1 h2; exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
      unfold eventUpperInd; dsimp only
      rw [hP1, Finset.prod_congr rfl hBi, expand_P1_P2_product (F := F) y 10 g]
      exact Finset.sum_congr rfl fun L _ => by rw [hprod_g L]
    have hmod_exp := expand_P1_P2_product (F := F) y 10 u
    dsimp only at hmod_exp
    have hBi_u : ∀ i ∈ Finset.range (y + 1),
        sieveUpper u (dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y i) (10 + i) =
          ∑ Li ∈ (dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y i).powerset.filter (fun L => L.card ≤ 2 * (10 + i)),
            (-1 : ℝ) ^ Li.card * ∏ P ∈ Li, u P := fun i _ => sieveUpper_eq_filter_powerset u _ _
    rw [Finset.prod_congr rfl hBi_u, hmod_exp, Finset.mul_sum]
    calc
      ∑ x ∈ Ω, eventUpperInd (F := F) y 10 bad x
        = ∑ x ∈ Ω, ∑ L ∈ validUpperSubsets F y 10, (-1 : ℝ) ^ L.card * (if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun x _ => hpt x
      _ = ∑ L ∈ validUpperSubsets F y 10, (-1 : ℝ) ^ L.card * (∑ x ∈ Ω, if ∀ P ∈ L, bad x P then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun L _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ L ∈ validUpperSubsets F y 10, (Fintype.card F : ℝ) ^ R₀ * ((-1 : ℝ) ^ L.card * ∏ P ∈ L, u P) := by
          refine Finset.sum_congr rfl fun L hL => ?_
          rw [hAP L (mem_validUpperSubsets.mp hL).1 ((validUpperSubsets_natDegree_le hL).trans (by omega))]
          ring
  have hdy := (sieve_dyadic_exp_bounds_three hq u y 10 (le_refl 10) hu0 hu2).2.1
  have h219 : (2 : ℝ) ^ 19 / (4 : ℝ) ^ 10 ≤ 1 := by norm_num
  have hP1_nn : 0 ≤ ∏ P ∈ (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1), (1 - u P) :=
    Finset.prod_nonneg fun P hP => sub_nonneg.mpr (hu1 P (mem_filter.mp hP).1)
  have hP2_nn : 0 ≤ ∏ P ∈ (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree), (1 - u P) :=
    Finset.prod_nonneg fun P hP => sub_nonneg.mpr (hu1 P (mem_filter.mp hP).1)
  have hU_le_2V :
      (∏ P ∈ (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1), (1 - u P)) *
        (∏ i ∈ Finset.range (y + 1), sieveUpper u (dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y i) (10 + i)) ≤
        2 * ∏ P ∈ smallPrimes (F := F) y, (1 - u P) := by
    have hpart : smallPrimes (F := F) y =
        ((smallPrimes (F := F) y).filter (fun P => P.natDegree = 1)) ∪
        ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) := by
      ext P; simp only [mem_union, mem_filter]
      constructor
      · intro hP; have hd := (mem_smallPrimes.mp hP).2.1.natDegree_pos
        by_cases h1 : P.natDegree = 1
        · exact Or.inl ⟨hP, h1⟩
        · exact Or.inr ⟨hP, by omega⟩
      · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
    have hdisj : Disjoint ((smallPrimes (F := F) y).filter (fun P => P.natDegree = 1))
        ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) := by
      rw [Finset.disjoint_left]; intro P h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h2V : (∏ i ∈ Finset.range (y + 1), sieveUpper u (dyadicBlock ((smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree)) y i) (10 + i)) ≤
        2 * ∏ P ∈ (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree), (1 - u P) := by
      nlinarith
    calc
      _ ≤ (∏ P ∈ (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1), (1 - u P)) *
            (2 * ∏ P ∈ (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree), (1 - u P)) :=
          mul_le_mul_of_nonneg_left h2V hP1_nn
      _ = 2 * ((∏ P ∈ (smallPrimes (F := F) y).filter (fun P => P.natDegree = 1), (1 - u P)) *
            (∏ P ∈ (smallPrimes (F := F) y).filter (fun P => 2 ≤ P.natDegree), (1 - u P))) := by ring
      _ = 2 * ∏ P ∈ smallPrimes (F := F) y, (1 - u P) := by conv_rhs => rw [hpart, Finset.prod_union hdisj]
  have hprod_le := prod_one_sub_inv_le (F := F) hq y
  calc
    (((Finset.univ : Finset (M F R₀)).filter (fun A => ∀ P ∈ smallPrimes (F := F) y, ¬ P ∣ A.val)).card : ℝ)
      = ∑ x ∈ Ω, eventAvoidInd (F := F) y bad x := hAvoid_card
    _ ≤ ∑ x ∈ Ω, eventUpperInd (F := F) y 10 bad x := hUpper_le
    _ = (Fintype.card F : ℝ) ^ R₀ * _ := hUpper_eq
    _ ≤ (Fintype.card F : ℝ) ^ R₀ * (2 * ∏ P ∈ smallPrimes (F := F) y, (1 - u P)) :=
        mul_le_mul_of_nonneg_left hU_le_2V (by positivity)
    _ ≤ (Fintype.card F : ℝ) ^ R₀ * (2 * (Real.exp (2 * (Fintype.card F : ℝ)) / ((y : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le (by norm_num)) (by positivity)
    _ = 2 * Real.exp (2 * (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) ^ R₀ / ((y : ℝ) + 1) := by ring

end

end Conjectures.Goldbach.DswProp26Sieve

