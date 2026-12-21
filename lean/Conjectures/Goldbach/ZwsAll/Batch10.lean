import Mathlib
import Conjectures.Goldbach.ZwsAll.Batch01
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import Conjectures.Goldbach.ZwsAll.BetaSharp
import Conjectures.Goldbach.ZwsAll.Batch03
import Conjectures.Goldbach.ZwsAll.Batch06
import Conjectures.Goldbach.RhSchoenfeldPsi

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/
/- Copyright 2026 Change of Basis Project. Apache-2.0. Modified for this proof. -/

/- OnePlusTwoGRH.Release.IndependentAnalytic -/
section
namespace OnePlusTwoGRH.Release.Independent

open scoped BigOperators

def DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

theorem zeta_half_plane (hGRH : DirichletGRH) (s : ℂ) (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  simpa only [DirichletCharacter.LFunction_modOne_eq] using
    hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr h1)

theorem schoenfeld_coefficient_le : (1 : ℝ) / (8 * Real.pi) ≤ 199 / 5000 := by
  apply (div_le_iff₀ (by positivity : 0 < (8 : ℝ) * Real.pi)).2
  linarith [Real.pi_gt_d4]

def primeInterval (lo hi : ℕ) : Finset ℕ :=
  (Finset.Ico lo hi).filter Nat.Prime

private theorem psi_interval (a b : ℕ) (ordered : a ≤ b) :
    Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ) =
      ∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n := by
  have smaller : Finset.Ioc 0 a ⊆ Finset.Ioc 0 b := by
    intro n hn
    exact Finset.mem_Ioc.mpr
      ⟨(Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2.trans ordered⟩
  have interval : Finset.Ioc 0 b \ Finset.Ioc 0 a = Finset.Ioc a b := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  have split := Finset.sum_sdiff_eq_sub
    (f := fun n : ℕ => ArithmeticFunction.vonMangoldt n) smaller
  rw [interval] at split
  simpa only [Chebyshev.psi, Nat.floor_natCast] using split.symm

theorem prime_count_mul_log_le_psi {lo hi : ℕ} (lower : 2 ≤ lo) (ordered : lo ≤ hi) :
    ((primeInterval lo hi).card : ℝ) * Real.log ((lo - 1 : ℕ) : ℝ) ≤
      Chebyshev.psi ((hi - 1 : ℕ) : ℝ) - Chebyshev.psi ((lo - 1 : ℕ) : ℝ) := by
  have lpos : 0 < ((lo - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < lo - 1 by omega)
  have inside : primeInterval lo hi ⊆ Finset.Ioc (lo - 1) (hi - 1) := by
    intro n hn
    obtain ⟨left, right⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  calc
    ((primeInterval lo hi).card : ℝ) * Real.log ((lo - 1 : ℕ) : ℝ)
        = ∑ n ∈ primeInterval lo hi, Real.log ((lo - 1 : ℕ) : ℝ) := by simp
    _ ≤ ∑ n ∈ primeInterval lo hi, ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hspan, hprime⟩ := Finset.mem_filter.mp hn
      rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
      apply Real.log_le_log lpos
      exact_mod_cast (show lo - 1 ≤ n from
        (Nat.sub_le _ _).trans (Finset.mem_Ico.mp hspan).1)
    _ ≤ ∑ n ∈ Finset.Ioc (lo - 1) (hi - 1), ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg inside
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Chebyshev.psi ((hi - 1 : ℕ) : ℝ) - Chebyshev.psi ((lo - 1 : ℕ) : ℝ) :=
      (psi_interval _ _ (Nat.sub_le_sub_right ordered 1)).symm

theorem prime_count_le_of_psi {lo hi : ℕ} {C : ℝ} (lower : 3 ≤ lo) (ordered : lo ≤ hi)
    (atLeft : |Chebyshev.psi ((lo - 1 : ℕ) : ℝ) - ((lo - 1 : ℕ) : ℝ)| ≤
      C * (Real.sqrt ((lo - 1 : ℕ) : ℝ) * Real.log ((lo - 1 : ℕ) : ℝ)^2))
    (atRight : |Chebyshev.psi ((hi - 1 : ℕ) : ℝ) - ((hi - 1 : ℕ) : ℝ)| ≤
      C * (Real.sqrt ((hi - 1 : ℕ) : ℝ) * Real.log ((hi - 1 : ℕ) : ℝ)^2)) :
    ((primeInterval lo hi).card : ℝ) ≤
      (((hi - 1 : ℕ) : ℝ) - ((lo - 1 : ℕ) : ℝ) +
        C * (Real.sqrt ((lo - 1 : ℕ) : ℝ) * Real.log ((lo - 1 : ℕ) : ℝ)^2 +
             Real.sqrt ((hi - 1 : ℕ) : ℝ) * Real.log ((hi - 1 : ℕ) : ℝ)^2)) /
      Real.log ((lo - 1 : ℕ) : ℝ) := by
  have lpos : (1 : ℝ) < ((lo - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < lo - 1 by omega)
  apply (le_div_iff₀ (Real.log_pos lpos)).2
  apply (prime_count_mul_log_le_psi (by omega) ordered).trans
  rw [mul_add]
  linarith only [(abs_le.mp atLeft).1, (abs_le.mp atRight).2]

end OnePlusTwoGRH.Release.Independent
end

/- Chen.GRH.RightHalf -/
section
noncomputable section
namespace SignedReflection.Targets

open Finset DirichletCharacter

theorem GRH.primitive (g : GRH) {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1/2 < s.re) (hs' : s.re < 1) :
    LFunction χ s ≠ 0 := by
  have h0 : 0 < s.re := by linarith
  by_cases h : χ = 1
  · have hf : f = 1 := hχ.symm.trans (eq_one_iff_conductor_eq_one.mp h)
    subst f
    rw [LFunction_modOne_eq]
    exact fun he => hs.ne' (g.1 s h0 hs' he)
  · exact fun he => hs.ne' (g.2 f χ hχ h s h0 hs' he)

theorem omit_euler_factor {f p : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  have ht : ‖(p : ℂ)^(-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hs)
  have h : ‖χ p * (p : ℂ)^(-s)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans_lt ht
  intro e
  rw [← sub_eq_zero.mp e, norm_one] at h
  exact lt_irrefl _ h

theorem GRH.complete (g : GRH) : OnePlusTwoGRH.Release.Independent.DirichletGRH := by
  intro f hf χ s hs he
  rcases le_or_gt 1 s.re with h | h
  · exact LFunction_ne_zero_of_one_le_re χ he h
  have hs1 : s ≠ 1 := fun e => by simp [e] at h
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have eq := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := s) (Or.inr hs1)
  rw [changeLevel_primitiveCharacter] at eq
  rw [eq]
  exact mul_ne_zero (g.primitive _ χ.primitiveCharacter_isPrimitive hs h)
    (Finset.prod_ne_zero_iff.mpr fun p hp =>
      omit_euler_factor _ (Nat.prime_of_mem_primeFactors hp) (by linarith only [hs]))

end SignedReflection.Targets
end
end

/- OnePlusTwoGRH.Release.PrincipalQuadratic -/
section
namespace OnePlusTwoGRH.Release.Independent

open scoped BigOperators

noncomputable def quadraticWeight (N n : ℕ) : ℝ := (n : ℝ) * ((N : ℝ) - n) / (N : ℝ)^2

private theorem sum_difference (f w : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, w (i+1) * (f (i+1) - f i)) =
      w N * f N - w 0 * f 0 + ∑ i ∈ Finset.range N, (w i - w (i+1)) * f i := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

private theorem psi_succ (i : ℕ) :
    Chebyshev.psi ((i+1 : ℕ) : ℝ) - Chebyshev.psi (i : ℝ) =
      ArithmeticFunction.vonMangoldt (i+1) := by
  have next : Finset.Ioc 0 (i+1) = insert (i+1) (Finset.Ioc 0 i) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  simp only [Chebyshev.psi, Nat.floor_natCast, next,
    Finset.sum_insert (by simp : i+1 ∉ Finset.Ioc 0 i), add_sub_cancel_right]

private theorem sum_index (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i : ℝ) + 1)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private theorem sum_square (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i : ℝ) + 1)^2) = (N : ℝ) * ((N : ℝ) + 1) * (2 * N + 1) / 6 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private theorem sum_quadratic {N : ℕ} (pos : 0 < N) :
    (∑ i ∈ Finset.range N, quadraticWeight N (i+1)) = (N : ℝ)/6 - 1/(6*(N : ℝ)) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  calc
    _ = ∑ i ∈ Finset.range N, ((N : ℝ)*((i : ℝ)+1) - ((i : ℝ)+1)^2) / (N : ℝ)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [quadraticWeight, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_index N, sum_square N]
      field_simp
      <;> ring

private theorem weight_step_bound {i N : ℕ} (before : i < N) :
    |quadraticWeight N i - quadraticWeight N (i+1)| ≤ 1/(N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt before
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hi : (i : ℝ) + 1 ≤ N := by exact_mod_cast before
  have eq : quadraticWeight N i - quadraticWeight N (i+1) =
      (2*(i : ℝ)+1-N) / (N : ℝ)^2 := by simp only [quadraticWeight, Nat.cast_add, Nat.cast_one]; ring
  rw [eq, abs_div, abs_of_pos (pow_pos hn _), div_le_div_iff₀ (pow_pos hn _) hn]
  have h : |2*(i : ℝ)+1-N| ≤ N := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [mul_one, one_mul, pow_two] using mul_le_mul_of_nonneg_right h hn.le

theorem principal_quadratic_error_of_pointwise {N : ℕ} (pos : 0 < N)
    (error : ∀ i : ℕ, i ≤ N → |Chebyshev.psi (i : ℝ) - (i : ℝ)| ≤ 79 * Real.sqrt (N : ℝ)) :
    |(∑ i ∈ Finset.range N, quadraticWeight N (i+1) * ArithmeticFunction.vonMangoldt (i+1)) -
      (N : ℝ)/6| ≤ 80 * Real.sqrt (N : ℝ) := by
  let err (i : ℕ) := Chebyshev.psi (i : ℝ) - (i : ℝ)
  have abel := sum_difference err (quadraticWeight N) N
  have step (i : ℕ) : err (i+1) - err i = ArithmeticFunction.vonMangoldt (i+1) - 1 := by
    dsimp [err]
    rw [Nat.cast_add, Nat.cast_one]
    have h := psi_succ i
    push_cast at h
    linarith only [h]
  simp_rw [step, mul_sub, mul_one] at abel
  rw [Finset.sum_sub_distrib, sum_quadratic pos] at abel
  simp only [quadraticWeight, sub_self, mul_zero, zero_div, Nat.cast_zero, zero_mul, sub_zero, zero_add] at abel
  let tail := ∑ i ∈ Finset.range N, (quadraticWeight N i - quadraticWeight N (i+1)) * err i
  have rewrite :
      (∑ i ∈ Finset.range N, quadraticWeight N (i+1) * ArithmeticFunction.vonMangoldt (i+1)) -
        (N : ℝ)/6 = tail - 1/(6*(N : ℝ)) := by
    have h : (∑ i ∈ Finset.range N, quadraticWeight N (i+1) * ArithmeticFunction.vonMangoldt (i+1)) -
        ((N : ℝ)/6 - 1/(6*(N : ℝ))) = tail := abel
    linarith only [h]
  have hn : 0 < (N : ℝ) := by exact_mod_cast pos
  have tailBound : |tail| ≤ 79 * Real.sqrt (N : ℝ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, |(quadraticWeight N i - quadraticWeight N (i+1)) * err i| := by
        simpa only [tail, Real.norm_eq_abs] using
          norm_sum_le (Finset.range N) (fun i => (quadraticWeight N i - quadraticWeight N (i+1)) * err i)
      _ ≤ ∑ i ∈ Finset.range N, (1/(N : ℝ)) * (79 * Real.sqrt (N : ℝ)) := by
        apply Finset.sum_le_sum
        intro i member
        have ih := Finset.mem_range.mp member
        rw [abs_mul]
        exact mul_le_mul (weight_step_bound ih) (error i ih.le) (abs_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have unit : (1 : ℝ) ≤ N := by exact_mod_cast pos
  have root : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by simpa using Real.sqrt_le_sqrt unit
  have smallTail : |1/(6*(N : ℝ))| ≤ Real.sqrt (N : ℝ) := by
    rw [abs_of_pos (by positivity)]
    exact ((div_le_iff₀ (by positivity)).2 (by linarith only [unit])).trans root
  rw [rewrite]
  calc
    _ ≤ |tail| + |1/(6*(N : ℝ))| := by simpa only [Real.norm_eq_abs] using norm_sub_le tail (1/(6*(N : ℝ)))
    _ ≤ _ := by linarith only [tailBound, smallTail]

end OnePlusTwoGRH.Release.Independent
end

/- OnePlusTwoGRH.Release.PrincipalFrozen -/
/-!
Principal quadratic estimate and its release interface.

`rh_of_zeta_half_plane` adapts
`lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean` from
`CGandGameEngineLearner/goldbach-proofs`, revision
`e06d8c0c836700282de992d9e02bc9a7bd2a370a`. Its reflection argument
comes from `RHPrimeError/Converse.lean`, revision `c55887da`.
This file renames the private lemma `schoenfeldRH_of_halfPlane` to
`rh_of_zeta_half_plane` in `OnePlusTwoGRH.Release.Independent`
and applies it to the principal quadratic estimate.

Copyright 2026 Andrew V. Sutherland.
Copyright (c) 2024 James Sundstrom. All rights reserved.
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Licensed under the Apache License, Version 2.0. See LICENSE in this repository.
-/
section
namespace PrimitiveQuadratic
open MeasureTheory
open scoped BigOperators

noncomputable def primitive_quad_weight (x : ℝ) (n : ℕ) : ℝ :=
  (n / x) * (1 - n / x)

noncomputable def primitive_quad_zeta (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * primitive_quad_weight x n

noncomputable def primitive_psi_integrated (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (t - n) * ArithmeticFunction.vonMangoldt n

private theorem primitive_psi_reindex {t x : ℝ} (ht : 0 ≤ t) (htx : t ≤ x) :
    primitive_psi_integrated t = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      max (t - n) 0 * ArithmeticFunction.vonMangoldt n := by
  unfold primitive_psi_integrated
  calc
    _ = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, max (t - n) 0 * ArithmeticFunction.vonMangoldt n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [max_eq_left (sub_nonneg.mpr ((Nat.le_floor_iff ht).mp (Finset.mem_Icc.mp hn).2))]
    _ = _ := by
      refine Finset.sum_subset (fun n hn => Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono htx)⟩) ?_
      intro n hn hnt
      have hfloor : ⌊t⌋₊ < n := lt_of_not_ge fun h =>
        hnt (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, h⟩)
      rw [max_eq_right (sub_nonpos.mpr ((Nat.floor_lt ht).mp hfloor).le), zero_mul]

private theorem primitive_integral_pospart {x c : ℝ} (hc : 2 ≤ c) (hcx : c ≤ x) :
    (∫ t in (2 : ℝ)..x, max (t - c) 0) = (x - c) ^ 2 / 2 := by
  have hi : Continuous (fun t : ℝ => max (t - c) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 2 c)
    (hi.intervalIntegrable c x)]
  have hz : (∫ t in (2 : ℝ)..c, max (t - c) 0) = 0 := by
    calc
      _ = ∫ _t in (2 : ℝ)..c, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hc] at ht
        exact max_eq_right (sub_nonpos.mpr ht.2)
      _ = _ := by simp
  have hlin : (∫ t in c..x, max (t - c) 0) = ∫ t in c..x, (t - c) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hcx] at ht
    exact max_eq_left (sub_nonneg.mpr ht.1)
  rw [hz, zero_add, hlin]
  have hi' : Continuous (fun t : ℝ => t - c) := by fun_prop
  apply Eq.trans (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => (t - c) ^ 2 / 2) ?_ (hi'.intervalIntegrable c x))
  · ring
  · intro t _
    convert (((hasDerivAt_id t).sub_const c).pow 2).div_const 2 using 1 <;>
      norm_num [id_eq, Pi.pow_apply]

theorem primitive_quad_zeta_eq_integral {x : ℝ} (hx : 2 ≤ x) :
    primitive_quad_zeta x = primitive_psi_integrated x / x -
      2 / x ^ 2 * (∫ t in (2 : ℝ)..x, primitive_psi_integrated t) := by
  have hx₀ : 0 < x := by linarith
  let S := Finset.Icc 1 ⌊x⌋₊
  have hi : (∫ t in (2 : ℝ)..x, primitive_psi_integrated t) =
      ∑ n ∈ S, (x - n) ^ 2 / 2 * ArithmeticFunction.vonMangoldt n := by
    calc
      _ = ∫ t in (2 : ℝ)..x, ∑ n ∈ S, max (t - n) 0 * ArithmeticFunction.vonMangoldt n := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hx] at ht
        exact primitive_psi_reindex (by linarith [ht.1]) ht.2
      _ = ∑ n ∈ S, ∫ t in (2 : ℝ)..x, max (t - n) 0 * ArithmeticFunction.vonMangoldt n := by
        apply intervalIntegral.integral_finsetSum
        intro n hn
        exact (show Continuous (fun t : ℝ => max (t - n) 0 * ArithmeticFunction.vonMangoldt n) by
          fun_prop).intervalIntegrable _ _
      _ = _ := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn₁ := (Finset.mem_Icc.mp hn).1
        have hnx := (Nat.le_floor_iff hx₀.le).mp (Finset.mem_Icc.mp hn).2
        by_cases h : n = 1
        · subst n
          simp
        · rw [intervalIntegral.integral_mul_const, primitive_integral_pospart (by exact_mod_cast (show 2 ≤ n by omega)) hnx]
  rw [hi, primitive_quad_zeta, primitive_psi_integrated, Finset.sum_div,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold primitive_quad_weight
  field_simp [hx₀.ne']
  ring

private theorem primitive_psi_continuousOn {x : ℝ} :
    ContinuousOn primitive_psi_integrated (Set.Icc 2 x) := by
  have hc : Continuous (fun t : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      max (t - n) 0 * ArithmeticFunction.vonMangoldt n) := by
    fun_prop
  refine hc.continuousOn.congr ?_
  intro t ht
  exact primitive_psi_reindex (by linarith [ht.1]) ht.2

theorem primitive_quad_zeta_of_first_psi
    (hpsi : ∀ t : ℝ, 2 ≤ t →
      |primitive_psi_integrated t - t ^ 2 / 2| ≤ t * (Real.sqrt t / 20 + 4))
    {x : ℝ} (hx : 2 ≤ x) :
    |primitive_quad_zeta x - x / 6| ≤ Real.sqrt x / 10 + 9 := by
  let E (t : ℝ) := primitive_psi_integrated t - t ^ 2 / 2
  let A := Real.sqrt x / 20 + 4
  have hx₀ : 0 < x := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE : ∀ t ∈ Set.Icc (2 : ℝ) x, |E t| ≤ A * t := by
    intro t ht
    refine (hpsi t ht.1).trans ?_
    rw [mul_comm A t]
    apply mul_le_mul_of_nonneg_left _ (by linarith [ht.1])
    dsimp [A]
    have hs : Real.sqrt t / 20 ≤ Real.sqrt x / 20 :=
      div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (by norm_num : (0 : ℝ) ≤ 20)
    linarith only [hs]
  have hiS : IntervalIntegrable primitive_psi_integrated volume 2 x :=
    primitive_psi_continuousOn.intervalIntegrable_of_Icc hx
  have hiQ : IntervalIntegrable (fun t : ℝ => t ^ 2 / 2) volume 2 x :=
    (show Continuous (fun t : ℝ => t ^ 2 / 2) by fun_prop).intervalIntegrable _ _
  have hiE : IntervalIntegrable E volume 2 x := hiS.sub hiQ
  have hI : |∫ t in (2 : ℝ)..x, E t| ≤ A * x ^ 2 / 2 := by
    refine (intervalIntegral.abs_integral_le_integral_abs hx).trans ?_
    have hiA : IntervalIntegrable (fun t : ℝ => A * t) volume 2 x :=
      (show Continuous (fun t : ℝ => A * t) by fun_prop).intervalIntegrable _ _
    refine (intervalIntegral.integral_mono_on hx hiE.abs hiA hE).trans ?_
    have hpow : (∫ t in (2 : ℝ)..x, t) = (x ^ 2 - 4) / 2 := by
      simpa only [pow_one] using (show (∫ t in (2 : ℝ)..x, t ^ (1 : ℕ)) = (x ^ 2 - 4) / 2 by
        rw [integral_pow]
        ring)
    rw [intervalIntegral.integral_const_mul, hpow]
    nlinarith only [hA]
  have heq : primitive_quad_zeta x - x / 6 =
      E x / x - 2 / x ^ 2 * (∫ t in (2 : ℝ)..x, E t) + 8 / (3 * x ^ 2) := by
    have hpoly : (∫ t in (2 : ℝ)..x, t ^ 2 / 2) = (x ^ 3 - 8) / 6 := by
      rw [intervalIntegral.integral_div, integral_pow]
      ring
    have hsplit : (∫ t in (2 : ℝ)..x, E t) =
        (∫ t in (2 : ℝ)..x, primitive_psi_integrated t) - (x ^ 3 - 8) / 6 := by
      rw [show E = fun t => primitive_psi_integrated t - t ^ 2 / 2 from rfl,
        intervalIntegral.integral_sub hiS hiQ, hpoly]
    rw [primitive_quad_zeta_eq_integral hx, hsplit]
    dsimp [E]
    field_simp [hx₀.ne']
    ring
  have h₁ : |E x / x| ≤ A := by
    rw [abs_div, abs_of_pos hx₀]
    exact (div_le_iff₀ hx₀).mpr (hE x ⟨hx, le_rfl⟩)
  have h₂ : |2 / x ^ 2 * (∫ t in (2 : ℝ)..x, E t)| ≤ A := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) / x ^ 2)]
    refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_
    field_simp [hx₀.ne']
  have h₃ : |8 / (3 * x ^ 2)| ≤ (1 : ℝ) := by
    rw [abs_of_pos (by positivity : 0 < (8 : ℝ) / (3 * x ^ 2))]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hx, sq_nonneg (x - 2)]
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  have h := (abs_sub _ _).trans (add_le_add h₁ h₂)
  dsimp [A] at h
  linarith only [h, h₃]

end PrimitiveQuadratic

namespace PrimitiveQuadratic

open MeasureTheory Complex

private theorem primitive_first_psi_multiplier (t : ℝ) (ht : 0 < t) (z : ℂ)
    (hz : z.re = 1 / 2) (m : ℕ) :
    ‖(m : ℂ) * (t : ℂ) ^ (z + 1) / (z * (z + 1))‖ ≤
      (t * Real.sqrt t) * ((m : ℝ) / ‖z‖ ^ 2) := by
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hz
    norm_num at hz
  have hnorm : ‖z‖ ≤ ‖z + 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, add_zero, hz]
    linarith
  have hden : ‖z‖ ^ 2 ≤ ‖z * (z + 1)‖ := by
    rw [pow_two, norm_mul]
    exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
  have hexp : ‖(t : ℂ) ^ (z + 1)‖ = t * Real.sqrt t := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.add_re, Complex.one_re, hz,
      Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
  rw [norm_div, norm_mul, Complex.norm_natCast, hexp, ← mul_div_assoc, mul_comm (t * Real.sqrt t)]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (norm_pos_iff.mpr hz₀) _) hden

set_option maxHeartbeats 1000000 in
theorem primitive_zeta_first_psi_bound (hRH : RiemannHypothesis) (t : ℝ) (ht : 2 ≤ t) :
    |primitive_psi_integrated t - t ^ 2 / 2| ≤ t * (Real.sqrt t / 20 + 4) := by
  let I := {z : ℂ // riemannXi z = 0}
  let J := {z : ℂ // 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0}
  let F (z : J) : ℂ := (analyticOrderNatAt riemannZeta z.val : ℂ) *
    (t : ℂ) ^ (z.val + 1) / (z.val * (z.val + 1))
  let A (z : I) : ℝ := (analyticOrderNatAt riemannXi z.val : ℝ) / ‖z.val‖ ^ 2
  let e : I ≃ J := XiZetaOrder.zeroEquiv riemannXi
    (fun _ h₀ h₁ => riemannXi_eq_mul_completedRiemannZeta h₀ h₁)
    SchoenfeldRH.riemannXi_zero_re_mem
  have ht₀ : 0 < t := by linarith
  have hmajor (z : I) : ‖F (e z)‖ ≤ (t * Real.sqrt t) * A z := by
    have hz := SchoenfeldRH.riemannXi_zero_re_of_RH hRH z.property
    change ‖(analyticOrderNatAt riemannZeta z.val : ℂ) *
      (t : ℂ) ^ (z.val + 1) / (z.val * (z.val + 1))‖ ≤ _
    rw [XiZetaOrder.order_eq riemannXi
      (fun _ h₀ h₁ => riemannXi_eq_mul_completedRiemannZeta h₀ h₁)
      differentiable_riemannXi z.val (SchoenfeldRH.riemannXi_zero_re_mem z.property)]
    exact primitive_first_psi_multiplier t ht₀ z.val hz _
  have hA : Summable A := SchoenfeldRH.summable_zero_inv_norm_sq hRH
  have hN : Summable (fun z : I => ‖F (e z)‖) :=
    (hA.mul_left (t * Real.sqrt t)).of_nonneg_of_le (fun _ => norm_nonneg _) hmajor
  have hsum : ‖∑' z : J, F z‖ ≤ t * Real.sqrt t * (1 / 20) := by
    rw [← e.tsum_eq F]
    calc
      _ ≤ ∑' z : I, ‖F (e z)‖ := norm_tsum_le_tsum_norm hN
      _ ≤ ∑' z : I, (t * Real.sqrt t) * A z :=
        hN.tsum_le_tsum hmajor (hA.mul_left _)
      _ ≤ _ := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (SchoenfeldRH.tsum_zero_inv_norm_sq_le hRH) (by positivity)
  obtain ⟨_, hP⟩ := GoldbachRealPsi.first_premise t ht
  change ‖(primitive_psi_integrated t : ℂ) - (((t ^ 2 / 2 : ℝ) : ℂ) - ∑' z : J, F z)‖ ≤ 4 * t at hP
  let U : ℂ := (primitive_psi_integrated t : ℂ) - (((t ^ 2 / 2 : ℝ) : ℂ) - ∑' z : J, F z)
  have heq : (((primitive_psi_integrated t - t ^ 2 / 2 : ℝ)) : ℂ) = U - ∑' z : J, F z := by
    rw [Complex.ofReal_sub]
    dsimp [U]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, heq]
  exact (norm_sub_le _ _).trans (by
    change ‖U‖ + ‖∑' z : J, F z‖ ≤ _
    exact (add_le_add hP hsum).trans_eq (by ring))

private theorem primitive_zeta_small {x : ℝ} (hx : 0 < x) (hx₂ : x < 2) :
    |primitive_quad_zeta x - x / 6| ≤ Real.sqrt x / 4 := by
  have hN : ⌊x⌋₊ < 2 := (Nat.floor_lt hx.le).mpr (by exact_mod_cast hx₂)
  have hQ : primitive_quad_zeta x = 0 := by
    unfold primitive_quad_zeta
    apply Finset.sum_eq_zero
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
    have he : n = 1 := by omega
    simp [he]
  have hs : Real.sqrt x ≤ 3 / 2 := by
    have h := Real.sqrt_le_sqrt (show x ≤ (3 / 2 : ℝ) ^ 2 by linarith)
    rwa [Real.sqrt_sq (by norm_num : 0 ≤ (3 / 2 : ℝ))] at h
  rw [hQ, zero_sub, abs_neg, abs_of_pos (by positivity : 0 < x / 6)]
  have hm := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg x)
  rw [← pow_two, Real.sq_sqrt hx.le] at hm
  linarith only [hm]

theorem primitive_zeta_quad_bound (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) :
    |primitive_quad_zeta x - x / 6| ≤
      (3 / 5 - 115 / 386 : ℝ) * Real.sqrt x + 70 * x ^ (-(1 / 4 : ℝ)) := by
  have hs := Real.sqrt_nonneg x
  have hr := Real.rpow_nonneg hx.le (-(1 / 4 : ℝ))
  by_cases hx₂ : 2 ≤ x
  · have hQ := primitive_quad_zeta_of_first_psi (primitive_zeta_first_psi_bound hRH) hx₂
    refine hQ.trans ?_
    by_cases hsmall : x ≤ 2401
    · have hp := Real.rpow_le_rpow hx.le hsmall (by norm_num : 0 ≤ (1 / 4 : ℝ))
      have he : (2401 : ℝ) ^ (1 / 4 : ℝ) = 7 := by
        rw [show (2401 : ℝ) = (7 : ℝ) ^ 4 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7)]
        norm_num
      rw [he] at hp
      rw [Real.rpow_neg hx.le, ← div_eq_mul_inv]
      have hfee : (10 : ℝ) ≤ 70 / x ^ (1 / 4 : ℝ) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mpr (by linarith only [hp])
      linarith only [hfee, hs]
    · have h := Real.sqrt_le_sqrt (show (49 : ℝ) ^ 2 ≤ x by linarith [le_of_not_ge hsmall])
      rw [Real.sqrt_sq (by norm_num : 0 ≤ (49 : ℝ))] at h
      linarith only [h, hr]
  · exact (primitive_zeta_small hx (lt_of_not_ge hx₂)).trans (by linarith only [hs, hr])

end PrimitiveQuadratic

namespace OnePlusTwoGRH.Release.Independent

open Complex Real

private theorem rh_of_zeta_half_plane
    (h : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hzero htriv hs1
  by_contra hre
  rcases lt_or_gt_of_ne hre with hlt | hgt
  swap
  · exact h s hgt hs1 hzero
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hzero
    norm_num at hzero
  have hw : 1 / 2 < (1 - s).re := by
    rw [sub_re, one_re]
    linarith
  have hw1 : 1 - s ≠ 1 := fun h0 => hs0 (by linear_combination -h0)
  have hwn : ∀ n : ℕ, 1 - s ≠ -n := by
    intro n h0
    have := congrArg re h0
    rw [neg_re, natCast_re] at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hfe := riemannZeta_one_sub hwn hw1
  rw [sub_sub_cancel, hzero] at hfe
  have hζ : riemannZeta (1 - s) ≠ 0 := h _ hw hw1
  have hΓ : Gamma (1 - s) ≠ 0 := Gamma_ne_zero hwn
  have hpow : (2 * (π : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h0 => mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) h0.1
  have hcos : cos (π * (1 - s) / 2) = 0 := by
    by_contra hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓ) hc) hζ hfe.symm
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsk : s = -2 * (k : ℂ) := by
    have h3 : (π : ℂ) * (s + 2 * k) = 0 := by linear_combination -2 * hk
    have h4 := (mul_eq_zero.1 h3).resolve_left hπ
    linear_combination h4
  have hk1 : 1 ≤ k := by
    by_contra hk1
    have hk0 : k ≤ 0 := by omega
    rcases eq_or_lt_of_le hk0 with hk0 | hk0
    · exact hs0 (by simp [hsk, hk0])
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : s.re = -2 * (k : ℝ) := by simp [hsk]
      linarith
  refine htriv ⟨(k - 1).toNat, ?_⟩
  have hcast : (((k - 1).toNat : ℤ) : ℂ) = ((k - 1 : ℤ) : ℂ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  rw [Int.cast_natCast] at hcast
  rw [hcast, hsk]
  push_cast
  ring

theorem principal_zeta_from_grh (hGRH : DirichletGRH) {x : ℝ} (hx : 0 < x) :
    |PrimitiveQuadratic.primitive_quad_zeta x - x/6| ≤
      (3/5-115/386 : ℝ)*Real.sqrt x + 70*x^(-(1/4 : ℝ)) :=
  PrimitiveQuadratic.primitive_zeta_quad_bound (rh_of_zeta_half_plane (zeta_half_plane hGRH)) hx

end OnePlusTwoGRH.Release.Independent

namespace OnePlusTwoGRH.Release.Independent

theorem principal_quad_preserves_frozen_budget (hGRH : DirichletGRH) {N : ℕ} (hN : 0 < N) :
    |(∑ i ∈ Finset.range N, quadraticWeight N (i+1) * ArithmeticFunction.vonMangoldt (i+1)) -
      (N : ℝ)/6| ≤ (3/5-115/386 : ℝ)*Real.sqrt (N : ℝ) + 70*(N : ℝ)^(-(1/4 : ℝ)) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have domain : (Finset.range N).image (fun i => i+1) = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · rintro ⟨lo, hi⟩
      exact ⟨n-1, by omega, by omega⟩
  have source := principal_zeta_from_grh hGRH (x := (N : ℝ))
    (by exact_mod_cast hN)
  unfold PrimitiveQuadratic.primitive_quad_zeta at source
  rw [Nat.floor_natCast, ← domain, Finset.sum_image (fun a _ b _ e => by omega)] at source
  convert source using 2
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold quadraticWeight PrimitiveQuadratic.primitive_quad_weight
  field_simp [hn]
  <;> ring

end OnePlusTwoGRH.Release.Independent
end

/- Chen.GRH.TrueWindow -/
section
noncomputable section
namespace SignedReflection.Targets
open Finset Real
open SpectralChen.Intervals.Rows.Quadratic

variable {N f : ℕ} [NeZero f]

omit [NeZero f] in
theorem Q_eq_closed (hN : 0 < N) (χ : DirichletCharacter ℂ f) :
    Q N χ = PrimitiveQuadraticBound.psiReal χ N := by
  have hN' : (N:ℝ) ≠ 0 := by positivity
  have he : Q N χ = ∑ n ∈ Icc 1 N, (vonWeight N n : ℂ) * χ n := by
    calc
      _ = ∑ n ∈ range (N+1), (vonWeight N n : ℂ) * χ n := by
        rw [sum_range_succ]
        simp [Q, vonWeight, kernel, div_self hN']
      _ = _ := by
        symm
        apply sum_subset
        · intro n hn
          simp only [mem_Icc,mem_range] at hn ⊢
          omega
        · intro n hn hn'
          simp only [mem_Icc,mem_range] at hn hn'
          have : n = 0 := by omega
          simp [this,vonWeight,kernel]
  rw [he,PrimitiveQuadraticBound.psiReal,Nat.floor_natCast]
  apply sum_congr rfl
  intro n _
  simp only [vonWeight,kernel,Complex.ofReal_mul]
  ring

theorem Q_mod_one (hN : 0 < N) (χ : DirichletCharacter ℂ 1) :
    Q N χ = (PrimitiveQuadratic.primitive_quad_zeta N : ℂ) := by
  rw [Q_eq_closed hN,PrimitiveQuadraticBound.psiReal,
    PrimitiveQuadratic.primitive_quad_zeta,Complex.ofReal_sum]
  apply sum_congr rfl
  intro n _
  have e : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  simp only [e,map_one,one_mul,Complex.ofReal_mul,PrimitiveQuadratic.primitive_quad_weight]

theorem GRH.quadratic (g : GRH) (hN : 0 < N)
    {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖Q N χ - centerTerm N f‖ ≤ √N * C f +
        (1/2 + (log f+70) * (N:ℝ)^(-(1/4:ℝ))) := by
  have hx : 0 < (N:ℝ) := by positivity
  by_cases h : f = 1
  · subst f
    have hpz := OnePlusTwoGRH.Release.Independent.principal_zeta_from_grh g.complete hx
    have e : centerTerm N 1 = (((N:ℝ)/6:ℝ):ℂ) := by simp [centerTerm, delta]
    rw [Q_mod_one hN,e,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    norm_num [C, eta, delta]
    linarith only [hpz, Real.sqrt_nonneg (N:ℝ)]
  · have hb := PrimitiveQuadraticBound.primitive_quad_all_real g.complete h hp hx
    rw [Q_eq_closed hN]
    simp only [C, eta, centerTerm, delta, ite_eq_right h, zero_mul, mul_zero, add_zero,
      Complex.ofReal_zero, sub_zero]
    linarith only [hb]

theorem GRH.quadratic_star (g : GRH) (hL : 42 ≤ log N)
    {z : ℝ} (hz : z ≤ exp (log N/10)) (q : ℕ)
    (hf : (f:ℝ) ≤ √N) {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖starQ N (starPrimes N z q) χ - centerTerm N f‖ ≤ √N * (C f + 0.001) := by
  have hn : 0 < N := by
    by_contra! hn
    have e : N = 0 := by omega
    norm_num [e] at hL
  exact star_budget hL hz q hf χ (g.quadratic hn hp)

end SignedReflection.Targets
end
end

/- Chen.GRH.TrueProgression -/
section
noncomputable section
namespace SignedReflection.Targets
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Resolvent
open Finset Real
open scoped Classical

variable {N q d f : ℕ} {z : ℝ} {J P : List ℕ}

theorem induced_star {E : Finset ℕ}
    (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ E) (χ : DirichletCharacter ℂ d) :
    transform N (starWeight N E) χ = starQ N E χ.primitiveCharacter := by
  unfold transform starQ
  apply sum_congr rfl
  intro n _
  by_cases h : n.Coprime d
  · have hh : χ.primitiveCharacter n = χ n := by
      simpa using χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h)
    rw [hh]
  suffices starWeight N E n = 0 by rw [this]; simp
  by_cases hp : IsPrimePow n
  · obtain ⟨p,k,hprime,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hp
    have hd : p ∣ d := by
      by_contra hn
      exact h ((hprime.coprime_iff_not_dvd.mpr hn).pow_left k)
    rw [starWeight_pow N E hprime hk.ne',ite_eq_left (he p hprime hd)]
  · simp [starWeight,vonWeight,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]

theorem coeff_sqrt (hL : 42 ≤ log N) (hf : 0 < f) (h : (f:ℝ) ≤ √N) :
    C f + 0.001 ≤ log N / 6 := by
  have hi := log_le_log (by exact_mod_cast hf : (0:ℝ) < f) h
  rw [log_sqrt (by positivity)] at hi
  unfold C eta delta
  split <;> linarith only [hL,hi]

theorem GRH.star_modulus (g : GRH) [NeZero d]
    (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10)) (h : (d:ℝ) ≤ √N)
    (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q)
    (χ : DirichletCharacter ℂ d) :
    ‖transform N (starWeight N (starPrimes N z q)) χ - centerTerm N χ.conductor‖ ≤
      √N * (log N/6) := by
  have hc := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have hf := (Nat.cast_le.mpr hc).trans h
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [induced_star he]
  exact (g.quadratic_star hL hz q hf χ.primitiveCharacter_isPrimitive).trans
    (mul_le_mul_of_nonneg_left (coeff_sqrt hL (NeZero.pos _) hf) (sqrt_nonneg _))

theorem GRH.ap_star (g : GRH)
    (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10)) (hd : 0 < d) (h : (d:ℝ) ≤ √N)
    (hn : N.Coprime d) (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q) :
    |ap N d (starWeight N (starPrimes N z q)) / ((N:ℝ)/6) - 1/(d.totient:ℝ)| ≤
      log N / √N := by
  have : NeZero d := ⟨hd.ne'⟩
  have h0 : (0:ℝ) < N := by
    by_contra! hn'
    have : N = 0 := by exact_mod_cast (le_antisymm hn' (Nat.cast_nonneg _))
    norm_num [this] at hL
  have ht : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hχ := sum_le_sum (s:=univ) (fun χ _ => g.star_modulus hL hz h he χ)
  rw [sum_const,card_univ,char_card,nsmul_eq_mul] at hχ
  have hb := (ap_error hn (starWeight N (starPrimes N z q))).trans
    (div_le_div_of_nonneg_right hχ ht.le)
  rw [mul_div_cancel_left₀ _ ht.ne',main, prod_empty,mul_one] at hb
  have hh : (0:ℝ) < (N:ℝ)/6 := by positivity
  rw [show 1/(d.totient:ℝ) = ((N:ℝ)/6/d.totient)/((N:ℝ)/6) by field_simp,
    ← sub_div,abs_div,abs_of_pos hh]
  apply (div_le_div_of_nonneg_right hb hh.le).trans
  have hs : 0 < √N := by positivity
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt h0.le]

theorem totient_list (hJ : J.Nodup) (hp : ∀ p ∈ J, Nat.Prime p) :
    1/(J.prod.totient:ℝ) = (J.map SpectralChen.Resolvent.g).prod := by
  induction J with
  | nil => simp
  | cons p J ih =>
    obtain ⟨hd,hJ⟩ := List.nodup_cons.mp hJ
    have hp' : ∀ r ∈ J, Nat.Prime r := fun r hr => hp r (List.mem_cons_of_mem p hr)
    have hp0 := hp p List.mem_cons_self
    rw [List.prod_cons,Nat.totient_mul (head_coprime hp0 hd hp'),Nat.totient_prime hp0,
      Nat.cast_mul,Nat.cast_sub hp0.one_lt.le,Nat.cast_one,List.map_cons,List.prod_cons,
      ← ih hJ hp',SpectralChen.Resolvent.g]
    simp [div_eq_mul_inv,mul_comm]

theorem prime_of_list_dvd {p : ℕ} (hp : p.Prime) (hj : ∀ r ∈ J, Nat.Prime r)
    (hd : p ∣ J.prod) : p ∈ J := by
  induction J with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons r J ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
        (hj r List.mem_cons_self)).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun s hs => hj s (List.mem_cons_of_mem r hs)) h)

theorem GRH.joint_hits (G : GRH)
    (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10)) (hq : q = 1 ∨ q.Prime)
    (hqN : N.Coprime q) (hP : (P ++ seven).Nodup) (hJ : J.Nodup)
    (hjp : J ⊆ P ++ seven) (hp : ∀ p ∈ J, Nat.Prime p ∧ (p:ℝ) ≤ z)
    (ha : ∀ p ∈ J, ¬ p ∣ N) (hc : q.Coprime J.prod)
    (h : ((q * J.prod:ℕ):ℝ) ≤ √N) :
    |(SpectralChen.Resolvent.primeRows N z q - primeReference P q) (bits N J)| ≤
      log N / √N := by
  have hj : ∀ p ∈ J, Nat.Prime p := fun p h => (hp p h).1
  have he : ∀ p, Nat.Prime p → p ∣ q * J.prod → p ∈ starPrimes N z q := by
    intro p hh hd
    rcases hh.dvd_mul.mp hd with hq' | hj'
    · rcases hq with rfl | hqp
      · exact (hh.not_dvd_one hq').elim
      have e := (Nat.prime_dvd_prime_iff_eq hh hqp).mp hq'
      exact mem_union_right _ (mem_filter.mpr ⟨mem_singleton.mpr e,hh⟩)
    · have hv := (hp p (prime_of_list_dvd hh hj hj')).2
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hv)),hh⟩))
  have hq' : 0 < q := hq.elim (by rintro rfl; trivial) Nat.Prime.pos
  have hd := Nat.mul_pos hq' (list_primes_pos hj)
  have hN := Nat.coprime_mul_iff_right.mpr ⟨hqN,list_coprime (J:=J)
    (fun p hv => ((hj p hv).coprime_iff_not_dvd.mpr (ha p hv)).symm)⟩
  have he' : 1/((q * J.prod).totient:ℝ) =
      (1/(q.totient:ℝ)) * (J.map SpectralChen.Resolvent.g).prod := by
    rw [Nat.totient_mul hc,Nat.cast_mul,← totient_list hJ hj]
    ring
  have hu := G.ap_star hL hz hd h hN he
  rw [he'] at hu
  change |(SpectralChen.Resolvent.primeRows N z q - primeReference P q)
      (fun ω => (J.map (fun p => hit N p ω)).prod)| ≤ _
  rw [LinearMap.sub_apply,reference_hits hP hJ hjp ha,primeRows_hits hc hJ hj ha]
  exact hu

end SignedReflection.Targets
end
end

/- Chen.Estimates.Common.ReciprocalPsi -/
section
noncomputable section
namespace SignedReflection.Reciprocal
open Targets Real Finset OnePlusTwoGRH.Release.Independent
open scoped ArithmeticFunction

def psi (x : ℝ) := ∑ n ∈ Icc 0 ⌊x⌋₊, Λ n
def first (x : ℝ) := ∑ n ∈ Icc 0 ⌊x⌋₊, (x - n) * Λ n
def rel (u : ℝ) := u^2 * exp (-u/2) / 25

variable {x u v : ℝ}

theorem zeta_rh (g : GRH) : RiemannHypothesis := by
  intro s he hn _
  have h0 : 0 < s.re := lt_of_not_ge (fun h => hn ((riemannZeta_eq_zero_iff_of_re_nonpos h).mp he))
  have h1 : s.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h he)
  exact g.1 s h0 h1 he

theorem exp_large (hu : 15 ≤ u) : 400 ≤ exp (u/2) := calc
  _ ≤ (2.7:ℝ)^7 := by norm_num
  _ ≤ (exp 1)^7 := by gcongr; linarith only [exp_one_gt_d9]
  _ = exp (↑(7:ℕ)*1) := (exp_nat_mul 1 7).symm
  _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith only [hu])

theorem sqrt_exp (u : ℝ) : √(exp u) = exp (u/2) := by
  rw [sqrt_eq_rpow, rpow_def_of_pos (exp_pos u), log_exp]
  congr 1
  ring

theorem psi_error (g : GRH) (hu : 9 ≤ u) :
    |psi (exp u) - exp u| ≤ 0.0398 * (exp (u/2) * u^2) := by
  have hl : 73.2 ≤ exp u := by
    calc
      _ ≤ (2.7:ℝ)^5 := by norm_num
      _ ≤ (exp 1)^5 := by gcongr; linarith only [exp_one_gt_d9]
      _ = exp (↑(5:ℕ)*1) := (exp_nat_mul 1 5).symm
      _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith only [hu])
  have h := Conjectures.Goldbach.RhSchoenfeldPsi (zeta_half_plane g.complete) (exp u) hl
  rw [sqrt_exp, log_exp] at h
  rw [psi, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), ArithmeticFunction.map_zero, zero_add,
    ← Icc_add_one_left_eq_Ioc]
  apply le_trans h
  have h₁ := mul_le_mul_of_nonneg_right schoenfeld_coefficient_le
    (show 0 ≤ exp (u/2) * u^2 by positivity)
  rw [div_eq_mul_inv] at h₁ ⊢
  linarith only [h₁]

theorem first_error (g : GRH) (hx : 0 < x) (hl : 9.7 ≤ log x) :
    |first x - x^2/2| ≤ 0.1*(x * √x) := by
  have hs : 80 ≤ exp (log x/2) := by
    have hh := log_le_sub_one_of_pos (show (0:ℝ) < 80/64 by norm_num)
    rw [log_div (by norm_num) (by norm_num), show (64:ℝ) = 2^6 by norm_num, log_pow] at hh
    apply (log_le_iff_le_exp (by norm_num)).mp
    push_cast at hh
    linarith only [hh, log_two_lt_d9, hl]
  rw [← log_sqrt hx.le, exp_log (sqrt_pos.mpr hx)] at hs
  have hx2 : 2 ≤ x := by nlinarith only [hs, sq_sqrt hx.le]
  have h := PrimitiveQuadratic.primitive_zeta_first_psi_bound (zeta_rh g) x hx2
  rw [first, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), ArithmeticFunction.map_zero,
    mul_zero, zero_add, ← Icc_add_one_left_eq_Ioc]
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_left hs hx.le, hx]

theorem rel_decreasing (hu : 15 ≤ u) (huv : u ≤ v) : rel v ≤ rel u := by
  have h₀ : 0 < u := by linarith
  have h : v ≤ u * exp ((v-u)/4) := by
    have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp ((v-u)/4)) h₀.le
    nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr huv), huv]
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h₀.le.trans huv) h 2)
    (exp_pos (-v/2)).le
  rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add,
    show (↑(2:ℕ):ℝ)*((v-u)/4)+ -v/2 = -u/2 by push_cast; ring] at h₂
  exact div_le_div_of_nonneg_right h₂ (by norm_num)

theorem psi_uniform (g : GRH) (hu : 15 ≤ u) (hx : exp u ≤ x) :
    psi x ≤ (1 + rel u)*x := by
  have hx₀ := (exp_pos _).trans_le hx
  have huv := (le_log_iff_exp_le hx₀).mpr hx
  have h := (abs_le.mp (psi_error g (by linarith only [hu,huv] : 9 ≤ log x))).2
  rw [exp_log hx₀] at h
  have he : rel (log x) * x = exp (log x/2) * log x^2 / 25 := by
    unfold rel
    have hh : exp (-log x/2) * x = exp (log x/2) := by
      nth_rw 2 [← exp_log hx₀]
      rw [← exp_add]
      congr 1
      ring
    linear_combination (log x^2 / 25) * hh
  linarith only [he,h,mul_le_mul_of_nonneg_right (rel_decreasing hu huv) hx₀.le,
    show 0 ≤ exp (log x/2) * log x^2 by positivity]

end SignedReflection.Reciprocal
end
end

/- Chen.Estimates.Common.ReciprocalKernel -/
section
noncomputable section
namespace SignedReflection.Reciprocal
open Real MeasureTheory

def F (x : ℝ) := 1/(x * log x)
def G (x : ℝ) := (log x + 1)/(x^2 * log x ^ 2)
def H (x : ℝ) := (2*log x ^ 2 + 3*log x + 2)/(x^3 * log x ^ 3)
def M (x : ℝ) := log (log x) - 1/log x
def R (x : ℝ) := M x - G x * (x^2/2) - 0.1/√x
def D (x : ℝ) := H x * (x^2/2) + 0.1/(2*x*√x)

variable {x a b : ℝ}

theorem derivF (hx : 1 < x) : HasDerivAt F (-G x) x := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  convert (hasDerivAt_const x (1:ℝ)).fun_div
    ((hasDerivAt_id' x).mul (hasDerivAt_log hx0.ne')) (by dsimp; positivity) using 1
  · rfl
  dsimp [G]
  field_simp
  ring

theorem derivG (hx : 1 < x) : HasDerivAt G (-H x) x := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  have h := hasDerivAt_log hx0.ne'
  convert (h.add_const 1).fun_div
    (((hasDerivAt_id' x).pow 2).mul (h.pow 2)) (by dsimp; positivity) using 1
  · rfl
  dsimp [H]
  field_simp
  ring

theorem derivM (hx : 1 < x) : HasDerivAt M (G x * x) x := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  have h := hasDerivAt_log hx0.ne'
  convert (h.log hl.ne').sub ((hasDerivAt_const x (1:ℝ)).fun_div h hl.ne') using 1
  · rfl
  dsimp [G]
  field_simp
  ring

theorem derivR (hx : 1 < x) : HasDerivAt R (D x) x := by
  have hx0 : 0 < x := by linarith
  have hs := sqrt_pos.mpr hx0
  convert ((derivM hx).sub ((derivG hx).mul (((hasDerivAt_id' x).pow 2).div_const 2))).sub
    ((hasDerivAt_const x (0.1:ℝ)).fun_div (hasDerivAt_sqrt hx0.ne') hs.ne') using 1
  · rfl
  dsimp [D]
  rw [sq_sqrt hx0.le]
  field_simp
  ring

theorem posG (hx : 1 < x) : 0 < G x := by
  have := log_pos hx
  have : 0 < x := by linarith
  unfold G
  positivity

theorem contG (ha : 1 < a) : ContinuousOn G (Set.Icc a b) :=
  fun _ hx => (derivG (ha.trans_le hx.1)).continuousAt.continuousWithinAt

theorem contH (ha : 1 < a) : ContinuousOn H (Set.Icc a b) := by
  intro x hx
  have hx' := ha.trans_le hx.1
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx'
  apply ContinuousAt.continuousWithinAt
  unfold H
  fun_prop (disch := positivity)

theorem contD (ha : 1 < a) : ContinuousOn D (Set.Icc a b) := by
  unfold D
  have h₁ : Continuous (fun x : ℝ => x^2/2) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => 2*x*√x) := by fun_prop
  refine ((contH ha).mul h₁.continuousOn).add (continuousOn_const.div h₂.continuousOn ?_)
  intro x hx
  have : 0 < x := by linarith [hx.1]
  change 2*x*√x ≠ 0
  positivity

theorem integral_le_diff {w W V : ℝ → ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Set.Icc a b))
    (hc : ContinuousOn V (Set.Icc a b))
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt W (V x) x)
    (hle : ∀ x ∈ Set.Icc a b, w x ≤ V x) :
    (∫ x in Set.Ioc a b, w x) ≤ W b - W a := by
  have hv := hc.integrableOn_Icc (μ := volume)
  have hv' := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hv
  have hd' : ∀ x ∈ Set.uIcc a b, HasDerivAt W (V x) x := by rwa [Set.uIcc_of_le hab]
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hv',
    intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_on (hw.mono_set Set.Ioc_subset_Icc_self)
    (hv.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
    (fun x hx => hle x (Set.Ioc_subset_Icc_self hx))

theorem G_cap (hx : 0 < x) (hl : 9 ≤ log x) :
    G x * (x * √x) ≤ 0.2 / √x := by
  have h : 0 < log x := by linarith
  have hs := sqrt_pos.mpr hx
  unfold G
  field_simp
  rw [sq_sqrt hx.le]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) hx.le,
    mul_nonneg (sq_nonneg (log x - 9)) hx.le, hx]

theorem H_cap (hx : 0 < x) (hl : 9 ≤ log x) :
    H x * (x^2/2+0.1*(x*√x)) ≤ D x := by
  have h : 0 < log x := by linarith
  have hs := sqrt_pos.mpr hx
  unfold D
  rw [mul_add]
  apply add_le_add_right
  unfold H
  field_simp
  rw [sq_sqrt hx.le]
  have h1 : 2*(2*log x^2 + 3*log x + 2) ≤ log x^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (log x)),
      sq_nonneg (log x - 9), hl]
  nlinarith only [h1, mul_le_mul_of_nonneg_right h1 hx.le]

end SignedReflection.Reciprocal
end
end

/- Chen.Estimates.Common.ReciprocalAbel -/
section
noncomputable section
namespace SignedReflection.Reciprocal
open Targets Real Finset MeasureTheory
open scoped ArithmeticFunction

variable {a b u v : ℝ}

set_option maxHeartbeats 600000 in
private lemma abel (c : ℕ → ℝ) (w d : ℝ → ℝ) (ha : 1 < a) (hab : a ≤ b)
    (hc : ContinuousOn d (Set.Icc a b)) (hd : ∀ x ∈ Set.Icc a b, HasDerivAt w (d x) x) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, w k * c k =
      w b * (∑ k ∈ Icc 0 ⌊b⌋₊, c k) - w a * (∑ k ∈ Icc 0 ⌊a⌋₊, c k) -
      ∫ t in Set.Ioc a b, d t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k := by
  have he : Set.EqOn (deriv w) d (Set.Icc a b) := fun x hx => (hd x hx).deriv
  rw [sum_mul_eq_sub_sub_integral_mul c (by linarith : 0 ≤ a) hab
    (fun x hx => (hd x hx).differentiableAt) (hc.congr he).integrableOn_Icc]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
    rw [he (Set.Ioc_subset_Icc_self hx)]

set_option maxHeartbeats 600000 in
def J (a b : ℝ) := ∫ t in Set.Ioc a b, G t * psi t

set_option maxHeartbeats 600000 in
lemma abel_one (ha : 1 < a) (hab : a ≤ b) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, F n * Λ n) =
      F b * psi b - F a * psi a + J a b := by
  rw [abel (fun n => Λ n) F (fun t => -G t) ha hab (contG ha).neg
    (fun _ hx => derivF (ha.trans_le hx.1))]
  simp only [neg_mul, integral_neg, sub_neg_eq_add, psi, J]

set_option maxHeartbeats 600000 in
private def moment (t : ℝ) := ∑ n ∈ Icc 0 ⌊t⌋₊, (n:ℝ) * Λ n

set_option maxHeartbeats 600000 in
private lemma first_eq (x : ℝ) : first x = x * psi x - moment x := by
  simp only [first, sub_mul, sum_sub_distrib, psi, moment, mul_sum]

set_option maxHeartbeats 600000 in
lemma intG (ha : 1 < a) :
    IntegrableOn (fun t => G t * psi t) (Set.Icc a b) :=
  integrableOn_mul_sum_Icc (fun n => Λ n) (by linarith) (contG ha).integrableOn_Icc

set_option maxHeartbeats 600000 in
lemma intH (ha : 1 < a) :
    IntegrableOn (fun t => H t * first t) (Set.Icc a b) := by
  have h₁ : IntegrableOn (fun t => H t * t * psi t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc (fun n => Λ n) (by linarith)
      ((contH ha).mul (continuousOn_id' _)).integrableOn_Icc
  have h₂ : IntegrableOn (fun t => H t * moment t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc (fun n => (n:ℝ) * Λ n) (by linarith)
      (contH ha).integrableOn_Icc
  simp only [first_eq, mul_sub, ← mul_assoc]
  exact h₁.sub h₂

set_option maxHeartbeats 600000 in
lemma abel_two (ha : 1 < a) (hab : a ≤ b) :
    J a b = G b * first b - G a * first a +
      ∫ t in Set.Ioc a b, H t * first t := by
  have h₁ := abel (fun n => Λ n) (fun t => G t * t) (fun t => -H t * t + G t) ha hab
    (((contH ha).neg.mul (continuousOn_id' _)).add (contG ha))
    (fun t ht => by simpa using (derivG (ha.trans_le ht.1)).fun_mul (hasDerivAt_id' t))
  have h₂ := abel (fun n => (n:ℝ) * Λ n) G (fun t => -H t) ha hab (contH ha).neg
    (fun _ hx => derivG (ha.trans_le hx.1))
  have hi : IntegrableOn (fun t => (-H t * t + G t) * psi t) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc (fun n => Λ n) (by linarith : 0 ≤ a)
      (((contH ha).neg.mul (continuousOn_id' _)).add (contG ha)).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
  have hj : IntegrableOn (fun t => -H t * moment t) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc (fun n => (n:ℝ) * Λ n) (by linarith : 0 ≤ a)
      (contH ha).neg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have he : (∫ t in Set.Ioc a b, (-H t * t + G t) * psi t) -
      (∫ t in Set.Ioc a b, -H t * moment t) =
      J a b - ∫ t in Set.Ioc a b, H t * first t := by
    rw [← integral_sub hi hj, J, ← integral_sub ((intG ha).mono_set Set.Ioc_subset_Icc_self)
      ((intH ha).mono_set Set.Ioc_subset_Icc_self)]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by
      rw [first_eq]
      ring
  rw [first_eq b, first_eq a]
  simp only [mul_assoc] at h₁
  unfold psi moment at he ⊢
  linarith only [h₁,h₂,he]

end SignedReflection.Reciprocal
end
end

/- Chen.Estimates.Common.Reciprocal -/
section
noncomputable section
namespace SignedReflection.Reciprocal
open Targets Real Finset MeasureTheory
open scoped ArithmeticFunction

variable {a b u v : ℝ}

set_option maxHeartbeats 800000 in
lemma integral_uniform (g : GRH) (hu : 15 ≤ u) (huv : u ≤ v) :
    J (exp u) (exp v) ≤ (1+rel u)*M (exp v) - (1+rel u)*M (exp u) := by
  have ha : 1 < exp u := one_lt_exp_iff.mpr (by linarith)
  apply integral_le_diff (V := fun t => (1+rel u) * (G t * t))
    (W := fun t => (1+rel u) * M t) (exp_le_exp.mpr huv) (intG ha)
    (continuousOn_const.mul ((contG ha).mul (continuousOn_id' _)))
  · exact fun _ ht => (derivM (ha.trans_le ht.1)).const_mul _
  · intro t ht
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (psi_uniform g hu ht.1) (posG (ha.trans_le ht.1)).le

set_option maxHeartbeats 800000 in
lemma integral_refined (g : GRH) (ha : 1 < a) (hl : 9.7 ≤ log a) (hab : a ≤ b) :
    J a b ≤ M b - M a + 0.12 / √a := by
  have ht : ∀ t ∈ Set.Icc a b, 9.7 ≤ log t :=
    fun _ hx => hl.trans (log_le_log (by linarith) hx.1)
  have hi : (∫ t in Set.Ioc a b, H t * first t) ≤ R b - R a := by
    refine integral_le_diff hab (intH ha) (contD ha)
      (fun _ hx => derivR (ha.trans_le hx.1)) ?_
    intro t hx
    have h₀ : 0 < t := by linarith [hx.1]
    have h₁ := ht t hx
    have hH : 0 ≤ H t := by
      have : 0 < log t := by linarith
      unfold H
      positivity
    have h₂ := (abs_le.mp (first_error g h₀ h₁)).2
    apply le_trans _ (H_cap h₀ (by linarith))
    exact mul_le_mul_of_nonneg_left (by linarith only [h₂]) hH
  have hx : 0 < a := by linarith
  have hy := hx.trans_le hab
  have hb := hl.trans (log_le_log hx hab)
  have e₁ := mul_le_mul_of_nonneg_left (abs_le.mp (first_error g hx hl)).1 (posG ha).le
  have e₂ := mul_le_mul_of_nonneg_left (abs_le.mp (first_error g hy hb)).2 (posG (ha.trans_le hab)).le
  rw [abel_two ha hab]
  unfold R at hi
  have c₁ := G_cap hx (by linarith)
  have c₂ := G_cap hy (by linarith)
  simp only [div_eq_mul_inv] at hi c₁ c₂ ⊢
  linarith only [hi,e₁,e₂,c₁,c₂,show 0 ≤ (√b)⁻¹ by positivity]

set_option maxHeartbeats 800000 in
lemma primes_to_psi (_hu : 9.7 ≤ u) (huv : u ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ 1/exp u + (∑ n ∈ Ioc ⌊exp u⌋₊ ⌊exp v⌋₊, F n * Λ n) := by
  let m := ⌊exp u⌋₊
  let w := fun p : ℕ => if p = m then 1/exp u else F p * Λ p
  have hsub : s ⊆ Icc m ⌊exp v⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨Nat.cast_le.mp ((Nat.floor_le (exp_pos u).le).trans (hs p hp).2.1),
      Nat.le_floor (hs p hp).2.2⟩
  calc
    _ ≤ ∑ p ∈ s, w p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpr, h₁, -⟩ := hs p hp
      unfold w
      split
      · exact one_div_le_one_div_of_le (exp_pos _) h₁
      · have hl : 0 < log p := log_pos (by exact_mod_cast hpr.one_lt)
        have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
        rw [F, ArithmeticFunction.vonMangoldt_apply_prime hpr]
        field_simp
        exact le_rfl
    _ ≤ ∑ p ∈ Icc m ⌊exp v⌋₊, w p := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p _ _
      unfold w F
      split
      · positivity
      · exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
          (log_natCast_nonneg _))) ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by
      rw [← add_sum_Ioc_eq_sum_Icc (Nat.floor_mono (exp_le_exp.mpr huv))]
      have hw : w m = 1 / exp u := by simp [w]
      rw [hw]
      exact congrArg (fun t => 1 / exp u + t) (sum_congr rfl fun p hp =>
        ite_eq_right (mem_Ioc.mp hp).1.ne')

set_option maxHeartbeats 800000 in
lemma endpoint (g : GRH) (hu : 15 ≤ u) :
    1 / exp u + 1/u - u * exp (-u/2) / 25 ≤ F (exp u) * psi (exp u) ∧
    F (exp u) * psi (exp u) ≤ 1/u + u * exp (-u/2) / 25 := by
  have hu₀ : 0 < u := by linarith
  have he : exp u = exp (u/2)^2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hn : exp (-u/2) = (exp (u/2))⁻¹ := by rw [neg_div, exp_neg]
  have h := abs_le.mp (psi_error g (by linarith : 9 ≤ u))
  rw [he] at h
  have e : 1 ≤ 0.0002 * exp (u/2) * u :=
    by linarith only [mul_le_mul (exp_large hu) hu (by norm_num) (exp_pos _).le]
  rw [F, log_exp, he, hn]
  constructor
  · field_simp
    nlinarith only [h.1, mul_le_mul_of_nonneg_right e hu₀.le]
  · field_simp
    linarith only [h.2, show 0 ≤ exp (u/2)*u^2 by positivity]

set_option maxHeartbeats 800000 in
theorem t2 (g : GRH) (hu : 15 ≤ u) (huv : u ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 0.12*(u*exp (-u/2) + v*exp (-v/2)) := by
  have ha := one_lt_exp_iff.mpr (show 0 < u by linarith)
  have hv : 0 < v := by linarith
  have hi := integral_refined g ha (by rw [log_exp]; linarith) (exp_le_exp.mpr huv)
  rw [M,M,log_exp,log_exp,sqrt_exp,div_eq_mul_inv 0.12,← exp_neg,← neg_div] at hi
  apply le_trans (primes_to_psi (by linarith) huv s hs)
  rw [abel_one ha (exp_le_exp.mpr huv), log_div hv.ne' (by linarith)]
  linarith only [hi, (endpoint g hu).1, (endpoint g (hu.trans huv)).2,
    mul_le_mul_of_nonneg_right hu (exp_pos (-u/2)).le,
    mul_pos hv (exp_pos (-v/2)), exp_pos (-u/2)]

set_option maxHeartbeats 800000 in
theorem z3 (g : GRH) (hu : 15 ≤ u) (huv : u ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (1 + rel u)*log (v/u) + 2*rel u/u := by
  have hu₀ : 0 < u := by linarith
  have hv := hu₀.trans_le huv
  have ha := one_lt_exp_iff.mpr hu₀
  have hi := integral_uniform g hu huv
  rw [M,M,log_exp,log_exp] at hi
  have hb : F (exp v) * psi (exp v) ≤ (1+rel u)*(1/v) := by
    rw [F, log_exp]
    apply le_trans (mul_le_mul_of_nonneg_left (psi_uniform g hu (exp_le_exp.mpr huv))
      (by positivity))
    field_simp
    exact le_rfl
  have h₁ : 2 * rel u/u = 2 * (u * exp (-u/2) / 25) := by unfold rel; field_simp
  have h₂ : rel u * (1/u) = u * exp (-u/2) / 25 := by unfold rel; field_simp
  apply le_trans (primes_to_psi (by linarith) huv s hs)
  rw [abel_one ha (exp_le_exp.mpr huv), log_div hv.ne' hu₀.ne']
  linarith only [hi,hb,h₁,h₂,(endpoint g hu).1]

end SignedReflection.Reciprocal
end
end
