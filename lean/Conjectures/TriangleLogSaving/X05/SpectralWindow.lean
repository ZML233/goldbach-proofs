import Mathlib
import Conjectures.TriangleLogSaving.Am110a
import Conjectures.TriangleLogSaving.X05.MacroBase
import Conjectures.TriangleLogSaving.X05.PrimeBounds
import Conjectures.TriangleLogSaving.X05.SpectralBase


-- SPDX-License-Identifier: Apache-2.0

noncomputable section

namespace X05Spectral

open Finset MeasureTheory Filter
open AM110Seed AM110Tent AM110Proof
open AnalyticNumberTheory.RiemannZeta
open X05Prime
open scoped Classical Interval Topology

/-! ### 4. Unified `L²`-in-`x` Spectral Window Theorem (`spectral_window_l2`) -/

/-- Exact evaluation of `∫ v in α..β, exp(i * γ * v)` for `γ ≠ 0`. -/
lemma integral_exp_I_mul {γ α β : ℝ} (hγ : γ ≠ 0) :
    (∫ v in α..β, Complex.exp (Complex.I * (γ : ℂ) * (v : ℂ))) =
      (Complex.exp (Complex.I * (γ : ℂ) * (β : ℂ)) - Complex.exp (Complex.I * (γ : ℂ) * (α : ℂ))) /
        (Complex.I * (γ : ℂ)) := by
  have hnz : Complex.I * (γ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hγ)
  have hD : ∀ v : ℝ, HasDerivAt
      (fun t : ℝ => Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ)) / (Complex.I * (γ : ℂ)))
      (Complex.exp (Complex.I * (γ : ℂ) * (v : ℂ))) v := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have h2 := ((h1.const_mul (Complex.I * (γ : ℂ))).cexp).div_const (Complex.I * (γ : ℂ))
    convert h2 using 1
    have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
    field_simp [Complex.I_ne_zero, hγC]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hD v)
    ((by fun_prop : Continuous fun v : ℝ => Complex.exp (Complex.I * (γ : ℂ) * (v : ℂ))).intervalIntegrable α β), sub_div]

/-- Auxiliary: geometric weighted Cauchy-Schwarz with ratio `3 / 4`. -/
private lemma dyadic_cs_decay (J : ℕ) (a : ℕ → ℝ) :
    (∑ j ∈ range J, a j) ^ 2 ≤ 4 * ∑ j ∈ range J, (4 / 3 : ℝ) ^ j * (a j) ^ 2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq (range J)
    (fun j => (Real.sqrt (3 / 4 : ℝ)) ^ j) (fun j => (Real.sqrt (4 / 3 : ℝ)) ^ j * a j)
  have hprod_sqrt : Real.sqrt (3 / 4 : ℝ) * Real.sqrt (4 / 3 : ℝ) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hlhs : (∑ j ∈ range J, (Real.sqrt (3 / 4 : ℝ)) ^ j * ((Real.sqrt (4 / 3 : ℝ)) ^ j * a j)) =
      ∑ j ∈ range J, a j := by
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← mul_pow, hprod_sqrt, one_pow, one_mul]
  rw [hlhs] at hcs
  have hsum1 : (∑ j ∈ range J, ((Real.sqrt (3 / 4 : ℝ)) ^ j) ^ 2) ≤ 4 := by
    have hrew : ∀ j : ℕ, ((Real.sqrt (3 / 4 : ℝ)) ^ j) ^ 2 = (3 / 4 : ℝ) ^ j := fun j => by
      rw [← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num)]
    simp_rw [hrew]
    rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ J := by positivity
    rw [show ((3 / 4 : ℝ) ^ J - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ J) by ring]
    linarith
  have hsum2 : (∑ j ∈ range J, ((Real.sqrt (4 / 3 : ℝ)) ^ j * a j) ^ 2) =
      ∑ j ∈ range J, (4 / 3 : ℝ) ^ j * (a j) ^ 2 := by
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [hsum2] at hcs
  have hnn2 : 0 ≤ ∑ j ∈ range J, (4 / 3 : ℝ) ^ j * (a j) ^ 2 := sum_nonneg fun _ _ => by positivity
  nlinarith

/-- Auxiliary: centered two-sided geometric Cauchy-Schwarz around `J₀` with ratio `3 / 4`. -/
private lemma dyadic_cs_peak (J J₀ : ℕ) (a : ℕ → ℝ) :
    (∑ j ∈ range J, a j) ^ 2 ≤ 8 * ∑ j ∈ range J, (4 / 3 : ℝ) ^ (Int.natAbs ((j : ℤ) - (J₀ : ℤ))) * (a j) ^ 2 := by
  let d : ℕ → ℕ := fun j => Int.natAbs ((j : ℤ) - (J₀ : ℤ))
  have hcs := sum_mul_sq_le_sq_mul_sq (range J)
    (fun j => (Real.sqrt (3 / 4 : ℝ)) ^ (d j)) (fun j => (Real.sqrt (4 / 3 : ℝ)) ^ (d j) * a j)
  have hprod_sqrt : Real.sqrt (3 / 4 : ℝ) * Real.sqrt (4 / 3 : ℝ) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hlhs : (∑ j ∈ range J, (Real.sqrt (3 / 4 : ℝ)) ^ (d j) * ((Real.sqrt (4 / 3 : ℝ)) ^ (d j) * a j)) =
      ∑ j ∈ range J, a j := by
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← mul_pow, hprod_sqrt, one_pow, one_mul]
  rw [hlhs] at hcs
  have hsum1 : (∑ j ∈ range J, ((Real.sqrt (3 / 4 : ℝ)) ^ (d j)) ^ 2) ≤ 8 := by
    have hrew : ∀ j : ℕ, ((Real.sqrt (3 / 4 : ℝ)) ^ (d j)) ^ 2 = (3 / 4 : ℝ) ^ (d j) := fun j => by
      rw [← pow_mul, mul_comm (d j) 2, pow_mul, Real.sq_sqrt (by norm_num)]
    simp_rw [hrew]
    rw [← sum_filter_add_sum_filter_not (range J) (fun j => j ≤ J₀)]
    have hleft : (∑ j ∈ (range J).filter (fun j => j ≤ J₀), (3 / 4 : ℝ) ^ (d j)) ≤ 4 := by
      have hinj : (∑ j ∈ (range J).filter (fun j => j ≤ J₀), (3 / 4 : ℝ) ^ (d j)) =
          ∑ k ∈ ((range J).filter (fun j => j ≤ J₀)).image d, (3 / 4 : ℝ) ^ k := by
        rw [sum_image]; intro x hx y hy heq
        have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
        dsimp only [d] at heq; omega
      rw [hinj]
      have hsub : ((range J).filter (fun j => j ≤ J₀)).image d ⊆ range (J₀ + 1) := by
        intro k hk; rcases mem_image.mp hk with ⟨j, hj, rfl⟩
        have hj' := (mem_filter.mp hj).2; simp only [mem_range, d]; omega
      calc
        _ ≤ ∑ k ∈ range (J₀ + 1), (3 / 4 : ℝ) ^ k := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 4 := by
            rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1),
              show ((3 / 4 : ℝ) ^ (J₀ + 1) - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ (J₀ + 1)) by ring]
            linarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (J₀ + 1) by positivity]
    have hright : (∑ j ∈ (range J).filter (fun j => ¬ j ≤ J₀), (3 / 4 : ℝ) ^ (d j)) ≤ 4 := by
      have hinj : (∑ j ∈ (range J).filter (fun j => ¬ j ≤ J₀), (3 / 4 : ℝ) ^ (d j)) =
          ∑ k ∈ ((range J).filter (fun j => ¬ j ≤ J₀)).image d, (3 / 4 : ℝ) ^ k := by
        rw [sum_image]; intro x hx y hy heq
        have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
        dsimp only [d] at heq; omega
      rw [hinj]
      have hsub : ((range J).filter (fun j => ¬ j ≤ J₀)).image d ⊆ range (J + 1) := by
        intro k hk; rcases mem_image.mp hk with ⟨j, hj, rfl⟩
        have hj1 := mem_range.mp (mem_filter.mp hj).1; have hj2 := (mem_filter.mp hj).2
        simp only [mem_range, d]; omega
      calc
        _ ≤ ∑ k ∈ range (J + 1), (3 / 4 : ℝ) ^ k := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 4 := by
            rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1),
              show ((3 / 4 : ℝ) ^ (J + 1) - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ (J + 1)) by ring]
            linarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (J + 1) by positivity]
    linarith
  have hsum2 : (∑ j ∈ range J, ((Real.sqrt (4 / 3 : ℝ)) ^ (d j) * a j) ^ 2) =
      ∑ j ∈ range J, (4 / 3 : ℝ) ^ (d j) * (a j) ^ 2 := by
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm (d j) 2, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [hsum2] at hcs
  have hnn2 : 0 ≤ ∑ j ∈ range J, (4 / 3 : ℝ) ^ (d j) * (a j) ^ 2 := sum_nonneg fun _ _ => by positivity
  nlinarith

/-- Elementary bound `((j + 2)^2) * (2 / 3)^j ≤ 32 * (8 / 9)^j`, hence finite sum `≤ 288`. -/
private lemma sum_sq_mul_two_thirds_le (J : ℕ) :
    (∑ j ∈ range J, ((j : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ j) ≤ 288 := by
  have hpt : ∀ j : ℕ, ((j : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ j ≤ 32 * (8 / 9 : ℝ) ^ j := by
    intro j
    have hpoly : ((j : ℝ) + 2) ^ 2 ≤ 32 * (4 / 3 : ℝ) ^ j := by
      induction j with
      | zero => norm_num
      | succ k ih =>
        by_cases hk : k < 6
        · interval_cases k <;> norm_num
        · have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 6 ≤ k)
          have hstep : (((k + 1 : ℕ) : ℝ) + 2) ^ 2 ≤ (4 / 3 : ℝ) * ((k : ℝ) + 2) ^ 2 := by
            push_cast; nlinarith
          have hpow : 32 * (4 / 3 : ℝ) ^ (k + 1) = (4 / 3 : ℝ) * (32 * (4 / 3 : ℝ) ^ k) := by rw [pow_succ]; ring
          rw [hpow]
          exact hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
    calc
      ((j : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ j
        ≤ (32 * (4 / 3 : ℝ) ^ j) * (2 / 3 : ℝ) ^ j := mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = 32 * ((4 / 3 : ℝ) * (2 / 3 : ℝ)) ^ j := by rw [mul_assoc, ← mul_pow]
      _ = 32 * (8 / 9 : ℝ) ^ j := by norm_num
  calc
    (∑ j ∈ range J, ((j : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ j)
      ≤ ∑ j ∈ range J, 32 * (8 / 9 : ℝ) ^ j := sum_le_sum fun j _ => hpt j
    _ = 32 * ∑ j ∈ range J, (8 / 9 : ℝ) ^ j := (mul_sum ..).symm
    _ ≤ 32 * 9 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [geom_sum_eq (by norm_num : (8 / 9 : ℝ) ≠ 1),
            show ((8 / 9 : ℝ) ^ J - 1) / (8 / 9 - 1) = 9 * (1 - (8 / 9 : ℝ) ^ J) by ring]
          linarith [show (0 : ℝ) ≤ (8 / 9 : ℝ) ^ J by positivity]
    _ = 288 := by norm_num

/-- Helper: bound `∑ k ∈ Sh j, ‖dirPoly S w γ_k‖^2` on dyadic shell `j`. -/
private lemma high_freq_shell_ms (Z : ZetaZeroEnumeration)
    {C_ms : ℝ}
    (hMS : ∀ (B : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (C_w R : ℝ),
      2 ≤ B → 0 ≤ C_w → (∀ s ∈ S, s ∈ Icc 2 B) →
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂) →
      (∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ)) →
      max 20 (4 * (B : ℝ)) ≤ R →
      Summable (fun k => W Z R k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) ∧
      (∑' k, W Z R k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) ≤
        C_ms * C_w ^ 2 * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * R * Real.log R +
          (S.card : ℝ) * (1 + Real.log (B : ℝ))))
    {B : ℕ} {S : Finset ℕ} {w : ℕ → ℝ} {C_w H_cut : ℝ}
    (hB : 2 ≤ B) (hCw : 0 ≤ C_w)
    (hSB : ∀ s ∈ S, s ∈ Icc 2 B)
    (hcop : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂)
    (hw : ∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ))
    (hH20 : 20 ≤ H_cut) (hH4B : 4 * (B : ℝ) ≤ H_cut) (j : ℕ) :
    let Shj := (finite_num_window Z ((2 : ℝ) ^ (j + 1) * H_cut)).toFinset.filter (fun k => (2 : ℝ) ^ j * H_cut < |(Z.zero k).im|)
    (∑ k ∈ Shj, ‖dirPoly S w (Z.zero k).im‖ ^ 2) ≤
      4 * C_ms * C_w ^ 2 * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * ((2 : ℝ) ^ (j + 1) * H_cut) * Real.log ((2 : ℝ) ^ (j + 1) * H_cut) +
        (S.card : ℝ) * (1 + Real.log (B : ℝ))) := by
  intro Shj
  have hHpos : 0 < H_cut := by linarith
  set Rj := (2 : ℝ) ^ (j + 1) * H_cut
  have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
  have hRj_ge : max 20 (4 * (B : ℝ)) ≤ Rj :=
    (max_le hH20 hH4B).trans (le_mul_of_one_le_left hHpos.le hp1)
  obtain ⟨hSumR, hBdR⟩ := hMS B S w C_w Rj hB hCw hSB hcop hw hRj_ge
  have h14 : ∀ k ∈ Shj, (1 / 4 : ℝ) ≤ W Z Rj k := by
    intro k hk
    have hle : |(Z.zero k).im| ≤ Rj := (finite_num_window Z Rj).mem_toFinset.mp (mem_filter.mp hk).1
    apply sincSq_lower
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Rj), div_le_iff₀ (by positivity)]
    linarith
  have hstep : (∑ k ∈ Shj, ‖dirPoly S w (Z.zero k).im‖ ^ 2) ≤
      4 * ∑ k ∈ Shj, W Z Rj k * ‖dirPoly S w (Z.zero k).im‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have := mul_le_mul_of_nonneg_right (h14 k hk) (sq_nonneg ‖dirPoly S w (Z.zero k).im‖)
    linarith
  have htsum_le := (hSumR.sum_le_tsum Shj fun k _ =>
    mul_nonneg (W_nonneg Z Rj k) (sq_nonneg ‖dirPoly S w (Z.zero k).im‖)).trans hBdR
  have h4 := mul_le_mul_of_nonneg_left htsum_le (by norm_num : (0 : ℝ) ≤ 4)
  exact hstep.trans (h4.trans_eq (by ring))

/-- Helper: per-shell `L²` bound on `Gj'` (with `min(1, 16*(T/(2^j * H_cut))^2)^2` weight decay). -/
private lemma high_freq_shell_G' (Z : ZetaZeroEnumeration)
    {C_ms C_sp : ℝ} (hCms : 0 < C_ms) (hCsp : 0 < C_sp)
    (hMS : ∀ (B : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (C_w R : ℝ),
      2 ≤ B → 0 ≤ C_w → (∀ s ∈ S, s ∈ Icc 2 B) →
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂) →
      (∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ)) →
      max 20 (4 * (B : ℝ)) ≤ R →
      Summable (fun k => W Z R k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) ∧
      (∑' k, W Z R k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) ≤
        C_ms * C_w ^ 2 * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * R * Real.log R +
          (S.card : ℝ) * (1 + Real.log (B : ℝ))))
    (hSp : ∀ (K : Finset ℕ) (c : ℕ → ℂ) (α β : ℝ), α ≤ β → β - α ≤ 4 →
      (∫ v in α..β, ‖∑ k ∈ K, c k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ ^ 2) ≤
        C_sp * ∑ j ∈ K, ‖c j‖ ^ 2 * Real.log (4 + |(Z.zero j).im|))
    {N B J₀ : ℕ} {S : Finset ℕ} {w : ℕ → ℝ} {C_w T H_cut δ : ℝ}
    (hN : 4 ≤ N) (hB : 2 ≤ B) (hCw : 0 ≤ C_w)
    (hSB : ∀ s ∈ S, s ∈ Icc 2 B)
    (hcop : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂)
    (hw : ∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ))
    (hH20 : 20 ≤ H_cut) (hH4B : 4 * (B : ℝ) ≤ H_cut) (hHT : H_cut ≤ T) (hTN : T ≤ 8 * (N : ℝ))
    (hJ0_lo : (2 : ℝ) ^ J₀ * H_cut ≤ T) (hJ0_hi : T < (2 : ℝ) ^ (J₀ + 1) * H_cut) (j : ℕ) :
    let Shj := (finite_num_window Z ((2 : ℝ) ^ (j + 1) * H_cut)).toFinset.filter (fun k => (2 : ℝ) ^ j * H_cut < |(Z.zero k).im|)
    let c : ℕ → ℂ := fun k =>
      (W Z T k : ℂ) * dirPoly S w (Z.zero k).im *
        Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (δ : ℂ)) / (Complex.I * ((Z.zero k).im : ℂ))
    (∫ v in (Real.log (N : ℝ) - 1)..(Real.log (2 * (N : ℝ)) + 1),
      ‖∑ k ∈ Shj, (Complex.I * ((Z.zero k).im : ℂ) * c k) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ ^ 2) ≤
      2 ^ 16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
        ((Int.natAbs ((j : ℤ) - (J₀ : ℤ)) : ℝ) + 2) ^ 2 *
        (1 / 2 : ℝ) ^ (Int.natAbs ((j : ℤ) - (J₀ : ℤ))) *
        (T * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) + (S.card : ℝ) / H_cut)) := by
  intro Shj c
  set M_S := ∑ s ∈ S, (1 : ℝ) / (s : ℝ)
  have hMS_nn : 0 ≤ M_S := sum_nonneg fun _ _ => by positivity
  have hHpos : 0 < H_cut := by linarith
  have hTpos : 0 < T := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN4_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog4N_ge1 : 1 ≤ Real.log (4 * (N : ℝ)) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_three]
  have hlog4N_nn : 0 ≤ Real.log (4 * (N : ℝ)) := by linarith only [hlog4N_ge1]
  have hN4_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog4N_ge1 : 1 ≤ Real.log (4 * (N : ℝ)) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_three]
  set α := Real.log (N : ℝ) - 1
  set β := Real.log (2 * (N : ℝ)) + 1
  have hαβ : α ≤ β := by
    dsimp only [α, β]; linarith [Real.log_le_log hNpos (by linarith : (N : ℝ) ≤ 2 * (N : ℝ))]
  have hlen4 : β - α ≤ 4 := by
    dsimp only [α, β]; rw [Real.log_mul (by norm_num) hNpos.ne']; linarith [Real.log_two_lt_d9]
  set Rj := (2 : ℝ) ^ (j + 1) * H_cut
  set d : ℕ := Int.natAbs ((j : ℤ) - (J₀ : ℤ))
  have hRj_pos : 0 < Rj := by positivity
  have hlogRj_le : Real.log (4 + Rj) ≤ 2 * ((d : ℝ) + 2) * Real.log (4 * (N : ℝ)) := by
    have h1 : 4 + Rj ≤ (2 : ℝ) ^ (d + 2) * (8 * (N : ℝ)) := by
      have hp_le : (2 : ℝ) ^ (j + 1) * H_cut ≤ (2 : ℝ) ^ (d + 1) * T := by
        by_cases hle : j ≤ J₀
        · have hstep : (2 : ℝ) ^ (j + 1) * H_cut ≤ 2 * T := by
            have : (2 : ℝ) ^ (j + 1) * H_cut ≤ 2 * ((2 : ℝ) ^ J₀ * H_cut) := by
              have hp : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J₀ := by
                exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hle
              rw [pow_succ]; nlinarith only [hp, hHpos]
            linarith only [this, hJ0_lo]
          have h1d : (2 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ d + 1)
          nlinarith only [hstep, h1d, hTpos]
        · have hd_eq : j = J₀ + d := by dsimp only [d]; omega
          have hpow : (2 : ℝ) ^ (j + 1) * H_cut = (2 : ℝ) ^ d * ((2 : ℝ) ^ (J₀ + 1) * H_cut) := by
            rw [hd_eq, show J₀ + d + 1 = d + (J₀ + 1) by omega, pow_add]; ring
          rw [hpow]
          have h1 : (2 : ℝ) ^ (J₀ + 1) * H_cut ≤ 2 * T := by rw [pow_succ]; linarith only [hJ0_lo]
          have h2 : (2 : ℝ) ^ d * (2 * T) = (2 : ℝ) ^ (d + 1) * T := by rw [pow_succ]; ring
          nlinarith only [h1, h2, show (0 : ℝ) ≤ (2 : ℝ) ^ d by positivity]
      have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
      have hp2 : (2 : ℝ) ^ (d + 2) = 2 * (2 : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
      dsimp only [Rj]; nlinarith only [hp_le, hTN, hN4_real, hp1, hp2]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    have hlog8 : Real.log (8 * (N : ℝ)) ≤ 2 * Real.log (4 * (N : ℝ)) := by
      have : 8 * (N : ℝ) ≤ (4 * (N : ℝ)) ^ 2 := by nlinarith only [hN4_real]
      have h := Real.log_le_log (by positivity) this
      rwa [Real.log_pow] at h
    have hlog2 : Real.log 2 ≤ Real.log (4 * (N : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith only [hN4_real])
    push_cast at h2; nlinarith only [h2, hlog8, hlog2, Nat.cast_nonneg (α := ℝ) d, hlog4N_ge1]
  have hlogRj_le' : Real.log Rj ≤ 2 * ((d : ℝ) + 2) * Real.log (4 * (N : ℝ)) :=
    (Real.log_le_log hRj_pos (by linarith)).trans hlogRj_le
  have hlogB_le : 1 + Real.log (B : ℝ) ≤ 2 * ((d : ℝ) + 2) * Real.log (4 * (N : ℝ)) := by
    have hB_le : (B : ℝ) ≤ 4 * (N : ℝ) := by linarith only [hH4B, hHT, hTN]
    have h1 : Real.log (B : ℝ) ≤ Real.log (4 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < B)) hB_le
    nlinarith only [h1, Nat.cast_nonneg (α := ℝ) d, hlog4N_ge1]
  set wj : ℝ := if j ≤ J₀ then (1 : ℝ) else 256 / ((2 : ℝ) ^ d) ^ 4
  have hwj_nn : 0 ≤ wj := by dsimp only [wj]; split_ifs <;> positivity
  have hWsq : ∀ k ∈ Shj, (W Z T k) ^ 2 ≤ wj := by
    intro k hk
    dsimp only [wj]
    split_ifs with hle
    · exact pow_le_one₀ (W_nonneg Z T k) (sincSq_le_one _)
    · have hgt : (2 : ℝ) ^ j * H_cut < |(Z.zero k).im| := (mem_filter.mp hk).2
      have hd_eq : j = J₀ + d := by dsimp only [d]; omega
      have hT_lt : T * (2 : ℝ) ^ (d - 1) < |(Z.zero k).im| := by
        have hd1 : 1 ≤ d := by dsimp only [d]; omega
        have hpow : (2 : ℝ) ^ j * H_cut = ((2 : ℝ) ^ (J₀ + 1) * H_cut) * (2 : ℝ) ^ (d - 1) := by
          calc
            (2 : ℝ) ^ j * H_cut = (2 : ℝ) ^ (J₀ + 1 + (d - 1)) * H_cut := by congr 2; omega
            _ = ((2 : ℝ) ^ (J₀ + 1) * (2 : ℝ) ^ (d - 1)) * H_cut := by rw [pow_add]
            _ = ((2 : ℝ) ^ (J₀ + 1) * H_cut) * (2 : ℝ) ^ (d - 1) := by ring
        rw [hpow] at hgt
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hJ0_hi.le (by positivity)) hgt
      have hsh := AM110Proof.weight_shell hTpos hT_lt
      have hW_le : W Z T k ≤ 16 / ((2 : ℝ) ^ d) ^ 2 := by
        have hd1 : 1 ≤ d := by dsimp only [d]; omega
        have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
          calc
            (2 : ℝ) ^ d = (2 : ℝ) ^ ((d - 1) + 1) := by congr 1; omega
            _ = (2 : ℝ) ^ (d - 1) * 2 := by rw [pow_succ]
            _ = 2 * (2 : ℝ) ^ (d - 1) := by ring
        refine hsh.trans_eq ?_
        rw [hpow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
        field_simp [show (2 : ℝ) ^ (d - 1) ≠ 0 by positivity]; ring
      have hsq := pow_le_pow_left₀ (W_nonneg Z T k) hW_le 2
      refine hsq.trans_eq ?_; rw [div_pow, ← pow_mul]; norm_num
  have hSp_j := hSp Shj (fun k => Complex.I * ((Z.zero k).im : ℂ) * c k) α β hαβ hlen4
  have hterm_j : ∀ k ∈ Shj,
      ‖Complex.I * ((Z.zero k).im : ℂ) * c k‖ ^ 2 * Real.log (4 + |(Z.zero k).im|) ≤
      wj * (2 * ((d : ℝ) + 2) * Real.log (4 * (N : ℝ))) * ‖dirPoly S w (Z.zero k).im‖ ^ 2 := by
    intro k hk
    have hle : |(Z.zero k).im| ≤ Rj := (finite_num_window Z Rj).mem_toFinset.mp (mem_filter.mp hk).1
    have hgt : (2 : ℝ) ^ j * H_cut < |(Z.zero k).im| := (mem_filter.mp hk).2
    have hγ_ne : (Z.zero k).im ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith [show (0 : ℝ) < (2 : ℝ) ^ j * H_cut by positivity]
    have hnz : Complex.I * ((Z.zero k).im : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hγ_ne)
    have hck' : ‖Complex.I * ((Z.zero k).im : ℂ) * c k‖ = W Z T k * ‖dirPoly S w (Z.zero k).im‖ := by
      dsimp only [c]; rw [mul_div_cancel₀ _ hnz]
      have hexp1 : ‖Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (δ : ℂ))‖ = 1 := by
        have : Complex.I * ((Z.zero k).im : ℂ) * (δ : ℂ) = (((Z.zero k).im * δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hexp1, mul_one, Complex.norm_real, Real.norm_of_nonneg (W_nonneg Z T k)]
    rw [hck', mul_pow]
    have hlog_k : Real.log (4 + |(Z.zero k).im|) ≤ 2 * ((d : ℝ) + 2) * Real.log (4 * (N : ℝ)) :=
      (Real.log_le_log (by linarith [abs_nonneg (Z.zero k).im]) (by linarith)).trans hlogRj_le
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (hWsq k hk) (sq_nonneg ‖dirPoly S w (Z.zero k).im‖)) hlog_k
      (Real.log_nonneg (by linarith [abs_nonneg (Z.zero k).im])) (mul_nonneg hwj_nn (sq_nonneg _))
    exact h1.trans_eq (by ring)
  have hms_j := high_freq_shell_ms Z hMS hB hCw hSB hcop hw hH20 hH4B j
  have hms_clean : M_S * Rj * Real.log Rj + (S.card : ℝ) * (1 + Real.log (B : ℝ)) ≤
      2 * ((d : ℝ) + 2) * Real.log (4 * (N : ℝ)) * (Rj * (M_S + (S.card : ℝ) / H_cut)) := by
    have h1 : M_S * Rj * Real.log Rj ≤ M_S * Rj * (2 * ((d : ℝ) + 2) * Real.log (4 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hlogRj_le' (by positivity)
    have h2 : (S.card : ℝ) * (1 + Real.log (B : ℝ)) ≤
        (S.card : ℝ) / H_cut * Rj * (2 * ((d : ℝ) + 2) * Real.log (4 * (N : ℝ))) := by
      have hsc : (S.card : ℝ) ≤ (S.card : ℝ) / H_cut * Rj := by
        have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
        have heq : (S.card : ℝ) / H_cut * Rj = (S.card : ℝ) * (2 : ℝ) ^ (j + 1) := by
          dsimp only [Rj]; field_simp [hHpos.ne']
        rw [heq]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) hp
      exact mul_le_mul hsc hlogB_le
        (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B) : (1 : ℝ) ≤ (B : ℝ))]) (by positivity)
    linarith
  have hdecay_R : wj * Rj ≤ 1024 * (1 / 2 : ℝ) ^ d * T := by
    dsimp only [wj]
    split_ifs with hle
    · rw [one_mul]
      have hd_eq : J₀ = j + d := by dsimp only [d]; omega
      have hpow : Rj * (2 : ℝ) ^ d = 2 * ((2 : ℝ) ^ J₀ * H_cut) := by
        dsimp only [Rj]; rw [hd_eq, pow_succ, pow_add]; ring
      have h1 : Rj ≤ 2 * (1 / 2 : ℝ) ^ d * T := by
        have h2 : Rj * (2 : ℝ) ^ d ≤ 2 * T := by linarith only [hpow, hJ0_lo]
        have h3 : (1 / 2 : ℝ) ^ d = ((2 : ℝ) ^ d)⁻¹ := by rw [one_div, inv_pow]
        rw [h3, mul_assoc, mul_comm ((2 : ℝ) ^ d)⁻¹, ← mul_assoc]
        exact (le_mul_inv_iff₀ (by positivity)).mpr (by linarith only [h2])
      linarith only [h1, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d * T by positivity]
    · have hd_eq : j = J₀ + d := by dsimp only [d]; omega
      have hRj_le : Rj ≤ 2 * (2 : ℝ) ^ d * T := by
        have hpow : Rj = (2 : ℝ) ^ d * ((2 : ℝ) ^ (J₀ + 1) * H_cut) := by
          dsimp only [Rj]; rw [hd_eq, show J₀ + d + 1 = d + (J₀ + 1) by omega, pow_add]; ring
        rw [hpow]
        have h1 : (2 : ℝ) ^ (J₀ + 1) * H_cut ≤ 2 * T := by rw [pow_succ]; linarith only [hJ0_lo]
        nlinarith only [h1, show (0 : ℝ) ≤ (2 : ℝ) ^ d by positivity]
      have hstep : 256 / ((2 : ℝ) ^ d) ^ 4 * Rj ≤ 512 / ((2 : ℝ) ^ d) ^ 3 * T := by
        have h1 := mul_le_mul_of_nonneg_left hRj_le (by positivity : 0 ≤ 256 / ((2 : ℝ) ^ d) ^ 4)
        refine h1.trans_eq ?_; field_simp [show (2 : ℝ) ^ d ≠ 0 by positivity]; ring
      have hstep2 : 512 / ((2 : ℝ) ^ d) ^ 3 * T ≤ 1024 * (1 / 2 : ℝ) ^ d * T := by
        have h1 : (2 : ℝ) ^ d ≤ ((2 : ℝ) ^ d) ^ 3 :=
          le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide : 3 ≠ 0)
        have h2 : 1 / ((2 : ℝ) ^ d) ^ 3 ≤ (1 / 2 : ℝ) ^ d := by
          have hpow12 : (1 / 2 : ℝ) ^ d = 1 / (2 : ℝ) ^ d := by rw [one_div, inv_pow, one_div]
          rw [hpow12]
          exact one_div_le_one_div_of_le (by positivity) h1
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 512)) hTpos.le
        have h4 : 512 * (1 / ((2 : ℝ) ^ d) ^ 3) * T = 512 / ((2 : ℝ) ^ d) ^ 3 * T := by ring
        linarith only [h3, h4, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d * T by positivity]
      exact hstep.trans hstep2
  have hlogN_nn : 0 ≤ Real.log (4 * (N : ℝ)) := by linarith only [hlog4N_ge1]
  have hfac_nn : 0 ≤ wj * (2 * ((d : ℝ) + 2) * Real.log (4 * (N : ℝ))) :=
    mul_nonneg hwj_nn (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) (by norm_num))) hlogN_nn)
  have hMSH_nn : 0 ≤ M_S + (S.card : ℝ) / H_cut := add_nonneg hMS_nn (div_nonneg (Nat.cast_nonneg _) hHpos.le)
  have hcomb1 : (∫ v in α..β, ‖∑ k ∈ Shj, (Complex.I * ((Z.zero k).im : ℂ) * c k) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ ^ 2) ≤
      16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((d : ℝ) + 2) ^ 2 *
        ((wj * Rj) * (M_S + (S.card : ℝ) / H_cut)) := by
    calc
      (∫ v in α..β, ‖∑ k ∈ Shj, (Complex.I * ((Z.zero k).im : ℂ) * c k) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ ^ 2)
        ≤ C_sp * ∑ k ∈ Shj, ‖Complex.I * ((Z.zero k).im : ℂ) * c k‖ ^ 2 * Real.log (4 + |(Z.zero k).im|) := hSp_j
      _ ≤ C_sp * (wj * (2 * ((d : ℝ) + 2) * Real.log (4 * (N : ℝ))) * ∑ k ∈ Shj, ‖dirPoly S w (Z.zero k).im‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hCsp.le
            rw [mul_sum]; exact sum_le_sum hterm_j
      _ ≤ C_sp * (wj * (2 * ((d : ℝ) + 2) * Real.log (4 * (N : ℝ))) *
            (4 * C_ms * C_w ^ 2 * (2 * ((d : ℝ) + 2) * Real.log (4 * (N : ℝ)) *
              (Rj * (M_S + (S.card : ℝ) / H_cut))))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hfac_nn) hCsp.le
            exact hms_j.trans (mul_le_mul_of_nonneg_left hms_clean
              (mul_nonneg (mul_nonneg (by norm_num) hCms.le) (sq_nonneg _)))
      _ = 16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((d : ℝ) + 2) ^ 2 *
            ((wj * Rj) * (M_S + (S.card : ℝ) / H_cut)) := by ring
  have hpre_nn : 0 ≤ 16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((d : ℝ) + 2) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsp.le) hCms.le) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  have hcomb2 : (wj * Rj) * (M_S + (S.card : ℝ) / H_cut) ≤
      (1024 * (1 / 2 : ℝ) ^ d * T) * (M_S + (S.card : ℝ) / H_cut) :=
    mul_le_mul_of_nonneg_right hdecay_R hMSH_nn
  have hcomb3 := hcomb1.trans (mul_le_mul_of_nonneg_left hcomb2 hpre_nn)
  have heq : 16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((d : ℝ) + 2) ^ 2 *
      ((1024 * (1 / 2 : ℝ) ^ d * T) * (M_S + (S.card : ℝ) / H_cut)) =
      16384 * (C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((d : ℝ) + 2) ^ 2 *
        (1 / 2 : ℝ) ^ d * (T * (M_S + (S.card : ℝ) / H_cut))) := by ring
  rw [heq] at hcomb3
  have htail_nn : 0 ≤ C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((d : ℝ) + 2) ^ 2 *
      (1 / 2 : ℝ) ^ d * (T * (M_S + (S.card : ℝ) / H_cut)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCsp.le hCms.le) (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)) (pow_nonneg (by norm_num) _)) (mul_nonneg hTpos.le hMSH_nn)
  refine hcomb3.trans ?_
  have hgoal_eq : 2 ^ 16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((d : ℝ) + 2) ^ 2 *
      (1 / 2 : ℝ) ^ d * (T * (M_S + (S.card : ℝ) / H_cut)) =
      65536 * (C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((d : ℝ) + 2) ^ 2 *
        (1 / 2 : ℝ) ^ d * (T * (M_S + (S.card : ℝ) / H_cut))) := by ring
  rw [hgoal_eq]
  linarith only [htail_nn]

/-- Helper: per-shell `L²` bound on `Gj`. -/
private lemma high_freq_shell_G (Z : ZetaZeroEnumeration)
    {C_ms C_sp : ℝ} (hCms : 0 < C_ms) (hCsp : 0 < C_sp)
    (hMS : ∀ (B : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (C_w R : ℝ),
      2 ≤ B → 0 ≤ C_w → (∀ s ∈ S, s ∈ Icc 2 B) →
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂) →
      (∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ)) →
      max 20 (4 * (B : ℝ)) ≤ R →
      Summable (fun k => W Z R k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) ∧
      (∑' k, W Z R k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) ≤
        C_ms * C_w ^ 2 * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * R * Real.log R +
          (S.card : ℝ) * (1 + Real.log (B : ℝ))))
    (hSp : ∀ (K : Finset ℕ) (c : ℕ → ℂ) (α β : ℝ), α ≤ β → β - α ≤ 4 →
      (∫ v in α..β, ‖∑ k ∈ K, c k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ ^ 2) ≤
        C_sp * ∑ j ∈ K, ‖c j‖ ^ 2 * Real.log (4 + |(Z.zero j).im|))
    {N B : ℕ} {S : Finset ℕ} {w : ℕ → ℝ} {C_w T H_cut δ : ℝ}
    (hN : 4 ≤ N) (hB : 2 ≤ B) (hCw : 0 ≤ C_w)
    (hSB : ∀ s ∈ S, s ∈ Icc 2 B)
    (hcop : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂)
    (hw : ∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ))
    (hH20 : 20 ≤ H_cut) (hH4B : 4 * (B : ℝ) ≤ H_cut) (hHT : H_cut ≤ T) (hTN : T ≤ 8 * (N : ℝ)) (j : ℕ) :
    let Shj := (finite_num_window Z ((2 : ℝ) ^ (j + 1) * H_cut)).toFinset.filter (fun k => (2 : ℝ) ^ j * H_cut < |(Z.zero k).im|)
    let c : ℕ → ℂ := fun k =>
      (W Z T k : ℂ) * dirPoly S w (Z.zero k).im *
        Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (δ : ℂ)) / (Complex.I * ((Z.zero k).im : ℂ))
    (∫ v in (Real.log (N : ℝ) - 1)..(Real.log (2 * (N : ℝ)) + 1),
      ‖∑ k ∈ Shj, c k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ ^ 2) ≤
      64 * C_sp * C_ms * C_w ^ 2 * ((j : ℝ) + 2) ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
        ((1 / ((2 : ℝ) ^ j * H_cut)) * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) + (S.card : ℝ) / H_cut)) := by
  intro Shj c
  set M_S := ∑ s ∈ S, (1 : ℝ) / (s : ℝ)
  have hMS_nn : 0 ≤ M_S := sum_nonneg fun _ _ => by positivity
  have hHpos : 0 < H_cut := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN4_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog4N_ge1 : 1 ≤ Real.log (4 * (N : ℝ)) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_three]
  have hlog4N_nn : 0 ≤ Real.log (4 * (N : ℝ)) := by linarith only [hlog4N_ge1]
  have hN4_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog4N_ge1 : 1 ≤ Real.log (4 * (N : ℝ)) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_three]
  set α := Real.log (N : ℝ) - 1
  set β := Real.log (2 * (N : ℝ)) + 1
  have hαβ : α ≤ β := by
    dsimp only [α, β]; linarith [Real.log_le_log hNpos (by linarith : (N : ℝ) ≤ 2 * (N : ℝ))]
  have hlen4 : β - α ≤ 4 := by
    dsimp only [α, β]; rw [Real.log_mul (by norm_num) hNpos.ne']; linarith [Real.log_two_lt_d9]
  set Rj := (2 : ℝ) ^ (j + 1) * H_cut
  have hRj_pos : 0 < Rj := by positivity
  have hlogRj_le : Real.log (4 + Rj) ≤ 2 * ((j : ℝ) + 2) * Real.log (4 * (N : ℝ)) := by
    have h1 : 4 + Rj ≤ (2 : ℝ) ^ (j + 2) * (8 * (N : ℝ)) := by
      have hHle : H_cut ≤ 8 * (N : ℝ) := hHT.trans hTN
      have hp : (2 : ℝ) ^ (j + 2) = 2 * (2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
      have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      dsimp only [Rj]; nlinarith only [hHle, hp, hN4_real, hp1]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    have hlog8 : Real.log (8 * (N : ℝ)) ≤ 2 * Real.log (4 * (N : ℝ)) := by
      have : 8 * (N : ℝ) ≤ (4 * (N : ℝ)) ^ 2 := by nlinarith only [hN4_real]
      have h := Real.log_le_log (by positivity) this
      rwa [Real.log_pow] at h
    have hlog2 : Real.log 2 ≤ Real.log (4 * (N : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith only [hN4_real])
    push_cast at h2; nlinarith only [h2, hlog8, hlog2, Nat.cast_nonneg (α := ℝ) j, hlog4N_ge1]
  have hlogRj_le' : Real.log Rj ≤ 2 * ((j : ℝ) + 2) * Real.log (4 * (N : ℝ)) :=
    (Real.log_le_log hRj_pos (by linarith)).trans hlogRj_le
  have hlogB_le : 1 + Real.log (B : ℝ) ≤ 2 * ((j : ℝ) + 2) * Real.log (4 * (N : ℝ)) := by
    have hB_le : (B : ℝ) ≤ 4 * (N : ℝ) := by linarith only [hH4B, hHT, hTN]
    have h1 : Real.log (B : ℝ) ≤ Real.log (4 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < B)) hB_le
    nlinarith only [h1, Nat.cast_nonneg (α := ℝ) j, hlog4N_ge1]
  have hSp_j := hSp Shj c α β hαβ hlen4
  have hterm_j : ∀ k ∈ Shj, ‖c k‖ ^ 2 * Real.log (4 + |(Z.zero k).im|) ≤
      (1 / ((2 : ℝ) ^ j * H_cut) ^ 2) * (2 * ((j : ℝ) + 2) * Real.log (4 * (N : ℝ))) *
        ‖dirPoly S w (Z.zero k).im‖ ^ 2 := by
    intro k hk
    have hle : |(Z.zero k).im| ≤ Rj := (finite_num_window Z Rj).mem_toFinset.mp (mem_filter.mp hk).1
    have hgt : (2 : ℝ) ^ j * H_cut < |(Z.zero k).im| := (mem_filter.mp hk).2
    have hγ_pos : 0 < |(Z.zero k).im| := lt_trans (by positivity) hgt
    have hck : ‖c k‖ ≤ ‖dirPoly S w (Z.zero k).im‖ / ((2 : ℝ) ^ j * H_cut) := by
      dsimp only [c]
      have hexp1 : ‖Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (δ : ℂ))‖ = 1 := by
        have : Complex.I * ((Z.zero k).im : ℂ) * (δ : ℂ) = (((Z.zero k).im * δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_div, norm_mul, norm_mul, hexp1, mul_one, Complex.norm_real, Real.norm_of_nonneg (W_nonneg Z T k),
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hW1 : W Z T k ≤ 1 := sincSq_le_one _
      calc
        W Z T k * ‖dirPoly S w (Z.zero k).im‖ / |(Z.zero k).im|
          ≤ 1 * ‖dirPoly S w (Z.zero k).im‖ / |(Z.zero k).im| :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW1 (norm_nonneg _)) hγ_pos.le
        _ = ‖dirPoly S w (Z.zero k).im‖ / |(Z.zero k).im| := by rw [one_mul]
        _ ≤ ‖dirPoly S w (Z.zero k).im‖ / ((2 : ℝ) ^ j * H_cut) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hgt.le
    have hck_sq : ‖c k‖ ^ 2 ≤ (1 / ((2 : ℝ) ^ j * H_cut) ^ 2) * ‖dirPoly S w (Z.zero k).im‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hck 2
      rw [div_pow] at h1; exact h1.trans_eq (by ring)
    have hlog_k : Real.log (4 + |(Z.zero k).im|) ≤ 2 * ((j : ℝ) + 2) * Real.log (4 * (N : ℝ)) :=
      (Real.log_le_log (by linarith [abs_nonneg (Z.zero k).im]) (by linarith)).trans hlogRj_le
    have h1 := mul_le_mul hck_sq hlog_k (Real.log_nonneg (by linarith [abs_nonneg (Z.zero k).im])) (by positivity)
    exact h1.trans_eq (by ring)
  have hms_j := high_freq_shell_ms Z hMS hB hCw hSB hcop hw hH20 hH4B j
  have hRj_eq : Rj = 2 * ((2 : ℝ) ^ j * H_cut) := by dsimp only [Rj]; rw [pow_succ]; ring
  have hms_clean : M_S * Rj * Real.log Rj + (S.card : ℝ) * (1 + Real.log (B : ℝ)) ≤
      2 * ((j : ℝ) + 2) * Real.log (4 * (N : ℝ)) * (2 * ((2 : ℝ) ^ j * H_cut) * (M_S + (S.card : ℝ) / H_cut)) := by
    have h1 : M_S * Rj * Real.log Rj ≤ M_S * (2 * ((2 : ℝ) ^ j * H_cut)) * (2 * ((j : ℝ) + 2) * Real.log (4 * (N : ℝ))) := by
      have h1' : M_S * Rj * Real.log Rj ≤ M_S * Rj * (2 * ((j : ℝ) + 2) * Real.log (4 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hlogRj_le' (by positivity)
      calc
        M_S * Rj * Real.log Rj ≤ M_S * Rj * (2 * ((j : ℝ) + 2) * Real.log (4 * (N : ℝ))) := h1'
        _ = M_S * (2 * ((2 : ℝ) ^ j * H_cut)) * (2 * ((j : ℝ) + 2) * Real.log (4 * (N : ℝ))) := by rw [hRj_eq]
    have h2 : (S.card : ℝ) * (1 + Real.log (B : ℝ)) ≤
        (S.card : ℝ) / H_cut * (2 * ((2 : ℝ) ^ j * H_cut)) * (2 * ((j : ℝ) + 2) * Real.log (4 * (N : ℝ))) := by
      have hsc : (S.card : ℝ) ≤ (S.card : ℝ) / H_cut * (2 * ((2 : ℝ) ^ j * H_cut)) := by
        have hp : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ j := by have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); linarith
        have heq : (S.card : ℝ) / H_cut * (2 * ((2 : ℝ) ^ j * H_cut)) = (S.card : ℝ) * (2 * (2 : ℝ) ^ j) := by
          field_simp [hHpos.ne']
        rw [heq]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) hp
      exact mul_le_mul hsc hlogB_le
        (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B) : (1 : ℝ) ≤ (B : ℝ))]) (by positivity)
    linarith only [h1, h2]
  have hpos_d : 0 < (2 : ℝ) ^ j * H_cut := by positivity
  calc
    (∫ v in α..β, ‖∑ k ∈ Shj, c k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ ^ 2)
      ≤ C_sp * ∑ k ∈ Shj, ‖c k‖ ^ 2 * Real.log (4 + |(Z.zero k).im|) := hSp_j
    _ ≤ C_sp * ((1 / ((2 : ℝ) ^ j * H_cut) ^ 2) * (2 * ((j : ℝ) + 2) * Real.log (4 * (N : ℝ))) *
          ∑ k ∈ Shj, ‖dirPoly S w (Z.zero k).im‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hCsp.le
          rw [mul_sum]; exact sum_le_sum hterm_j
    _ ≤ C_sp * ((1 / ((2 : ℝ) ^ j * H_cut) ^ 2) * (2 * ((j : ℝ) + 2) * Real.log (4 * (N : ℝ))) *
          (4 * C_ms * C_w ^ 2 * (2 * ((j : ℝ) + 2) * Real.log (4 * (N : ℝ)) *
            (2 * ((2 : ℝ) ^ j * H_cut) * (M_S + (S.card : ℝ) / H_cut))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hCsp.le
          exact hms_j.trans (mul_le_mul_of_nonneg_left hms_clean (by positivity))
    _ = 32 * C_sp * C_ms * C_w ^ 2 * ((j : ℝ) + 2) ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
          ((1 / ((2 : ℝ) ^ j * H_cut)) * (M_S + (S.card : ℝ) / H_cut)) := by
          field_simp [hpos_d.ne']; ring
    _ ≤ _ := by
          have hnn : 0 ≤ C_sp * C_ms * C_w ^ 2 * ((j : ℝ) + 2) ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
              ((1 / ((2 : ℝ) ^ j * H_cut)) * (M_S + (S.card : ℝ) / H_cut)) := by positivity
          linarith only [hnn]

/-- Finite dyadic-shell `L²` bound for high-frequency endpoint evaluation `G(log y)` (`y ∈ Icc N (2*N)`). -/
private lemma high_freq_endpoint_l2 (Z : ZetaZeroEnumeration) (_hRH : RiemannHypothesis)
    {C_ms C_sp : ℝ} (hCms : 0 < C_ms) (hCsp : 0 < C_sp)
    (hMS : ∀ (B : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (C_w R : ℝ),
      2 ≤ B → 0 ≤ C_w → (∀ s ∈ S, s ∈ Icc 2 B) →
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂) →
      (∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ)) →
      max 20 (4 * (B : ℝ)) ≤ R →
      Summable (fun k => W Z R k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) ∧
      (∑' k, W Z R k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) ≤
        C_ms * C_w ^ 2 * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * R * Real.log R +
          (S.card : ℝ) * (1 + Real.log (B : ℝ))))
    (hSp : ∀ (K : Finset ℕ) (c : ℕ → ℂ) (α β : ℝ),
      α ≤ β → β - α ≤ 4 →
      (∫ v in α..β, ‖∑ k ∈ K, c k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ ^ 2) ≤
        C_sp * ∑ j ∈ K, ‖c j‖ ^ 2 * Real.log (4 + |(Z.zero j).im|))
    {N B : ℕ} {S : Finset ℕ} {w : ℕ → ℝ} {C_w T H_cut δ : ℝ}
    (hN : 4 ≤ N) (hB : 2 ≤ B) (hCw : 0 ≤ C_w)
    (hSB : ∀ s ∈ S, s ∈ Icc 2 B) (hcop : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂)
    (hw : ∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ))
    (hH20 : 20 ≤ H_cut) (hH4B : 4 * (B : ℝ) ≤ H_cut) (hHT : H_cut ≤ T) (hTN : T ≤ 8 * (N : ℝ))
    (J : ℕ) :
    let K_hi : Finset ℕ :=
      (finite_num_window Z ((2 : ℝ) ^ J * H_cut)).toFinset.filter (fun k => H_cut < |(Z.zero k).im|)
    let c : ℕ → ℂ := fun k =>
      (W Z T k : ℂ) * dirPoly S w (Z.zero k).im *
        Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (δ : ℂ)) / (Complex.I * ((Z.zero k).im : ℂ))
    (∑ y ∈ Icc N (2 * N), ‖∑ k ∈ K_hi, c k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log (y : ℝ) : ℂ))‖ ^ 2) ≤
      (2 ^ 30 * C_sp * C_ms) * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
        ((N : ℝ) / H_cut * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) + (S.card : ℝ) / H_cut) +
         (T / (N : ℝ)) * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) + (S.card : ℝ) / H_cut)) := by
  intro K_hi c
  set M_S := ∑ s ∈ S, (1 : ℝ) / (s : ℝ)
  have hMS_nn : 0 ≤ M_S := sum_nonneg fun _ _ => by positivity
  have hHpos : 0 < H_cut := by linarith
  have hTpos : 0 < T := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN4_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog4N_ge1 : 1 ≤ Real.log (4 * (N : ℝ)) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_three]
  have hlog4N_nn : 0 ≤ Real.log (4 * (N : ℝ)) := by linarith only [hlog4N_ge1]
  have hN4_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog4N_ge1 : 1 ≤ Real.log (4 * (N : ℝ)) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_three]
  -- Partition `K_hi` into dyadic shells `Sh j := {k | 2^j * H_cut < |γ_k| ≤ 2^(j+1) * H_cut}` for `j < J`
  let Sh : ℕ → Finset ℕ := fun j =>
    (finite_num_window Z ((2 : ℝ) ^ (j + 1) * H_cut)).toFinset.filter (fun k => (2 : ℝ) ^ j * H_cut < |(Z.zero k).im|)
  have hK_eq : K_hi = (range J).biUnion Sh := by
    ext k
    simp only [K_hi, Sh, mem_filter, mem_biUnion, mem_range, (finite_num_window Z _).mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hle, hgt⟩
      -- Find unique `j < J` with `2^j * H_cut < |γ_k| ≤ 2^(j+1) * H_cut`
      let Aset := (range J).filter (fun j => (2 : ℝ) ^ j * H_cut < |(Z.zero k).im|)
      have h0_mem : 0 ∈ Aset := by
        have hJpos : 0 < J := by
          by_contra h0; have hJ0 : J = 0 := by omega
          subst hJ0; simp at hle; linarith
        exact mem_filter.mpr ⟨mem_range.mpr hJpos, by simpa using hgt⟩
      let j := Aset.max' ⟨0, h0_mem⟩
      have hj_mem := max'_mem Aset ⟨0, h0_mem⟩
      have hj_lt : j < J := mem_range.mp (mem_filter.mp hj_mem).1
      have hj_gt : (2 : ℝ) ^ j * H_cut < |(Z.zero k).im| := (mem_filter.mp hj_mem).2
      refine ⟨j, hj_lt, ?_, hj_gt⟩
      by_contra hbig; rw [not_le] at hbig
      by_cases hj1 : j + 1 < J
      · have : j + 1 ∈ Aset := mem_filter.mpr ⟨mem_range.mpr hj1, hbig⟩
        have := le_max' Aset (j + 1) this; omega
      · have heq : j + 1 = J := by omega
        rw [heq] at hbig; linarith
    · rintro ⟨j, hj, hle, hgt⟩
      have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hp2 : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ J := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j + 1 ≤ J)
      exact ⟨hle.trans (mul_le_mul_of_nonneg_right hp2 hHpos.le),
        (le_mul_of_one_le_left hHpos.le hp1).trans_lt hgt⟩
  have hSh_disj : Set.PairwiseDisjoint (range J : Set ℕ) Sh := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, disjoint_left]; intro k h1 h2
    simp only [Sh, mem_filter, (finite_num_window Z _).mem_toFinset, Set.mem_ofPred_eq] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : (2 : ℝ) ^ (j₁ + 1) ≤ (2 : ℝ) ^ j₂ := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j₁ + 1 ≤ j₂)
      have := mul_le_mul_of_nonneg_right hp hHpos.le; linarith
    · have hp : (2 : ℝ) ^ (j₂ + 1) ≤ (2 : ℝ) ^ j₁ := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j₂ + 1 ≤ j₁)
      have := mul_le_mul_of_nonneg_right hp hHpos.le; linarith
  -- Define each shell's trig polynomial `G_j` and derivative `G_j'`
  let Gj : ℕ → ℝ → ℂ := fun j v =>
    ∑ k ∈ Sh j, c k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))
  let Gj' : ℕ → ℝ → ℂ := fun j v =>
    ∑ k ∈ Sh j, (Complex.I * ((Z.zero k).im : ℂ) * c k) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))
  have hGj_cont : ∀ j, Continuous (Gj j) := fun j => continuous_finsetSum _ fun _ _ => by fun_prop
  have hGj'_cont : ∀ j, Continuous (Gj' j) := fun j => continuous_finsetSum _ fun _ => by fun_prop
  have hGj_deriv : ∀ j t, HasDerivAt (Gj j) (Gj' j t) t := by
    intro j t; dsimp only [Gj, Gj']
    have hterm : ∀ k ∈ Sh j, HasDerivAt
        (fun v : ℝ => c k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ)))
        ((Complex.I * ((Z.zero k).im : ℂ) * c k) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (t : ℂ))) t := by
      intro k _
      have h1 : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 t := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
      have h2 := ((h1.const_mul (Complex.I * ((Z.zero k).im : ℂ))).cexp).const_mul (c k)
      convert h2 using 1; ring
    convert HasDerivAt.sum hterm using 1
    ext v; simp only [Finset.sum_apply]
  -- Per-shell `L²` bounds on `[log N - 1, log(2N) + 1]`
  set α := Real.log (N : ℝ) - 1
  set β := Real.log (2 * (N : ℝ)) + 1
  have hαβ : α ≤ β := by
    dsimp only [α, β]; linarith [Real.log_le_log hNpos (by linarith : (N : ℝ) ≤ 2 * (N : ℝ))]
  have hlen4 : β - α ≤ 4 := by
    dsimp only [α, β]
    rw [Real.log_mul (by norm_num) hNpos.ne']
    linarith [Real.log_two_lt_d9]
  -- Helper: bound `∑ k ∈ Sh j, ‖dirPoly S w γ_k‖^2` using `high_freq_shell_ms`
  have hShell_ms : ∀ j : ℕ,
      (∑ k ∈ Sh j, ‖dirPoly S w (Z.zero k).im‖ ^ 2) ≤
        4 * C_ms * C_w ^ 2 * (M_S * ((2 : ℝ) ^ (j + 1) * H_cut) * Real.log ((2 : ℝ) ^ (j + 1) * H_cut) +
          (S.card : ℝ) * (1 + Real.log (B : ℝ))) :=
    fun j => high_freq_shell_ms Z hMS hB hCw hSB hcop hw hH20 hH4B j
  -- Per-shell `L²` bound on `Gj` and `Gj'`
  have hShell_G : ∀ j : ℕ,
      (∫ v in α..β, ‖Gj j v‖ ^ 2) ≤
        64 * C_sp * C_ms * C_w ^ 2 * ((j : ℝ) + 2) ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
          ((1 / ((2 : ℝ) ^ j * H_cut)) * (M_S + (S.card : ℝ) / H_cut)) :=
    fun j => high_freq_shell_G Z hCms hCsp hMS hSp hN hB hCw hSB hcop hw hH20 hH4B hHT hTN j
  -- Per-shell `L²` bound on `Gj'` (with `min(1, 16*(T/(2^j * H_cut))^2)^2` weight decay!)
  obtain ⟨J₀, hJ0_lo, hJ0_hi⟩ : ∃ J₀ : ℕ, (2 : ℝ) ^ J₀ * H_cut ≤ T ∧ T < (2 : ℝ) ^ (J₀ + 1) * H_cut := by
    have hge1 : 1 ≤ T / H_cut := (one_le_div hHpos).mpr hHT
    obtain ⟨J₀, h1, h2⟩ := exists_nat_pow_near hge1 (by norm_num : (1 : ℝ) < 2)
    refine ⟨J₀, (le_div_iff₀ hHpos).mp h1, (div_lt_iff₀ hHpos).mp h2⟩
  have hShell_G' : ∀ j : ℕ,
      (∫ v in α..β, ‖Gj' j v‖ ^ 2) ≤
        2 ^ 16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
          ((Int.natAbs ((j : ℤ) - (J₀ : ℤ)) : ℝ) + 2) ^ 2 *
          (1 / 2 : ℝ) ^ (Int.natAbs ((j : ℤ) - (J₀ : ℤ))) *
          (T * (M_S + (S.card : ℝ) / H_cut)) :=
    fun j => high_freq_shell_G' Z hCms hCsp hMS hSp hN hB hCw hSB hcop hw hH20 hH4B hHT hTN hJ0_lo hJ0_hi j
  -- Now combine shells via Gallagher!
  -- Wait: apply triangle inequality + `dyadic_cs_decay` on the `G` part and `dyadic_cs_peak` on `G'`?
  -- Even simpler: apply `gallagher_discrete_l2` to `G_sum := ∑ j ∈ range J, Gj j`? NO — apply Cauchy-Schwarz
  -- BEFORE `gallagher_discrete_l2`? Wait: if we apply `gallagher_discrete_l2` to `G_sum = ∑_j Gj`:
  -- 1. `∫ ‖∑_j Gj‖^2`: by `dyadic_cs_decay` pointwise in `v`, `‖∑_j Gj v‖^2 ≤ 4 * ∑_j (4/3)^j * ‖Gj v‖^2`!
  -- 2. `∫ ‖∑_j Gj'‖^2`: by `dyadic_cs_peak` pointwise in `v`, `‖∑_j Gj' v‖^2 ≤ 8 * ∑_j (4/3)^|j-J₀| * ‖Gj' v‖^2`!
  -- OH!! THAT'S 10X CLEANER!! Apply `gallagher_discrete_l2` ONCE to `G_tot = ∑ j ∈ range J, Gj j`!!
  let G_tot : ℝ → ℂ := fun v => ∑ j ∈ range J, Gj j v
  let G_tot' : ℝ → ℂ := fun v => ∑ j ∈ range J, Gj' j v
  have hG_tot_eq : ∀ v : ℝ, ∑ k ∈ K_hi, c k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ)) = G_tot v := by
    intro v; rw [hK_eq, sum_biUnion hSh_disj]
  simp_rw [hG_tot_eq]
  have hG_tot_cont : Continuous G_tot := continuous_finsetSum _ fun j _ => hGj_cont j
  have hG_tot'_cont : Continuous G_tot' := continuous_finsetSum _ fun j _ => hGj'_cont j
  have hG_tot_deriv : ∀ t, HasDerivAt G_tot (G_tot' t) t := fun t => by
    convert HasDerivAt.sum (fun j (_ : j ∈ range J) => hGj_deriv j t) using 1
    ext v; simp only [G_tot, Finset.sum_apply]
  have hgal := gallagher_discrete_l2 hN hG_tot_cont hG_tot'_cont hG_tot_deriv
  -- Bound `∫ ‖G_tot‖^2` via `dyadic_cs_decay`
  have hInt1 : (∫ v in α..β, ‖G_tot v‖ ^ 2) ≤
      (4 * 64 * 288) * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
        ((1 / H_cut) * (M_S + (S.card : ℝ) / H_cut)) := by
    have hpt : ∀ v ∈ Set.Icc α β, ‖G_tot v‖ ^ 2 ≤ 4 * ∑ j ∈ range J, (4 / 3 : ℝ) ^ j * ‖Gj j v‖ ^ 2 := by
      intro v _
      have h1 : ‖G_tot v‖ ≤ ∑ j ∈ range J, ‖Gj j v‖ := norm_sum_le (range J) _
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (dyadic_cs_decay J fun j => ‖Gj j v‖)
    have hInt_lhs : IntervalIntegrable (fun v : ℝ => ‖G_tot v‖ ^ 2) volume α β :=
      (hG_tot_cont.norm.pow 2).intervalIntegrable α β
    have hInt_rhs : IntervalIntegrable (fun v : ℝ => 4 * ∑ j ∈ range J, (4 / 3 : ℝ) ^ j * ‖Gj j v‖ ^ 2) volume α β :=
      (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul ((hGj_cont j).norm.pow 2))).intervalIntegrable α β
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hαβ hInt_lhs hInt_rhs hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun j _ =>
        ((by fun_prop : Continuous fun v : ℝ => (4 / 3 : ℝ) ^ j * ‖Gj j v‖ ^ 2).intervalIntegrable α β)] at hmono
    refine hmono.trans ?_
    have hsum_j : (∑ j ∈ range J, ∫ v in α..β, (4 / 3 : ℝ) ^ j * ‖Gj j v‖ ^ 2) ≤
        64 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((1 / H_cut) * (M_S + (S.card : ℝ) / H_cut)) *
          ∑ j ∈ range J, ((j : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ j := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (hShell_G j) (by positivity)).trans_eq ?_
      have hpow : (4 / 3 : ℝ) ^ j * (1 / ((2 : ℝ) ^ j * H_cut)) = (2 / 3 : ℝ) ^ j * (1 / H_cut) := by
        have h1 : (1 : ℝ) / ((2 : ℝ) ^ j * H_cut) = (1 / 2 : ℝ) ^ j * (1 / H_cut) := by
          rw [div_pow, one_pow, one_div_mul_one_div]
        rw [h1, ← mul_assoc, ← mul_pow]; norm_num
      calc
        (4 / 3 : ℝ) ^ j * (64 * C_sp * C_ms * C_w ^ 2 * ((j : ℝ) + 2) ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
            (1 / ((2 : ℝ) ^ j * H_cut) * (M_S + (S.card : ℝ) / H_cut)))
          = 64 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((j : ℝ) + 2) ^ 2 *
              ((4 / 3 : ℝ) ^ j * (1 / ((2 : ℝ) ^ j * H_cut))) * (M_S + (S.card : ℝ) / H_cut) := by ring
        _ = 64 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((j : ℝ) + 2) ^ 2 *
              ((2 / 3 : ℝ) ^ j * (1 / H_cut)) * (M_S + (S.card : ℝ) / H_cut) := by rw [hpow]
        _ = _ := by ring
    calc
      4 * ∑ j ∈ range J, ∫ v in α..β, (4 / 3 : ℝ) ^ j * ‖Gj j v‖ ^ 2
        ≤ 4 * (64 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((1 / H_cut) * (M_S + (S.card : ℝ) / H_cut)) *
            288) := mul_le_mul_of_nonneg_left (hsum_j.trans (mul_le_mul_of_nonneg_left (sum_sq_mul_two_thirds_le J) (by positivity))) (by norm_num)
      _ = _ := by ring
  -- Bound `∫ ‖G_tot'‖^2` via `dyadic_cs_peak` around `J₀`
  have hInt2 : (∫ v in α..β, ‖G_tot' v‖ ^ 2) ≤
      (8 * 2 ^ 16 * 576) * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
        (T * (M_S + (S.card : ℝ) / H_cut)) := by
    let d : ℕ → ℕ := fun j => Int.natAbs ((j : ℤ) - (J₀ : ℤ))
    have hpt : ∀ v ∈ Set.Icc α β, ‖G_tot' v‖ ^ 2 ≤ 8 * ∑ j ∈ range J, (4 / 3 : ℝ) ^ (d j) * ‖Gj' j v‖ ^ 2 := by
      intro v _
      have h1 : ‖G_tot' v‖ ≤ ∑ j ∈ range J, ‖Gj' j v‖ := norm_sum_le (range J) _
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (dyadic_cs_peak J J₀ fun j => ‖Gj' j v‖)
    have hInt_lhs : IntervalIntegrable (fun v : ℝ => ‖G_tot' v‖ ^ 2) volume α β :=
      (hG_tot'_cont.norm.pow 2).intervalIntegrable α β
    have hInt_rhs : IntervalIntegrable (fun v : ℝ => 8 * ∑ j ∈ range J, (4 / 3 : ℝ) ^ (d j) * ‖Gj' j v‖ ^ 2) volume α β :=
      (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul ((hGj'_cont j).norm.pow 2))).intervalIntegrable α β
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hαβ hInt_lhs hInt_rhs hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun j _ =>
        ((by fun_prop : Continuous fun v : ℝ => (4 / 3 : ℝ) ^ (d j) * ‖Gj' j v‖ ^ 2).intervalIntegrable α β)] at hmono
    refine hmono.trans ?_
    have hsum_d : (∑ j ∈ range J, ((d j : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ (d j)) ≤ 576 := by
      rw [← sum_filter_add_sum_filter_not (range J) (fun j => j ≤ J₀)]
      have hleft : (∑ j ∈ (range J).filter (fun j => j ≤ J₀), ((d j : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ (d j)) ≤ 288 := by
        have hinj : (∑ j ∈ (range J).filter (fun j => j ≤ J₀), ((d j : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ (d j)) =
            ∑ k ∈ ((range J).filter (fun j => j ≤ J₀)).image d, ((k : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ k := by
          rw [sum_image]; intro x hx y hy heq
          have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
          dsimp only [d] at heq; omega
        rw [hinj]
        have hsub : ((range J).filter (fun j => j ≤ J₀)).image d ⊆ range (J₀ + 1) := by
          intro k hk; rcases mem_image.mp hk with ⟨j, hj, rfl⟩
          have hj' := (mem_filter.mp hj).2; simp only [mem_range, d]; omega
        exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (sum_sq_mul_two_thirds_le (J₀ + 1))
      have hright : (∑ j ∈ (range J).filter (fun j => ¬ j ≤ J₀), ((d j : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ (d j)) ≤ 288 := by
        have hinj : (∑ j ∈ (range J).filter (fun j => ¬ j ≤ J₀), ((d j : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ (d j)) =
            ∑ k ∈ ((range J).filter (fun j => ¬ j ≤ J₀)).image d, ((k : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ k := by
          rw [sum_image]; intro x hx y hy heq
          have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
          dsimp only [d] at heq; omega
        rw [hinj]
        have hsub : ((range J).filter (fun j => ¬ j ≤ J₀)).image d ⊆ range (J + 1) := by
          intro k hk; rcases mem_image.mp hk with ⟨j, hj, rfl⟩
          have hj1 := mem_range.mp (mem_filter.mp hj).1; have hj2 := (mem_filter.mp hj).2
          simp only [mem_range, d]; omega
        exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (sum_sq_mul_two_thirds_le (J + 1))
      linarith
    have hsum_j : (∑ j ∈ range J, ∫ v in α..β, (4 / 3 : ℝ) ^ (d j) * ‖Gj' j v‖ ^ 2) ≤
        2 ^ 16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * (T * (M_S + (S.card : ℝ) / H_cut)) *
          ∑ j ∈ range J, ((d j : ℝ) + 2) ^ 2 * (2 / 3 : ℝ) ^ (d j) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (hShell_G' j) (by positivity)).trans_eq ?_
      have hpow : (4 / 3 : ℝ) ^ (d j) * (1 / 2 : ℝ) ^ (d j) = (2 / 3 : ℝ) ^ (d j) := by
        rw [← mul_pow]; norm_num
      calc
        (4 / 3 : ℝ) ^ (d j) * (2 ^ 16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
            ((d j : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ (d j) * (T * (M_S + (S.card : ℝ) / H_cut)))
          = 2 ^ 16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((d j : ℝ) + 2) ^ 2 *
              ((4 / 3 : ℝ) ^ (d j) * (1 / 2 : ℝ) ^ (d j)) * (T * (M_S + (S.card : ℝ) / H_cut)) := by ring
        _ = 2 ^ 16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((d j : ℝ) + 2) ^ 2 *
              (2 / 3 : ℝ) ^ (d j) * (T * (M_S + (S.card : ℝ) / H_cut)) := by rw [hpow]
        _ = _ := by ring
    calc
      8 * ∑ j ∈ range J, ∫ v in α..β, (4 / 3 : ℝ) ^ (d j) * ‖Gj' j v‖ ^ 2
        ≤ 8 * (2 ^ 16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * (T * (M_S + (S.card : ℝ) / H_cut)) * 576) :=
            mul_le_mul_of_nonneg_left (hsum_j.trans (mul_le_mul_of_nonneg_left hsum_d (by positivity))) (by norm_num)
      _ = _ := by ring
  -- Combine `16 * N * hInt1 + (2 / N) * hInt2`
  have hcomb := hgal.trans (add_le_add (mul_le_mul_of_nonneg_left hInt1 (by positivity))
    (mul_le_mul_of_nonneg_left hInt2 (by positivity)))
  refine hcomb.trans ?_
  have h1 : 16 * (N : ℝ) * ((4 * 64 * 288) * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
      (1 / H_cut * (M_S + (S.card : ℝ) / H_cut))) =
      1179648 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
      ((N : ℝ) / H_cut * (M_S + (S.card : ℝ) / H_cut)) := by ring
  have h2 : 2 / (N : ℝ) * ((8 * 2 ^ 16 * 576) * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
      (T * (M_S + (S.card : ℝ) / H_cut))) =
      603979776 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
      (T / (N : ℝ) * (M_S + (S.card : ℝ) / H_cut)) := by ring
  have hnn1 : 0 ≤ C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
      ((N : ℝ) / H_cut * (M_S + (S.card : ℝ) / H_cut)) := by positivity
  have hnn2 : 0 ≤ C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
      (T / (N : ℝ) * (M_S + (S.card : ℝ) / H_cut)) := by positivity
  rw [h1, h2]
  linarith only [hnn1, hnn2]

/-- **Unified `L²`-in-`x` Spectral Window Theorem**:
Bounds the `L²` sum over `x ∈ Icc h N` of the weighted explicit-formula zero contribution
`∑ s ∈ S, w s * ∫_{(α_x - log s)..(β_x - log s)} spectrum Z T u du`
for ANY coprime set `S ⊆ Icc 2 B` with `0 ≤ w s ≤ C_w / √s`. -/
theorem spectral_window_l2 (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ C_spec : ℝ, 0 < C_spec ∧
    ∀ (N h B : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (C_w T ε : ℝ),
      4 ≤ N → 1 ≤ h → h ≤ N → 2 ≤ B → 0 ≤ C_w →
      (∀ s ∈ S, s ∈ Icc 2 B) →
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂) →
      (∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ)) →
      let H_cut := max ((N : ℝ) / (h : ℝ)) (4 * (B : ℝ))
      20 ≤ H_cut → H_cut ≤ T → T ≤ 8 * (N : ℝ) →
      |ε| ≤ (h : ℝ) / (4 * (N : ℝ)) → |ε| ≤ 1 / 2 →
      (∀ x ∈ Icc h N, Real.log ((N + x - h : ℕ) : ℝ) + ε ≤ Real.log ((N + x : ℕ) : ℝ) - ε) →
      (∑ x ∈ Icc h N,
        (∑ s ∈ S, w s * (∫ u in (Real.log ((N + x - h : ℕ) : ℝ) + ε - Real.log (s : ℝ))..
            (Real.log ((N + x : ℕ) : ℝ) - ε - Real.log (s : ℝ)), spectrum Z T u)) ^ 2) ≤
      C_spec * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
        ((h : ℝ) ^ 2 / (N : ℝ) * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * H_cut + (S.card : ℝ)) +
         (N : ℝ) / H_cut * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) + (S.card : ℝ) / H_cut) +
         (T / (N : ℝ)) * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) + (S.card : ℝ) / H_cut)) := by
  obtain ⟨C_ms, hCms, hMS⟩ := coprime_dirichlet_mean_square Z hRH
  obtain ⟨C_sp, hCsp, hSp⟩ := spline_majorant_l2 Z hRH
  obtain ⟨C_W, _, hWbd⟩ := weight_bound Z hRH
  refine ⟨2 ^ 35 * C_sp * C_ms, by positivity, ?_⟩
  intro N h B S w C_w T ε hN hh1 hhN hB hCw hSB hcop hw H_cut hH20 hHT hTN hεh hεhalf hαβ_all
  have hHpos : 0 < H_cut := by linarith
  have hT20 : 20 ≤ T := hH20.trans hHT
  have hTpos : 0 < T := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN4_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog4N_ge1 : 1 ≤ Real.log (4 * (N : ℝ)) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_three]
  have hlog4N_nn : 0 ≤ Real.log (4 * (N : ℝ)) := by linarith only [hlog4N_ge1]
  have hH4B : 4 * (B : ℝ) ≤ H_cut := le_max_right _ _
  obtain ⟨hW, _⟩ := hWbd T hT20
  set M_S := ∑ s ∈ S, (1 : ℝ) / (s : ℝ)
  have hMS_nn : 0 ≤ M_S := sum_nonneg fun _ _ => by positivity
  -- Step 1: Rewrite `SpecSum x` as `∑' k, W Z T k * ((∫ v in α_x..β_x, exp(i γ_k v)) * dirPoly S w γ_k).re`
  let αx : ℕ → ℝ := fun x => Real.log ((N + x - h : ℕ) : ℝ) + ε
  let βx : ℕ → ℝ := fun x => Real.log ((N + x : ℕ) : ℝ) - ε
  let term : ℕ → ℕ → ℝ := fun x k =>
    W Z T k * ((∫ v in αx x..βx x, Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))) *
      dirPoly S w (Z.zero k).im).re
  have hterm_sum : ∀ x ∈ Icc h N, Summable (term x) := by
    intro x hx
    have hαβ := hαβ_all x hx
    let M := (βx x - αx x) * ∑ s ∈ S, |w s|
    refine Summable.of_norm_bounded (hW.mul_right M) fun k => ?_
    rw [Real.norm_eq_abs]; dsimp only [term]
    rw [abs_mul, abs_of_nonneg (W_nonneg Z T k)]
    refine mul_le_mul_of_nonneg_left ?_ (W_nonneg Z T k)
    have h1 : |((∫ v in αx x..βx x, Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))) *
        dirPoly S w (Z.zero k).im).re| ≤
        ‖∫ v in αx x..βx x, Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ *
          ‖dirPoly S w (Z.zero k).im‖ :=
      (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)
    have hint : ‖∫ v in αx x..βx x, Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ ≤ βx x - αx x := by
      have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hαβ
        (f := fun v : ℝ => Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ)))
      have heq : (∫ v in αx x..βx x, ‖Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖) = βx x - αx x := by
        have h1 : ∀ v : ℝ, ‖Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))‖ = 1 := fun v => by
          have : Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ) = (((Z.zero k).im * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        simp_rw [h1]; rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      linarith
    exact h1.trans (mul_le_mul hint (norm_dirPoly_le S w _) (norm_nonneg _) (sub_nonneg.mpr hαβ))
  have hrew_x : ∀ x ∈ Icc h N,
      (∑ s ∈ S, w s * (∫ u in (αx x - Real.log (s : ℝ))..(βx x - Real.log (s : ℝ)), spectrum Z T u)) =
      ∑' k, term x k := by
    intro x hx
    have hαβ := hαβ_all x hx
    have hper_s : ∀ s ∈ S,
        w s * (∫ u in (αx x - Real.log (s : ℝ))..(βx x - Real.log (s : ℝ)), spectrum Z T u) =
        ∑' k, W Z T k * (w s * ∫ v in αx x..βx x, Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ)))) := by
      intro s _
      rw [integral_spectrum_eq_tsum Z hW (by linarith), ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hsh := intervalIntegral.integral_comp_sub_right (a := αx x) (b := βx x) (d := Real.log (s : ℝ))
        (fun u => Real.cos ((Z.zero k).im * u))
      rw [← hsh]; ring
    rw [sum_congr rfl hper_s]
    have hsum_s : ∀ s ∈ S, Summable (fun k => W Z T k * (w s * ∫ v in αx x..βx x, Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ))))) := by
      intro s _
      refine Summable.of_norm_bounded (hW.mul_right (|w s| * (βx x - αx x))) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W_nonneg Z T k), abs_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (W_nonneg Z T k)
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hαβ
        (f := fun v => Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ))))
      have h2 : (∫ v in αx x..βx x, |Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ)))|) ≤ βx x - αx x := by
        have hle : (∫ v in αx x..βx x, |Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ)))|) ≤
            ∫ _ in αx x..βx x, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (μ := volume) hαβ
            ((by fun_prop : Continuous fun v : ℝ => |Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ)))|).intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun _ _ => Real.abs_cos_le_one _
        rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
      exact h1.trans h2
    rw [← Summable.tsum_finsetSum hsum_s]
    refine tsum_congr fun k => ?_
    rw [← mul_sum]; dsimp only [term]; congr 1
    unfold dirPoly; rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun s _ => ?_
    have hmul_int : (∫ v in αx x..βx x, Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))) *
        ((w s : ℂ) * Complex.exp (-Complex.I * ((Z.zero k).im : ℂ) * (Real.log (s : ℝ) : ℂ))) =
        ∫ v in αx x..βx x, ((w s : ℂ) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * ((v - Real.log (s : ℝ) : ℝ) : ℂ))) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hmul_int]
    have hint_c : IntervalIntegrable
        (fun v : ℝ => (w s : ℂ) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * ((v - Real.log (s : ℝ) : ℝ) : ℂ)))
        volume (αx x) (βx x) :=
      ((by fun_prop : Continuous fun v : ℝ =>
        (w s : ℂ) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * ((v - Real.log (s : ℝ) : ℝ) : ℂ)))).intervalIntegrable _ _
    have hre_int := Complex.reCLM.intervalIntegral_comp_comm hint_c
    change w s * ∫ v in αx x..βx x, Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ))) =
      Complex.reCLM (∫ v in αx x..βx x, (w s : ℂ) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * ((v - Real.log (s : ℝ) : ℝ) : ℂ)))
    rw [← hre_int, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    change w s * Real.cos ((Z.zero k).im * (v - Real.log (s : ℝ))) =
      ((w s : ℂ) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * ((v - Real.log (s : ℝ) : ℝ) : ℂ))).re
    have hexp : Complex.I * ((Z.zero k).im : ℂ) * ((v - Real.log (s : ℝ) : ℝ) : ℂ) =
        (((Z.zero k).im * (v - Real.log (s : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [sum_congr rfl fun x hx => congrArg (· ^ 2) (hrew_x x hx)]
  -- Step 2: Split `term x k` into low frequencies `|γ_k| ≤ H_cut` and high frequencies `|γ_k| > H_cut`
  let K_lo : Finset ℕ := (finite_num_window Z H_cut).toFinset
  have hsplit_tsum : ∀ x ∈ Icc h N,
      (∑' k, term x k) = (∑ k ∈ K_lo, term x k) + ∑' k, if H_cut < |(Z.zero k).im| then term x k else 0 := by
    intro x hx
    have hsum1 : Summable (fun k => if |(Z.zero k).im| ≤ H_cut then term x k else 0) :=
      summable_of_ne_finset_zero (s := K_lo) fun k hk =>
        ite_eq_right fun h => hk ((finite_num_window Z H_cut).mem_toFinset.mpr h)
    have hsum2 : Summable (fun k => if H_cut < |(Z.zero k).im| then term x k else 0) :=
      Summable.of_norm_bounded (hterm_sum x hx).norm fun k => by split_ifs <;> simp
    have hpt : ∀ k, term x k = (if |(Z.zero k).im| ≤ H_cut then term x k else 0) +
        (if H_cut < |(Z.zero k).im| then term x k else 0) := fun k => by
      by_cases hle : |(Z.zero k).im| ≤ H_cut
      · simp [hle, not_lt.mpr hle]
      · simp [hle, lt_of_not_ge hle]
    have hsum_eq : (∑' k, term x k) = ∑' k, ((if |(Z.zero k).im| ≤ H_cut then term x k else 0) +
        (if H_cut < |(Z.zero k).im| then term x k else 0)) := tsum_congr hpt
    rw [hsum_eq, Summable.tsum_add hsum1 hsum2]
    congr 1
    rw [tsum_eq_sum (f := fun k => if |(Z.zero k).im| ≤ H_cut then term x k else 0) (s := K_lo)
      fun k hk => ite_eq_right fun h => hk ((finite_num_window Z H_cut).mem_toFinset.mpr h)]
    refine sum_congr rfl fun k hk => ite_eq_left ((finite_num_window Z H_cut).mem_toFinset.mp hk)
  have hsq_split : (∑ x ∈ Icc h N, (∑' k, term x k) ^ 2) ≤
      2 * (∑ x ∈ Icc h N, (∑ k ∈ K_lo, term x k) ^ 2) +
      2 * (∑ x ∈ Icc h N, (∑' k, if H_cut < |(Z.zero k).im| then term x k else 0) ^ 2) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [hsplit_tsum x hx]
    nlinarith only [sq_nonneg ((∑ k ∈ K_lo, term x k) - ∑' k, if H_cut < |(Z.zero k).im| then term x k else 0)]
  -- Step 3: Bound Low-Frequency Part
  set α₀ := Real.log (N : ℝ) - 1
  set β₀ := Real.log (2 * (N : ℝ)) + 1
  have hα₀β₀ : α₀ ≤ β₀ := by
    dsimp only [α₀, β₀]; linarith [Real.log_le_log hNpos (by linarith : (N : ℝ) ≤ 2 * (N : ℝ))]
  have hlen4 : β₀ - α₀ ≤ 4 := by
    dsimp only [α₀, β₀]; rw [Real.log_mul (by norm_num) hNpos.ne']; linarith [Real.log_two_lt_d9]
  have hlow_bound : (∑ x ∈ Icc h N, (∑ k ∈ K_lo, term x k) ^ 2) ≤
      320 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
        ((h : ℝ) ^ 2 / (N : ℝ) * (M_S * H_cut + (S.card : ℝ))) := by
    let F_lo : ℝ → ℂ := fun v => ∑ k ∈ K_lo,
      ((W Z T k : ℂ) * dirPoly S w (Z.zero k).im) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ))
    have hFlo_cont : Continuous F_lo := continuous_finsetSum _ fun _ _ => by fun_prop
    have hlen_x : ∀ x ∈ Icc h N, βx x - αx x ≤ 2 * (h : ℝ) / (N : ℝ) ∧ α₀ ≤ αx x ∧ βx x ≤ β₀ := by
      intro x hx
      have hx1 : h ≤ x := (mem_Icc.mp hx).1
      have hx2 : x ≤ N := (mem_Icc.mp hx).2
      have ha_ge : (N : ℝ) ≤ ((N + x - h : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + x - h)
      have hb_le : ((N + x : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        calc
          ((N + x : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : N + x ≤ 2 * N)
          _ = 2 * (N : ℝ) := by push_cast; rfl
      have hba : ((N + x : ℕ) : ℝ) - ((N + x - h : ℕ) : ℝ) = (h : ℝ) := by
        have : N + x - h + h = N + x := by omega
        have hR : ((N + x - h : ℕ) : ℝ) + (h : ℝ) = ((N + x : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have ha_pos : (0 : ℝ) < ((N + x - h : ℕ) : ℝ) := lt_of_lt_of_le hNpos ha_ge
      have hb_pos : (0 : ℝ) < ((N + x : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) h]
      have hlog_diff : Real.log ((N + x : ℕ) : ℝ) - Real.log ((N + x - h : ℕ) : ℝ) ≤ (h : ℝ) / (N : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
        rw [Real.log_div hb_pos.ne' ha_pos.ne'] at h1
        have h2 : ((N + x : ℕ) : ℝ) / ((N + x - h : ℕ) : ℝ) - 1 = (h : ℝ) / ((N + x - h : ℕ) : ℝ) := by
          field_simp [ha_pos.ne']; linarith
        rw [h2] at h1
        exact h1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg h) hNpos ha_ge)
      have hε_le : -2 * ε ≤ (h : ℝ) / (N : ℝ) := by
        have h1 := (abs_le.mp hεh).1
        have h2 : (h : ℝ) / (4 * (N : ℝ)) = (1 / 4 : ℝ) * ((h : ℝ) / (N : ℝ)) := by ring
        have h3 : 0 ≤ (h : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hNpos.le
        linarith only [h1, h2, h3]
      refine ⟨by dsimp only [αx, βx]; linarith only [hlog_diff, hε_le, show 2 * (h : ℝ) / (N : ℝ) = 2 * ((h : ℝ) / (N : ℝ)) by ring], ?_, ?_⟩
      · dsimp only [α₀, αx]; linarith [Real.log_le_log hNpos ha_ge, (abs_le.mp hεhalf).1]
      · dsimp only [β₀, βx]; linarith [Real.log_le_log hb_pos hb_le, (abs_le.mp hεhalf).1]
    have hpt_lo : ∀ x ∈ Icc h N, (∑ k ∈ K_lo, term x k) ^ 2 ≤
        (2 * (h : ℝ) / (N : ℝ)) * ∫ v in Set.Ioc (αx x) (βx x), ‖F_lo v‖ ^ 2 := by
      intro x hx
      have hαβ := hαβ_all x hx
      have hsum_int : (∑ k ∈ K_lo, term x k) = (∫ v in αx x..βx x, F_lo v).re := by
        dsimp only [F_lo]
        rw [intervalIntegral.integral_finsetSum fun k _ =>
          ((by fun_prop : Continuous fun v : ℝ =>
            ((W Z T k : ℂ) * dirPoly S w (Z.zero k).im) *
              Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (v : ℂ)))).intervalIntegrable _ _,
          Complex.re_sum]
        refine sum_congr rfl fun k _ => ?_
        dsimp only [term]
        rw [intervalIntegral.integral_const_mul, mul_comm ((W Z T k : ℂ) * dirPoly S w (Z.zero k).im),
          ← mul_assoc, mul_comm _ (W Z T k : ℂ), mul_assoc]
        conv_rhs => rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hsum_int]
      have h1 : |(∫ v in αx x..βx x, F_lo v).re| ≤ ∫ v in αx x..βx x, ‖F_lo v‖ :=
        (Complex.abs_re_le_norm _).trans (intervalIntegral.norm_integral_le_integral_norm (μ := volume) hαβ)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      have hcs := intervalIntegral_sq_le hαβ hFlo_cont.norm
      conv_rhs at hcs => rw [intervalIntegral.integral_of_le hαβ]
      have hnn : 0 ≤ ∫ v in Set.Ioc (αx x) (βx x), ‖F_lo v‖ ^ 2 := setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
      exact (h2.trans hcs).trans (mul_le_mul_of_nonneg_right (hlen_x x hx).1 hnn)
    -- Pointwise overlap count `≤ 5 * h`
    have hoverlap : ∀ v : ℝ, (∑ x ∈ Icc h N, if v ∈ Set.Ioc (αx x) (βx x) then (1 : ℝ) else 0) ≤ 5 * (h : ℝ) := by
      intro v
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      set Fx := (Icc h N).filter (fun x => v ∈ Set.Ioc (αx x) (βx x))
      rcases Fx.eq_empty_or_nonempty with hE | hne
      · rw [hE, card_empty]; positivity
      · let x₁ := Fx.min' hne
        let x₂ := Fx.max' hne
        have hx₁_mem := mem_filter.mp (min'_mem Fx hne)
        have hx₂_mem := mem_filter.mp (max'_mem Fx hne)
        have hsub : Fx ⊆ Icc x₁ x₂ := fun x hx => mem_Icc.mpr ⟨min'_le Fx x hx, le_max' Fx x hx⟩
        have hcard : Fx.card ≤ x₂ - x₁ + 1 := (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
        -- From `v ≤ βx x₁ = log(N + x₁) - ε` and `αx x₂ = log(N + x₂ - h) + ε < v`:
        -- `N + x₂ - h < exp(v - ε)` and `exp(v + ε) ≤ N + x₁`
        have hlt2 : ((N + x₂ - h : ℕ) : ℝ) < Real.exp (v - ε) := by
          have hv2 : Real.log ((N + x₂ - h : ℕ) : ℝ) < v - ε := by dsimp only [αx] at hx₂_mem; linarith [hx₂_mem.2.1]
          have hpos2 : (0 : ℝ) < ((N + x₂ - h : ℕ) : ℝ) := by
            have := (mem_Icc.mp hx₂_mem.1).1; exact_mod_cast (by omega : 0 < N + x₂ - h)
          rw [← Real.exp_log hpos2]; exact Real.exp_lt_exp.mpr hv2
        have hge1 : Real.exp (v + ε) ≤ ((N + x₁ : ℕ) : ℝ) := by
          have hv1 : v + ε ≤ Real.log ((N + x₁ : ℕ) : ℝ) := by dsimp only [βx] at hx₁_mem; linarith [hx₁_mem.2.2]
          have hpos1 : (0 : ℝ) < ((N + x₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + x₁)
          rw [← Real.exp_log hpos1]; exact Real.exp_le_exp.mpr hv1
        have hdiff_exp : Real.exp (v - ε) - Real.exp (v + ε) ≤ 3 * (h : ℝ) := by
          by_cases hε0 : 0 ≤ ε
          · have : Real.exp (v - ε) ≤ Real.exp (v + ε) := Real.exp_le_exp.mpr (by linarith)
            linarith [Nat.cast_nonneg (α := ℝ) h]
          · push Not at hε0
            have hle_2N : Real.exp (v + ε) ≤ 2 * (N : ℝ) := by
              have : ((N + x₁ : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
                have := (mem_Icc.mp hx₁_mem.1).2
                calc
                  ((N + x₁ : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : N + x₁ ≤ 2 * N)
                  _ = 2 * (N : ℝ) := by push_cast; rfl
              exact hge1.trans this
            have hfac : Real.exp (v - ε) - Real.exp (v + ε) = Real.exp (v + ε) * (Real.exp (-2 * ε) - 1) := by
              rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
            have hneg2 : -2 * ε ≤ 1 := by linarith [(abs_le.mp hεhalf).1]
            have hexp_sub : Real.exp (-2 * ε) - 1 ≤ 3 * (-2 * ε) := by
              -- For `0 ≤ t ≤ 1`, `exp t - 1 ≤ 3 * t` (from `exp(-t) ≥ 1 - t` => `exp t * (1 - t) ≤ 1` or convexity!)
              -- Even simpler: `exp(t) * (1 - t/2) ≤ 1`? No: `exp(t) ≤ exp(1) * 1`, wait `exp(t) - 1 = ∫_0^t exp(s) ds ≤ 3 * t`!
              have hle_t : (∫ s in (0 : ℝ)..(-2 * ε), Real.exp s) ≤ ∫ _ in (0 : ℝ)..(-2 * ε), (3 : ℝ) :=
                intervalIntegral.integral_mono_on (by linarith) (Real.continuous_exp.intervalIntegrable _ _)
                  (continuous_const.intervalIntegrable _ _) fun s hs =>
                    (Real.exp_le_exp.mpr (hs.2.trans hneg2)).trans Real.exp_one_lt_three.le
              rw [integral_exp, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle_t
              linarith
            have hneg2_h : -2 * ε ≤ (h : ℝ) / (2 * (N : ℝ)) := by
              have h1 := (abs_le.mp hεh).1
              have h2 : (h : ℝ) / (2 * (N : ℝ)) = 2 * ((h : ℝ) / (4 * (N : ℝ))) := by ring
              linarith only [h1, h2]
            rw [hfac]
            calc
              Real.exp (v + ε) * (Real.exp (-2 * ε) - 1)
                ≤ (2 * (N : ℝ)) * (3 * ((h : ℝ) / (2 * (N : ℝ)))) :=
                  mul_le_mul hle_2N (hexp_sub.trans (by linarith only [hneg2_h]))
                    (by linarith [Real.one_le_exp (show 0 ≤ -2 * ε by linarith)]) (by positivity)
              _ = 3 * (h : ℝ) := by field_simp [hNpos.ne']
        have hx21_le : (x₂ : ℝ) - (x₁ : ℝ) ≤ 4 * (h : ℝ) := by
          have h1 : ((N + x₂ - h : ℕ) : ℝ) = (N : ℝ) + (x₂ : ℝ) - (h : ℝ) := by
            have := (mem_Icc.mp hx₂_mem.1).1
            have : N + x₂ - h + h = N + x₂ := by omega
            have hR : ((N + x₂ - h : ℕ) : ℝ) + (h : ℝ) = ((N + x₂ : ℕ) : ℝ) := by exact_mod_cast this
            push_cast at hR; linarith
          push_cast at hge1; linarith
        have hcardR : (Fx.card : ℝ) ≤ (x₂ : ℝ) - (x₁ : ℝ) + 1 := by
          have hx12 : x₁ ≤ x₂ := min'_le Fx x₂ (max'_mem Fx hne)
          have hR : (Fx.card : ℝ) ≤ ((x₂ - x₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
          rw [Nat.cast_add, Nat.cast_sub hx12, Nat.cast_one] at hR; exact hR
        have hh1R : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
        linarith
    have hsum_int : (∑ x ∈ Icc h N, ∫ v in Set.Ioc (αx x) (βx x), ‖F_lo v‖ ^ 2) ≤
        5 * (h : ℝ) * ∫ v in α₀..β₀, ‖F_lo v‖ ^ 2 := by
      have hrew_ind : ∀ x ∈ Icc h N, (∫ v in Set.Ioc (αx x) (βx x), ‖F_lo v‖ ^ 2) =
          ∫ v in Set.Ioc α₀ β₀, (if v ∈ Set.Ioc (αx x) (βx x) then (1 : ℝ) else 0) * ‖F_lo v‖ ^ 2 := by
        intro x hx
        have hsub : Set.Ioc (αx x) (βx x) ⊆ Set.Ioc α₀ β₀ :=
          Set.Ioc_subset_Ioc (hlen_x x hx).2.1 (hlen_x x hx).2.2
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        by_cases hv : v ∈ Set.Ioc (αx x) (βx x)
        · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (hsub hv), ite_eq_left hv, one_mul]
        · rw [Set.indicator_of_notMem hv]
          by_cases hv0 : v ∈ Set.Ioc α₀ β₀
          · rw [Set.indicator_of_mem hv0, ite_eq_right hv, zero_mul]
          · rw [Set.indicator_of_notMem hv0]
      have hInt_x : ∀ x ∈ Icc h N,
          IntegrableOn (fun v => (if v ∈ Set.Ioc (αx x) (βx x) then (1 : ℝ) else 0) * ‖F_lo v‖ ^ 2)
            (Set.Ioc α₀ β₀) volume := fun x _ => by
        have h1 : IntegrableOn (fun v => (Set.Ioc (αx x) (βx x)).indicator (fun v => ‖F_lo v‖ ^ 2) v) (Set.Ioc α₀ β₀) volume :=
          (hFlo_cont.norm.pow 2).integrableOn_Ioc.indicator measurableSet_Ioc
        refine h1.congr_fun (fun v _ => ?_) measurableSet_Ioc
        by_cases hv : v ∈ Set.Ioc (αx x) (βx x) <;> simp [hv]
      rw [sum_congr rfl hrew_ind, ← integral_finsetSum _ hInt_x]
      rw [intervalIntegral.integral_of_le hα₀β₀, ← integral_const_mul]
      refine setIntegral_mono_on (integrable_finsetSum _ hInt_x)
        ((hFlo_cont.norm.pow 2).integrableOn_Ioc.const_mul _) measurableSet_Ioc fun v _ => ?_
      · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hoverlap v) (sq_nonneg _)
    -- Apply `hSp` + `hMS` at `H_cut`!
    have hSp_lo := hSp K_lo (fun k => (W Z T k : ℂ) * dirPoly S w (Z.zero k).im) α₀ β₀ hα₀β₀ hlen4
    obtain ⟨hSumH, hBdH⟩ := hMS B S w C_w H_cut hB hCw hSB hcop hw (max_le hH20 hH4B)
    have hlog4H : Real.log (4 + H_cut) ≤ 2 * Real.log (4 * (N : ℝ)) := by
      have h1 : 4 + H_cut ≤ (4 * (N : ℝ)) ^ 2 := by
        have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have : H_cut ≤ 8 * (N : ℝ) := hHT.trans hTN
        nlinarith
      have h := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at h
    have hlogH : Real.log H_cut ≤ 2 * Real.log (4 * (N : ℝ)) :=
      (Real.log_le_log hHpos (by linarith)).trans hlog4H
    have hlogB : 1 + Real.log (B : ℝ) ≤ 2 * Real.log (4 * (N : ℝ)) := by
      have hlog4N1 : 1 ≤ Real.log (4 * (N : ℝ)) := by
        apply (Real.le_log_iff_exp_le (by positivity)).mpr
        have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith [Real.exp_one_lt_three]
      have h1 : Real.log (B : ℝ) ≤ Real.log (4 * (N : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < B)) (by linarith [hH4B, hHT, hTN])
      linarith
    have hsum_Klo : (∑ k ∈ K_lo, ‖(W Z T k : ℂ) * dirPoly S w (Z.zero k).im‖ ^ 2 * Real.log (4 + |(Z.zero k).im|)) ≤
        8 * Real.log (4 * (N : ℝ)) * (∑' k, W Z H_cut k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) := by
      have hpt : ∀ k ∈ K_lo, ‖(W Z T k : ℂ) * dirPoly S w (Z.zero k).im‖ ^ 2 * Real.log (4 + |(Z.zero k).im|) ≤
          8 * Real.log (4 * (N : ℝ)) * (W Z H_cut k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) := by
        intro k hk
        have hle : |(Z.zero k).im| ≤ H_cut := (finite_num_window Z H_cut).mem_toFinset.mp hk
        have h14 : (1 / 4 : ℝ) ≤ W Z H_cut k := by
          apply sincSq_lower
          rw [abs_div, abs_of_pos (by positivity : 0 < 2 * H_cut), div_le_iff₀ (by positivity)]; linarith
        have hW1 : W Z T k ≤ 1 := sincSq_le_one _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (W_nonneg Z T k), mul_pow]
        have hWsq : (W Z T k) ^ 2 ≤ 1 := pow_le_one₀ (W_nonneg Z T k) hW1
        have hlog_k : Real.log (4 + |(Z.zero k).im|) ≤ 2 * Real.log (4 * (N : ℝ)) :=
          (Real.log_le_log (by linarith [abs_nonneg (Z.zero k).im]) (by linarith)).trans hlog4H
        have h1 : (W Z T k) ^ 2 * ‖dirPoly S w (Z.zero k).im‖ ^ 2 ≤ 4 * (W Z H_cut k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) := by
          nlinarith [sq_nonneg ‖dirPoly S w (Z.zero k).im‖]
        have h2 := mul_le_mul h1 hlog_k (Real.log_nonneg (by linarith [abs_nonneg (Z.zero k).im])) (by positivity)
        exact h2.trans_eq (by ring)
      calc
        _ ≤ ∑ k ∈ K_lo, 8 * Real.log (4 * (N : ℝ)) * (W Z H_cut k * ‖dirPoly S w (Z.zero k).im‖ ^ 2) := sum_le_sum hpt
        _ = 8 * Real.log (4 * (N : ℝ)) * ∑ k ∈ K_lo, W Z H_cut k * ‖dirPoly S w (Z.zero k).im‖ ^ 2 := (mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (hSumH.sum_le_tsum K_lo fun k _ => mul_nonneg (W_nonneg Z H_cut k) (sq_nonneg ‖dirPoly S w (Z.zero k).im‖))
            (mul_nonneg (by norm_num) hlog4N_nn)
    have hFlo_l2 : (∫ v in α₀..β₀, ‖F_lo v‖ ^ 2) ≤
        16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * (M_S * H_cut + (S.card : ℝ)) := by
      have h1 := hSp_lo.trans (mul_le_mul_of_nonneg_left
        (hsum_Klo.trans (mul_le_mul_of_nonneg_left hBdH (mul_nonneg (by norm_num) hlog4N_nn))) hCsp.le)
      have h2 : M_S * H_cut * Real.log H_cut + (S.card : ℝ) * (1 + Real.log (B : ℝ)) ≤
          2 * Real.log (4 * (N : ℝ)) * (M_S * H_cut + (S.card : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_left hlogH (mul_nonneg hMS_nn hHpos.le)
        have hb := mul_le_mul_of_nonneg_left hlogB (Nat.cast_nonneg (α := ℝ) S.card)
        linarith only [ha, hb]
      refine h1.trans ?_
      have hcoef_nn : 0 ≤ C_sp * (8 * Real.log (4 * (N : ℝ)) * (C_ms * C_w ^ 2)) :=
        mul_nonneg hCsp.le (mul_nonneg (mul_nonneg (by norm_num) hlog4N_nn) (mul_nonneg hCms.le (sq_nonneg _)))
      have h3 := mul_le_mul_of_nonneg_left h2 hcoef_nn
      linarith only [h3, show C_sp * (8 * Real.log (4 * (N : ℝ)) * (C_ms * C_w ^ 2 *
          (M_S * H_cut * Real.log H_cut + (S.card : ℝ) * (1 + Real.log (B : ℝ))))) =
        C_sp * (8 * Real.log (4 * (N : ℝ)) * (C_ms * C_w ^ 2)) *
          (M_S * H_cut * Real.log H_cut + (S.card : ℝ) * (1 + Real.log (B : ℝ))) by ring,
        show C_sp * (8 * Real.log (4 * (N : ℝ)) * (C_ms * C_w ^ 2)) *
          (2 * Real.log (4 * (N : ℝ)) * (M_S * H_cut + (S.card : ℝ))) =
        16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * (M_S * H_cut + (S.card : ℝ)) by ring]
    calc
      (∑ x ∈ Icc h N, (∑ k ∈ K_lo, term x k) ^ 2)
        ≤ ∑ x ∈ Icc h N, (2 * (h : ℝ) / (N : ℝ)) * ∫ v in Set.Ioc (αx x) (βx x), ‖F_lo v‖ ^ 2 := sum_le_sum hpt_lo
      _ = (2 * (h : ℝ) / (N : ℝ)) * ∑ x ∈ Icc h N, ∫ v in Set.Ioc (αx x) (βx x), ‖F_lo v‖ ^ 2 := (mul_sum ..).symm
      _ ≤ (2 * (h : ℝ) / (N : ℝ)) * (5 * (h : ℝ) * (16 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * (M_S * H_cut + (S.card : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hsum_int.trans (mul_le_mul_of_nonneg_left hFlo_l2 (by positivity))) (by positivity)
      _ = 160 * C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((h : ℝ) ^ 2 / (N : ℝ) * (M_S * H_cut + (S.card : ℝ))) := by ring
      _ ≤ _ := by
            have hnn : 0 ≤ C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 * ((h : ℝ) ^ 2 / (N : ℝ) * (M_S * H_cut + (S.card : ℝ))) := by positivity
            linarith
  -- Step 4: Bound High-Frequency Part via finite truncation `J → ∞` + `high_freq_endpoint_l2`
  let tailTerm : ℕ → ℕ → ℝ := fun x k => if H_cut < |(Z.zero k).im| then term x k else 0
  let K_hi_fn : ℕ → Finset ℕ := fun J =>
    (finite_num_window Z ((2 : ℝ) ^ J * H_cut)).toFinset.filter (fun k => H_cut < |(Z.zero k).im|)
  have hhigh_trunc : ∀ J : ℕ,
      (∑ x ∈ Icc h N, (∑ k ∈ K_hi_fn J, term x k) ^ 2) ≤
      (4 * 2 ^ 30 * C_sp * C_ms) * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
        ((N : ℝ) / H_cut * (M_S + (S.card : ℝ) / H_cut) + (T / (N : ℝ)) * (M_S + (S.card : ℝ) / H_cut)) := by
    intro J
    let cβ : ℕ → ℂ := fun k =>
      (W Z T k : ℂ) * dirPoly S w (Z.zero k).im *
        Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (-ε : ℂ)) / (Complex.I * ((Z.zero k).im : ℂ))
    let cα : ℕ → ℂ := fun k =>
      (W Z T k : ℂ) * dirPoly S w (Z.zero k).im *
        Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (ε : ℂ)) / (Complex.I * ((Z.zero k).im : ℂ))
    have hpt_J : ∀ x ∈ Icc h N, (∑ k ∈ K_hi_fn J, term x k) ^ 2 ≤
        2 * ‖∑ k ∈ K_hi_fn J, cβ k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x : ℕ) : ℝ) : ℂ))‖ ^ 2 +
        2 * ‖∑ k ∈ K_hi_fn J, cα k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x - h : ℕ) : ℝ) : ℂ))‖ ^ 2 := by
      intro x _
      have heq_x : (∑ k ∈ K_hi_fn J, term x k) =
          ((∑ k ∈ K_hi_fn J, cβ k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x : ℕ) : ℝ) : ℂ))) -
           (∑ k ∈ K_hi_fn J, cα k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x - h : ℕ) : ℝ) : ℂ)))).re := by
        rw [Complex.sub_re, Complex.re_sum, Complex.re_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun k hk => ?_
        have hgt : H_cut < |(Z.zero k).im| := (mem_filter.mp hk).2
        have hγ_ne : (Z.zero k).im ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
        dsimp only [term, cβ, cα]
        rw [integral_exp_I_mul hγ_ne]
        have hrew : (W Z T k : ℂ) *
            (((Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (βx x : ℂ)) -
               Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (αx x : ℂ))) /
               (Complex.I * ((Z.zero k).im : ℂ))) * dirPoly S w (Z.zero k).im) =
            (W Z T k : ℂ) * dirPoly S w (Z.zero k).im * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (-ε : ℂ)) /
              (Complex.I * ((Z.zero k).im : ℂ)) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x : ℕ) : ℝ) : ℂ)) -
            (W Z T k : ℂ) * dirPoly S w (Z.zero k).im * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (ε : ℂ)) /
              (Complex.I * ((Z.zero k).im : ℂ)) * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x - h : ℕ) : ℝ) : ℂ)) := by
          have hb : Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (βx x : ℂ)) =
              Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (-ε : ℂ)) *
              Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x : ℕ) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; dsimp only [βx]; push_cast; ring
          have ha : Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (αx x : ℂ)) =
              Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (ε : ℂ)) *
              Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x - h : ℕ) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; dsimp only [αx]; push_cast; ring
          rw [hb, ha]; ring
        have hre := congrArg Complex.re hrew
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
        exact hre
      rw [heq_x]
      set zβ : ℂ := ∑ k ∈ K_hi_fn J, cβ k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x : ℕ) : ℝ) : ℂ))
      set zα : ℂ := ∑ k ∈ K_hi_fn J, cα k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x - h : ℕ) : ℝ) : ℂ))
      have h1 : |(zβ - zα).re| ≤ ‖zβ‖ + ‖zα‖ := (Complex.abs_re_le_norm (zβ - zα)).trans (norm_sub_le zβ zα)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      nlinarith only [h2, sq_nonneg (‖zβ‖ - ‖zα‖)]
    have hbd_β := high_freq_endpoint_l2 Z hRH hCms hCsp hMS hSp hN hB hCw hSB hcop hw hH20 hH4B hHT hTN (δ := -ε) J
    have hbd_α := high_freq_endpoint_l2 Z hRH hCms hCsp hMS hSp hN hB hCw hSB hcop hw hH20 hH4B hHT hTN (δ := ε) J
    have hsum_β : (∑ x ∈ Icc h N, ‖∑ k ∈ K_hi_fn J, cβ k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x : ℕ) : ℝ) : ℂ))‖ ^ 2) ≤
        ∑ y ∈ Icc N (2 * N), ‖∑ k ∈ K_hi_fn J, cβ k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log (y : ℝ) : ℂ))‖ ^ 2 := by
      have hinj : (∑ x ∈ Icc h N, ‖∑ k ∈ K_hi_fn J, cβ k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x : ℕ) : ℝ) : ℂ))‖ ^ 2) =
          ∑ y ∈ (Icc h N).image (fun x => N + x), ‖∑ k ∈ K_hi_fn J, cβ k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log (y : ℝ) : ℂ))‖ ^ 2 := by
        rw [sum_image fun _ _ _ _ heq => by omega]
      rw [hinj]
      refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩; simp only [mem_Icc] at hx ⊢; omega
    have hsum_α : (∑ x ∈ Icc h N, ‖∑ k ∈ K_hi_fn J, cα k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x - h : ℕ) : ℝ) : ℂ))‖ ^ 2) ≤
        ∑ y ∈ Icc N (2 * N), ‖∑ k ∈ K_hi_fn J, cα k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log (y : ℝ) : ℂ))‖ ^ 2 := by
      have hinj : (∑ x ∈ Icc h N, ‖∑ k ∈ K_hi_fn J, cα k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x - h : ℕ) : ℝ) : ℂ))‖ ^ 2) =
          ∑ y ∈ (Icc h N).image (fun x => N + x - h), ‖∑ k ∈ K_hi_fn J, cα k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log (y : ℝ) : ℂ))‖ ^ 2 := by
        rw [sum_image fun a ha b hb heq => by simp only [mem_coe, mem_Icc] at ha hb; omega]
      rw [hinj]
      refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩; simp only [mem_Icc] at hx ⊢; omega
    calc
      (∑ x ∈ Icc h N, (∑ k ∈ K_hi_fn J, term x k) ^ 2)
        ≤ 2 * (∑ x ∈ Icc h N, ‖∑ k ∈ K_hi_fn J, cβ k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x : ℕ) : ℝ) : ℂ))‖ ^ 2) +
          2 * (∑ x ∈ Icc h N, ‖∑ k ∈ K_hi_fn J, cα k * Complex.exp (Complex.I * ((Z.zero k).im : ℂ) * (Real.log ((N + x - h : ℕ) : ℝ) : ℂ))‖ ^ 2) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_le_sum hpt_J
      _ ≤ 2 * ((2 ^ 30 * C_sp * C_ms) * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
            ((N : ℝ) / H_cut * (M_S + (S.card : ℝ) / H_cut) + (T / (N : ℝ)) * (M_S + (S.card : ℝ) / H_cut))) +
          2 * ((2 ^ 30 * C_sp * C_ms) * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
            ((N : ℝ) / H_cut * (M_S + (S.card : ℝ) / H_cut) + (T / (N : ℝ)) * (M_S + (S.card : ℝ) / H_cut))) := add_le_add (mul_le_mul_of_nonneg_left (hsum_β.trans hbd_β) (by norm_num : (0 : ℝ) ≤ 2))
              (mul_le_mul_of_nonneg_left (hsum_α.trans hbd_α) (by norm_num : (0 : ℝ) ≤ 2))
      _ = _ := by ring
  -- Take limit `J → ∞` in `hhigh_trunc`!
  have hhigh_bound : (∑ x ∈ Icc h N, (∑' k, tailTerm x k) ^ 2) ≤
      (4 * 2 ^ 30 * C_sp * C_ms) * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
        ((N : ℝ) / H_cut * (M_S + (S.card : ℝ) / H_cut) + (T / (N : ℝ)) * (M_S + (S.card : ℝ) / H_cut)) := by
    have htend : Tendsto (fun J : ℕ => ∑ x ∈ Icc h N, (∑ k ∈ K_hi_fn J, term x k) ^ 2) atTop
        (𝓝 (∑ x ∈ Icc h N, (∑' k, tailTerm x k) ^ 2)) := by
      refine tendsto_finsetSum _ fun x hx => ?_
      have hsum_t : Summable (tailTerm x) :=
        Summable.of_norm_bounded (hterm_sum x hx).norm fun k => by dsimp only [tailTerm]; split_ifs <;> simp
      have ht_x : Tendsto (fun J : ℕ => ∑ k ∈ K_hi_fn J, term x k) atTop (𝓝 (∑' k, tailTerm x k)) := by
        have hrew : ∀ J : ℕ, (∑ k ∈ K_hi_fn J, term x k) = ∑ k ∈ (finite_num_window Z ((2 : ℝ) ^ J * H_cut)).toFinset, tailTerm x k := by
          intro J; dsimp only [K_hi_fn, tailTerm]; rw [sum_filter]
        simp_rw [hrew]
        rw [Metric.tendsto_atTop]
        intro η hη
        have hhs : Tendsto (fun s : Finset ℕ => ∑ b ∈ s, tailTerm x b) atTop (𝓝 (∑' b, tailTerm x b)) :=
          hsum_t.hasSum
        rw [Metric.tendsto_atTop] at hhs
        obtain ⟨s₀, hs₀⟩ := hhs η hη
        -- Choose `J₀` so `s₀ ⊆ (finite_num_window Z (2^J₀ * H_cut)).toFinset`
        obtain ⟨J₁, hJ₁⟩ : ∃ J₁ : ℕ, s₀ ⊆ (finite_num_window Z ((2 : ℝ) ^ J₁ * H_cut)).toFinset := by
          rcases s₀.eq_empty_or_nonempty with rfl | hne
          · exact ⟨0, empty_subset _⟩
          · obtain ⟨k₀, _, hk₀⟩ := s₀.exists_max_image (fun k => |(Z.zero k).im|) hne
            obtain ⟨J₁, hJ₁⟩ := pow_unbounded_of_one_lt (|(Z.zero k₀).im| / H_cut) (by norm_num : (1 : ℝ) < 2)
            rw [div_lt_iff₀ hHpos] at hJ₁
            refine ⟨J₁, fun k hk => (finite_num_window Z _).mem_toFinset.mpr ((hk₀ k hk).trans hJ₁.le)⟩
        refine ⟨J₁, fun J hJ => hs₀ _ (hJ₁.trans fun k hk => ?_)⟩
        have h1 := (finite_num_window Z _).mem_toFinset.mp hk
        have hp : (2 : ℝ) ^ J₁ ≤ (2 : ℝ) ^ J := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hJ
        exact (finite_num_window Z _).mem_toFinset.mpr (h1.trans (mul_le_mul_of_nonneg_right hp hHpos.le))
      exact ht_x.pow 2
    exact le_of_tendsto htend (Filter.Eventually.of_forall hhigh_trunc)
  -- Final assembly
  refine hsq_split.trans ?_
  have h1 := add_le_add (mul_le_mul_of_nonneg_left hlow_bound (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hhigh_bound (by norm_num : (0 : ℝ) ≤ 2))
  refine h1.trans ?_
  have hpre_nn : 0 ≤ C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hCsp.le hCms.le) (sq_nonneg _)) (sq_nonneg _)
  have hnn_a : 0 ≤ C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
      ((h : ℝ) ^ 2 / (N : ℝ) * (M_S * H_cut + (S.card : ℝ))) :=
    mul_nonneg hpre_nn (mul_nonneg (div_nonneg (sq_nonneg _) hNpos.le) (add_nonneg (mul_nonneg hMS_nn hHpos.le) (Nat.cast_nonneg _)))
  have hMSH_nn : 0 ≤ M_S + (S.card : ℝ) / H_cut := add_nonneg hMS_nn (div_nonneg (Nat.cast_nonneg _) hHpos.le)
  have hnn_b : 0 ≤ C_sp * C_ms * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
      ((N : ℝ) / H_cut * (M_S + (S.card : ℝ) / H_cut) + (T / (N : ℝ)) * (M_S + (S.card : ℝ) / H_cut)) :=
    mul_nonneg hpre_nn (add_nonneg (mul_nonneg (div_nonneg hNpos.le hHpos.le) hMSH_nn)
      (mul_nonneg (div_nonneg hTpos.le hNpos.le) hMSH_nn))
  linarith only [hnn_a, hnn_b]

end X05Spectral
