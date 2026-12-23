import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMTail
import Conjectures.PaperProblems.SerreTorsionUniform.S09LevelOne

/-
SPDX-License-Identifier: Apache-2.0
This proof uses the Serre uniformity library adapted from lsernau/abc-lean
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Copyright 2026 Anthropic, PBC. Proof by Alpöge et al. with Claude,
rewritten by Luke Sernau with Claude. Additional arguments for the rational
complex multiplication case and the task statement are supplied here.
Licensed under the Apache License, Version 2.0. See the root file
for the full license, notices and Mathlib credits.
-/

open UpperHalfPlane ModularForm Modular Finset
open Function.Periodic (qParam)
open scoped PowerSeries MatrixGroups ArithmeticFunction.sigma
noncomputable section
namespace CMJ

def polyE (x : ℝ) := 1 + 240*x + 2160*x^2 + 6720*x^3 + 17520*x^4
def polyU (x : ℝ) := 1 + (-1)*x + (-1)*x^2

def ec (n : ℕ) : ℝ := if n = 0 then 1 else 240 * ((σ 3 n : ℕ) : ℝ)
def uc (n : ℕ) : ℝ := (PowerSeries.pentagonalSeries ℝ).coeff n

theorem real_sum {f : ℕ → ℝ} {z : ℂ} (h : HasSum (fun n => (f n : ℂ)) z) :
    ∃ e : ℝ, z = ↑e ∧ HasSum f e := by
  have hz : z = ((∑' n, f n : ℝ) : ℂ) := by rw [Complex.ofReal_tsum,h.tsum_eq]
  exact ⟨_,hz,Complex.hasSum_ofReal.mp (hz ▸ h)⟩

theorem ec_sum (x : ℝ) : (∑ n ∈ range 5, ec n * x^n) = polyE x := by
  have e₁ : σ 3 1 = 1 := by decide +kernel
  have e₂ : σ 3 2 = 9 := by decide +kernel
  have e₃ : σ 3 3 = 28 := by decide +kernel
  have e₄ : σ 3 4 = 73 := by decide +kernel
  norm_num [sum_range_succ,ec,polyE,e₁,e₂,e₃,e₄]

theorem ec_bound (n : ℕ) (hn : 5 ≤ n) : |ec n| ≤ 240*(n:ℝ)^4 := by
  rw [ec, ite_eq_right (by omega),abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 3 n

theorem ue (k : ℤ) : uc (pentagonal k) = (-1)^k.natAbs := by
  simp [uc,Int.coe_negOnePow]

theorem uc_zero {n : ℕ} (h₁ : 3 ≤ n) (h₂ : n ≤ 4) : uc n = 0 := by
  apply PowerSeries.coeff_pentagonalSeries_eq_zero
  rintro ⟨k,rfl⟩
  rcases lt_trichotomy k (-1) with h|h|h
  · have : pentagonal (-2) ≤ pentagonal k :=
      pentagonal_strictAntiOn.antitoneOn (by show k ≤ 0; omega)
        (by show (-2 : ℤ) ≤ 0; decide) (by omega)
    rw [show pentagonal (-2) = 7 by decide +kernel] at this
    omega
  · subst k
    norm_num [pentagonal] at h₁
  · by_cases ht : 2 ≤ k
    · have : pentagonal 2 ≤ pentagonal k :=
        pentagonal_strictMonoOn.monotoneOn (by show (0 : ℤ) ≤ 2; decide)
          (by show 0 ≤ k; omega) ht
      rw [show pentagonal 2 = 5 by decide +kernel] at this
      omega
    · interval_cases k <;> norm_num [pentagonal] at h₁

theorem uc_sum (x : ℝ) : (∑ n ∈ range 5, uc n * x^n) = polyU x := by
  have h₀ : uc 0 = 1 := by simpa [pentagonal] using ue 0
  have h₁ : uc 1 = -1 := by simpa [pentagonal] using ue 1
  have h₂ : uc 2 = -1 := by simpa [pentagonal] using ue (-1)
  norm_num [sum_range_succ,h₀,h₁,h₂,uc_zero (n := 3) (by decide) (by decide),
    uc_zero (n := 4) (by decide) (by decide),polyU]

theorem uc_bound (n : ℕ) (hn : 5 ≤ n) : |uc n| ≤ 240*(n:ℝ)^4 := by
  have h : |uc n| ≤ 1 := by
    by_cases he : n ∈ Set.range pentagonal
    · obtain ⟨k,rfl⟩ := he
      simp [ue,abs_pow]
    · simp [uc,PowerSeries.coeff_pentagonalSeries_eq_zero ℝ he]
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact h.trans (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h₁))

theorem uc_cast (n : ℕ) :
    (uc n : ℂ) = (PowerSeries.pentagonalSeries ℂ).coeff n := by
  by_cases he : n ∈ Set.range pentagonal
  · obtain ⟨k,rfl⟩ := he
    simp [ue,Int.coe_negOnePow]
  · simp [uc,PowerSeries.coeff_pentagonalSeries_eq_zero _ he]

theorem estimate_E {τ : ℍ} {x : ℝ} (hx : |x| ≤ 1/32) (he : qParam 1 τ = ↑x) :
    ∃ e : ℝ, E₄ τ = ↑e ∧ |e - polyE x| ≤ err |x| := by
  have h : HasSum (fun n => ((ec n*x^n : ℝ) : ℂ)) (E₄ τ) := by
    simpa [ec, he, qExpansion_E₄_coeff, apply_ite Complex.ofReal] using
      ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL τ
  obtain ⟨e,he',hs⟩ := real_sum (f := fun n => ec n*x^n) h
  exact ⟨e,he',by rw [← ec_sum]; exact tail_five hx hs ec_bound⟩

theorem estimate_U {x : ℝ} (hx : |x| ≤ 1/32) :
    ∃ u : ℝ, eulerFunction (x : ℂ) = ↑u ∧ |u - polyU x| ≤ err |x| := by
  have h' : ‖(x : ℂ)‖ < 1 := by simpa using lt_of_le_of_lt hx (by norm_num : (1:ℝ)/32 < 1)
  have h : HasSum (fun n => ((uc n*x^n : ℝ) : ℂ)) (eulerFunction (x : ℂ)) := by
    simpa [uc_cast] using hasSum_eulerFunction_pentagonalSeries h'
  obtain ⟨u,hu,hs⟩ := real_sum (f := fun n => uc n*x^n) h
  exact ⟨u,hu,by rw [← uc_sum]; exact tail_five hx hs uc_bound⟩

end CMJ
