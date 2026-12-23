import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner006
import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Rows
import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Scale
import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Cancellation
import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Covariance

-- SPDX-License-Identifier: Apache-2.0
/-
SPDX-License-Identifier: Apache-2.0
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0, including ports of razeghi71/SingmasterBounds (6bbbb938, Copyright 2026
Mohammad Razeghi, Apache-2.0) and AlexKontorovich/PrimeNumberTheoremAnd (471f10c8,
Apache-2.0). Changes: packed and adapted for v4.36.0 and static guard compliance.
Prime Number Theorem and More by Alex Kontorovich, Terence Tao and contributors.
Original formalization and exposition include contributions by GPT-6.3 Astra.
The analytic estimate now uses the Lixiang Bombieri-Vinogradov project.
-/

-- Equal-column specialization of the approved Singmaster analytic estimates.
-- For the mathematical argument see ZeHua Lu, Prime divisors of quotients of
-- consecutive products and a problem of Erdős (2026), Appendix,
-- https://doi.org/10.5281/zenodo.25519038. Only odd prime valuations are used.

namespace Paired686
open Singmaster Filter
open scoped Real
open Finset

theorem odd_distance (hE : PrimeEquidistribution) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N₀ : ℝ, ∀ n m n' : ℕ,
      1 ≤ m → 2*m ≤ n → n < n' → core n m = core n' m →
      N₀ ≤ n' → Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ m →
        (n' : ℝ) - n < Real.exp (Real.log n' ^ (2 / 3 + ε)) := by
  intro ε hε0 hε1
  have hη0 : 0 < ε / 20 := by positivity
  have hη1 : ε / 20 ≤ 1 / 4 := by linarith
  obtain ⟨N₀s, hscale⟩ := equal_column_scale ε hε0 hε1
  obtain ⟨NN0, hNN0, P₁a, hP1a⟩ := prop32_one hE hη0 hη1
  obtain ⟨P₁b, hP1b⟩ := prop32_two hE hη0 hη1
  set P₁ : ℝ := max P₁a (max P₁b (Real.exp 100000)) with hP₁def
  set Λ₁ : ℝ := max 1 (Real.log P₁) with hΛ₁
  refine ⟨max N₀s (Real.exp (Λ₁ ^ (3 / 2 : ℝ)) + 1), ?_⟩
  intro n m n' hm h2m hnn' hc hN hk
  have hN₀s : N₀s ≤ n' := (le_max_left _ _).trans hN
  have hmn : m < n := by omega
  have hm'n' : m ≤ n' := by omega
  have hmnR : 2 * (m : ℝ) ≤ n := by exact_mod_cast h2m
  by_contra! hlarge
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ :=
    hscale m m n n' le_rfl hmn hnn' hN₀s (Or.inr ⟨hk,hlarge⟩)
  have hP0 : 0 < P := by linarith
  have hPge : P₁ ≤ P := by
    by_contra hlt
    push Not at hlt
    have hlog : Real.log P < Real.log P₁ := Real.log_lt_log hP0 hlt
    have hLpos : 0 < Real.log P := Real.log_pos hP1
    have hLle : Real.log P ≤ Λ₁ := hlog.le.trans (le_max_right _ _)
    have h1 : Real.log P ^ (3 / 2 - ε / 10 : ℝ) ≤ Λ₁ ^ (3 / 2 : ℝ) :=
      calc Real.log P ^ (3 / 2 - ε / 10 : ℝ) ≤ Λ₁ ^ (3 / 2 - ε / 10 : ℝ) :=
            Real.rpow_le_rpow hLpos.le hLle (by linarith)
        _ ≤ Λ₁ ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith)
    have h2 : (n' : ℝ) ≤ Real.exp (Λ₁ ^ (3 / 2 : ℝ)) := hP2.trans (Real.exp_le_exp.2 h1)
    linarith only [h2, (le_max_right _ _).trans hN]
  have hPa : P₁a ≤ P := (le_max_left _ _).trans hPge
  have hPb : P₁b ≤ P := ((le_max_left _ _).trans (le_max_right _ _)).trans hPge
  have hPe : Real.exp 100000 ≤ P := ((le_max_right _ _).trans (le_max_right _ _)).trans hPge
  have hL5 : 100000 ≤ Real.log P := le_log_of_ge hP0 hPe
  obtain ⟨-, hL100, hBN, hW, hmain⟩ := hP1a P hPa
  obtain ⟨-, -, -, hmain2⟩ := hP1b P hPb
  have hL1 : (1 : ℝ) ≤ Real.log P := by linarith
  have hLp1000 : (1 : ℝ) < Real.log P ^ (1000 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hLp100 : (1 : ℝ) < Real.log P ^ (100 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hB8 : 8 ≤ Real.log P ^ (1 / 100 : ℝ) := by
    have : (4 : ℝ) ≤ NN0 := by exact_mod_cast hNN0
    linarith
  have hD1 : ∀ a a' b b' : ℤ, |(a : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
      |(a' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(b : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
      |(b' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
      |(a : ℝ) * m + a' * m + b * n + b' * n'| ≤ P / Real.log P ^ (1000 : ℝ) ∨
        P * Real.log P ^ (1000 : ℝ) ≤ |(a : ℝ) * m + a' * m + b * n + b' * n'| := by
    intro a a' b b' h1 h2 h3 h4
    simpa only [pow_one] using hP3 a a' b b' 1 le_rfl h1 h2 h3 h4
  have hnn'le : n ≤ n' := hnn'.le
  have hexpN : ∀ N : ℝ, Six (m : ℝ) m n n' N →
      N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * (ε / 20))) := by
    intro N hN
    have h1 := six_le (by omega) hm'n' hnn'le hN
    have h2 : (3 : ℝ) / 2 - 2 * (ε / 20) = 3 / 2 - ε / 10 := by ring
    rw [h2]
    exact h1.trans hP2
  have hnonneg : ∀ N : ℝ, Six (m : ℝ) m n n' N → 0 ≤ N :=
    fun N hN => six_nonneg (by omega) hm'n' hN
  have hH : ∀ N M : ℝ, Six (m : ℝ) m n n' N → Six (m : ℝ) m n n' M →
      ∀ k l : ℤ, |k| ≤ (NN0 : ℤ) → |l| ≤ (NN0 : ℤ) →
        |(k : ℝ) * N + l * M| ≤ P / Real.log P ^ (1000 : ℝ) ∨
          P * Real.log P ^ (1000 : ℝ) ≤ |(k : ℝ) * N + l * M| := by
    intro N M hN hM k l hk hl
    refine six_pair_dich hD1 hN hM ?_ ?_
    · have : |(k : ℝ)| ≤ NN0 := by exact_mod_cast hk
      linarith
    · have : |(l : ℝ)| ≤ NN0 := by exact_mod_cast hl
      linarith
  have hbound : ∀ (j : ℕ), 2 ≤ j → (j : ℝ) ≤ Real.log P ^ (99 : ℝ) → ∀ N M : ℝ,
      Six (m : ℝ) m n n' N → Six (m : ℝ) m n n' M →
      |cj P j N M| ≤ 400 / Real.log P ^ 2 := by
    intro j hj hjL N M hN hM
    refine hmain2 j N M hj hjL (hnonneg N hN) (hnonneg M hM) (hexpN N hN) (hexpN M hM)
      (six_single_dich (by linarith) hD1 hN (hnonneg N hN)) ?_
    have hDj : ∀ a a' b b' : ℤ, |(a : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(a' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(b : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(b' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(a : ℝ) * m + a' * m + b * n + b' * n'| ≤ P ^ j / Real.log P ^ (1000 : ℝ) ∨
          P ^ j * Real.log P ^ (1000 : ℝ) ≤ |(a : ℝ) * m + a' * m + b * n + b' * n'| :=
      fun a a' b b' h1 h2 h3 h4 => hP3 a a' b b' j (by omega) h1 h2 h3 h4
    exact six_single_dich (by linarith) hDj hM (hnonneg M hM)
  have hn' : (n' : ℝ) ≤ Real.exp (Real.log P * Real.sqrt (Real.log P)) := by
    refine hP2.trans (Real.exp_le_exp.2 ?_)
    rw [← rpow_three_halves (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have he : 0 < P / Real.log P ^ (1000 : ℝ) := by positivity
  have heG : P / Real.log P ^ (1000 : ℝ) < P * Real.log P ^ (100 : ℝ) := by
    calc P / Real.log P ^ (1000 : ℝ) ≤ P := div_le_self hP0.le hLp1000.le
      _ < P * Real.log P ^ (100 : ℝ) := by nlinarith
  refine one_column_fail (fun N M => cj P 1 N M) hmnR he heG hB8 le_rfl hP4 ?_ ?_ ?_
  · intro N M hN hM h1 h2 a b ha hb haB hbB hab hm
    exact (hmain N M (hnonneg N hN) (hnonneg M hM) (hexpN N hN) (hexpN M hM)
      (hH N M hN hM)).2.1 h1 h2 a b ha hb haB hbB hab hm
  · intro N M hN hM h1 h2 hno
    exact (hmain N M (hnonneg N hN) (hnonneg M hM) (hexpN N hN) (hexpN M hM)
      (hH N M hN hM)).2.2 h1 h2 hno
  · intro N hN
    exact odd_identity_bound hP0 hL5 (by omega) hm'n' hc hnn'le hn' hbound hN

end Paired686
