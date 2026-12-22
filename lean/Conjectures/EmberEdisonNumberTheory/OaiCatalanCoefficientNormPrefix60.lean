import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTwoNormPFormula
import Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm1To8
import Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm9To16
import Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm17To24
import Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm25To32
import Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm33To40
import Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm41To48
import Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm49To56
import Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm57To60

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormPPrefix060.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNormPrefix60 : ((Finset.range 60).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (66295876 / 1000000000 : ℝ)) := by
  have prefix_8 : (Finset.range 8).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (63955376 / 1000000000 : ℝ) := by
    simpa only [Nat.zero_add] using Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm1To8
  have prefix_16 : (Finset.range 16).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (66099843 / 1000000000 : ℝ) := by
    change (Finset.range (8 + 8)).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_8 Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm9To16
    have hb : (63955376 / 1000000000 : ℝ) + 2144467 / 1000000000 = 66099843 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_24 : (Finset.range 24).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (66277863 / 1000000000 : ℝ) := by
    change (Finset.range (16 + 8)).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_16 Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm17To24
    have hb : (66099843 / 1000000000 : ℝ) + 178020 / 1000000000 = 66277863 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_32 : (Finset.range 32).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (66284386 / 1000000000 : ℝ) := by
    change (Finset.range (24 + 8)).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_24 Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm25To32
    have hb : (66277863 / 1000000000 : ℝ) + 6523 / 1000000000 = 66284386 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_40 : (Finset.range 40).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (66291864 / 1000000000 : ℝ) := by
    change (Finset.range (32 + 8)).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_32 Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm33To40
    have hb : (66284386 / 1000000000 : ℝ) + 7478 / 1000000000 = 66291864 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_48 : (Finset.range 48).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (66295287 / 1000000000 : ℝ) := by
    change (Finset.range (40 + 8)).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_40 Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm41To48
    have hb : (66291864 / 1000000000 : ℝ) + 3423 / 1000000000 = 66295287 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_56 : (Finset.range 56).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (66295839 / 1000000000 : ℝ) := by
    change (Finset.range (48 + 8)).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_48 Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm49To56
    have hb : (66295287 / 1000000000 : ℝ) + 552 / 1000000000 = 66295839 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_60 : (Finset.range 60).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (66295876 / 1000000000 : ℝ) := by
    change (Finset.range (56 + 4)).sum (fun k => OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_56 Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm57To60
    have hb : (66295839 / 1000000000 : ℝ) + 37 / 1000000000 = 66295876 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  exact prefix_60
