import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm1To8
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm9To16
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm17To24
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm25To32
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm33To40
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm41To48
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm49To56
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm57To64
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm65To72
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm73To80
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm81To88
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm89To96
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm97To104
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm105To112
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm113To120
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm121To128
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm129To136
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm137To144
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm145To152
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm153To160
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm161To168
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm169To176
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm177To184
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm185To192
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm193To200
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm201To208
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm209To216
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm217To224
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm225To225

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVPrefix225.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNormPrefix225 : ((Finset.range 225).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291645220 / 1000000000 : ℝ)) := by
  have prefix_8 : (Finset.range 8).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1250701185 / 1000000000 : ℝ) := by
    simpa only [Nat.zero_add] using Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm1To8
  have prefix_16 : (Finset.range 16).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1275013606 / 1000000000 : ℝ) := by
    change (Finset.range (8 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_8 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm9To16
    have hb : (1250701185 / 1000000000 : ℝ) + 24312421 / 1000000000 = 1275013606 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_24 : (Finset.range 24).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1282132484 / 1000000000 : ℝ) := by
    change (Finset.range (16 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_16 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm17To24
    have hb : (1275013606 / 1000000000 : ℝ) + 7118878 / 1000000000 = 1282132484 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_32 : (Finset.range 32).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1285471630 / 1000000000 : ℝ) := by
    change (Finset.range (24 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_24 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm25To32
    have hb : (1282132484 / 1000000000 : ℝ) + 3339146 / 1000000000 = 1285471630 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_40 : (Finset.range 40).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1287434121 / 1000000000 : ℝ) := by
    change (Finset.range (32 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_32 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm33To40
    have hb : (1285471630 / 1000000000 : ℝ) + 1962491 / 1000000000 = 1287434121 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_48 : (Finset.range 48).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1288705246 / 1000000000 : ℝ) := by
    change (Finset.range (40 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_40 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm41To48
    have hb : (1287434121 / 1000000000 : ℝ) + 1271125 / 1000000000 = 1288705246 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_56 : (Finset.range 56).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1289566570 / 1000000000 : ℝ) := by
    change (Finset.range (48 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_48 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm49To56
    have hb : (1288705246 / 1000000000 : ℝ) + 861324 / 1000000000 = 1289566570 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_64 : (Finset.range 64).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1290163878 / 1000000000 : ℝ) := by
    change (Finset.range (56 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_56 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm57To64
    have hb : (1289566570 / 1000000000 : ℝ) + 597308 / 1000000000 = 1290163878 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_72 : (Finset.range 72).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1290583641 / 1000000000 : ℝ) := by
    change (Finset.range (64 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_64 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm65To72
    have hb : (1290163878 / 1000000000 : ℝ) + 419763 / 1000000000 = 1290583641 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_80 : (Finset.range 80).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1290881186 / 1000000000 : ℝ) := by
    change (Finset.range (72 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_72 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm73To80
    have hb : (1290583641 / 1000000000 : ℝ) + 297545 / 1000000000 = 1290881186 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_88 : (Finset.range 88).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291093422 / 1000000000 : ℝ) := by
    change (Finset.range (80 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_80 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm81To88
    have hb : (1290881186 / 1000000000 : ℝ) + 212236 / 1000000000 = 1291093422 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_96 : (Finset.range 96).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291245562 / 1000000000 : ℝ) := by
    change (Finset.range (88 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_88 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm89To96
    have hb : (1291093422 / 1000000000 : ℝ) + 152140 / 1000000000 = 1291245562 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_104 : (Finset.range 104).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291355084 / 1000000000 : ℝ) := by
    change (Finset.range (96 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_96 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm97To104
    have hb : (1291245562 / 1000000000 : ℝ) + 109522 / 1000000000 = 1291355084 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_112 : (Finset.range 112).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291434220 / 1000000000 : ℝ) := by
    change (Finset.range (104 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_104 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm105To112
    have hb : (1291355084 / 1000000000 : ℝ) + 79136 / 1000000000 = 1291434220 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_120 : (Finset.range 120).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291491595 / 1000000000 : ℝ) := by
    change (Finset.range (112 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_112 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm113To120
    have hb : (1291434220 / 1000000000 : ℝ) + 57375 / 1000000000 = 1291491595 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_128 : (Finset.range 128).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291533320 / 1000000000 : ℝ) := by
    change (Finset.range (120 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_120 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm121To128
    have hb : (1291491595 / 1000000000 : ℝ) + 41725 / 1000000000 = 1291533320 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_136 : (Finset.range 136).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291563751 / 1000000000 : ℝ) := by
    change (Finset.range (128 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_128 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm129To136
    have hb : (1291533320 / 1000000000 : ℝ) + 30431 / 1000000000 = 1291563751 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_144 : (Finset.range 144).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291586004 / 1000000000 : ℝ) := by
    change (Finset.range (136 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_136 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm137To144
    have hb : (1291563751 / 1000000000 : ℝ) + 22253 / 1000000000 = 1291586004 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_152 : (Finset.range 152).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291602316 / 1000000000 : ℝ) := by
    change (Finset.range (144 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_144 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm145To152
    have hb : (1291586004 / 1000000000 : ℝ) + 16312 / 1000000000 = 1291602316 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_160 : (Finset.range 160).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291614303 / 1000000000 : ℝ) := by
    change (Finset.range (152 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_152 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm153To160
    have hb : (1291602316 / 1000000000 : ℝ) + 11987 / 1000000000 = 1291614303 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_168 : (Finset.range 168).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291623128 / 1000000000 : ℝ) := by
    change (Finset.range (160 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_160 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm161To168
    have hb : (1291614303 / 1000000000 : ℝ) + 8825 / 1000000000 = 1291623128 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_176 : (Finset.range 176).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291629641 / 1000000000 : ℝ) := by
    change (Finset.range (168 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_168 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm169To176
    have hb : (1291623128 / 1000000000 : ℝ) + 6513 / 1000000000 = 1291629641 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_184 : (Finset.range 184).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291634456 / 1000000000 : ℝ) := by
    change (Finset.range (176 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_176 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm177To184
    have hb : (1291629641 / 1000000000 : ℝ) + 4815 / 1000000000 = 1291634456 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_192 : (Finset.range 192).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291638022 / 1000000000 : ℝ) := by
    change (Finset.range (184 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_184 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm185To192
    have hb : (1291634456 / 1000000000 : ℝ) + 3566 / 1000000000 = 1291638022 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_200 : (Finset.range 200).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291640668 / 1000000000 : ℝ) := by
    change (Finset.range (192 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_192 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm193To200
    have hb : (1291638022 / 1000000000 : ℝ) + 2646 / 1000000000 = 1291640668 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_208 : (Finset.range 208).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291642634 / 1000000000 : ℝ) := by
    change (Finset.range (200 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_200 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm201To208
    have hb : (1291640668 / 1000000000 : ℝ) + 1966 / 1000000000 = 1291642634 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_216 : (Finset.range 216).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291644097 / 1000000000 : ℝ) := by
    change (Finset.range (208 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_208 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm209To216
    have hb : (1291642634 / 1000000000 : ℝ) + 1463 / 1000000000 = 1291644097 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_224 : (Finset.range 224).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291645188 / 1000000000 : ℝ) := by
    change (Finset.range (216 + 8)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_216 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm217To224
    have hb : (1291644097 / 1000000000 : ℝ) + 1091 / 1000000000 = 1291645188 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  have prefix_225 : (Finset.range 225).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ (1291645220 / 1000000000 : ℝ) := by
    change (Finset.range (224 + 1)).sum (fun k => OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
    rw [Finset.sum_range_add]
    have h := add_le_add prefix_224 Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm225To225
    have hb : (1291645188 / 1000000000 : ℝ) + 32 / 1000000000 = 1291645220 / 1000000000 := by norm_num
    rw [hb] at h
    exact h
  exact prefix_225
