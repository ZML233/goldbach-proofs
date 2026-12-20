import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C636T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C636T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C636T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C636T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C636T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C636R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C636R1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C637T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C637T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C637T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C637T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C637T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C637R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C637R1

open Landau
namespace Grid624

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell636 : recursiveCertificateDataRange 1200 300 160 636 1 = ⟨340830391350, 452367676870, 1695404896470, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 636 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 636 - 3) (72 * 1200 * 300)) = 1400196748634 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 636 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 636 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v636T0
    (congrArg₂ List.cons v636T22
    (congrArg₂ List.cons v636T44
    (congrArg₂ List.cons v636T64
    (congrArg₂ List.cons v636T78
    (congrArg₂ List.cons v636T90
    (congrArg₂ List.cons v636T101
    (congrArg₂ List.cons v636T108
    (congrArg₂ List.cons v636T117
    (congrArg₂ List.cons v636T125
    (congrArg₂ List.cons v636T133
    (congrArg₂ List.cons v636T140
    (congrArg₂ List.cons v636T147
    (congrArg₂ List.cons v636T154
    (congrArg₂ List.cons v636T160
    (congrArg₂ List.cons v636T165
    (congrArg₂ List.cons v636T171
    (congrArg₂ List.cons v636T177
    (congrArg₂ List.cons v636T182
    (congrArg₂ List.cons v636T187
    (congrArg₂ List.cons v636T192
    (congrArg₂ List.cons v636T197
    (congrArg₂ List.cons v636T202
    (congrArg₂ List.cons v636T207
    (congrArg₂ List.cons v636T212
    (congrArg₂ List.cons v636T216
    (congrArg₂ List.cons v636T220
    (congrArg₂ List.cons v636T224
    (congrArg₂ List.cons v636T228
    (congrArg₂ List.cons v636T232
    (congrArg₂ List.cons v636T236
    (congrArg₂ List.cons v636T240
    (congrArg₂ List.cons v636T244
    (congrArg₂ List.cons v636T248
    (congrArg₂ List.cons v636T252
    (congrArg₂ List.cons v636T255
    (congrArg₂ List.cons v636T259
    (congrArg₂ List.cons v636T263
    (congrArg₂ List.cons v636T267
    (congrArg₂ List.cons v636T271
    (congrArg₂ List.cons v636T275
    (congrArg₂ List.cons v636T279
    (congrArg₂ List.cons v636T283
    (congrArg₂ List.cons v636T287
    (congrArg₂ List.cons v636T291
    (congrArg₂ List.cons v636T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 636 1200) 160 = 452367676870 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 636 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 636 1200).gammaMin ∧
        (recursiveAlphaBounds 636 1200).tauMax < (recursiveAlphaBounds 636 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v636R0
    (congrArg₂ List.cons v636R6
    (congrArg₂ List.cons v636R12
    (congrArg₂ List.cons v636R18
    (congrArg₂ List.cons v636R24
    (congrArg₂ List.cons v636R30
    (congrArg₂ List.cons v636R36
    (congrArg₂ List.cons v636R42
    (congrArg₂ List.cons v636R48
    (congrArg₂ List.cons v636R50
    (congrArg₂ List.cons v636R56
    (congrArg₂ List.cons v636R62
    (congrArg₂ List.cons v636R68
    (congrArg₂ List.cons v636R74
    (congrArg₂ List.cons v636R84
    (congrArg₂ List.cons v636R94
    (congrArg₂ List.cons v636R104
    (congrArg₂ List.cons v636R114
    (congrArg₂ List.cons v636R124
    (congrArg₂ List.cons v636R134
    (congrArg₂ List.cons v636R144
    (congrArg₂ List.cons v636R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 636 = ⟨340830391350, 452367676870, 1695404896470⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 636) ∨ 1200 ≤ 636 + 1) := by decide
    have hw : 4 * 1200 + 5 * 636 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 636, hc]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell637 : recursiveCertificateDataRange 1200 300 160 637 1 = ⟨337390595219, 452299911402, 1704747499172, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 637 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 637 - 3) (72 * 1200 * 300)) = 1407831851127 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 637 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 637 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v637T0
    (congrArg₂ List.cons v637T22
    (congrArg₂ List.cons v637T44
    (congrArg₂ List.cons v637T64
    (congrArg₂ List.cons v637T78
    (congrArg₂ List.cons v637T90
    (congrArg₂ List.cons v637T101
    (congrArg₂ List.cons v637T108
    (congrArg₂ List.cons v637T117
    (congrArg₂ List.cons v637T125
    (congrArg₂ List.cons v637T133
    (congrArg₂ List.cons v637T140
    (congrArg₂ List.cons v637T147
    (congrArg₂ List.cons v637T154
    (congrArg₂ List.cons v637T160
    (congrArg₂ List.cons v637T165
    (congrArg₂ List.cons v637T171
    (congrArg₂ List.cons v637T177
    (congrArg₂ List.cons v637T182
    (congrArg₂ List.cons v637T187
    (congrArg₂ List.cons v637T192
    (congrArg₂ List.cons v637T197
    (congrArg₂ List.cons v637T202
    (congrArg₂ List.cons v637T207
    (congrArg₂ List.cons v637T212
    (congrArg₂ List.cons v637T216
    (congrArg₂ List.cons v637T220
    (congrArg₂ List.cons v637T224
    (congrArg₂ List.cons v637T228
    (congrArg₂ List.cons v637T232
    (congrArg₂ List.cons v637T236
    (congrArg₂ List.cons v637T240
    (congrArg₂ List.cons v637T244
    (congrArg₂ List.cons v637T248
    (congrArg₂ List.cons v637T252
    (congrArg₂ List.cons v637T255
    (congrArg₂ List.cons v637T259
    (congrArg₂ List.cons v637T263
    (congrArg₂ List.cons v637T267
    (congrArg₂ List.cons v637T271
    (congrArg₂ List.cons v637T275
    (congrArg₂ List.cons v637T279
    (congrArg₂ List.cons v637T283
    (congrArg₂ List.cons v637T287
    (congrArg₂ List.cons v637T291
    (congrArg₂ List.cons v637T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 637 1200) 160 = 452299911402 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 637 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 637 1200).gammaMin ∧
        (recursiveAlphaBounds 637 1200).tauMax < (recursiveAlphaBounds 637 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v637R0
    (congrArg₂ List.cons v637R6
    (congrArg₂ List.cons v637R12
    (congrArg₂ List.cons v637R18
    (congrArg₂ List.cons v637R24
    (congrArg₂ List.cons v637R30
    (congrArg₂ List.cons v637R36
    (congrArg₂ List.cons v637R42
    (congrArg₂ List.cons v637R48
    (congrArg₂ List.cons v637R50
    (congrArg₂ List.cons v637R56
    (congrArg₂ List.cons v637R62
    (congrArg₂ List.cons v637R68
    (congrArg₂ List.cons v637R74
    (congrArg₂ List.cons v637R84
    (congrArg₂ List.cons v637R94
    (congrArg₂ List.cons v637R104
    (congrArg₂ List.cons v637R114
    (congrArg₂ List.cons v637R124
    (congrArg₂ List.cons v637R134
    (congrArg₂ List.cons v637R144
    (congrArg₂ List.cons v637R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 637 = ⟨337390595219, 452299911402, 1704747499172⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 637) ∨ 1200 ≤ 637 + 1) := by decide
    have hw : 4 * 1200 + 5 * 637 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 637, hc]
  rfl

end Grid624
