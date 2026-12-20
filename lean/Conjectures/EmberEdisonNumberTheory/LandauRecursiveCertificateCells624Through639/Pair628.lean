import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C628T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C628T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C628T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C628T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C628T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C628R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C628R1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C629T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C629T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C629T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C629T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C629T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C629R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C629R1

open Landau
namespace Grid624

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell628 : recursiveCertificateDataRange 1200 300 160 628 1 = ⟨360616697607, 451178307462, 1617464450030, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 628 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 628 - 3) (72 * 1200 * 300)) = 1336440674802 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 628 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 628 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v628T0
    (congrArg₂ List.cons v628T22
    (congrArg₂ List.cons v628T44
    (congrArg₂ List.cons v628T64
    (congrArg₂ List.cons v628T78
    (congrArg₂ List.cons v628T90
    (congrArg₂ List.cons v628T101
    (congrArg₂ List.cons v628T108
    (congrArg₂ List.cons v628T117
    (congrArg₂ List.cons v628T125
    (congrArg₂ List.cons v628T133
    (congrArg₂ List.cons v628T140
    (congrArg₂ List.cons v628T147
    (congrArg₂ List.cons v628T154
    (congrArg₂ List.cons v628T160
    (congrArg₂ List.cons v628T165
    (congrArg₂ List.cons v628T171
    (congrArg₂ List.cons v628T177
    (congrArg₂ List.cons v628T182
    (congrArg₂ List.cons v628T187
    (congrArg₂ List.cons v628T192
    (congrArg₂ List.cons v628T197
    (congrArg₂ List.cons v628T202
    (congrArg₂ List.cons v628T207
    (congrArg₂ List.cons v628T212
    (congrArg₂ List.cons v628T216
    (congrArg₂ List.cons v628T220
    (congrArg₂ List.cons v628T224
    (congrArg₂ List.cons v628T228
    (congrArg₂ List.cons v628T232
    (congrArg₂ List.cons v628T236
    (congrArg₂ List.cons v628T240
    (congrArg₂ List.cons v628T244
    (congrArg₂ List.cons v628T248
    (congrArg₂ List.cons v628T252
    (congrArg₂ List.cons v628T255
    (congrArg₂ List.cons v628T259
    (congrArg₂ List.cons v628T263
    (congrArg₂ List.cons v628T267
    (congrArg₂ List.cons v628T271
    (congrArg₂ List.cons v628T275
    (congrArg₂ List.cons v628T279
    (congrArg₂ List.cons v628T283
    (congrArg₂ List.cons v628T287
    (congrArg₂ List.cons v628T291
    (congrArg₂ List.cons v628T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 628 1200) 160 = 451178307462 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 628 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 628 1200).gammaMin ∧
        (recursiveAlphaBounds 628 1200).tauMax < (recursiveAlphaBounds 628 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v628R0
    (congrArg₂ List.cons v628R6
    (congrArg₂ List.cons v628R12
    (congrArg₂ List.cons v628R18
    (congrArg₂ List.cons v628R24
    (congrArg₂ List.cons v628R30
    (congrArg₂ List.cons v628R36
    (congrArg₂ List.cons v628R42
    (congrArg₂ List.cons v628R48
    (congrArg₂ List.cons v628R50
    (congrArg₂ List.cons v628R56
    (congrArg₂ List.cons v628R62
    (congrArg₂ List.cons v628R68
    (congrArg₂ List.cons v628R74
    (congrArg₂ List.cons v628R84
    (congrArg₂ List.cons v628R94
    (congrArg₂ List.cons v628R104
    (congrArg₂ List.cons v628R114
    (congrArg₂ List.cons v628R124
    (congrArg₂ List.cons v628R134
    (congrArg₂ List.cons v628R144
    (congrArg₂ List.cons v628R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 628 = ⟨360616697607, 451178307462, 1617464450030⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 628) ∨ 1200 ≤ 628 + 1) := by decide
    have hw : 4 * 1200 + 5 * 628 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 628, hc]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell629 : recursiveCertificateDataRange 1200 300 160 629 1 = ⟨358662511050, 451256218249, 1627530212604, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 629 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 629 - 3) (72 * 1200 * 300)) = 1344680421224 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 629 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 629 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v629T0
    (congrArg₂ List.cons v629T22
    (congrArg₂ List.cons v629T44
    (congrArg₂ List.cons v629T64
    (congrArg₂ List.cons v629T78
    (congrArg₂ List.cons v629T90
    (congrArg₂ List.cons v629T101
    (congrArg₂ List.cons v629T108
    (congrArg₂ List.cons v629T117
    (congrArg₂ List.cons v629T125
    (congrArg₂ List.cons v629T133
    (congrArg₂ List.cons v629T140
    (congrArg₂ List.cons v629T147
    (congrArg₂ List.cons v629T154
    (congrArg₂ List.cons v629T160
    (congrArg₂ List.cons v629T165
    (congrArg₂ List.cons v629T171
    (congrArg₂ List.cons v629T177
    (congrArg₂ List.cons v629T182
    (congrArg₂ List.cons v629T187
    (congrArg₂ List.cons v629T192
    (congrArg₂ List.cons v629T197
    (congrArg₂ List.cons v629T202
    (congrArg₂ List.cons v629T207
    (congrArg₂ List.cons v629T212
    (congrArg₂ List.cons v629T216
    (congrArg₂ List.cons v629T220
    (congrArg₂ List.cons v629T224
    (congrArg₂ List.cons v629T228
    (congrArg₂ List.cons v629T232
    (congrArg₂ List.cons v629T236
    (congrArg₂ List.cons v629T240
    (congrArg₂ List.cons v629T244
    (congrArg₂ List.cons v629T248
    (congrArg₂ List.cons v629T252
    (congrArg₂ List.cons v629T255
    (congrArg₂ List.cons v629T259
    (congrArg₂ List.cons v629T263
    (congrArg₂ List.cons v629T267
    (congrArg₂ List.cons v629T271
    (congrArg₂ List.cons v629T275
    (congrArg₂ List.cons v629T279
    (congrArg₂ List.cons v629T283
    (congrArg₂ List.cons v629T287
    (congrArg₂ List.cons v629T291
    (congrArg₂ List.cons v629T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 629 1200) 160 = 451256218249 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 629 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 629 1200).gammaMin ∧
        (recursiveAlphaBounds 629 1200).tauMax < (recursiveAlphaBounds 629 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v629R0
    (congrArg₂ List.cons v629R6
    (congrArg₂ List.cons v629R12
    (congrArg₂ List.cons v629R18
    (congrArg₂ List.cons v629R24
    (congrArg₂ List.cons v629R30
    (congrArg₂ List.cons v629R36
    (congrArg₂ List.cons v629R42
    (congrArg₂ List.cons v629R48
    (congrArg₂ List.cons v629R50
    (congrArg₂ List.cons v629R56
    (congrArg₂ List.cons v629R62
    (congrArg₂ List.cons v629R68
    (congrArg₂ List.cons v629R74
    (congrArg₂ List.cons v629R84
    (congrArg₂ List.cons v629R94
    (congrArg₂ List.cons v629R104
    (congrArg₂ List.cons v629R114
    (congrArg₂ List.cons v629R124
    (congrArg₂ List.cons v629R134
    (congrArg₂ List.cons v629R144
    (congrArg₂ List.cons v629R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 629 = ⟨358662511050, 451256218249, 1627530212604⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 629) ∨ 1200 ≤ 629 + 1) := by decide
    have hw : 4 * 1200 + 5 * 629 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 629, hc]
  rfl

end Grid624
