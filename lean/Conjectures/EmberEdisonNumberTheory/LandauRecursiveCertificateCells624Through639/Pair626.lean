import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C626T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C626T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C626T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C626T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C626T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C626R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C626R1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C627T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C627T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C627T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C627T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C627T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C627R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C627R1

open Landau
namespace Grid624

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell626 : recursiveCertificateDataRange 1200 300 160 626 1 = ⟨366881481262, 450993745016, 1599940729068, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 626 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 626 - 3) (72 * 1200 * 300)) = 1322113307621 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 626 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 626 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v626T0
    (congrArg₂ List.cons v626T22
    (congrArg₂ List.cons v626T44
    (congrArg₂ List.cons v626T64
    (congrArg₂ List.cons v626T78
    (congrArg₂ List.cons v626T90
    (congrArg₂ List.cons v626T101
    (congrArg₂ List.cons v626T108
    (congrArg₂ List.cons v626T117
    (congrArg₂ List.cons v626T125
    (congrArg₂ List.cons v626T133
    (congrArg₂ List.cons v626T140
    (congrArg₂ List.cons v626T147
    (congrArg₂ List.cons v626T154
    (congrArg₂ List.cons v626T160
    (congrArg₂ List.cons v626T165
    (congrArg₂ List.cons v626T171
    (congrArg₂ List.cons v626T177
    (congrArg₂ List.cons v626T182
    (congrArg₂ List.cons v626T187
    (congrArg₂ List.cons v626T192
    (congrArg₂ List.cons v626T197
    (congrArg₂ List.cons v626T202
    (congrArg₂ List.cons v626T207
    (congrArg₂ List.cons v626T212
    (congrArg₂ List.cons v626T216
    (congrArg₂ List.cons v626T220
    (congrArg₂ List.cons v626T224
    (congrArg₂ List.cons v626T228
    (congrArg₂ List.cons v626T232
    (congrArg₂ List.cons v626T236
    (congrArg₂ List.cons v626T240
    (congrArg₂ List.cons v626T244
    (congrArg₂ List.cons v626T248
    (congrArg₂ List.cons v626T252
    (congrArg₂ List.cons v626T255
    (congrArg₂ List.cons v626T259
    (congrArg₂ List.cons v626T263
    (congrArg₂ List.cons v626T267
    (congrArg₂ List.cons v626T271
    (congrArg₂ List.cons v626T275
    (congrArg₂ List.cons v626T279
    (congrArg₂ List.cons v626T283
    (congrArg₂ List.cons v626T287
    (congrArg₂ List.cons v626T291
    (congrArg₂ List.cons v626T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 626 1200) 160 = 450993745016 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 626 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 626 1200).gammaMin ∧
        (recursiveAlphaBounds 626 1200).tauMax < (recursiveAlphaBounds 626 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v626R0
    (congrArg₂ List.cons v626R6
    (congrArg₂ List.cons v626R12
    (congrArg₂ List.cons v626R18
    (congrArg₂ List.cons v626R24
    (congrArg₂ List.cons v626R30
    (congrArg₂ List.cons v626R36
    (congrArg₂ List.cons v626R42
    (congrArg₂ List.cons v626R48
    (congrArg₂ List.cons v626R50
    (congrArg₂ List.cons v626R56
    (congrArg₂ List.cons v626R62
    (congrArg₂ List.cons v626R68
    (congrArg₂ List.cons v626R74
    (congrArg₂ List.cons v626R84
    (congrArg₂ List.cons v626R94
    (congrArg₂ List.cons v626R104
    (congrArg₂ List.cons v626R114
    (congrArg₂ List.cons v626R124
    (congrArg₂ List.cons v626R134
    (congrArg₂ List.cons v626R144
    (congrArg₂ List.cons v626R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 626 = ⟨366881481262, 450993745016, 1599940729068⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 626) ∨ 1200 ≤ 626 + 1) := by decide
    have hw : 4 * 1200 + 5 * 626 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 626, hc]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell627 : recursiveCertificateDataRange 1200 300 160 627 1 = ⟨363701960626, 451023563643, 1608681007625, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 627 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 627 - 3) (72 * 1200 * 300)) = 1329259569049 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 627 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 627 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v627T0
    (congrArg₂ List.cons v627T22
    (congrArg₂ List.cons v627T44
    (congrArg₂ List.cons v627T64
    (congrArg₂ List.cons v627T78
    (congrArg₂ List.cons v627T90
    (congrArg₂ List.cons v627T101
    (congrArg₂ List.cons v627T108
    (congrArg₂ List.cons v627T117
    (congrArg₂ List.cons v627T125
    (congrArg₂ List.cons v627T133
    (congrArg₂ List.cons v627T140
    (congrArg₂ List.cons v627T147
    (congrArg₂ List.cons v627T154
    (congrArg₂ List.cons v627T160
    (congrArg₂ List.cons v627T165
    (congrArg₂ List.cons v627T171
    (congrArg₂ List.cons v627T177
    (congrArg₂ List.cons v627T182
    (congrArg₂ List.cons v627T187
    (congrArg₂ List.cons v627T192
    (congrArg₂ List.cons v627T197
    (congrArg₂ List.cons v627T202
    (congrArg₂ List.cons v627T207
    (congrArg₂ List.cons v627T212
    (congrArg₂ List.cons v627T216
    (congrArg₂ List.cons v627T220
    (congrArg₂ List.cons v627T224
    (congrArg₂ List.cons v627T228
    (congrArg₂ List.cons v627T232
    (congrArg₂ List.cons v627T236
    (congrArg₂ List.cons v627T240
    (congrArg₂ List.cons v627T244
    (congrArg₂ List.cons v627T248
    (congrArg₂ List.cons v627T252
    (congrArg₂ List.cons v627T255
    (congrArg₂ List.cons v627T259
    (congrArg₂ List.cons v627T263
    (congrArg₂ List.cons v627T267
    (congrArg₂ List.cons v627T271
    (congrArg₂ List.cons v627T275
    (congrArg₂ List.cons v627T279
    (congrArg₂ List.cons v627T283
    (congrArg₂ List.cons v627T287
    (congrArg₂ List.cons v627T291
    (congrArg₂ List.cons v627T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 627 1200) 160 = 451023563643 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 627 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 627 1200).gammaMin ∧
        (recursiveAlphaBounds 627 1200).tauMax < (recursiveAlphaBounds 627 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v627R0
    (congrArg₂ List.cons v627R6
    (congrArg₂ List.cons v627R12
    (congrArg₂ List.cons v627R18
    (congrArg₂ List.cons v627R24
    (congrArg₂ List.cons v627R30
    (congrArg₂ List.cons v627R36
    (congrArg₂ List.cons v627R42
    (congrArg₂ List.cons v627R48
    (congrArg₂ List.cons v627R50
    (congrArg₂ List.cons v627R56
    (congrArg₂ List.cons v627R62
    (congrArg₂ List.cons v627R68
    (congrArg₂ List.cons v627R74
    (congrArg₂ List.cons v627R84
    (congrArg₂ List.cons v627R94
    (congrArg₂ List.cons v627R104
    (congrArg₂ List.cons v627R114
    (congrArg₂ List.cons v627R124
    (congrArg₂ List.cons v627R134
    (congrArg₂ List.cons v627R144
    (congrArg₂ List.cons v627R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 627 = ⟨363701960626, 451023563643, 1608681007625⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 627) ∨ 1200 ≤ 627 + 1) := by decide
    have hw : 4 * 1200 + 5 * 627 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 627, hc]
  rfl

end Grid624
