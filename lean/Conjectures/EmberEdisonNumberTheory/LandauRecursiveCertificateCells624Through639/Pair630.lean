import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C630T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C630T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C630T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C630T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C630T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C630R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C630R1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C631T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C631T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C631T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C631T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C631T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C631R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C631R1

open Landau
namespace Grid624

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell630 : recursiveCertificateDataRange 1200 300 160 630 1 = ⟨355810945126, 451410421580, 1636697297392, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 630 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 630 - 3) (72 * 1200 * 300)) = 1352176768931 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 630 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 630 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v630T0
    (congrArg₂ List.cons v630T22
    (congrArg₂ List.cons v630T44
    (congrArg₂ List.cons v630T64
    (congrArg₂ List.cons v630T78
    (congrArg₂ List.cons v630T90
    (congrArg₂ List.cons v630T101
    (congrArg₂ List.cons v630T108
    (congrArg₂ List.cons v630T117
    (congrArg₂ List.cons v630T125
    (congrArg₂ List.cons v630T133
    (congrArg₂ List.cons v630T140
    (congrArg₂ List.cons v630T147
    (congrArg₂ List.cons v630T154
    (congrArg₂ List.cons v630T160
    (congrArg₂ List.cons v630T165
    (congrArg₂ List.cons v630T171
    (congrArg₂ List.cons v630T177
    (congrArg₂ List.cons v630T182
    (congrArg₂ List.cons v630T187
    (congrArg₂ List.cons v630T192
    (congrArg₂ List.cons v630T197
    (congrArg₂ List.cons v630T202
    (congrArg₂ List.cons v630T207
    (congrArg₂ List.cons v630T212
    (congrArg₂ List.cons v630T216
    (congrArg₂ List.cons v630T220
    (congrArg₂ List.cons v630T224
    (congrArg₂ List.cons v630T228
    (congrArg₂ List.cons v630T232
    (congrArg₂ List.cons v630T236
    (congrArg₂ List.cons v630T240
    (congrArg₂ List.cons v630T244
    (congrArg₂ List.cons v630T248
    (congrArg₂ List.cons v630T252
    (congrArg₂ List.cons v630T255
    (congrArg₂ List.cons v630T259
    (congrArg₂ List.cons v630T263
    (congrArg₂ List.cons v630T267
    (congrArg₂ List.cons v630T271
    (congrArg₂ List.cons v630T275
    (congrArg₂ List.cons v630T279
    (congrArg₂ List.cons v630T283
    (congrArg₂ List.cons v630T287
    (congrArg₂ List.cons v630T291
    (congrArg₂ List.cons v630T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 630 1200) 160 = 451410421580 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 630 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 630 1200).gammaMin ∧
        (recursiveAlphaBounds 630 1200).tauMax < (recursiveAlphaBounds 630 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v630R0
    (congrArg₂ List.cons v630R6
    (congrArg₂ List.cons v630R12
    (congrArg₂ List.cons v630R18
    (congrArg₂ List.cons v630R24
    (congrArg₂ List.cons v630R30
    (congrArg₂ List.cons v630R36
    (congrArg₂ List.cons v630R42
    (congrArg₂ List.cons v630R48
    (congrArg₂ List.cons v630R50
    (congrArg₂ List.cons v630R56
    (congrArg₂ List.cons v630R62
    (congrArg₂ List.cons v630R68
    (congrArg₂ List.cons v630R74
    (congrArg₂ List.cons v630R84
    (congrArg₂ List.cons v630R94
    (congrArg₂ List.cons v630R104
    (congrArg₂ List.cons v630R114
    (congrArg₂ List.cons v630R124
    (congrArg₂ List.cons v630R134
    (congrArg₂ List.cons v630R144
    (congrArg₂ List.cons v630R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 630 = ⟨355810945126, 451410421580, 1636697297392⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 630) ∨ 1200 ≤ 630 + 1) := by decide
    have hw : 4 * 1200 + 5 * 630 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 630, hc]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell631 : recursiveCertificateDataRange 1200 300 160 631 1 = ⟨353859460257, 451497035828, 1646907636369, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 631 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 631 - 3) (72 * 1200 * 300)) = 1360534103822 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 631 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 631 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v631T0
    (congrArg₂ List.cons v631T22
    (congrArg₂ List.cons v631T44
    (congrArg₂ List.cons v631T64
    (congrArg₂ List.cons v631T78
    (congrArg₂ List.cons v631T90
    (congrArg₂ List.cons v631T101
    (congrArg₂ List.cons v631T108
    (congrArg₂ List.cons v631T117
    (congrArg₂ List.cons v631T125
    (congrArg₂ List.cons v631T133
    (congrArg₂ List.cons v631T140
    (congrArg₂ List.cons v631T147
    (congrArg₂ List.cons v631T154
    (congrArg₂ List.cons v631T160
    (congrArg₂ List.cons v631T165
    (congrArg₂ List.cons v631T171
    (congrArg₂ List.cons v631T177
    (congrArg₂ List.cons v631T182
    (congrArg₂ List.cons v631T187
    (congrArg₂ List.cons v631T192
    (congrArg₂ List.cons v631T197
    (congrArg₂ List.cons v631T202
    (congrArg₂ List.cons v631T207
    (congrArg₂ List.cons v631T212
    (congrArg₂ List.cons v631T216
    (congrArg₂ List.cons v631T220
    (congrArg₂ List.cons v631T224
    (congrArg₂ List.cons v631T228
    (congrArg₂ List.cons v631T232
    (congrArg₂ List.cons v631T236
    (congrArg₂ List.cons v631T240
    (congrArg₂ List.cons v631T244
    (congrArg₂ List.cons v631T248
    (congrArg₂ List.cons v631T252
    (congrArg₂ List.cons v631T255
    (congrArg₂ List.cons v631T259
    (congrArg₂ List.cons v631T263
    (congrArg₂ List.cons v631T267
    (congrArg₂ List.cons v631T271
    (congrArg₂ List.cons v631T275
    (congrArg₂ List.cons v631T279
    (congrArg₂ List.cons v631T283
    (congrArg₂ List.cons v631T287
    (congrArg₂ List.cons v631T291
    (congrArg₂ List.cons v631T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 631 1200) 160 = 451497035828 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 631 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 631 1200).gammaMin ∧
        (recursiveAlphaBounds 631 1200).tauMax < (recursiveAlphaBounds 631 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v631R0
    (congrArg₂ List.cons v631R6
    (congrArg₂ List.cons v631R12
    (congrArg₂ List.cons v631R18
    (congrArg₂ List.cons v631R24
    (congrArg₂ List.cons v631R30
    (congrArg₂ List.cons v631R36
    (congrArg₂ List.cons v631R42
    (congrArg₂ List.cons v631R48
    (congrArg₂ List.cons v631R50
    (congrArg₂ List.cons v631R56
    (congrArg₂ List.cons v631R62
    (congrArg₂ List.cons v631R68
    (congrArg₂ List.cons v631R74
    (congrArg₂ List.cons v631R84
    (congrArg₂ List.cons v631R94
    (congrArg₂ List.cons v631R104
    (congrArg₂ List.cons v631R114
    (congrArg₂ List.cons v631R124
    (congrArg₂ List.cons v631R134
    (congrArg₂ List.cons v631R144
    (congrArg₂ List.cons v631R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 631 = ⟨353859460257, 451497035828, 1646907636369⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 631) ∨ 1200 ≤ 631 + 1) := by decide
    have hw : 4 * 1200 + 5 * 631 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 631, hc]
  rfl

end Grid624
