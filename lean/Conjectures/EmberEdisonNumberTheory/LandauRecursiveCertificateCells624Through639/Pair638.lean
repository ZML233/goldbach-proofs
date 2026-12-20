import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C638T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C638T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C638T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C638T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C638T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C638R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C638R1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C639T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C639T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C639T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C639T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C639T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C639R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C639R1

open Landau
namespace Grid624

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell638 : recursiveCertificateDataRange 1200 300 160 638 1 = ⟨334181904763, 452495760494, 1714137460339, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 638 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 638 - 3) (72 * 1200 * 300)) = 1415505185738 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 638 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 638 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v638T0
    (congrArg₂ List.cons v638T22
    (congrArg₂ List.cons v638T44
    (congrArg₂ List.cons v638T64
    (congrArg₂ List.cons v638T78
    (congrArg₂ List.cons v638T90
    (congrArg₂ List.cons v638T101
    (congrArg₂ List.cons v638T108
    (congrArg₂ List.cons v638T117
    (congrArg₂ List.cons v638T125
    (congrArg₂ List.cons v638T133
    (congrArg₂ List.cons v638T140
    (congrArg₂ List.cons v638T147
    (congrArg₂ List.cons v638T154
    (congrArg₂ List.cons v638T160
    (congrArg₂ List.cons v638T165
    (congrArg₂ List.cons v638T171
    (congrArg₂ List.cons v638T177
    (congrArg₂ List.cons v638T182
    (congrArg₂ List.cons v638T187
    (congrArg₂ List.cons v638T192
    (congrArg₂ List.cons v638T197
    (congrArg₂ List.cons v638T202
    (congrArg₂ List.cons v638T207
    (congrArg₂ List.cons v638T212
    (congrArg₂ List.cons v638T216
    (congrArg₂ List.cons v638T220
    (congrArg₂ List.cons v638T224
    (congrArg₂ List.cons v638T228
    (congrArg₂ List.cons v638T232
    (congrArg₂ List.cons v638T236
    (congrArg₂ List.cons v638T240
    (congrArg₂ List.cons v638T244
    (congrArg₂ List.cons v638T248
    (congrArg₂ List.cons v638T252
    (congrArg₂ List.cons v638T255
    (congrArg₂ List.cons v638T259
    (congrArg₂ List.cons v638T263
    (congrArg₂ List.cons v638T267
    (congrArg₂ List.cons v638T271
    (congrArg₂ List.cons v638T275
    (congrArg₂ List.cons v638T279
    (congrArg₂ List.cons v638T283
    (congrArg₂ List.cons v638T287
    (congrArg₂ List.cons v638T291
    (congrArg₂ List.cons v638T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 638 1200) 160 = 452495760494 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 638 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 638 1200).gammaMin ∧
        (recursiveAlphaBounds 638 1200).tauMax < (recursiveAlphaBounds 638 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v638R0
    (congrArg₂ List.cons v638R6
    (congrArg₂ List.cons v638R12
    (congrArg₂ List.cons v638R18
    (congrArg₂ List.cons v638R24
    (congrArg₂ List.cons v638R30
    (congrArg₂ List.cons v638R36
    (congrArg₂ List.cons v638R42
    (congrArg₂ List.cons v638R48
    (congrArg₂ List.cons v638R50
    (congrArg₂ List.cons v638R56
    (congrArg₂ List.cons v638R62
    (congrArg₂ List.cons v638R68
    (congrArg₂ List.cons v638R74
    (congrArg₂ List.cons v638R84
    (congrArg₂ List.cons v638R94
    (congrArg₂ List.cons v638R104
    (congrArg₂ List.cons v638R114
    (congrArg₂ List.cons v638R124
    (congrArg₂ List.cons v638R134
    (congrArg₂ List.cons v638R144
    (congrArg₂ List.cons v638R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 638 = ⟨334181904763, 452495760494, 1714137460339⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 638) ∨ 1200 ≤ 638 + 1) := by decide
    have hw : 4 * 1200 + 5 * 638 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 638, hc]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell639 : recursiveCertificateDataRange 1200 300 160 639 1 = ⟨332244735477, 452705197677, 1724865857214, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 639 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 639 - 3) (72 * 1200 * 300)) = 1424282834102 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 639 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 639 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v639T0
    (congrArg₂ List.cons v639T22
    (congrArg₂ List.cons v639T44
    (congrArg₂ List.cons v639T64
    (congrArg₂ List.cons v639T78
    (congrArg₂ List.cons v639T90
    (congrArg₂ List.cons v639T101
    (congrArg₂ List.cons v639T108
    (congrArg₂ List.cons v639T117
    (congrArg₂ List.cons v639T125
    (congrArg₂ List.cons v639T133
    (congrArg₂ List.cons v639T140
    (congrArg₂ List.cons v639T147
    (congrArg₂ List.cons v639T154
    (congrArg₂ List.cons v639T160
    (congrArg₂ List.cons v639T165
    (congrArg₂ List.cons v639T171
    (congrArg₂ List.cons v639T177
    (congrArg₂ List.cons v639T182
    (congrArg₂ List.cons v639T187
    (congrArg₂ List.cons v639T192
    (congrArg₂ List.cons v639T197
    (congrArg₂ List.cons v639T202
    (congrArg₂ List.cons v639T207
    (congrArg₂ List.cons v639T212
    (congrArg₂ List.cons v639T216
    (congrArg₂ List.cons v639T220
    (congrArg₂ List.cons v639T224
    (congrArg₂ List.cons v639T228
    (congrArg₂ List.cons v639T232
    (congrArg₂ List.cons v639T236
    (congrArg₂ List.cons v639T240
    (congrArg₂ List.cons v639T244
    (congrArg₂ List.cons v639T248
    (congrArg₂ List.cons v639T252
    (congrArg₂ List.cons v639T255
    (congrArg₂ List.cons v639T259
    (congrArg₂ List.cons v639T263
    (congrArg₂ List.cons v639T267
    (congrArg₂ List.cons v639T271
    (congrArg₂ List.cons v639T275
    (congrArg₂ List.cons v639T279
    (congrArg₂ List.cons v639T283
    (congrArg₂ List.cons v639T287
    (congrArg₂ List.cons v639T291
    (congrArg₂ List.cons v639T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 639 1200) 160 = 452705197677 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 639 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 639 1200).gammaMin ∧
        (recursiveAlphaBounds 639 1200).tauMax < (recursiveAlphaBounds 639 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v639R0
    (congrArg₂ List.cons v639R6
    (congrArg₂ List.cons v639R12
    (congrArg₂ List.cons v639R18
    (congrArg₂ List.cons v639R24
    (congrArg₂ List.cons v639R30
    (congrArg₂ List.cons v639R36
    (congrArg₂ List.cons v639R42
    (congrArg₂ List.cons v639R48
    (congrArg₂ List.cons v639R50
    (congrArg₂ List.cons v639R56
    (congrArg₂ List.cons v639R62
    (congrArg₂ List.cons v639R68
    (congrArg₂ List.cons v639R74
    (congrArg₂ List.cons v639R84
    (congrArg₂ List.cons v639R94
    (congrArg₂ List.cons v639R104
    (congrArg₂ List.cons v639R114
    (congrArg₂ List.cons v639R124
    (congrArg₂ List.cons v639R134
    (congrArg₂ List.cons v639R144
    (congrArg₂ List.cons v639R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 639 = ⟨332244735477, 452705197677, 1724865857214⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 639) ∨ 1200 ≤ 639 + 1) := by decide
    have hw : 4 * 1200 + 5 * 639 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 639, hc]
  rfl

end Grid624
