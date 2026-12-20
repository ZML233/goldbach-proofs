import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C632T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C632T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C632T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C632T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C632T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C632R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C632R1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C633T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C633T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C633T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C633T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C633T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C633R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C633R1

open Landau
namespace Grid624

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell632 : recursiveCertificateDataRange 1200 300 160 632 1 = ⟨350782328093, 451727226934, 1655924930196, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 632 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 632 - 3) (72 * 1200 * 300)) = 1367904944633 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 632 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 632 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v632T0
    (congrArg₂ List.cons v632T22
    (congrArg₂ List.cons v632T44
    (congrArg₂ List.cons v632T64
    (congrArg₂ List.cons v632T78
    (congrArg₂ List.cons v632T90
    (congrArg₂ List.cons v632T101
    (congrArg₂ List.cons v632T108
    (congrArg₂ List.cons v632T117
    (congrArg₂ List.cons v632T125
    (congrArg₂ List.cons v632T133
    (congrArg₂ List.cons v632T140
    (congrArg₂ List.cons v632T147
    (congrArg₂ List.cons v632T154
    (congrArg₂ List.cons v632T160
    (congrArg₂ List.cons v632T165
    (congrArg₂ List.cons v632T171
    (congrArg₂ List.cons v632T177
    (congrArg₂ List.cons v632T182
    (congrArg₂ List.cons v632T187
    (congrArg₂ List.cons v632T192
    (congrArg₂ List.cons v632T197
    (congrArg₂ List.cons v632T202
    (congrArg₂ List.cons v632T207
    (congrArg₂ List.cons v632T212
    (congrArg₂ List.cons v632T216
    (congrArg₂ List.cons v632T220
    (congrArg₂ List.cons v632T224
    (congrArg₂ List.cons v632T228
    (congrArg₂ List.cons v632T232
    (congrArg₂ List.cons v632T236
    (congrArg₂ List.cons v632T240
    (congrArg₂ List.cons v632T244
    (congrArg₂ List.cons v632T248
    (congrArg₂ List.cons v632T252
    (congrArg₂ List.cons v632T255
    (congrArg₂ List.cons v632T259
    (congrArg₂ List.cons v632T263
    (congrArg₂ List.cons v632T267
    (congrArg₂ List.cons v632T271
    (congrArg₂ List.cons v632T275
    (congrArg₂ List.cons v632T279
    (congrArg₂ List.cons v632T283
    (congrArg₂ List.cons v632T287
    (congrArg₂ List.cons v632T291
    (congrArg₂ List.cons v632T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 632 1200) 160 = 451727226934 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 632 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 632 1200).gammaMin ∧
        (recursiveAlphaBounds 632 1200).tauMax < (recursiveAlphaBounds 632 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v632R0
    (congrArg₂ List.cons v632R6
    (congrArg₂ List.cons v632R12
    (congrArg₂ List.cons v632R18
    (congrArg₂ List.cons v632R24
    (congrArg₂ List.cons v632R30
    (congrArg₂ List.cons v632R36
    (congrArg₂ List.cons v632R42
    (congrArg₂ List.cons v632R48
    (congrArg₂ List.cons v632R50
    (congrArg₂ List.cons v632R56
    (congrArg₂ List.cons v632R62
    (congrArg₂ List.cons v632R68
    (congrArg₂ List.cons v632R74
    (congrArg₂ List.cons v632R84
    (congrArg₂ List.cons v632R94
    (congrArg₂ List.cons v632R104
    (congrArg₂ List.cons v632R114
    (congrArg₂ List.cons v632R124
    (congrArg₂ List.cons v632R134
    (congrArg₂ List.cons v632R144
    (congrArg₂ List.cons v632R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 632 = ⟨350782328093, 451727226934, 1655924930196⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 632) ∨ 1200 ≤ 632 + 1) := by decide
    have hw : 4 * 1200 + 5 * 632 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 632, hc]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell633 : recursiveCertificateDataRange 1200 300 160 633 1 = ⟨347621340272, 451868257090, 1665024308649, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 633 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 633 - 3) (72 * 1200 * 300)) = 1375342743335 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 633 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 633 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v633T0
    (congrArg₂ List.cons v633T22
    (congrArg₂ List.cons v633T44
    (congrArg₂ List.cons v633T64
    (congrArg₂ List.cons v633T78
    (congrArg₂ List.cons v633T90
    (congrArg₂ List.cons v633T101
    (congrArg₂ List.cons v633T108
    (congrArg₂ List.cons v633T117
    (congrArg₂ List.cons v633T125
    (congrArg₂ List.cons v633T133
    (congrArg₂ List.cons v633T140
    (congrArg₂ List.cons v633T147
    (congrArg₂ List.cons v633T154
    (congrArg₂ List.cons v633T160
    (congrArg₂ List.cons v633T165
    (congrArg₂ List.cons v633T171
    (congrArg₂ List.cons v633T177
    (congrArg₂ List.cons v633T182
    (congrArg₂ List.cons v633T187
    (congrArg₂ List.cons v633T192
    (congrArg₂ List.cons v633T197
    (congrArg₂ List.cons v633T202
    (congrArg₂ List.cons v633T207
    (congrArg₂ List.cons v633T212
    (congrArg₂ List.cons v633T216
    (congrArg₂ List.cons v633T220
    (congrArg₂ List.cons v633T224
    (congrArg₂ List.cons v633T228
    (congrArg₂ List.cons v633T232
    (congrArg₂ List.cons v633T236
    (congrArg₂ List.cons v633T240
    (congrArg₂ List.cons v633T244
    (congrArg₂ List.cons v633T248
    (congrArg₂ List.cons v633T252
    (congrArg₂ List.cons v633T255
    (congrArg₂ List.cons v633T259
    (congrArg₂ List.cons v633T263
    (congrArg₂ List.cons v633T267
    (congrArg₂ List.cons v633T271
    (congrArg₂ List.cons v633T275
    (congrArg₂ List.cons v633T279
    (congrArg₂ List.cons v633T283
    (congrArg₂ List.cons v633T287
    (congrArg₂ List.cons v633T291
    (congrArg₂ List.cons v633T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 633 1200) 160 = 451868257090 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 633 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 633 1200).gammaMin ∧
        (recursiveAlphaBounds 633 1200).tauMax < (recursiveAlphaBounds 633 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v633R0
    (congrArg₂ List.cons v633R6
    (congrArg₂ List.cons v633R12
    (congrArg₂ List.cons v633R18
    (congrArg₂ List.cons v633R24
    (congrArg₂ List.cons v633R30
    (congrArg₂ List.cons v633R36
    (congrArg₂ List.cons v633R42
    (congrArg₂ List.cons v633R48
    (congrArg₂ List.cons v633R50
    (congrArg₂ List.cons v633R56
    (congrArg₂ List.cons v633R62
    (congrArg₂ List.cons v633R68
    (congrArg₂ List.cons v633R74
    (congrArg₂ List.cons v633R84
    (congrArg₂ List.cons v633R94
    (congrArg₂ List.cons v633R104
    (congrArg₂ List.cons v633R114
    (congrArg₂ List.cons v633R124
    (congrArg₂ List.cons v633R134
    (congrArg₂ List.cons v633R144
    (congrArg₂ List.cons v633R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 633 = ⟨347621340272, 451868257090, 1665024308649⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 633) ∨ 1200 ≤ 633 + 1) := by decide
    have hw : 4 * 1200 + 5 * 633 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 633, hc]
  rfl

end Grid624
