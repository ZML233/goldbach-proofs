import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C634T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C634T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C634T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C634T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C634T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C634R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C634R1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C635T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C635T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C635T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C635T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C635T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C635R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C635R1

open Landau
namespace Grid624

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell634 : recursiveCertificateDataRange 1200 300 160 634 1 = ⟨345731727095, 452075072147, 1675406662623, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 634 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 634 - 3) (72 * 1200 * 300)) = 1383839390948 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 634 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 634 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v634T0
    (congrArg₂ List.cons v634T22
    (congrArg₂ List.cons v634T44
    (congrArg₂ List.cons v634T64
    (congrArg₂ List.cons v634T78
    (congrArg₂ List.cons v634T90
    (congrArg₂ List.cons v634T101
    (congrArg₂ List.cons v634T108
    (congrArg₂ List.cons v634T117
    (congrArg₂ List.cons v634T125
    (congrArg₂ List.cons v634T133
    (congrArg₂ List.cons v634T140
    (congrArg₂ List.cons v634T147
    (congrArg₂ List.cons v634T154
    (congrArg₂ List.cons v634T160
    (congrArg₂ List.cons v634T165
    (congrArg₂ List.cons v634T171
    (congrArg₂ List.cons v634T177
    (congrArg₂ List.cons v634T182
    (congrArg₂ List.cons v634T187
    (congrArg₂ List.cons v634T192
    (congrArg₂ List.cons v634T197
    (congrArg₂ List.cons v634T202
    (congrArg₂ List.cons v634T207
    (congrArg₂ List.cons v634T212
    (congrArg₂ List.cons v634T216
    (congrArg₂ List.cons v634T220
    (congrArg₂ List.cons v634T224
    (congrArg₂ List.cons v634T228
    (congrArg₂ List.cons v634T232
    (congrArg₂ List.cons v634T236
    (congrArg₂ List.cons v634T240
    (congrArg₂ List.cons v634T244
    (congrArg₂ List.cons v634T248
    (congrArg₂ List.cons v634T252
    (congrArg₂ List.cons v634T255
    (congrArg₂ List.cons v634T259
    (congrArg₂ List.cons v634T263
    (congrArg₂ List.cons v634T267
    (congrArg₂ List.cons v634T271
    (congrArg₂ List.cons v634T275
    (congrArg₂ List.cons v634T279
    (congrArg₂ List.cons v634T283
    (congrArg₂ List.cons v634T287
    (congrArg₂ List.cons v634T291
    (congrArg₂ List.cons v634T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 634 1200) 160 = 452075072147 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 634 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 634 1200).gammaMin ∧
        (recursiveAlphaBounds 634 1200).tauMax < (recursiveAlphaBounds 634 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v634R0
    (congrArg₂ List.cons v634R6
    (congrArg₂ List.cons v634R12
    (congrArg₂ List.cons v634R18
    (congrArg₂ List.cons v634R24
    (congrArg₂ List.cons v634R30
    (congrArg₂ List.cons v634R36
    (congrArg₂ List.cons v634R42
    (congrArg₂ List.cons v634R48
    (congrArg₂ List.cons v634R50
    (congrArg₂ List.cons v634R56
    (congrArg₂ List.cons v634R62
    (congrArg₂ List.cons v634R68
    (congrArg₂ List.cons v634R74
    (congrArg₂ List.cons v634R84
    (congrArg₂ List.cons v634R94
    (congrArg₂ List.cons v634R104
    (congrArg₂ List.cons v634R114
    (congrArg₂ List.cons v634R124
    (congrArg₂ List.cons v634R134
    (congrArg₂ List.cons v634R144
    (congrArg₂ List.cons v634R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 634 = ⟨345731727095, 452075072147, 1675406662623⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 634) ∨ 1200 ≤ 634 + 1) := by decide
    have hw : 4 * 1200 + 5 * 634 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 634, hc]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell635 : recursiveCertificateDataRange 1200 300 160 635 1 = ⟨342810260052, 452225855912, 1684891191785, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 635 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 635 - 3) (72 * 1200 * 300)) = 1391593528060 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 635 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 635 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v635T0
    (congrArg₂ List.cons v635T22
    (congrArg₂ List.cons v635T44
    (congrArg₂ List.cons v635T64
    (congrArg₂ List.cons v635T78
    (congrArg₂ List.cons v635T90
    (congrArg₂ List.cons v635T101
    (congrArg₂ List.cons v635T108
    (congrArg₂ List.cons v635T117
    (congrArg₂ List.cons v635T125
    (congrArg₂ List.cons v635T133
    (congrArg₂ List.cons v635T140
    (congrArg₂ List.cons v635T147
    (congrArg₂ List.cons v635T154
    (congrArg₂ List.cons v635T160
    (congrArg₂ List.cons v635T165
    (congrArg₂ List.cons v635T171
    (congrArg₂ List.cons v635T177
    (congrArg₂ List.cons v635T182
    (congrArg₂ List.cons v635T187
    (congrArg₂ List.cons v635T192
    (congrArg₂ List.cons v635T197
    (congrArg₂ List.cons v635T202
    (congrArg₂ List.cons v635T207
    (congrArg₂ List.cons v635T212
    (congrArg₂ List.cons v635T216
    (congrArg₂ List.cons v635T220
    (congrArg₂ List.cons v635T224
    (congrArg₂ List.cons v635T228
    (congrArg₂ List.cons v635T232
    (congrArg₂ List.cons v635T236
    (congrArg₂ List.cons v635T240
    (congrArg₂ List.cons v635T244
    (congrArg₂ List.cons v635T248
    (congrArg₂ List.cons v635T252
    (congrArg₂ List.cons v635T255
    (congrArg₂ List.cons v635T259
    (congrArg₂ List.cons v635T263
    (congrArg₂ List.cons v635T267
    (congrArg₂ List.cons v635T271
    (congrArg₂ List.cons v635T275
    (congrArg₂ List.cons v635T279
    (congrArg₂ List.cons v635T283
    (congrArg₂ List.cons v635T287
    (congrArg₂ List.cons v635T291
    (congrArg₂ List.cons v635T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 635 1200) 160 = 452225855912 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 635 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 635 1200).gammaMin ∧
        (recursiveAlphaBounds 635 1200).tauMax < (recursiveAlphaBounds 635 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v635R0
    (congrArg₂ List.cons v635R6
    (congrArg₂ List.cons v635R12
    (congrArg₂ List.cons v635R18
    (congrArg₂ List.cons v635R24
    (congrArg₂ List.cons v635R30
    (congrArg₂ List.cons v635R36
    (congrArg₂ List.cons v635R42
    (congrArg₂ List.cons v635R48
    (congrArg₂ List.cons v635R50
    (congrArg₂ List.cons v635R56
    (congrArg₂ List.cons v635R62
    (congrArg₂ List.cons v635R68
    (congrArg₂ List.cons v635R74
    (congrArg₂ List.cons v635R84
    (congrArg₂ List.cons v635R94
    (congrArg₂ List.cons v635R104
    (congrArg₂ List.cons v635R114
    (congrArg₂ List.cons v635R124
    (congrArg₂ List.cons v635R134
    (congrArg₂ List.cons v635R144
    (congrArg₂ List.cons v635R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 635 = ⟨342810260052, 452225855912, 1684891191785⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 635) ∨ 1200 ≤ 635 + 1) := by decide
    have hw : 4 * 1200 + 5 * 635 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 635, hc]
  rfl

end Grid624
