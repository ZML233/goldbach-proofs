import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C624T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C624T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C624T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C624T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C624T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C624R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C624R1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C625T0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C625T1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C625T2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C625T3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C625T4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C625R0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells624Through639.C625R1

open Landau
namespace Grid624

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell624 : recursiveCertificateDataRange 1200 300 160 624 1 = ⟨371613242584, 450798076649, 1581188129418, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 624 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 624 - 3) (72 * 1200 * 300)) = 1306767049106 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 624 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 624 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v624T0
    (congrArg₂ List.cons v624T22
    (congrArg₂ List.cons v624T44
    (congrArg₂ List.cons v624T64
    (congrArg₂ List.cons v624T78
    (congrArg₂ List.cons v624T90
    (congrArg₂ List.cons v624T101
    (congrArg₂ List.cons v624T108
    (congrArg₂ List.cons v624T117
    (congrArg₂ List.cons v624T125
    (congrArg₂ List.cons v624T133
    (congrArg₂ List.cons v624T140
    (congrArg₂ List.cons v624T147
    (congrArg₂ List.cons v624T154
    (congrArg₂ List.cons v624T160
    (congrArg₂ List.cons v624T165
    (congrArg₂ List.cons v624T171
    (congrArg₂ List.cons v624T177
    (congrArg₂ List.cons v624T182
    (congrArg₂ List.cons v624T187
    (congrArg₂ List.cons v624T192
    (congrArg₂ List.cons v624T197
    (congrArg₂ List.cons v624T202
    (congrArg₂ List.cons v624T207
    (congrArg₂ List.cons v624T212
    (congrArg₂ List.cons v624T216
    (congrArg₂ List.cons v624T220
    (congrArg₂ List.cons v624T224
    (congrArg₂ List.cons v624T228
    (congrArg₂ List.cons v624T232
    (congrArg₂ List.cons v624T236
    (congrArg₂ List.cons v624T240
    (congrArg₂ List.cons v624T244
    (congrArg₂ List.cons v624T248
    (congrArg₂ List.cons v624T252
    (congrArg₂ List.cons v624T255
    (congrArg₂ List.cons v624T259
    (congrArg₂ List.cons v624T263
    (congrArg₂ List.cons v624T267
    (congrArg₂ List.cons v624T271
    (congrArg₂ List.cons v624T275
    (congrArg₂ List.cons v624T279
    (congrArg₂ List.cons v624T283
    (congrArg₂ List.cons v624T287
    (congrArg₂ List.cons v624T291
    (congrArg₂ List.cons v624T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 624 1200) 160 = 450798076649 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 624 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 624 1200).gammaMin ∧
        (recursiveAlphaBounds 624 1200).tauMax < (recursiveAlphaBounds 624 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v624R0
    (congrArg₂ List.cons v624R6
    (congrArg₂ List.cons v624R12
    (congrArg₂ List.cons v624R18
    (congrArg₂ List.cons v624R24
    (congrArg₂ List.cons v624R30
    (congrArg₂ List.cons v624R36
    (congrArg₂ List.cons v624R42
    (congrArg₂ List.cons v624R48
    (congrArg₂ List.cons v624R50
    (congrArg₂ List.cons v624R56
    (congrArg₂ List.cons v624R62
    (congrArg₂ List.cons v624R68
    (congrArg₂ List.cons v624R74
    (congrArg₂ List.cons v624R84
    (congrArg₂ List.cons v624R94
    (congrArg₂ List.cons v624R104
    (congrArg₂ List.cons v624R114
    (congrArg₂ List.cons v624R124
    (congrArg₂ List.cons v624R134
    (congrArg₂ List.cons v624R144
    (congrArg₂ List.cons v624R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 624 = ⟨371613242584, 450798076649, 1581188129418⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 624) ∨ 1200 ≤ 624 + 1) := by decide
    have hw : 4 * 1200 + 5 * 624 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 624, hc]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell625 : recursiveCertificateDataRange 1200 300 160 625 1 = ⟨368692068770, 450811220462, 1590057481376, 1⟩ := by
  have sumT : weightedTripleLower 1200 300 625 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 625 - 3) (72 * 1200 * 300)) = 1314021677580 := by
    rewrite [weightedTripleLower_eq_chunks 1200 300 625 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 625 - 3) (72 * 1200 * 300)) [22, 22, 20, 14, 12, 11, 7, 9, 8, 8, 7, 7, 7, 6, 5, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (by decide)]
    exact (congrArg List.sum (congrArg₂ List.cons v625T0
    (congrArg₂ List.cons v625T22
    (congrArg₂ List.cons v625T44
    (congrArg₂ List.cons v625T64
    (congrArg₂ List.cons v625T78
    (congrArg₂ List.cons v625T90
    (congrArg₂ List.cons v625T101
    (congrArg₂ List.cons v625T108
    (congrArg₂ List.cons v625T117
    (congrArg₂ List.cons v625T125
    (congrArg₂ List.cons v625T133
    (congrArg₂ List.cons v625T140
    (congrArg₂ List.cons v625T147
    (congrArg₂ List.cons v625T154
    (congrArg₂ List.cons v625T160
    (congrArg₂ List.cons v625T165
    (congrArg₂ List.cons v625T171
    (congrArg₂ List.cons v625T177
    (congrArg₂ List.cons v625T182
    (congrArg₂ List.cons v625T187
    (congrArg₂ List.cons v625T192
    (congrArg₂ List.cons v625T197
    (congrArg₂ List.cons v625T202
    (congrArg₂ List.cons v625T207
    (congrArg₂ List.cons v625T212
    (congrArg₂ List.cons v625T216
    (congrArg₂ List.cons v625T220
    (congrArg₂ List.cons v625T224
    (congrArg₂ List.cons v625T228
    (congrArg₂ List.cons v625T232
    (congrArg₂ List.cons v625T236
    (congrArg₂ List.cons v625T240
    (congrArg₂ List.cons v625T244
    (congrArg₂ List.cons v625T248
    (congrArg₂ List.cons v625T252
    (congrArg₂ List.cons v625T255
    (congrArg₂ List.cons v625T259
    (congrArg₂ List.cons v625T263
    (congrArg₂ List.cons v625T267
    (congrArg₂ List.cons v625T271
    (congrArg₂ List.cons v625T275
    (congrArg₂ List.cons v625T279
    (congrArg₂ List.cons v625T283
    (congrArg₂ List.cons v625T287
    (congrArg₂ List.cons v625T291
    (congrArg₂ List.cons v625T295
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))))))))))))))))))))))))))).trans rfl
  have sumR : recursiveTailLower (recursiveAlphaBounds 625 1200) 160 = 450811220462 := by
    rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 625 1200) 160 [6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10, 10, 10, 6] (by decide)]
    have h : 0 < (recursiveAlphaBounds 625 1200).gammaMin ∧
        (recursiveAlphaBounds 625 1200).tauMax < (recursiveAlphaBounds 625 1200).aMin := by decide
    rewrite [ite_eq_left h]
    exact (congrArg List.sum (congrArg₂ List.cons v625R0
    (congrArg₂ List.cons v625R6
    (congrArg₂ List.cons v625R12
    (congrArg₂ List.cons v625R18
    (congrArg₂ List.cons v625R24
    (congrArg₂ List.cons v625R30
    (congrArg₂ List.cons v625R36
    (congrArg₂ List.cons v625R42
    (congrArg₂ List.cons v625R48
    (congrArg₂ List.cons v625R50
    (congrArg₂ List.cons v625R56
    (congrArg₂ List.cons v625R62
    (congrArg₂ List.cons v625R68
    (congrArg₂ List.cons v625R74
    (congrArg₂ List.cons v625R84
    (congrArg₂ List.cons v625R94
    (congrArg₂ List.cons v625R104
    (congrArg₂ List.cons v625R114
    (congrArg₂ List.cons v625R124
    (congrArg₂ List.cons v625R134
    (congrArg₂ List.cons v625R144
    (congrArg₂ List.cons v625R154
    (rfl : ([] : List Nat) = [])))))))))))))))))))))))).trans rfl
  have hc : recursiveCellData 1200 300 160 625 = ⟨368692068770, 450811220462, 1590057481376⟩ := by
    dsimp only [recursiveCellData]
    have h : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 625) ∨ 1200 ≤ 625 + 1) := by decide
    have hw : 4 * 1200 + 5 * 625 - 3 ≠ 0 := by decide
    rewrite [ite_eq_right h, ite_eq_right hw, sumT, sumR]
    decide +kernel
  rewrite [CertificateCell736Replay.oneCell 625, hc]
  rfl

end Grid624
