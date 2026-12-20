import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr12
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr24
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr36
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr48
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr60
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr72
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr84
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr108
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr120
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr132
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr144
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr156
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr168
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr180
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr192
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr204
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr216
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr228
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr240
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr252
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr264
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr276
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr288
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail20
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail40
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail60
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail80
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail100
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail120
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail140

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem trEq : Landau.weightedTripleLower 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) = 1078990045335 := by
  let sizes : List Nat := [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11]
  have hs : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) (j + 1)) sizes 0 = [Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 0 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 12 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 24 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 36 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 48 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 60 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 72 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 84 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 96 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 108 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 120 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 132 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 144 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 156 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 168 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 180 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 192 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 204 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 216 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 228 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 240 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 252 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 264 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 276 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 288 11] := rfl
  have hv : [Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 0 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 12 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 24 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 36 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 48 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 60 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 72 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 84 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 96 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 108 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 120 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 132 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 144 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 156 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 168 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 180 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 192 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 204 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 216 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 228 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 240 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 252 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 264 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 276 12,
    Landau.weightedTripleChunk 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) 288 11] = [332447880, 2081482934, 4985450549, 8599784916, 12859807567, 17789258481, 22908101933, 27901557557, 32697546343, 37038129847, 40528200319, 43165188397, 44976345130, 47280503996, 51780866482, 55992202222, 59836320923, 63338983911, 66531935482, 69445138727, 72106467305, 73787208561, 74985472565, 76460123310, 71581519998] := by
    simp only [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr0.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr12.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr24.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr36.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr48.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr60.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr72.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr84.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr96.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr108.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr120.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr132.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr144.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr156.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr168.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr180.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr192.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr204.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr216.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr228.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr240.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr252.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr264.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr276.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tr288.value]
  have total : (Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) (j + 1)) sizes 0).sum = 1078990045335 :=
    (congrArg List.sum (hs.trans hv)).trans (by rfl)
  exact (Landau.weightedTripleLower_eq_chunks 1200 300 590 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 590 - 3) (72 * 1200 * 300)) sizes (by decide)).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tailEq : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 590 1200) 160 = 445676465148 := by
  let sizes : List Nat := [20, 20, 20, 20, 20, 20, 20, 20]
  have hs : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 590 1200) 160) sizes 0 = [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 0 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 20 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 40 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 60 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 80 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 100 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 120 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 140 20] := rfl
  have hv : [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 0 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 20 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 40 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 60 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 80 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 100 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 120 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 590 1200) 160 140 20] = [201030534126, 142872568810, 82038649806, 19734712406, 0, 0, 0, 0] := by
    simp only [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail0.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail20.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail40.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail60.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail80.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail100.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail120.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590tail140.value]
  have total : (Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 590 1200) 160) sizes 0).sum = 445676465148 :=
    (congrArg List.sum (hs.trans hv)).trans (by rfl)
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 590 1200) 160 sizes (by decide)).trans ?_
  have h : 0 < (Landau.recursiveAlphaBounds 590 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 590 1200).tauMax < (Landau.recursiveAlphaBounds 590 1200).aMin := by decide
  exact (if_pos h).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cellEq : Landau.recursiveCellData 1200 300 160 590 = ⟨450144100531, 445676465148, 1303030339469⟩ := by
  have ha : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 590) ∨ 1200 ≤ 590 + 1) := by decide
  have hw : 4 * 1200 + 5 * 590 - 3 ≠ 0 := by decide
  dsimp only [Landau.recursiveCellData]
  simp only [if_neg ha, if_neg hw, trEq, tailEq]
  decide +kernel

private theorem singletonRange (start : Nat) :
    Landau.recursiveCertificateDataRange 1200 300 160 start 1 =
      (let data := Landau.recursiveCellData 1200 300 160 start
       { savingSum := 0 + data.saving, tailSum := 0 + data.tail,
         a3Sum := 0 + data.a3, positive := 0 + if 0 < data.saving then 1 else 0 }) := rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell590.value : Landau.recursiveCertificateDataRange 1200 300 160 590 1 = ⟨450144100531, 445676465148, 1303030339469, 1⟩ := by
  rw [singletonRange, cellEq] <;> decide +kernel
