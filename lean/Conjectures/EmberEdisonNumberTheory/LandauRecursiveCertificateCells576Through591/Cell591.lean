import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr12
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr24
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr36
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr48
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr60
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr72
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr84
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr108
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr120
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr132
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr144
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr156
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr168
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr180
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr192
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr204
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr216
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr228
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr240
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr252
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr264
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr276
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr288
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail20
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail40
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail60
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail80
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail100
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail120
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail140

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem trEq : Landau.weightedTripleLower 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) = 1085520024928 := by
  let sizes : List Nat := [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11]
  have hs : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) (j + 1)) sizes 0 = [Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 0 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 12 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 24 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 36 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 48 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 60 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 72 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 84 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 96 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 108 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 120 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 132 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 144 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 156 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 168 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 180 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 192 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 204 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 216 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 228 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 240 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 252 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 264 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 276 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 288 11] := rfl
  have hv : [Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 0 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 12 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 24 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 36 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 48 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 60 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 72 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 84 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 96 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 108 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 120 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 132 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 144 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 156 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 168 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 180 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 192 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 204 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 216 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 228 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 240 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 252 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 264 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 276 12,
    Landau.weightedTripleChunk 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) 288 11] = [335197524, 2098175550, 5024151133, 8662881807, 12937024106, 17884415077, 23039609913, 28068910054, 32898920395, 37278953808, 40807584323, 43474911362, 45311896207, 47634898599, 52146588946, 56367017989, 60218659513, 63727932289, 66926702426, 69845077331, 72510939310, 74186663227, 75373730509, 76838557861, 71920625669] := by
    simp only [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr0.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr12.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr24.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr36.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr48.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr60.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr72.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr84.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr96.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr108.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr120.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr132.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr144.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr156.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr168.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr180.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr192.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr204.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr216.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr228.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr240.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr252.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr264.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr276.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tr288.value]
  have total : (Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) (j + 1)) sizes 0).sum = 1085520024928 :=
    (congrArg List.sum (hs.trans hv)).trans (by rfl)
  exact (Landau.weightedTripleLower_eq_chunks 1200 300 591 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 591 - 3) (72 * 1200 * 300)) sizes (by decide)).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tailEq : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 591 1200) 160 = 446064967072 := by
  let sizes : List Nat := [20, 20, 20, 20, 20, 20, 20, 20]
  have hs : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 591 1200) 160) sizes 0 = [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 0 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 20 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 40 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 60 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 80 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 100 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 120 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 140 20] := rfl
  have hv : [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 0 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 20 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 40 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 60 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 80 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 100 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 120 20,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 591 1200) 160 140 20] = [201280214568, 143107014725, 82074299159, 19603438620, 0, 0, 0, 0] := by
    simp only [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail0.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail20.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail40.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail60.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail80.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail100.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail120.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591tail140.value]
  have total : (Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 591 1200) 160) sizes 0).sum = 446064967072 :=
    (congrArg List.sum (hs.trans hv)).trans (by rfl)
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 591 1200) 160 sizes (by decide)).trans ?_
  have h : 0 < (Landau.recursiveAlphaBounds 591 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 591 1200).tauMax < (Landau.recursiveAlphaBounds 591 1200).aMin := by decide
  exact (if_pos h).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cellEq : Landau.recursiveCellData 1200 300 160 591 = ⟨448857669839, 446064967072, 1310991580105⟩ := by
  have ha : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 591) ∨ 1200 ≤ 591 + 1) := by decide
  have hw : 4 * 1200 + 5 * 591 - 3 ≠ 0 := by decide
  dsimp only [Landau.recursiveCellData]
  simp only [if_neg ha, if_neg hw, trEq, tailEq]
  decide +kernel

private theorem singletonRange (start : Nat) :
    Landau.recursiveCertificateDataRange 1200 300 160 start 1 =
      (let data := Landau.recursiveCellData 1200 300 160 start
       { savingSum := 0 + data.saving, tailSum := 0 + data.tail,
         a3Sum := 0 + data.a3, positive := 0 + if 0 < data.saving then 1 else 0 }) := rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell591.value : Landau.recursiveCertificateDataRange 1200 300 160 591 1 = ⟨448857669839, 446064967072, 1310991580105, 1⟩ := by
  rw [singletonRange, cellEq] <;> decide +kernel
