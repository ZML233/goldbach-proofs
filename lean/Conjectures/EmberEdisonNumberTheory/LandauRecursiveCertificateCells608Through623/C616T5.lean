import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C616T5

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 264 6 = 42707215691 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 264 6 = 42707215691 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 264 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 270 6 = 42979819213 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 270 6 = 42979819213 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 270 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 276 6 = 43291120424 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 276 6 = 43291120424 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 276 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 282 6 = 43637285543 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 282 6 = 43637285543 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 282 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 288 6 = 44014443201 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 288 6 = 44014443201 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 288 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 294 5 = 36987524344 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 294 5 = 36987524344 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 294 5).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 264 35 = 253617408416 := by
  have a0 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 264 6 = 42707215691 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 264 12 = 85687034904 :=
    tripleJoin 264 6 6 42707215691 42979819213 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 264 18 = 128978155328 :=
    tripleJoin 264 12 6 85687034904 43291120424 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 264 24 = 172615440871 :=
    tripleJoin 264 18 6 128978155328 43637285543 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 264 30 = 216629884072 :=
    tripleJoin 264 24 6 172615440871 44014443201 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 264 35 = 253617408416 :=
    tripleJoin 264 30 5 216629884072 36987524344 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C616T5
