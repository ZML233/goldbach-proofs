import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C622T5

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 264 6 = 44059787281 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 264 6 = 44059787281 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 264 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 270 6 = 44319141160 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 270 6 = 44319141160 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 270 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 276 6 = 44617662514 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 276 6 = 44617662514 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 276 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 282 6 = 44952415601 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 282 6 = 44952415601 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 282 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 288 6 = 45319600561 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 288 6 = 45319600561 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 288 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 294 5 = 38067682268 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 294 5 = 38067682268 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 294 5).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 264 35 = 261336289385 := by
  have a0 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 264 6 = 44059787281 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 264 12 = 88378928441 :=
    tripleJoin 264 6 6 44059787281 44319141160 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 264 18 = 132996590955 :=
    tripleJoin 264 12 6 88378928441 44617662514 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 264 24 = 177949006556 :=
    tripleJoin 264 18 6 132996590955 44952415601 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 264 30 = 223268607117 :=
    tripleJoin 264 24 6 177949006556 45319600561 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 264 35 = 261336289385 :=
    tripleJoin 264 30 5 223268607117 38067682268 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C622T5
