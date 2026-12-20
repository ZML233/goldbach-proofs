import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C623T5

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 264 6 = 44300190029 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 264 6 = 44300190029 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 264 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 270 6 = 44556506230 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 270 6 = 44556506230 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 270 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 276 6 = 44852150613 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 276 6 = 44852150613 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 276 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 282 6 = 45184255448 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 282 6 = 45184255448 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 282 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 288 6 = 45549056534 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 288 6 = 45549056534 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 288 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 294 5 = 38257154452 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 294 5 = 38257154452 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 294 5).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 264 35 = 262699313306 := by
  have a0 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 264 6 = 44300190029 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 264 12 = 88856696259 :=
    tripleJoin 264 6 6 44300190029 44556506230 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 264 18 = 133708846872 :=
    tripleJoin 264 12 6 88856696259 44852150613 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 264 24 = 178893102320 :=
    tripleJoin 264 18 6 133708846872 45184255448 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 264 30 = 224442158854 :=
    tripleJoin 264 24 6 178893102320 45549056534 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 264 35 = 262699313306 :=
    tripleJoin 264 30 5 224442158854 38257154452 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C623T5
