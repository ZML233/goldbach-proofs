import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C616T2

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 120 12 = 48154265589 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 120 12 = 48154265589 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 120 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 132 12 = 51738073402 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 132 12 = 51738073402 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 132 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 144 12 = 54339666677 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 144 12 = 54339666677 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 144 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 156 12 = 56002898962 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 156 12 = 56002898962 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 156 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 168 12 = 59582511477 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 168 12 = 59582511477 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 168 12).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 120 60 = 269817416107 := by
  have a0 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 120 12 = 48154265589 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 120 24 = 99892338991 :=
    tripleJoin 120 12 12 48154265589 51738073402 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 120 36 = 154232005668 :=
    tripleJoin 120 24 12 99892338991 54339666677 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 120 48 = 210234904630 :=
    tripleJoin 120 36 12 154232005668 56002898962 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 120 60 = 269817416107 :=
    tripleJoin 120 48 12 210234904630 59582511477 a3 p4
  exact a4

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C616T2
