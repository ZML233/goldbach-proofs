import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C622T1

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 0 24 = 3132641822 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 0 24 = 3132641822 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 0 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 24 24 = 17362745352 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 24 24 = 17362745352 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 24 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 48 24 = 37371854486 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 48 24 = 37371854486 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 48 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 72 24 = 61033246153 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 72 24 = 61033246153 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 72 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 96 24 = 84810951852 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 96 24 = 84810951852 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 96 24).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 0 120 = 203711439665 := by
  have a0 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 0 24 = 3132641822 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 0 48 = 20495387174 :=
    tripleJoin 0 24 24 3132641822 17362745352 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 0 72 = 57867241660 :=
    tripleJoin 0 48 24 20495387174 37371854486 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 0 96 = 118900487813 :=
    tripleJoin 0 72 24 57867241660 61033246153 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 0 120 = 203711439665 :=
    tripleJoin 0 96 24 118900487813 84810951852 a3 p4
  exact a4

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C622T1
