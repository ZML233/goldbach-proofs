import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C610T1

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 0 24 = 2838073332 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 0 24 = 2838073332 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 0 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 24 24 = 15819164249 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 24 24 = 15819164249 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 24 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 48 24 = 34523067287 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 48 24 = 34523067287 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 48 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 72 24 = 57011002712 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 72 24 = 57011002712 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 72 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 96 24 = 78912023296 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 96 24 = 78912023296 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 96 24).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 0 120 = 189103330876 := by
  have a0 : Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 0 24 = 2838073332 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 0 48 = 18657237581 :=
    tripleJoin 0 24 24 2838073332 15819164249 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 0 72 = 53180304868 :=
    tripleJoin 0 48 24 18657237581 34523067287 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 0 96 = 110191307580 :=
    tripleJoin 0 72 24 53180304868 57011002712 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 610 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 610 - 3) (72 * 1200 * 300)) 0 120 = 189103330876 :=
    tripleJoin 0 96 24 110191307580 78912023296 a3 p4
  exact a4

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C610T1
