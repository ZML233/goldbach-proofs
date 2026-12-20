import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614T1

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 0 24 = 2932619166 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 0 24 = 2932619166 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 0 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 24 24 = 16315759593 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 24 24 = 16315759593 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 24 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 48 24 = 35426281808 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 48 24 = 35426281808 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 48 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 72 24 = 58318799938 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 72 24 = 58318799938 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 72 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 96 24 = 80841738243 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 96 24 = 80841738243 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 96 24).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 0 120 = 193835198748 := by
  have a0 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 0 24 = 2932619166 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 0 48 = 19248378759 :=
    tripleJoin 0 24 24 2932619166 16315759593 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 0 72 = 54674660567 :=
    tripleJoin 0 48 24 19248378759 35426281808 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 0 96 = 112993460505 :=
    tripleJoin 0 72 24 54674660567 58318799938 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 0 120 = 193835198748 :=
    tripleJoin 0 96 24 112993460505 80841738243 a3 p4
  exact a4

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614T1
