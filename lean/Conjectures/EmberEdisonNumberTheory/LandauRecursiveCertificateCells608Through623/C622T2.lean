import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C622T2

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 120 12 = 50032469633 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 120 12 = 50032469633 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 120 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 132 12 = 53857211344 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 132 12 = 53857211344 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 132 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 144 12 = 56680972558 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 144 12 = 56680972558 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 144 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 156 12 = 58496924970 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 156 12 = 58496924970 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 156 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 168 12 = 61514130169 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 168 12 = 61514130169 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 168 12).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 120 60 = 280581708674 := by
  have a0 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 120 12 = 50032469633 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 120 24 = 103889680977 :=
    tripleJoin 120 12 12 50032469633 53857211344 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 120 36 = 160570653535 :=
    tripleJoin 120 24 12 103889680977 56680972558 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 120 48 = 219067578505 :=
    tripleJoin 120 36 12 160570653535 58496924970 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 120 60 = 280581708674 :=
    tripleJoin 120 48 12 219067578505 61514130169 a3 p4
  exact a4

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C622T2
