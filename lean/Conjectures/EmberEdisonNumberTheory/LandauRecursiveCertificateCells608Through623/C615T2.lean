import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C615T2

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 120 12 = 47845461370 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 120 12 = 47845461370 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 120 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 132 12 = 51389651420 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 132 12 = 51389651420 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 132 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 144 12 = 53954702957 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 144 12 = 53954702957 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 144 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 156 12 = 55620198132 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 156 12 = 55620198132 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 156 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 168 12 = 59322976268 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 168 12 = 59322976268 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 168 12).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 120 60 = 268132990147 := by
  have a0 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 120 12 = 47845461370 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 120 24 = 99235112790 :=
    tripleJoin 120 12 12 47845461370 51389651420 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 120 36 = 153189815747 :=
    tripleJoin 120 24 12 99235112790 53954702957 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 120 48 = 208810013879 :=
    tripleJoin 120 36 12 153189815747 55620198132 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 120 60 = 268132990147 :=
    tripleJoin 120 48 12 208810013879 59322976268 a3 p4
  exact a4

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C615T2
