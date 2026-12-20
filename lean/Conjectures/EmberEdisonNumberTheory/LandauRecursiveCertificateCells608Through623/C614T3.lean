import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614T3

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 180 8 = 41930877998 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 180 8 = 41930877998 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 180 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 188 8 = 43922339800 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 188 8 = 43922339800 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 188 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 196 8 = 45793386392 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 196 8 = 45793386392 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 196 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 204 8 = 47546866353 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 204 8 = 47546866353 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 204 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 212 8 = 49189677324 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 212 8 = 49189677324 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 212 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 220 8 = 50729103446 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 220 8 = 50729103446 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 220 8).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 180 48 = 279112251313 := by
  have a0 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 180 8 = 41930877998 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 180 16 = 85853217798 :=
    tripleJoin 180 8 8 41930877998 43922339800 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 180 24 = 131646604190 :=
    tripleJoin 180 16 8 85853217798 45793386392 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 180 32 = 179193470543 :=
    tripleJoin 180 24 8 131646604190 47546866353 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 180 40 = 228383147867 :=
    tripleJoin 180 32 8 179193470543 49189677324 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 614 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 614 - 3) (72 * 1200 * 300)) 180 48 = 279112251313 :=
    tripleJoin 180 40 8 228383147867 50729103446 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614T3
