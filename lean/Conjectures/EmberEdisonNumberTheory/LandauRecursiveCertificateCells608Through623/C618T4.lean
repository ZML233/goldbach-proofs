import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C618T4

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 228 6 = 39853211111 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 228 6 = 39853211111 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 228 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 234 6 = 40638648583 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 234 6 = 40638648583 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 234 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 240 6 = 41387026300 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 240 6 = 41387026300 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 240 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 246 6 = 42100347613 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 246 6 = 42100347613 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 246 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 252 6 = 42697338357 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 252 6 = 42697338357 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 252 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 258 6 = 42922085087 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 258 6 = 42922085087 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 258 6).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 228 36 = 249598657051 := by
  have a0 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 228 6 = 39853211111 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 228 12 = 80491859694 :=
    tripleJoin 228 6 6 39853211111 40638648583 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 228 18 = 121878885994 :=
    tripleJoin 228 12 6 80491859694 41387026300 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 228 24 = 163979233607 :=
    tripleJoin 228 18 6 121878885994 42100347613 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 228 30 = 206676571964 :=
    tripleJoin 228 24 6 163979233607 42697338357 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 228 36 = 249598657051 :=
    tripleJoin 228 30 6 206676571964 42922085087 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C618T4
