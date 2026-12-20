import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C622T4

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 228 6 = 40686874668 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 228 6 = 40686874668 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 228 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 234 6 = 41488229695 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 234 6 = 41488229695 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 234 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 240 6 = 42251391219 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 240 6 = 42251391219 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 240 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 246 6 = 42978390793 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 246 6 = 42978390793 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 246 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 252 6 = 43606359239 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 252 6 = 43606359239 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 252 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 258 6 = 43843585069 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 258 6 = 43843585069 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 258 6).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 228 36 = 254854830683 := by
  have a0 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 228 6 = 40686874668 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 228 12 = 82175104363 :=
    tripleJoin 228 6 6 40686874668 41488229695 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 228 18 = 124426495582 :=
    tripleJoin 228 12 6 82175104363 42251391219 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 228 24 = 167404886375 :=
    tripleJoin 228 18 6 124426495582 42978390793 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 228 30 = 211011245614 :=
    tripleJoin 228 24 6 167404886375 43606359239 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 622 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 622 - 3) (72 * 1200 * 300)) 228 36 = 254854830683 :=
    tripleJoin 228 30 6 211011245614 43843585069 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C622T4
