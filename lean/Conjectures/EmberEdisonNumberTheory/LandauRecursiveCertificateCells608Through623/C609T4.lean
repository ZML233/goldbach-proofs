import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609T4

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 228 6 = 37978282014 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 228 6 = 37978282014 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 228 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 234 6 = 38735135264 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 234 6 = 38735135264 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 234 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 240 6 = 39457044169 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 240 6 = 39457044169 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 240 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 246 6 = 40145817388 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 246 6 = 40145817388 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 246 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 252 6 = 40676503684 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 252 6 = 40676503684 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 252 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 258 6 = 40899431863 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 258 6 = 40899431863 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 258 6).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 228 36 = 237892214382 := by
  have a0 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 228 6 = 37978282014 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 228 12 = 76713417278 :=
    tripleJoin 228 6 6 37978282014 38735135264 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 228 18 = 116170461447 :=
    tripleJoin 228 12 6 76713417278 39457044169 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 228 24 = 156316278835 :=
    tripleJoin 228 18 6 116170461447 40145817388 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 228 30 = 196992782519 :=
    tripleJoin 228 24 6 156316278835 40676503684 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 228 36 = 237892214382 :=
    tripleJoin 228 30 6 196992782519 40899431863 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609T4
