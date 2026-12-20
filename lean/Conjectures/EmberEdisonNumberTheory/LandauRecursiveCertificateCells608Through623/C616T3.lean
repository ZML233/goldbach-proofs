import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C616T3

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 180 8 = 42410941251 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 180 8 = 42410941251 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 180 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 188 8 = 44420029123 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 188 8 = 44420029123 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 188 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 196 8 = 46307707316 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 196 8 = 46307707316 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 196 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 204 8 = 48076527830 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 204 8 = 48076527830 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 204 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 212 8 = 49733320323 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 212 8 = 49733320323 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 212 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 220 8 = 51285438640 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 220 8 = 51285438640 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 220 8).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 180 48 = 282233964483 := by
  have a0 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 180 8 = 42410941251 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 180 16 = 86830970374 :=
    tripleJoin 180 8 8 42410941251 44420029123 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 180 24 = 133138677690 :=
    tripleJoin 180 16 8 86830970374 46307707316 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 180 32 = 181215205520 :=
    tripleJoin 180 24 8 133138677690 48076527830 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 180 40 = 230948525843 :=
    tripleJoin 180 32 8 181215205520 49733320323 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 180 48 = 282233964483 :=
    tripleJoin 180 40 8 230948525843 51285438640 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C616T3
