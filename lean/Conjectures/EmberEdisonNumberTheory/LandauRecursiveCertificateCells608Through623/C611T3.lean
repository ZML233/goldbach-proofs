import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C611T3

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 180 8 = 41272222044 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 180 8 = 41272222044 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 180 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 188 8 = 43232855494 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 188 8 = 43232855494 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 188 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 196 8 = 45074446028 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 196 8 = 45074446028 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 196 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 204 8 = 46800765737 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 204 8 = 46800765737 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 204 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 212 8 = 48418803160 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 212 8 = 48418803160 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 212 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 220 8 = 49935693403 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 220 8 = 49935693403 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 220 8).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 180 48 = 274734785866 := by
  have a0 : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 180 8 = 41272222044 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 180 16 = 84505077538 :=
    tripleJoin 180 8 8 41272222044 43232855494 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 180 24 = 129579523566 :=
    tripleJoin 180 16 8 84505077538 45074446028 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 180 32 = 176380289303 :=
    tripleJoin 180 24 8 129579523566 46800765737 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 180 40 = 224799092463 :=
    tripleJoin 180 32 8 176380289303 48418803160 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 611 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 611 - 3) (72 * 1200 * 300)) 180 48 = 274734785866 :=
    tripleJoin 180 40 8 224799092463 49935693403 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C611T3
