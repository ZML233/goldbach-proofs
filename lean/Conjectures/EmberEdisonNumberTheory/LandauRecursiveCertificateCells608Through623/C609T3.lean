import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609T3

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 180 8 = 40807335296 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 180 8 = 40807335296 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 180 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 188 8 = 42750656983 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 188 8 = 42750656983 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 188 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 196 8 = 44575949500 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 196 8 = 44575949500 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 196 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 204 8 = 46287349069 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 204 8 = 46287349069 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 204 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 212 8 = 47891758738 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 212 8 = 47891758738 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 212 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 220 8 = 49396270816 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 220 8 = 49396270816 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 220 8).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 180 48 = 271709320402 := by
  have a0 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 180 8 = 40807335296 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 180 16 = 83557992279 :=
    tripleJoin 180 8 8 40807335296 42750656983 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 180 24 = 128133941779 :=
    tripleJoin 180 16 8 83557992279 44575949500 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 180 32 = 174421290848 :=
    tripleJoin 180 24 8 128133941779 46287349069 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 180 40 = 222313049586 :=
    tripleJoin 180 32 8 174421290848 47891758738 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 609 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 609 - 3) (72 * 1200 * 300)) 180 48 = 271709320402 :=
    tripleJoin 180 40 8 222313049586 49396270816 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609T3
