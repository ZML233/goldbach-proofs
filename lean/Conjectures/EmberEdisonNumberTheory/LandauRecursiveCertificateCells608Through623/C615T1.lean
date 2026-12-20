import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C615T1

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 0 24 = 2956810532 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 0 24 = 2956810532 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 0 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 24 24 = 16442643485 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 24 24 = 16442643485 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 24 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 48 24 = 35659296413 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 48 24 = 35659296413 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 48 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 72 24 = 58650469314 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 72 24 = 58650469314 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 72 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 96 24 = 81329662483 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 96 24 = 81329662483 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 96 24).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 0 120 = 195038882227 := by
  have a0 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 0 24 = 2956810532 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 0 48 = 19399454017 :=
    tripleJoin 0 24 24 2956810532 16442643485 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 0 72 = 55058750430 :=
    tripleJoin 0 48 24 19399454017 35659296413 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 0 96 = 113709219744 :=
    tripleJoin 0 72 24 55058750430 58650469314 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 615 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 615 - 3) (72 * 1200 * 300)) 0 120 = 195038882227 :=
    tripleJoin 0 96 24 113709219744 81329662483 a3 p4
  exact a4

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C615T1
