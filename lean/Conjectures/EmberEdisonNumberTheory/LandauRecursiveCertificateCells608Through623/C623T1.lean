import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C623T1

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 0 24 = 3158722933 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 0 24 = 3158722933 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 0 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 24 24 = 17498913162 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 24 24 = 17498913162 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 24 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 48 24 = 37628264493 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 48 24 = 37628264493 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 48 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 72 24 = 61383362201 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 72 24 = 61383362201 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 72 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 96 24 = 85318054761 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 96 24 = 85318054761 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 96 24).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 0 120 = 204987317550 := by
  have a0 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 0 24 = 3158722933 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 0 48 = 20657636095 :=
    tripleJoin 0 24 24 3158722933 17498913162 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 0 72 = 58285900588 :=
    tripleJoin 0 48 24 20657636095 37628264493 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 0 96 = 119669262789 :=
    tripleJoin 0 72 24 58285900588 61383362201 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 0 120 = 204987317550 :=
    tripleJoin 0 96 24 119669262789 85318054761 a3 p4
  exact a4

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C623T1
