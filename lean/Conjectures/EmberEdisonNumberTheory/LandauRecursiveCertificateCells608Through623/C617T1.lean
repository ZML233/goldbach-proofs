import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C617T1

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 0 24 = 3005898544 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 0 24 = 3005898544 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 0 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 24 24 = 16699896453 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 24 24 = 16699896453 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 24 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 48 24 = 36134292934 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 48 24 = 36134292934 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 48 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 72 24 = 59320422730 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 72 24 = 59320422730 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 72 24).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 96 24 = 82313113719 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 96 24 = 82313113719 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 96 24).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 0 120 = 197473624380 := by
  have a0 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 0 24 = 3005898544 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 0 48 = 19705794997 :=
    tripleJoin 0 24 24 3005898544 16699896453 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 0 72 = 55840087931 :=
    tripleJoin 0 48 24 19705794997 36134292934 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 0 96 = 115160510661 :=
    tripleJoin 0 72 24 55840087931 59320422730 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 0 120 = 197473624380 :=
    tripleJoin 0 96 24 115160510661 82313113719 a3 p4
  exact a4

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C617T1
