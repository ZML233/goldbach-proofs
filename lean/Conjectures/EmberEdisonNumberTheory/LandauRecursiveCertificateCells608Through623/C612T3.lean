import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T3

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 180 8 = 41457307312 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 180 8 = 41457307312 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 180 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 188 8 = 43431270222 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 188 8 = 43431270222 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 188 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 196 8 = 45285809689 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 196 8 = 45285809689 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 196 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 204 8 = 47024120324 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 204 8 = 47024120324 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 204 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 212 8 = 48653084048 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 212 8 = 48653084048 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 212 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 220 8 = 50179914604 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 220 8 = 50179914604 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 220 8).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 180 48 = 276031506199 := by
  have a0 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 180 8 = 41457307312 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 180 16 = 84888577534 :=
    tripleJoin 180 8 8 41457307312 43431270222 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 180 24 = 130174387223 :=
    tripleJoin 180 16 8 84888577534 45285809689 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 180 32 = 177198507547 :=
    tripleJoin 180 24 8 130174387223 47024120324 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 180 40 = 225851591595 :=
    tripleJoin 180 32 8 177198507547 48653084048 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 180 48 = 276031506199 :=
    tripleJoin 180 40 8 225851591595 50179914604 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T3
