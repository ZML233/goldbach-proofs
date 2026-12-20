import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C617T3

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 180 8 = 42601426137 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 180 8 = 42601426137 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 180 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 188 8 = 44623959609 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 188 8 = 44623959609 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 188 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 196 8 = 46524760293 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 196 8 = 46524760293 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 196 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 204 8 = 48305866092 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 204 8 = 48305866092 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 204 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 212 8 = 49973920357 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 212 8 = 49973920357 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 212 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 220 8 = 51536249116 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 220 8 = 51536249116 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 220 8).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 180 48 = 283566181604 := by
  have a0 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 180 8 = 42601426137 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 180 16 = 87225385746 :=
    tripleJoin 180 8 8 42601426137 44623959609 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 180 24 = 133750146039 :=
    tripleJoin 180 16 8 87225385746 46524760293 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 180 32 = 182056012131 :=
    tripleJoin 180 24 8 133750146039 48305866092 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 180 40 = 232029932488 :=
    tripleJoin 180 32 8 182056012131 49973920357 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 180 48 = 283566181604 :=
    tripleJoin 180 40 8 232029932488 51536249116 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C617T3
