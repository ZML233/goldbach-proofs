import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C613T3

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 180 8 = 41743436208 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 180 8 = 41743436208 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 180 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 188 8 = 43721509156 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 188 8 = 43721509156 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 188 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 196 8 = 45579535172 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 196 8 = 45579535172 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 196 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 204 8 = 47320945331 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 204 8 = 47320945331 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 204 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 212 8 = 48952711250 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 212 8 = 48952711250 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 212 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 220 8 = 50482102441 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 220 8 = 50482102441 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 220 8).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 180 48 = 277800239558 := by
  have a0 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 180 8 = 41743436208 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 180 16 = 85464945364 :=
    tripleJoin 180 8 8 41743436208 43721509156 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 180 24 = 131044480536 :=
    tripleJoin 180 16 8 85464945364 45579535172 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 180 32 = 178365425867 :=
    tripleJoin 180 24 8 131044480536 47320945331 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 180 40 = 227318137117 :=
    tripleJoin 180 32 8 178365425867 48952711250 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 180 48 = 277800239558 :=
    tripleJoin 180 40 8 227318137117 50482102441 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C613T3
