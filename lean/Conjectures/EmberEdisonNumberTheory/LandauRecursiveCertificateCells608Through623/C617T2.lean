import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C617T2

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 120 12 = 48463841153 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 120 12 = 48463841153 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 120 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 132 12 = 52087413933 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 132 12 = 52087413933 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 132 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 144 12 = 54725678685 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 144 12 = 54725678685 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 144 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 156 12 = 56402389468 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 156 12 = 56402389468 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 156 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 168 12 = 59842306857 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 168 12 = 59842306857 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 168 12).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 120 60 = 271521630096 := by
  have a0 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 120 12 = 48463841153 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 120 24 = 100551255086 :=
    tripleJoin 120 12 12 48463841153 52087413933 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 120 36 = 155276933771 :=
    tripleJoin 120 24 12 100551255086 54725678685 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 120 48 = 211679323239 :=
    tripleJoin 120 36 12 155276933771 56402389468 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 120 60 = 271521630096 :=
    tripleJoin 120 48 12 211679323239 59842306857 a3 p4
  exact a4

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C617T2
