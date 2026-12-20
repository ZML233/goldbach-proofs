import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C608T2

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 120 12 = 45722925337 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 120 12 = 45722925337 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 120 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 132 12 = 48994317406 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 132 12 = 48994317406 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 132 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 144 12 = 51313966133 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 144 12 = 51313966133 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 144 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 156 12 = 52979245461 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 156 12 = 52979245461 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 156 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 168 12 = 57059992431 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 168 12 = 57059992431 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 168 12).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 120 60 = 256070446768 := by
  have a0 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 120 12 = 45722925337 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 120 24 = 94717242743 :=
    tripleJoin 120 12 12 45722925337 48994317406 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 120 36 = 146031208876 :=
    tripleJoin 120 24 12 94717242743 51313966133 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 120 48 = 199010454337 :=
    tripleJoin 120 36 12 146031208876 52979245461 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 120 60 = 256070446768 :=
    tripleJoin 120 48 12 199010454337 57059992431 a3 p4
  exact a4

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C608T2
