import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C608T3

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 180 8 = 40625126678 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 180 8 = 40625126678 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 180 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 188 8 = 42555193918 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 188 8 = 42555193918 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 188 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 196 8 = 44367672656 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 196 8 = 44367672656 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 196 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 204 8 = 46067293094 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 204 8 = 46067293094 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 204 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 212 8 = 47660979632 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 212 8 = 47660979632 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 212 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 220 8 = 49155727617 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 220 8 = 49155727617 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 220 8).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 180 48 = 270431993595 := by
  have a0 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 180 8 = 40625126678 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 180 16 = 83180320596 :=
    tripleJoin 180 8 8 40625126678 42555193918 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 180 24 = 127547993252 :=
    tripleJoin 180 16 8 83180320596 44367672656 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 180 32 = 173615286346 :=
    tripleJoin 180 24 8 127547993252 46067293094 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 180 40 = 221276265978 :=
    tripleJoin 180 32 8 173615286346 47660979632 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 180 48 = 270431993595 :=
    tripleJoin 180 40 8 221276265978 49155727617 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C608T3
