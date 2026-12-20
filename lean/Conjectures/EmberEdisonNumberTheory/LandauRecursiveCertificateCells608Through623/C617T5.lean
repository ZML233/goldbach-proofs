import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C617T5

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 264 6 = 42916528254 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 264 6 = 42916528254 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 264 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 270 6 = 43188410204 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 270 6 = 43188410204 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 270 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 276 6 = 43498997404 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 276 6 = 43498997404 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 276 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 282 6 = 43844572858 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 282 6 = 43844572858 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 282 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 288 6 = 44221252973 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 288 6 = 44221252973 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 288 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 294 5 = 37159452784 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 294 5 = 37159452784 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 294 5).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 264 35 = 254829214477 := by
  have a0 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 264 6 = 42916528254 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 264 12 = 86104938458 :=
    tripleJoin 264 6 6 42916528254 43188410204 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 264 18 = 129603935862 :=
    tripleJoin 264 12 6 86104938458 43498997404 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 264 24 = 173448508720 :=
    tripleJoin 264 18 6 129603935862 43844572858 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 264 30 = 217669761693 :=
    tripleJoin 264 24 6 173448508720 44221252973 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 617 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 617 - 3) (72 * 1200 * 300)) 264 35 = 254829214477 :=
    tripleJoin 264 30 5 217669761693 37159452784 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C617T5
