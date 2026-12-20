import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621T5

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 264 6 = 43844412942 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 264 6 = 43844412942 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 264 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 270 6 = 44104462091 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 270 6 = 44104462091 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 270 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 276 6 = 44403723828 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 276 6 = 44403723828 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 276 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 282 6 = 44739110475 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 282 6 = 44739110475 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 282 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 288 6 = 45106784745 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 288 6 = 45106784745 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 288 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 294 5 = 37890698063 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 294 5 = 37890698063 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 294 5).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 264 35 = 260089192144 := by
  have a0 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 264 6 = 43844412942 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 264 12 = 87948875033 :=
    tripleJoin 264 6 6 43844412942 44104462091 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 264 18 = 132352598861 :=
    tripleJoin 264 12 6 87948875033 44403723828 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 264 24 = 177091709336 :=
    tripleJoin 264 18 6 132352598861 44739110475 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 264 30 = 222198494081 :=
    tripleJoin 264 24 6 177091709336 45106784745 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 264 35 = 260089192144 :=
    tripleJoin 264 30 5 222198494081 37890698063 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621T5
