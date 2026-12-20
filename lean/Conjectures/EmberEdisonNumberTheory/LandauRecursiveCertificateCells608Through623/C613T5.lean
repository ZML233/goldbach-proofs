import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C613T5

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 264 6 = 42033329259 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 264 6 = 42033329259 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 264 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 270 6 = 42314826365 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 270 6 = 42314826365 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 270 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 276 6 = 42634255096 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 276 6 = 42634255096 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 276 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 282 6 = 42987657842 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 282 6 = 42987657842 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 282 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 288 6 = 43371499093 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 288 6 = 43371499093 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 288 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 294 5 = 36456591559 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 294 5 = 36456591559 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 294 5).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 264 35 = 249798159214 := by
  have a0 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 264 6 = 42033329259 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 264 12 = 84348155624 :=
    tripleJoin 264 6 6 42033329259 42314826365 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 264 18 = 126982410720 :=
    tripleJoin 264 12 6 84348155624 42634255096 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 264 24 = 169970068562 :=
    tripleJoin 264 18 6 126982410720 42987657842 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 264 30 = 213341567655 :=
    tripleJoin 264 24 6 169970068562 43371499093 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 264 35 = 249798159214 :=
    tripleJoin 264 30 5 213341567655 36456591559 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C613T5
