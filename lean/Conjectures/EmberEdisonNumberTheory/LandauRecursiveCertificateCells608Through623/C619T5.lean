import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C619T5

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 264 6 = 43361038039 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 264 6 = 43361038039 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 264 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 270 6 = 43629279181 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 270 6 = 43629279181 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 270 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 276 6 = 43936323173 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 276 6 = 43936323173 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 276 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 282 6 = 44278731969 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 282 6 = 44278731969 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 282 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 288 6 = 44652643396 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 288 6 = 44652643396 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 288 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 294 5 = 37516799573 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 294 5 = 37516799573 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 294 5).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 264 35 = 257374815331 := by
  have a0 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 264 6 = 43361038039 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 264 12 = 86990317220 :=
    tripleJoin 264 6 6 43361038039 43629279181 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 264 18 = 130926640393 :=
    tripleJoin 264 12 6 86990317220 43936323173 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 264 24 = 175205372362 :=
    tripleJoin 264 18 6 130926640393 44278731969 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 264 30 = 219858015758 :=
    tripleJoin 264 24 6 175205372362 44652643396 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 264 35 = 257374815331 :=
    tripleJoin 264 30 5 219858015758 37516799573 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C619T5
