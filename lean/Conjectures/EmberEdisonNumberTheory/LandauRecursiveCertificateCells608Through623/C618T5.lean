import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C618T5

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 264 6 = 43148935787 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 264 6 = 43148935787 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 264 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 270 6 = 43417860151 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 270 6 = 43417860151 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 270 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 276 6 = 43725631278 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 276 6 = 43725631278 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 276 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 282 6 = 44068646381 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 282 6 = 44068646381 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 282 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 288 6 = 44443012269 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 288 6 = 44443012269 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 288 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 294 5 = 37342497116 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 294 5 = 37342497116 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 294 5).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 264 35 = 256146582982 := by
  have a0 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 264 6 = 43148935787 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 264 12 = 86566795938 :=
    tripleJoin 264 6 6 43148935787 43417860151 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 264 18 = 130292427216 :=
    tripleJoin 264 12 6 86566795938 43725631278 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 264 24 = 174361073597 :=
    tripleJoin 264 18 6 130292427216 44068646381 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 264 30 = 218804085866 :=
    tripleJoin 264 24 6 174361073597 44443012269 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 618 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 618 - 3) (72 * 1200 * 300)) 264 35 = 256146582982 :=
    tripleJoin 264 30 5 218804085866 37342497116 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C618T5
