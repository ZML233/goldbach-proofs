import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T5

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 264 6 = 41808087624 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 264 6 = 41808087624 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 264 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 270 6 = 42092554296 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 270 6 = 42092554296 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 270 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 276 6 = 42414688535 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 276 6 = 42414688535 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 276 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 282 6 = 42770520030 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 282 6 = 42770520030 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 282 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 288 6 = 43156714391 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 288 6 = 43156714391 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 288 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 294 5 = 36279336841 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 294 5 = 36279336841 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 294 5).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 264 35 = 248521901717 := by
  have a0 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 264 6 = 41808087624 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 264 12 = 83900641920 :=
    tripleJoin 264 6 6 41808087624 42092554296 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 264 18 = 126315330455 :=
    tripleJoin 264 12 6 83900641920 42414688535 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 264 24 = 169085850485 :=
    tripleJoin 264 18 6 126315330455 42770520030 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 264 30 = 212242564876 :=
    tripleJoin 264 24 6 169085850485 43156714391 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 264 35 = 248521901717 :=
    tripleJoin 264 30 5 212242564876 36279336841 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T5
