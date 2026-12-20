import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C613T2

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 120 12 = 47232717031 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 120 12 = 47232717031 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 120 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 132 12 = 50698189027 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 132 12 = 50698189027 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 132 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 144 12 = 53191029711 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 144 12 = 53191029711 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 144 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 156 12 = 54832917585 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 156 12 = 54832917585 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 156 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 168 12 = 58642347653 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 168 12 = 58642347653 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 168 12).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 120 60 = 264597201007 := by
  have a0 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 120 12 = 47232717031 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 120 24 = 97930906058 :=
    tripleJoin 120 12 12 47232717031 50698189027 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 120 36 = 151121935769 :=
    tripleJoin 120 24 12 97930906058 53191029711 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 120 48 = 205954853354 :=
    tripleJoin 120 36 12 151121935769 54832917585 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 613 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 613 - 3) (72 * 1200 * 300)) 120 60 = 264597201007 :=
    tripleJoin 120 48 12 205954853354 58642347653 a3 p4
  exact a4

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C613T2
