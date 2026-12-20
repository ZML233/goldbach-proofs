import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620T3

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 180 8 = 43283690723 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 180 8 = 43283690723 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 180 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 188 8 = 45337514205 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 188 8 = 45337514205 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 188 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 196 8 = 47268287839 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 196 8 = 47268287839 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 196 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 204 8 = 49077517457 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 204 8 = 49077517457 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 204 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 212 8 = 50771222593 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 212 8 = 50771222593 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 212 8).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 220 8 = 52356819895 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 220 8 = 52356819895 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 220 8).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 180 48 = 288095052712 := by
  have a0 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 180 8 = 43283690723 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 180 16 = 88621204928 :=
    tripleJoin 180 8 8 43283690723 45337514205 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 180 24 = 135889492767 :=
    tripleJoin 180 16 8 88621204928 47268287839 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 180 32 = 184967010224 :=
    tripleJoin 180 24 8 135889492767 49077517457 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 180 40 = 235738232817 :=
    tripleJoin 180 32 8 184967010224 50771222593 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 180 48 = 288095052712 :=
    tripleJoin 180 40 8 235738232817 52356819895 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620T3
