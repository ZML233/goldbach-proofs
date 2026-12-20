import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620T4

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 228 6 = 40247336796 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 228 6 = 40247336796 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 228 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 234 6 = 41042517433 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 234 6 = 41042517433 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 234 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 240 6 = 41799958125 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 240 6 = 41799958125 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 240 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 246 6 = 42521672510 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 246 6 = 42521672510 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 246 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 252 6 = 43145916761 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 252 6 = 43145916761 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 252 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 258 6 = 43386607664 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 258 6 = 43386607664 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 258 6).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 228 36 = 252144009289 := by
  have a0 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 228 6 = 40247336796 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 228 12 = 81289854229 :=
    tripleJoin 228 6 6 40247336796 41042517433 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 228 18 = 123089812354 :=
    tripleJoin 228 12 6 81289854229 41799958125 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 228 24 = 165611484864 :=
    tripleJoin 228 18 6 123089812354 42521672510 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 228 30 = 208757401625 :=
    tripleJoin 228 24 6 165611484864 43145916761 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 620 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 620 - 3) (72 * 1200 * 300)) 228 36 = 252144009289 :=
    tripleJoin 228 30 6 208757401625 43386607664 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C620T4
