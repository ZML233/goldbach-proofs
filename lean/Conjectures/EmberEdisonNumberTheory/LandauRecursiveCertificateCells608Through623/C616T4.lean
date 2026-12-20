import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C616T4

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 228 6 = 39423722442 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 228 6 = 39423722442 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 228 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 234 6 = 40203119181 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 234 6 = 40203119181 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 234 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 240 6 = 40945910475 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 240 6 = 40945910475 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 240 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 246 6 = 41654041647 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 246 6 = 41654041647 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 246 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 252 6 = 42247818064 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 252 6 = 42247818064 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 252 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 258 6 = 42476353107 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 258 6 = 42476353107 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 258 6).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 228 36 = 246950964916 := by
  have a0 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 228 6 = 39423722442 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 228 12 = 79626841623 :=
    tripleJoin 228 6 6 39423722442 40203119181 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 228 18 = 120572752098 :=
    tripleJoin 228 12 6 79626841623 40945910475 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 228 24 = 162226793745 :=
    tripleJoin 228 18 6 120572752098 41654041647 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 228 30 = 204474611809 :=
    tripleJoin 228 24 6 162226793745 42247818064 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 616 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 616 - 3) (72 * 1200 * 300)) 228 36 = 246950964916 :=
    tripleJoin 228 30 6 204474611809 42476353107 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C616T4
