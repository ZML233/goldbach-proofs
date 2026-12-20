import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C619T4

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 228 6 = 40050088368 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 228 6 = 40050088368 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 228 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 234 6 = 40840383531 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 234 6 = 40840383531 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 234 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 240 6 = 41593273176 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 240 6 = 41593273176 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 240 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 246 6 = 42310771018 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 246 6 = 42310771018 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 246 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 252 6 = 42910821917 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 252 6 = 42910821917 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 252 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 258 6 = 43134985474 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 258 6 = 43134985474 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 258 6).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 228 36 = 250840323484 := by
  have a0 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 228 6 = 40050088368 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 228 12 = 80890471899 :=
    tripleJoin 228 6 6 40050088368 40840383531 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 228 18 = 122483745075 :=
    tripleJoin 228 12 6 80890471899 41593273176 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 228 24 = 164794516093 :=
    tripleJoin 228 18 6 122483745075 42310771018 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 228 30 = 207705338010 :=
    tripleJoin 228 24 6 164794516093 42910821917 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 228 36 = 250840323484 :=
    tripleJoin 228 30 6 207705338010 43134985474 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C619T4
