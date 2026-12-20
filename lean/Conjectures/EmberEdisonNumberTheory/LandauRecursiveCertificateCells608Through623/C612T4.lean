import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T4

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 228 6 = 38579410432 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 228 6 = 38579410432 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 228 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 234 6 = 39346847261 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 234 6 = 39346847261 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 234 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 240 6 = 40078548241 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 240 6 = 40078548241 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 240 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 246 6 = 40776399413 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 246 6 = 40776399413 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 246 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 252 6 = 41337586009 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 252 6 = 41337586009 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 252 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 258 6 = 41564614676 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 258 6 = 41564614676 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 258 6).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 228 36 = 241683406032 := by
  have a0 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 228 6 = 38579410432 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 228 12 = 77926257693 :=
    tripleJoin 228 6 6 38579410432 39346847261 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 228 18 = 118004805934 :=
    tripleJoin 228 12 6 77926257693 40078548241 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 228 24 = 158781205347 :=
    tripleJoin 228 18 6 118004805934 40776399413 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 228 30 = 200118791356 :=
    tripleJoin 228 24 6 158781205347 41337586009 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 612 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 612 - 3) (72 * 1200 * 300)) 228 36 = 241683406032 :=
    tripleJoin 228 30 6 200118791356 41564614676 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612T4
