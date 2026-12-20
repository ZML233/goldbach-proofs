import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C623T4

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 228 6 = 40929908319 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 228 6 = 40929908319 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 228 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 234 6 = 41732487806 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 234 6 = 41732487806 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 234 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 240 6 = 42496789151 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 240 6 = 42496789151 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 240 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 246 6 = 43224841337 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 246 6 = 43224841337 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 246 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 252 6 = 43853203710 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 252 6 = 43853203710 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 252 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 258 6 = 44087324251 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 258 6 = 44087324251 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 258 6).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 228 36 = 256324554574 := by
  have a0 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 228 6 = 40929908319 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 228 12 = 82662396125 :=
    tripleJoin 228 6 6 40929908319 41732487806 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 228 18 = 125159185276 :=
    tripleJoin 228 12 6 82662396125 42496789151 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 228 24 = 168384026613 :=
    tripleJoin 228 18 6 125159185276 43224841337 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 228 30 = 212237230323 :=
    tripleJoin 228 24 6 168384026613 43853203710 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 228 36 = 256324554574 :=
    tripleJoin 228 30 6 212237230323 44087324251 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C623T4
