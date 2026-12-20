import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C608T4

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 228 6 = 37792027588 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 228 6 = 37792027588 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 228 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 234 6 = 38544251189 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 234 6 = 38544251189 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 234 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 240 6 = 39261874841 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 240 6 = 39261874841 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 240 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 246 6 = 39946686905 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 246 6 = 39946686905 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 246 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 252 6 = 40475009921 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 252 6 = 40475009921 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 252 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 258 6 = 40698643953 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 258 6 = 40698643953 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 258 6).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 228 36 = 236718494397 := by
  have a0 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 228 6 = 37792027588 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 228 12 = 76336278777 :=
    tripleJoin 228 6 6 37792027588 38544251189 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 228 18 = 115598153618 :=
    tripleJoin 228 12 6 76336278777 39261874841 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 228 24 = 155544840523 :=
    tripleJoin 228 18 6 115598153618 39946686905 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 228 30 = 196019850444 :=
    tripleJoin 228 24 6 155544840523 40475009921 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 608 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 608 - 3) (72 * 1200 * 300)) 228 36 = 236718494397 :=
    tripleJoin 228 30 6 196019850444 40698643953 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C608T4
