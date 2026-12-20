import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621T4

private theorem tripleAdd (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) start (left + right) =
      Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) start left +
        Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

private theorem tripleJoin (start left right x y : Nat)
    (hleft : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) start left = x)
    (hright : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p0 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 228 6 = 40487396874 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 228 6 = 40487396874 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 228 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 234 6 = 41283811112 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 234 6 = 41283811112 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 234 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 240 6 = 42042379016 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 240 6 = 42042379016 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 240 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 246 6 = 42765143191 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 246 6 = 42765143191 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 246 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 252 6 = 43389784934 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 252 6 = 43389784934 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 252 6).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 258 6 = 43627389685 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 258 6 = 43627389685 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 258 6).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 228 36 = 253595904812 := by
  have a0 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 228 6 = 40487396874 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 228 12 = 81771207986 :=
    tripleJoin 228 6 6 40487396874 41283811112 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 228 18 = 123813587002 :=
    tripleJoin 228 12 6 81771207986 42042379016 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 228 24 = 166578730193 :=
    tripleJoin 228 18 6 123813587002 42765143191 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 228 30 = 209968515127 :=
    tripleJoin 228 24 6 166578730193 43389784934 a3 p4
  have a5 : Landau.weightedTripleChunk 1200 300 621 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 621 - 3) (72 * 1200 * 300)) 228 36 = 253595904812 :=
    tripleJoin 228 30 6 209968515127 43627389685 a4 p5
  exact a5

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C621T4
