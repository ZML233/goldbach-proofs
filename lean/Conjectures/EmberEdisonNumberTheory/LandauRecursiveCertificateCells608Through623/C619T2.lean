import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C619T2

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 120 12 = 49087397906 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 120 12 = 49087397906 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 120 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 132 12 = 52790948858 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 132 12 = 52790948858 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 132 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 144 12 = 55503020786 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 144 12 = 55503020786 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 144 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 156 12 = 57224164015 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 156 12 = 57224164015 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 156 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 168 12 = 60539622817 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 168 12 = 60539622817 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 168 12).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 120 60 = 275145154382 := by
  have a0 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 120 12 = 49087397906 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 120 24 = 101878346764 :=
    tripleJoin 120 12 12 49087397906 52790948858 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 120 36 = 157381367550 :=
    tripleJoin 120 24 12 101878346764 55503020786 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 120 48 = 214605531565 :=
    tripleJoin 120 36 12 157381367550 57224164015 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 619 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 619 - 3) (72 * 1200 * 300)) 120 60 = 275145154382 :=
    tripleJoin 120 48 12 214605531565 60539622817 a3 p4
  exact a4

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C619T2
