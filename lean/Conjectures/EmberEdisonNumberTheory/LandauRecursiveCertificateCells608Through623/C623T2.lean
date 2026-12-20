import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C623T2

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
private theorem p0 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 120 12 = 50350506123 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 120 12 = 50350506123 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 120 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p1 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 132 12 = 54216002706 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 132 12 = 54216002706 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 132 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 144 12 = 57077307339 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 144 12 = 57077307339 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 144 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p3 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 156 12 = 58926025551 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 156 12 = 58926025551 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 156 12).symm.trans h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p4 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 168 12 = 61961887801 := by
  have h : Landau.CertificateCell736Replay.OrderedCover.tripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 168 12 = 61961887801 := by
    decide +kernel
  exact (Landau.CertificateCell736Replay.OrderedCover.tripleChunk_eq 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 168 12).symm.trans h

set_option maxRecDepth 10000 in
theorem val : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 120 60 = 282531729520 := by
  have a0 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 120 12 = 50350506123 := p0
  have a1 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 120 24 = 104566508829 :=
    tripleJoin 120 12 12 50350506123 54216002706 a0 p1
  have a2 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 120 36 = 161643816168 :=
    tripleJoin 120 24 12 104566508829 57077307339 a1 p2
  have a3 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 120 48 = 220569841719 :=
    tripleJoin 120 36 12 161643816168 58926025551 a2 p3
  have a4 : Landau.weightedTripleChunk 1200 300 623 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 623 - 3) (72 * 1200 * 300)) 120 60 = 282531729520 :=
    tripleJoin 120 48 12 220569841719 61961887801 a3 p4
  exact a4

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C623T2
