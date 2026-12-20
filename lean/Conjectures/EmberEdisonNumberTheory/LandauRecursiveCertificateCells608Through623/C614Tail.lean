import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep.TailSweep

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614Tail

private theorem tailAdd (start left right : Nat) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 start (left + right) =
      Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 start left +
        Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 (start + left) right := by
  unfold Landau.recursiveTailChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 614 1200) 160 (start + j)) left right

private theorem tailJoin (start left right x y : Nat)
    (hleft : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 start left = x)
    (hright : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 (start + left) right = y) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 start (left + right) = x + y :=
  (tailAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 0 8 = 90062194965 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 8 8 = 80476703100 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 16 8 = 70870043841 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 24 8 = 61359052117 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 32 8 = 51105789569 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 40 8 = 40589665041 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 48 8 = 29582465579 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 56 8 = 18630467642 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 64 8 = 7325336637 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 72 3 = 135006372 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem qZero : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 75 85 = 0 := by
  exact Landau.CertificateCell736Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check (Landau.recursiveAlphaBounds 614 1200) 160 75 85 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem val : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 614 1200) 160 = 450136724863 := by
  have b0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 0 8 = 90062194965 := q0
  have b1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 0 16 = 170538898065 :=
    tailJoin 0 8 8 90062194965 80476703100 b0 q1
  have b2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 0 24 = 241408941906 :=
    tailJoin 0 16 8 170538898065 70870043841 b1 q2
  have b3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 0 32 = 302767994023 :=
    tailJoin 0 24 8 241408941906 61359052117 b2 q3
  have b4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 0 40 = 353873783592 :=
    tailJoin 0 32 8 302767994023 51105789569 b3 q4
  have b5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 0 48 = 394463448633 :=
    tailJoin 0 40 8 353873783592 40589665041 b4 q5
  have b6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 0 56 = 424045914212 :=
    tailJoin 0 48 8 394463448633 29582465579 b5 q6
  have b7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 0 64 = 442676381854 :=
    tailJoin 0 56 8 424045914212 18630467642 b6 q7
  have b8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 0 72 = 450001718491 :=
    tailJoin 0 64 8 442676381854 7325336637 b7 q8
  have b9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 0 75 = 450136724863 :=
    tailJoin 0 72 3 450001718491 135006372 b8 q9
  have b10 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 0 160 = 450136724863 :=
    tailJoin 0 75 85 450136724863 0 b9 qZero
  have hfull : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 0 160 = 450136724863 := b10
  have hok : 0 < (Landau.recursiveAlphaBounds 614 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 614 1200).tauMax < (Landau.recursiveAlphaBounds 614 1200).aMin := by decide
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 614 1200) 160 [160] (by decide)).trans ?_
  rw [ite_eq_left hok]
  change ([Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 614 1200) 160 0 160] : List Nat).sum = 450136724863
  rw [hfull]
  rfl

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C614Tail
