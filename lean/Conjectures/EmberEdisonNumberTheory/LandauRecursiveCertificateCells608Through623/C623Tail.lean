import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep.TailSweep

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C623Tail

private theorem tailAdd (start left right : Nat) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 start (left + right) =
      Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 start left +
        Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 (start + left) right := by
  unfold Landau.recursiveTailChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 623 1200) 160 (start + j)) left right

private theorem tailJoin (start left right x y : Nat)
    (hleft : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 start left = x)
    (hright : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 (start + left) right = y) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 start (left + right) = x + y :=
  (tailAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 0 8 = 91085661475 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 8 8 = 81345280939 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 16 8 = 71532580046 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 24 8 = 61663477017 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 32 8 = 51221309319 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 40 8 = 40224835585 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 48 8 = 29384900204 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 56 8 = 17924635370 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 64 8 = 6305617339 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 72 3 = 0 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem qZero : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 75 85 = 0 := by
  exact Landau.CertificateCell736Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check (Landau.recursiveAlphaBounds 623 1200) 160 75 85 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem val : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 623 1200) 160 = 450688297294 := by
  have b0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 0 8 = 91085661475 := q0
  have b1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 0 16 = 172430942414 :=
    tailJoin 0 8 8 91085661475 81345280939 b0 q1
  have b2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 0 24 = 243963522460 :=
    tailJoin 0 16 8 172430942414 71532580046 b1 q2
  have b3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 0 32 = 305626999477 :=
    tailJoin 0 24 8 243963522460 61663477017 b2 q3
  have b4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 0 40 = 356848308796 :=
    tailJoin 0 32 8 305626999477 51221309319 b3 q4
  have b5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 0 48 = 397073144381 :=
    tailJoin 0 40 8 356848308796 40224835585 b4 q5
  have b6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 0 56 = 426458044585 :=
    tailJoin 0 48 8 397073144381 29384900204 b5 q6
  have b7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 0 64 = 444382679955 :=
    tailJoin 0 56 8 426458044585 17924635370 b6 q7
  have b8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 0 72 = 450688297294 :=
    tailJoin 0 64 8 444382679955 6305617339 b7 q8
  have b9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 0 75 = 450688297294 :=
    tailJoin 0 72 3 450688297294 0 b8 q9
  have b10 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 0 160 = 450688297294 :=
    tailJoin 0 75 85 450688297294 0 b9 qZero
  have hfull : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 0 160 = 450688297294 := b10
  have hok : 0 < (Landau.recursiveAlphaBounds 623 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 623 1200).tauMax < (Landau.recursiveAlphaBounds 623 1200).aMin := by decide
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 623 1200) 160 [160] (by decide)).trans ?_
  rw [ite_eq_left hok]
  change ([Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 623 1200) 160 0 160] : List Nat).sum = 450688297294
  rw [hfull]
  rfl

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C623Tail
