import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep.TailSweep

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C613Tail

private theorem tailAdd (start left right : Nat) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 start (left + right) =
      Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 start left +
        Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 (start + left) right := by
  unfold Landau.recursiveTailChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 613 1200) 160 (start + j)) left right

private theorem tailJoin (start left right x y : Nat)
    (hleft : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 start left = x)
    (hright : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 (start + left) right = y) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 start (left + right) = x + y :=
  (tailAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 0 8 = 89936347487 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 8 8 = 80372555494 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 16 8 = 70785437509 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 24 8 = 61265245704 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 32 8 = 51037696250 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 40 8 = 40554763264 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 48 8 = 29584137293 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 56 8 = 18669759135 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 64 8 = 7480458224 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 72 4 = 146493876 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem qZero : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 76 84 = 0 := by
  exact Landau.CertificateCell736Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check (Landau.recursiveAlphaBounds 613 1200) 160 76 84 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem val : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 613 1200) 160 = 449832894236 := by
  have b0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 0 8 = 89936347487 := q0
  have b1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 0 16 = 170308902981 :=
    tailJoin 0 8 8 89936347487 80372555494 b0 q1
  have b2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 0 24 = 241094340490 :=
    tailJoin 0 16 8 170308902981 70785437509 b1 q2
  have b3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 0 32 = 302359586194 :=
    tailJoin 0 24 8 241094340490 61265245704 b2 q3
  have b4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 0 40 = 353397282444 :=
    tailJoin 0 32 8 302359586194 51037696250 b3 q4
  have b5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 0 48 = 393952045708 :=
    tailJoin 0 40 8 353397282444 40554763264 b4 q5
  have b6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 0 56 = 423536183001 :=
    tailJoin 0 48 8 393952045708 29584137293 b5 q6
  have b7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 0 64 = 442205942136 :=
    tailJoin 0 56 8 423536183001 18669759135 b6 q7
  have b8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 0 72 = 449686400360 :=
    tailJoin 0 64 8 442205942136 7480458224 b7 q8
  have b9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 0 76 = 449832894236 :=
    tailJoin 0 72 4 449686400360 146493876 b8 q9
  have b10 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 0 160 = 449832894236 :=
    tailJoin 0 76 84 449832894236 0 b9 qZero
  have hfull : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 0 160 = 449832894236 := b10
  have hok : 0 < (Landau.recursiveAlphaBounds 613 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 613 1200).tauMax < (Landau.recursiveAlphaBounds 613 1200).aMin := by decide
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 613 1200) 160 [160] (by decide)).trans ?_
  rw [ite_eq_left hok]
  change ([Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 613 1200) 160 0 160] : List Nat).sum = 449832894236
  rw [hfull]
  rfl

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C613Tail
