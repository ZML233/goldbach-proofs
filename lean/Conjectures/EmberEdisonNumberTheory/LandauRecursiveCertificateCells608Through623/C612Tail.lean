import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep.TailSweep

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612Tail

private theorem tailAdd (start left right : Nat) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 start (left + right) =
      Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 start left +
        Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 (start + left) right := by
  unfold Landau.recursiveTailChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 612 1200) 160 (start + j)) left right

private theorem tailJoin (start left right x y : Nat)
    (hleft : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 start left = x)
    (hright : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 (start + left) right = y) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 start (left + right) = x + y :=
  (tailAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 0 8 = 89799978888 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 8 8 = 80271609226 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 16 8 = 70703504312 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 24 8 = 61236357182 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 32 8 = 50969353061 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 40 8 = 40520786761 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 48 8 = 29586111325 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 56 8 = 18790890292 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 64 8 = 7638952041 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 72 4 = 158031068 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem qZero : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 76 84 = 0 := by
  exact Landau.CertificateCell736Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check (Landau.recursiveAlphaBounds 612 1200) 160 76 84 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem val : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 612 1200) 160 = 449675574156 := by
  have b0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 0 8 = 89799978888 := q0
  have b1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 0 16 = 170071588114 :=
    tailJoin 0 8 8 89799978888 80271609226 b0 q1
  have b2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 0 24 = 240775092426 :=
    tailJoin 0 16 8 170071588114 70703504312 b1 q2
  have b3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 0 32 = 302011449608 :=
    tailJoin 0 24 8 240775092426 61236357182 b2 q3
  have b4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 0 40 = 352980802669 :=
    tailJoin 0 32 8 302011449608 50969353061 b3 q4
  have b5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 0 48 = 393501589430 :=
    tailJoin 0 40 8 352980802669 40520786761 b4 q5
  have b6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 0 56 = 423087700755 :=
    tailJoin 0 48 8 393501589430 29586111325 b5 q6
  have b7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 0 64 = 441878591047 :=
    tailJoin 0 56 8 423087700755 18790890292 b6 q7
  have b8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 0 72 = 449517543088 :=
    tailJoin 0 64 8 441878591047 7638952041 b7 q8
  have b9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 0 76 = 449675574156 :=
    tailJoin 0 72 4 449517543088 158031068 b8 q9
  have b10 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 0 160 = 449675574156 :=
    tailJoin 0 76 84 449675574156 0 b9 qZero
  have hfull : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 0 160 = 449675574156 := b10
  have hok : 0 < (Landau.recursiveAlphaBounds 612 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 612 1200).tauMax < (Landau.recursiveAlphaBounds 612 1200).aMin := by decide
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 612 1200) 160 [160] (by decide)).trans ?_
  rw [ite_eq_left hok]
  change ([Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 612 1200) 160 0 160] : List Nat).sum = 449675574156
  rw [hfull]
  rfl

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C612Tail
