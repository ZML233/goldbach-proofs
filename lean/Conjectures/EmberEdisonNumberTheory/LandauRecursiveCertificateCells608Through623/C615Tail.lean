import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep.TailSweep

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C615Tail

private theorem tailAdd (start left right : Nat) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 start (left + right) =
      Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 start left +
        Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 (start + left) right := by
  unfold Landau.recursiveTailChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 615 1200) 160 (start + j)) left right

private theorem tailJoin (start left right x y : Nat)
    (hleft : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 start left = x)
    (hright : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 (start + left) right = y) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 start (left + right) = x + y :=
  (tailAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 0 8 = 90184244138 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 8 8 = 80584483550 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 16 8 = 70950992855 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 24 8 = 61305291968 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 32 8 = 51173281680 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 40 8 = 40623203055 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 48 8 = 29580018859 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 56 8 = 18507914013 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 64 8 = 7249278932 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 72 3 = 123473246 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem qZero : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 75 85 = 0 := by
  exact Landau.CertificateCell736Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check (Landau.recursiveAlphaBounds 615 1200) 160 75 85 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem val : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 615 1200) 160 = 450282182296 := by
  have b0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 0 8 = 90184244138 := q0
  have b1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 0 16 = 170768727688 :=
    tailJoin 0 8 8 90184244138 80584483550 b0 q1
  have b2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 0 24 = 241719720543 :=
    tailJoin 0 16 8 170768727688 70950992855 b1 q2
  have b3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 0 32 = 303025012511 :=
    tailJoin 0 24 8 241719720543 61305291968 b2 q3
  have b4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 0 40 = 354198294191 :=
    tailJoin 0 32 8 303025012511 51173281680 b3 q4
  have b5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 0 48 = 394821497246 :=
    tailJoin 0 40 8 354198294191 40623203055 b4 q5
  have b6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 0 56 = 424401516105 :=
    tailJoin 0 48 8 394821497246 29580018859 b5 q6
  have b7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 0 64 = 442909430118 :=
    tailJoin 0 56 8 424401516105 18507914013 b6 q7
  have b8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 0 72 = 450158709050 :=
    tailJoin 0 64 8 442909430118 7249278932 b7 q8
  have b9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 0 75 = 450282182296 :=
    tailJoin 0 72 3 450158709050 123473246 b8 q9
  have b10 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 0 160 = 450282182296 :=
    tailJoin 0 75 85 450282182296 0 b9 qZero
  have hfull : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 0 160 = 450282182296 := b10
  have hok : 0 < (Landau.recursiveAlphaBounds 615 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 615 1200).tauMax < (Landau.recursiveAlphaBounds 615 1200).aMin := by decide
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 615 1200) 160 [160] (by decide)).trans ?_
  rw [ite_eq_left hok]
  change ([Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 615 1200) 160 0 160] : List Nat).sum = 450282182296
  rw [hfull]
  rfl

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C615Tail
