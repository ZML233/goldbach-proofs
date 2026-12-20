import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep.TailSweep

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C617Tail

private theorem tailAdd (start left right : Nat) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 start (left + right) =
      Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 start left +
        Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 (start + left) right := by
  unfold Landau.recursiveTailChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 617 1200) 160 (start + j)) left right

private theorem tailJoin (start left right x y : Nat)
    (hleft : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 start left = x)
    (hright : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 (start + left) right = y) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 start (left + right) = x + y :=
  (tailAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 0 8 = 90383545038 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 8 8 = 80794789100 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 16 8 = 71110489534 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 24 8 = 61410311075 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 32 8 = 51308426175 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 40 8 = 40690302129 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 48 8 = 29574125175 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 56 8 = 18344899179 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 64 8 = 6934320844 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 72 3 = 100269796 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem qZero : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 75 85 = 0 := by
  exact Landau.CertificateCell736Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check (Landau.recursiveAlphaBounds 617 1200) 160 75 85 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem val : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 617 1200) 160 = 450651478045 := by
  have b0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 0 8 = 90383545038 := q0
  have b1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 0 16 = 171178334138 :=
    tailJoin 0 8 8 90383545038 80794789100 b0 q1
  have b2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 0 24 = 242288823672 :=
    tailJoin 0 16 8 171178334138 71110489534 b1 q2
  have b3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 0 32 = 303699134747 :=
    tailJoin 0 24 8 242288823672 61410311075 b2 q3
  have b4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 0 40 = 355007560922 :=
    tailJoin 0 32 8 303699134747 51308426175 b3 q4
  have b5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 0 48 = 395697863051 :=
    tailJoin 0 40 8 355007560922 40690302129 b4 q5
  have b6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 0 56 = 425271988226 :=
    tailJoin 0 48 8 395697863051 29574125175 b5 q6
  have b7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 0 64 = 443616887405 :=
    tailJoin 0 56 8 425271988226 18344899179 b6 q7
  have b8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 0 72 = 450551208249 :=
    tailJoin 0 64 8 443616887405 6934320844 b7 q8
  have b9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 0 75 = 450651478045 :=
    tailJoin 0 72 3 450551208249 100269796 b8 q9
  have b10 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 0 160 = 450651478045 :=
    tailJoin 0 75 85 450651478045 0 b9 qZero
  have hfull : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 0 160 = 450651478045 := b10
  have hok : 0 < (Landau.recursiveAlphaBounds 617 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 617 1200).tauMax < (Landau.recursiveAlphaBounds 617 1200).aMin := by decide
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 617 1200) 160 [160] (by decide)).trans ?_
  rw [ite_eq_left hok]
  change ([Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 617 1200) 160 0 160] : List Nat).sum = 450651478045
  rw [hfull]
  rfl

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C617Tail
