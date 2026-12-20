import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep.TailSweep

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C619Tail

private theorem tailAdd (start left right : Nat) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 start (left + right) =
      Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 start left +
        Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 (start + left) right := by
  unfold Landau.recursiveTailChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 619 1200) 160 (start + j)) left right

private theorem tailJoin (start left right x y : Nat)
    (hleft : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 start left = x)
    (hright : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 (start + left) right = y) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 start (left + right) = x + y :=
  (tailAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 0 8 = 90574832173 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 8 8 = 81008427289 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 16 8 = 71195237431 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 24 8 = 61578325406 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 32 8 = 51280690781 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 40 8 = 40265767303 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 48 8 = 29567644334 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 56 8 = 18178493337 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 64 8 = 6697370989 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 72 3 = 76882869 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem qZero : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 75 85 = 0 := by
  exact Landau.CertificateCell736Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check (Landau.recursiveAlphaBounds 619 1200) 160 75 85 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem val : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 619 1200) 160 = 450423671912 := by
  have b0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 0 8 = 90574832173 := q0
  have b1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 0 16 = 171583259462 :=
    tailJoin 0 8 8 90574832173 81008427289 b0 q1
  have b2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 0 24 = 242778496893 :=
    tailJoin 0 16 8 171583259462 71195237431 b1 q2
  have b3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 0 32 = 304356822299 :=
    tailJoin 0 24 8 242778496893 61578325406 b2 q3
  have b4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 0 40 = 355637513080 :=
    tailJoin 0 32 8 304356822299 51280690781 b3 q4
  have b5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 0 48 = 395903280383 :=
    tailJoin 0 40 8 355637513080 40265767303 b4 q5
  have b6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 0 56 = 425470924717 :=
    tailJoin 0 48 8 395903280383 29567644334 b5 q6
  have b7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 0 64 = 443649418054 :=
    tailJoin 0 56 8 425470924717 18178493337 b6 q7
  have b8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 0 72 = 450346789043 :=
    tailJoin 0 64 8 443649418054 6697370989 b7 q8
  have b9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 0 75 = 450423671912 :=
    tailJoin 0 72 3 450346789043 76882869 b8 q9
  have b10 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 0 160 = 450423671912 :=
    tailJoin 0 75 85 450423671912 0 b9 qZero
  have hfull : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 0 160 = 450423671912 := b10
  have hok : 0 < (Landau.recursiveAlphaBounds 619 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 619 1200).tauMax < (Landau.recursiveAlphaBounds 619 1200).aMin := by decide
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 619 1200) 160 [160] (by decide)).trans ?_
  rw [ite_eq_left hok]
  change ([Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 619 1200) 160 0 160] : List Nat).sum = 450423671912
  rw [hfull]
  rfl

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C619Tail
