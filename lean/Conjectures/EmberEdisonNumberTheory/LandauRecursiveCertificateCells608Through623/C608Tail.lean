import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep.TailSweep

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C608Tail

private theorem tailAdd (start left right : Nat) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 start (left + right) =
      Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 start left +
        Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 (start + left) right := by
  unfold Landau.recursiveTailChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 608 1200) 160 (start + j)) left right

private theorem tailJoin (start left right x y : Nat)
    (hleft : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 start left = x)
    (hright : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 (start + left) right = y) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 start (left + right) = x + y :=
  (tailAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 0 8 = 89293949244 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 8 8 = 79923614985 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 16 8 = 70558209808 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 24 8 = 60915658758 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 32 8 = 50695884853 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 40 8 = 40381707772 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 48 8 = 29752895875 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 56 8 = 19023427207 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 64 8 = 8016617473 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 72 4 = 219196418 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem qZero : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 76 84 = 0 := by
  exact Landau.CertificateCell736Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check (Landau.recursiveAlphaBounds 608 1200) 160 76 84 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem val : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 608 1200) 160 = 448781162393 := by
  have b0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 0 8 = 89293949244 := q0
  have b1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 0 16 = 169217564229 :=
    tailJoin 0 8 8 89293949244 79923614985 b0 q1
  have b2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 0 24 = 239775774037 :=
    tailJoin 0 16 8 169217564229 70558209808 b1 q2
  have b3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 0 32 = 300691432795 :=
    tailJoin 0 24 8 239775774037 60915658758 b2 q3
  have b4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 0 40 = 351387317648 :=
    tailJoin 0 32 8 300691432795 50695884853 b3 q4
  have b5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 0 48 = 391769025420 :=
    tailJoin 0 40 8 351387317648 40381707772 b4 q5
  have b6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 0 56 = 421521921295 :=
    tailJoin 0 48 8 391769025420 29752895875 b5 q6
  have b7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 0 64 = 440545348502 :=
    tailJoin 0 56 8 421521921295 19023427207 b6 q7
  have b8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 0 72 = 448561965975 :=
    tailJoin 0 64 8 440545348502 8016617473 b7 q8
  have b9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 0 76 = 448781162393 :=
    tailJoin 0 72 4 448561965975 219196418 b8 q9
  have b10 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 0 160 = 448781162393 :=
    tailJoin 0 76 84 448781162393 0 b9 qZero
  have hfull : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 0 160 = 448781162393 := b10
  have hok : 0 < (Landau.recursiveAlphaBounds 608 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 608 1200).tauMax < (Landau.recursiveAlphaBounds 608 1200).aMin := by decide
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 608 1200) 160 [160] (by decide)).trans ?_
  rw [ite_eq_left hok]
  change ([Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 608 1200) 160 0 160] : List Nat).sum = 448781162393
  rw [hfull]
  rfl

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C608Tail
