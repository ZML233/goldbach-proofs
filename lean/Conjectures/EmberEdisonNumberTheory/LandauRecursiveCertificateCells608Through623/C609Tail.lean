import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep.TailSweep

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609Tail

private theorem tailAdd (start left right : Nat) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 start (left + right) =
      Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 start left +
        Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 (start + left) right := by
  unfold Landau.recursiveTailChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 609 1200) 160 (start + j)) left right

private theorem tailJoin (start left right x y : Nat)
    (hleft : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 start left = x)
    (hright : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 (start + left) right = y) :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 start (left + right) = x + y :=
  (tailAdd start left right).trans (congrArg₂ Nat.add hleft hright)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 0 8 = 89416414361 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 8 8 = 80030919184 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 16 8 = 70584956887 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 24 8 = 61015342723 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 32 8 = 50764674361 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 40 8 = 40417048154 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 48 8 = 29670897581 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 56 8 = 18986430091 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 64 8 = 7943099555 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem q9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 72 4 = 195942302 := by
  rw [← Landau.recursiveTailChunkFast_eq, ← Landau.recursiveTailChunkSweep_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem qZero : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 76 84 = 0 := by
  exact Landau.CertificateCell736Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check (Landau.recursiveAlphaBounds 609 1200) 160 76 84 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem val : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 609 1200) 160 = 449025725199 := by
  have b0 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 0 8 = 89416414361 := q0
  have b1 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 0 16 = 169447333545 :=
    tailJoin 0 8 8 89416414361 80030919184 b0 q1
  have b2 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 0 24 = 240032290432 :=
    tailJoin 0 16 8 169447333545 70584956887 b1 q2
  have b3 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 0 32 = 301047633155 :=
    tailJoin 0 24 8 240032290432 61015342723 b2 q3
  have b4 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 0 40 = 351812307516 :=
    tailJoin 0 32 8 301047633155 50764674361 b3 q4
  have b5 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 0 48 = 392229355670 :=
    tailJoin 0 40 8 351812307516 40417048154 b4 q5
  have b6 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 0 56 = 421900253251 :=
    tailJoin 0 48 8 392229355670 29670897581 b5 q6
  have b7 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 0 64 = 440886683342 :=
    tailJoin 0 56 8 421900253251 18986430091 b6 q7
  have b8 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 0 72 = 448829782897 :=
    tailJoin 0 64 8 440886683342 7943099555 b7 q8
  have b9 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 0 76 = 449025725199 :=
    tailJoin 0 72 4 448829782897 195942302 b8 q9
  have b10 : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 0 160 = 449025725199 :=
    tailJoin 0 76 84 449025725199 0 b9 qZero
  have hfull : Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 0 160 = 449025725199 := b10
  have hok : 0 < (Landau.recursiveAlphaBounds 609 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 609 1200).tauMax < (Landau.recursiveAlphaBounds 609 1200).aMin := by decide
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 609 1200) 160 [160] (by decide)).trans ?_
  rw [ite_eq_left hok]
  change ([Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 609 1200) 160 0 160] : List Nat).sum = 449025725199
  rw [hfull]
  rfl

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells608Through623.C609Tail
