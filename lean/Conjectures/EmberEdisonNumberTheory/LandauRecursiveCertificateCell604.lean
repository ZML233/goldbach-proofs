import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple52
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple88
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple118
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple144
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple168
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple190
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple210
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple230
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple248
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple266
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple283
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Tail0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Tail40
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Tail80
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Tail120

private theorem joinPair {x y : ℕ} {xs ys : List ℕ} (hx : x = y) (ht : xs = ys) :
    x :: xs = y :: ys := congrArg₂ List.cons hx ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem totalTriple : Landau.weightedTripleLower 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) = 1167518872880 := by
  let sizes : List ℕ := [52, 36, 30, 26, 24, 22, 20, 20, 18, 18, 17, 16]
  have split : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) (j + 1)) sizes 0 =
      [Landau.weightedTripleChunk 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) 0 52, Landau.weightedTripleChunk 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) 52 36, Landau.weightedTripleChunk 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) 88 30, Landau.weightedTripleChunk 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) 118 26, Landau.weightedTripleChunk 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) 144 24, Landau.weightedTripleChunk 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) 168 22, Landau.weightedTripleChunk 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) 190 20, Landau.weightedTripleChunk 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) 210 20, Landau.weightedTripleChunk 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) 230 18, Landau.weightedTripleChunk 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) 248 18, Landau.weightedTripleChunk 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) 266 17, Landau.weightedTripleChunk 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) 283 16] := rfl
  have computed : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) (j + 1)) sizes 0 = [21960753573, 63390676231, 89831519772, 99247190780, 101470366652, 105985164810, 108610707211, 118531121736, 113957435731, 118983263646, 114784141750, 110766530988] :=
    split.trans (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple0 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple52 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple88 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple118 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple144 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple168 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple190 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple210 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple230 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple248 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple266 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Triple283 rfl))))))))))))
  have result := congrArg List.sum computed
  refine (Landau.weightedTripleLower_eq_chunks 1200 300 604 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 604 - 3) (72 * 1200 * 300)) sizes (by decide)).trans ?_
  exact result.trans (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem totalTail : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 604 1200) 160 = 447923289613 := by
  let sizes : List ℕ := [40, 40, 40, 40]
  have split : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 604 1200) 160) sizes 0 =
      [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 604 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 604 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 604 1200) 160 80 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 604 1200) 160 120 40] := rfl
  have computed : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 604 1200) 160) sizes 0 = [349660488046, 98262801567, 0, 0] :=
    split.trans (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Tail0 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Tail40 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Tail80 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604.Tail120 rfl))))
  have result := congrArg List.sum computed
  have active : 0 < (Landau.recursiveAlphaBounds 604 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 604 1200).tauMax < (Landau.recursiveAlphaBounds 604 1200).aMin := by decide
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 604 1200) 160 sizes (by decide)).trans ?_
  exact (if_pos active).trans (result.trans (by rfl))

private theorem singletonRange (k : ℕ) :
    Landau.recursiveCertificateDataRange 1200 300 160 k 1 =
      (let v := Landau.recursiveCellData 1200 300 160 k
       { savingSum := 0 + v.saving, tailSum := 0 + v.tail,
         a3Sum := 0 + v.a3, positive := 0 + if 0 < v.saving then 1 else 0 }) := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem evaluated : Landau.recursiveCellData 1200 300 160 604 =
    ⟨420265854766, 447923289613, 1411076282194⟩ := by
  have inside : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 604) ∨ 1200 ≤ 604 + 1) := by decide
  have nonzero : 4 * 1200 + 5 * 604 - 3 ≠ 0 := by decide
  dsimp only [Landau.recursiveCellData]
  simp only [if_neg inside, if_neg nonzero, totalTriple, totalTail]
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell604 :
    Landau.recursiveCertificateDataRange 1200 300 160 604 1 = ⟨420265854766, 447923289613, 1411076282194, 1⟩ := by
  rw [singletonRange, evaluated] <;> decide +kernel
