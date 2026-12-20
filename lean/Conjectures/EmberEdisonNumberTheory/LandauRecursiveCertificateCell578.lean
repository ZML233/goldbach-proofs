import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple52
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple88
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple118
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple144
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple168
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple190
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple210
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple230
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple248
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple266
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple283
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Tail0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Tail40
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Tail80
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Tail120

private theorem joinPair {x y : ℕ} {xs ys : List ℕ} (hx : x = y) (ht : xs = ys) :
    x :: xs = y :: ys := congrArg₂ List.cons hx ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem totalTriple : Landau.weightedTripleLower 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) = 1010023791303 := by
  let sizes : List ℕ := [52, 36, 30, 26, 24, 22, 20, 20, 18, 18, 17, 16]
  have split : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) (j + 1)) sizes 0 =
      [Landau.weightedTripleChunk 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) 0 52, Landau.weightedTripleChunk 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) 52 36, Landau.weightedTripleChunk 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) 88 30, Landau.weightedTripleChunk 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) 118 26, Landau.weightedTripleChunk 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) 144 24, Landau.weightedTripleChunk 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) 168 22, Landau.weightedTripleChunk 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) 190 20, Landau.weightedTripleChunk 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) 210 20, Landau.weightedTripleChunk 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) 230 18, Landau.weightedTripleChunk 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) 248 18, Landau.weightedTripleChunk 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) 266 17, Landau.weightedTripleChunk 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) 283 16] := rfl
  have computed : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) (j + 1)) sizes 0 = [18159196823, 54704332260, 76419174640, 82811101250, 85475524391, 92223893301, 94583054488, 103339085358, 99489511145, 103882531638, 100892011334, 98044374675] :=
    split.trans (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple0 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple52 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple88 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple118 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple144 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple168 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple190 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple210 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple230 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple248 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple266 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Triple283 rfl))))))))))))
  have result := congrArg List.sum computed
  refine (Landau.weightedTripleLower_eq_chunks 1200 300 578 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 578 - 3) (72 * 1200 * 300)) sizes (by decide)).trans ?_
  exact result.trans (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem totalTail : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 578 1200) 160 = 442242464131 := by
  let sizes : List ℕ := [40, 40, 40, 40]
  have split : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 578 1200) 160) sizes 0 =
      [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 578 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 578 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 578 1200) 160 80 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 578 1200) 160 120 40] := rfl
  have computed : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 578 1200) 160) sizes 0 = [337746554289, 104495909842, 0, 0] :=
    split.trans (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Tail0 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Tail40 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Tail80 (joinPair Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578.Tail120 rfl))))
  have result := congrArg List.sum computed
  have active : 0 < (Landau.recursiveAlphaBounds 578 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 578 1200).tauMax < (Landau.recursiveAlphaBounds 578 1200).aMin := by decide
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 578 1200) 160 sizes (by decide)).trans ?_
  exact (if_pos active).trans (result.trans (by rfl))

private theorem singletonRange (k : ℕ) :
    Landau.recursiveCertificateDataRange 1200 300 160 k 1 =
      (let v := Landau.recursiveCellData 1200 300 160 k
       { savingSum := 0 + v.saving, tailSum := 0 + v.tail,
         a3Sum := 0 + v.a3, positive := 0 + if 0 < v.saving then 1 else 0 }) := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem evaluated : Landau.recursiveCellData 1200 300 160 578 =
    ⟨473985107640, 442242464131, 1218902322587⟩ := by
  have inside : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 578) ∨ 1200 ≤ 578 + 1) := by decide
  have nonzero : 4 * 1200 + 5 * 578 - 3 ≠ 0 := by decide
  dsimp only [Landau.recursiveCellData]
  simp only [if_neg inside, if_neg nonzero, totalTriple, totalTail]
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell578 :
    Landau.recursiveCertificateDataRange 1200 300 160 578 1 = ⟨473985107640, 442242464131, 1218902322587, 1⟩ := by
  rw [singletonRange, evaluated] <;> decide +kernel
