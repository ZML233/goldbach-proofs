import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr12
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr24
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr36
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr48
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr60
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr72
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr84
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr108
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr120
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments129To152.Rows129to140
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments129To152.Rows141to152
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments153To164.Rows153to164
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments165To176.Rows165to176
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments177To188.Rows177to188
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments189To200.Rows189to200
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments201To212.Rows201to212
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments213To224.Rows213to224
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments225To236.Rows225to236
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments237To248.Rows237to248
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments249To260.Rows249to260
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments261To272.Rows261to272
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments273To284.Rows273to284
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments285To296.Rows285to296
import Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments297To299.Rows297to299
import Conjectures.EmberEdisonNumberTheory.Landau584TailSegments1To160.Rows1to40
import Conjectures.EmberEdisonNumberTheory.Landau584TailSegments1To160.Rows41to80
import Conjectures.EmberEdisonNumberTheory.Landau584TailSegments1To160.Rows81to120
import Conjectures.EmberEdisonNumberTheory.Landau584TailSegments1To160.Rows121to160

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem trEq : Landau.weightedTripleLower 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) = 1043872541480 := by
  let sizes : List Nat := [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 8, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 3]
  have hs : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) (j + 1)) sizes 0 = [Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 0 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 12 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 24 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 36 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 48 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 60 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 72 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 84 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 96 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 108 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 120 8,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 128 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 140 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 152 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 164 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 176 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 188 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 200 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 212 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 224 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 236 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 248 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 260 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 272 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 284 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 296 3] := rfl
  have hv : [Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 0 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 12 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 24 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 36 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 48 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 60 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 72 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 84 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 96 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 108 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 120 8,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 128 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 140 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 152 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 164 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 176 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 188 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 200 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 212 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 224 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 236 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 248 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 260 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 272 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 284 12,
    Landau.weightedTripleChunk 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) 296 3] = [316490110, 1984505923, 4760380847, 8238059237, 12422588289, 17229380549, 22129164649, 26912346379, 31507109453, 35611977525, 25607876156, 40613173589, 42540337271, 44458541277, 48750284932, 52948655351, 56786909299, 60288393165, 63483819109, 66402301706, 69071094221, 71135011336, 72330480842, 73763662286, 75435530664, 19144467315] := by
    simp only [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr0.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr12.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr24.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr36.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr48.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr60.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr72.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr84.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr96.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr108.value, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584tr120.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments129To152.Rows129to140.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments129To152.Rows141to152.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments153To164.Rows153to164.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments165To176.Rows165to176.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments177To188.Rows177to188.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments189To200.Rows189to200.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments201To212.Rows201to212.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments213To224.Rows213to224.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments225To236.Rows225to236.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments237To248.Rows237to248.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments249To260.Rows249to260.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments261To272.Rows261to272.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments273To284.Rows273to284.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments285To296.Rows285to296.value, Conjectures.EmberEdisonNumberTheory.Landau584TripleSegments297To299.Rows297to299.value]
  have total : (Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) (j + 1)) sizes 0).sum = 1043872541480 :=
    (congrArg List.sum (hs.trans hv)).trans (by rfl)
  exact (Landau.weightedTripleLower_eq_chunks 1200 300 584 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 584 - 3) (72 * 1200 * 300)) sizes (by decide)).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tailEq : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 584 1200) 160 = 443925951696 := by
  let sizes : List Nat := [40, 40, 40, 40]
  have hs : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 584 1200) 160) sizes 0 = [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 584 1200) 160 0 40,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 584 1200) 160 40 40,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 584 1200) 160 80 40,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 584 1200) 160 120 40] := rfl
  have hv : [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 584 1200) 160 0 40,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 584 1200) 160 40 40,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 584 1200) 160 80 40,
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 584 1200) 160 120 40] = [340824341294, 103101610402, 0, 0] := by
    simp only [Conjectures.EmberEdisonNumberTheory.Landau584TailSegments1To160.Rows1to40.value, Conjectures.EmberEdisonNumberTheory.Landau584TailSegments1To160.Rows41to80.value, Conjectures.EmberEdisonNumberTheory.Landau584TailSegments1To160.Rows81to120.value, Conjectures.EmberEdisonNumberTheory.Landau584TailSegments1To160.Rows121to160.value]
  have total : (Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 584 1200) 160) sizes 0).sum = 443925951696 :=
    (congrArg List.sum (hs.trans hv)).trans (by rfl)
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 584 1200) 160 sizes (by decide)).trans ?_
  have h : 0 < (Landau.recursiveAlphaBounds 584 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 584 1200).tauMax < (Landau.recursiveAlphaBounds 584 1200).aMin := by decide
  exact (if_pos h).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cellEq : Landau.recursiveCellData 1200 300 160 584 = ⟨462210554234, 443925951696, 1260186129242⟩ := by
  have ha : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 584) ∨ 1200 ≤ 584 + 1) := by decide
  have hw : 4 * 1200 + 5 * 584 - 3 ≠ 0 := by decide
  dsimp only [Landau.recursiveCellData]
  simp only [if_neg ha, if_neg hw, trEq, tailEq]
  decide +kernel

private theorem singletonRange (start : Nat) :
    Landau.recursiveCertificateDataRange 1200 300 160 start 1 =
      (let data := Landau.recursiveCellData 1200 300 160 start
       { savingSum := 0 + data.saving, tailSum := 0 + data.tail,
         a3Sum := 0 + data.a3, positive := 0 + if 0 < data.saving then 1 else 0 }) := rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells576Through591.Cell584.value : Landau.recursiveCertificateDataRange 1200 300 160 584 1 = ⟨462210554234, 443925951696, 1260186129242, 1⟩ := by
  rw [singletonRange, cellEq] <;> decide +kernel
