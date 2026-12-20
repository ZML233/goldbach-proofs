import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows97to128
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments129To152.Rows129to140
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments129To152.Rows141to152
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments153To176.Rows153to164
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments153To176.Rows165to176
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments177To200.Rows177to188
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments177To200.Rows189to200
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments201To224.Rows201to212
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments201To224.Rows213to224
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments225To248.Rows225to236
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments225To248.Rows237to248
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments249To272.Rows249to260
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments249To272.Rows261to272
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments273To296.Rows273to284
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments273To296.Rows285to296
import Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments297To299.Rows297to299
import Conjectures.EmberEdisonNumberTheory.Landau571TailSegments1To160.Rows1to40
import Conjectures.EmberEdisonNumberTheory.Landau571TailSegments1To160.Rows41to80
import Conjectures.EmberEdisonNumberTheory.Landau571TailSegments1To160.Rows81to120
import Conjectures.EmberEdisonNumberTheory.Landau571TailSegments1To160.Rows121to160

private theorem consEq {a b : Nat} {xs ys : List Nat} (h : a = b) (t : xs = ys) :
    a :: xs = b :: ys := by
  rw [h, t]

private theorem oneCell (start : Nat) :
    Landau.recursiveCertificateDataRange 1200 300 160 start 1 =
      (let data := Landau.recursiveCellData 1200 300 160 start
       { savingSum := 0 + data.saving, tailSum := 0 + data.tail,
          a3Sum := 0 + data.a3, positive := 0 + if 0 < data.saving then 1 else 0 }) := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tripleEq : Landau.weightedTripleLower 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) = 972244596344 := by
  let lengths : List Nat := [32, 32, 32, 32, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 3]
  have chunks : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0 = [Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 0 32, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 32 32, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 64 32, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 96 32, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 128 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 140 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 152 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 164 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 176 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 188 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 200 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 212 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 224 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 236 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 248 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 260 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 272 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 284 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 296 3] := rfl
  have values : [Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 0 32, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 32 32, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 64 32, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 96 32, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 128 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 140 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 152 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 164 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 176 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 188 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 200 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 212 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 224 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 236 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 248 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 260 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 272 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 284 12, Landau.weightedTripleChunk 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) 296 3] = [4624609629, 25775078532, 56526420946, 85037293820, 36989260061, 38586026724, 41371688413, 45620382940, 49524560104, 53096720352, 56364251395, 59355063405, 62095074491, 64608442020, 66483940315, 67762416675, 69299027437, 71060836820, 18063502265] := (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows1to32.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows33to64.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows65to96.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments1To128.Rows97to128.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments129To152.Rows129to140.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments129To152.Rows141to152.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments153To176.Rows153to164.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments153To176.Rows165to176.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments177To200.Rows177to188.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments177To200.Rows189to200.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments201To224.Rows201to212.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments201To224.Rows213to224.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments225To248.Rows225to236.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments225To248.Rows237to248.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments249To272.Rows249to260.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments249To272.Rows261to272.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments273To296.Rows273to284.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments273To296.Rows285to296.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TripleSegments297To299.Rows297to299.value rfl)))))))))))))))))))
  have total : (Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0).sum = 972244596344 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.weightedTripleLower_eq_chunks 1200 300 571 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 571 - 3) (72 * 1200 * 300)) lengths (by decide)).trans ?_
  exact total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tailEq : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 571 1200) 160 = 440556311515 := by
  have tailGuard : 0 < (Landau.recursiveAlphaBounds 571 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 571 1200).tauMax < (Landau.recursiveAlphaBounds 571 1200).aMin := by decide
  let lengths : List Nat := [40, 40, 40, 40]
  have chunks : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 571 1200) 160) lengths 0 = [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 571 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 571 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 571 1200) 160 80 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 571 1200) 160 120 40] := rfl
  have values : [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 571 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 571 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 571 1200) 160 80 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 571 1200) 160 120 40] = [334228315981, 106327995534, 0, 0] := (consEq Conjectures.EmberEdisonNumberTheory.Landau571TailSegments1To160.Rows1to40.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TailSegments1To160.Rows41to80.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TailSegments1To160.Rows81to120.value (consEq Conjectures.EmberEdisonNumberTheory.Landau571TailSegments1To160.Rows121to160.value rfl))))
  have total : (Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 571 1200) 160) lengths 0).sum = 440556311515 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 571 1200) 160 lengths (by decide)).trans ?_
  exact (if_pos tailGuard).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cellEq : Landau.recursiveCellData 1200 300 160 571 = ⟨487783821776, 440556311515, 1172837561325⟩ := by
  dsimp only [Landau.recursiveCellData]
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 571) ∨ 1200 ≤ 571 + 1) := by decide
  have width : 4 * 1200 + 5 * 571 - 3 ≠ 0 := by decide
  simp only [if_neg active, if_neg width, tripleEq, tailEq]
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell571 : Landau.recursiveCertificateDataRange 1200 300 160 571 1 = ⟨487783821776, 440556311515, 1172837561325, 1⟩ := by
  rw [oneCell, cellEq] <;> decide +kernel
