import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows97to128
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments129To152.Rows129to140
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments129To152.Rows141to152
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments153To164.Rows153to164
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments165To176.Rows165to176
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments177To188.Rows177to188
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments189To200.Rows189to200
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments201To212.Rows201to212
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments213To224.Rows213to224
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments225To236.Rows225to236
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments237To248.Rows237to248
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments249To260.Rows249to260
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments261To272.Rows261to272
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments273To284.Rows273to284
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments285To296.Rows285to296
import Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments297To299.Rows297to299
import Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows1to40
import Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows41to80
import Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows81to120
import Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows121to160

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
private theorem tripleEq : Landau.weightedTripleLower 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) = 1061341518160 := by
  let lengths : List Nat := [32, 32, 32, 32, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 3]
  have chunks : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0 = [Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 0 32, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 32 32, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 64 32, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 96 32, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 128 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 140 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 152 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 164 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 176 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 188 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 200 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 212 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 224 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 236 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 248 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 260 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 272 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 284 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 296 3] := rfl
  have values : [Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 0 32, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 32 32, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 64 32, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 96 32, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 128 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 140 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 152 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 164 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 176 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 188 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 200 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 212 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 224 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 236 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 248 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 260 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 272 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 284 12, Landau.weightedTripleChunk 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) 296 3] = [5239036942, 28316088175, 62152839173, 94563425426, 41488003557, 43494164305, 45289950487, 49515871939, 53782471197, 57683497656, 61240203177, 64483891934, 67444440629, 70149741342, 72274701453, 73453824821, 74857320177, 76504056016, 19407989754] := (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows1to32.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows33to64.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows65to96.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments1To128.Rows97to128.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments129To152.Rows129to140.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments129To152.Rows141to152.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments153To164.Rows153to164.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments165To176.Rows165to176.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments177To188.Rows177to188.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments189To200.Rows189to200.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments201To212.Rows201to212.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments213To224.Rows213to224.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments225To236.Rows225to236.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments237To248.Rows237to248.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments249To260.Rows249to260.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments261To272.Rows261to272.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments273To284.Rows273to284.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments285To296.Rows285to296.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TripleSegments297To299.Rows297to299.value rfl)))))))))))))))))))
  have total : (Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0).sum = 1061341518160 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.weightedTripleLower_eq_chunks 1200 300 587 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 587 - 3) (72 * 1200 * 300)) lengths (by decide)).trans ?_
  exact total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tailEq : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 587 1200) 160 = 444858005306 := by
  have tailGuard : 0 < (Landau.recursiveAlphaBounds 587 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 587 1200).tauMax < (Landau.recursiveAlphaBounds 587 1200).aMin := by decide
  let lengths : List Nat := [40, 40, 40, 40]
  have chunks : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 587 1200) 160) lengths 0 = [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 587 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 587 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 587 1200) 160 80 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 587 1200) 160 120 40] := rfl
  have values : [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 587 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 587 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 587 1200) 160 80 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 587 1200) 160 120 40] = [342412682023, 102445323283, 0, 0] := (consEq Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows1to40.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows41to80.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows81to120.value (consEq Conjectures.EmberEdisonNumberTheory.Landau587TailSegments1To160.Rows121to160.value rfl))))
  have total : (Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 587 1200) 160) lengths 0).sum = 444858005306 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 587 1200) 160 lengths (by decide)).trans ?_
  exact (if_pos tailGuard).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cellEq : Landau.recursiveCellData 1200 300 160 587 = ⟨456367316463, 444858005306, 1281496178905⟩ := by
  dsimp only [Landau.recursiveCellData]
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 587) ∨ 1200 ≤ 587 + 1) := by decide
  have width : 4 * 1200 + 5 * 587 - 3 ≠ 0 := by decide
  simp only [if_neg active, if_neg width, tripleEq, tailEq]
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell587 : Landau.recursiveCertificateDataRange 1200 300 160 587 1 = ⟨456367316463, 444858005306, 1281496178905, 1⟩ := by
  rw [oneCell, cellEq] <;> decide +kernel
