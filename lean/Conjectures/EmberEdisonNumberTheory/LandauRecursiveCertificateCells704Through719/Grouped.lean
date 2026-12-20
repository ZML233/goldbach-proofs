import Conjectures.EmberEdisonNumberTheory.LandauRecursiveClippedThresholds.ClippedThresholds
/- SPDX-License-Identifier: Apache-2.0
Adapted from LandauRecursiveTailIntervalSweep.TailSweep.
Use the certificate for clipped thresholds in the tail computation. -/
namespace Landau

def pairChildUpperGroupedAt704 (ab : RecursiveAlphaBounds)
    (b1 b2 : ExponentCell) : Option Nat :=
  if 0 < b2.lo ∧ b2.lo < b2.hi then
    let selectedHi := b1.hi + b2.hi
    let deltaMin := scale / 2 - selectedHi
    if deltaMin = 0 then none
    else
      let byDelta := ceilScaled (2 * scale) deltaMin
      let byBeta := ceilScaled (2 * scale) (3 * b2.lo)
      let direct := max byDelta byBeta
      if ab.aMax ≤ b1.lo + b2.lo ∧ b1.hi + b2.hi ≤ ab.sigmaMin then
        some (min direct (ceilScaled omegaUpper b2.lo))
      else if selectedHi ≤ ab.xiMin ∧ 0 < ab.gammaMin ∧ ab.gammaMax < b2.lo then
        let intervals := thirdPrimeLowerIntervalsPruned b1 b2 ab.gammaMax b2.lo
          ab.aMax ab.sigmaMin (scale / 2)
        let childrenLower := weightedReciprocalLowerCompact intervals scale
        let baseUpper := ceilScaled omegaUpper ab.gammaMin
        if childrenLower ≤ baseUpper then
          some (min direct (baseUpper - childrenLower))
        else some direct
      else some direct
  else none

theorem pairChildUpperGroupedAt704_eq (ab : RecursiveAlphaBounds)
    (b1 b2 : ExponentCell) :
    pairChildUpperGroupedAt704 ab b1 b2 = pairChildUpperFast ab b1 b2 := by
  simp only [pairChildUpperGroupedAt704, pairChildUpperFast, thirdPrimeLowerIntervalsPruned_eq]
  simp only [weightedReciprocalLowerCompact_eq_fast]

def tailChildrenUpperGroupedAt704 (ab : RecursiveAlphaBounds) (steps rowIndex : Nat) : Option Nat :=
  let b1 := equalExponentCell ab.tauMax ab.aMin rowIndex steps
  (List.range steps).foldl (fun answer columnIndex =>
    match answer with
    | none => none
    | some subtotal =>
        let b2 := equalExponentCell ab.gammaMin b1.hi columnIndex steps
        match pairChildUpperGroupedAt704 ab b1 b2 with
        | none => none
        | some upper =>
            let logUpper := ceilScaled (b2.hi - b2.lo) b2.lo
            some (subtotal + mulUp upper logUpper)) (some 0)

theorem tailChildrenUpperGroupedAt704_eq (ab : RecursiveAlphaBounds) (steps rowIndex : Nat) :
    tailChildrenUpperGroupedAt704 ab steps rowIndex = tailChildrenUpperFast ab steps rowIndex := by
  dsimp only [tailChildrenUpperGroupedAt704, tailChildrenUpperFast]
  apply congrArg (fun step : Option Nat → Nat → Option Nat =>
    (List.range steps).foldl step (some 0))
  funext answer columnIndex
  cases answer with
  | none => rfl
  | some subtotal =>
    let b1 := equalExponentCell ab.tauMax ab.aMin rowIndex steps
    let b2 := equalExponentCell ab.gammaMin b1.hi columnIndex steps
    rw [pairChildUpperGroupedAt704_eq] <;> cases pairChildUpperFast ab b1 b2 <;> rfl

def recursiveTailRowLowerGroupedAt704 (ab : RecursiveAlphaBounds)
    (steps rowIndex : Nat) : Nat :=
  let b1 := equalExponentCell ab.tauMax ab.aMin rowIndex steps
  if 0 < b1.lo ∧ b1.lo < b1.hi then
    match tailChildrenUpperGroupedAt704 ab steps rowIndex with
    | none => 0
    | some childrenUpper => tailContribution ab steps rowIndex childrenUpper
  else 0

theorem recursiveTailRowLowerGroupedAt704_eq (ab : RecursiveAlphaBounds) (steps rowIndex : Nat) :
    recursiveTailRowLowerGroupedAt704 ab steps rowIndex = recursiveTailRowLowerFast ab steps rowIndex := by
  unfold recursiveTailRowLowerGroupedAt704 recursiveTailRowLowerFast
  by_cases h : 0 < (equalExponentCell ab.tauMax ab.aMin rowIndex steps).lo ∧
    (equalExponentCell ab.tauMax ab.aMin rowIndex steps).lo <
      (equalExponentCell ab.tauMax ab.aMin rowIndex steps).hi
  · simp only [if_pos h]
    rw [tailChildrenUpperGroupedAt704_eq] <;> cases tailChildrenUpperFast ab steps rowIndex <;> rfl
  · simp only [if_neg h]

/-- Sum the lower contributions of `len` consecutive rows starting at `start`. -/
def recursiveTailChunkGroupedAt704 (ab : RecursiveAlphaBounds) (steps start len : Nat) : Nat :=
  ((List.range len).map
    (fun index => recursiveTailRowLowerGroupedAt704 ab steps (start + index))).sum

theorem recursiveTailChunkGroupedAt704_eq (ab : RecursiveAlphaBounds) (steps start len : Nat) :
    recursiveTailChunkGroupedAt704 ab steps start len = recursiveTailChunkFast ab steps start len := by
  simp only [recursiveTailChunkGroupedAt704, recursiveTailChunkFast, recursiveTailRowLowerGroupedAt704_eq]

theorem recursiveTailChunkGroupedAt704_exact (ab : RecursiveAlphaBounds) (steps start len : Nat) :
    recursiveTailChunkGroupedAt704 ab steps start len = recursiveTailChunk ab steps start len :=
  (recursiveTailChunkGroupedAt704_eq ab steps start len).trans (recursiveTailChunkFast_eq ab steps start len)
end Landau
