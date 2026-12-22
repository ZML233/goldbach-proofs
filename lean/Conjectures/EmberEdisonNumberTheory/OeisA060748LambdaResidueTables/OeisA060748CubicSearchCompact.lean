import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables.OeisA060748CubicSearchKeys

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

private def lambdaChartCubeReps (d : Nat) : List (ℤ × ℤ) :=
  match d with
  | 0 => [(0, 0), (1, 0), (8, 0), (24, 21), (3, 6)]
  | 1 => [(0, 0), (1, 0), (8, 0), (10, 0), (17, 0), (19, 0), (26, 0), (24, 21), (3, 6)]
  | _ + 2 => [(0, 0), (1, 0), (8, 0), (10, 0), (17, 0), (19, 0), (26, 0),
      (24, 21), (1, 9), (17, 18), (1, 18), (8, 9), (3, 6), (10, 18),
      (8, 18), (19, 18), (26, 18), (26, 9), (10, 9), (19, 9), (17, 9)]

private theorem lambdaChartCubeReps_check (d : Fin 3) :
    ((lambdaChartCubeReps d).all fun u => lambdaSearchCubes.contains u) = true ∧
      (lambdaSearchCubes.all fun u =>
        (lambdaChartCubeReps d).any fun v => lambdaChartKey d u == lambdaChartKey d v) = true := by
  revert d
  decide

private theorem lambdaChartCubeReps_subset (d : Fin 3) {u : ℤ × ℤ}
    (hu : u ∈ lambdaChartCubeReps d) : u ∈ lambdaSearchCubes := by
  have h := (lambdaChartCubeReps_check d).1
  rw [List.all_eq_true] at h
  simpa using h u hu

private theorem lambdaChartCubeReps_cover (d : Fin 3) {u : ℤ × ℤ}
    (hu : u ∈ lambdaSearchCubes) :
    ∃ v ∈ lambdaChartCubeReps d, lambdaChartKey d u = lambdaChartKey d v := by
  have h := (lambdaChartCubeReps_check d).2
  rw [List.all_eq_true] at h
  simpa only [List.any_eq_true, beq_iff_eq] using h u hu

private theorem divideLambda_mul_left {x y : ℤ × ℤ} (a : ℤ × ℤ)
    (h : divideLambda x = some y) :
    divideLambda (eisensteinCoordMul a x) = some (eisensteinCoordMul a y) := by
  obtain ⟨a, b⟩ := a
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  obtain ⟨rfl, rfl⟩ := divideLambda_eq_some_iff.mp h
  apply divideLambda_eq_some_iff.mpr
  constructor <;> simp only [eisensteinCoordMul] <;> ring

private theorem eisensteinSearchDivisible_mul_left (n : Nat) (a x : ℤ × ℤ)
    (h : eisensteinSearchDivisible n x = true) :
    eisensteinSearchDivisible n (eisensteinCoordMul a x) = true := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases hd : divideLambda x with
    | none => simp [eisensteinSearchDivisible, hd] at h
    | some y =>
      have hy : eisensteinSearchDivisible n y = true := by
        simpa only [eisensteinSearchDivisible, hd] using h
      rw [eisensteinSearchDivisible, divideLambda_mul_left a hd]
      exact ih _ hy

private theorem lambdaChartKey_mul_left (d : Fin 3) (a x y : ℤ × ℤ)
    (h : lambdaChartKey d x = lambdaChartKey d y) :
    lambdaChartKey d (eisensteinCoordMul a x) = lambdaChartKey d (eisensteinCoordMul a y) := by
  have h' := (lambdaChartKey_eq_iff d d.isLt x y).mp h
  apply (lambdaChartKey_eq_iff d d.isLt _ _).mpr
  have heq : ((eisensteinCoordMul a x).1 - (eisensteinCoordMul a y).1,
      (eisensteinCoordMul a x).2 - (eisensteinCoordMul a y).2) =
      eisensteinCoordMul a (x.1 - y.1, x.2 - y.2) :=
    Prod.ext (by simp only [eisensteinCoordMul]; ring) (by simp only [eisensteinCoordMul]; ring)
  rw [heq]
  exact eisensteinSearchDivisible_mul_left _ a _ h'

private def eisensteinChartRight (b c v : ℤ × ℤ) : ℤ × ℤ :=
  let p := eisensteinSearchAdd (eisensteinCoordMul b v) c
  (-p.1, -p.2)

private theorem lambdaChartKey_chartRight (d : Fin 3) (b c u v : ℤ × ℤ)
    (h : lambdaChartKey d u = lambdaChartKey d v) :
    lambdaChartKey d (eisensteinChartRight b c u) = lambdaChartKey d (eisensteinChartRight b c v) := by
  have h' := (lambdaChartKey_eq_iff d d.isLt _ _).mp (lambdaChartKey_mul_left d b v u h.symm)
  apply (lambdaChartKey_eq_iff d d.isLt _ _).mpr
  have heq : ((eisensteinChartRight b c u).1 - (eisensteinChartRight b c v).1,
      (eisensteinChartRight b c u).2 - (eisensteinChartRight b c v).2) =
      ((eisensteinCoordMul b v).1 - (eisensteinCoordMul b u).1,
        (eisensteinCoordMul b v).2 - (eisensteinCoordMul b u).2) :=
    Prod.ext (by simp only [eisensteinChartRight, eisensteinSearchAdd]; ring)
      (by simp only [eisensteinChartRight, eisensteinSearchAdd]; ring)
  rwa [heq]

def lambdaCubicChartCompact (a b c : ℤ × ℤ) (d : Fin 3) : Bool :=
  let c' := eisensteinCoordMul (eisensteinUniformizerPow d.val) c
  let left := (lambdaChartCubeReps d).map fun u => lambdaChartKey d (eisensteinCoordMul a u)
  let right := (lambdaChartCubeReps d).map fun v => lambdaChartKey d (eisensteinChartRight b c' v)
  left.any fun x => right.any fun y => x == y

theorem lambdaCubicChartCompact_eq (a b c : ℤ × ℤ) (d : Fin 3) :
    lambdaCubicChartCompact a b c d = lambdaCubicChartByKeys a b c d := by
  apply Bool.eq_iff_iff.mpr
  simp only [lambdaCubicChartCompact, lambdaCubicChartByKeys, List.any_eq_true, List.mem_map,
    beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, he⟩
    exact ⟨_, ⟨u, lambdaChartCubeReps_subset d hu, rfl⟩, _,
      ⟨v, lambdaChartCubeReps_subset d hv, rfl⟩, he⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, he⟩
    obtain ⟨u', hu', huKey⟩ := lambdaChartCubeReps_cover d hu
    obtain ⟨v', hv', hvKey⟩ := lambdaChartCubeReps_cover d hv
    exact ⟨_, ⟨u', hu', rfl⟩, _, ⟨v', hv', rfl⟩,
      (lambdaChartKey_mul_left d a u u' huKey).symm.trans
        (he.trans (lambdaChartKey_chartRight d _ _ v v' hvKey))⟩

private def lambdaCubicSolubleCompact (r s : Fin 3) (b c : ℤ × ℤ) : Bool :=
  let b' := eisensteinCoordMul (eisensteinUniformizerPow r.val) b
  let c' := eisensteinCoordMul (eisensteinUniformizerPow s.val) c
  lambdaCubicChartCompact b' c' (1, 0) 0 ||
    (lambdaCubicChartCompact (1, 0) c' b r || lambdaCubicChartCompact (1, 0) b' c s)

def lambdaClassCubicSolubleCompact (m b : LambdaClass) : Bool :=
  let c := lambdaClassSub m b
  lambdaCubicSolubleCompact b.1 c.1 (eisensteinLiftNine (lambdaUnitRep b.2))
    (eisensteinLiftNine (lambdaUnitRep c.2))

theorem lambdaClassCubicSolubleCompact_eq (m b : LambdaClass) :
    lambdaClassCubicSolubleCompact m b = lambdaClassCubicSolubleByKeys m b := by
  simp only [lambdaClassCubicSolubleCompact, lambdaClassCubicSolubleByKeys,
    lambdaCubicSolubleCompact, lambdaCubicSolubleByKeys, lambdaCubicChartCompact_eq] <;> rfl

end OEIS.A060748
