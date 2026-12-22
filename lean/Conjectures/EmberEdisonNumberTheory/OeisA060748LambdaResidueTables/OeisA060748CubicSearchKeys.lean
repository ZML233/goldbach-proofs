import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables.OeisA060748FastCubicArithmetic

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

def lambdaChartKey : ℕ → ℤ × ℤ → ℤ × ℤ × ℤ
  | 0, p => (p.1 % 9, p.2 % 9, 0)
  | 1, p => (p.1 % 9, p.2 % 9, (p.1 + p.2) % 27)
  | _ + 2, p => (p.1 % 27, p.2 % 27, 0)

private theorem eisensteinSearchDivisible_add_two (n : ℕ) (x y : ℤ) :
    eisensteinSearchDivisible (n + 2) (x, y) = true ↔
      x % 3 = 0 ∧ y % 3 = 0 ∧ eisensteinSearchDivisible n ((x - y) / 3, x / 3) = true := by
  constructor
  · intro h
    rw [eisensteinSearchDivisible] at h
    cases h₁ : divideLambda (x, y) with
    | none => simp [h₁] at h
    | some q =>
      obtain ⟨a, b⟩ := q
      rw [h₁] at h
      change eisensteinSearchDivisible (n + 1) (a, b) = true at h
      rw [eisensteinSearchDivisible] at h
      cases h₂ : divideLambda (a, b) with
      | none => simp [h₂] at h
      | some t =>
        obtain ⟨c, d⟩ := t
        rw [h₂] at h
        obtain ⟨hx, hy⟩ := divideLambda_eq_some_iff.mp h₁
        obtain ⟨ha, hb⟩ := divideLambda_eq_some_iff.mp h₂
        have hpair : ((x - y) / 3, x / 3) = (c, d) := Prod.ext (by omega) (by omega)
        exact ⟨by omega, by omega, hpair.symm ▸ h⟩
  · rintro ⟨hx, hy, h⟩
    let c := (x - y) / 3
    let d := x / 3
    have h₁ : divideLambda (x, y) = some (c + d, 2 * d - c) :=
      divideLambda_eq_some_iff.mpr ⟨by dsimp [c, d]; omega, by dsimp [c, d]; omega⟩
    have h₂ : divideLambda (c + d, 2 * d - c) = some (c, d) :=
      divideLambda_eq_some_iff.mpr ⟨rfl, rfl⟩
    rw [eisensteinSearchDivisible, h₁]
    change eisensteinSearchDivisible (n + 1) (c + d, 2 * d - c) = true
    rw [eisensteinSearchDivisible, h₂]
    exact h

private theorem eisensteinSearchDivisible_add_four (n : ℕ) (x y : ℤ) :
    eisensteinSearchDivisible (n + 4) (x, y) = true ↔
      x % 9 = 0 ∧ y % 9 = 0 ∧ eisensteinSearchDivisible n (-y / 9, (x - y) / 9) = true := by
  change eisensteinSearchDivisible ((n + 2) + 2) (x, y) = true ↔ _
  rw [eisensteinSearchDivisible_add_two, eisensteinSearchDivisible_add_two]
  have heq : (x % 3 = 0 ∧ y % 3 = 0 ∧ (x - y) / 3 % 3 = 0 ∧ x / 3 % 3 = 0) ↔
      x % 9 = 0 ∧ y % 9 = 0 := by omega
  constructor
  · rintro ⟨hx, hy, hxy, hxx, h⟩
    obtain ⟨hxn, hyn⟩ := heq.mp ⟨hx, hy, hxy, hxx⟩
    have hpair : (((x - y) / 3 - x / 3) / 3, (x - y) / 3 / 3) =
        (-y / 9, (x - y) / 9) := Prod.ext (by omega) (by omega)
    exact ⟨hxn, hyn, hpair ▸ h⟩
  · rintro ⟨hx, hy, h⟩
    obtain ⟨hxt, hyt, hxy, hxx⟩ := heq.mpr ⟨hx, hy⟩
    have hpair : (((x - y) / 3 - x / 3) / 3, (x - y) / 3 / 3) =
        (-y / 9, (x - y) / 9) := Prod.ext (by omega) (by omega)
    exact ⟨hxt, hyt, hxy, hxx, hpair.symm ▸ h⟩

private theorem eisensteinSearchDivisible_one (x y : ℤ) :
    eisensteinSearchDivisible 1 (x, y) = true ↔ (x + y) % 3 = 0 := by
  by_cases h : (x + y) % 3 = 0 <;> simp [eisensteinSearchDivisible, divideLambda, h]

theorem lambdaChartKey_eq_iff (d : ℕ) (hd : d < 3) (x y : ℤ × ℤ) :
    lambdaChartKey d x = lambdaChartKey d y ↔
      eisensteinSearchDivisible (d + 4) (x.1 - y.1, x.2 - y.2) = true := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, e⟩
  rw [eisensteinSearchDivisible_add_four]
  have h : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases h with rfl | rfl | rfl
  · simp only [lambdaChartKey, Prod.mk.injEq, and_true, eisensteinSearchDivisible]
    omega
  · simp only [lambdaChartKey, Prod.mk.injEq, eisensteinSearchDivisible_one]
    omega
  · rw [eisensteinSearchDivisible_add_two 0]
    simp only [lambdaChartKey, Prod.mk.injEq, and_true, eisensteinSearchDivisible]
    omega

private def eisensteinSearchNeg (p : ℤ × ℤ) : ℤ × ℤ := (-p.1, -p.2)

def lambdaCubicChartByKeys (a b c : ℤ × ℤ) (d : ℕ) : Bool :=
  let c' := eisensteinCoordMul (eisensteinUniformizerPow d) c
  let left := lambdaSearchCubes.map fun u => lambdaChartKey d (eisensteinCoordMul a u)
  let right := lambdaSearchCubes.map fun v =>
    lambdaChartKey d (eisensteinSearchNeg (eisensteinSearchAdd (eisensteinCoordMul b v) c'))
  left.any fun x => right.any fun y => x == y

theorem lambdaCubicChartByKeys_eq (a b c : ℤ × ℤ) (d : ℕ) (hd : d < 3) :
    lambdaCubicChartByKeys a b c d = lambdaCubicChartFast a b c d := by
  let c' := eisensteinCoordMul (eisensteinUniformizerPow d) c
  have h (u v : ℤ × ℤ) :
      lambdaChartKey d (eisensteinCoordMul a u) =
        lambdaChartKey d (eisensteinSearchNeg (eisensteinSearchAdd (eisensteinCoordMul b v) c')) ↔
      eisensteinSearchDivisible (d + 4) (eisensteinSearchAdd
        (eisensteinSearchAdd (eisensteinCoordMul a u) (eisensteinCoordMul b v)) c') = true := by
    rw [lambdaChartKey_eq_iff d hd]
    simp only [eisensteinSearchNeg, eisensteinSearchAdd, sub_neg_eq_add, add_assoc]
  apply Bool.eq_iff_iff.mpr
  simp only [lambdaCubicChartByKeys, lambdaCubicChartFast, List.any_eq_true, List.mem_map,
    beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, he⟩
    exact ⟨u, hu, v, hv, (h u v).mp he⟩
  · rintro ⟨u, hu, v, hv, he⟩
    exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, (h u v).mpr he⟩

def lambdaCubicSolubleByKeys (r s : Fin 3) (b c : ℤ × ℤ) : Bool :=
  let b' := eisensteinCoordMul (eisensteinUniformizerPow r.val) b
  let c' := eisensteinCoordMul (eisensteinUniformizerPow s.val) c
  lambdaCubicChartByKeys b' c' (1, 0) 0 ||
    (lambdaCubicChartByKeys (1, 0) c' b r.val || lambdaCubicChartByKeys (1, 0) b' c s.val)

def lambdaClassCubicSolubleByKeys (m b : LambdaClass) : Bool :=
  let c := lambdaClassSub m b
  lambdaCubicSolubleByKeys b.1 c.1 (eisensteinLiftNine (lambdaUnitRep b.2))
    (eisensteinLiftNine (lambdaUnitRep c.2))

theorem lambdaClassCubicSolubleByKeys_eq (m b : LambdaClass) :
    lambdaClassCubicSolubleByKeys m b = lambdaClassCubicSolubleFast m b := by
  simp only [lambdaClassCubicSolubleByKeys, lambdaClassCubicSolubleFast,
    lambdaCubicSolubleByKeys, lambdaCubicSolubleFast]
  rw [lambdaCubicChartByKeys_eq _ _ _ _ (by decide),
    lambdaCubicChartByKeys_eq _ _ _ _ b.1.isLt,
    lambdaCubicChartByKeys_eq _ _ _ _ (lambdaClassSub m b).1.isLt]

end OEIS.A060748
