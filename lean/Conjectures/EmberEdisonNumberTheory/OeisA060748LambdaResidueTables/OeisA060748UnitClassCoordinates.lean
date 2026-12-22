import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

abbrev EisensteinModNine := Fin 9 × Fin 9
abbrev LambdaUnitClass := Fin 3 × Fin 3 × Fin 3
abbrev LambdaClass := Fin 3 × LambdaUnitClass

def eisensteinReduceNine (p : ℤ × ℤ) : EisensteinModNine :=
  (⟨(p.1 % 9).toNat, by omega⟩, ⟨(p.2 % 9).toNat, by omega⟩)

def eisensteinLiftNine (p : EisensteinModNine) : ℤ × ℤ :=
  (p.1.val, p.2.val)

def eisensteinCoordMul (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)

def eisensteinMulNine (p q : EisensteinModNine) : EisensteinModNine :=
  eisensteinReduceNine (eisensteinCoordMul (eisensteinLiftNine p) (eisensteinLiftNine q))

def eisensteinNegNine (p : EisensteinModNine) : EisensteinModNine :=
  eisensteinReduceNine (-(p.1.val : ℤ), -(p.2.val : ℤ))

def eisensteinCubeNine (p : EisensteinModNine) : EisensteinModNine :=
  eisensteinMulNine (eisensteinMulNine p p) p

def eisensteinUnitNine (p : EisensteinModNine) : Bool :=
  (p.1.val + p.2.val) % 3 != 0

def eisensteinUnitGenPower (g : EisensteinModNine) (i : Fin 3) : EisensteinModNine :=
  if i = 0 then (1, 0) else if i = 1 then g else eisensteinMulNine g g

def lambdaUnitRep (d : LambdaUnitClass) : EisensteinModNine :=
  eisensteinMulNine
    (eisensteinMulNine (eisensteinUnitGenPower (0, 1) d.1)
      (eisensteinUnitGenPower (0, 2) d.2.1))
    (eisensteinUnitGenPower (1, 3) d.2.2)

def lambdaUnitClasses : List LambdaUnitClass :=
  (List.finRange 3).flatMap fun i =>
    (List.finRange 3).flatMap fun j =>
      (List.finRange 3).map fun k => (i, j, k)

def lambdaUnitClassOf (p : EisensteinModNine) : Option LambdaUnitClass :=
  lambdaUnitClasses.find? fun d =>
    p == lambdaUnitRep d || p == eisensteinNegNine (lambdaUnitRep d)

theorem lambdaUnitRep_isUnit (d : LambdaUnitClass) :
    eisensteinUnitNine (lambdaUnitRep d) = true := by
  revert d
  decide

theorem lambdaUnitClassOf_rep (d : LambdaUnitClass) :
    lambdaUnitClassOf (lambdaUnitRep d) = some d ∧
      lambdaUnitClassOf (eisensteinNegNine (lambdaUnitRep d)) = some d := by
  revert d
  decide

theorem lambdaUnitClassOf_spec (p : EisensteinModNine) :
    if eisensteinUnitNine p then
      ∃ d, lambdaUnitClassOf p = some d ∧
        (p = lambdaUnitRep d ∨ p = eisensteinNegNine (lambdaUnitRep d))
    else lambdaUnitClassOf p = none := by
  revert p
  decide

theorem eisensteinCubeNine_of_unit (p : EisensteinModNine) :
    eisensteinUnitNine p = true →
      eisensteinCubeNine p = (1, 0) ∨ eisensteinCubeNine p = (8, 0) := by
  revert p
  decide

theorem eisensteinCubeNine_eq_unit_imp_unit (p : EisensteinModNine) :
    eisensteinUnitNine (eisensteinCubeNine p) = true → eisensteinUnitNine p = true := by
  revert p
  decide

def lambdaUnitClassAdd (d e : LambdaUnitClass) : LambdaUnitClass :=
  (d.1 + e.1, d.2.1 + e.2.1, d.2.2 + e.2.2)

def lambdaUnitClassSub (d e : LambdaUnitClass) : LambdaUnitClass :=
  (d.1 - e.1, d.2.1 - e.2.1, d.2.2 - e.2.2)

def lambdaClassSub (d e : LambdaClass) : LambdaClass :=
  (d.1 - e.1, lambdaUnitClassSub d.2 e.2)

set_option maxHeartbeats 2000000 in
theorem lambdaUnitRep_add (d e : LambdaUnitClass) :
    eisensteinMulNine (lambdaUnitRep d) (lambdaUnitRep e) =
        lambdaUnitRep (lambdaUnitClassAdd d e) ∨
      eisensteinMulNine (lambdaUnitRep d) (lambdaUnitRep e) =
        eisensteinNegNine (lambdaUnitRep (lambdaUnitClassAdd d e)) := by
  revert d e
  decide

theorem lambdaUnitClassAdd_sub (d e : LambdaUnitClass) :
    lambdaUnitClassAdd e (lambdaUnitClassSub d e) = d := by
  rcases d with ⟨a, b, c⟩
  rcases e with ⟨i, j, k⟩
  simp [lambdaUnitClassAdd, lambdaUnitClassSub, add_comm, sub_add_cancel]

theorem lambdaUnitRep_sub (d e : LambdaUnitClass) :
    eisensteinMulNine (lambdaUnitRep e) (lambdaUnitRep (lambdaUnitClassSub d e)) =
        lambdaUnitRep d ∨
      eisensteinMulNine (lambdaUnitRep e) (lambdaUnitRep (lambdaUnitClassSub d e)) =
        eisensteinNegNine (lambdaUnitRep d) := by
  simpa only [lambdaUnitClassAdd_sub] using lambdaUnitRep_add e (lambdaUnitClassSub d e)

theorem card_lambdaClass : Nat.card LambdaClass = 81 := by
  simp [Nat.card_eq_fintype_card]

end OEIS.A060748
