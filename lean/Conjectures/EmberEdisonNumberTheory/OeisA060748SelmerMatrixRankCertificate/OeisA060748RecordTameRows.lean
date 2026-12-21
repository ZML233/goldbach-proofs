import Conjectures.EmberEdisonNumberTheory.OeisA060748SelmerMatrixRankCertificate.OeisA060748SelmerRankCertificate
import Conjectures.EmberEdisonNumberTheory.OeisA060748SelmerMatrixRankCertificate.OeisA060748TameSelmerRow
import Mathlib.Tactic.FinCases

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open scoped Matrix

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev EisensteinCoordinates := ℤ × ℤ

private def eisensteinCoordinateMul {R : Type*} [Ring R] (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

private def inertPower {p : ℕ} (x : ZMod p × ZMod p) : ℕ → ZMod p × ZMod p
  | 0 => (1, 0)
  | k + 1 => eisensteinCoordinateMul (inertPower x k) x

structure RecordTamePlace (n : ℕ) where
  prime : ℕ
  splitRoot : Option ℕ
  uniformizer : Fin n
  totalUnit : EisensteinCoordinates
  totalCharacter : ZMod 3
  generatorCharacter : Fin n → ZMod 3

private def splitReduction (p r : ℕ) (x : EisensteinCoordinates) : ZMod p :=
  (x.1 : ZMod p) + (x.2 : ZMod p) * (r : ZMod p)

private def inertReduction (p : ℕ) (x : EisensteinCoordinates) : ZMod p × ZMod p :=
  (x.1, x.2)

private def hasRecordCharacter (p : ℕ) (r : Option ℕ) (x : EisensteinCoordinates)
    (e : ZMod 3) : Prop :=
  match r with
  | some r => splitReduction p r x ^ ((p - 1) / 3) = (r : ZMod p) ^ e.val
  | none =>
    inertPower (inertReduction p x) ((p * p - 1) / 3) = inertPower (p := p) (0, 1) e.val

private instance (p : ℕ) (r : Option ℕ) (x : EisensteinCoordinates) (e : ZMod 3) :
    Decidable (hasRecordCharacter p r x e) := by
  cases r <;> unfold hasRecordCharacter <;> infer_instance

def RecordTamePlace.Valid {n : ℕ} (v : RecordTamePlace n) (m : ℤ)
    (g : Fin n → EisensteinCoordinates) : Prop :=
  v.prime.Prime ∧ eisensteinCoordinateMul (g v.uniformizer) v.totalUnit = (m, 0) ∧
  (match v.splitRoot with
  | some r => v.prime % 3 = 1 ∧
      (r : ZMod v.prime) ^ 2 + (r : ZMod v.prime) + 1 = 0 ∧
      splitReduction v.prime r (g v.uniformizer) = 0
  | none => v.prime % 3 = 2 ∧ inertReduction v.prime (g v.uniformizer) = (0, 0)) ∧
  hasRecordCharacter v.prime v.splitRoot v.totalUnit v.totalCharacter ∧
  ∀ j, j ≠ v.uniformizer →
    hasRecordCharacter v.prime v.splitRoot (g j) (v.generatorCharacter j)

private instance {n : ℕ} (v : RecordTamePlace n) (m : ℤ) (g : Fin n → EisensteinCoordinates) :
    Decidable (v.Valid m g) := by
  rcases v with ⟨p, root, i, u, μ, χ⟩
  cases root <;> unfold RecordTamePlace.Valid <;> infer_instance

def recordTameMatrix {k n : ℕ} (places : Fin k → RecordTamePlace n) :
    Matrix (Fin k) (Fin n) (ZMod 3) :=
  fun i => tameSelmerRow (places i).uniformizer 1 (places i).totalCharacter
    (places i).generatorCharacter

theorem recordTameKernel_finrank_le {k n : ℕ} (places : Fin k → RecordTamePlace n)
    (cols : Fin k → Fin n) (B : Matrix (Fin k) (Fin k) (ZMod 3))
    (hB : B * (recordTameMatrix places).submatrix id cols = 1) :
    Module.finrank (ZMod 3) (recordTameMatrix places).mulVecLin.ker ≤ n - k := by
  rw [selmerKernel_finrank, Fintype.card_fin]
  have h := selmerMatrix_rank_ge_of_leftInverseMinor (recordTameMatrix places) id cols B hB
  omega

end OEIS.A060748
