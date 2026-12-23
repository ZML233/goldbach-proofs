import Conjectures.TriangleLogSaving.Jr13.G284Jr13Columns
import Conjectures.TriangleLogSaving.Je09.Potential

namespace JR13
open Finset
open Puncture (V)

def oldTileReaders (i : Fin 8) : Finset ℕ :=
  ((attachments.filter fun a => i == a.left || i == a.right).flatMap fun a =>
    a.parentRow :: (if a.childRow < 1124 then [a.childRow] else [])).toFinset

def remaining (i : Fin 8) (j : Fin 4) : ℤ :=
  TLS09.increase j - ∑ r ∈ oldTileReaders i, TLS09.vec r j

-- Twice the solution of the signless incidence system on two triangles
-- with the leaf edges 0--6 and 1--7.
def addedCoefficient (r : ℕ) (j : Fin 4) : ℤ :=
  let b := fun i => remaining i j
  let a₀ := b 0 - b 6
  let a₁ := b 1 - b 7
  match r with
  | 1124 => a₀ + a₁ - b 2
  | 1125 => a₀ + b 2 - a₁
  | 1126 => 2 * b 6
  | 1127 => a₁ + b 2 - a₀
  | 1128 => 2 * b 7
  | 1129 => b 3 + b 4 - b 5
  | 1130 => b 3 + b 5 - b 4
  | 1131 => b 4 + b 5 - b 3
  | _ => 0

def coefficient (r : ℕ) : V := fun j =>
  if r < 1124 then 2 * TLS09.vec r j
  else if r = 1132 then 2 * TLS09.vec 1130 j
  else addedCoefficient r j

def bump (j : Fin 4) := 2 * TLS09.increase j

lemma added_balance (i : Fin 9) :
    ∀ j : Fin 4,
      (∑ r ∈ extraReaders.filter (fun r => 1120 + i.val ∈ row r),
        coefficient r j) = bump j := by
  fin_cases i <;> decide +kernel

end JR13
