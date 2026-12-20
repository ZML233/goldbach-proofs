import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Parity

namespace GN06

def Frozen : Prop := by
  classical
  exact
    ∀ n : ℕ, 16384 ≤ n → Even n →
      let k := Nat.log 2 n
      let I := (Finset.Icc 3 (n-3)).filter Odd
      let good := fun x : ℕ => Nat.Prime x ∧ Nat.Prime (n-x)
      let jump := fun x i : ℕ =>
        let z := if i < 4 then x else n-x
        let d := Nat.minFac z
        let h := if i % 2 = 0 then d-1 else d+1
        let y := if i % 4 < 2 then x-h else x+h
        if Nat.Prime z ∨ y ∉ I then x else y
      ∀ x ∈ I, ∃ t : ℕ, t ≤ k ∧ ∃ f : ℕ → ℕ,
        f 0 = x ∧ good (f t) ∧
        (∀ j : ℕ, j < t → ∃ i : ℕ, i < 8 ∧ f (j+1) = jump (f j) i) ∧
        ((∀ j : ℕ, j < t → f j < f (j+1)) ∨
         (∀ j : ℕ, j < t → f (j+1) < f j))

def Valid (n x : ℕ) : Prop := 3 ≤ x ∧ x ≤ n-3 ∧ x % 2 = 1

instance (n x : ℕ) : Decidable (Valid n x) := by unfold Valid; infer_instance

def Good (n x : ℕ) : Prop := x.Prime ∧ (n-x).Prime

instance (n x : ℕ) : Decidable (Good n x) := by unfold Good; infer_instance

def jump (n x i : ℕ) : ℕ :=
  let z := if i < 4 then x else n-x
  let h := if i % 2 = 0 then z.minFac-1 else z.minFac+1
  let y := if i % 4 < 2 then x-h else x+h
  if z.Prime ∨ ¬ Valid n y then x else y

def Toward (inc : Bool) (x y : ℕ) : Prop := if inc then x < y else y < x

instance (inc : Bool) (x y : ℕ) : Decidable (Toward inc x y) := by
  unfold Toward; infer_instance

def Can (n : ℕ) (inc : Bool) : ℕ → ℕ → Prop
  | 0, x => Good n x
  | b+1, x => Good n x ∨ ∃ i < 8, Toward inc x (jump n x i) ∧ Can n inc b (jump n x i)

def Works (n b : ℕ) : Prop :=
  ∀ x, Valid n x → Can n true b x ∨ Can n false b x

end GN06
