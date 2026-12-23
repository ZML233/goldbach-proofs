import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- SatoriYoukai, CollatzUnconditional/FFDefs.lean, recordCounts.
-- Independent clock comparison for the two step conventions.
namespace ClockStep

def T (x : Nat) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def F (k x : Nat) : Nat := Nat.rec x (fun _ y => T y) k
def U (k x : Nat) : Nat := Nat.rec 0 (fun i a => a + F i x % 2) k
def C (x : Nat) := if x % 2 = 0 then x / 2 else 3*x+1
def R (k x : Nat) : Nat := Nat.rec x (fun _ y => C y) k

theorem advance (m x : Nat) : R (m + 1 + R m x % 2) x = T (R m x) := by
  by_cases h : R m x % 2 = 0
  · rw [h, Nat.add_zero]
    change C (R m x) = _
    simp only [T, C, h, ↓reduceIte]
  · rw [show R m x % 2 = 1 by omega]
    change C (C (R m x)) = _
    have he : (3*R m x + 1) % 2 = 0 := by omega
    simp only [C, T, h, he, ↓reduceIte]

theorem clock (k x : Nat) : R (k + U k x) x = F k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : k + 1 + U (k+1) x = k + U k x + 1 + R (k+U k x) x % 2 := by
      rw [ih, show U (k+1) x = U k x + F k x % 2 from rfl]
      omega
    rw [h, advance, ih]
    rfl

end ClockStep

theorem Conjectures.Collatz.ShortcutClockEmbedding : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; let U := fun k x : Nat => Nat.rec 0 (fun i a => a + F i x % 2) k; let C := fun x : Nat => if x % 2 = 0 then x / 2 else 3*x+1; let R := fun k x : Nat => Nat.rec x (fun _ y => C y) k; ∀ k x : Nat, R (k + U k x) x = F k x) := by
  exact ClockStep.clock
