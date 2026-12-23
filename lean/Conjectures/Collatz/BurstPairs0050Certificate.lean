import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Modulo-four transition after Chang, arXiv:2603.25753.
-- The first odd result is stationary. The accelerated recursion terminates
-- there and agrees with the prescribed recursion for every fuel and input.
namespace ChangPair409601

def step (x : Nat) := if x % 2 = 0 then x / 2 else x
def iter (f x : Nat) := Nat.rec (motive := fun _ => Nat) x (fun _ y => step y) f

theorem front (f x : Nat) : iter (f+1) x = iter f (step x) := by
  induction f with
  | zero => rfl
  | succ f ih => exact congrArg step ih

theorem fixed (f x : Nat) (h : x % 2 ≠ 0) : iter f x = x := by
  induction f with
  | zero => rfl
  | succ f ih => rw [front, show step x = x by simp only [step, ite_eq_right h], ih]

def go (f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun n => n)
    (fun _ g n => bif Nat.beq (Nat.mod n 2) 0 then g (Nat.div n 2) else n) f

theorem fast (f n : Nat) : go f n = iter f n := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    change (bif n % 2 == 0 then go f (n/2) else n) = _
    by_cases he : n % 2 = 0
    · rw [front, show step n = n/2 by simp only [step, ite_eq_left he],
        show (n % 2 == 0) = true by simp [he]]
      exact ih _
    · rw [fixed _ n he, show (n % 2 == 0) = false by simpa only [beq_eq_false_iff_ne] using he]
      rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem check (S : Nat → Nat) (eq : S = fun n => go 24 (3*n+1)) :
    let xs := (List.range 4096).map (fun i => 409601+2*i); let B := fun n : Nat => n % 4 == 1; let c := fun a b : Bool => (xs.filter (fun n => (B n == a) && (B (S n) == b))).length; (∀ n : Nat, n ∈ xs → S n % 2 = 1) ∧ c true true = 1024 ∧ c true false = 1024 ∧ c false true = 1024 ∧ c false false = 1024 := by
  subst S
  dsimp only
  constructor
  · have hh : ((List.range 4096).map (fun i => 409601+2*i)).all (fun n => go 24 (3*n+1) % 2 == 1) = true := by decide +kernel
    intro n hn
    exact beq_iff_eq.mp (List.all_eq_true.mp hh n hn)
  · decide +kernel
end ChangPair409601

set_option maxHeartbeats 8000000 in
theorem Conjectures.Collatz.BurstPairs0050Certificate : (by
  exact let S := fun n : Nat => Nat.rec (3*n+1) (fun _ x => if x % 2=0 then x/2 else x) 24; let xs := (List.range 4096).map (fun i => 409601+2*i); let B := fun n : Nat => n % 4 == 1; let c := fun a b : Bool => (xs.filter (fun n => (B n == a) && (B (S n) == b))).length; (∀ n : Nat, n ∈ xs → S n % 2 = 1) ∧ c true true = 1024 ∧ c true false = 1024 ∧ c false true = 1024 ∧ c false false = 1024) := by
  intro S
  have eq (f n : Nat) : Nat.rec (motive := fun _ => Nat) n
      (fun _ x => if x % 2 = 0 then x/2 else x) f = ChangPair409601.go f n := (ChangPair409601.fast f n).symm
  exact ChangPair409601.check S (funext fun n => eq 24 (3*n+1))
