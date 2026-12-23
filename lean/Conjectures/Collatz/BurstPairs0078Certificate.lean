import Mathlib

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.Collatz.BurstPairs0078Certificate : (by
  exact let S := fun n : Nat => Nat.rec (3*n+1) (fun _ x => if x % 2=0 then x/2 else x) 24; let xs := (List.range 4096).map (fun i => 638977+2*i); let B := fun n : Nat => n % 4 == 1; let c := fun a b : Bool => (xs.filter (fun n => (B n == a) && (B (S n) == b))).length; (∀ n : Nat, n ∈ xs → S n  %  2 = 1) ∧ c true true = 1024 ∧ c true false = 1024 ∧ c false true = 1024 ∧ c false false = 1024) := by
  intro S xs B c
  constructor
  · have h : xs.all (fun n => decide (S n % 2 = 1)) = true := by decide
    intro n hn
    have hh := (List.all_eq_true.mp h) n hn
    simpa using hh
  · decide
