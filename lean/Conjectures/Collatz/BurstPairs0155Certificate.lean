import Conjectures.Collatz.BurstPairs0000Certificate

theorem Conjectures.Collatz.BurstPairs0155Certificate : (by
  exact let S := fun n : Nat => Nat.rec (3*n+1) (fun _ x => if x % 2=0 then x/2 else x) 24; let xs := (List.range 4096).map (fun i => 1269761+2*i); let B := fun n : Nat => n % 4 == 1; let c := fun a b : Bool => (xs.filter (fun n => (B n == a) && (B (S n) == b))).length; (∀ n : Nat, n ∈ xs → S n % 2 = 1) ∧ c true true = 1023 ∧ c true false = 1025 ∧ c false true = 1024 ∧ c false false = 1024) := by
  exact CollatzBurst.certify 12 317440 10 1023 1025 (by decide) (by decide) (by decide)
