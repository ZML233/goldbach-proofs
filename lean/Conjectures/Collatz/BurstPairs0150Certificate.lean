import Conjectures.Collatz.BurstPairs0000Certificate

theorem Conjectures.Collatz.BurstPairs0150Certificate : (by
  exact let S := fun n : Nat => Nat.rec (3*n+1) (fun _ x => if x % 2=0 then x/2 else x) 24; let xs := (List.range 4096).map (fun i => 1228801+2*i); let B := fun n : Nat => n % 4 == 1; let c := fun a b : Bool => (xs.filter (fun n => (B n == a) && (B (S n) == b))).length; (∀ n : Nat, n ∈ xs → S n  %  2 = 1) ∧ c true true = 1025 ∧ c true false = 1023 ∧ c false true = 1024 ∧ c false false = 1024) := by
  exact CollatzBurst.certify 12 307200 10 1025 1023 (by decide) (by decide) (by decide)
