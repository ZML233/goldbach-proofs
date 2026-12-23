import Conjectures.Collatz.WordFibers0150Certificate

set_option maxHeartbeats 1000000 in
theorem Conjectures.Collatz.WordFibers0157Certificate : (by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 243))) k; let xs := ws 5 18; let ys := xs.eraseDups; ys.length = 162 ∧ xs.count 44 = 22 ∧ (∀ a : Nat, xs.count a ≤ 22) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 17557) := by
  intro ws xs ys
  exact FiberCount0150.certify xs 162 44 22 17557 (by decide +kernel)
