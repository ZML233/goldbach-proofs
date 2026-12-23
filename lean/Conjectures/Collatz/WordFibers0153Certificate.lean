import Conjectures.Collatz.WordFibers0150Certificate

theorem Conjectures.Collatz.WordFibers0153Certificate : (by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 81))) k; let xs := ws 5 17; let ys := xs.eraseDups; ys.length = 54 ∧ xs.count 10 = 48 ∧ (∀ a : Nat, xs.count a ≤ 48) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 32187) := by
  intro ws xs ys
  exact FiberCount0150.certify xs 54 10 48 32187 (by decide +kernel)
