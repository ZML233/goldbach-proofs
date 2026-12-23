import Conjectures.Collatz.WordFibers0150Certificate

theorem Conjectures.Collatz.WordFibers0155Certificate : (by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 27))) k; let xs := ws 5 18; let ys := xs.eraseDups; ys.length = 18 ∧ xs.count 20 = 184 ∧ (∀ a : Nat, xs.count a ≤ 184) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 166723) := by
  intro ws xs ys
  exact FiberCount0150.certify xs 18 20 184 166723 (by decide +kernel)
