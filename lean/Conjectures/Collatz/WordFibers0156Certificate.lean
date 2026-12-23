import Conjectures.Collatz.WordFibers0150Certificate

theorem Conjectures.Collatz.WordFibers0156Certificate : (by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 81))) k; let xs := ws 5 18; let ys := xs.eraseDups; ys.length = 54 ∧ xs.count 47 = 62 ∧ (∀ a : Nat, xs.count a ≤ 62) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 54828) := by
  intro ws xs ys
  exact FiberCount0150.certify xs 54 47 62 54828 (by decide +kernel)
