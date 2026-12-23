import Conjectures.Collatz.WordFibers0150Certificate

theorem Conjectures.Collatz.WordFibers0158Certificate : (by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 27))) k; let xs := ws 5 19; let ys := xs.eraseDups; ys.length = 18 ∧ xs.count 13 = 232 ∧ (∀ a : Nat, xs.count a ≤ 232) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 273843) := by
  intro ws xs ys
  exact FiberCount0150.certify xs 18 13 232 273843 (by decide +kernel)
