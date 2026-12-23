import Mathlib

theorem Conjectures.Collatz.WordFibers0027Certificate : (by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 3))) k; let xs := ws 3 8; let ys := xs.eraseDups; ys.length = 2 ∧ xs.count 2 = 12 ∧ (∀ a : Nat, xs.count a ≤ 12) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 102) := by
  intro ws xs ys
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  have bound : xs.all (fun a => decide (xs.count a ≤ 12)) = true := by decide +kernel
  rw [List.all_eq_true] at bound
  intro a
  by_cases ha : a ∈ xs
  · exact of_decide_eq_true (bound a ha)
  · rw [List.count_eq_zero_of_not_mem ha]
    exact Nat.zero_le _
