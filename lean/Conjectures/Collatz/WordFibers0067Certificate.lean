import Mathlib

theorem Conjectures.Collatz.WordFibers0067Certificate : (by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 9))) k; let xs := ws 3 21; let ys := xs.eraseDups; ys.length = 6 ∧ xs.count 7 = 36 ∧ (∀ a : Nat, xs.count a ≤ 36) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 2940) := by
  intro ws xs ys
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro a
    by_cases ha : a ∈ xs
    · have hall : ∀ a ∈ xs, xs.count a ≤ 36 := by decide +kernel
      exact hall a ha
    · have hz : xs.count a = 0 := by
        simp only [List.count_eq_zero]
        exact ha
      omega
  · decide +kernel
