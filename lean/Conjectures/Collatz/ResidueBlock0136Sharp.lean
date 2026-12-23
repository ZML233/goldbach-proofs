import Mathlib

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 80000000 in
theorem Conjectures.Collatz.ResidueBlock0136Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 557200 = (1, 105, 54) ∧ (run 560295).2.1 = 227 ∧
        (∀ n : Nat, 557057 ≤ n → n ≤ 561152 → (run n).1 = 1 ∧ (run n).2.1 ≤ 227 ∧ 2 ^ (run n).2.1 * (3 ^ 54 * 557200) ≤ 2 ^ 105 * (3 ^ (run n).2.2 * n))) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · have checked : let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        ∀ i : Fin 4096,
          let n := 557057 + (i : Nat)
          (run n).1 = 1 ∧ (run n).2.1 ≤ 227 ∧
            2 ^ (run n).2.1 * (3 ^ 54 * 557200) ≤ 2 ^ 105 * (3 ^ (run n).2.2 * n) := by
      decide +kernel
    intro n hlo hhi
    let i : Fin 4096 := ⟨n - 557057, by omega⟩
    have hn : 557057 + (i : Nat) = n := by dsimp [i]; omega
    simpa only [hn] using checked i
