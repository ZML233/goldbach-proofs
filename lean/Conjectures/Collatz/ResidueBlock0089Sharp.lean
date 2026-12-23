import Mathlib

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 80000000 in
theorem Conjectures.Collatz.ResidueBlock0089Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 366247 = (1, 125, 67) ∧ (run 365185).2.1 = 228 ∧
        (∀ n : Nat, 364545 ≤ n → n ≤ 368640 → (run n).1 = 1 ∧ (run n).2.1 ≤ 228 ∧ 2 ^ (run n).2.1 * (3 ^ 67 * 366247) ≤ 2 ^ 125 * (3 ^ (run n).2.2 * n))) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · have checked : let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        ∀ i : Fin 4096,
          let n := 364545 + (i : Nat)
          (run n).1 = 1 ∧ (run n).2.1 ≤ 228 ∧
            2 ^ (run n).2.1 * (3 ^ 67 * 366247) ≤ 2 ^ 125 * (3 ^ (run n).2.2 * n) := by
      decide +kernel
    intro n hlo hhi
    let i : Fin 4096 := ⟨n - 364545, by omega⟩
    have hn : 364545 + (i : Nat) = n := by dsimp [i]; omega
    simpa only [hn] using checked i
