import Mathlib

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
theorem Conjectures.Collatz.ResidueBlock0015Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 63552 = (1, 67, 32) ∧ (run 63387).2.1 = 208 ∧
        (∀ n : Nat, 61441 ≤ n → n ≤ 65536 → (run n).1 = 1 ∧ (run n).2.1 ≤ 208 ∧ 2 ^ (run n).2.1 * (3 ^ 32 * 63552) ≤ 2 ^ 67 * (3 ^ (run n).2.2 * n))) := by
  classical
  intro step run
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro n h1 h2
    let okb : Nat → Bool := fun k =>
      (run k).1 == 1 && decide ((run k).2.1 ≤ 208) &&
        decide (2 ^ (run k).2.1 * (3 ^ 32 * 63552) ≤ 2 ^ 67 * (3 ^ (run k).2.2 * k))
    have hcert : ∀ i : Fin 8, (List.range 512).all (fun j => okb (61441 + i.val * 512 + j)) = true := by
      decide +kernel
    have hspec : ∀ k, okb k = true → (run k).1 = 1 ∧ (run k).2.1 ≤ 208 ∧
        2 ^ (run k).2.1 * (3 ^ 32 * 63552) ≤ 2 ^ 67 * (3 ^ (run k).2.2 * k) := by
      intro k hk
      simp only [okb, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
      exact ⟨hk.1.1, hk.1.2, hk.2⟩
    let i : Fin 8 := ⟨(n - 61441) / 512, by omega⟩
    let j : Nat := (n - 61441) % 512
    have hmem : j ∈ List.range 512 := by
      dsimp [j]
      rw [List.mem_range]
      exact Nat.mod_lt _ (by norm_num)
    have hok := (List.all_eq_true.mp (hcert i)) j hmem
    have heq : 61441 + i.val * 512 + j = n := by
      dsimp [i, j]
      have := Nat.div_add_mod (n - 61441) 512
      omega
    rw [heq] at hok
    exact hspec n hok
