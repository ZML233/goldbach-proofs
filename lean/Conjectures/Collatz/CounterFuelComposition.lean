import Mathlib

theorem Conjectures.Collatz.CounterFuelComposition : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; ∀ a b n : Nat, run (a+b) n = ((run b (run a n).1).1, (run a n).2.1 + (run b (run a n).1).2.1, (run a n).2.2 + (run b (run a n).1).2.2)) := by
  intro step run a b n
  let iter := fun fuel (s0 : Nat × Nat × Nat) => Nat.rec (motive := fun _ => Nat × Nat × Nat) s0 (fun _ s => step s) fuel
  have hshift : ∀ fuel x c1 c2, iter fuel (x, c1, c2) = ((run fuel x).1, c1 + (run fuel x).2.1, c2 + (run fuel x).2.2) := by
    intro fuel
    induction fuel with
    | zero =>
      intro x c1 c2
      simp [iter, run]
    | succ fuel ih =>
      intro x c1 c2
      change step (iter fuel (x, c1, c2)) = ((step (run fuel x)).1, c1 + (step (run fuel x)).2.1, c2 + (step (run fuel x)).2.2)
      rw [ih x c1 c2]
      rcases h : run fuel x with ⟨v, d1, d2⟩
      dsimp only [step]
      split_ifs <;> simp [Nat.add_assoc]
  have hcomp : ∀ b a n, run (a + b) n = iter b (run a n) := by
    intro b
    induction b with
    | zero =>
      intro a n
      rfl
    | succ b ih =>
      intro a n
      change step (run (a + b) n) = step (iter b (run a n))
      rw [ih a n]
  rw [hcomp b a n]
  rcases h : run a n with ⟨v, c1, c2⟩
  exact hshift b v c1 c2
