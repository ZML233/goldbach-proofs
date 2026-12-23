import Mathlib
import Conjectures.Collatz.ResidueBlock0071Sharp

namespace CollatzClock

/-- Balanced evaluation of both stopping-time counts over any dyadic progression.
The leaf is shared by the two counters and by the termination check. -/
def forest (H U stride k : ℕ) : ℕ → Bool × ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → Bool × ℕ × ℕ)
    (fun n =>
      let s := CollatzBlocks.eval n
      (s.1 == 1, if s.2.1 + s.2.2 ≤ H then 1 else 0, if s.2.2 ≤ U then 1 else 0))
    (fun j t n =>
      let L := t n
      let R := t (n + stride * 2^j)
      (L.1 && R.1, L.2.1 + R.2.1, L.2.2 + R.2.2)) k

theorem forest_eq (H U stride k base : ℕ) :
    forest H U stride k base = audit 500 H U base stride (2 ^ k) := by
  induction k generalizing base with
  | zero =>
    rw [pow_zero]
    change ((CollatzBlocks.eval base).1 == 1,
      if (CollatzBlocks.eval base).2.1 + (CollatzBlocks.eval base).2.2 ≤ H then 1 else 0,
      if (CollatzBlocks.eval base).2.2 ≤ U then 1 else 0) =
      (true && (fast 500 (base + stride * 0,0,0)).1 == 1,
        0 + if (fast 500 (base + stride * 0,0,0)).2.1 + (fast 500 (base + stride * 0,0,0)).2.2 ≤ H then 1 else 0,
        0 + if (fast 500 (base + stride * 0,0,0)).2.2 ≤ U then 1 else 0)
    simp only [Nat.mul_zero, Nat.add_zero, Bool.true_and, Nat.zero_add,
      CollatzBlocks.eval_eq, fast_run]
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, audit_add]
    rw [← ih, ← ih]
    rfl

theorem block (H U stride k base a b : ℕ)
    (h : forest H U stride k base = (true,a,b)) :
    audit 500 H U base stride (2 ^ k) = (true,a,b) := by
  rwa [← forest_eq]
end CollatzClock


theorem Conjectures.Collatz.TwoClocks0149Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (524299+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 133); let u := fun i : Nat => decide ((w i).2.2 ≤ 38); let xs := List.range 16384; (∀ i : Nat, i < 16384 → (w i).1 = 1) ∧ (xs.filter h).length = 7649 ∧ (xs.filter u).length = 6289 ∧ (xs.filter (fun i => h i && u i)).length = 6289) := by
  exact CollatzClock.check 500 19 524299 32 16384 133 38 7649 6289
    (by decide) (by decide) rfl rfl
    (CollatzClock.block 133 38 32 14 524299 7649 6289 (by decide +kernel))
