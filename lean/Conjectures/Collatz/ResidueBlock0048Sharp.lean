import Mathlib.Init

-- SPDX-License-Identifier: Apache-2.0
-- Counting and integer comparison follow SatoriYoukai, collatz-step-differences-lean4,
-- CollatzUnconditional/FFDefs.lean, d7c92086b8aefc05f5081b6751742bbba2d97c74.
-- Adapted from the local ResidueBlock0017Sharp proof at fd6ccb7.
-- Its finite range check follows ResidueBlock0015Sharp in goldbach-proofs.
-- Here we certify the state at step 216 and prove that padding preserves it.

namespace ResidueCertificate0048

def advance (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if s.1 = 1 then s
  else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
  else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

def state (n k : Nat) : Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => advance s) k

theorem pad (n k extra : Nat) (hit : (state n k).1 = 1) :
    state n (k + extra) = state n k := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    change advance (state n (k + extra)) = state n k
    rw [ih, advance, ite_eq_left hit]

def good (n : Nat) (s : Nat × Nat × Nat) : Bool :=
  s.1 == 1 && (decide (s.2.1 ≤ 216) &&
    decide (2 ^ s.2.1 * (3 ^ 48 * 198198) ≤ 2 ^ 94 * (3 ^ s.2.2 * n)))

def check (n : Nat) : Bool := good n (state n 216)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem segments : ∀ b : Fin 16,
    (List.range 256).all (fun j => check (196609 + b.val * 256 + j)) = true := by
  decide +kernel

theorem covers (n : Nat) (lo : 196609 ≤ n) (hi : n ≤ 200704) : check n = true := by
  let b : Fin 16 := ⟨(n - 196609) / 256, by omega⟩
  let j := (n - 196609) % 256
  have hj : j ∈ List.range 256 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp (segments b) j hj
  have index : 196609 + b.val * 256 + j = n := by
    dsimp [b, j]
    omega
  exact index ▸ h

set_option maxRecDepth 8192 in
theorem bounds (run : Nat → Nat × Nat × Nat) (eq : ∀ n, run n = state n 500)
    (n : Nat) (lo : 196609 ≤ n) (hi : n ≤ 200704) :
    (run n).1 = 1 ∧ (run n).2.1 ≤ 216 ∧
    2 ^ (run n).2.1 * (3 ^ 48 * 198198) ≤ 2 ^ 94 * (3 ^ (run n).2.2 * n) := by
  have h := covers n lo hi
  simp only [check, good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have same : state n 500 = state n 216 := pad n 216 284 h.1
  rw [eq n, same]
  exact h

end ResidueCertificate0048

set_option maxRecDepth 8192 in
theorem Conjectures.Collatz.ResidueBlock0048Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 198198 = (1, 94, 48) ∧ (run 200334).2.1 = 216 ∧
        (∀ n : Nat, 196609 ≤ n → n ≤ 200704 → (run n).1 = 1 ∧ (run n).2.1 ≤ 216 ∧ 2 ^ (run n).2.1 * (3 ^ 48 * 198198) ≤ 2 ^ 94 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · have eq (k n : Nat) : Nat.rec (motive := fun _ => Nat × Nat × Nat)
        (n, 0, 0) (fun _ s => step s) k = ResidueCertificate0048.state n k := rfl
    exact ResidueCertificate0048.bounds run (eq 500)
