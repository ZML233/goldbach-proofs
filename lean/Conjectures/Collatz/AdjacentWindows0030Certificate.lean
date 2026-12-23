-- Ordinary stopping times follow Lu Yaping and SatoriYoukai,
-- collatz-step-differences-lean4, README.md, revision d7c92086.
-- The state keeps the number of compressed steps and the odd-input count.
-- The scalar recursion below counts an odd input twice and stops at one.

namespace CollatzAdjacentClock0030

def advance (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if s.1 = 1 then s
  else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
  else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

def iterateFrom (k : Nat) (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat × Nat) s (fun _ t => advance t) k

theorem firstStep (k : Nat) (s : Nat × Nat × Nat) :
    iterateFrom (k+1) s = iterateFrom k (advance s) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg advance ih

theorem atOne (k a b : Nat) : iterateFrom k (1,a,b) = (1,a,b) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg advance ih

def ticks (k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ next n =>
    if n = 1 then 0
    else if n % 2 = 0 then next (n / 2) + 1
    else next ((3*n+1) / 2) + 2) k

theorem ticks_succ (k n : Nat) :
    ticks (k+1) n = if n = 1 then 0 else if n % 2 = 0 then ticks k (n/2) + 1
      else ticks k ((3*n+1)/2) + 2 := rfl

theorem clock (k n a b : Nat) :
    (iterateFrom k (n,a,b)).2.1 + (iterateFrom k (n,a,b)).2.2 = a+b+ticks k n ∧
    (ticks k n < k → (iterateFrom k (n,a,b)).1 = 1) := by
  induction k generalizing n a b with
  | zero => exact ⟨rfl, fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    rw [ticks_succ]
    by_cases hn : n = 1
    · subst n
      simp only [atOne, ite_true, Nat.add_zero, implies_true, and_self]
    rw [firstStep]
    by_cases hp : n % 2 = 0
    · simp only [advance, hn, hp, ite_true, ite_false]
      have h := ih (n/2) (a+1) b
      exact ⟨by omega, fun lt => h.2 (by omega)⟩
    · simp only [advance, hn, hp, ite_false]
      have h := ih ((3*n+1)/2) (a+1) (b+1)
      exact ⟨by omega, fun lt => h.2 (by omega)⟩

def good (k up down n : Nat) : Bool :=
  let a := ticks k n
  let b := ticks k (n+1)
  decide (a < k ∧ b < k ∧ b ≤ a + up ∧ a ≤ b + down)

def tie (k n : Nat) : Bool := ticks k n == ticks k (n+1)

def Block (k up down start len count : Nat) : Prop :=
  (List.range' start len).all (good k up down) = true ∧
  ((List.range' start len).filter (tie k)).length = count

theorem join {k up down start l r a b : Nat}
    (left : Block k up down start l a) (right : Block k up down (start+l) r b) :
    Block k up down start (l+r) (a+b) := by
  unfold Block at *
  rw [← List.range'_append_1, List.all_append, List.filter_append, List.length_append,
    left.1, right.1, left.2, right.2]
  exact ⟨rfl, rfl⟩


theorem extract {k up down start len count : Nat}
    (win : Block k up down start len count) :
    (∀ n, start ≤ n → n < start + len →
       (iterateFrom k (n,0,0)).1 = 1 ∧ (iterateFrom k (n+1,0,0)).1 = 1 ∧
       ticks k (n+1) ≤ ticks k n + up ∧ ticks k n ≤ ticks k (n+1) + down) ∧
    ((List.range len).filter (fun i => ticks k (start+i) == ticks k (start+i+1))).length = count := by
  constructor
  · intro n hn hm
    have mem : n ∈ List.range' start len := by
      exact List.mem_range'.mpr ⟨n-start, by omega, by omega⟩
    have ok := List.all_eq_true.mp win.1 n mem
    unfold good at ok
    have h := of_decide_eq_true ok
    exact ⟨(clock k n 0 0).2 h.1, (clock k (n+1) 0 0).2 h.2.1, h.2.2⟩
  · have eq := win.2
    rw [List.range'_eq_map_range, List.filter_map, List.length_map] at eq
    exact eq

theorem scalar (k : Nat) :
    (fun n => (iterateFrom k (n,0,0)).2.1 + (iterateFrom k (n,0,0)).2.2) = ticks k := by
  funext n
  exact (clock k n 0 0).1.trans (Nat.zero_add _)

theorem result (k lo hi count up down low high : Nat)
    (win : Block k up down lo (hi+1-lo) count)
    (minDiff : ticks k low = ticks k (low+1) + down)
    (maxDiff : ticks k (high+1) = ticks k high + up) :
    let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
    let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel
    let H := fun n => (run k n).2.1 + (run k n).2.2
    let A := fun n => H (n+1) ≤ H n + up ∧ H n ≤ H (n+1) + down
    (∀ n, lo ≤ n → n ≤ hi → (run k n).1 = 1 ∧ (run k (n+1)).1 = 1 ∧ A n) ∧
    H low = H (low+1) + down ∧ H (high+1) = H high + up ∧
    ((List.range (hi+1-lo)).filter (fun i => H (lo+i) == H (lo+i+1))).length = count := by
  intro step run H A
  have eq : H = ticks k := scalar k
  unfold A
  rw [eq]
  exact ⟨fun n h h' => (extract win).1 n h (by omega), minDiff, maxDiff, (extract win).2⟩

-- Consecutive blocks count left endpoints. The last comparison of each
-- block reads the next start, which is not an extra left endpoint.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem block0 : Block 500 274 287 61441 256 108 := by
  unfold Block
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem block1 : Block 500 274 287 61697 256 123 := by
  unfold Block
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem block2 : Block 500 274 287 61953 256 112 := by
  unfold Block
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem block3 : Block 500 274 287 62209 256 140 := by
  unfold Block
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem block4 : Block 500 274 287 62465 256 118 := by
  unfold Block
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem block5 : Block 500 274 287 62721 256 127 := by
  unfold Block
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem block6 : Block 500 274 287 62977 256 110 := by
  unfold Block
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem block7 : Block 500 274 287 63233 256 121 := by
  unfold Block
  decide +kernel

set_option maxRecDepth 8192 in
theorem window : Block 500 274 287 61441 2048 959 :=
  (@join 500 274 287 61441 1024 1024 483 476
    (@join 500 274 287 61441 512 512 231 252
    (@join 500 274 287 61441 256 256 108 123
    block0 block1) (@join 500 274 287 61953 256 256 112 140
    block2 block3)) (@join 500 274 287 62465 512 512 245 231
    (@join 500 274 287 62465 256 256 118 127
    block4 block5) (@join 500 274 287 62977 256 256 110 121
    block6 block7)))

end CollatzAdjacentClock0030

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.Collatz.AdjacentWindows0030Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 274 ∧ H n ≤ H (n+1) + 287; (∀ n : Nat, 61441 ≤ n → n ≤ 63488 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 63105 = H 63106 + 287 ∧ H 63387 = H 63386 + 274 ∧ ((List.range 2048).filter (fun i => H (61441+i) == H (61441+i+1))).length = 959) := by
  exact CollatzAdjacentClock0030.result 500 61441 63488 959 274 287 63105 63386
    CollatzAdjacentClock0030.window (by decide +kernel) (by decide +kernel)
