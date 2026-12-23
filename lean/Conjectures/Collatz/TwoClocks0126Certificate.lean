import Mathlib.Data.List.Range

-- L-collatz-two-clocks-0126-certificate
-- Two clocks as in Banthia, collatz-density-local, Challenge.lean.
-- https://github.com/anotb/collatz-density-local/blob/13d5a77337e26bec24e11c0b70c441deddf3a15c/Challenge.lean#L22-L43
namespace TwoClocks0126

noncomputable def chase (fuel : Nat) : Nat → Nat → Nat → Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat × Nat × Nat)
    (fun n e u => (n, e, u))
    (fun _ go n e u =>
      if n == 1 then (n, e, u)
      else if n % 2 == 0 then go (n / 2) (e + 1) u
      else go ((3 * n + 1) / 2) (e + 1) (u + 1)) fuel

abbrev Score := Bool × Nat × Nat × Nat

def joinScore (a b : Score) : Score :=
  (a.1 && b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def score (h u : Nat) (s : Nat × Nat × Nat) : Score :=
  let p := decide (s.2.1 + s.2.2 ≤ h)
  let q := decide (s.2.2 ≤ u)
  (s.1 == 1, p.toNat, q.toNat, (p && q).toNat)

noncomputable def batch (b h u lo len : Nat) : Score :=
  Nat.rec (motive := fun _ => Score) (true,0,0,0)
    (fun i prev => joinScore prev (score h u (chase 500 (b + 32 * (lo + i)) 0 0))) len

def step (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if s.1 = 1 then s
  else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
  else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

noncomputable def slow (fuel : Nat) (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat × Nat) s (fun _ t => step t) fuel

-- Move the first step to the front, so evaluation can stop as soon as n = 1.
theorem slow_succ (k : Nat) (s : Nat × Nat × Nat) :
    slow (k+1) s = slow k (step s) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg step ih

theorem slow_one (k e u : Nat) : slow k (1,e,u) = (1,e,u) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (slow_succ k (1,e,u)).trans ih

theorem chase_eq (k n e u : Nat) : chase k n e u = slow k (n,e,u) := by
  induction k generalizing n e u with
  | zero => rfl
  | succ k ih =>
    rw [slow_succ]
    change (if n == 1 then (n,e,u) else if n % 2 == 0 then chase k (n/2) (e+1) u
      else chase k ((3*n+1)/2) (e+1) (u+1)) = slow k (step (n,e,u))
    by_cases hn : n = 1
    · subst n
      exact (slow_one k e u).symm
    · by_cases hp : n % 2 = 0 <;> simp [step, hn, hp, ih]

def tally (w : Nat → Nat × Nat × Nat) (h u n : Nat) : Score :=
  let p := fun i => decide ((w i).2.1 + (w i).2.2 ≤ h)
  let q := fun i => decide ((w i).2.2 ≤ u)
  let xs := List.range n
  (xs.all (fun i => (w i).1 == 1), (xs.filter p).length, (xs.filter q).length,
    (xs.filter (fun i => p i && q i)).length)

theorem filter_succ (p : Nat → Bool) (n : Nat) :
    ((List.range (n+1)).filter p).length = ((List.range n).filter p).length + (p n).toNat := by
  cases hp : p n <;> simp [List.range_succ, List.filter_append, hp]

theorem tally_succ (w : Nat → Nat × Nat × Nat) (h u n : Nat) :
    tally w h u (n+1) = joinScore (tally w h u n) (score h u (w n)) := by
  simp only [tally, filter_succ, joinScore, score]
  simp [List.range_succ]

noncomputable def orbit (b i : Nat) := slow 500 (b + 32*i,0,0)

theorem extend (b h u lo len : Nat) :
    tally (orbit b) h u (lo+len) =
      joinScore (tally (orbit b) h u lo) (batch b h u lo len) := by
  induction len with
  | zero =>
    change _ = joinScore _ (true,0,0,0)
    simp [joinScore]
  | succ k ih =>
    rw [← Nat.add_assoc, tally_succ, ih]
    change _ = joinScore _ (joinScore (batch b h u lo k)
      (score h u (chase 500 (b + 32 * (lo + k)) 0 0)))
    rw [chase_eq]
    simp only [orbit, joinScore, Bool.and_assoc, Nat.add_assoc]

theorem advance {b h u lo len : Nat} {a c : Score}
    (ha : tally (orbit b) h u lo = a) (hc : batch b h u lo len = c) :
    tally (orbit b) h u (lo+len) = joinScore a c := by
  rw [extend, ha, hc]

theorem conclude (w : Nat → Nat × Nat × Nat) {h u n x y z : Nat}
    (check : tally w h u n = (true,x,y,z)) :
    let p := fun i => decide ((w i).2.1 + (w i).2.2 ≤ h)
    let q := fun i => decide ((w i).2.2 ≤ u)
    let xs := List.range n
    (∀ i : Nat, i < n → (w i).1 = 1) ∧ (xs.filter p).length = x ∧
      (xs.filter q).length = y ∧ (xs.filter (fun i => p i && q i)).length = z := by
  simpa only [tally, Prod.mk.injEq, List.all_eq_true, List.mem_range, beq_iff_eq] using check

-- Compare the transition functions before instantiating the recursion at 500.
theorem bridge (f : Nat × Nat × Nat → Nat × Nat × Nat) (hf : f = step)
    {b h u n x y z : Nat} (check : tally (orbit b) h u n = (true,x,y,z)) :
    let run := fun fuel m : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat)
      (m, 0, 0) (fun _ s => f s) fuel
    let w := fun i : Nat => run 500 (b + 32*i)
    tally w h u n = (true,x,y,z) := by
  have aux (k : Nat) :
      (fun i : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat)
        (b + 32*i, 0, 0) (fun _ s => f s) k) = (fun i => slow k (b + 32*i,0,0)) := by
    subst f
    rfl
  exact (congrArg (fun w => tally w h u n) (aux 500)).trans check

set_option maxHeartbeats 100000000 in
theorem block0 : batch 131101 119 34 0 128 = (true, 76, 58, 58) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block1 : batch 131101 119 34 128 128 = (true, 71, 49, 49) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block2 : batch 131101 119 34 256 128 = (true, 67, 55, 55) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block3 : batch 131101 119 34 384 128 = (true, 55, 54, 54) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block4 : batch 131101 119 34 512 128 = (true, 67, 50, 50) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block5 : batch 131101 119 34 640 128 = (true, 63, 51, 51) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block6 : batch 131101 119 34 768 128 = (true, 58, 47, 47) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block7 : batch 131101 119 34 896 128 = (true, 60, 59, 59) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block8 : batch 131101 119 34 1024 128 = (true, 55, 53, 53) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block9 : batch 131101 119 34 1152 128 = (true, 70, 60, 60) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block10 : batch 131101 119 34 1280 128 = (true, 52, 50, 50) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block11 : batch 131101 119 34 1408 128 = (true, 57, 50, 50) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block12 : batch 131101 119 34 1536 128 = (true, 67, 53, 53) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block13 : batch 131101 119 34 1664 128 = (true, 51, 35, 35) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block14 : batch 131101 119 34 1792 128 = (true, 71, 67, 67) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block15 : batch 131101 119 34 1920 128 = (true, 53, 52, 52) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block16 : batch 131101 119 34 2048 128 = (true, 77, 69, 69) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block17 : batch 131101 119 34 2176 128 = (true, 78, 53, 53) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block18 : batch 131101 119 34 2304 128 = (true, 58, 42, 42) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block19 : batch 131101 119 34 2432 128 = (true, 68, 49, 49) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block20 : batch 131101 119 34 2560 128 = (true, 56, 53, 53) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block21 : batch 131101 119 34 2688 128 = (true, 44, 42, 42) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block22 : batch 131101 119 34 2816 128 = (true, 68, 56, 56) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block23 : batch 131101 119 34 2944 128 = (true, 76, 59, 59) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block24 : batch 131101 119 34 3072 128 = (true, 52, 50, 50) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block25 : batch 131101 119 34 3200 128 = (true, 58, 57, 57) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block26 : batch 131101 119 34 3328 128 = (true, 74, 51, 51) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block27 : batch 131101 119 34 3456 128 = (true, 56, 47, 47) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block28 : batch 131101 119 34 3584 128 = (true, 46, 29, 29) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block29 : batch 131101 119 34 3712 128 = (true, 64, 60, 60) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block30 : batch 131101 119 34 3840 128 = (true, 67, 66, 66) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem block31 : batch 131101 119 34 3968 128 = (true, 52, 50, 50) := by
  decide +kernel

theorem totals : tally (orbit 131101) 119 34 4096 = (true,1987,1676,1676) := by
  have acc0 : tally (orbit 131101) 119 34 0 = (true,0,0,0) := rfl
  have acc1 := advance acc0 block0
  have acc2 := advance acc1 block1
  have acc3 := advance acc2 block2
  have acc4 := advance acc3 block3
  have acc5 := advance acc4 block4
  have acc6 := advance acc5 block5
  have acc7 := advance acc6 block6
  have acc8 := advance acc7 block7
  have acc9 := advance acc8 block8
  have acc10 := advance acc9 block9
  have acc11 := advance acc10 block10
  have acc12 := advance acc11 block11
  have acc13 := advance acc12 block12
  have acc14 := advance acc13 block13
  have acc15 := advance acc14 block14
  have acc16 := advance acc15 block15
  have acc17 := advance acc16 block16
  have acc18 := advance acc17 block17
  have acc19 := advance acc18 block18
  have acc20 := advance acc19 block19
  have acc21 := advance acc20 block20
  have acc22 := advance acc21 block21
  have acc23 := advance acc22 block22
  have acc24 := advance acc23 block23
  have acc25 := advance acc24 block24
  have acc26 := advance acc25 block25
  have acc27 := advance acc26 block26
  have acc28 := advance acc27 block27
  have acc29 := advance acc28 block28
  have acc30 := advance acc29 block29
  have acc31 := advance acc30 block30
  have acc32 := advance acc31 block31
  exact acc32

end TwoClocks0126

theorem Conjectures.Collatz.TwoClocks0126Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (131101+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 119); let u := fun i : Nat => decide ((w i).2.2 ≤ 34); let xs := List.range 4096; (∀ i : Nat, i < 4096 → (w i).1 = 1) ∧ (xs.filter h).length = 1987 ∧ (xs.filter u).length = 1676 ∧ (xs.filter (fun i => h i && u i)).length = 1676) := by
  intro step run w h u xs
  have checked := TwoClocks0126.bridge step rfl TwoClocks0126.totals
  exact TwoClocks0126.conclude w checked
