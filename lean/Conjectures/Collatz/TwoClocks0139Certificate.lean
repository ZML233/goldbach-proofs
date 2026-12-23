import Mathlib.Data.List.Range

-- Adapted from community TwoClocks0111Certificate.lean, Apache-2.0, SHA256 76705b3e333066042bec9f2d78aab66c1671755c80b45bef2d660918f03db0d6
-- L-collatz-two-clocks-0139-certificate
-- Two clocks as in Banthia, collatz-density-local, Challenge.lean.
-- https://github.com/anotb/collatz-density-local/blob/13d5a77337e26bec24e11c0b70c441deddf3a15c/Challenge.lean#L22-L43
namespace TwoClocks0139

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
theorem block0 : batch 262167 126 36 0 128 = (true,68,52,52) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block1 : batch 262167 126 36 128 128 = (true,85,52,52) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block2 : batch 262167 126 36 256 128 = (true,66,54,54) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block3 : batch 262167 126 36 384 128 = (true,49,38,38) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block4 : batch 262167 126 36 512 128 = (true,61,46,46) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block5 : batch 262167 126 36 640 128 = (true,72,68,68) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block6 : batch 262167 126 36 768 128 = (true,55,55,55) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block7 : batch 262167 126 36 896 128 = (true,31,29,29) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block8 : batch 262167 126 36 1024 128 = (true,68,55,55) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block9 : batch 262167 126 36 1152 128 = (true,69,49,49) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block10 : batch 262167 126 36 1280 128 = (true,66,65,65) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block11 : batch 262167 126 36 1408 128 = (true,53,50,50) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block12 : batch 262167 126 36 1536 128 = (true,53,52,52) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block13 : batch 262167 126 36 1664 128 = (true,58,54,54) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block14 : batch 262167 126 36 1792 128 = (true,76,61,61) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block15 : batch 262167 126 36 1920 128 = (true,55,45,45) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block16 : batch 262167 126 36 2048 128 = (true,54,31,31) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block17 : batch 262167 126 36 2176 128 = (true,58,47,47) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block18 : batch 262167 126 36 2304 128 = (true,62,57,57) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block19 : batch 262167 126 36 2432 128 = (true,70,70,70) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block20 : batch 262167 126 36 2560 128 = (true,50,44,44) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block21 : batch 262167 126 36 2688 128 = (true,48,41,41) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block22 : batch 262167 126 36 2816 128 = (true,68,52,52) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block23 : batch 262167 126 36 2944 128 = (true,74,49,49) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block24 : batch 262167 126 36 3072 128 = (true,70,47,47) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block25 : batch 262167 126 36 3200 128 = (true,58,45,45) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block26 : batch 262167 126 36 3328 128 = (true,50,29,29) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block27 : batch 262167 126 36 3456 128 = (true,56,49,49) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block28 : batch 262167 126 36 3584 128 = (true,57,51,51) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block29 : batch 262167 126 36 3712 128 = (true,54,50,50) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block30 : batch 262167 126 36 3840 128 = (true,49,46,46) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block31 : batch 262167 126 36 3968 128 = (true,41,41,41) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block32 : batch 262167 126 36 4096 128 = (true,66,55,55) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block33 : batch 262167 126 36 4224 128 = (true,65,48,48) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block34 : batch 262167 126 36 4352 128 = (true,59,51,51) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block35 : batch 262167 126 36 4480 128 = (true,68,62,62) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block36 : batch 262167 126 36 4608 128 = (true,50,49,49) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block37 : batch 262167 126 36 4736 128 = (true,52,52,52) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block38 : batch 262167 126 36 4864 128 = (true,66,64,64) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block39 : batch 262167 126 36 4992 128 = (true,60,51,51) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block40 : batch 262167 126 36 5120 128 = (true,74,56,56) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block41 : batch 262167 126 36 5248 128 = (true,60,52,52) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block42 : batch 262167 126 36 5376 128 = (true,58,51,51) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block43 : batch 262167 126 36 5504 128 = (true,58,29,29) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block44 : batch 262167 126 36 5632 128 = (true,60,46,46) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block45 : batch 262167 126 36 5760 128 = (true,69,60,60) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block46 : batch 262167 126 36 5888 128 = (true,61,60,60) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block47 : batch 262167 126 36 6016 128 = (true,66,66,66) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block48 : batch 262167 126 36 6144 128 = (true,53,51,51) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block49 : batch 262167 126 36 6272 128 = (true,48,44,44) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block50 : batch 262167 126 36 6400 128 = (true,46,39,39) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block51 : batch 262167 126 36 6528 128 = (true,71,49,49) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block52 : batch 262167 126 36 6656 128 = (true,68,47,47) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block53 : batch 262167 126 36 6784 128 = (true,75,49,49) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block54 : batch 262167 126 36 6912 128 = (true,60,57,57) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block55 : batch 262167 126 36 7040 128 = (true,50,39,39) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block56 : batch 262167 126 36 7168 128 = (true,46,32,32) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block57 : batch 262167 126 36 7296 128 = (true,67,48,48) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block58 : batch 262167 126 36 7424 128 = (true,57,56,56) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block59 : batch 262167 126 36 7552 128 = (true,65,55,55) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block60 : batch 262167 126 36 7680 128 = (true,49,44,44) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block61 : batch 262167 126 36 7808 128 = (true,58,58,58) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block62 : batch 262167 126 36 7936 128 = (true,45,43,43) := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem block63 : batch 262167 126 36 8064 128 = (true,42,41,41) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem totals : tally (orbit 262167) 126 36 8192 = (true,3796,3178,3178) := by
  have acc0 : tally (orbit 262167) 126 36 0 = (true,0,0,0) := rfl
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
  have acc33 := advance acc32 block32
  have acc34 := advance acc33 block33
  have acc35 := advance acc34 block34
  have acc36 := advance acc35 block35
  have acc37 := advance acc36 block36
  have acc38 := advance acc37 block37
  have acc39 := advance acc38 block38
  have acc40 := advance acc39 block39
  have acc41 := advance acc40 block40
  have acc42 := advance acc41 block41
  have acc43 := advance acc42 block42
  have acc44 := advance acc43 block43
  have acc45 := advance acc44 block44
  have acc46 := advance acc45 block45
  have acc47 := advance acc46 block46
  have acc48 := advance acc47 block47
  have acc49 := advance acc48 block48
  have acc50 := advance acc49 block49
  have acc51 := advance acc50 block50
  have acc52 := advance acc51 block51
  have acc53 := advance acc52 block52
  have acc54 := advance acc53 block53
  have acc55 := advance acc54 block54
  have acc56 := advance acc55 block55
  have acc57 := advance acc56 block56
  have acc58 := advance acc57 block57
  have acc59 := advance acc58 block58
  have acc60 := advance acc59 block59
  have acc61 := advance acc60 block60
  have acc62 := advance acc61 block61
  have acc63 := advance acc62 block62
  have acc64 := advance acc63 block63
  exact acc64
end TwoClocks0139



theorem Conjectures.Collatz.TwoClocks0139Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (262167+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 126); let u := fun i : Nat => decide ((w i).2.2 ≤ 36); let xs := List.range 8192; (∀ i : Nat, i < 8192 → (w i).1 = 1) ∧ (xs.filter h).length = 3796 ∧ (xs.filter u).length = 3178 ∧ (xs.filter (fun i => h i && u i)).length = 3178) := by
  intro step run w h u xs
  have checked := TwoClocks0139.bridge step rfl TwoClocks0139.totals
  exact TwoClocks0139.conclude w checked
