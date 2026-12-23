namespace BurstPairs0044

def halfStep (x : Nat) : Nat := if x % 2 = 0 then x / 2 else x

def strip2 : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => if Nat.beq (x % 2) 0 then strip2 k (x / 2) else x

private theorem iter_step (f : Nat → Nat) (k x : Nat) :
    Nat.rec (motive := fun _ => Nat) x (fun _ y => f y) (k + 1) =
    Nat.rec (motive := fun _ => Nat) (f x) (fun _ y => f y) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (Nat.rec (motive := fun _ => Nat) x (fun _ y => f y) (k + 1)) =
           f (Nat.rec (motive := fun _ => Nat) (f x) (fun _ y => f y) k)
    rw [ih]

private theorem iter_odd (f : Nat → Nat) (hf : ∀ y, f y = halfStep y) (k x : Nat) (h : x % 2 ≠ 0) :
    Nat.rec (motive := fun _ => Nat) x (fun _ y => f y) k = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (Nat.rec (motive := fun _ => Nat) x (fun _ y => f y) k) = x
    rw [ih, hf]; unfold halfStep; simp [h]

private theorem iter_eq_strip2 (f : Nat → Nat) (hf : ∀ y, f y = halfStep y) (k x : Nat) :
    Nat.rec (motive := fun _ => Nat) x (fun _ y => f y) k = strip2 k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iter_step]; unfold strip2
    by_cases h : x % 2 = 0
    · have hb : Nat.beq (x % 2) 0 = true := by simp [h]
      have hfx : f x = x / 2 := by rw [hf]; unfold halfStep; simp [h]
      simp only [hb, ↓reduceIte, hfx]; exact ih (x / 2)
    · have hb : Nat.beq (x % 2) 0 = false := by
        cases hc : Nat.beq (x % 2) 0
        · rfl
        · exact False.elim (h (Nat.eq_of_beq_eq_true hc))
      have hfx : f x = x := by rw [hf]; unfold halfStep; simp [h]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hfx]
      exact iter_odd f hf k x h

def sFast (n : Nat) : Nat := strip2 24 (3 * n + 1)

def aggOne (n : Nat) : Bool × Nat × Nat × Nat × Nat :=
  let s := sFast n
  let ok := Nat.beq (s % 2) 1
  let bn := n % 4 == 1
  let bs := s % 4 == 1
  (ok, if bn && bs then 1 else 0, if bn && !bs then 1 else 0, if !bn && bs then 1 else 0, if !bn && !bs then 1 else 0)

def mergeAgg : Bool × Nat × Nat × Nat × Nat → Bool × Nat × Nat × Nat × Nat → Bool × Nat × Nat × Nat × Nat
  | (ok1, a1, b1, c1, d1), (ok2, a2, b2, c2, d2) => (ok1 && ok2, a1 + a2, b1 + b2, c1 + c2, d1 + d2)

def aggTree : Nat → Nat → Bool × Nat × Nat × Nat × Nat
  | 0, start => aggOne start
  | d + 1, start => mergeAgg (aggTree d start) (aggTree d (start + 2 * 2 ^ d))

def aggList (l : List Nat) : Bool × Nat × Nat × Nat × Nat :=
  (l.all (fun n => Nat.beq (sFast n % 2) 1),
   (l.filter (fun n => (n % 4 == 1) && (sFast n % 4 == 1))).length,
   (l.filter (fun n => (n % 4 == 1) && !(sFast n % 4 == 1))).length,
   (l.filter (fun n => !(n % 4 == 1) && (sFast n % 4 == 1))).length,
   (l.filter (fun n => !(n % 4 == 1) && !(sFast n % 4 == 1))).length)

private theorem aggList_append (l1 l2 : List Nat) :
    aggList (l1 ++ l2) = mergeAgg (aggList l1) (aggList l2) := by
  simp [aggList, mergeAgg, List.all_append, List.filter_append, List.length_append]

private theorem range_map_split (start m : Nat) :
    ((List.range (m + m)).map (fun i => start + 2 * i)) =
    ((List.range m).map (fun i => start + 2 * i)) ++ ((List.range m).map (fun i => (start + 2 * m) + 2 * i)) := by
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  omega

private theorem aggTree_eq_aggList (d start : Nat) :
    aggTree d start = aggList ((List.range (2 ^ d)).map (fun i => start + 2 * i)) := by
  induction d generalizing start with
  | zero =>
    simp only [aggTree, Nat.pow_zero, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, Nat.add_zero]
    unfold aggOne aggList
    cases h1 : (start % 4 == 1) <;> cases h2 : (sFast start % 4 == 1) <;>
      simp [h1, h2]
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
    rw [hpow, range_map_split, aggList_append, ← ih start, ← ih (start + 2 * 2 ^ d)]
    rfl

set_option maxHeartbeats 2000000 in
private theorem agg_0 : aggTree 9 360449 = (true, 129, 127, 128, 128) := rfl
set_option maxHeartbeats 2000000 in
private theorem agg_1 : aggTree 9 361473 = (true, 128, 128, 128, 128) := rfl
set_option maxHeartbeats 2000000 in
private theorem agg_2 : aggTree 9 362497 = (true, 128, 128, 128, 128) := rfl
set_option maxHeartbeats 2000000 in
private theorem agg_3 : aggTree 9 363521 = (true, 128, 128, 128, 128) := rfl
set_option maxHeartbeats 2000000 in
private theorem agg_4 : aggTree 9 364545 = (true, 129, 127, 128, 128) := rfl
set_option maxHeartbeats 2000000 in
private theorem agg_5 : aggTree 9 365569 = (true, 127, 129, 128, 128) := rfl
set_option maxHeartbeats 2000000 in
private theorem agg_6 : aggTree 9 366593 = (true, 128, 128, 128, 128) := rfl
set_option maxHeartbeats 2000000 in
private theorem agg_7 : aggTree 9 367617 = (true, 127, 129, 128, 128) := rfl

private theorem agg_total :
    aggList ((List.range 4096).map (fun i => 360449 + 2 * i)) = (true, 1024, 1024, 1024, 1024) := by
  have h1 : aggTree 12 360449 = aggList ((List.range 4096).map (fun i => 360449 + 2 * i)) := aggTree_eq_aggList 12 360449
  rw [← h1]
  change mergeAgg (mergeAgg (mergeAgg (aggTree 9 360449) (aggTree 9 361473))
                            (mergeAgg (aggTree 9 362497) (aggTree 9 363521)))
                  (mergeAgg (mergeAgg (aggTree 9 364545) (aggTree 9 365569))
                            (mergeAgg (aggTree 9 366593) (aggTree 9 367617))) = _
  rw [agg_0, agg_1, agg_2, agg_3, agg_4, agg_5, agg_6, agg_7]
  rfl

private theorem extract_of_aggList (l : List Nat) (S : Nat → Nat) (hS : ∀ n, S n = sFast n)
    (a b c d : Nat) (h : aggList l = (true, a, b, c, d)) :
    (∀ n, n ∈ l → S n % 2 = 1) ∧
    (l.filter (fun n => ((n % 4 == 1) == true) && ((S n % 4 == 1) == true))).length = a ∧
    (l.filter (fun n => ((n % 4 == 1) == true) && ((S n % 4 == 1) == false))).length = b ∧
    (l.filter (fun n => ((n % 4 == 1) == false) && ((S n % 4 == 1) == true))).length = c ∧
    (l.filter (fun n => ((n % 4 == 1) == false) && ((S n % 4 == 1) == false))).length = d := by
  unfold aggList at h
  injection h with hok hrest
  injection hrest with htt hrest2
  injection hrest2 with htf hrest3
  injection hrest3 with hft hff
  have hp1 : (fun n => ((n % 4 == 1) == true) && ((S n % 4 == 1) == true)) = (fun n => (n % 4 == 1) && (sFast n % 4 == 1)) := by
    funext n; simp [hS]
  have hp2 : (fun n => ((n % 4 == 1) == true) && ((S n % 4 == 1) == false)) = (fun n => (n % 4 == 1) && !(sFast n % 4 == 1)) := by
    funext n; simp [hS]
  have hp3 : (fun n => ((n % 4 == 1) == false) && ((S n % 4 == 1) == true)) = (fun n => !(n % 4 == 1) && (sFast n % 4 == 1)) := by
    funext n; simp [hS]
  have hp4 : (fun n => ((n % 4 == 1) == false) && ((S n % 4 == 1) == false)) = (fun n => !(n % 4 == 1) && !(sFast n % 4 == 1)) := by
    funext n; simp [hS]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [hS]
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp hok n hn)
  · rw [hp1]; exact htt
  · rw [hp2]; exact htf
  · rw [hp3]; exact hft
  · rw [hp4]; exact hff

end BurstPairs0044

theorem Conjectures.Collatz.BurstPairs0044Certificate : (by
  exact let S := fun n : Nat => Nat.rec (3*n+1) (fun _ x => if x % 2=0 then x/2 else x) 24; let xs := (List.range 4096).map (fun i => 360449+2*i); let B := fun n : Nat => n % 4 == 1; let c := fun a b : Bool => (xs.filter (fun n => (B n == a) && (B (S n) == b))).length; (∀ n : Nat, n ∈ xs → S n % 2 = 1) ∧ c true true = 1024 ∧ c true false = 1024 ∧ c false true = 1024 ∧ c false false = 1024) := by
  intro S xs B c
  have hS : ∀ n, S n = BurstPairs0044.sFast n := fun n =>
    BurstPairs0044.iter_eq_strip2 (fun x => if x % 2 = 0 then x / 2 else x) (fun _ => rfl) 24 (3 * n + 1)
  exact BurstPairs0044.extract_of_aggList xs S hS 1024 1024 1024 1024 BurstPairs0044.agg_total
