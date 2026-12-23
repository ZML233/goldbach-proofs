import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Two-clock statistics in the sense of Banthia.
-- Step convention as in SatoriYoukai, FFDefs.lean, recordCounts.
-- Independent proof for these 4096 indices.
namespace Double131083

def step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

def iter (f : Nat) (s : Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat × Nat × Nat) s (fun _ t => step t) f

theorem front (f : Nat) (s : Nat × Nat × Nat) : iter (f+1) s = iter f (step s) := by
  induction f with
  | zero => rfl
  | succ f ih => exact congrArg step ih

theorem fixed (f e u : Nat) : iter f (1,e,u) = (1,e,u) := by
  induction f with
  | zero => rfl
  | succ f ih => rw [front]; exact ih

def go (f : Nat) : Nat → Nat → Nat → Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat × Nat × Nat)
    (fun n e u => (n,e,u))
    (fun _ g n e u =>
      bif Nat.beq n 1 then (n,e,u)
      else bif Nat.beq (Nat.mod n 2) 0 then g (Nat.div n 2) (Nat.add e 1) u
      else g (Nat.div (Nat.add (Nat.mul 3 n) 1) 2) (Nat.add e 1) (Nat.add u 1)) f

theorem fast (f n e u : Nat) : go f n e u = iter f (n,e,u) := by
  induction f generalizing n e u with
  | zero => rfl
  | succ f ih =>
    change (bif n == 1 then (n,e,u) else bif n % 2 == 0 then go f (n/2) (e+1) u
      else go f ((3*n+1)/2) (e+1) (u+1)) = _
    by_cases hn : n = 1
    · subst n
      rw [fixed]
      rfl
    · rw [front]
      have f1 : (n == 1) = false := by simpa only [beq_eq_false_iff_ne] using hn
      by_cases he : n % 2 = 0
      · have f2 : (n % 2 == 0) = true := by simp [he]
        rw [f1, f2]
        simp only [step, hn, he, ↓reduceIte]
        exact ih _ _ _
      · have f2 : (n % 2 == 0) = false := by simpa only [beq_eq_false_iff_ne] using he
        rw [f1, f2]
        simp only [step, hn, he, ↓reduceIte]
        exact ih _ _ _


def shifted (e u : Nat) (s : Nat × Nat × Nat) := (s.1,e+s.2.1,u+s.2.2)

theorem shift_step (e u : Nat) (s : Nat × Nat × Nat) :
    step (shifted e u s) = shifted e u (step s) := by
  rcases s with ⟨n,a,b⟩
  by_cases h : n = 1
  · simp [step, shifted, h]
  by_cases g : n % 2 = 0 <;> simp [step, shifted, h, g, Nat.add_assoc]

theorem shift_iter (f e u : Nat) (s : Nat × Nat × Nat) :
    iter f (shifted e u s) = shifted e u (iter f s) := by
  induction f with
  | zero => rfl
  | succ f ih =>
    change step (iter f (shifted e u s)) = shifted e u (step (iter f s))
    rw [ih,shift_step]

theorem stay (f k : Nat) (s : Nat × Nat × Nat) (h : (iter f s).1 = 1) :
    iter (f+k) s = iter f s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step (iter (f+k) s) = iter f s
    rw [ih]
    simp [step,h]

theorem little : ∀ j : Fin 24,
    let t := go 20 (j.val+1) 0 0
    t.1 = 1 ∧ 3*2^t.2.1*25^t.2.2 ≤ 4*(j.val+1)*76^t.2.2 := by
  decide +kernel

theorem end_small (f n e u a : Nat) (hn : 0 < n) (hs : n < 25)
    (h : 2^e * n * 25^u ≤ a * 76^u) (ht : (iter f (n,e,u)).1 = 1) :
    3*2^(iter f (n,e,u)).2.1*25^(iter f (n,e,u)).2.2 ≤ 4*a*76^(iter f (n,e,u)).2.2 := by
  have L := little ⟨n-1,by omega⟩
  dsimp only at L
  rw [show n-1+1=n by omega,fast] at L
  obtain ⟨g,G⟩ : ∃ g, (iter g (n,0,0)).1 = 1 ∧
      3*2^(iter g (n,0,0)).2.1*25^(iter g (n,0,0)).2.2 ≤ 4*n*76^(iter g (n,0,0)).2.2 := ⟨20,L⟩
  clear L
  have sh : iter f (n,e,u) = shifted e u (iter f (n,0,0)) := shift_iter f e u (n,0,0)
  rw [sh] at ht ⊢
  change (iter f (n,0,0)).1 = 1 at ht
  have st : iter f (n,0,0) = iter g (n,0,0) := by
    rw [← stay f g _ ht, Nat.add_comm f g, stay g f _ G.1]
  rw [st]
  let t := iter g (n,0,0)
  change 3*2^(e+t.2.1)*25^(u+t.2.2) ≤ 4*a*76^(u+t.2.2)
  rw [pow_add,pow_add,pow_add]
  calc
    _ = (2^e*25^u)*(3*2^t.2.1*25^t.2.2) := by ring
    _ ≤ (2^e*25^u)*(4*n*76^t.2.2) := Nat.mul_le_mul_left _ G.2
    _ = (2^e*n*25^u)*(4*76^t.2.2) := by ring
    _ ≤ (a*76^u)*(4*76^t.2.2) := Nat.mul_le_mul_right _ h
    _ = _ := by ring

theorem end_any (f n e u a : Nat) (hn : 0 < n)
    (h : 2^e * n * 25^u ≤ a * 76^u) (ht : (iter f (n,e,u)).1 = 1) :
    3*2^(iter f (n,e,u)).2.1*25^(iter f (n,e,u)).2.2 ≤ 4*a*76^(iter f (n,e,u)).2.2 := by
  induction f generalizing n e u with
  | zero =>
    change n = 1 at ht
    exact end_small 0 n e u a hn (by omega) h ht
  | succ f ih =>
    by_cases hs : n < 25
    · exact end_small (f+1) n e u a hn hs h ht
    have ho : n ≠ 1 := by omega
    rw [front] at ht ⊢
    by_cases he : n % 2 = 0
    · simp only [step,ho,he,↓reduceIte] at ht ⊢
      refine ih _ _ _ (by omega) ?_ ht
      rw [pow_succ (2 : Nat) e, Nat.mul_assoc (2^e) 2, show 2*(n/2)=n by omega]
      exact h
    · simp only [step,ho,he,↓reduceIte] at ht ⊢
      refine ih _ _ _ (by omega) ?_ ht
      rw [pow_succ (2 : Nat) e,pow_succ (25 : Nat) u,pow_succ (76 : Nat) u]
      calc
        _ = (2^e*25^u)*(2*((3*n+1)/2)*25) := by ring
        _ ≤ (2^e*25^u)*(n*76) := Nat.mul_le_mul_left _ (by omega)
        _ = (2^e*n*25^u)*76 := by ring
        _ ≤ (a*76^u)*76 := Nat.mul_le_mul_right _ h
        _ = _ := by ring

-- Reverse bound uses the actual terminal state. No stopping assumption is
-- needed until substituting a terminal state of one.
theorem lower (a f n e u : Nat) (h : 3^u * a ≤ 2^e * n) :
    3^(iter f (n,e,u)).2.2 * a ≤ 2^(iter f (n,e,u)).2.1 * (iter f (n,e,u)).1 := by
  induction f generalizing n e u with
  | zero => exact h
  | succ f ih =>
    rw [front]
    by_cases ho : n = 1
    · subst n
      exact ih _ _ _ h
    by_cases he : n % 2 = 0
    · simp only [step, ho, he, ↓reduceIte]
      apply ih
      rw [pow_succ (2 : Nat) e, Nat.mul_assoc, show 2 * (n/2) = n by omega]
      exact h
    · simp only [step, ho, he, ↓reduceIte]
      apply ih
      rw [pow_succ (2 : Nat) e, Nat.mul_assoc, pow_succ (3 : Nat) u]
      calc
        _ = 3 * (3^u*a) := by ring
        _ ≤ 3 * (2^e*n) := Nat.mul_le_mul_left _ h
        _ = 2^e * (3*n) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem reverse_clock (f n : Nat) (stop : (go f n 0 0).1 = 1)
    (h : (go f n 0 0).2.1 + (go f n 0 0).2.2 ≤ 119) :
    6^(go f n 0 0).2.2 * n ≤ 2^119 := by
  rw [fast] at stop h ⊢
  have q := lower n f n 0 0 (by simp)
  rw [stop, Nat.mul_one] at q
  let e := (iter f (n,0,0)).2.1
  let u := (iter f (n,0,0)).2.2
  calc
    6^u * n = (3^u * n) * 2^u := by rw [show (6:Nat) = 3*2 by decide, mul_pow]; ring
    _ ≤ 2^e * 2^u := Nat.mul_le_mul_right _ q
    _ = 2^(e+u) := (pow_add ..).symm
    _ ≤ 2^119 := Nat.pow_le_pow_right (by decide) h


theorem sharp_cut (n e u : Nat) (hi : n < 262144) (hu : u ≤ 39)
    (h : 3*2^e*25^u ≤ 4*n*76^u) : e+u ≤ 119 := by
  by_contra ho
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hu
  have q : 3*2^81*25^39 ≤ 4*262143*76^39 := by
    rw [hk,pow_add,pow_add]
    calc
      _ ≤ 3*2^e*(25^u*25^k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = (3*2^e*25^u)*25^k := by ring
      _ ≤ (4*n*76^u)*76^k := Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)
      _ = 4*n*(76^u*76^k) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact (by decide : ¬ (3*2^81*25^39 ≤ 4*262143*76^39 : Prop)) q

theorem cutoff (f n : Nat) (lo : 131072 ≤ n) (hi : n < 262144)
    (stop : (go f n 0 0).1 = 1) :
    ((go f n 0 0).2.1 + (go f n 0 0).2.2 ≤ 119 ↔ (go f n 0 0).2.2 ≤ 39) := by
  constructor
  · intro h
    have z := reverse_clock f n stop h
    by_contra hn
    have k : 6^40 * 131072 ≤ 2^119 :=
      le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (show 40 ≤ (go f n 0 0).2.2 by omega)) lo) z
    exact (by decide : ¬ (6^40 * 131072 ≤ 2^119 : Prop)) k
  · intro u
    rw [fast] at u stop ⊢
    exact sharp_cut n _ _ hi u (end_any f n 0 0 n (by omega) (by simp) stop)

-- The first five parities depend only on the residue modulo 32.
theorem stride (i : Nat) : go 500 (131083+32*i) 0 0 = go 495 (110602+27*i) 5 3 := by
  rw [fast, fast]
  have s0 : step (131083+32*i,0,0) = (196625+48*i,1,1) := by
    have h1 : 131083+32*i ≠ 1 := by omega
    have h2 : (131083+32*i) % 2 ≠ 0 := by omega
    simp [step, h1, h2]; omega
  have s1 : step (196625+48*i,1,1) = (294938+72*i,2,2) := by
    have h1 : 196625+48*i ≠ 1 := by omega
    have h2 : (196625+48*i) % 2 ≠ 0 := by omega
    simp [step, h1, h2]; omega
  have s2 : step (294938+72*i,2,2) = (147469+36*i,3,2) := by
    have h1 : 294938+72*i ≠ 1 := by omega
    have h2 : (294938+72*i) % 2 = 0 := by omega
    simp [step, h1, h2]; omega
  have s3 : step (147469+36*i,3,2) = (221204+54*i,4,3) := by
    have h1 : 147469+36*i ≠ 1 := by omega
    have h2 : (147469+36*i) % 2 ≠ 0 := by omega
    simp [step, h1, h2]; omega
  have s4 : step (221204+54*i,4,3) = (110602+27*i,5,3) := by
    have h1 : 221204+54*i ≠ 1 := by omega
    have h2 : (221204+54*i) % 2 = 0 := by omega
    simp [step, h1, h2]; omega
  rw [front, s0, front, s1, front, s2, front, s3, front, s4]

-- Three digits in base 4097 suffice for any list of length at most 4096.
-- The leading digit counts failures to reach one.
def digit (H M : Nat) : Nat × Nat × Nat → Nat
  | (n,_,u) => (if n = 1 then 0 else 16785409) +
               (if u ≤ H then 1 else 0) + (if u ≤ M then 4097 else 0)

def total (H M : Nat) (w : Nat → Nat × Nat × Nat) : List Nat → Nat
  | [] => 0
  | i :: tail => digit H M (w i) + total H M w tail

theorem encode_counts (H M : Nat) (w : Nat → Nat × Nat × Nat) (xs : List Nat) :
    total H M w xs =
      16785409 * (xs.filter (fun i => decide ((w i).1 ≠ 1))).length +
      (xs.filter (fun i => decide ((w i).2.2 ≤ H))).length +
      4097 * (xs.filter (fun i => decide ((w i).2.2 ≤ M))).length := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    rw [total, ih]
    obtain ⟨n,e,u,he⟩ : ∃ n e u, w i = (n,e,u) := ⟨_,_,_,rfl⟩
    simp only [List.filter_cons, he, digit, decide_eq_true_eq, ne_eq]
    by_cases a : n = 1 <;> by_cases b : u ≤ H <;> by_cases c : u ≤ M <;>
      simp only [a,b,c, not_true, not_false_eq_true, ite_true, ite_false, List.length_cons] <;> omega

theorem decode_counts (H M : Nat) (w : Nat → Nat × Nat × Nat) (xs : List Nat)
    (A B : Nat) (len : xs.length ≤ 4096) (ha : A ≤ 4096) (hb : B ≤ 4096)
    (cert : total H M w xs = A + 4097 * B) :
    (∀ i ∈ xs, (w i).1 = 1) ∧
    (xs.filter (fun i => decide ((w i).2.2 ≤ H))).length = A ∧
    (xs.filter (fun i => decide ((w i).2.2 ≤ M))).length = B := by
  rw [encode_counts] at cert
  have u := List.length_filter_le (fun i => decide ((w i).2.2 ≤ H)) xs
  have v := List.length_filter_le (fun i => decide ((w i).2.2 ≤ M)) xs
  have z : (xs.filter (fun i => decide ((w i).1 ≠ 1))).length = 0 := by omega
  refine ⟨?_, by omega, by omega⟩
  intro i hi
  by_contra hn
  have a : i ∈ xs.filter (fun i => decide ((w i).1 ≠ 1)) :=
    List.mem_filter.mpr ⟨hi, decide_eq_true hn⟩
  rw [List.eq_nil_of_length_eq_zero z] at a
  exact List.not_mem_nil a


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem check (run : Nat → Nat → Nat × Nat × Nat)
    (eq : run = fun f n => go f n 0 0) :
    let w := fun i : Nat => run 500 (131083+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 119); let u := fun i : Nat => decide ((w i).2.2 ≤ 34); let xs := List.range 4096; (∀ i : Nat, i < 4096 → (w i).1 = 1) ∧ (xs.filter h).length = 1917 ∧ (xs.filter u).length = 1602 ∧ (xs.filter (fun i => h i && u i)).length = 1602 := by
  subst run
  intro w h u xs
  have ans := decode_counts 39 34 w xs 1917 1602
    (by simp [xs]) (by decide) (by decide) (by
      unfold xs w
      simp only [stride]
      decide +kernel)
  have cut : ∀ i ∈ xs, (w i).2.1 + (w i).2.2 ≤ 119 ↔ (w i).2.2 ≤ 39 := by
    intro i hi
    have ir : i < 4096 := List.mem_range.mp hi
    exact cutoff 500 (131083+32*i) (by omega) (by omega) (ans.1 i hi)
  have one : xs.filter h = xs.filter (fun i => decide ((w i).2.2 ≤ 39)) := by
    apply List.filter_congr
    intro i hi
    simp only [h, cut i hi]
  have both : xs.filter (fun i => h i && u i) = xs.filter u := by
    apply List.filter_congr
    intro i hi
    by_cases a : (w i).2.2 ≤ 34
    · have g := (cut i hi).mpr (by omega)
      simp only [h, u, decide_eq_true g, decide_eq_true a, Bool.and_self]
    · simp only [u, decide_eq_false a, Bool.and_false]
  rw [one,both]
  exact ⟨fun i hi => ans.1 i (List.mem_range.mpr hi),ans.2.1,ans.2.2,ans.2.2⟩
end Double131083

theorem Conjectures.Collatz.TwoClocks0117Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (131083+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 119); let u := fun i : Nat => decide ((w i).2.2 ≤ 34); let xs := List.range 4096; (∀ i : Nat, i < 4096 → (w i).1 = 1) ∧ (xs.filter h).length = 1917 ∧ (xs.filter u).length = 1602 ∧ (xs.filter (fun i => h i && u i)).length = 1602) := by
  intro a run
  have eq (f n : Nat) : Nat.rec (motive := fun _ => Nat × Nat × Nat) (n,0,0)
      (fun _ s => a s) f = Double131083.go f n 0 0 := (Double131083.fast f n 0 0).symm
  exact Double131083.check run (funext fun f => funext (eq f))
