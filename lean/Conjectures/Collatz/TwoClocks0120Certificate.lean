import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Two-clock statistics in the sense of Banthia.
-- Step convention as in SatoriYoukai, FFDefs.lean, recordCounts.
-- Independent proof for these 4096 indices.
namespace Double131089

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


-- The cubic estimate applies directly at odd inputs at least 7.
-- At 3 and 5 the short terminal trajectory is used instead.
theorem odd_cube (n : Nat) (h : 7 ≤ n) :
    (2 * ((3*n+1)/2))^3 ≤ n^3 * 2^5 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 7^3)
  calc
    7^3 * (2 * ((3*n+1)/2))^3 = (7 * (2 * ((3*n+1)/2)))^3 := (mul_pow ..).symm
    _ ≤ (22*n)^3 := Nat.pow_le_pow_left (by omega) _
    _ = 22^3 * n^3 := mul_pow ..
    _ ≤ (7^3 * 2^5) * n^3 := Nat.mul_le_mul_right _ (by decide)
    _ = 7^3 * (n^3 * 2^5) := by ring

theorem last5 (b f e u : Nat) (h : (2^e * 5)^3 < 2^(3*b + 5*u)) :
    3*(iter f (5,e,u)).2.1 ≤ 3*b + 5*(iter f (5,e,u)).2.2 := by
  have small : 3*e + 6 < 3*b + 5*u := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp
    rw [pow_add, Nat.mul_comm 3 e, pow_mul]
    rw [mul_pow] at h
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by decide : 2^6 ≤ 5^3)) h
  cases f
  · change 3*(e+0) ≤ 3*b+5*(u+0); omega
  rename_i f
  rw [front]
  norm_num [step]
  cases f
  · change 3*(e+1) ≤ 3*b+5*(u+1); omega
  rename_i f
  rw [front]
  norm_num [step]
  change 3*(iter f (4,e+2,u+1)).2.1 ≤ 3*b + 5*(iter f (4,e+2,u+1)).2.2
  cases f
  · change 3*(e+2) ≤ 3*b+5*(u+1); omega
  rename_i f
  rw [front]
  norm_num [step]
  change 3*(iter f (2,e+3,u+1)).2.1 ≤ 3*b + 5*(iter f (2,e+3,u+1)).2.2
  cases f
  · change 3*(e+3) ≤ 3*b+5*(u+1); omega
  rename_i f
  rw [front]
  norm_num [step]
  change 3*(iter f (1,e+4,u+1)).2.1 ≤ 3*b + 5*(iter f (1,e+4,u+1)).2.2
  rw [fixed]
  change 3*(e+4) ≤ 3*b + 5*(u+1)
  omega

theorem last3 (b f e u : Nat) (h : (2^e * 3)^3 < 2^(3*b + 5*u)) :
    3*(iter f (3,e,u)).2.1 ≤ 3*b + 5*(iter f (3,e,u)).2.2 := by
  have small : 3*e + 4 < 3*b + 5*u := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp
    rw [pow_add, Nat.mul_comm 3 e, pow_mul]
    rw [mul_pow] at h
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by decide : 2^4 ≤ 3^3)) h
  cases f
  · change 3*(e+0) ≤ 3*b+5*(u+0); omega
  rename_i f
  rw [front]
  norm_num [step]
  cases f
  · change 3*(e+1) ≤ 3*b+5*(u+1); omega
  rename_i f
  rw [front]
  norm_num [step]
  change 3*(iter f (8,e+2,u+2)).2.1 ≤ 3*b + 5*(iter f (8,e+2,u+2)).2.2
  cases f
  · change 3*(e+2) ≤ 3*b+5*(u+2); omega
  rename_i f
  rw [front]
  norm_num [step]
  change 3*(iter f (4,e+3,u+2)).2.1 ≤ 3*b + 5*(iter f (4,e+3,u+2)).2.2
  cases f
  · change 3*(e+3) ≤ 3*b+5*(u+2); omega
  rename_i f
  rw [front]
  norm_num [step]
  change 3*(iter f (2,e+4,u+2)).2.1 ≤ 3*b + 5*(iter f (2,e+4,u+2)).2.2
  cases f
  · change 3*(e+4) ≤ 3*b+5*(u+2); omega
  rename_i f
  rw [front]
  norm_num [step]
  change 3*(iter f (1,e+5,u+2)).2.1 ≤ 3*b + 5*(iter f (1,e+5,u+2)).2.2
  rw [fixed]
  change 3*(e+5) ≤ 3*b + 5*(u+2)
  omega

theorem cube_bound (b f n e u : Nat) (hn : 0 < n)
    (h : (2^e * n)^3 < 2^(3*b + 5*u)) :
    3*(iter f (n,e,u)).2.1 ≤ 3*b + 5*(iter f (n,e,u)).2.2 := by
  induction f generalizing n e u with
  | zero =>
    apply Nat.le_of_lt
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp
    change 2^(3*e) < 2^(3*b + 5*u)
    rw [Nat.mul_comm 3 e, pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hn) _) h
  | succ f ih =>
    by_cases h3 : n = 3
    · subst n; exact last3 b (f+1) e u h
    by_cases h5 : n = 5
    · subst n; exact last5 b (f+1) e u h
    rw [front]
    by_cases ho : n = 1
    · subst n
      exact ih _ _ _ hn h
    by_cases he : n % 2 = 0
    · simp only [step, ho, he, ↓reduceIte]
      apply ih _ _ _ (by omega)
      rw [pow_succ (2 : Nat) e, Nat.mul_assoc, show 2 * (n/2) = n by omega]
      exact h
    · simp only [step, ho, he, ↓reduceIte]
      apply ih _ _ _ (by omega)
      rw [pow_succ (2 : Nat) e, Nat.mul_assoc, mul_pow]
      calc
        _ ≤ (2^e)^3 * (n^3 * 2^5) := Nat.mul_le_mul_left _ (odd_cube n (by omega))
        _ = (2^e*n)^3 * 2^5 := by rw [mul_pow, Nat.mul_assoc]
        _ < 2^(3*b + 5*u) * 2^5 := Nat.mul_lt_mul_of_pos_right h (by decide)
        _ = 2^(3*b + 5*(u+1)) := by rw [← pow_add]; congr 1

theorem ordinary_cube (f n b m : Nat) (hn : 0 < n) (hb : n < 2^b)
    (hu : (go f n 0 0).2.2 ≤ m) :
    3*((go f n 0 0).2.1 + (go f n 0 0).2.2) ≤ 3*b + 8*m := by
  rw [fast] at hu ⊢
  have hh : (2^0*n)^3 < 2^(3*b+5*0) := by
    rw [pow_zero, one_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_comm 3 b, pow_mul]
    exact Nat.pow_lt_pow_left hb (by decide)
  have H := cube_bound b f n 0 0 hn hh
  omega


-- The first five parities depend only on the residue modulo 32.
theorem stride (i : Nat) : go 500 (131089+32*i) 0 0 = go 495 (36869+9*i) 5 2 := by
  rw [fast, fast]
  have s0 : step (131089+32*i,0,0) = (196634+48*i,1,1) := by
    have h1 : 131089+32*i ≠ 1 := by omega
    have h2 : (131089+32*i) % 2 ≠ 0 := by omega
    simp [step, h1, h2]; omega
  have s1 : step (196634+48*i,1,1) = (98317+24*i,2,1) := by
    have h1 : 196634+48*i ≠ 1 := by omega
    have h2 : (196634+48*i) % 2 = 0 := by omega
    simp [step, h1, h2]; omega
  have s2 : step (98317+24*i,2,1) = (147476+36*i,3,2) := by
    have h1 : 98317+24*i ≠ 1 := by omega
    have h2 : (98317+24*i) % 2 ≠ 0 := by omega
    simp [step, h1, h2]; omega
  have s3 : step (147476+36*i,3,2) = (73738+18*i,4,2) := by
    have h1 : 147476+36*i ≠ 1 := by omega
    have h2 : (147476+36*i) % 2 = 0 := by omega
    simp [step, h1, h2]; omega
  have s4 : step (73738+18*i,4,2) = (36869+9*i,5,2) := by
    have h1 : 73738+18*i ≠ 1 := by omega
    have h2 : (73738+18*i) % 2 = 0 := by omega
    simp [step, h1, h2]; omega
  rw [front, s0, front, s1, front, s2, front, s3, front, s4]

-- Three digits in base 4097 suffice for any list of length at most 4096.
-- The leading digit counts failures to reach one.
def digit (H M : Nat) : Nat × Nat × Nat → Nat
  | (n,e,u) => (if n = 1 then 0 else 16785409) +
               (if e + u ≤ H then 1 else 0) + (if u ≤ M then 4097 else 0)

def total (H M : Nat) (w : Nat → Nat × Nat × Nat) : List Nat → Nat
  | [] => 0
  | i :: tail => digit H M (w i) + total H M w tail

theorem encode_counts (H M : Nat) (w : Nat → Nat × Nat × Nat) (xs : List Nat) :
    total H M w xs =
      16785409 * (xs.filter (fun i => decide ((w i).1 ≠ 1))).length +
      (xs.filter (fun i => decide ((w i).2.1 + (w i).2.2 ≤ H))).length +
      4097 * (xs.filter (fun i => decide ((w i).2.2 ≤ M))).length := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    rw [total, ih]
    obtain ⟨n,e,u,he⟩ : ∃ n e u, w i = (n,e,u) := ⟨_,_,_,rfl⟩
    simp only [List.filter_cons, he, digit, decide_eq_true_eq, ne_eq]
    by_cases a : n = 1 <;> by_cases b : e+u ≤ H <;> by_cases c : u ≤ M <;>
      simp only [a,b,c, not_true, not_false_eq_true, ite_true, ite_false, List.length_cons] <;> omega

theorem decode_counts (H M : Nat) (w : Nat → Nat × Nat × Nat) (xs : List Nat)
    (A B : Nat) (len : xs.length ≤ 4096) (ha : A ≤ 4096) (hb : B ≤ 4096)
    (cert : total H M w xs = A + 4097 * B) :
    (∀ i ∈ xs, (w i).1 = 1) ∧
    (xs.filter (fun i => decide ((w i).2.1 + (w i).2.2 ≤ H))).length = A ∧
    (xs.filter (fun i => decide ((w i).2.2 ≤ M))).length = B := by
  rw [encode_counts] at cert
  have u := List.length_filter_le (fun i => decide ((w i).2.1 + (w i).2.2 ≤ H)) xs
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
    let w := fun i : Nat => run 500 (131089+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 119); let u := fun i : Nat => decide ((w i).2.2 ≤ 34); let xs := List.range 4096; (∀ i : Nat, i < 4096 → (w i).1 = 1) ∧ (xs.filter h).length = 2227 ∧ (xs.filter u).length = 1944 ∧ (xs.filter (fun i => h i && u i)).length = 1944 := by
  subst run
  intro w h u xs
  have sub : xs.filter (fun i => h i && u i) = xs.filter u := by
    apply List.filter_congr
    intro i hi
    have ir : i < 4096 := List.mem_range.mp hi
    by_cases a : (w i).2.2 ≤ 34
    · have g : (w i).2.1 + (w i).2.2 ≤ 119 := by
        have bnd := ordinary_cube 500 (131089 + 32*i) 18 34 (by omega)
          (by change 131089 + 32*i < 262144; omega) a
        change 3*((w i).2.1 + (w i).2.2) ≤ 326 at bnd
        omega
      simp only [h, u, decide_eq_true g, decide_eq_true a, Bool.and_self]
    · simp only [u, decide_eq_false a, Bool.and_false]
  rw [sub]
  suffices hg : (∀ i : Nat, i < 4096 → (w i).1 = 1) ∧
      (xs.filter h).length = 2227 ∧ (xs.filter u).length = 1944 from
    ⟨hg.1,hg.2.1,hg.2.2,hg.2.2⟩
  have ans := decode_counts 119 34 w xs 2227 1944
    (by simp [xs]) (by decide) (by decide) (by
      unfold xs w
      simp only [stride]
      decide +kernel)
  exact ⟨fun i hi => ans.1 i (List.mem_range.mpr hi), ans.2⟩
end Double131089

theorem Conjectures.Collatz.TwoClocks0120Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (131089+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 119); let u := fun i : Nat => decide ((w i).2.2 ≤ 34); let xs := List.range 4096; (∀ i : Nat, i < 4096 → (w i).1 = 1) ∧ (xs.filter h).length = 2227 ∧ (xs.filter u).length = 1944 ∧ (xs.filter (fun i => h i && u i)).length = 1944) := by
  intro a run
  have eq (f n : Nat) : Nat.rec (motive := fun _ => Nat × Nat × Nat) (n,0,0)
      (fun _ s => a s) f = Double131089.go f n 0 0 := (Double131089.fast f n 0 0).symm
  exact Double131089.check run (funext fun f => funext (eq f))
