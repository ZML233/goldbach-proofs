import Mathlib.Data.Nat.ModEq

-- SPDX-License-Identifier: Apache-2.0
-- For OeisA232616.conjecture_2, The Formal Conjectures Authors.
-- Kernel-checked CRT wheel sieve adapted from A232616Conjecture3.Wheels.

namespace PowerMinus
namespace Wheel

def copies (v p : ℕ) : ℕ → ℕ
  | 0 => v
  | k + 1 => let a := copies v p k
             a ||| (a <<< (p <<< k))

lemma copies_bit {v p k i : ℕ} (hi : i < p <<< k)
    (hv : v.testBit (i % p) = true) : (copies v p k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    rw [Nat.shiftLeft_zero] at hi
    rw [Nat.mod_eq_of_lt hi] at hv
    exact hv
  | succ k ih =>
    rw [Nat.shiftLeft_succ] at hi
    rw [copies, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : i < p <<< k
    · exact Or.inl (ih h hv)
    · right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      have hn : p <<< k ≤ i := by omega
      refine ⟨hn, ih (by omega) ?_⟩
      have he : (i - (p <<< k)) % p = i % p := by
        calc
          _ = (i - (p <<< k) + (p <<< k)) % p := by
            rw [Nat.shiftLeft_eq, Nat.add_mul_mod_self_left]
          _ = i % p := by rw [Nat.sub_add_cancel hn]
      rw [he]
      exact hv

def window (n : ℕ) : ℕ := (1 <<< n) - 1

lemma window_bit {i n : ℕ} (hi : i < n) : (window n).testBit i = true := by
  rw [window, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact hi

def intersect {α : Type} (f : α → ℕ) (v : ℕ) (xs : List α) : ℕ :=
  xs.foldr (fun x w => f x &&& w) v

lemma intersect_bit {α : Type} {f : α → ℕ} {v i : ℕ} {xs : List α}
    (hv : v.testBit i = true) (hx : ∀ x ∈ xs, (f x).testBit i = true) :
    (intersect f v xs).testBit i = true := by
  induction xs with
  | nil => exact hv
  | cons x xs ih =>
    change (f x &&& intersect f v xs).testBit i = true
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hx x List.mem_cons_self, ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))⟩

structure Cell where
  p : ℕ
  u : ℕ
  k : ℕ
  image : ℕ
  mask : ℕ

def valid (e b l r : ℕ) (s : Cell) : Bool :=
  decide (1 < s.p) && (List.range s.p).all fun j =>
    s.image.testBit ((j ^ b + r) % s.p) &&
      (!s.image.testBit ((j ^ e + l) % s.p) || s.mask.testBit (j * s.u % s.p))

lemma cast_mod (x m p a : ℕ) : ((x % p) ^ m + a) % p = (x ^ m + a) % p := by
  rw [← Nat.mod_add_mod ((x % p) ^ m), ← Nat.pow_mod, Nat.mod_add_mod]

lemma valid_bit {A B e b l r : ℕ} {s : Cell} (he : A ^ e + l = B ^ b + r)
    (hv : valid e b l r s = true) : s.mask.testBit (A * s.u % s.p) = true := by
  rw [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  have hh (x : ℕ) := Bool.and_eq_true_iff.mp
    (hv.2 (x % s.p) (List.mem_range.mpr (Nat.mod_lt _ (by have := hv.1; omega))))
  have hb := (hh B).1
  have ha := (hh A).2
  rw [cast_mod] at hb
  rw [cast_mod, he, hb, Nat.mod_mul_mod] at ha
  exact ha

structure Params where
  e : ℕ
  b : ℕ
  l : ℕ
  r : ℕ
  lo : ℕ
  stride : ℕ
  count : ℕ

def smallOK (c : Params) (s : Cell) : Bool :=
  valid c.e c.b c.l c.r s &&
    decide (s.u = 1 ∧ s.p ∣ c.stride ∧ c.stride ≤ s.p <<< s.k)

def wide (s : Cell) : ℕ := copies s.mask s.p s.k

def wheel (c : Params) (xs : List Cell) : ℕ :=
  intersect wide (window c.stride) xs

lemma wheel_bit {c : Params} {A B : ℕ} {xs : List Cell}
    (hp : 0 < c.stride) (he : A ^ c.e + c.l = B ^ c.b + c.r)
    (hs : xs.all (smallOK c) = true) :
    (wheel c xs).testBit (A % c.stride) = true := by
  have hi := Nat.mod_lt A hp
  apply intersect_bit (window_bit hi)
  intro s hm
  have h := List.all_eq_true.mp hs s hm
  rw [smallOK, Bool.and_eq_true, decide_eq_true_eq] at h
  apply copies_bit (hi.trans_le h.2.2.2)
  have hv := valid_bit he h.1
  rw [Nat.mod_mod_of_dvd _ h.2.2.1]
  rw [h.2.1, Nat.mul_one] at hv
  exact hv

def positions (rs : List ℕ) : ℕ := rs.foldr (fun j w => (1 <<< j) ||| w) 0

lemma positions_mem {rs : List ℕ} {i : ℕ} (h : (positions rs).testBit i = true) :
    i ∈ rs := by
  induction rs with
  | nil => simp only [positions, List.foldr_nil, Nat.zero_testBit, Bool.false_eq_true] at h
  | cons j rs ih =>
    change ((1 <<< j) ||| positions rs).testBit i = true at h
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    exact List.mem_cons.mpr (h.imp Eq.symm ih)

def largeOK (c : Params) (s : Cell) : Bool :=
  valid c.e c.b c.l c.r s &&
    decide (c.stride * s.u % s.p = 1 ∧ c.count + s.p ≤ s.p <<< s.k)

def shifted (a : ℕ) (s : Cell) : ℕ := wide s >>> (a * s.u % s.p)

lemma shifted_bit {c : Params} {a t B : ℕ} {s : Cell}
    (he : (a + c.stride * t) ^ c.e + c.l = B ^ c.b + c.r) (ht : t < c.count)
    (hv : largeOK c s = true) : (shifted a s).testBit t = true := by
  rw [largeOK, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp hv.1).1
  have hu : c.stride * s.u ≡ 1 [MOD s.p] :=
    hv.2.1.trans (Nat.mod_eq_of_lt hp).symm
  have hsum : (a + c.stride * t) * s.u % s.p = (a * s.u % s.p + t) % s.p := by
    rw [Nat.add_mul, Nat.mul_right_comm c.stride, Nat.mod_add_mod]
    have h := (hu.mul_right t).add_left (a * s.u)
    rw [Nat.one_mul] at h
    exact h
  rw [shifted, Nat.testBit_shiftRight]
  apply copies_bit
  · have hlt := Nat.mod_lt (a * s.u) (show 0 < s.p by omega)
    have := hv.2.2
    omega
  · rw [← hsum]
    exact valid_bit he hv.1

def start (c : Params) (v : ℕ) : ℕ := if v < c.lo then v + c.stride else v

def emptyRow (c : Params) (ys : List Cell) (v : ℕ) : Bool :=
  intersect (shifted (start c v)) (window c.count) ys == 0

def firstCheck (c : Params) (xs ys : List Cell) (rs : List ℕ) : Bool :=
  (decide (0 < c.stride ∧ c.lo ≤ c.stride) && xs.all (smallOK c)) &&
  (wheel c xs == positions rs) && ys.all (largeOK c)

lemma sound {c : Params} {A B : ℕ} {xs ys : List Cell} {rs : List ℕ}
    (hc : firstCheck c xs ys rs = true)
    (hr : rs.all (emptyRow c ys) = true)
    (hlo : c.lo ≤ A) (hhi : A < c.count * c.stride)
    (he : A ^ c.e + c.l = B ^ c.b + c.r) : False := by
  simp only [firstCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  have hp := hc.1.1.1.1
  have hbit := wheel_bit hp he hc.1.1.2
  rw [hc.1.2] at hbit
  have hz := List.all_eq_true.mp hr _ (positions_mem hbit)
  rw [emptyRow, beq_iff_eq] at hz
  have hq := (Nat.div_lt_iff_lt_mul hp).mpr hhi
  have hv := Nat.mod_add_div A c.stride
  obtain ⟨t, ht, ha⟩ : ∃ t < c.count, A = start c (A % c.stride) + c.stride * t := by
    unfold start
    split
    · have hne : 0 < A / c.stride := by
        by_contra! h
        rw [show A / c.stride = 0 from Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hv
        omega
      refine ⟨A / c.stride - 1, by omega, ?_⟩
      rw [Nat.add_assoc, Nat.add_comm c.stride, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hne, hv]
    · exact ⟨A / c.stride, hq, hv.symm⟩
  have he' : (start c (A % c.stride) + c.stride * t) ^ c.e + c.l = B ^ c.b + c.r := by
    rw [← ha, he]
  have hne : (intersect (shifted (start c (A % c.stride))) (window c.count) ys).testBit t = true :=
    intersect_bit (window_bit ht) (fun s hs => shifted_bit he' ht (List.all_eq_true.mp hc.2 s hs))
  rw [hz, Nat.zero_testBit] at hne
  contradiction

lemma joinRows {u v : List ℕ} {f : ℕ → Bool}
    (a : u.all f = true) (b : v.all f = true) : (u ++ v).all f = true := by
  rw [List.all_append, a, b]; rfl

end Wheel
end PowerMinus
