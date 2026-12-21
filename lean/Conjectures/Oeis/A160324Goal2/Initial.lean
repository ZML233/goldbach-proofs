import Conjectures.Oeis.A160324Goal2.Base

-- SPDX-License-Identifier: Apache-2.0
-- Sliding bit sets adapted from the community proof of A160324Goal1.
-- Each bit is witnessed by an actual list of nonnegative indices.

namespace SeriesPolygonal
namespace Window

def bits (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => f k ||| bits f k

theorem bits_some {f : Nat → Nat} {k n : Nat} (h : (bits f k).testBit n = true) :
    ∃ i, (f i).testBit n = true := by
  induction k with
  | zero => simp [bits] at h
  | succ k ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (fun hv => ⟨k,hv⟩) ih

def box (t p : Nat) : Nat → Nat
  | 0 => 1
  | m+1 => bits (fun i => box t (p+1) m <<< P p i) t

theorem box_some {t p m n : Nat} (h : (box t p m).testBit n = true) :
    Rep p m n := by
  induction m generalizing p n with
  | zero =>
    change (2^0 : Nat).testBit n = true at h
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
    exact ⟨[],rfl,h⟩
  | succ m ih =>
    rw [box] at h
    obtain ⟨i,hi⟩ := bits_some h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hi
    have h' := first (p:=p) i (ih hi.2)
    rw [Nat.add_sub_of_le hi.1] at h'
    exact h'

def mask (n : Nat) := (1 <<< n : Nat) - 1

theorem extract {w z n : Nat} (h : ((z &&& mask w) == mask w) = true) (hn : n < w) :
    z.testBit n = true := by
  have hm : (mask w).testBit n = true := by
    rw [mask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hn
  have he : (z &&& mask w) = mask w := beq_iff_eq.mp h
  have hb := congrArg (fun a : Nat => a.testBit n) he
  simp only [Nat.testBit_and,hm,Bool.and_true] at hb
  exact hb

theorem mono (p x y : Nat) (h : x ≤ y) : P p x ≤ P p y := by
  have h' := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  exact Nat.add_le_add (Nat.mul_le_mul_left p (Nat.div_le_div_right h')) h

def sample (p m t a i : Nat) := box t (p+1) m <<< (P p (a+i) - P p a)

def slab (p m t k q : Nat) : Bool :=
  let x := k*q
  let a := x-k
  let b := P p x - P p a
  let w := P p (x+k) - P p x
  (((bits (sample p m t a) (2*k)) >>> b) &&& mask w) == mask w

theorem slab_some {p m t k q n : Nat} (h : slab p m t k q = true)
    (hl : P p (k*q) ≤ n) (hu : n < P p (k*q+k)) : Rep p (m+1) n := by
  let x := k*q
  let a := x-k
  let b := P p x - P p a
  let w := P p (x+k) - P p x
  have ha := mono p a x (Nat.sub_le _ _)
  have he : (((bits (sample p m t a) (2*k)) >>> b) &&& mask w == mask w) = true := h
  have h' := extract he (n:=n-P p x) (by unfold w x; omega)
  rw [Nat.testBit_shiftRight] at h'
  obtain ⟨i,hi⟩ := bits_some h'
  rw [sample,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hi
  have hr := first (p:=p) (a+i) (box_some hi.2)
  have h₁ := mono p a (a+i) (Nat.le_add_right _ _)
  have h₂ : P p x ≤ n := hl
  have hn : P p (a+i)+(b+(n-P p x)-(P p (a+i)-P p a)) = n := by
    unfold b at hi ⊢
    omega
  rw [hn] at hr
  exact hr

theorem cut (f : Nat → Nat) (n k : Nat) (hl : f 0 ≤ n) (hu : n < f k) :
    ∃ i : Fin k, f i.val ≤ n ∧ n < f (i.val+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases Nat.lt_or_ge n (f k) with
    | inl h =>
      obtain ⟨i,hi⟩ := ih h
      exact ⟨⟨i.val,by omega⟩,hi⟩
    | inr h => exact ⟨⟨k,by omega⟩,h,hu⟩

theorem cover {p m t k l n : Nat} (h : ∀ i : Fin l, slab p m t k i.val = true)
    (hu : n < P p (k*l)) : Rep p (m+1) n := by
  obtain ⟨i,hl,he⟩ := cut (fun q => P p (k*q)) n l (by rw [Nat.mul_zero,zeroP];omega) hu
  rw [Nat.mul_succ] at he
  exact slab_some (h i) hl he

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem slab4 : ∀ i : Fin 251, slab 3 3 48 8 i.val = true := by decide +kernel

theorem small4 (n : Nat) (h : n < 6000000) : Rep 3 4 n :=
  cover slab4 (Nat.lt_of_lt_of_le h (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem slab5 : ∀ i : Fin 217, slab 4 4 28 8 i.val = true := by decide +kernel

theorem small5 (n : Nat) (h : n < 6000000) : Rep 4 5 n :=
  cover slab5 (Nat.lt_of_lt_of_le h (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem slab6 : ∀ i : Fin 194, slab 5 5 24 8 i.val = true := by decide +kernel

theorem small6 (n : Nat) (h : n < 6000000) : Rep 5 6 n :=
  cover slab6 (Nat.lt_of_lt_of_le h (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem slab7 : ∀ i : Fin 177, slab 6 6 20 8 i.val = true := by decide +kernel

theorem small7 (n : Nat) (h : n < 6000000) : Rep 6 7 n :=
  cover slab7 (Nat.lt_of_lt_of_le h (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem slab8 : ∀ i : Fin 164, slab 7 7 20 8 i.val = true := by decide +kernel

theorem small8 (n : Nat) (h : n < 6000000) : Rep 7 8 n :=
  cover slab8 (Nat.lt_of_lt_of_le h (by decide))

set_option maxRecDepth 20000 in
theorem small9 (n : Nat) (h : n < 1000) : Rep 8 9 n :=
  box_some (t:=16) (extract (w:=1000) (by decide +kernel) h)

set_option maxRecDepth 20000 in
theorem small10 (n : Nat) (h : n < 1000) : Rep 9 10 n :=
  box_some (t:=16) (extract (w:=1000) (by decide +kernel) h)

set_option maxRecDepth 20000 in
theorem small11 (n : Nat) (h : n < 1000) : Rep 10 11 n :=
  box_some (t:=16) (extract (w:=1000) (by decide +kernel) h)

set_option maxRecDepth 20000 in
theorem small12 (n : Nat) (h : n < 1000) : Rep 11 12 n :=
  box_some (t:=16) (extract (w:=1000) (by decide +kernel) h)

set_option maxRecDepth 20000 in
theorem small13 (n : Nat) (h : n < 1000) : Rep 12 13 n :=
  box_some (t:=16) (extract (w:=1000) (by decide +kernel) h)

set_option maxRecDepth 20000 in
theorem small14 (n : Nat) (h : n < 1000) : Rep 13 14 n :=
  box_some (t:=16) (extract (w:=1000) (by decide +kernel) h)

end Window
end SeriesPolygonal
