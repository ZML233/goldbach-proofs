-- SPDX-License-Identifier: Apache-2.0
-- The indexing follows Formal Conjectures, OEIS 160324, conjecture 2.

namespace SeriesPolygonal

def P (p x : Nat) := p * (x * (x - 1) / 2) + x

def total : Nat → List Nat → Nat
  | _, [] => 0
  | p, x :: xs => P p x + total (p+1) xs

def Rep (p m n : Nat) := ∃ xs : List Nat, xs.length = m ∧ total p xs = n

theorem append_total (xs ys : List Nat) (p : Nat) :
    total p (xs ++ ys) = total p xs + total (p + xs.length) ys := by
  induction xs generalizing p with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [List.cons_append, total, ih, List.length_cons, Nat.add_assoc]
    rw [Nat.add_comm 1 xs.length]

theorem merge {p m n l r : Nat} (h : Rep p m n) (h' : Rep (p+m) l r) :
    Rep p (m+l) (n+r) := by
  obtain ⟨xs,hx,he⟩ := h
  obtain ⟨ys,hy,hf⟩ := h'
  exact ⟨xs ++ ys, by rw [List.length_append, hx, hy], by rw [append_total, hx, he, hf]⟩

theorem first {p m n : Nat} (x : Nat) (h : Rep (p+1) m n) :
    Rep p (m+1) (P p x + n) := by
  obtain ⟨xs,hx,he⟩ := h
  exact ⟨x::xs, by rw [List.length_cons, hx], by rw [total,he]⟩

theorem zeroP (p : Nat) : P p 0 = 0 := by simp [P]
theorem oneP (p : Nat) : P p 1 = 1 := by simp [P]
theorem twoP (p : Nat) : P p 2 = p+2 := by
  unfold P
  change p * 1 + 2 = p + 2
  rw [Nat.mul_one]

theorem ones (p m n : Nat) (h : n ≤ m) : Rep p m n := by
  induction m generalizing p n with
  | zero => exact ⟨[],rfl,by change 0 = n; omega⟩
  | succ m ih =>
    cases n with
    | zero =>
      have h' := first (p:=p) 0 (ih (p+1) 0 (by omega))
      rw [zeroP] at h'
      exact h'
    | succ n =>
      have h' := first (p:=p) 1 (ih (p+1) n (by omega))
      rw [oneP,Nat.add_comm 1 n] at h'
      exact h'

theorem singleTwo (p s j k : Nat) (hj : j < s) (hk : k < s) :
    Rep p s (p+j+2+k) := by
  let l := s - j - 1
  let b := min j k
  have hL := ones p j b (by unfold b; omega)
  have hR := ones (p+j+1) l (k-b) (by unfold l b; omega)
  have h := merge hL (first (p:=p+j) 2 hR)
  rw [twoP,show j+(l+1) = s by unfold l; omega,
      show b+(p+j+2+(k-b)) = p+j+2+k by unfold b; omega] at h
  exact h

theorem triangular (x : Nat) : 2*(x*(x-1)/2)+x = x*x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.succ_mul, Nat.mul_succ]
    cases x with
    | zero => rfl
    | succ x =>
      rw [Nat.add_sub_cancel,Nat.succ_mul,Nat.succ_mul,Nat.mul_succ] at ih
      rw [Nat.succ_mul,Nat.mul_succ]
      omega

theorem twice (p x : Nat) : 2 * P p x + p*x = p*(x*x) + 2*x := by
  have e := congrArg (fun y => p*y) (triangular x)
  change p*(2*(x*(x-1)/2)+x) = p*(x*x) at e
  unfold P
  rw [← e]
  grind

theorem twiceI (p x : Nat) :
    2 * (P p x : Int) + (p:Int)*x = (p:Int)*((x:Int)*x) + 2*x := by
  have h := congrArg (fun z : Nat => (z:Int)) (twice p x)
  simpa only [Int.natCast_add, Int.natCast_mul, (show ((2:Nat):Int) = 2 from rfl)] using h

theorem squareP (x : Nat) : P 2 x = x^2 := by
  have h := triangular x
  unfold P
  rw [h,Nat.pow_two]

end SeriesPolygonal
