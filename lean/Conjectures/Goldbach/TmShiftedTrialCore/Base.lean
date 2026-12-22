import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- The descending trial-division method is inspired by skayla2007 and
   cyanseek's TMFlexible.core_frame (discussion 9250). Here the tape is
   a bounded list zipper. A path records both a time budget and the
   restrictions on every source state, before any controller can run. -/
namespace ShiftTrial

abbrev Q := Fin 18
abbrev Bits := List Bool
abbrev Table := Q → Bool → Option (Bool × Bool × Q)
abbrev C := Q × Bits × Bits

structure Rules (T : Table) (w : Bool) : Prop where
  r0f : T 0 false = some (true,true,0)
  r0t : T 0 true = some (true,true,10)
  r1f : T 1 false = some (false,false,12)
  r1t : T 1 true = some (false,true,1)
  r2f : T 2 false = some (false,true,13)
  r3f : T 3 false = some (w,true,14)
  r3t : T 3 true = some (false,true,1)
  r4t : T 4 true = some (true,true,3)
  r5f : T 5 false = some (false,true,5)
  r5t : T 5 true = some (true,false,12)
  r6f : T 6 false = some (false,false,6)
  r6t : T 6 true = some (true,false,7)
  r7f : T 7 false = some (false,false,7)
  r7t : T 7 true = some (false,false,8)
  r8f : T 8 false = some (false,true,0)
  r8t : T 8 true = some (true,true,11)
  r9t : T 9 true = some (true,true,4)
  r10f : T 10 false = some (true,true,2)
  r10t : T 10 true = some (true,true,3)
  r11f : T 11 false = some (false,true,11)
  r11t : T 11 true = some (true,true,5)
  r12f : T 12 false = some (true,false,6)
  r12t : T 12 true = some (true,true,1)
  r13f : T 13 false = some (false,true,13)
  r13t : T 13 true = some (false,true,1)
  r14t : T 14 true = some (false,true,9)

inductive P (T : Table) : C → C → ℕ → Prop
  | refl (c) : P T c c 0
  | right {q s : Q} {a b : Bool} (h : T q a = some (b,true,s)) (u : q ≠ 14)
      (v : q = 2 → a = false) (l r : Bits) :
      P T (q,l,a::r) (s,b::l,r) 1
  | left {q s : Q} {a b : Bool} (h : T q a = some (b,false,s)) (u : q ≠ 14)
      (v : q = 2 → a = false) (x : Bool) (l r : Bits) :
      P T (q,x::l,a::r) (s,l,x::b::r) 1
  | join {c d e j k} : P T c d j → P T d e k → P T c e (j+k)
  | pad {c d j k} : P T c d j → j ≤ k → P T c d k

def seg (b : Bool) : ℕ → Bits → Bits
  | 0, l => l
  | k+1, l => b :: seg b k l

abbrev O := seg true
abbrev Z := seg false

lemma seg_add (a : Bool) (i j : ℕ) (l : Bits) :
    seg a i (seg a j l) = seg a (i+j) l := by
  induction i with
  | zero => simp [seg]
  | succ i ih => rw [Nat.succ_add,seg,seg,ih]

lemma push (a : Bool) (i : ℕ) (l : Bits) : seg a i (a::l) = seg a (i+1) l := by
  exact seg_add a i 1 l

variable {T : Table} {w : Bool}

lemma rightScan {q : Q} {a b : Bool} (h : T q a = some (b,true,q))
    (u : q ≠ 14) (v : q = 2 → a = false) (k : ℕ) (l r : Bits) :
    P T (q,l,seg a k r) (q,seg b k l,r) k := by
  induction k generalizing l with
  | zero => exact P.refl _
  | succ k ih =>
    have g := (P.right h u v l (seg a k r)).join (ih (b::l))
    rw [push,Nat.add_comm 1 k] at g
    exact g

lemma leftScan {q : Q} (h : T q false = some (false,false,q)) (u : q ≠ 14)
    (k : ℕ) (l r : Bits) (x : Bool) :
    P T (q,(Z k (x::l)).tail,(Z k (x::l)).headD false::r) (q,l,x::Z k r) k := by
  induction k generalizing r with
  | zero => exact P.refl _
  | succ k ih =>
    have g := (P.left h u (fun _ => rfl) ((Z k (x::l)).headD false) (Z k (x::l)).tail r).join (ih (false::r))
    rw [show Z k (false::r) = Z (k+1) r from push false k r,Nat.add_comm 1 k] at g
    have he : (Z k (x::l)).headD false :: (Z k (x::l)).tail = Z k (x::l) := by
      cases k <;> rfl
    rw [he] at g
    exact g

namespace Rules
variable (h : Rules T w)
include h

theorem R0F (l r : Bits) : P T (0,l,false::r) (0,true::l,r) 1 :=
  P.right h.r0f (by decide) (by decide) l r

theorem R0T (l r : Bits) : P T (0,l,true::r) (10,true::l,r) 1 :=
  P.right h.r0t (by decide) (by decide) l r

theorem R1F (x : Bool) (l r : Bits) : P T (1,x::l,false::r) (12,l,x::false::r) 1 :=
  P.left h.r1f (by decide) (by decide) x l r

theorem R1T (l r : Bits) : P T (1,l,true::r) (1,false::l,r) 1 :=
  P.right h.r1t (by decide) (by decide) l r

theorem R2F (l r : Bits) : P T (2,l,false::r) (13,false::l,r) 1 :=
  P.right h.r2f (by decide) (by decide) l r

theorem R3F (l r : Bits) : P T (3,l,false::r) (14,w::l,r) 1 :=
  P.right h.r3f (by decide) (by decide) l r

theorem R3T (l r : Bits) : P T (3,l,true::r) (1,false::l,r) 1 :=
  P.right h.r3t (by decide) (by decide) l r

theorem R4T (l r : Bits) : P T (4,l,true::r) (3,true::l,r) 1 :=
  P.right h.r4t (by decide) (by decide) l r

theorem R5F (l r : Bits) : P T (5,l,false::r) (5,false::l,r) 1 :=
  P.right h.r5f (by decide) (by decide) l r

theorem R5T (x : Bool) (l r : Bits) : P T (5,x::l,true::r) (12,l,x::true::r) 1 :=
  P.left h.r5t (by decide) (by decide) x l r

theorem R6F (x : Bool) (l r : Bits) : P T (6,x::l,false::r) (6,l,x::false::r) 1 :=
  P.left h.r6f (by decide) (by decide) x l r

theorem R6T (x : Bool) (l r : Bits) : P T (6,x::l,true::r) (7,l,x::true::r) 1 :=
  P.left h.r6t (by decide) (by decide) x l r

theorem R7F (x : Bool) (l r : Bits) : P T (7,x::l,false::r) (7,l,x::false::r) 1 :=
  P.left h.r7f (by decide) (by decide) x l r

theorem R7T (x : Bool) (l r : Bits) : P T (7,x::l,true::r) (8,l,x::false::r) 1 :=
  P.left h.r7t (by decide) (by decide) x l r

theorem R8F (l r : Bits) : P T (8,l,false::r) (0,false::l,r) 1 :=
  P.right h.r8f (by decide) (by decide) l r

theorem R8T (l r : Bits) : P T (8,l,true::r) (11,true::l,r) 1 :=
  P.right h.r8t (by decide) (by decide) l r

theorem R9T (l r : Bits) : P T (9,l,true::r) (4,true::l,r) 1 :=
  P.right h.r9t (by decide) (by decide) l r

theorem R10F (l r : Bits) : P T (10,l,false::r) (2,true::l,r) 1 :=
  P.right h.r10f (by decide) (by decide) l r

theorem R10T (l r : Bits) : P T (10,l,true::r) (3,true::l,r) 1 :=
  P.right h.r10t (by decide) (by decide) l r

theorem R11F (l r : Bits) : P T (11,l,false::r) (11,false::l,r) 1 :=
  P.right h.r11f (by decide) (by decide) l r

theorem R11T (l r : Bits) : P T (11,l,true::r) (5,true::l,r) 1 :=
  P.right h.r11t (by decide) (by decide) l r

theorem R12F (x : Bool) (l r : Bits) : P T (12,x::l,false::r) (6,l,x::true::r) 1 :=
  P.left h.r12f (by decide) (by decide) x l r

theorem R12T (l r : Bits) : P T (12,l,true::r) (1,true::l,r) 1 :=
  P.right h.r12t (by decide) (by decide) l r

theorem R13F (l r : Bits) : P T (13,l,false::r) (13,false::l,r) 1 :=
  P.right h.r13f (by decide) (by decide) l r

theorem R13T (l r : Bits) : P T (13,l,true::r) (1,false::l,r) 1 :=
  P.right h.r13t (by decide) (by decide) l r

end Rules
end ShiftTrial
