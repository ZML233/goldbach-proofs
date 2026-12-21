import Conjectures.Goldbach.BuchstabD1aMultibandL2c.NatCell

/- Reuse the published integer price, support tests and partition format.
   The two extra tests concern only the distribution level of a box. -/
namespace L4Nat
open L2cNat

def lock (h : Nat) (x : Axis) (p : Box) : Bool :=
  decide (h+1 ≤ 49983 + x.1 ∧ x.2+1+2*h ≤ 124861 ∧
    roof p ≤ 33285 ∧ 2*(x.2+1)+roof p ≤ h)

def first (h : Nat) (x : Axis) (p : Box) : Bool :=
  decide (h ≤ 57800 ∧ roof p ≤ 33285 ∧
    25*h+1+p.length ≤ 1398761+x.1+left p ∧
    (x.2+1 ≤ 10802 ∨ (2*h+1 ≤ 99967+x.1 ∧ x.2+1+4*h ≤ 249723 ∧
      2*(x.2+1)+roof p ≤ h)))

def test (up : Bool) (k h : Nat) : Box → Bool
  | x :: p =>
    (decide (k=1) && lock h x p) ||
    (decide (k=2 ∧ up=false) && first h x p)
  | [] => false

def good (up : Bool) (k : Nat) (l : Box) : Bool :=
  decide (57000 ≤ H k ∧ H k ≤ 58249) &&
  test up (kind k) (H k) (reorder (k/8) l)

def ok (up : Bool) (k : Nat) (l : Box) : Bool :=
  boxOK l && good up k l &&
    decide (right l < level k ∧ level k ≤ left l + 56000 ∧ right l < 49478)

def leaf (up : Bool) (k : Nat) (l : Box) : Option Nat :=
  if ok up k l ∧ (l.length = 1 → up = true) then some (charge up k l)
  else L2cNat.leaf up k l

inductive Cert (up : Bool) : Box → Nat → Prop
  | atom {l : Box} {n : Nat} (code : Nat) (he : leaf up code l = some n) :
      Cert up l n
  | node {l x y : Box} {a b : Nat} (i t : Nat)
      (hp : partition i t l = some (x,y))
      (ha : Cert up x a) (hb : Cert up y b) :
      Cert up l (a+b)

def verify (up : Bool) : Nat → Box → Nat → Option Nat
  | 0, _, _ => none
  | d+1, l, tape =>
    if tape % 4 = 0 then leaf up (tape/4 % 4194304) l
    else
      match partition (tape % 4-1) (tape/4 % 65536) l with
      | none => none
      | some (x,y) =>
        let bits := tape/262144 % 16384 * 8
        let data := tape/4294967296
        pairSum (verify up d x (data % (2^bits))) (verify up d y (data >>> bits))

theorem verify_sound {up : Bool} (d : Nat) {l : Box} (tape : Nat) {n : Nat}
    (he : verify up d l tape = some n) : Cert up l n := by
  induction d generalizing l tape n with
  | zero => contradiction
  | succ d ih =>
    rw [verify] at he
    split at he
    · exact .atom _ he
    split at he
    · contradiction
    rename_i x y hp
    dsimp only at he
    obtain ⟨a,b,ha,hb,rfl⟩ := pairSum_cases he
    exact .node _ _ hp (ih _ ha) (ih _ hb)

end L4Nat
