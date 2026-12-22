import Conjectures.Goldbach.TmShiftedTrialCore.Base
namespace ShiftTrial
variable {T : Table} {w : Bool}

def back (q : Q) (l r : Bits) : C := (q,l.tail,l.headD false :: r)
def pre (t : ℕ) := O t [false]
def tailB (b a : ℕ) := Z b (O (a+1) [false])
def pass (t z b a : ℕ) : C := back 8 (pre t) (Z z (true :: tailB b a))
def mid (t z : ℕ) := true :: Z z (true :: pre t)
def home (k : ℕ) := O k [false]

lemma zl (b : ℕ) (l : Bits) : Z b (true :: l) ≠ [] := by cases b <;> simp [Z,seg]
lemma pl (t : ℕ) : pre t ≠ [] := by cases t <;> simp [pre,O,seg]

theorem turn {q s : Q} {a b : Bool} (r0 : T q a = some (b,false,s))
    (u : q ≠ 14) (v : q = 2 → a = false) (l r : Bits) (hl : l ≠ []) :
    P T (q,l,a::r) (back s l (b::r)) 1 := by
  cases l with
  | nil => contradiction
  | cons x l => exact P.left r0 u v x l r

namespace Rules
variable (h : Rules T w)
include h

theorem rewind (t z b a : ℕ) :
    P T (12,Z b (mid t z),false :: O a [false]) (pass t (z+1) b a) (b+z+3) := by
  have p := (turn h.r12f (by decide) (by decide) (Z b (mid t z)) (O a [false])
    (zl b _)).join (leftScan h.r6f (by decide) b (Z z (true::pre t)) (O (a+1) [false]) true)
  have p := p.join (turn h.r6t (by decide) (by decide) (Z z (true :: pre t)) (tailB b a) (zl z _))
  have p := p.join (leftScan h.r7f (by decide) z (pre t) (true::tailB b a) true)
  exact (p.join (turn h.r7t (by decide) (by decide) (pre t)
    (Z z (true::tailB b a)) (pl t))).pad (by omega)

theorem atEnd (t z b : ℕ) :
    P T (1,Z (b+1) (mid t z),[false]) (pass t (z+1) b 0) (b+z+4) :=
  ((h.R1F false (Z b (mid t z)) []).join (h.rewind t z b 0)).pad (by omega)

theorem scan (t z b a : ℕ) :
    P T (pass (t+1) z b a) (5,mid t z,tailB b a) (z+2) := by
  let r := true::tailB b a
  have p := (h.R8T (pre t) (Z z r)).join
    (rightScan h.r11f (by decide) (by decide) z (true::pre t) r)
  exact (p.join (h.R11T _ _)).pad (by omega)

theorem advance (t z b a : ℕ) :
    P T (pass (t+1) z (b+1) a) (pass t (z+1) b (a+1)) (2*z+2*b+7) := by
  have p := (h.scan t z (b+1) a).join
    (rightScan h.r5f (by decide) (by decide) (b+1) (mid t z) (O (a+1) [false]))
  have p := p.join (h.R5T false (Z b (mid t z)) (O a [false]))
  exact (p.join (h.rewind t z b (a+1))).pad (by omega)

theorem wrap (t z a : ℕ) :
    P T (pass (t+1) z 0 a) (pass t (z+1) a 0) (2*z+2*a+9) := by
  have p := (h.scan t z 0 a).join (h.R5T true (Z z (true :: pre t)) (O a [false]))
  have p := p.join (h.R12T _ _)
  have p := p.join (rightScan h.r1t (by decide) (by decide) (a+1) (mid t z) [false])
  exact (p.join (h.atEnd t z a)).pad (by omega)

end Rules
end ShiftTrial
