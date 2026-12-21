import Mathlib
open Finset
namespace TwinLog7

def scale : ℕ := 1000000000
def shift : ℕ := 7200000000000000
def prec : ℕ := 100000000000000000000000
def cap (b i : ℕ) := max 4804 (min 6480 (4800+b*(i+1-2400)))
def stair (b c i : ℕ) :=
  if 2699 ≤ i then shift else
  let m := cap b i
  let d := 25*(m-4800)
  let p := scale*(c-5*(i+1))
  (shift*d+p*(2*c)-p*(5*m))/d

def corner (c k s t u v : ℕ) :=
  let a := scale*u*v + k + shift*((v-2400)+(u-2400))
  let e := 200000000*c*(u+v) + t*(v-2400) + s*(u-2400)
  (a-e)+(e-a)
def total (b c k i j : ℕ) :=
  let s := stair b c i
  let t := stair b c j
  let w := corner c k s t
  (w j i+w j (i+1))+(w (j+1) i + w (j+1) (i+1))

def Q (y : ℕ) := 27720*y^11
def P (x y : ℕ) := Q y+2*x*(27720*y^10+9240*x^2*y^8+5544*x^4*y^6+
    3960*x^6*y^4+3080*x^8*y^2+2835*x^10)
def up (i d : ℕ) := if i+1 ≤ 2*d then 1 else
  if 2*d ≤ i ∧ i+1 ≤ 3*d then
    min (71*i*Q (i+1)) (125*d*P (i+1-2*d) (i+1)) else max (125*d) (71*i)
def dn (i d : ℕ) := if i+1 ≤ 2*d then i else
  if 2*d ≤ i ∧ i+1 ≤ 3*d then 125*d*i*Q (i+1) else 125*d*i

def num (b c k i j : ℕ) := 426*total b c k i j*up i (7198-2*j)*up j (7198-2*i)*prec
def den (i j : ℕ) := 125*scale*dn i (7198-2*j)*dn j (7198-2*i)*(7198-2*j)^2*
  (if i=j then 2 else 1)
def term (b c k i j : ℕ) := (num b c k i j + den i j - 1) / den i j
def flag (b i j : ℕ) : Bool :=
  let N : ℕ := 7200
  let x := N-2*(j+1)
  !(decide (50*j ≥ 17*N) && decide (2*i+3*j>2*N) && decide (4*i+3*j>3*N) &&
    decide (9*i+2*j>5*N) && decide (N+2*j>3*(i+1))) &&
  !(decide (4*x>N) && decide (i+2*x>N)) &&
  (decide (b=6) || (decide (7*j ≤ 3*N) && decide (2*i+5*j ≤ 3*N) && decide (5*i+2*j ≤ 3*N)))
def part (b c k i j : ℕ) := if flag b i j then term b c k i j else 0

def acc (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => acc f a n + f (a+n)
def row (b c k i : ℕ) := acc (part b c k i) 2400 (i+1-2400)

lemma acc_range (f : ℕ → ℕ) (a n : ℕ) :
    acc f a n = ∑ j ∈ range n, f (a+j) := by
  induction n with
  | zero => simp [acc]
  | succ k ih => rw [acc,ih,sum_range_succ]

lemma acc_Ico (f : ℕ → ℕ) (a b : ℕ) :
    ∑ j ∈ Ico a b, f j = acc f a (b-a) := by
  rw [sum_Ico_eq_sum_range,acc_range]

lemma combine {f : ℕ → ℕ} {a n m x y : ℕ} (h : acc f a n = x)
    (g : acc f (a+n) m = y) : acc f a (n+m) = x+y := by
  rw [← h,← g,acc_range,acc_range,acc_range,sum_range_add]
  simp [add_assoc]

end TwinLog7
