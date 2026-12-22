import Conjectures.Goldbach.TmShiftedFactorScan.Core
open Finset
namespace ShiftF

def band (b : ℤ) (f : Tape) (n : ℕ) (g : Tape) : Tape := fun i =>
  if b ≤ i ∧ i ≤ b+n then g i else f i
def mark (b : ℤ) (f : Tape) (n j : ℕ) : Z :=
  (3,b+j+1,band b f n (fun i => decide (b < i ∧ i ≠ b+j)))
def cut (b : ℤ) (f : Tape) (n : ℕ) (k : Bool) (j : ℕ) : Z :=
  (10,b+j,band b f n (fun i =>
    if i=b+j+1 then !k else decide (b < i ∧ (i ≤ b+↑(j-n % j) ∨ b+j < i))))
def fee (n j : ℕ) := (n-j)*(n+4) - (n % j*(j-n % j)+3)
def atJ (n t : ℕ) := 3 + ∑ j ∈ Ico 2 t, (fee n j + 2*(n % j)+2)
def init (b : ℤ) (f : Tape) (n : ℕ) : Z := (14,b,band b f n (fun _ => true))
def last (b : ℤ) (f : Tape) (n : ℕ) (k : Bool) (d : ℕ) : Z :=
  if d=n then (14,b+n+2,band b f n (fun i => decide (b < i ∧ i < b+n)))
  else (10,b+d,band b f n (fun i => decide (b < i ∧ (k = false ∨ i ≠ b+d+1))))

def slab (b : ℤ) (f : Tape) (n : ℕ) (k h : Bool) (P J : ℤ) (u : Tape) : Tape :=
  band b f n fun i => if i=J+1 then !k else if i=J then h || k else
    if P<i ∧ i<J then u i else decide (b<i)
def left (b : ℤ) (f : Tape) (n : ℕ) (k h : Bool) (P J x : ℤ) :=
  slab b f n k h P J (fun i => if x<i then !h else false)
def right (b : ℤ) (f : Tape) (n : ℕ) (k h : Bool) (P J x : ℤ) :=
  slab b f n k h P J (fun i => if i<x then true else !h)

variable (b : ℤ) (f : Tape) (n : ℕ) (k h : Bool) (P J : ℤ)
  (hb : b < P) (hp : P < J) (hj : J < b+n)
include hb hp hj

theorem readL (x : ℤ) (hx : P<x) (lx : x<J) :
    left b f n k h P J x x = false := by
  simp only [left,slab,band]
  grind
theorem readR (x : ℤ) (hx : P<x) (lx : x<J) :
    right b f n k h P J x x = !h := by
  simp only [right,slab,band]
  grind
theorem writeL (x : ℤ) (hx : P<x) (lx : x<J) :
    left b f n k h P J (x-1) = put (left b f n k h P J x) x (!h) := by
  funext i
  simp only [left,slab,band,put]
  grind
theorem writeR (x : ℤ) (hx : P<x) (lx : x<J) :
    right b f n k h P J (x+1) = put (right b f n k h P J x) x true := by
  funext i
  simp only [right,slab,band,put]
  grind
theorem readP : left b f n k h P J P P = true := by
  simp only [left,slab,band]
  grind
theorem writeP : right b f n k h P J (P+1) = put (left b f n k h P J P) P true := by
  funext i
  simp only [right,left,slab,band,put]
  grind
theorem readJ : right b f n k h P J J J = (h || k) := by
  simp only [right,slab,band]
  grind
theorem readNext : put (right b f n k h P J J) J true (J+1) = !k := by
  simp only [put,right,slab,band]
  grind
theorem writeNext :
    band b f n (fun i => decide (b < i ∧ i ≠ J+1)) =
      put (put (right b f n k h P J J) J true) (J+1) false := by
  funext i
  simp only [put,right,slab,band]
  grind
theorem readCut :
    band b f n (fun i => if i=J+1 then !k else decide (b < i ∧ (i ≤ P ∨ J < i))) J = false := by
  simp only [band]
  grind
theorem writeCut :
    left b f n k h P J (J-1) =
      put (band b f n (fun i => if i=J+1 then !k else decide (b < i ∧ (i ≤ P ∨ J < i)))) J (h || k) := by
  funext i
  simp only [left,slab,band,put]
  grind

end ShiftF
