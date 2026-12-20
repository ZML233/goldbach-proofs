import Mathlib
noncomputable section
open Finset
open scoped Classical
namespace Mx
abbrev E := (ℕ × ℕ) × (ℕ × ℕ)
abbrev V := ℕ × ℕ
def total (e : E) := e.1.1 * e.2.1 + e.1.2 * e.2.2
def row (e : E) : V := (total e, e.2.1)
def col (e : E) : V := (total e, e.2.2)
def walk (z : (E × E) × (E × E)) : Prop :=
  col z.1.1 = col z.1.2 ∧ row z.1.2 = row z.2.1 ∧ col z.2.1 = col z.2.2 ∧ row z.2.2 = row z.1.1
def walks (F : Finset E) := ((F ×ˢ F) ×ˢ (F ×ˢ F)).filter walk
def pr (m : ℕ) := (Ioc m (4*m)).filter Nat.Prime
def box (A B P Q : ℕ) : Finset E :=
  (Ioc A (4*A) ×ˢ pr B) ×ˢ (pr P ×ˢ pr Q)
def edges (A B P Q : ℕ) := (box A B P Q).filter fun e => Even (total e)
def primesD (Y : ℕ) := (Ioc (9*Y^300/20) (Y^300)).filter Nat.Prime
def atom (d a : ℕ) : ℝ := (if d ∣ a then 1 else 0) - 1/(d:ℝ)
def x (Y a : ℕ) : ℝ := ∑ d ∈ primesD Y, atom d a
def cost (n a : ℕ) := -(∑ d ∈ (Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
def w (e : E) : ℝ := cost (total e) e.1.1 * cost (total e) e.1.2
def weight (Y : ℕ) (e : E) := x Y e.1.1
def mass (e : E) := Real.log e.2.1 * Real.log e.2.2
def err (u v : V → ℝ) (e : E) := |w e - u (row e) - v (col e)|
def dev (F : Finset E) (r : E → V) (z : E → ℝ) :=
  ∑ i ∈ F.image r, |∑ e ∈ F.filter (fun e => r e = i), z e|
structure Scale (Y A B P Q : ℕ) : Prop where
  big : 10^10 ≤ Y
  al : Y^1596 ≤ A
  ah : A ≤ Y^1597
  bl : Y^1598 ≤ B
  bh : B ≤ Y^1599
  pl : Y^3203 ≤ P
  ph : P ≤ Y^3204
  ql : Y^3201 ≤ Q
  qh : Q ≤ Y^3202
  ap : A*P = Y^4800
  bq : B*Q = Y^4800
def logN (Y : ℕ) := Real.log (Y:ℝ)
def slice (A B P Q : ℕ) (u v : V → ℝ) :=
  ∑ e ∈ edges A B P Q, mass e * err u v e
def goal (n : ℕ) : Finset E :=
  let L := 1 + Real.log n
  let m := ⌊(n:ℝ)/L^12⌋₊
  let J := Icc 1 n
  ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
    let a := e.1.1
    let b := e.1.2
    let p := e.2.1
    let q := e.2.2
    a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
    m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
    (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
def ax (k i : ℕ) := 8^(1596*k+i)
def bx (k j : ℕ) := 8^(1598*k+j)
def px (k i : ℕ) := 8^(3204*k-i)
def qx (k j : ℕ) := 8^(3202*k-j)
end Mx
