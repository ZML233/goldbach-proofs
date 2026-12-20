import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxBase
noncomputable section
open Finset
open scoped Classical
namespace Mx
abbrev Path4 := (E × E) × (E × E)
def regulars (F : Finset E) := (walks F).filter fun z =>
  z.1.1.2.1 ≠ z.1.2.2.1 ∧ z.1.1.2.2 ≠ z.2.1.2.2
def smallA (A : ℕ) := Ioc A (4*A)
def vals (z : Path4) := (z.1.1.1.2,z.1.2.1.1,z.2.1.1.1,z.2.1.1.2,z.2.2.1.2,z.1.2.1.2,z.2.2.1.1,z.1.1.1.1,z.1.1.2.1)
def param (z : Path4) := (z.1.1.1.2,z.1.2.1.1,z.2.1.1.1,z.2.1.1.2,z.2.2.1.2)
def rr (b c e f h d : ℕ) : ℤ := (e:ℤ)*h*(b-(d:ℤ)) - (c:ℤ)*b*(h-(f:ℤ))
def det4 (b c e f h d g a : ℕ) : ℤ := (a:ℤ)*d*e*h - (g:ℤ)*f*c*b
def parSet (A B : ℕ) := pr B ×ˢ smallA A ×ˢ smallA A ×ˢ pr B ×ˢ pr B
def dv (r e : ℕ) := Nat.gcd r e
def factor (c e f h : ℕ) := c.gcd e * (Nat.dist h f).gcd e
def subD (Y b c e f h d : ℕ) :=
  ((Icc 1 (4 * Y^3204)).filter fun p => p.Prime ∧ Y^3203 ≤ p ∧ p ∣ (rr b c e f h d).natAbs)
def possibilities (Y A b c e f h d g p : ℕ) :=
  (smallA A).filter fun a =>
    ((rr b c e f h d).natAbs / p) ∣ (det4 b c e f h d g a).natAbs
def pieces (Y A b c e f h d : ℕ) :=
  ∑ g ∈ smallA A, ∑ p ∈ subD Y b c e f h d, (possibilities Y A b c e f h d g p).card
def validD (B b c e f h : ℕ) :=
  (pr B).filter fun d => b ≠ d ∧ rr b c e f h d ≠ 0
def caps (Y A B b c e f h : ℕ) :=
  if h ≠ f then ∑ d ∈ validD B b c e f h, pieces Y A b c e f h d else 0
end Mx
