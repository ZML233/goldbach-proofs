import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Binary cubic forms associated to x² = Y³ + d D².
-/

namespace SquareSmall

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  B : ℤ

namespace Form

def A (f : Form) := f.b^2 - f.a*f.c
def C (f : Form) := f.c^2 - f.b*f.e
def good (f : Form) := 2*f.B = f.b*f.c - f.a*f.e
def disc (f : Form) := f.B^2 - f.A*f.C
def J (f : Form) := f.b*f.A - f.a*f.B

def F (f : Form) (r s : ℤ) := f.a*r^3 + 3*f.b*r^2*s + 3*f.c*r*s^2 + f.e*s^3
def H (f : Form) (r s : ℤ) := f.A*r^2 + 2*f.B*r*s + f.C*s^2
def h (f : Form) (r s : ℤ) := f.A*r + f.B*s
def S (f : Form) (r s : ℤ) := f.h r s * ((f.h r s)^2 + 3*f.disc*s^2)
def T (f : Form) (r s : ℤ) := s * (3*(f.h r s)^2 + f.disc*s^2)

variable {f : Form}

lemma square (hf : f.good) : f.J^2 = f.A^3 + f.disc * f.a^2 := by
  unfold good at hf
  unfold J disc A C
  linear_combination f.a*f.b*(f.a*f.c-f.b^2) * hf

lemma hess (f : Form) (r s : ℤ) :
    f.A*f.H r s = (f.h r s)^2 - f.disc*s^2 := by
  unfold H h disc
  ring

lemma cubic (hf : f.good) (r s : ℤ) :
    f.A^3*f.F r s = f.a*f.S r s + f.J*f.T r s := by
  unfold good at hf
  unfold S T h F J disc A C
  linear_combination -s^2*(f.a*f.c-f.b^2) *
    (-2*f.B*f.b*s + 3*f.a*f.b*f.c*r + f.a*f.c^2*s - 3*f.b^3*r - f.b^2*f.c*s) * hf

lemma norm (f : Form) (r s : ℤ) :
    (f.S r s)^2 - f.disc*(f.T r s)^2 = f.A^3*(f.H r s)^3 := by
  rw [← mul_pow, hess]
  unfold S T
  ring

lemma transfer (hf : f.good) (hA : f.A ≠ 0) (r s : ℤ) :
    (f.T r s - f.J*f.F r s)^2 = f.a^2 * ((f.H r s)^3 + f.disc * (f.F r s)^2) := by
  apply mul_left_cancel₀ (pow_ne_zero 3 hA)
  linear_combination
    f.a^2 * f.norm r s +
    (f.A^3*f.F r s - f.J*f.T r s + f.a*f.S r s) * cubic hf r s +
    (f.A^3*(f.F r s)^2 - (f.T r s)^2) * square hf

lemma T_eq (f : Form) (r s : ℤ) :
    f.T r s = s * (3 * f.A * f.H r s + 4 * f.disc * s^2) := by
  unfold T
  linear_combination -3*s * f.hess r s

/-- The initial representative has the distinguished direction (1,0). -/
theorem lift {x Y d D : ℤ} (hD : D ≠ 0) (hc : IsCoprime Y D)
    (he : x^2 = Y^3 + d * D^2) :
    ∃ f : Form, f.good ∧ f.a = D ∧ f.A = Y ∧ f.J = x ∧ f.disc = d := by
  have h₂ : IsCoprime (D^2) Y := hc.symm.pow_left
  obtain ⟨l,m,hm⟩ := h₂
  let b := m*x
  let t := -l*x
  have hbt : b*Y = x + D^2*t := by
    unfold b t
    linear_combination x*hm
  have hd : D^2 ∣ b^2-Y := by
    apply (IsCoprime.pow_right (n:=2) (IsCoprime.pow_left (m:=2) hc.symm)).dvd_of_dvd_mul_right
    refine ⟨d + t*(b*Y+x),?_⟩
    linear_combination he + (b*Y+x)*hbt
  obtain ⟨w,hw⟩ := hd
  let f : Form := ⟨D,b,D*w,b*w-2*t,D*t⟩
  have hg : f.good := by dsimp [f,good]; ring
  have hA : f.A = Y := by dsimp [f,A]; linear_combination hw
  have hJ : f.J = x := by rw [J,hA]; dsimp [f]; linear_combination hbt
  refine ⟨f,hg,rfl,hA,hJ,?_⟩
  have hh := square hg
  rw [hA,hJ] at hh
  change x^2 = Y^3 + f.disc * D^2 at hh
  apply mul_right_cancel₀ (pow_ne_zero 2 hD)
  linear_combination he - hh

end Form
end SquareSmall
