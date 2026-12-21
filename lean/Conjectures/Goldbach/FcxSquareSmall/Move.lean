import Conjectures.Goldbach.FcxSquareSmall.Cubic

/-
SPDX-License-Identifier: Apache-2.0
Integral changes of basis and the quadratic covariant.
-/

namespace SquareSmall

lemma coprime_transform {u v r s i j : ℤ} (hd : (u*s-v*r)^2 = 1) (hc : IsCoprime i j) :
    IsCoprime (u*i+r*j) (v*i+s*j) := by
  obtain ⟨k,l,h⟩ := hc
  refine ⟨(u*s-v*r)*(k*s-l*v),(u*s-v*r)*(l*u-k*r),?_⟩
  linear_combination (u*s-v*r)^2 * h + hd

namespace Form

def polar (f : Form) (u v r s : ℤ) :=
  f.a*u^2*r + f.b*(2*u*v*r+u^2*s) + f.c*(2*u*v*s+v^2*r) + f.e*v^2*s

def mid (f : Form) (u v r s : ℤ) := f.A*u*r + f.B*(u*s+v*r) + f.C*v*s

def move (f : Form) (u v r s : ℤ) : Form where
  a := f.F u v
  b := f.polar u v r s
  c := f.polar r s u v
  e := f.F r s
  B := f.mid u v r s

variable {f : Form} {u v r s : ℤ}

lemma polar_shift (f : Form) (u v r s t : ℤ) :
    f.polar u v (r+t*u) (s+t*v) = f.polar u v r s + t*f.F u v := by
  unfold F polar
  ring

lemma polar_shift' (f : Form) (u v r s t : ℤ) :
    f.polar (r+t*u) (s+t*v) u v =
      f.polar r s u v + 2*t*f.polar u v r s + t^2*f.F u v := by
  unfold F polar
  ring

lemma move_F (f : Form) (u v r s i j : ℤ) :
    (f.move u v r s).F i j = f.F (u*i+r*j) (v*i+s*j) := by
  simp only [move,F,polar]
  ring

lemma move_good (hf : f.good) (hd : (u*s-v*r)^2 = 1) : (f.move u v r s).good := by
  have hh : 2*(u*s-v*r)^2*f.mid u v r s =
      f.polar u v r s*f.polar r s u v - f.F u v*f.F r s := by
    unfold good at hf
    unfold F polar mid A C
    linear_combination (u*s-v*r)^2 * (u*s+v*r) * hf
  rw [hd,mul_one] at hh
  exact hh

lemma move_A (hf : f.good) (hd : (u*s-v*r)^2 = 1) :
    (f.move u v r s).A = f.H u v := by
  have hh : (f.move u v r s).A = (u*s-v*r)^2 * f.H u v := by
    unfold good at hf
    simp only [A,move,polar,H,F,C]
    linear_combination -u*v*(u*s-v*r)^2 * hf
  rw [hd,one_mul] at hh
  exact hh

lemma move_C (hf : f.good) (hd : (u*s-v*r)^2 = 1) :
    (f.move u v r s).C = f.H r s := by
  have hh := move_A hf (show (r*v-s*u)^2 = 1 by linear_combination hd)
  change f.polar r s u v ^ 2 - f.F r s * f.polar u v r s = _ at hh
  change f.polar r s u v ^ 2 - f.polar u v r s * f.F r s = _
  rwa [mul_comm _ (f.F r s)]

lemma move_disc (hf : f.good) (hd : (u*s-v*r)^2 = 1) :
    (f.move u v r s).disc = f.disc := by
  rw [disc,move_A hf hd,move_C hf hd]
  change f.mid u v r s ^ 2 - _ = _
  unfold H mid disc
  linear_combination (f.B^2-f.A*f.C) * hd

lemma move_H (hf : f.good) (hd : (u*s-v*r)^2 = 1) (i j : ℤ) :
    (f.move u v r s).H i j = f.H (u*i+r*j) (v*i+s*j) := by
  rw [H, move_A hf hd, move_C hf hd]
  simp only [move,H,mid]
  ring

lemma first (hf : f.good) (hd : (u*s-v*r)^2 = 1) :
    (f.move u v r s).H s (-v) = f.A := by
  rw [move_H hf hd,show u*s+r*(-v) = u*s-v*r by ring,show v*s+s*(-v)=0 by ring]
  simp [H,hd]

lemma coprime_content (hf : f.good) (hd : (u*s-v*r)^2 = 1) (hc : IsCoprime f.A f.disc) :
    let g := f.move u v r s
    Nat.gcd (Nat.gcd g.A.natAbs g.B.natAbs) g.C.natAbs = 1 := by
  let g := f.move u v r s
  let m := Nat.gcd (Nat.gcd g.A.natAbs g.B.natAbs) g.C.natAbs
  have h₁ : (m:ℤ) ∣ g.A := by
    have : m ∣ g.A.natAbs := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    exact Int.natCast_dvd.mpr this
  have h₂ : (m:ℤ) ∣ g.B := by
    have : m ∣ g.B.natAbs := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd.mpr this
  have h₃ : (m:ℤ) ∣ g.C := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have ha : (m:ℤ) ∣ f.A := by
    rw [← first hf hd]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left h₁ _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₂ _) _) _))
      (dvd_mul_of_dvd_left h₃ _)
  have hb : (m:ℤ) ∣ f.disc := by
    rw [← move_disc hf hd]
    exact dvd_sub (dvd_pow h₂ (by decide : (2:ℕ) ≠ 0)) (dvd_mul_of_dvd_left h₁ _)
  have := Int.isUnit_iff.mp (hc.isUnit_of_dvd' ha hb)
  change m = 1
  omega

end Form
end SquareSmall
