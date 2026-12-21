import Conjectures.Goldbach.FctBalanced.GridBound

/-
SPDX-License-Identifier: Apache-2.0
On a height interval the positive discriminant needs one direction.
For the negative discriminant three directions suffice. If a solution
survives all three tests, the product of the pairings is positive.
-/
namespace HighGrid
open SquareSmall

abbrev Vector := ℤ × ℤ
def dot (g : Form) (p q : Vector) := g.mid p.1 p.2 q.1 q.2
def line (u r : ℤ) (p : Vector) := u*p.1+r*p.2
def Fit (neg : Bool) (z D : ℤ) (g : Form) (p : Vector) (l h : ℤ) :=
  ∃ n, Witness neg z D n g p.1 p.2 ∧ Narrow D n (g.F p.1 p.2) (g.H p.1 p.2) l h

def Excludes (neg : Bool) (z D : ℤ) (g : Form) (l h : ℤ) :=
  ∀ f u v r s, Input neg z D f → (u*s-v*r)^2=1 → g=f.move u v r s →
    l ≤ f.A → f.A ≤ h → False

variable {neg : Bool} {z D n u v r s i j l h : ℤ} {f g : Form} {p q t : Vector}

lemma Witness.move (hi : Input neg z D f) (hd : (u*s-v*r)^2 = 1)
    (hw : Witness neg z D n (f.move u v r s) i j) :
    Witness neg z D n f (u*i+r*j) (v*i+s*j) := by
  rw [Witness,Form.move_F,Form.move_H hi.good hd] at hw
  exact ⟨coprime_transform hd hw.1,hw.2⟩

lemma Solves.no_small (hg : Solves neg z D g) (hw : Witness neg z D n g i j)
    (hs : Small neg z D n (g.F i j) (g.H i j)) : False := by
  obtain ⟨f,u,v,r,s,hi,hd,rfl⟩ := hg
  rw [Form.move_F,Form.move_H hi.good hd] at hs
  exact hi.small_absurd (hw.move hi hd) hs

lemma Fit.side (hw : Fit neg z D (f.move u v r s) p l h)
    (hi : Input neg z D f) (hd : (u*s-v*r)^2 = 1) (hl : l ≤ f.A) (hh : f.A ≤ h) :
    (f.h (line u r p) (line v s p))^2 < -f.disc*(line v s p)^2 := by
  obtain ⟨n,hw,hs⟩ := hw
  rw [Form.move_F,Form.move_H hi.good hd] at hs
  exact hi.narrow_side (hw.move hi hd) hs hl hh

lemma Fit.single (hw : Fit false z D g p l h) : Excludes false z D g l h := by
  rintro f u v r s hi hd rfl hl hh
  have hs := hw.side hi hd hl hh
  rw [hi.hd,ite_eq_right (by decide)] at hs
  linarith only [hs,sq_nonneg (f.h (line u r p) (line v s p)),
    mul_nonneg hi.hz.le (sq_nonneg (line v s p))]

lemma mixed (hf : f.good) (hd : (u*s-v*r)^2 = 1) (p q : Vector) :
    f.A*dot (f.move u v r s) p q =
      f.h (line u r p) (line v s p)*f.h (line u r q) (line v s q) -
        f.disc*line v s p*line v s q := by
  rw [dot,Form.mid,Form.move_A hf hd,Form.move_C hf hd]
  simp only [Form.move,Form.H,Form.mid,Form.h,Form.disc,line]
  ring

private lemma pole_pair {a b c d k : ℤ} (h₁ : a^2 < -k*b^2) (h₂ : c^2 < -k*d^2) :
    0 < (a*c-k*b*d)*(b*d) := by
  have hd : d ≠ 0 := by rintro rfl; simp at h₂; linarith [sq_nonneg c]
  linarith only [mul_lt_mul_of_pos_right h₁ (sq_pos_of_ne_zero hd),
    mul_le_mul_of_nonneg_right h₂.le (sq_nonneg b),sq_nonneg (a*d+c*b)]

lemma Fit.pair (hp : Fit true z D (f.move u v r s) p l h)
    (hq : Fit true z D (f.move u v r s) q l h)
    (hi : Input true z D f) (hd : (u*s-v*r)^2 = 1) (hl : l ≤ f.A) (hh : f.A ≤ h) :
    0 < dot (f.move u v r s) p q*(line v s p*line v s q) := by
  apply pos_of_mul_pos_right _ hi.pos.le
  rw [← mul_assoc,mixed hi.good hd]
  exact pole_pair (hp.side hi hd hl hh) (hq.side hi hd hl hh)

lemma Fit.triple (hp : Fit true z D g p l h) (hq : Fit true z D g q l h)
    (ht : Fit true z D g t l h) (hb : dot g p q*dot g q t*dot g t p ≤ 0) :
    Excludes true z D g l h := by
  rintro f u v r s hi hd he hl hh
  subst g
  have hh₁ := hp.pair hq hi hd hl hh
  have hh₂ := hq.pair ht hi hd hl hh
  have hh₃ := ht.pair hp hi hd hl hh
  have ht' := mul_nonpos_of_nonpos_of_nonneg hb
    (sq_nonneg (line v s p*line v s q*line v s t))
  linarith only [mul_pos (mul_pos hh₁ hh₂) hh₃,ht']

end HighGrid
