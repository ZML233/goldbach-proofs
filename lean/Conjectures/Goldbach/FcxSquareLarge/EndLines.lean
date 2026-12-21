import Conjectures.Goldbach.FcxSquareLarge.EndBound

/-
SPDX-License-Identifier: Apache-2.0
The four projective lines over the field of three elements. When the
discriminant has just one factor of three, a direction congruent to
the horizontal line retains the extra factor in the modulus.
-/
namespace EndGrid
open SquareSmall

def Track (neg : Bool) (z D : ℤ) (g : Form) (a b : ℤ) : Prop :=
  ¬3 ∣ g.H a b → 9 ∣ g.F a b →
    ∃ i j n, Witness neg z D n g i j ∧ 3 ∣ a*j-b*i ∧ 3*n ∣ D ∧
      3*n ∣ g.F i j ∧ IsCoprime n (g.H i j)

variable {neg : Bool} {z D u v r s a b : ℤ} {f g : Form}

lemma Input.four (hi : Input neg z D f) (hz : 3 ∣ z) (hc : IsCoprime u v)
    (hv : 3 ∣ v) : (¬3 ∣ f.H u v) ∧ 9 ∣ f.F u v := by
  have ha : IsCoprime 3 f.A := hi.cpA.of_isCoprime_of_dvd_left
    ((by decide : (3:ℤ) ∣ 9).trans (hi.nine hz))
  have hu := hc.symm.of_isCoprime_of_dvd_left hv
  constructor
  · intro h
    have ht : 3 ∣ f.A*u^2 := by
      rw [Form.H,show f.A*u^2+2*f.B*u*v+f.C*v^2=f.A*u^2+(2*f.B*u+f.C*v)*v by ring] at h
      exact (dvd_add_left (dvd_mul_of_dvd_right hv _)).mp h
    have hm := (ha.mul_right (hu.pow_right : IsCoprime 3 (u^2))).isUnit_of_dvd ht
    rw [Int.isUnit_iff] at hm
    omega
  obtain ⟨k,hk⟩ := hi.nine hz
  obtain ⟨w,rfl⟩ := hv
  rw [Form.F,hi.ha,hk]
  exact ⟨k*u^3+f.b*u^2*w+3*f.c*u*w^2+3*f.e*w^3,by ring⟩

lemma input_line (hi : Input neg z D f) (hz : 3 ∣ z) (hd : (u*s-v*r)^2=1)
    (hw : Track neg z D (f.move u v r s) a b) (hab : a = 1 ∨ b = 1)
    (ht : 3 ∣ v*a+s*b) : False := by
  have hc : IsCoprime a b := by
    rcases hab with rfl|rfl
    · exact isCoprime_one_left
    exact isCoprime_one_right
  have hf := hi.four hz (coprime_transform hd hc) ht
  obtain ⟨i,j,n,hw',hp,hn,hF,hH⟩ := hw
    (by rw [Form.move_H hi.good hd]; exact hf.1)
    (by rw [Form.move_F]; exact hf.2)
  have hv : 3 ∣ v*i+s*j := by
    rcases hab with rfl|rfl
    · rw [show v*i+s*j=(v*1+s*b)*i+s*(1*j-b*i) by ring]
      exact dvd_add (dvd_mul_of_dvd_left ht _) (dvd_mul_of_dvd_right hp _)
    rw [show v*i+s*j=(v*a+s*1)*j-v*(a*j-1*i) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ht _) (dvd_mul_of_dvd_right hp _)
  rw [Form.move_F] at hF
  rw [Form.move_H hi.good hd] at hH
  exact hi.forbid hd hw' (hi.track hz hv hn hF hH)

lemma four_lines (h : Solves neg z D g) (hz : 3 ∣ z)
    (h₁ : Track neg z D g 1 0) (h₂ : Track neg z D g 0 1)
    (h₃ : Track neg z D g 1 1) (h₄ : Track neg z D g 1 (-1)) : False := by
  obtain ⟨f,u,v,r,s,hi,hd,rfl⟩ := h
  rcases (show 3 ∣ v ∨ 3 ∣ s ∨ 3 ∣ v+s ∨ 3 ∣ v-s by
    have hm (z : ℤ) : z % 3=0 ∨ z % 3=1 ∨ z % 3=2 := by omega
    rw [Int.dvd_iff_emod_eq_zero,Int.dvd_iff_emod_eq_zero,Int.dvd_iff_emod_eq_zero,
      Int.dvd_iff_emod_eq_zero,Int.add_emod,Int.sub_emod]
    rcases hm v with hv|hv|hv <;> rcases hm s with hs|hs|hs <;> rw [hv,hs] <;> decide) with e|e|e|e
  · exact input_line hi hz hd h₁ (.inl rfl) (by simpa)
  · exact input_line hi hz hd h₂ (.inr rfl) (by simpa)
  · exact input_line hi hz hd h₃ (.inl rfl) (by simpa)
  exact input_line hi hz hd h₄ (.inl rfl) (by simpa [sub_eq_add_neg] using e)

end EndGrid
