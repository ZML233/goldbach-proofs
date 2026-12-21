import Conjectures.Goldbach.FcxSquareSum.PositiveForm

/-
SPDX-License-Identifier: Apache-2.0
Common height test and the four lines modulo three.
Adapted from FcxSquareLarge.EndBound and EndLines.
-/
namespace PositiveGrid
open SquareSmall
open EndGrid (Witness Limit)
variable {z D n u v r s i j : ℤ} {f g : Form}

namespace Input

lemma upper_T (hi : Input z D f) (u v M : ℤ) (hm : f.A^3 ≤ M) (hn : z*D^2 ≤ M) :
    (f.T u v)^2 ≤ 2*D^2*|f.H u v|^3 + 6*M*(f.F u v)^2 := by
  have ht := Form.transfer hi.good hi.hA u v
  rw [hi.ha] at ht
  have hx : f.J^2+f.disc*D^2 ≤ 3*M := by
    rw [Form.square hi.good,hi.ha,hi.hd]
    linarith only [hm,hn]
  have hh : f.H u v ^ 3 ≤ |f.H u v|^3 := by rw [← abs_pow]; exact le_abs_self _
  linarith only [ht,sq_nonneg (f.T u v-2*f.J*f.F u v),
    mul_le_mul_of_nonneg_left hh (sq_nonneg D),
    mul_le_mul_of_nonneg_right hx (sq_nonneg (f.F u v))]

lemma positive (hi : Input z D f) (hn : n ∣ v) (hv : v ≠ 0)
    (hs : Limit false z D n (f.F u v) (f.H u v)) : False := by
  have hz := hi.hz
  obtain ⟨M,hm,hM,hu,hslice⟩ := hi.heights
  have h : z^2*v^6 ≤ (f.T u v)^2 := by
    rw [Form.T,hi.hd]
    have hh : 0 ≤ (f.h u v)^2 * v^2 * (9*(f.h u v)^2+6*z*v^2) := by positivity
    linarith only [hh]
  have h₁ : n^6 ≤ v^6 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) (HighGrid.sq_bound hn hv) 3
  have ht := (mul_le_mul_of_nonneg_left h₁ (sq_nonneg z)).trans (h.trans (hi.upper_T u v M hm hM))
  change _ ∨ _ at hs
  rcases hs with hs|hs
  · linarith only [hs,ht,mul_le_mul_of_nonneg_right hu (sq_nonneg (f.F u v))]
  have hu : z^2*n^6-2*D^2*|f.H u v|^3 ≤ (6*(f.F u v)^2)*M := by linarith only [ht]
  by_cases hv' : z^2*n^6-2*D^2*|f.H u v|^3 ≤ 0
  · have hh : (z^2*n^6-2*D^2*|f.H u v|^3)^3 ≤ 0 := by
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv'
    exact (not_lt_of_ge (hh.trans (by positivity))) hs
  have hh := pow_le_pow_left₀ (le_of_not_ge hv') hu 3
  rw [mul_pow] at hh
  exact (not_lt_of_ge (hh.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hslice (by positivity)))) hs

lemma forbid (hi : Input z D f) (hd : (u*s-v*r)^2 = 1)
    (hw : Witness false z D n (f.move u v r s) i j) (hn : n ∣ v*i+s*j) : False := by
  obtain ⟨hc,hne,hs⟩ := hw
  rw [Form.move_F,Form.move_H hi.good hd] at hs
  have hv : v*i+s*j ≠ 0 := by
    have hu := coprime_transform hd hc
    intro h
    rw [h] at hu
    rw [Form.move_F,h] at hne
    have hD := hi.hD
    rcases Int.isUnit_iff.mp (hu.isUnit_of_dvd (dvd_zero _)) with he|he <;>
      simp [Form.F,he,hi.ha,abs_of_pos hD] at hne
  exact hi.positive hn hv hs

end Input

lemma ordinary (h : Solves z D g) (hw : Witness false z D n g i j)
    (hm : Modular z D n (g.F i j) (g.H i j)) : False := by
  obtain ⟨f,u,v,r,s,hi,hd,rfl⟩ := h
  rw [Form.move_F,Form.move_H hi.good hd] at hm
  exact hi.forbid hd hw (hi.divide hm)

open EndGrid (Track)
variable {z D u v r s a b : ℤ} {f g : Form}

lemma Input.four (hi : Input z D f) (hz : 3 ∣ z) (hc : IsCoprime u v)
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

lemma input_line (hi : Input z D f) (hz : 3 ∣ z) (hd : (u*s-v*r)^2=1)
    (hw : Track false z D (f.move u v r s) a b) (hab : a = 1 ∨ b = 1)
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

lemma four_lines (h : Solves z D g) (hz : 3 ∣ z)
    (h₁ : Track false z D g 1 0) (h₂ : Track false z D g 0 1)
    (h₃ : Track false z D g 1 1) (h₄ : Track false z D g 1 (-1)) : False := by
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

end PositiveGrid
