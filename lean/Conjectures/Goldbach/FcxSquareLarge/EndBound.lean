import Conjectures.Goldbach.FcxSquareLarge.EndMod

/-
SPDX-License-Identifier: Apache-2.0
The height estimate on a single direction uses the better of the
absolute height bound and the bound from the imbalanced region.
-/
namespace EndGrid
open SquareSmall

def Limit (neg : Bool) (z D n F H : ℤ) :=
  if neg then
    2^210*|H|^3 < z^3*n^6 ∨ 16*(z*D^2)^4*|H|^9 < (z*n^2)^9
  else
    2*D^2*|H|^3+6*2^210*F^2 < z^2*n^6 ∨
      (6*F^2)^3*16*(z*D^2)^4 < (z^2*n^6-2*D^2*|H|^3)^3

def Witness (neg : Bool) (z D n : ℤ) (g : Form) (i j : ℤ) :=
  IsCoprime i j ∧ |g.F i j| ≠ D ∧ Limit neg z D n (g.F i j) (g.H i j)

variable {neg : Bool} {z D n u v r s i j : ℤ} {f g : Form}

namespace Input

lemma upper_T (hi : Input neg z D f) (u v : ℤ) :
    (f.T u v)^2 ≤ 2*D^2*|f.H u v|^3 + 6*f.A^3*(f.F u v)^2 := by
  have ht := Form.transfer hi.good hi.hA u v
  rw [hi.ha] at ht
  have hx : f.J^2+f.disc*D^2 ≤ 3*f.A^3 := by
    rw [Form.square hi.good,hi.ha,hi.hd]
    have hpos : 0 < f.A^3 := pow_pos hi.pos _
    split
    · linarith only [hpos,mul_nonneg hi.hz.le (sq_nonneg D)]
    linarith only [hi.range]
  have hh : f.H u v ^ 3 ≤ |f.H u v|^3 := by rw [← abs_pow]; exact le_abs_self _
  linarith only [ht,sq_nonneg (f.T u v-2*f.J*f.F u v),
    mul_le_mul_of_nonneg_left hh (sq_nonneg D),
    mul_le_mul_of_nonneg_right hx (sq_nonneg (f.F u v))]

lemma negative (hi : Input true z D f) (hn : n ∣ v) (hv : v ≠ 0)
    (hs : Limit true z D n (f.F u v) (f.H u v)) : False := by
  have h := f.hess u v
  rw [hi.hd,ite_eq_left rfl] at h
  have hz := hi.hz
  have ha := hi.pos
  have hm : z*n^2 ≤ f.A*|f.H u v| := by
    have h₁ := mul_le_mul_of_nonneg_left (HighGrid.sq_bound hn hv) hz.le
    have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (f.H u v)) ha.le
    linarith only [h₁,h₂,h,sq_nonneg (f.h u v)]
  change _ ∨ _ at hs
  rcases hs with hs|hs
  · have ht := pow_le_pow_left₀ (by positivity) hm 3
    rw [mul_pow,mul_pow,← pow_mul] at ht
    exact (not_lt_of_ge (ht.trans
      (mul_le_mul_of_nonneg_right hi.roof (by positivity)))) hs
  have ht := pow_le_pow_left₀ (by positivity) hm 9
  rw [mul_pow f.A] at ht
  exact (not_lt_of_ge (ht.trans
    (mul_le_mul_of_nonneg_right hi.slice (by positivity)))) hs

lemma positive (hi : Input false z D f) (hn : n ∣ v) (hv : v ≠ 0)
    (hs : Limit false z D n (f.F u v) (f.H u v)) : False := by
  have hz := hi.hz
  have ha := hi.pos
  have h : z^2*v^6 ≤ (f.T u v)^2 := by
    rw [Form.T,hi.hd,ite_eq_right (by decide)]
    have hh : 0 ≤ (f.h u v)^2 * v^2 * (9*(f.h u v)^2+6*z*v^2) := by positivity
    linarith only [hh]
  have h₁ : n^6 ≤ v^6 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) (HighGrid.sq_bound hn hv) 3
  have ht := (mul_le_mul_of_nonneg_left h₁ (sq_nonneg z)).trans (h.trans (hi.upper_T u v))
  change _ ∨ _ at hs
  rcases hs with hs|hs
  · linarith only [hs,ht,mul_le_mul_of_nonneg_right hi.roof (sq_nonneg (f.F u v))]
  have hu : z^2*n^6-2*D^2*|f.H u v|^3 ≤ (6*(f.F u v)^2)*f.A^3 := by linarith only [ht]
  by_cases hv' : z^2*n^6-2*D^2*|f.H u v|^3 ≤ 0
  · have hh : (z^2*n^6-2*D^2*|f.H u v|^3)^3 ≤ 0 := by
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv'
    exact (not_lt_of_ge (hh.trans (by positivity))) hs
  have hh := pow_le_pow_left₀ (le_of_not_ge hv') hu 3
  rw [mul_pow,← pow_mul] at hh
  exact (not_lt_of_ge (hh.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hi.slice (by positivity)))) hs

lemma forbid (hi : Input neg z D f) (hd : (u*s-v*r)^2 = 1)
    (hw : Witness neg z D n (f.move u v r s) i j) (hn : n ∣ v*i+s*j) : False := by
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
  cases neg
  · exact hi.positive hn hv hs
  exact hi.negative hn hv hs

end Input

lemma ordinary (h : Solves neg z D g) (hw : Witness neg z D n g i j)
    (hm : Modular z D n (g.F i j) (g.H i j)) : False := by
  obtain ⟨f,u,v,r,s,hi,hd,rfl⟩ := h
  rw [Form.move_F,Form.move_H hi.good hd] at hm
  exact hi.forbid hd hw (hi.divide hm)

end EndGrid
