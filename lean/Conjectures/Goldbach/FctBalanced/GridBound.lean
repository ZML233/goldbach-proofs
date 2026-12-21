import Conjectures.Goldbach.FctBalanced.GridMod

/-
SPDX-License-Identifier: Apache-2.0
Transferring the absolute height bound to directions in the congruence
lattice. The second estimate retains the dependence on the height.
-/
namespace HighGrid
open SquareSmall

def Small (neg : Bool) (z D n F H : ℤ) :=
  if neg then 2^202*|H|^3 < z^3*n^6
  else 2*D^2*|H|^3+4*2^202*F^2 < z^2*n^6

def Narrow (D n F H l r : ℤ) :=
  0 < H ∧ 0 ≤ l ∧ 4*D^2*H < l^2*n^2 ∧ 8*r*F^2 < H^2*n^2

variable {n v : ℤ}

lemma sq_bound (hn : n ∣ v) (hv : v ≠ 0) : n^2 ≤ v^2 := by
  rw [← sq_abs,← sq_abs v]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hn hv

namespace Input
variable {neg : Bool} {z D u l r : ℤ} {f : Form}

lemma upper_T (hi : Input neg z D f) (u v : ℤ) :
    (f.T u v)^2 ≤ 2*D^2*|f.H u v|^3 + 4*f.A^3*(f.F u v)^2 := by
  have ht := Form.transfer hi.good hi.hA u v
  rw [hi.ha] at ht
  have hx : f.J^2+f.disc*D^2 ≤ 2*f.A^3 := by
    rw [Form.square hi.good,hi.ha,hi.hd]
    have hpos : 0 < f.A^3 := pow_pos hi.pos _
    split
    · linarith only [hpos,mul_nonneg hi.hz.le (sq_nonneg D)]
    linarith only [hi.twice]
  have hh : f.H u v ^ 3 ≤ |f.H u v|^3 := by rw [← abs_pow]; exact le_abs_self _
  linarith only [ht,sq_nonneg (f.T u v-2*f.J*f.F u v),
    mul_le_mul_of_nonneg_left hh (sq_nonneg D),
    mul_le_mul_of_nonneg_right hx (sq_nonneg (f.F u v))]

lemma negative (hi : Input true z D f) (u v : ℤ) :
    z^3*v^6 ≤ 2^202*|f.H u v|^3 := by
  have h := f.hess u v
  rw [hi.hd,ite_eq_left rfl] at h
  have hv : z*v^2 ≤ f.A*|f.H u v| :=
    le_trans (show z*v^2 ≤ f.A*f.H u v by linarith only [h,sq_nonneg (f.h u v)])
      (mul_le_mul_of_nonneg_left (le_abs_self _) hi.pos.le)
  have hz := hi.hz
  have h₁ := pow_le_pow_left₀ (by positivity) hv 3
  linarith only [h₁,mul_le_mul_of_nonneg_right hi.roof (show 0 ≤ |f.H u v|^3 by positivity)]

lemma positive (hi : Input false z D f) (u v : ℤ) :
    z^2*v^6 ≤ 2*D^2*|f.H u v|^3+4*2^202*(f.F u v)^2 := by
  have hz := hi.hz
  have h : z^2*v^6 ≤ (f.T u v)^2 := by
    rw [Form.T,hi.hd,ite_eq_right (by decide)]
    have hh : 0 ≤ (f.h u v)^2 * v^2 * (9*(f.h u v)^2+6*z*v^2) := by positivity
    linarith only [hh]
  linarith only [h,hi.upper_T u v,mul_le_mul_of_nonneg_right hi.roof (sq_nonneg (f.F u v))]

lemma small_absurd (hi : Input neg z D f) (hw : Witness neg z D n f u v)
    (hs : Small neg z D n (f.F u v) (f.H u v)) : False := by
  obtain ⟨hn,hv⟩ := hi.denominator hw
  have hz := hi.hz
  have h : n^6 ≤ v^6 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) (sq_bound hn hv) 3
  cases neg
  · exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left h (sq_nonneg z)).trans (hi.positive u v))) hs
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left h (pow_pos hz 3).le).trans (hi.negative u v))) hs

lemma narrow_T (hi : Input neg z D f) (hw : Witness neg z D n f u v)
    (hs : Narrow D n (f.F u v) (f.H u v) l r) (hl : l ≤ f.A) (hr : f.A ≤ r) :
    (f.T u v)^2 < v^2*(f.A*f.H u v)^2 := by
  obtain ⟨hH,hl₀,h₁,h₂⟩ := hs
  obtain ⟨hn,hv⟩ := hi.denominator hw
  have h₃ := hi.upper_T u v
  rw [abs_of_pos hH] at h₃
  have h₄ := h₁.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl₀ hl 2) (sq_nonneg n))
  have h₅ : 8*f.A*(f.F u v)^2 < (f.H u v)^2*n^2 := by
    linarith only [h₂,mul_le_mul_of_nonneg_right hr (sq_nonneg (f.F u v))]
  linarith only [h₃,mul_lt_mul_of_pos_right h₄ (sq_pos_of_pos hH),
    mul_lt_mul_of_pos_right h₅ (sq_pos_of_pos hi.pos),
    mul_le_mul_of_nonneg_right (sq_bound hn hv) (sq_nonneg (f.A*f.H u v))]

lemma narrow_side (hi : Input neg z D f) (hw : Witness neg z D n f u v)
    (hs : Narrow D n (f.F u v) (f.H u v) l r) (hl : l ≤ f.A) (hr : f.A ≤ r) :
    (f.h u v)^2 < -f.disc*v^2 := by
  have h := hi.narrow_T hw hs hl hr
  rw [Form.T_eq,mul_pow] at h
  by_contra! hle
  have he : 0 ≤ f.A*f.H u v := (mul_pos hi.pos hs.1).le
  have ht : f.A*f.H u v ≤ 3*f.A*f.H u v+4*f.disc*v^2 := by
    linarith only [hle,f.hess u v]
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he ht 2) (sq_nonneg v))) h

end Input
end HighGrid
