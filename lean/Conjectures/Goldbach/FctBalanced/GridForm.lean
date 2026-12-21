import Conjectures.Goldbach.FcxSquareSmall.ZeroFullp

/-
SPDX-License-Identifier: Apache-2.0
Reduction of a cubic above a large positive Hessian value.
Adapted from FcxSquareSmall.Reduced under Apache-2.0.
-/

namespace HighGrid
open SquareSmall

structure Input (neg : Bool) (z D : ℤ) (f : Form) : Prop where
  good : f.good
  hd : f.disc = if neg then -z else z
  ha : f.a = D
  hz : 0 < z
  hD : 0 < D
  hA : f.A ≠ 0
  cop : IsCoprime f.A f.disc
  cpA : IsCoprime D f.A
  cpJ : IsCoprime D f.J
  pow : ∃ k : ℕ, D = z^k ∧ 0 < k
  pos : 0 < f.A
  floor : 76000 ≤ f.A
  roof : f.A^3 ≤ 2^202
  twice : 2*(z*D^2) ≤ f.A^3
  large : 2*(z*D^2)^4 ≤ f.A^9

def Solves (neg : Bool) (z D : ℤ) (g : Form) : Prop :=
  ∃ (f : Form) (u v r s : ℤ), Input neg z D f ∧ (u*s-v*r)^2 = 1 ∧ g = f.move u v r s

namespace Input
variable {neg : Bool} {z D : ℤ} {f : Form}

lemma range (hi : Input neg z D f) : z*D^2 ≤ f.A^3 := by
  linarith only [hi.twice, pow_pos hi.pos 3]

lemma active_three (hi : Input neg z D f) (ht : 3 ∣ z) (u v : ℤ) : 3 ∣ f.F u v := by
  have hd : 3 ∣ f.disc := by rw [hi.hd]; split <;> simp [ht]
  obtain ⟨k,hk,hp⟩ := hi.pow
  have hD : 3 ∣ f.a := by rw [hi.ha,hk]; exact dvd_pow ht hp.ne'
  have hc := hi.cop.symm.of_isCoprime_of_dvd_left hd
  apply (hc.pow_right (n:=3)).dvd_of_dvd_mul_left
  rw [Form.cubic hi.good]
  refine dvd_add (dvd_mul_of_dvd_left hD _) (dvd_mul_of_dvd_right ?_ _)
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd _)) _

private lemma coeff_A (hi : Input neg z D f) (u v : ℤ)
    (hb : 3*(f.Q z u v)^2 ≤ 4*z*f.A^2) : 3*(f.H u v)^2 ≤ 4*z := by
  have hh : (f.A*f.H u v)^2 ≤ (f.Q z u v)^2 := by
    rw [Form.hess,hi.hd,Form.Q]
    split
    · apply le_of_eq
      ring
    have hz := hi.hz
    linarith only [show 0 ≤ z*(f.h u v)^2*v^2 by positivity]
  rw [mul_pow] at hh
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hi.hA)).mp
  linarith only [hb,hh]

private lemma coeff_negative {g : Form} (hg : g.good) (hd : g.disc = -z)
    (hz : 0 < z) (ha : 0 < g.A) (hb : 3*g.A^2 ≤ 4*z) : 3*g.a^2 ≤ 4*g.A := by
  have h := Form.square hg
  rw [hd] at h
  apply (mul_le_mul_iff_left₀ hz).mp
  linarith only [mul_le_mul_of_nonneg_right hb ha.le,h,sq_nonneg g.J]

private lemma bounds_ST (hi : Input false z D f) (u v : ℤ) :
    (f.S u v)^2 ≤ 2*(f.Q z u v)^3 ∧ z*(f.T u v)^2 ≤ 2*(f.Q z u v)^3 := by
  have h := hi.hz
  rw [Form.S,Form.T,hi.hd,Form.Q,ite_eq_right (by decide)]
  constructor
  · have h₁ : 0 ≤ ((f.h u v)^2-z*v^2)^2*((f.h u v)^2+2*z*v^2) := by positivity
    linarith only [h₁]
  have h₂ : 0 ≤ ((f.h u v)^2-z*v^2)^2*(2*(f.h u v)^2+z*v^2) := by positivity
  linarith only [h₂]

private lemma coeff_positive (hi : Input false z D f) (u v : ℤ)
    (hq : 0 < f.Q z u v) (hb : 3*(f.Q z u v)^2 ≤ 4*z*f.A^2) :
    3*(f.F u v)^4 ≤ 1024*z := by
  have hz := hi.hz
  have ha := hi.pos
  have ha' : 0 < f.A^3 := by positivity
  obtain ⟨hs,ht⟩ := hi.bounds_ST u v
  have hx : f.J^2 ≤ 2*f.A^3 := by
    rw [Form.square hi.good,hi.ha,hi.hd,ite_eq_right (by decide)]
    linarith only [hi.range]
  have h₁ : z*f.A^3*(f.F u v)^2 ≤ 12*(f.Q z u v)^3 := by
    apply (mul_le_mul_iff_left₀ ha').mp
    have he : (f.A^3*f.F u v)^2 ≤ 2*D^2*(f.S u v)^2+2*f.J^2*(f.T u v)^2 := by
      rw [Form.cubic hi.good,hi.ha]
      linarith only [sq_nonneg (D*f.S u v-f.J*f.T u v)]
    linarith only [mul_le_mul_of_nonneg_left he hz.le,
      mul_le_mul_of_nonneg_right hi.range (sq_nonneg (f.S u v)),
      mul_le_mul_of_nonneg_right hx (show 0 ≤ z*(f.T u v)^2 by positivity),
      mul_le_mul_of_nonneg_left ht ha'.le,mul_le_mul_of_nonneg_left hs ha'.le]
  have h₂ : f.A*(f.F u v)^2 ≤ 16*f.Q z u v := by
    apply (mul_le_mul_iff_left₀ (show 0 < z*f.A^2 by positivity)).mp
    linarith only [h₁,mul_le_mul_of_nonneg_right hb hq.le]
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hi.hA)).mp
  linarith only [h₃,hb]

theorem reduce (hi : Input neg z D f) :
    ∃ g : Form, Reduced neg z g ∧ Solves neg z D g := by
  have hn : f.disc ≠ 0 := by rw [hi.hd]; have := hi.hz; split <;> omega
  obtain ⟨u,v,r,s,hd,hg,hq,hb⟩ := Form.reduced hi.good hi.hA hn hi.hz
  have h₁ := Form.move_good hi.good hd
  have h₂ := (Form.move_disc hi.good hd).trans hi.hd
  have ha := Form.move_A hi.good hd
  have h₃ := hi.coeff_A u v hb
  rw [← ha] at h₃
  refine ⟨f.move u v r s,⟨h₁,h₂,hg,h₃,?_,Form.coprime_content hi.good hd hi.cop,
    fun ht => ⟨hi.active_three ht u v,hi.active_three ht r s⟩⟩,f,u,v,r,s,hi,hd,rfl⟩
  cases neg
  · exact hi.coeff_positive u v hq hb
  have hpos : 0 < (f.move u v r s).A := by
    rw [ha]
    apply pos_of_mul_pos_right _ hi.pos.le
    rw [Form.hess,hi.hd]
    simpa [Form.Q] using hq
  exact ⟨hpos,coeff_negative h₁ h₂ hi.hz hpos h₃⟩

end Input
end HighGrid
