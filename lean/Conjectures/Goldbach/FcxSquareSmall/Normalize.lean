import Conjectures.Goldbach.FcxSquareSmall.Least

/-
SPDX-License-Identifier: Apache-2.0
A reduced integral basis for either sign of the Hessian determinant.
-/

namespace SquareSmall.Form

def normal (g : Form) : Prop :=
  (0 < g.a ∧ 0 ≤ g.b ∧ 2*g.b ≤ g.a) ∨
  (g.a = 0 ∧ 0 < g.b ∧ 0 ≤ g.c ∧ g.c ≤ g.b)

variable {f : Form} {u v r s z : ℤ}

lemma Q_neg (f : Form) (z u v : ℤ) : f.Q z (-u) (-v) = f.Q z u v := by
  unfold Q h
  ring

lemma F_neg (f : Form) (u v : ℤ) : f.F (-u) (-v) = - f.F u v := by
  unfold F
  ring

lemma polar_neg (f : Form) (u v r s : ℤ) :
    f.polar u v (-r) (-s) = - f.polar u v r s := by
  unfold polar
  ring

lemma polar_neg' (f : Form) (u v r s : ℤ) :
    f.polar (-u) (-v) r s = f.polar u v r s := by
  unfold polar
  ring

lemma normal_pos (ha : 0 < f.F u v) (hd : (u*s-v*r)^2 = 1) :
    ∃ R S : ℤ, (u*S-v*R)^2 = 1 ∧ (f.move u v R S).normal := by
  obtain ⟨t,hb⟩ := centered (f.polar u v r s) ha
  let R := r+t*u
  let S := s+t*v
  have hd' : (u*S-v*R)^2 = 1 := by unfold R S; linear_combination hd
  have hb' : 2*|f.polar u v R S| ≤ f.F u v := by rwa [show f.polar u v R S = _ from
    f.polar_shift u v r s t]
  rcases le_total 0 (f.polar u v R S) with h|h
  · rw [abs_of_nonneg h] at hb'
    exact ⟨R,S,hd',Or.inl ⟨ha,h,hb'⟩⟩
  refine ⟨-R,-S,by linear_combination hd',Or.inl ⟨ha,?_,?_⟩⟩
  · rw [show (f.move u v (-R) (-S)).b = _ from f.polar_neg u v R S]
    omega
  rw [abs_of_nonpos h] at hb'
  rwa [show (f.move u v (-R) (-S)).b = _ from f.polar_neg u v R S]

lemma normal_zero (z : ℤ) (ha : f.F u v = 0) (hb : 0 < f.polar u v r s)
    (hd : (u*s-v*r)^2 = 1) :
    ∃ U V R S : ℤ, (U*S-V*R)^2 = 1 ∧ (f.move U V R S).normal ∧ f.Q z U V = f.Q z u v := by
  obtain ⟨t,hc⟩ := centered (f.polar r s u v) (mul_pos (by decide : (0:ℤ)<2) hb)
  let R := r+t*u
  let S := s+t*v
  have hd' : (u*S-v*R)^2 = 1 := by unfold R S; linear_combination hd
  have hb' : f.polar u v R S = f.polar u v r s := by simp [R,S,polar_shift,ha]
  have hc' : |f.polar R S u v| ≤ f.polar u v R S := by
    rw [hb',show f.polar R S u v = _ from f.polar_shift' u v r s t,ha,mul_zero,add_zero,
      show 2*t*f.polar u v r s=t*(2*f.polar u v r s) by ring]
    exact (mul_le_mul_iff_right₀ (by decide : (0:ℤ)<2)).mp hc
  rw [← hb'] at hb
  rcases le_total 0 (f.polar R S u v) with h|h
  · rw [abs_of_nonneg h] at hc'
    exact ⟨u,v,R,S,hd',Or.inr ⟨ha,hb,h,hc'⟩,rfl⟩
  rw [abs_of_nonpos h] at hc'
  refine ⟨-u,-v,R,S,by linear_combination hd',Or.inr ?_,Q_neg ..⟩
  simp only [move,polar_neg',polar_neg,F_neg,ha,neg_zero]
  exact ⟨trivial,hb,by omega,hc'⟩

lemma normalize (z : ℤ) (hf : f.good) (hn : f.disc ≠ 0) (hd : u*s-v*r = 1) :
    ∃ U V R S : ℤ, (U*S-V*R)^2 = 1 ∧ (f.move U V R S).normal ∧ f.Q z U V = f.Q z u v := by
  have hd' : (u*s-v*r)^2 = 1 := by rw [hd]; norm_num
  rcases lt_trichotomy 0 (f.F u v) with ha|ha|ha
  · obtain ⟨R,S,h₁,h₂⟩ := normal_pos ha hd'
    exact ⟨u,v,R,S,h₁,h₂,rfl⟩
  · have hb : f.polar u v r s ≠ 0 := by
      intro h
      let g := f.move u v r s
      have hg : g.good := move_good hf hd'
      have hg₁ : g.a = 0 := ha.symm
      have hg₂ : g.b = 0 := h
      have hg₃ : g.B = 0 := by
        rw [good,hg₁,hg₂] at hg
        omega
      have hn' : g.disc ≠ 0 := (move_disc hf hd').symm ▸ hn
      exact hn' (by simp [disc,A,hg₁,hg₂,hg₃])
    rcases lt_or_gt_of_ne hb with h|h
    · exact normal_zero z ha.symm (show 0 < f.polar u v (-r) (-s) by rw [polar_neg]; omega)
        (by linear_combination hd')
    exact normal_zero z ha.symm h hd'
  obtain ⟨R,S,h₁,h₂⟩ := normal_pos (show 0 < f.F (-u) (-v) by rw [F_neg]; omega)
    (r:=r) (s:=s) (by linear_combination hd')
  exact ⟨-u,-v,R,S,h₁,h₂,Q_neg ..⟩

theorem reduced (hf : f.good) (hA : f.A ≠ 0) (hn : f.disc ≠ 0) (hz : 0 < z) :
    ∃ u v r s : ℤ, (u*s-v*r)^2 = 1 ∧ (f.move u v r s).normal ∧
      0 < f.Q z u v ∧ 3*(f.Q z u v)^2 ≤ 4*z*f.A^2 := by
  obtain ⟨u,v,r,s,hd,hq,hb⟩ := small_column hA hz
  obtain ⟨U,V,R,S,h₁,h₂,h₃⟩ := normalize z hf hn hd
  exact ⟨U,V,R,S,h₁,h₂,by rwa [h₃],by rwa [h₃]⟩

end SquareSmall.Form
