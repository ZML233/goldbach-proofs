import Conjectures.Goldbach.FcxSquareSmall.Move

/-
SPDX-License-Identifier: Apache-2.0
A shortest primitive column for the positive majorant of the Hessian.
-/

namespace SquareSmall

lemma centered (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ∃ t : ℤ, 2*|x+t*y| ≤ y := by
  have h₀ := Int.emod_nonneg x hy.ne'
  have h₁ := Int.emod_lt_of_pos x hy
  have h₂ := Int.emod_add_mul_ediv x y
  by_cases h : 2*(x % y) ≤ y
  · refine ⟨-(x/y),?_⟩
    rw [show x + -(x/y)*y = x % y by linear_combination -h₂]
    rw [abs_of_nonneg h₀]; exact h
  refine ⟨-(x/y)-1,?_⟩
  rw [show x + (-(x/y)-1)*y = x % y-y by linear_combination -h₂]
  rw [abs_of_neg (by omega)]; omega

namespace Form

def Q (f : Form) (z u v : ℤ) := (f.h u v)^2 + z*v^2

variable {f : Form} {z : ℤ}

lemma Q_pos (hA : f.A ≠ 0) (hz : 0 < z) {u v : ℤ}
    (huv : u ≠ 0 ∨ v ≠ 0) : 0 < f.Q z u v := by
  unfold Q
  by_cases hv : v = 0
  · simp only [h,hv,mul_zero,add_zero,ne_eq] at *
    have hu : u ≠ 0 := huv.resolve_right (by simp)
    positivity
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)

lemma minimal (hA : f.A ≠ 0) (hz : 0 < z) :
    ∃ u v : ℤ, 0 < f.Q z u v ∧ IsCoprime u v ∧
      ∀ r s : ℤ, r ≠ 0 ∨ s ≠ 0 → f.Q z u v ≤ f.Q z r s := by
  classical
  let P (n : ℕ) := ∃ u v : ℤ, 0 < f.Q z u v ∧ f.Q z u v = n
  have he : ∃ n, P n := by
    have h₁ := Q_pos hA hz (u:=1) (v:=0) (Or.inl one_ne_zero)
    exact ⟨(f.Q z 1 0).toNat,1,0,h₁,by omega⟩
  obtain ⟨u,v,hq,huv⟩ := Nat.find_spec he
  have hl (r s : ℤ) (h : 0 < f.Q z r s) : f.Q z u v ≤ f.Q z r s := by
    have hn : Nat.find he ≤ (f.Q z r s).toNat :=
      Nat.find_min' he ⟨r,s,h,by omega⟩
    omega
  refine ⟨u,v,hq,?_,fun r s hh => hl _ _ (Q_pos hA hz hh)⟩
  rw [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one]
  let g := u.gcd v
  change g = 1
  obtain ⟨r,hr⟩ := Int.gcd_dvd_left u v
  obtain ⟨s,hs⟩ := Int.gcd_dvd_right u v
  have hmul : f.Q z u v = (g:ℤ)^2 * f.Q z r s := by
    change u = (g:ℤ)*r at hr
    change v = (g:ℤ)*s at hs
    rw [hr,hs]
    unfold Q h
    ring
  have hg : (g:ℤ) ≠ 0 := by
    intro hx
    rw [hx] at hmul
    norm_num at hmul
    omega
  have hrs : 0 < f.Q z r s :=
    pos_of_mul_pos_right (hmul ▸ hq : 0 < (g:ℤ)^2 * f.Q z r s) (sq_nonneg _)
  by_contra hne
  have h₂ : 1 < (g:ℤ)^2 := by nlinarith [show (2:ℤ) ≤ g by omega]
  have hlt := mul_lt_mul_of_pos_right h₂ hrs
  linarith only [hl r s hrs,hmul,hlt]

lemma small_column (hA : f.A ≠ 0) (hz : 0 < z) :
    ∃ u v r s : ℤ, u*s-v*r=1 ∧ 0 < f.Q z u v ∧
      3*(f.Q z u v)^2 ≤ 4*z*f.A^2 := by
  obtain ⟨u,v,hq,hc,hl⟩ := minimal hA hz
  obtain ⟨s,r,hdet⟩ := hc
  have hd : u*s - v*(-r) = 1 := by linear_combination hdet
  let beta := f.h u v * f.h (-r) s + z*v*s
  obtain ⟨t,ht⟩ := centered beta hq
  let R := -r+t*u
  let S := s+t*v
  have hd' : u*S - v*R = 1 := by unfold R S; linear_combination hd
  refine ⟨u,v,R,S,hd',hq,?_⟩
  have hh := hl R S (by
    by_contra! h
    rw [h.1,h.2] at hd'
    norm_num at hd')
  let b := f.h u v*f.h R S+z*v*S
  have hb : 2*|b| ≤ f.Q z u v := by
    rw [show b=beta+t*f.Q z u v by unfold b beta R S Q h; ring]
    exact ht
  have hi : f.Q z u v * f.Q z R S - b^2 = z*f.A^2 := by
    calc
      _ = z*f.A^2 * (u*S-v*R)^2 := by unfold Q b h; ring
      _ = z*f.A^2 := by rw [hd']; ring
  have h₁ := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,sq_abs] at h₁
  linarith only [hi,h₁,mul_le_mul_of_nonneg_left hh hq.le]

end Form
end SquareSmall
