import Mathlib
import Conjectures.Goldbach.FctBalanced.ShortReduced

/-
SPDX-License-Identifier: Apache-2.0
The two-dimensional Hermite bound for a real linear image of the integer lattice.
-/

noncomputable section
namespace ShortGrid

structure Plane where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Plane

def det (m : Plane) := m.a*m.d-m.b*m.c
def X (m : Plane) (u v : ℤ) : ℝ := m.a*u + m.b*v
def Y (m : Plane) (u v : ℤ) : ℝ := m.c*u + m.d*v
def Q (m : Plane) (u v : ℤ) : ℝ := (m.X u v)^2+(m.Y u v)^2
def size (m : Plane) := m.a^2+m.b^2+m.c^2+m.d^2

variable {m : Plane} {u v : ℤ}

lemma coercive (m : Plane) (u v : ℤ) :
    m.det^2*((u:ℝ)^2+(v:ℝ)^2) ≤ m.size*m.Q u v := by
  have h₁ := sq_nonneg (m.a*m.X u v + m.c*m.Y u v)
  have h₂ := sq_nonneg (m.b*m.X u v + m.d*m.Y u v)
  unfold Q size det X Y at *
  linarith only [h₁,h₂]

lemma positive (hm : m.det ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0) : 0 < m.Q u v := by
  have h₁ : 0 < (u:ℝ)^2+(v:ℝ)^2 := by
    rcases huv with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by exact_mod_cast h)) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by exact_mod_cast h))
  have h₂ := (mul_pos (sq_pos_of_ne_zero hm) h₁).trans_le (m.coercive u v)
  exact pos_of_mul_pos_right h₂ (by unfold size; positivity)

lemma shortest (hm : m.det ≠ 0) :
    ∃ u v : ℤ, 0 < m.Q u v ∧ ∀ r s : ℤ, r ≠ 0 ∨ s ≠ 0 → m.Q u v ≤ m.Q r s := by
  obtain ⟨N,hN⟩ := exists_nat_gt (m.size*m.Q 1 0/m.det^2)
  let I := Finset.Icc (-(N:ℤ)) (N:ℤ)
  let points := (I ×ˢ I).filter (fun z => z.1 ≠ 0 ∨ z.2 ≠ 0)
  have mem (r s : ℤ) (hn : r ≠ 0 ∨ s ≠ 0) (h : m.Q r s ≤ m.Q 1 0) : (r,s) ∈ points := by
    have hb : (r:ℝ)^2+(s:ℝ)^2 < N := by
      apply lt_of_le_of_lt _ hN
      rw [le_div_iff₀ (sq_pos_of_ne_zero hm),mul_comm]
      exact (m.coercive r s).trans (mul_le_mul_of_nonneg_left h (by unfold size; positivity))
    have h' : r^2+s^2 < (N:ℤ) := by exact_mod_cast hb
    have h₁ := Int.le_self_sq r
    have h₂ := Int.le_self_sq s
    have h₃ := Int.le_self_sq (-r)
    have h₄ := Int.le_self_sq (-s)
    rw [neg_sq] at h₃ h₄
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (by omega),Finset.mem_Icc.mpr (by omega)⟩,hn⟩
  have h₀ := mem 1 0 (.inl one_ne_zero) le_rfl
  obtain ⟨⟨u,v⟩,huv,hmin⟩ := Finset.exists_min_image points (fun z => m.Q z.1 z.2) ⟨(1,0),h₀⟩
  refine ⟨u,v,positive hm (Finset.mem_filter.mp huv).2,?_⟩
  intro r s hn
  rcases le_total (m.Q r s) (m.Q 1 0) with h|h
  · exact hmin (r,s) (mem r s hn h)
  exact (hmin (1,0) h₀).trans h

lemma primitive (h : 0 < m.Q u v)
    (hmin : ∀ r s : ℤ, r ≠ 0 ∨ s ≠ 0 → m.Q u v ≤ m.Q r s) : IsCoprime u v := by
  rw [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one]
  let g := u.gcd v
  change g = 1
  obtain ⟨r,hr⟩ := Int.gcd_dvd_left u v
  obtain ⟨s,hs⟩ := Int.gcd_dvd_right u v
  have hmul : m.Q u v = (g:ℝ)^2 * m.Q r s := by
    change u = (g:ℤ)*r at hr
    change v = (g:ℤ)*s at hs
    rw [hr,hs]
    unfold Q X Y
    push_cast
    ring
  have hh : 0 < m.Q r s := pos_of_mul_pos_right (hmul ▸ h) (sq_nonneg _)
  have hg : g ≠ 0 := by
    intro h₀
    rw [h₀] at hmul
    simp at hmul
    exact h.ne' hmul
  have hn : r ≠ 0 ∨ s ≠ 0 := by
    by_contra! ho
    simp [ho,Q,X,Y] at hh
  by_contra hne
  have ht : 1 < (g:ℝ)^2 := by nlinarith only [show (2:ℝ) ≤ g by exact_mod_cast (show 2 ≤ g by omega)]
  linarith only [hmul,hmin r s hn,mul_lt_mul_of_pos_right ht hh]

lemma center (x : ℝ) {y : ℝ} (h : 0 < y) :
    ∃ j : ℤ, 2 * |x+j*y| ≤ y := by
  refine ⟨-round (x/y),?_⟩
  rw [Int.cast_neg,show x+ -↑(round (x/y))*y=(x/y-↑(round (x/y)))*y by
    rw [sub_mul,div_mul_cancel₀ _ h.ne']; ring,abs_mul,abs_of_pos h]
  linarith only [mul_le_mul_of_nonneg_right (abs_sub_round (x/y)) h.le]

theorem hermite (hm : m.det ≠ 0) :
    ∃ u v r s : ℤ, u*s-v*r=1 ∧ 0 < m.Q u v ∧ 3*(m.Q u v)^2 ≤ 4*m.det^2 := by
  obtain ⟨u,v,hq,hmin⟩ := shortest hm
  obtain ⟨s,r,hc⟩ := primitive hq hmin
  let b := m.X u v * m.X (-r) s + m.Y u v * m.Y (-r) s
  obtain ⟨j,hj⟩ := center b hq
  let R := -r+j*u
  let S := s+j*v
  have hdet : u*S-v*R=1 := by unfold R S; linear_combination hc
  have hn : R ≠ 0 ∨ S ≠ 0 := by
    by_contra! h
    simp [h] at hdet
  let B := m.X u v*m.X R S+m.Y u v*m.Y R S
  have hb : 2*|B| ≤ m.Q u v := by
    rw [show B=b+j*m.Q u v by unfold B b R S Q X Y; push_cast; ring]
    exact hj
  have ht : m.X u v*m.Y R S - m.Y u v*m.X R S = m.det := by
    have hd : (u:ℝ)*S-(v:ℝ)*R=1 := by exact_mod_cast hdet
    unfold X Y det
    linear_combination (m.a*m.d-m.b*m.c)*hd
  have h₁ : m.Q u v*m.Q R S-B^2=m.det^2 := by
    rw [← ht]
    unfold Q B
    ring
  have h₂ := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,sq_abs] at h₂
  refine ⟨u,v,R,S,hdet,hq,?_⟩
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (hmin R S hn) hq.le]

end Plane
end ShortGrid
end

/-
SPDX-License-Identifier: Apache-2.0
A positive discriminant permits two real linear factors with opposite product.
Their natural scaling also controls the cubic, for every size of the summands.
-/
noncomputable section
namespace ShortGrid
open SquareSmall

private lemma cube_root (x : ℝ) : ∃ t : ℝ, t^3=x := by
  by_cases h : 0 ≤ x
  · exact ⟨_,Real.rpow_inv_natCast_pow h (by decide : (3:ℕ) ≠ 0)⟩
  obtain ⟨t,ht⟩ : ∃ t : ℝ, t^3 = -x :=
    ⟨_,Real.rpow_inv_natCast_pow (by linarith : 0 ≤ -x) (by decide : (3:ℕ) ≠ 0)⟩
  exact ⟨-t,by linarith⟩

def frame (A B r p q : ℝ) : Plane :=
  ⟨p*A/A,p*(B+r)/A,q*A/A,q*(B-r)/A⟩

variable {f : Form} {z D : ℤ} {r p q : ℝ}

lemma frame_X (hA : f.A ≠ 0) (u v : ℤ) :
    (f.A:ℝ) * (frame f.A f.B r p q).X u v = p*((f.h u v:ℝ)+r*v) := by
  have ha : (f.A:ℝ) ≠ 0 := by exact_mod_cast hA
  unfold frame Plane.X Form.h
  dsimp
  push_cast
  field_simp
  ring

lemma frame_Y (hA : f.A ≠ 0) (u v : ℤ) :
    (f.A:ℝ) * (frame f.A f.B r p q).Y u v = q*((f.h u v:ℝ)-r*v) := by
  have ha : (f.A:ℝ) ≠ 0 := by exact_mod_cast hA
  unfold frame Plane.Y Form.h
  dsimp
  push_cast
  field_simp
  ring

private lemma addition {r a j h v z₀ : ℝ}
    (hp : p^3=r*a+j) (hq : q^3=r*a-j) (hr : r^2=z₀) :
    (p*(h+r*v))^3 + (q*(h-r*v))^3 =
      2*r*(a*(h*(h^2+3*z₀*v^2))+j*(v*(3*h^2+z₀*v^2))) := by
  rw [mul_pow,mul_pow,hp,hq,← hr]
  ring

structure Splits (f : Form) (r : ℝ) (m : Plane) : Prop where
  det : m.det=2*r
  hess : ∀ u v, m.X u v*m.Y u v= - (f.H u v:ℝ)
  sum : ∀ u v, (m.X u v)^3+(m.Y u v)^3=2*r*(f.F u v:ℝ)

theorem diagonal (hf : f.good) (ha : f.A ≠ 0) (hr : r^2=(f.disc:ℝ)) :
    ∃ m, Splits f r m := by
  obtain ⟨p,hp⟩ := cube_root (r*f.a+f.J)
  obtain ⟨q,hq⟩ := cube_root (r*f.a-f.J)
  have hA : (f.A:ℝ) ≠ 0 := by exact_mod_cast ha
  have ht : (f.J:ℝ)^2=(f.A:ℝ)^3+(f.disc:ℝ)*(f.a:ℝ)^2 := by
    exact_mod_cast Form.square hf
  have hpq : p*q= -(f.A:ℝ) := by
    apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd (3:ℕ))).injective
    change (p*q)^3=(-(f.A:ℝ))^3
    rw [mul_pow,hp,hq]
    rw [← hr] at ht
    linarith only [ht]
  let m := frame f.A f.B r p q
  refine ⟨m,?_,?_,?_⟩
  · unfold m frame Plane.det
    dsimp
    field_simp
    linear_combination -2*r*hpq
  · intro u v
    have h : (f.A:ℝ)*(f.H u v:ℝ)=(f.h u v:ℝ)^2-(f.disc:ℝ)*(v:ℝ)^2 := by
      exact_mod_cast f.hess u v
    apply mul_left_cancel₀ (pow_ne_zero 2 hA)
    rw [show (f.A:ℝ)^2 * (m.X u v * m.Y u v) =
      ((f.A:ℝ)*m.X u v)*((f.A:ℝ)*m.Y u v) by ring]
    unfold m
    rw [frame_X ha,frame_Y ha]
    rw [← hr] at h
    linear_combination ((f.h u v:ℝ)^2-r^2*(v:ℝ)^2)*hpq + (f.A:ℝ)*h
  intro u v
  have hc : (f.A:ℝ)^3 * (f.F u v:ℝ) =
      (f.a:ℝ)*(f.S u v:ℝ)+(f.J:ℝ)*(f.T u v:ℝ) := by exact_mod_cast Form.cubic hf u v
  apply mul_left_cancel₀ (pow_ne_zero 3 hA)
  rw [mul_add,← mul_pow,← mul_pow]
  unfold m
  rw [frame_X ha,frame_Y ha,addition hp hq hr]
  unfold Form.S Form.T at hc
  push_cast at hc
  linear_combination -2*r*hc

end ShortGrid
end

/-
SPDX-License-Identifier: Apache-2.0
Apply reduction in the real frame. The sign choices and the column
shear are those of FcxSquareSmall.Normalize.
-/
namespace ShortGrid
open SquareSmall SquareSmall.Form
variable {f : Form} {u v r s z D : ℤ}

lemma opposite (m : Plane) (u v : ℤ) : m.Q (-u) (-v) = m.Q u v := by
  unfold Plane.Q Plane.X Plane.Y
  push_cast
  ring

lemma normal_homogeneous (m : Plane) (ha : f.F u v = 0) (hb : 0 < f.polar u v r s)
    (hd : (u*s-v*r)^2 = 1) :
    ∃ U V R S : ℤ, (U*S-V*R)^2 = 1 ∧ (f.move U V R S).normal ∧ m.Q U V = m.Q u v := by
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
  refine ⟨-u,-v,R,S,by linear_combination hd',Or.inr ?_,opposite ..⟩
  simp only [move,polar_neg',polar_neg,F_neg,ha,neg_zero]
  exact ⟨trivial,hb,by omega,hc'⟩

lemma normal_form (m : Plane) (hf : f.good) (hn : f.disc ≠ 0) (hd : u*s-v*r = 1) :
    ∃ U V R S : ℤ, (U*S-V*R)^2 = 1 ∧ (f.move U V R S).normal ∧ m.Q U V = m.Q u v := by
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
    · exact normal_homogeneous m ha.symm (show 0 < f.polar u v (-r) (-s) by rw [polar_neg]; omega)
        (by linear_combination hd')
    exact normal_homogeneous m ha.symm h hd'
  obtain ⟨R,S,h₁,h₂⟩ := normal_pos (show 0 < f.F (-u) (-v) by rw [F_neg]; omega)
    (r:=r) (s:=s) (by linear_combination hd')
  exact ⟨-u,-v,R,S,h₁,h₂,opposite ..⟩

lemma column_bounds {m : Plane} {t : ℝ} (hs : Splits f t m)
    (hz : t^2 = (z:ℝ)) (ht : 0 < t) (h : 3*(m.Q u v)^2 ≤ 4*m.det^2) :
    3*(f.H u v)^2 ≤ 4*z ∧ 27*(f.F u v)^4 ≤ 256*z := by
  rw [hs.det] at h
  let X := m.X u v
  let Y := m.Y u v
  have h₀ : 0 < (z:ℝ) := hz ▸ sq_pos_of_pos ht
  have h₁ : 3*(X^2+Y^2)^2 ≤ 16*(z:ℝ) := by
    rw [← hz]
    change 3*(X^2+Y^2)^2 ≤ _ at h
    linarith only [h]
  constructor
  · have h₂ : (f.H u v:ℝ)^2=(X*Y)^2 := by rw [hs.hess,neg_sq]
    have h₃ : 3*(f.H u v:ℝ)^2 ≤ 4*z := by
      rw [h₂]
      linarith only [h₁,sq_nonneg (X^2-Y^2)]
    exact_mod_cast h₃
  have h₂ : 4*(z:ℝ)*(f.F u v:ℝ)^2 ≤ (X^2+Y^2)^3 := by
    rw [← hz,show 4*t^2*(f.F u v:ℝ)^2=(2*t*(f.F u v:ℝ))^2 by ring,← hs.sum]
    change (X^3+Y^3)^2 ≤ _
    have hn : 0 ≤ (X*Y)^2*(2*X^2+2*Y^2+(X-Y)^2) := by positivity
    linarith only [hn]
  have h₃ : 3*(f.F u v:ℝ)^2 ≤ 4*(X^2+Y^2) := by
    apply (mul_le_mul_iff_right₀ h₀).mp
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ X^2+Y^2 by positivity)]
  have h₄ : 27*(f.F u v:ℝ)^4 ≤ 256*(z:ℝ) := by
    linarith only [pow_le_pow_left₀ (by positivity) h₃ 2,h₁]
  exact_mod_cast h₄

theorem scaled (hi : Initial false z D f) :
    ∃ g : Form, Reduced false z g ∧ Represents false z D g := by
  have hz := hi.hz
  have he : f.disc = z := hi.hd
  let t := Real.sqrt (z:ℝ)
  have ht : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast hz)
  have ht₂ : t^2=(z:ℝ) := Real.sq_sqrt (by positivity)
  obtain ⟨m,hm⟩ := diagonal (r:=t) hi.good hi.hA (by rw [he];exact ht₂)
  obtain ⟨u,v,r,s,hd,_,hb⟩ := Plane.hermite (m:=m) (by rw [hm.det]; positivity)
  obtain ⟨U,V,R,S,hd',hg,hq⟩ := normal_form m hi.good (by omega) hd
  rw [← hq] at hb
  obtain ⟨ha,h₁⟩ := column_bounds hm ht₂ ht hb
  rw [← move_A hi.good hd'] at ha
  refine ⟨f.move U V R S,⟨move_good hi.good hd',(move_disc hi.good hd').trans hi.hd,
    hg,ha,h₁,coprime_content hi.good hd' hi.cop,
    fun h => ⟨hi.active_three h U V,hi.active_three h R S⟩⟩,f,U,V,R,S,hi,hd',rfl⟩

end ShortGrid
