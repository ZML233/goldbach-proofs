import Conjectures.Goldbach.FcxSquareSmall.Rapid

/-
SPDX-License-Identifier: Apache-2.0
The image modulo 9 of a binary cubic with binomial coefficients.
-/

namespace SquareSmall.Verify

variable {neg : Bool} {z D : ℕ} {g : Form} {x : Raw}

private lemma third (a : ℤ) :
    ∃ i k : ℤ, (i = 0 ∨ i = 1 ∨ i = -1) ∧ a = i + 3*k := by
  rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h|h|h
  · exact ⟨0,a/3,by omega,by omega⟩
  · exact ⟨1,a/3,by omega,by omega⟩
  exact ⟨-1,a/3+1,by omega,by omega⟩

private lemma periodic (g : Form) (i j k l : ℤ) :
    g.F i j ≡ g.F (i+3*k) (j+3*l) [ZMOD 9] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨g.a*(i^2*k+3*i*k^2+3*k^3) +
      g.b*(i^2*l+2*i*k*j+6*i*k*l+3*k^2*j+9*k^2*l) +
      g.c*(j^2*k+2*j*l*i+6*j*l*k+3*l^2*i+9*l^2*k) +
      g.e*(j^2*l+3*j*l^2+3*l^3),?_⟩
  unfold Form.F
  ring

private lemma image (hr : Represents neg z (↑D) g) :
    (D^2 % 9 = 0) ∨ D^2 % 9 = g.a.natAbs^2 % 9 ∨ D^2 % 9 = g.e.natAbs^2 % 9 ∨
    D^2 % 9 = (g.a+3*g.b+3*g.c+g.e).natAbs^2 % 9 ∨
    D^2 % 9 = (g.a-3*g.b+3*g.c-g.e).natAbs^2 % 9 := by
  have hdir : ∃ r s : ℤ, (g.F r s)^2 = (D:ℤ)^2 := by
    obtain ⟨f,u,v,r,s,hi,hd,rfl⟩ := hr
    refine ⟨s,-v,?_⟩
    rw [Form.move_F,show u*s+r*(-v)=u*s-v*r by ring,show v*s+s*(-v)=0 by ring]
    simp only [Form.F,hi.ha,mul_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    rw [mul_pow,← pow_mul,mul_comm (3:ℕ),pow_mul,hd]
    ring
  obtain ⟨r,s,hr⟩ := hdir
  obtain ⟨i,k,hi,rfl⟩ := third r
  obtain ⟨j,l,hj,rfl⟩ := third s
  have he := ((periodic g i j k l).pow 2).symm
  rw [hr] at he
  have aux (u : ℤ) (h : (g.F i j)^2 = u^2) : D^2 % 9 = u.natAbs^2 % 9 := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.natCast_pow,Int.natCast_pow,Int.natAbs_sq,← h]
    exact he
  rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj <;> subst i j
  · left
    simpa using aux 0 (by unfold Form.F; ring)
  · exact Or.inr (Or.inr (Or.inl (aux _ (by unfold Form.F; ring))))
  · exact Or.inr (Or.inr (Or.inl (aux _ (by unfold Form.F; ring))))
  · exact Or.inr (Or.inl (aux _ (by unfold Form.F; ring)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (aux _ (by unfold Form.F; ring)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (aux _ (by unfold Form.F; ring)))))
  · exact Or.inr (Or.inl (aux _ (by unfold Form.F; ring)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (aux _ (by unfold Form.F; ring)))))
  exact Or.inr (Or.inr (Or.inr (Or.inl (aux _ (by unfold Form.F; ring)))))

def Raw.nine (x : Raw) (z : ℕ) : Bool :=
  if z ≤ 2123 then true else
  let d := z^10 % 9
  d == 0 || d == x.a^2 % 9 || d == (delta x.t x.w)^2 % 9 ||
    d == (delta (x.a+3*x.b+3*x.p+x.t) (3*x.q+x.w))^2 % 9 ||
    d == (delta (x.a+3*x.p+x.w) (3*x.b+3*x.q+x.t))^2 % 9

lemma Raw.Fits.nine_ok (hf : x.Fits g) {k : ℕ} (hk : k ∈ indices z)
    (hr : Represents neg z (↑(z^k:ℕ)) g) : x.nine z = true := by
  by_cases hz : z ≤ 2123
  · rw [Raw.nine,ite_eq_left hz]
  have h₅ : k = 5 := by simpa [indices,lt_of_not_ge hz] using hk
  subst k
  have hp : g.a+3*g.b+3*g.c+g.e =
      ((x.a+3*x.b+3*x.p+x.t:ℕ):ℤ) - (↑(3*x.q+x.w:ℕ):ℤ) := by
    rw [hf.a,hf.b,hf.c,hf.e]; push_cast; ring
  have hm : g.a-3*g.b+3*g.c-g.e =
      ((x.a+3*x.p+x.w:ℕ):ℤ) - (↑(3*x.b+3*x.q+x.t:ℕ):ℤ) := by
    rw [hf.a,hf.b,hf.c,hf.e]; push_cast; ring
  have hh := image hr
  rw [← pow_mul] at hh
  rw [Raw.nine,ite_eq_right hz]
  simp only [delta_eq hf.e,delta_eq hp,delta_eq hm,Bool.or_eq_true,beq_iff_eq,or_assoc]
  rw [← show g.a.natAbs = x.a by rw [hf.a,Int.natAbs_natCast]]
  exact hh

end SquareSmall.Verify
