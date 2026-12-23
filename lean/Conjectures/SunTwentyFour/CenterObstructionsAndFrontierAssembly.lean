import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat

/-
The leading-coefficient obstruction is proved by finite differences, three
interpolation identities for the norm, and the isotropic line in three
coordinates modulo three. For the second obstruction a Gram identity clears
both linear systems, leaving a primitive integral quartic modulo 121.
The counting argument treats every power of sixteen by a single geometric
majorant. All arguments concern the frozen Sun twenty-four task.
-/

namespace Centers24
noncomputable section


def Whole (a : ℚ) : Prop := ∃ z : ℤ, a = z

lemma whole_iff (q : ℚ) : Whole q ↔ q.den = 1 := by
  constructor
  · rintro ⟨z,rfl⟩; exact Rat.den_intCast _
  · intro h; exact ⟨q.num, (Rat.intCast_num_of_den_eq_one h).symm⟩

lemma whole_square {x : ℚ} (h : Whole (x^2)) : Whole x := by
  rw [whole_iff,Rat.den_pow] at h
  rw [whole_iff]
  nlinarith

lemma den_dvd {x : ℚ} {n : ℕ} (h : Whole ((n : ℚ)*x)) : x.den ∣ n := by
  obtain ⟨v,hv⟩ := h
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hq : (n : ℚ)*x.num = (v : ℚ)*x.den := by
    apply (div_eq_iff hx).mp
    rw [mul_div_assoc, Rat.num_div_den, hv]
  have hz : (n : ℤ)*x.num = v*x.den := by exact_mod_cast hq
  have hn := congrArg Int.natAbs hz
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hn
  exact x.reduced.symm.dvd_of_dvd_mul_right (hn.symm ▸ Nat.dvd_mul_left _ _)

lemma whole_beta {x : ℚ} {n : ℕ} (h : Whole ((n : ℚ)*x^4))
    (hfree : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ n) : Whole x := by
  have hdiv := den_dvd h
  rw [Rat.den_pow] at hdiv
  rw [whole_iff]
  by_contra hne
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
  exact hfree p hp ((pow_dvd_pow_of_dvd hpd 4).trans hdiv)

structure Quad where
  f : ℚ
  s : ℚ
  l : ℚ
  c : ℚ

def val (P : Quad) (x : ℚ) := P.f * x^4 + P.s * x^2 + P.l*x + P.c

def IntVal (P : Quad) := ∀ n : ℤ, Whole (val P n)

lemma whole_prev (P : Quad) (z : ℤ)
    (h1 : Whole (val P ((z+1 : ℤ) : ℚ)))
    (h2 : Whole (val P ((z+2 : ℤ) : ℚ)))
    (h3 : Whole (val P ((z+3 : ℤ) : ℚ)))
    (h4 : Whole (val P ((z+4 : ℤ) : ℚ)))
    (h5 : Whole (val P ((z+5 : ℤ) : ℚ))) : Whole (val P z) := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  obtain ⟨c,hc⟩ := h3
  obtain ⟨d,hd⟩ := h4
  obtain ⟨e,he⟩ := h5
  refine ⟨5*a - 10*b + 10*c - 5*d + e,?_⟩
  push_cast
  rw [← ha,← hb,← hc,← hd,← he]
  push_cast
  unfold val
  ring

lemma whole_all (P : Quad) (s : ℤ) (h : ∀ n : ℤ, s ≤ n → Whole (val P n)) :
    IntVal P := by
  have aux (k : ℕ) : ∀ n : ℤ, s ≤ n + k → Whole (val P n) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro n hn
      exact whole_prev P n (ih _ (by omega)) (ih _ (by omega)) (ih _ (by omega))
        (ih _ (by omega)) (ih _ (by omega))
  exact fun n => aux (s-n).toNat n (by omega)

lemma int_coeff {P : Quad} (h : IntVal P) :
    Whole (12 * P.f) ∧ Whole (2*(P.f+P.s)) ∧ Whole P.c := by
  obtain ⟨a,ha⟩ := h 0
  obtain ⟨b,hb⟩ := h 1
  obtain ⟨c,hc⟩ := h (-1)
  obtain ⟨d,hd⟩ := h 2
  norm_num [val] at ha hb hc hd
  refine ⟨⟨d-3*b-c+3*a,?_⟩,⟨b+c-2*a,?_⟩,⟨a,ha⟩⟩ <;>
    push_cast <;> rw [← hb,← hc,← ha]
  · rw [← hd]; ring
  · ring


end
end Centers24

namespace Centers24
noncomputable section


def Norms (P Q R T : Quad) (N β : ℚ) : Prop :=
  ∀ z : ℚ, (val P z)^2 + (val Q z)^2 + (val R z)^2 + (val T z)^2 =
    N * (z^2 + β)^4

def cross (P : Quad) (a : ℚ) := 8*P.f*val P a + (2*(P.f+P.s))^2

section
variable {P Q R T : Quad} {N β : ℚ}

set_option maxHeartbeats 1600000 in
lemma leading (h : Norms P Q R T N β) :
    P.f^2 + Q.f^2 + R.f^2 + T.f^2 = N := by
  have q := h
  unfold Norms val at q
  linear_combination
    1/576 * q 0 - 1/720 * q 1 - 1/720 * q (-1) + 1/1440 * q 2 + 1/1440 * q (-2)
      - 1/5040 * q 3 - 1/5040 * q (-3) + 1/40320 * q 4 + 1/40320 * q (-4)

set_option maxHeartbeats 1600000 in
lemma orth0 (h : Norms P Q R T N β) :
    cross P 0 + cross Q 0 + cross R 0 + cross T 0 = 4*N*(6*β^2+4*β+1) := by
  unfold cross val
  unfold Norms val at h
  linear_combination
    61/36 * h 0 - 6/5 * h 1 - 6/5 * h (-1) + 2/5 * h 2 + 2/5 * h (-2)
      - 16/315 * h 3 - 16/315 * h (-3) + 1/280 * h 4 + 1/280 * h (-4)

set_option maxHeartbeats 1600000 in
lemma orth1 (h : Norms P Q R T N β) :
    cross P 1 + cross Q 1 + cross R 1 + cross T 1 = 4*N*(6*β^2+8*β+3) := by
  unfold cross val
  unfold Norms val at h
  linear_combination
    3/2 * h 0 - 8/9 * h 1 - 109/90 * h (-1) + 17/90 * h 2 + 43/90 * h (-2)
      + 1/70 * h 3 - 3/35 * h (-3) - 1/315 * h 4 + 1/126 * h (-4)
end

lemma two_from_three (a b c : ℤ) (h : (4 : ℤ) ∣ a^2+b^2+c^2) :
    (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b ∧ (2 : ℤ) ∣ c := by
  have small : ∀ x y z : ZMod 4, x^2+y^2+z^2 = 0 →
      2*x = 0 ∧ 2*y = 0 ∧ 2*z = 0 := by decide
  have hm : ((a^2+b^2+c^2 : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at hm
  have step (v : ℤ) (hv : 2*(v : ZMod 4) = 0) : 2 ∣ v := by
    have he : (((2:ℤ)*v : ℤ) : ZMod 4) = 0 := by push_cast; exact hv
    have h4 : (4:ℤ) ∣ 2*v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
    omega
  obtain ⟨ha,hb,hc⟩ := small _ _ _ hm
  exact ⟨step a ha,step b hb,step c hc⟩

lemma four_from_three (a b c : ℤ) (h : (16 : ℤ) ∣ a^2+b^2+c^2) :
    ∃ x y z : ℤ, a=4*x ∧ b=4*y ∧ c=4*z := by
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩ := two_from_three a b c
    ((show (4:ℤ) ∣ 16 by decide).trans h)
  have h' : 4 ∣ u^2+v^2+w^2 := by
    obtain ⟨t,ht⟩ := h
    exact ⟨t,by linarith⟩
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩ := two_from_three _ _ _ h'
  exact ⟨x,y,z,by ring,by ring,by ring⟩

lemma clear_four (Q R T : Quad) (hq : IntVal Q) (hr : IntVal R) (ht : IntVal T)
    (h : Whole (Q.f^2+R.f^2+T.f^2)) :
    Whole (3*Q.f) ∧ Whole (3*R.f) ∧ Whole (3*T.f) := by
  obtain ⟨a,ha⟩ := (int_coeff hq).1
  obtain ⟨b,hb⟩ := (int_coeff hr).1
  obtain ⟨c,hc⟩ := (int_coeff ht).1
  obtain ⟨z,hz⟩ := h
  have he : (a : ℚ)^2+b^2+c^2 = 16*(9*(z : ℚ)) := by rw [← ha,← hb,← hc,← hz]; ring
  have hd : (16:ℤ) ∣ a^2+b^2+c^2 := ⟨9*z,by exact_mod_cast he⟩
  obtain ⟨u,v,w,e,f,g⟩ := four_from_three a b c hd
  subst a b c
  push_cast at ha hb hc
  exact ⟨⟨u,by linarith⟩,⟨v,by linarith⟩,⟨w,by linarith⟩⟩

end
end Centers24

namespace Centers24
noncomputable section


lemma three_iso (u v w : ZMod 3) (hz : u^2+v^2+w^2 = 0)
    (hn : ¬ (u=0 ∧ v=0 ∧ w=0)) :
    (∀ y z r : ZMod 3, u*y+v*z+w*r=0 → y^2+z^2+r^2 ≠ 1) := by
  revert u v w
  decide

lemma three_implies_zero (x y z r : ZMod 3)
    (hx : x^4+y^2+z^2+r^2=2) (hn : y^2+z^2+r^2 ≠ 1) : x = 0 := by
  revert x y z r
  decide

lemma three_inputs (a b c d : ZMod 3) (h0 : b^2=d^2) (h1 : (a+b)^2=(c+d)^2)
    (hz : b=0 ∨ a+b=0) : c^2-a^2=0 := by
  revert a b c d
  decide

lemma three_all (u v w : ZMod 3) (hz : u^2+v^2+w^2=0) (hu : 8*u = 0) :
    u=0 ∧ v=0 ∧ w=0 := by
  revert u v w
  decide

lemma three_sq (b : ZMod 3) : 2*b^4=2 ∨ 2*(1+b)^4=2 := by
  revert b
  decide

lemma z3_den {x : ℚ} {y : ℤ} (h : 3*x = y) (hv : (y : ZMod 3)=0) :
    x.den = 1 := by
  have hd : (3:ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp hv
  obtain ⟨v,rfl⟩ := hd
  push_cast at h
  exact (whole_iff x).mp ⟨v,by linarith⟩

lemma red3_total {a b c : ℚ} {u v w : ℤ} (hu : 3*a=u) (hv : 3*b=v) (hw : 3*c=w)
    (h : Whole (a^2+b^2+c^2)) : (u : ZMod 3)^2+v^2+w^2=0 := by
  obtain ⟨m,hm⟩ := h
  have hz : (u : ℚ)^2+v^2+w^2 = 9*(m : ℚ) := by rw [← hu,← hv,← hw,← hm]; ring
  have hh : u^2+v^2+w^2 = 9*m := by exact_mod_cast hz
  have hg := congrArg (Int.cast (R := ZMod 3)) hh
  push_cast at hg
  rw [hg,show (9 : ZMod 3) = 0 by decide, zero_mul]

lemma red3_dot {a b c : ℚ} {u v w y z r : ℤ} (hu : 3*a=u) (hv : 3*b=v) (hw : 3*c=w)
    (h : Whole (8*(a*y+b*z+c*r))) : (u : ZMod 3)*y+v*z+w*r=0 := by
  obtain ⟨m,hm⟩ := h
  have hz : 8*((u : ℚ)*y+v*z+w*r) = 3*(m : ℚ) := by rw [← hu,← hv,← hw,← hm]; ring
  have hh : 8*(u*y+v*z+w*r) = 3*m := by exact_mod_cast hz
  have hg := congrArg (Int.cast (R := ZMod 3)) hh
  push_cast at hg
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul] at hg
  exact (show ∀ k : ZMod 3, 8*k=0 → k=0 by decide) _ hg

lemma red3_eq {a b y : ℤ} (h : (b : ℚ)^2-a^2 = 24*(y : ℚ)) :
    (a : ZMod 3)^2=b^2 := by
  have hh : b^2-a^2 = 24*y := by exact_mod_cast h
  have hg := congrArg (Int.cast (R := ZMod 3)) hh
  push_cast at hg
  rw [show (24 : ZMod 3) = 0 by decide,zero_mul] at hg
  exact (sub_eq_zero.mp hg).symm

lemma red3_eval {a y z r β : ℤ} {N : ℕ} (hn : N % 24 = 23)
    (h : (a : ℚ)^4+y^2+z^2+r^2 = N*(β : ℚ)^4) :
    (a : ZMod 3)^4+y^2+z^2+r^2=2*(β : ZMod 3)^4 := by
  have he : a^4+y^2+z^2+r^2 = (N : ℤ)*β^4 := by exact_mod_cast h
  have hg := congrArg (Int.cast (R := ZMod 3)) he
  push_cast at hg
  have hn3 : (N : ZMod 3) = 2 := by
    change (N : ZMod 3) = ((2 : ℕ) : ZMod 3)
    rw [ZMod.natCast_eq_natCast_iff]
    change N % 3 = 2 % 3
    omega
  rwa [hn3] at hg

end
end Centers24

namespace Centers24
noncomputable section

def xp (a b : ℚ) : Quad := ⟨a^2,2*a*b,0,b^2⟩
def yp (a b c d : ℚ) : Quad :=
  ⟨(c^2-a^2)/24, (2*c*d-2*a*b)/24, 0, (d^2-b^2)/24⟩

lemma xp_val (a b s : ℚ) : val (xp a b) s = (a*s^2+b)^2 := by
  simp [xp,val]; ring

lemma yp_val (a b c d s : ℚ) :
    val (yp a b c d) s = ((c*s^2+d)^2-(a*s^2+b)^2)/24 := by
  simp [yp,val]; ring

lemma integer_ab {a b c d : ℚ} (hP : IntVal (xp a b)) (hQ : IntVal (yp a b c d)) :
    Whole a ∧ Whole b ∧ Whole c ∧ Whole d := by
  have h (z : ℤ) : Whole (a*(z : ℚ)^2+b) ∧ Whole (c*(z : ℚ)^2+d) := by
    have hp := hP z
    rw [xp_val] at hp
    refine ⟨whole_square hp, whole_square ?_⟩
    obtain ⟨x,hx⟩ := hp
    obtain ⟨y,hy⟩ := hQ z
    rw [yp_val] at hy
    exact ⟨24*y+x,by push_cast; linarith⟩
  have h0 := h 0
  have h1 := h 1
  norm_num at h0 h1
  obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := h0
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := h1
  refine ⟨⟨s-v,?_⟩,⟨v,hv⟩,⟨t-w,?_⟩,⟨w,hw⟩⟩ <;> push_cast <;> linarith

lemma integer_beta {P Q R T : Quad} {N : ℕ} {β : ℚ}
    (hf : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ N)
    (h : Norms P Q R T N β) (hp : IntVal P) (hq : IntVal Q)
    (hr : IntVal R) (ht : IntVal T) : Whole β := by
  apply whole_beta (n := N) _ hf
  obtain ⟨a,ha⟩ := hp 0
  obtain ⟨b,hb⟩ := hq 0
  obtain ⟨c,hc⟩ := hr 0
  obtain ⟨d,hd⟩ := ht 0
  refine ⟨a^2+b^2+c^2+d^2,?_⟩
  have hh := h 0
  norm_num at ha hb hc hd hh
  push_cast
  rw [← ha,← hb,← hc,← hd,hh]

lemma cross_int {P Q R T : Quad} (hp : IntVal P) (hq : IntVal Q)
    (hr : IntVal R) (ht : IntVal T) (hf : Whole P.f) (s : ℤ)
    (hc : Whole (cross P s + cross Q s + cross R s + cross T s)) :
    Whole (8*(Q.f*val Q s + R.f*val R s + T.f*val T s)) := by
  obtain ⟨m,hm⟩ := hc
  obtain ⟨f,ef⟩ := hf
  obtain ⟨v,hv⟩ := hp s
  obtain ⟨a,ha⟩ := (int_coeff hp).2.1
  obtain ⟨b,hb⟩ := (int_coeff hq).2.1
  obtain ⟨c,hc⟩ := (int_coeff hr).2.1
  obtain ⟨d,hd⟩ := (int_coeff ht).2.1
  refine ⟨m-8*f*v-a^2-b^2-c^2-d^2,?_⟩
  push_cast
  rw [← hm,← ef,← hv,← ha,← hb,← hc,← hd]
  unfold cross
  ring

lemma point_mod {a b c d : ℤ} {R T : Quad} {N : ℕ} {β : ℤ} (hn : N % 24 = 23)
    (h : Norms (xp a b) (yp a b c d) R T N β)
    (hp : IntVal (xp a b)) (hq : IntVal (yp a b c d)) (hr : IntVal R) (ht : IntVal T)
    {u v w : ℤ} (hu : 3*(yp a b c d).f=u) (hv : 3*R.f=v) (hw : 3*T.f=w)
    (hsum : (u : ZMod 3)^2+v^2+w^2=0)
    (hne : ¬ ((u : ZMod 3)=0 ∧ (v : ZMod 3)=0 ∧ (w : ZMod 3)=0))
    (s : ℤ)
    (hc : Whole (cross (xp a b) s + cross (yp a b c d) s + cross R s + cross T s)) :
    ((a : ZMod 3)*s^2+b)^2=((c : ZMod 3)*s^2+d)^2 ∧
    (2*((s : ZMod 3)^2+β)^4=2 → (a : ZMod 3)*s^2+b=0) := by
  have hf : Whole (xp a b).f := ⟨a^2,by simp [xp]⟩
  have he := cross_int hp hq hr ht hf s hc
  obtain ⟨y,hy⟩ := hq s
  obtain ⟨z,hz⟩ := hr s
  obtain ⟨r,hr'⟩ := ht s
  rw [hy,hz,hr'] at he
  have hd := red3_dot hu hv hw he
  have hs := h s
  rw [xp_val,hy,hz,hr'] at hs
  rw [yp_val] at hy
  have hm := red3_eq (a := a*s^2+b) (b := c*s^2+d) (y := y) (by push_cast; linarith)
  have hg := red3_eval (a := a*s^2+b) (β := s^2+β) (y := y) (z := z) (r := r) hn
    (by push_cast; rw [← hs]; ring)
  push_cast at hm hg
  refine ⟨hm,fun hk => ?_⟩
  rw [hk] at hg
  exact three_implies_zero _ _ _ _ hg (three_iso _ _ _ hsum hne _ _ _ hd)


lemma leading_whole {a b c d : ℚ} {R T : Quad} {N : ℕ} {β : ℚ} (hn : N % 24 = 23)
    (hf : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ N)
    (h : Norms (xp a b) (yp a b c d) R T N β)
    (hp : IntVal (xp a b)) (hq : IntVal (yp a b c d)) (hr : IntVal R) (ht : IntVal T) :
    (a^2).den=1 ∧ (((c^2-a^2)/24) : ℚ).den=1 ∧ R.f.den=1 ∧ T.f.den=1 := by
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ := integer_ab hp hq
  obtain ⟨β,rfl⟩ := integer_beta hf h hp hq hr ht
  have hx : Whole ((yp a b c d).f^2+R.f^2+T.f^2) := by
    have hl := leading h
    change ((a : ℚ)^2)^2 + _ + _ + _ = _ at hl
    refine ⟨(N : ℤ)- (a^2)^2,?_⟩
    push_cast
    linarith
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := clear_four _ _ _ hq hr ht hx
  have hsum := red3_total hu hv hw hx
  have allzero : (u : ZMod 3)=0 ∧ (v : ZMod 3)=0 ∧ (w : ZMod 3)=0 := by
    by_contra hne
    have h0 := point_mod hn h hp hq hr ht hu hv hw hsum hne 0 (by
      refine ⟨4*(N : ℤ)*(6*β^2+4*β+1),?_⟩
      push_cast
      exact orth0 h)
    have h1 := point_mod hn h hp hq hr ht hu hv hw hsum hne 1 (by
      refine ⟨4*(N : ℤ)*(6*β^2+8*β+3),?_⟩
      push_cast
      exact orth1 h)
    norm_num only [Int.cast_zero,Int.cast_one,zero_pow,one_pow,OfNat.ofNat_ne_zero,
      not_false_eq_true,mul_zero,mul_one,zero_add] at h0 h1
    have hi := three_inputs (a : ZMod 3) b c d h0.1 h1.1
      ((three_sq (β : ZMod 3)).imp h0.2 h1.2)
    have hh : 8*(u : ℚ)=(c : ℚ)^2-a^2 := by rw [← hu]; unfold yp; dsimp; ring
    have hz : 8*u=c^2-a^2 := by exact_mod_cast hh
    have hg := congrArg (Int.cast (R := ZMod 3)) hz
    push_cast at hg
    exact hne (three_all _ _ _ hsum (hg.trans hi))
  exact ⟨(whole_iff _).mp ⟨a^2,by push_cast; rfl⟩, z3_den hu allzero.1,
    z3_den hv allzero.2.1, z3_den hw allzero.2.2⟩

end
end Centers24

namespace Centers24

lemma first :
    (∀ (N : ℕ) (β a0 a1 b0 b1 z4 z2 z1 z0 w4 w2 w1 w0 : ℚ),
      N % 24 = 23 →
      (∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ N)) →
      (∀ s : ℚ,
        let x := (a0 * s ^ 2 + a1) ^ 2
        let y := ((b0 * s ^ 2 + b1) ^ 2 - x) / 24
        let z := z4 * s ^ 4 + z2 * s ^ 2 + z1 * s + z0
        let w := w4 * s ^ 4 + w2 * s ^ 2 + w1 * s + w0
        x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (N : ℚ) * (s ^ 2 + β) ^ 4) →
      (∃ S0 : ℤ, ∀ s : ℤ, S0 ≤ s →
        let sq : ℚ := (s : ℚ)
        let x := (a0 * sq ^ 2 + a1) ^ 2
        let y := ((b0 * sq ^ 2 + b1) ^ 2 - x) / 24
        let z := z4 * sq ^ 4 + z2 * sq ^ 2 + z1 * sq + z0
        let w := w4 * sq ^ 4 + w2 * sq ^ 2 + w1 * sq + w0
        x.den = 1 ∧ y.den = 1 ∧ z.den = 1 ∧ w.den = 1) →
      (a0 ^ 2).den = 1 ∧ (((b0 ^ 2 - a0 ^ 2) / 24) : ℚ).den = 1 ∧ z4.den = 1 ∧ w4.den = 1) := by
  intro N β a b c d z4 z2 z1 z0 w4 w2 w1 w0 hn hf hid hint
  let R : Quad := ⟨z4,z2,z1,z0⟩
  let T : Quad := ⟨w4,w2,w1,w0⟩
  have h : Norms (xp a b) (yp a b c d) R T N β := by
    intro s
    rw [xp_val,yp_val]
    exact hid s
  obtain ⟨S,hS⟩ := hint
  refine leading_whole (a := a) (b := b) (c := c) (d := d) (R := R) (T := T)
    hn hf h (whole_all _ S ?_) (whole_all _ S ?_) (whole_all _ S ?_) (whole_all _ S ?_)
  · intro s hs
    rw [whole_iff,xp_val]
    exact (hS s hs).1
  · intro s hs
    rw [whole_iff,yp_val]
    exact (hS s hs).2.1
  · intro s hs
    exact (whole_iff _).mpr (hS s hs).2.2.1
  · intro s hs
    exact (whole_iff _).mpr (hS s hs).2.2.2

end Centers24

namespace Centers24
noncomputable section


section
variable {R : Type} [CommRing R]

def det (w : R) := 576*(w^2+9)*(w^2+11)
def form (w a b : R) :=
  576*(w^2+10)*a^2 + (w^2+10)*(25*b-a)^2 + 48*a*(25*b-a)
def quartic (w a b : R) :=
  form w (det w*a^2+2*form w a b) (det w*b^2+2*form w a b) +
    4*det w*(form w a b)^2

lemma form_smul (w a b c : R) : form w (c*a) (c*b) = c^2*form w a b := by
  unfold form; ring

lemma quartic_smul (w a b c : R) : quartic w (c*a) (c*b) = c^4*quartic w a b := by
  unfold quartic
  rw [form_smul, mul_pow c a,mul_pow c b,
    show det w*(c^2*a^2)+2*(c^2*form w a b) = c^2*(det w*a^2+2*form w a b) by ring,
    show det w*(c^2*b^2)+2*(c^2*form w a b) = c^2*(det w*b^2+2*form w a b) by ring,
    form_smul]
  ring

lemma gram {w a b x y z : R}
    (h1 : -(x+3*y+w*z) = a)
    (h2 : -(x+3*y+w*z)+24*(x-w*y+3*z)=25*b)
    (h3 : -(w^2+9)*x-(w-3)*y+(w+3)*z=0) :
    form w a b = det w*(x^2+y^2+z^2) := by
  unfold form det
  rw [← h2, ← h1]
  linear_combination -576 * congrArg (fun t : R => t^2) h3
end

lemma lift_quartic {w a b r y u : ℚ}
    (hr : form w a b = det w*r)
    (hu : form w (a^2+2*r) (b^2+2*r) = det w*u)
    (hy : (w^2+9)/(w^2+11)*(u+4*r^2)=y^2) :
    quartic w a b = (24*(w^2+11)*det w*y)^2 := by
  unfold quartic
  rw [hr, show det w*a^2+2*(det w*r) = det w*(a^2+2*r) by ring,
    show det w*b^2+2*(det w*r) = det w*(b^2+2*r) by ring,form_smul,hu]
  have hb : w^2+11 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div,div_eq_iff hb] at hy
  calc
    _ = det w^2*(576*(w^2+11))*((w^2+9)*(u+4*r^2)) := by unfold det; ring
    _ = _ := by rw [hy]; ring

lemma scale_pair (a b : ℚ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ c : ℚ, ∃ s t : ℤ, c*a=s ∧ c*b=t ∧ (¬ (11 : ℤ) ∣ s ∨ ¬ (11 : ℤ) ∣ t) := by
  by_cases h0 : a=0
  · have hb := h.resolve_left (not_not.mpr h0)
    exact ⟨b⁻¹,0,1,by simp [h0],by simp [hb],Or.inr (by decide)⟩
  let f := b/a
  refine ⟨(f.den : ℚ)/a, f.den, f.num,?_,?_,?_⟩
  · simp [h0]
  · have hv : (f.den : ℚ) ≠ 0 := by exact_mod_cast f.den_ne_zero
    have he := (div_eq_iff hv).mp f.num_div_den
    rw [he]; unfold f; ring
  · by_contra! he
    have hs : 11 ∣ f.den := by exact_mod_cast he.1
    have ht : 11 ∣ f.num.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr he.2
    have bad := Nat.dvd_gcd ht hs
    rw [f.reduced.gcd_eq_one] at bad
    exact (by decide : ¬ 11 ∣ 1) bad

lemma reduce_quartic {w : ℤ} {a b y : ℚ}
    (h : a ≠ 0 ∨ b ≠ 0) (he : quartic (w : ℚ) a b = y^2) :
    ∃ s t z : ℤ, (¬ (11 : ℤ) ∣ s ∨ ¬ (11 : ℤ) ∣ t) ∧ quartic w s t = z^2 := by
  obtain ⟨c,s,t,hs,ht,hst⟩ := scale_pair a b h
  have hy : (c^2*y)^2 = (quartic w s t : ℤ) := by
    have hq : ((quartic w s t : ℤ) : ℚ) = quartic (w : ℚ) s t := by
      unfold quartic form det; push_cast; rfl
    rw [hq,← hs,← ht,quartic_smul,he]; ring
  obtain ⟨z,hz⟩ := whole_square (show Whole ((c^2*y)^2) from ⟨_,hy⟩)
  rw [hz] at hy
  exact ⟨s,t,z,hst,by exact_mod_cast hy.symm⟩


end
end Centers24

namespace Centers24
noncomputable section


def correction {R : Type} [CommRing R] (a b : R) :=
  10*a^4+8*a^3*b+9*a^2*b^2+2*a*b^3

lemma exact_six (a b : ZMod 121) :
    quartic 6 a b = 11 * correction a b - (a^2-b^2)^2 := by
  have expand : quartic 6 a b =
      46241963623904256*a^4 - 435719248588800*a^3*b +
      13402493998848000*a^2*b^2 - 473072371200000*a*b^3 +
      50825696976000000*b^4 := by
    unfold quartic form det
    ring
  rw [expand, show (46241963623904256 : ZMod 121) = 11*10-1 by decide,
    show (435719248588800 : ZMod 121) = -(11*8) by decide,
    show (13402493998848000 : ZMod 121) = 11*9+2 by decide,
    show (473072371200000 : ZMod 121) = -(11*2) by decide,
    show (50825696976000000 : ZMod 121) = -1 by decide]
  unfold correction
  ring

lemma obstruction11 (a b z : ℤ)
    (h : (121 : ℤ) ∣ z^2+(a^2-b^2)^2-11*correction a b) :
    (11:ℤ) ∣ a ∧ (11:ℤ) ∣ b := by
  obtain ⟨q,hq⟩ := h
  have hmod := congrArg (Int.cast (R := ZMod 11)) hq
  push_cast at hmod
  rw [show (11 : ZMod 11)=0 by decide,show (121 : ZMod 11)=0 by decide,
      zero_mul,zero_mul,sub_zero] at hmod
  have aux : ∀ x y : ZMod 11, x^2+y^2=0 → x=0 ∧ y=0 := by decide
  obtain ⟨hz,hd⟩ := aux _ _ hmod
  have dz : (11:ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z 11).mp hz
  have dd : (11:ℤ) ∣ a^2-b^2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    (by push_cast; exact hd)
  obtain ⟨k,hk⟩ := dz
  obtain ⟨r,hr⟩ := dd
  rw [hk,hr] at hq
  have hc : (11:ℤ) ∣ correction a b := ⟨k^2+r^2-q,by linarith⟩
  have hg : ((correction a b : ℤ) : ZMod 11)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
  unfold correction at hg
  push_cast at hg
  have key : ∀ x y : ZMod 11, x^2-y^2=0 → correction x y=0 → x=0 ∧ y=0 := by decide
  obtain ⟨ha,hb⟩ := key _ _ hd hg
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 11).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 11).mp hb⟩

lemma no_square (j : ℕ) (a b z : ℤ)
    (hn : ¬ (11:ℤ) ∣ a ∨ ¬ (11:ℤ) ∣ b)
    (h : quartic (6+968*(j : ℤ)) a b=z^2) : False := by
  have hm : quartic (6 + 968 * (j : ZMod 121)) (a : ZMod 121) b = (z : ZMod 121)^2 := by
    have eq := congrArg (Int.cast (R := ZMod 121)) h
    unfold quartic form det at *
    push_cast at eq
    exact eq
  rw [show (968:ZMod 121) = 0 by decide,zero_mul,add_zero,exact_six] at hm
  have hv : (121:ℤ) ∣ z^2+(a^2-b^2)^2-11*correction a b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 121).mp
    unfold correction at *
    push_cast
    rw [← hm]
    ring
  obtain ⟨ha,hb⟩ := obstruction11 _ _ _ hv
  exact hn.elim (· ha) (· hb)

lemma second (j : ℕ) :
    let w : ℚ := (6 + 968 * j : ℕ)
    ¬ ∃ (t0 t1 Y c1 c2 c3 u1 u2 u3 : ℚ),
      let r : ℚ := c1 ^ 2 + c2 ^ 2 + c3 ^ 2
      (t0 ≠ 0 ∨ t1 ≠ 0) ∧
      -(c1 + 3*c2 + w*c3) = t0 ∧
      -(c1 + 3*c2 + w*c3) + 24*(c1-w*c2+3*c3) = 25*t1 ∧
      -(w^2+9)*c1-(w-3)*c2+(w+3)*c3=0 ∧
      -(u1 + 3*u2 + w*u3) = t0^2+2*r ∧
      -(u1 + 3*u2 + w*u3) + 24*(u1-w*u2+3*u3) = 25*(t1^2+2*r) ∧
      -(w^2+9)*u1-(w-3)*u2+(w+3)*u3=0 ∧
      ((w^2+9)/(w^2+11))*(u1^2+u2^2+u3^2+4*r^2)=Y^2 := by
  dsimp only
  rintro ⟨t0,t1,Y,c1,c2,c3,u1,u2,u3,ht,h1,h2,h3,h4,h5,h6,hy⟩
  have he := lift_quartic (gram h1 h2 h3) (gram h4 h5 h6) hy
  have hw : ((6+968*j : ℕ) : ℚ) = ((6 + 968*(j : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  rw [hw] at he
  obtain ⟨a,b,z,hn,hz⟩ := reduce_quartic ht he
  exact no_square j a b z hn hz

end
end Centers24

namespace Centers24
noncomputable section


def A (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x+24*y)

lemma square_even_root {x : ℕ} (h : 2 ∣ x*x) : 2 ∣ x :=
  (Nat.prime_two.dvd_mul.mp h).elim id id

lemma reduce_square {x : ℕ} (h : IsSquare (4*x)) : IsSquare x := by
  obtain ⟨t,ht⟩ := h
  have hd : 2 ∣ t*t := by omega
  obtain ⟨u,hu⟩ := square_even_root hd
  rw [hu] at ht
  exact ⟨u,by nlinarith⟩

lemma double_square {x : ℕ} (h : IsSquare x) : IsSquare (4*x) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨2*t,by rw [ht];ring⟩

lemma first_even (x y z w n : ℕ)
    (h : 16*n=x^2+y^2+z^2+w^2) : 2 ∣ x := by
  by_contra hn
  have he : (16:ZMod 8)*n=(x : ZMod 8)^2+y^2+z^2+w^2 := by
    have hh := congrArg (Nat.cast (R := ZMod 8)) h
    push_cast at hh
    exact hh
  have hodd : x % 2 = 1 := by omega
  have hsq : (x : ZMod 8)^2=1 := by
    let k := x/2
    have hrep : x = 2*k+1 := by unfold k; omega
    rw [hrep]; push_cast
    exact (show ∀ a : ZMod 8, (2*a+1)^2=1 by decide) _
  rw [show (16:ZMod 8)=0 by decide,zero_mul,hsq] at he
  exact (show ∀ a b c : ZMod 8, (0:ZMod 8) ≠ 1+a^2+b^2+c^2 by decide) _ _ _ he

lemma divide_three (a b c : ℕ) (h : (16 : ℕ) ∣ a^2+b^2+c^2) :
    ∃ u v w : ℕ, a=4*u ∧ b=4*v ∧ c=4*w := by
  have hh : (16:ℤ) ∣ (a:ℤ)^2+b^2+c^2 := by exact_mod_cast h
  obtain ⟨u,v,w,hu,hv,hw⟩ := four_from_three a b c hh
  exact ⟨u.toNat,v.toNat,w.toNat,by omega,by omega,by omega⟩

lemma descent (n : ℕ) : A (16*n) ↔ A n := by
  constructor
  · rintro ⟨x,y,z,w,h,hzw,hx,hxy⟩
    have he := first_even _ _ _ _ _ h
    have hf : 4 ∣ x := by
      obtain ⟨t,rfl⟩ := hx
      obtain ⟨u,rfl⟩ := square_even_root he
      exact ⟨u*u,by ring⟩
    obtain ⟨a,rfl⟩ := hf
    have hd : 16 ∣ y^2+z^2+w^2 := by
      rw [show (4*a)^2=16*a^2 by ring] at h
      omega
    obtain ⟨b,c,d,rfl,rfl,rfl⟩ := divide_three y z w hd
    rw [show 4*a+24*(4*b)=4*(a+24*b) by ring] at hxy
    exact ⟨a,b,c,d,by nlinarith,by omega,reduce_square hx,reduce_square hxy⟩
  · rintro ⟨x,y,z,w,h,hzw,hx,hxy⟩
    refine ⟨4*x,4*y,4*z,4*w,by rw [h]; ring,by omega,double_square hx,?_⟩
    rw [show 4*x+24*(4*y)=4*(x+24*y) by ring]
    exact double_square hxy

lemma zero_case : A 0 := ⟨0,0,0,0,by norm_num,le_rfl,⟨0,rfl⟩,⟨0,rfl⟩⟩

lemma all (h : ∀ n : ℕ, 1 ≤ n → ¬ 16 ∣ n → A n) : ∀ n, A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · exact hn.symm ▸ zero_case
    by_cases hd : 16 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      exact (descent m).mpr (ih m (by omega))
    exact h n (by omega) hd

end
end Centers24

open Finset
namespace Centers24
noncomputable section
open scoped Classical

def bad (X : ℕ) := (Icc 1 X).filter fun i => ¬ A i
def baseBad (X : ℕ) := (Icc 1 X).filter fun i => ¬ (16 ∣ i) ∧ ¬ A i

lemma count_bound (X : ℕ) :
    ((bad X).card : ℝ) ≤ (baseBad X).card + ((bad (X/16)).card : ℝ) := by
  have hs : bad X ⊆ baseBad X ∪ (bad (X/16)).image (fun i => 16*i) := by
    intro n hn
    obtain ⟨hi,hn⟩ := mem_filter.mp hn
    by_cases h : 16 ∣ n
    · obtain ⟨m,rfl⟩ := h
      apply mem_union_right
      refine mem_image.mpr ⟨m,mem_filter.mpr ⟨?_,fun h => hn ((descent m).mpr h)⟩,rfl⟩
      rw [mem_Icc] at hi ⊢
      omega
    exact mem_union_left _ (mem_filter.mpr ⟨hi,h,hn⟩)
  exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

lemma geometric {r C : ℝ} (hr : 0 < r) (hc : 0 < C)
    (hb : ∀ X : ℕ, 1 ≤ X → ((baseBad X).card : ℝ) ≤ C * (X : ℝ)^r) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 1 ≤ X → ((bad X).card : ℝ) ≤ D * (X : ℝ)^r := by
  let q : ℝ := (16 : ℝ)^r
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) hr
  let D : ℝ := C*q/(q-1)
  have hp : 0 < q := by linarith
  have hm : 0 < q-1 := by linarith
  have hD : 0 < D := div_pos (mul_pos hc hp) hm
  have step (t : ℝ) : C*t + D*(t/q) = D*t := by
    unfold D
    field_simp
    ring
  have bound (X : ℕ) : ((bad X).card : ℝ) ≤ D*(X : ℝ)^r := by
    induction X using Nat.strong_induction_on with
    | ind X ih =>
      by_cases hz : X=0
      · subst X; simp [bad,Real.zero_rpow hr.ne']
      have hdiv : ((X/16 : ℕ) : ℝ) ≤ (X : ℝ)/16 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
        exact_mod_cast Nat.div_mul_le_self X 16
      have hpow := Real.rpow_le_rpow (by positivity) hdiv hr.le
      rw [Real.div_rpow (by positivity) (by norm_num)] at hpow
      calc
        _ ≤ _ := count_bound X
        _ ≤ C*(X : ℝ)^r + D*((X : ℝ)^r/q) := by
          have h1 := hb X (by omega)
          have h2 : ((bad (X/16)).card : ℝ) ≤ D*((X : ℝ)^r/q) :=
            (ih (X/16) (by omega)).trans (mul_le_mul_of_nonneg_left hpow hD.le)
          linarith
        _ = _ := step _
  exact ⟨D,hD,fun X _ => bound X⟩

lemma no_bad (h : ∀ n : ℕ, A n) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((bad X).card : ℝ) ≤ C * (X : ℝ)^r := by
  refine ⟨1,one_pos,fun X _ => ?_⟩
  have he : bad X = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => (mem_filter.mp hi).2 (h i)
  rw [he,card_empty,Nat.cast_zero,one_mul]
  positivity

end
end Centers24

open Centers24

theorem Conjectures.SunTwentyFour.CenterObstructionsAndFrontierAssembly : (by
  classical
  let A : ℕ → Prop := fun n =>
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y)
  exact
    (∀ (N : ℕ) (β a0 a1 b0 b1 z4 z2 z1 z0 w4 w2 w1 w0 : ℚ),
      N % 24 = 23 →
      (∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ N)) →
      (∀ s : ℚ,
        let x := (a0 * s ^ 2 + a1) ^ 2
        let y := ((b0 * s ^ 2 + b1) ^ 2 - x) / 24
        let z := z4 * s ^ 4 + z2 * s ^ 2 + z1 * s + z0
        let w := w4 * s ^ 4 + w2 * s ^ 2 + w1 * s + w0
        x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (N : ℚ) * (s ^ 2 + β) ^ 4) →
      (∃ S0 : ℤ, ∀ s : ℤ, S0 ≤ s →
        let sq : ℚ := (s : ℚ)
        let x := (a0 * sq ^ 2 + a1) ^ 2
        let y := ((b0 * sq ^ 2 + b1) ^ 2 - x) / 24
        let z := z4 * sq ^ 4 + z2 * sq ^ 2 + z1 * sq + z0
        let w := w4 * sq ^ 4 + w2 * sq ^ 2 + w1 * sq + w0
        x.den = 1 ∧ y.den = 1 ∧ z.den = 1 ∧ w.den = 1) →
      (a0 ^ 2).den = 1 ∧ (((b0 ^ 2 - a0 ^ 2) / 24) : ℚ).den = 1 ∧ z4.den = 1 ∧ w4.den = 1) ∧
    (∀ j : ℕ,
      let w : ℚ := (6 + 968 * j : ℕ)
      ¬ ∃ (t0 t1 Y c1 c2 c3 u1 u2 u3 : ℚ),
        let r : ℚ := c1 ^ 2 + c2 ^ 2 + c3 ^ 2
        (t0 ≠ 0 ∨ t1 ≠ 0) ∧
        -(c1 + 3 * c2 + w * c3) = t0 ∧
        -(c1 + 3 * c2 + w * c3) + 24 * (c1 - w * c2 + 3 * c3) = 25 * t1 ∧
        -(w ^ 2 + 9) * c1 - (w - 3) * c2 + (w + 3) * c3 = 0 ∧
        -(u1 + 3 * u2 + w * u3) = t0 ^ 2 + 2 * r ∧
        -(u1 + 3 * u2 + w * u3) + 24 * (u1 - w * u2 + 3 * u3) = 25 * (t1 ^ 2 + 2 * r) ∧
        -(w ^ 2 + 9) * u1 - (w - 3) * u2 + (w + 3) * u3 = 0 ∧
        ((w ^ 2 + 9) / (w ^ 2 + 11)) * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + 4 * r ^ 2) = Y ^ 2) ∧
    ((∀ n : ℕ, A (16 * n) ↔ A n) ∧ A 0) ∧
    ((∀ n : ℕ, 1 ≤ n → ¬ (16 ∣ n) →
      ∃ a ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ), ∃ y z w : ℕ,
        n = a ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare (a ^ 2 + 24 * y)) →
      ∀ n : ℕ, A n) ∧
    (∀ N0 : ℕ,
      (∀ n : ℕ, N0 ≤ n → ¬ (16 ∣ n) → A n) →
      (∀ n : ℕ, 1 ≤ n → n < N0 → ¬ (16 ∣ n) → A n) →
      ∀ n : ℕ, A n) ∧
    (((¬ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ¬ (16 ∣ n) → A n) → ¬ ∀ n : ℕ, A n) ∧
     ((¬ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (fun n => ¬ A n)).card : ℝ) ≤
          C * (X : ℝ) ^ ((1 : ℝ) / 2 + ε)) → ¬ ∀ n : ℕ, A n)) ∧
    (∀ α : ℝ, (1 : ℝ) / 4 < α → α < 1 →
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (fun n => ¬ (16 ∣ n) ∧ ¬ A n)).card : ℝ) ≤
          C * (X : ℝ) ^ (α + ε)) →
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (fun n => ¬ A n)).card : ℝ) ≤
          C * (X : ℝ) ^ (α + ε)))) := by
  classical
  refine ⟨Centers24.first, Centers24.second, ⟨descent,zero_case⟩,?_,?_,⟨?_,?_⟩,?_⟩
  · intro h
    apply Centers24.all
    intro n hn hd
    obtain ⟨a,_,y,z,w,he,hzw,hs⟩ := h n hn hd
    refine ⟨a^2,y,z,w,?_,hzw,⟨a,pow_two _⟩,hs⟩
    rw [he]; ring
  · intro N₀ large small
    exact Centers24.all fun n hn hd => if h : N₀ ≤ n then large n h hd
      else small n hn (by omega) hd
  · intro h ha
    exact h ⟨0,fun n _ _ => ha n⟩
  · intro h ha
    exact h (fun ε _ => no_bad ha _)
  · intro α hα _ hb ε hε
    obtain ⟨C,hc,hc'⟩ := hb ε hε
    exact geometric (r := α+ε) (by linarith) hc hc'
