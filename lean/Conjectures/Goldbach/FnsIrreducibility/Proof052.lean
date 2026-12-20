import Conjectures.Goldbach.FnsIrreducibility.Proof001
import Mathlib

/- OrbitBridge13 -/
section
namespace FNSBridge.Descent
def projects (j u v : ℚ) : Prop :=
  j*(u-v)*v^13 = (u^2+3*u*v+9*v^2)*(u^4+3*u^3*v+5*u^2*v^2-4*u*v^3-4*v^4)^3

end FNSBridge.Descent
end

/- CuspOrbit13 -/
section
namespace FNSBridge.Descent
set_option maxHeartbeats 700000 in

def tri (x z : ℤ) : ℤ := x*z*(x+z)
set_option maxHeartbeats 700000 in
def den13 (x z : ℤ) : ℤ := x^3+4*x^2*z+x*z^2-z^3
set_option maxHeartbeats 700000 in
def num13 (x z : ℤ) : ℤ := den13 x z - 13*tri x z
set_option maxHeartbeats 700000 in
def first13 (T V : ℤ) : ℤ := V^2-5*T*V+13*T^2
set_option maxHeartbeats 700000 in
def second13 (T V : ℤ) : ℤ :=
  V^4-19*13*T*V^3+20*13^2*T^2*V^2-7*13^3*T^3*V+13^4*T^4
set_option maxHeartbeats 700000 in
def norm13 (T V : ℤ) : ℤ := first13 T V * (second13 T V)^3
set_option maxHeartbeats 700000 in

theorem norm13_formula (T V : ℤ) :
    13*norm13 T V = ((V-13*T)^2+3*(V-13*T)*V+9*V^2) *
      ((V-13*T)^4+3*(V-13*T)^3*V+5*(V-13*T)^2*V^2-4*(V-13*T)*V^3-4*V^4)^3 := by
  have h : (V-13*T)^4+3*(V-13*T)^3*V+5*(V-13*T)^2*V^2-4*(V-13*T)*V^3-4*V^4 =
      second13 T V := by unfold second13; ring
  rw [h,norm13,← mul_assoc]
  congr 1
  unfold first13
  ring

variable {a b c x z T V : ℤ}
set_option maxHeartbeats 700000 in

theorem den13_coprime (h : IsCoprime x z) : IsCoprime (tri x z) (den13 x z) := by
  apply IsCoprime.mul_left
  · apply IsCoprime.mul_left
    · rw [show den13 x z = -(z^3)+x*(x^2+4*x*z+z^2) by unfold den13;ring]
      exact h.pow_right.neg_right.add_mul_left_right _
    · rw [show den13 x z = x^3+z*(4*x^2+x*z-z^2) by unfold den13;ring]
      exact h.symm.pow_right.add_mul_left_right _
  · have hs : IsCoprime (x+z) z := by simpa using h.add_mul_right_left 1
    rw [show den13 x z=z^3+(x+z)*(x^2+3*x*z-2*z^2) by unfold den13;ring]
    exact hs.pow_right.add_mul_left_right _
set_option maxHeartbeats 700000 in

theorem norm13_coprime (h : IsCoprime T V) : IsCoprime T (norm13 T V) := by
  apply IsCoprime.mul_right
  · rw [show first13 T V = V^2+T*(-5*V+13*T) by unfold first13;ring]
    exact h.pow_right.add_mul_left_right _
  · apply IsCoprime.pow_right
    rw [show second13 T V = V^4+T*(-19*13*V^3+20*13^2*T*V^2-7*13^3*T^2*V+13^4*T^3)
      by unfold second13;ring]
    exact h.pow_right.add_mul_left_right _
set_option maxHeartbeats 700000 in

def Relation13 (b c T V : ℤ) : Prop :=
  (1728*T)*(b^3*V^13)=(-c)^13*norm13 T V
set_option maxHeartbeats 700000 in

theorem relation_of_project [(FNS29.frey a b).IsElliptic] (hc : c ≠ 0)
    (he : a^2+b^3=c^13) (hj : projects (FNS29.frey a b).j (num13 x z) (den13 x z)) :
    Relation13 b c (tri x z) (den13 x z) := by
  rw [FNS29.frey_j hc he] at hj
  unfold projects num13 at hj
  have hz : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ hz)] at hj
  have hi : 1728*b^3*(den13 x z-13*tri x z-den13 x z)*den13 x z^13 =
      13*norm13 (tri x z) (den13 x z)*c^13 := by
    rw [norm13_formula]
    exact_mod_cast hj
  unfold Relation13
  apply mul_left_cancel₀ (show (-13:ℤ) ≠ 0 by decide)
  linear_combination hi

end FNSBridge.Descent
end

/- PowerOrbit13 -/
section
namespace FNSBridge.Descent
variable {a b c x z T V : ℤ}
set_option maxHeartbeats 700000 in

theorem den13_unit (h : IsCoprime x z) : IsCoprime 6 (den13 x z) := by
  have aux (p : ℕ) (hp : p.Prime)
      (test : ∀ X Z : ZMod p, X^3+4*X^2*Z+X*Z^2-Z^3=0 → X=0 ∧ Z=0) :
      IsCoprime (p:ℤ) (den13 x z) := by
    have prime := Nat.prime_iff_prime_int.mp hp
    apply prime.coprime_iff_not_dvd.mpr
    intro hd
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    unfold den13 at hh
    push_cast at hh
    obtain ⟨hx,hz⟩ := test _ _ hh
    exact prime.not_isUnit (h.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz))
  exact (aux 2 Nat.prime_two (by decide +kernel)).mul_left
    (aux 3 Nat.prime_three (by decide +kernel))
set_option maxHeartbeats 700000 in

theorem Relation13.nonzero (h : Relation13 b c T V) (hc : c ≠ 0)
    (hcop : IsCoprime T V) : T ≠ 0 ∧ V ≠ 0 := by
  have hr := norm13_coprime hcop
  unfold Relation13 at h
  have hh : T ≠ 0 := by
    intro ht
    rw [ht,mul_zero,zero_mul] at h
    have hg := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hc))
    rw [ht,hg] at hr
    obtain ⟨u,v,hu⟩ := hr
    simp at hu
  refine ⟨hh,?_⟩
  intro hv
  rw [hv,zero_pow (by decide),mul_zero,mul_zero] at h
  have hg := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hc))
  simp [norm13,first13,second13,hh] at hg
set_option maxHeartbeats 700000 in

theorem Relation13.six (h : Relation13 b c T V) (hc : 6 ∣ c)
    (hb : IsCoprime c b) (hv : IsCoprime 6 V) : 6 ∣ T := by
  have hd : 1728*6 ∣ (1728*T)*(b^3*V^13) := by
    rw [h]
    exact dvd_mul_of_dvd_left ((by decide : (1728:ℤ)*6 ∣ 6^13).trans
      (pow_dvd_pow_of_dvd (dvd_neg.mpr hc) _)) _
  rw [mul_assoc] at hd
  have ht := (mul_dvd_mul_iff_left (by decide : (1728:ℤ) ≠ 0)).mp hd
  exact ((hb.of_isCoprime_of_dvd_left hc).pow_right.mul_right hv.pow_right).dvd_of_dvd_mul_right ht
set_option maxHeartbeats 700000 in

theorem Relation13.thirteenth (h : Relation13 b c T V) (hc : 6 ∣ c)
    (hb : IsCoprime c b) (hu : IsCoprime 6 V) (ht : IsCoprime T V)
    (hn : T ≠ 0) : ∃ P : ℤ, 1728*T=P^13 := by
  have h6 := h.six hc hb hu
  have hx : IsCoprime (1728*T) (norm13 T V) := by
    have g := norm13_coprime ht
    have h2 := g.of_isCoprime_of_dvd_left ((by decide : (2:ℤ) ∣ 6).trans h6)
    have h3 := g.of_isCoprime_of_dvd_left ((by decide : (3:ℤ) ∣ 6).trans h6)
    rw [show (1728:ℤ)=2^6*3^3 by decide]
    exact (h2.pow_left.mul_left h3.pow_left).mul_left g
  have hd : 1728*T ∣ (-c)^13 :=
    hx.dvd_of_dvd_mul_right (h ▸ dvd_mul_right _ (b^3*V^13) : 1728*T ∣ (-c)^13*norm13 T V)
  have hy : IsCoprime (1728*T) (b^3*V^13) := by
    have h1 := hb.neg_left.pow_left.of_isCoprime_of_dvd_left hd
    have h2 := hu.of_isCoprime_of_dvd_left (by decide : (2:ℤ) ∣ 6)
    have h3 := hu.of_isCoprime_of_dvd_left (by decide : (3:ℤ) ∣ 6)
    have hv : IsCoprime (1728*T) V := by
      rw [show (1728:ℤ)=2^6*3^3 by decide]
      exact (h2.pow_left.mul_left h3.pow_left).mul_left ht
    exact h1.pow_right.mul_right hv.pow_right
  obtain ⟨k,hk⟩ := hd
  unfold Relation13 at h
  rw [hk,mul_assoc (1728*T)] at h
  have hq : k ∣ b^3*V^13 := ⟨_,mul_left_cancel₀ (mul_ne_zero (by decide) hn) h⟩
  exact Int.eq_pow_of_mul_eq_pow_odd_left (hy.of_isCoprime_of_dvd_right hq) (by decide) hk.symm

end FNSBridge.Descent
end

/- NormBoundOrbit13 -/
section
namespace FNSBridge.Descent
variable {b c T V : ℤ}
set_option maxHeartbeats 850000 in

theorem norm13_mod (T V : ℤ) : norm13 T V ≡ 13^13*T^14 [ZMOD V] := by
  have h1 : first13 T V ≡ 13*T^2 [ZMOD V] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨5*T-V,by unfold first13;ring⟩
  have h2 : second13 T V ≡ 13^4*T^4 [ZMOD V] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-V^3+19*13*T*V^2-20*13^2*T^2*V+7*13^3*T^3,by unfold second13;ring⟩
  rw [norm13,show (13:ℤ)^13*T^14=13*T^2*(13^4*T^4)^3 by ring]
  exact h1.mul (h2.pow 3)
set_option maxHeartbeats 850000 in

private theorem transfer {G R C : ℤ} (h : G ≡ R [ZMOD V]) (hd : V^13 ∣ C*G) :
    V^13 ∣ C*R^13 := by
  obtain ⟨k,hk⟩ := h.dvd
  have hm : V*k ≡ R [ZMOD G] := Int.modEq_iff_dvd.mpr ⟨1,by linear_combination hk⟩
  have hv : V^13 ∣ C*((V*k)^13) := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_right _ k) _) _
  have hw := hd.trans (mul_dvd_mul (dvd_refl C) (hm.pow 13).dvd)
  convert dvd_add hw hv using 1
  ring
set_option maxHeartbeats 850000 in

theorem Relation13.den_bound (h : Relation13 b c T V) (hc : c ≠ 0)
    (hv : IsCoprime T V) : V.natAbs ≤ 13^13*c.natAbs := by
  have hd : V^13 ∣ (-c)^13*norm13 T V := by
    rw [← h]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have ht := transfer (norm13_mod T V) hd
  rw [mul_pow,← mul_assoc,← mul_pow] at ht
  have hu : IsCoprime (V^13) ((T^14)^13) := hv.symm.pow_left.pow_right.pow_right
  have he := hu.dvd_of_dvd_mul_right ht
  have hn := Int.natAbs_dvd_natAbs.mpr he
  rw [Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_pow,
      show (13:ℤ).natAbs=13 by rfl,mul_comm c.natAbs] at hn
  apply (Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp
  exact Nat.le_of_dvd (pow_pos (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hc)) _) hn
set_option maxHeartbeats 850000 in

theorem norm13_lower (h : V.natAbs ≤ T.natAbs) : T.natAbs^14 ≤ (norm13 T V).natAbs := by
  have sq : V^2 ≤ T^2 := by
    have hv := Nat.pow_le_pow_left h 2
    simpa using (show (V.natAbs:ℤ)^2 ≤ (T.natAbs:ℤ)^2 by exact_mod_cast hv)
  have h1 : T^2 ≤ first13 T V := by
    unfold first13
    linarith only [sq_nonneg (2*V-5*T),sq_nonneg T]
  have h2 : T^4 ≤ second13 T V := by
    unfold second13
    have a := mul_le_mul_of_nonneg_right sq (sq_nonneg T)
    have b := mul_le_mul_of_nonneg_right sq (sq_nonneg V)
    linarith only [sq_nonneg (T^2-T*V),sq_nonneg (T*V-V^2),a,b,sq_nonneg (T^2),sq_nonneg (T*V)]
  have he : T^14 ≤ norm13 T V := by
    rw [show T^14 = T^2*(T^4)^3 by ring,norm13]
    have := le_trans (sq_nonneg T) h1
    gcongr
  have hh : (T.natAbs:ℤ)^14 ≤ ((norm13 T V).natAbs:ℤ) := by
    simpa [(show Even 14 by decide).pow_abs] using he.trans Int.le_natAbs
  exact_mod_cast hh

end FNSBridge.Descent
end
