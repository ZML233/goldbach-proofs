import Conjectures.Goldbach.FnsIrreducibility.Proof051
import Conjectures.Goldbach.FnsIrreducibility.Proof052
import Conjectures.Goldbach.FnsIrreducibility.Proof053

/- HeightOrbit13 -/
section
namespace FNSBridge.Descent
open Real Joint
variable {m n : ℕ} {a b c x z T V : ℤ}
set_option maxHeartbeats 750000 in

theorem Relation13.upper_ratio (h : Relation13 b c T V) (hn : T ≠ 0)
    (hc : c ≠ 0) (hb : b.natAbs^3 ≤ 2^500*c.natAbs^13) : T.natAbs ≤ 2^40*V.natAbs := by
  by_cases hle : V.natAbs ≤ T.natAbs
  · unfold Relation13 at h
    have hi := congrArg Int.natAbs h
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,
      show (1728:ℤ).natAbs=1728 by rfl] at hi
    apply (Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp
    apply le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos (Int.natAbs_pos.mpr hc) 13)
      (Int.natAbs_pos.mpr hn))
    calc
      _ = c.natAbs^13*T.natAbs^14 := by ring
      _ ≤ c.natAbs^13*(norm13 T V).natAbs := Nat.mul_le_mul_left _ (norm13_lower hle)
      _ = _ := hi.symm
      _ ≤ 1728*T.natAbs*((2^500*c.natAbs^13)*V.natAbs^13) := by gcongr
      _ = (1728*2^500)*(c.natAbs^13*T.natAbs*V.natAbs^13) :=
        (show ∀ w x y z : ℕ, 1728*x*((w*y)*z)=(1728*w)*(y*x*z) by intros; ring)
          (2^500) T.natAbs (c.natAbs^13) (V.natAbs^13)
      _ ≤ (2^40)^13*(c.natAbs^13*T.natAbs*V.natAbs^13) :=
        Nat.mul_le_mul_right _ (by decide +kernel)
      _ = _ := by ring
  omega
set_option maxHeartbeats 750000 in

theorem Relation13.upper (h : Relation13 b c T V) (hc : c ≠ 0)
    (hv : IsCoprime T V) (neg : Negative a b c) : T.natAbs < 2^477 := by
  have ht := h.upper_ratio (h.nonzero hc hv).1 hc neg.rough
  have hd := h.den_bound hc hv
  refine lt_of_le_of_lt (ht.trans (Nat.mul_le_mul_left _ (hd.trans
    (Nat.mul_le_mul_left _ neg.cap)))) ?_
  decide +kernel
set_option maxHeartbeats 750000 in

theorem Relation13.lower (h : Relation13 b c (tri x z) (den13 x z)) (hc : c ≠ 0)
    (hb : IsCoprime c b) (h6 : 6 ∣ c) (hp : IsCoprime x z) : 2^497 ≤ (tri x z).natAbs := by
  have hd := den13_coprime hp
  have hn := (h.nonzero hc hd).1
  have hu := den13_unit hp
  obtain ⟨P,he⟩ := h.thirteenth h6 hb hu hd hn
  have hs := h.six h6 hb hu
  have htr : Triad13 x z (-(x+z)) := by
    refine ⟨by ring,hp,?_,?_⟩
    · simpa [add_comm] using (hp.add_mul_left_right 1).neg_right
    · simpa using (hp.symm.add_mul_left_right 1).neg_right
  have e : x*z*(-(x+z))= -(tri x z) := by unfold tri;ring
  have hk : 1728*(x*z*(-(x+z)))=(-P)^13 := by rw [e];linear_combination -he
  have hi := htr.height (by rw [e];exact neg_ne_zero.mpr hn)
    (by rw [e];exact dvd_neg.mpr ((by decide : (2:ℤ) ∣ 6).trans hs))
    (by rw [e];exact dvd_neg.mpr ((by decide : (3:ℤ) ∣ 6).trans hs)) hk
  rwa [e,Int.natAbs_neg] at hi
set_option maxHeartbeats 750000 in

theorem no_cubic_projection (hc : c ≠ 0) (hb : IsCoprime c b) (h6 : 6 ∣ c)
    (neg : Negative a b c) (hp : IsCoprime x z) :
    ¬ Relation13 b c (tri x z) (den13 x z) := by
  intro h
  have lo := h.lower hc hb h6 hp
  have hi := h.upper hc (den13_coprime hp) neg
  exact hi.not_ge ((by decide +kernel : (2:ℕ)^477 ≤ 2^497).trans lo)

end FNSBridge.Descent
end

/- PoleOrbit13 -/
section
namespace FNSBridge.Descent
open Mazur9 FNS29
variable {a b c u v : ℤ}
set_option maxHeartbeats 650000 in

def jNumer (u v : ℤ) : ℤ :=
  (u^2+3*u*v+9*v^2)*(u^4+3*u^3*v+5*u^2*v^2-4*u*v^3-4*v^4)^3
set_option maxHeartbeats 650000 in

def ProjectInt (b c u v : ℤ) : Prop :=
  (1728*b^3)*(u-v)*v^13 = jNumer u v*c^13
set_option maxHeartbeats 650000 in

theorem int_of_project [(frey a b).IsElliptic] (hc : c ≠ 0)
    (he : a^2+b^3=c^13) (hj : projects (frey a b).j u v) : ProjectInt b c u v := by
  rw [frey_j hc he] at hj
  unfold projects at hj
  have hz : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ hz)] at hj
  unfold ProjectInt jNumer
  exact_mod_cast hj
set_option maxHeartbeats 650000 in

private theorem three_unit (hp : IsCoprime u v) (hd : 3 ∣ v) :
    ¬ (3:ℤ) ∣ u-v ∧ ¬ (3:ℤ) ∣ jNumer u v := by
  have prime : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hn : ¬ (3:ℤ) ∣ u := fun h => prime.not_isUnit (hp.isUnit_of_dvd' h hd)
  constructor
  · exact fun h => hn (by simpa using dvd_add h hd)
  intro hz
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hz
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd
  have hu : (u:ZMod 3) ≠ 0 := fun e => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  unfold jNumer at h
  push_cast at h
  simp [hv,hu] at h
set_option maxHeartbeats 650000 in

private theorem valpow (n : ℕ) (r : ℤ) :
    padicValInt 3 (r^n)=n*padicValInt 3 r := by
  rw [padicValInt,Int.natAbs_pow,Nat.multiplicity_pow,padicValInt]
set_option maxHeartbeats 650000 in

private theorem val1728 : padicValInt 3 1728=3 := by
  have hh := ((padicValInt_dvd_iff (p:=3) 3 1728).mp (by decide)).resolve_left (by decide)
  have hl : ¬ 4 ≤ padicValInt 3 1728 := fun h =>
    (by decide : ¬ ((3:ℕ):ℤ)^4 ∣ 1728) ((padicValInt_dvd_iff (p:=3) 4 _).mpr (.inr h))
  omega
set_option maxHeartbeats 650000 in

theorem ProjectInt.unit (h : ProjectInt b c u v) (hc : c ≠ 0) (hcp : 3 ∣ c)
    (hb : IsCoprime c b) (hp : IsCoprime u v) : IsCoprime 3 v := by
  have prime : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  apply prime.coprime_iff_not_dvd.mpr
  intro hv
  obtain ⟨hu,hj⟩ := three_unit hp hv
  have nu : u-v ≠ 0 := fun e => hu (e.symm ▸ dvd_zero _)
  have nj : jNumer u v ≠ 0 := fun e => hj (e.symm ▸ dvd_zero _)
  have ub : ¬ (3:ℤ) ∣ b := fun x => prime.not_isUnit (hb.isUnit_of_dvd' hcp x)
  have nb : b ≠ 0 := fun e => ub (e.symm ▸ dvd_zero _)
  have nv : v ≠ 0 := by
    intro e
    unfold ProjectInt at h
    have := mul_ne_zero nj (pow_ne_zero 13 hc)
    exact this (h.symm.trans (by rw [e,zero_pow (by decide),mul_zero]))
  have hh := congrArg (padicValInt 3) (show _ = _ from h)
  rw [padicValInt.mul (mul_ne_zero (mul_ne_zero (by decide : (1728:ℤ) ≠ 0)
    (pow_ne_zero 3 nb)) nu) (pow_ne_zero 13 nv),
    padicValInt.mul (mul_ne_zero (by decide : (1728:ℤ) ≠ 0) (pow_ne_zero 3 nb)) nu,
    padicValInt.mul (by decide : (1728:ℤ) ≠ 0) (pow_ne_zero 3 nb),
    padicValInt.mul nj (pow_ne_zero 13 hc),valpow,valpow,valpow,val1728,
    padicValInt.eq_zero_of_not_dvd (p:=3) ub,padicValInt.eq_zero_of_not_dvd (p:=3) hu,
    padicValInt.eq_zero_of_not_dvd (p:=3) hj] at hh
  omega
set_option maxHeartbeats 650000 in

theorem ProjectInt.deep (h : ProjectInt b c u v) (hc : c ≠ 0) (hcp : 3 ∣ c)
    (hb : IsCoprime c b) (hp : IsCoprime u v) : (3:ℤ)^10 ∣ u-v := by
  have hv := h.unit hc hcp hb hp
  have hd : (3:ℤ)^13 ∣ 1728*((u-v)*(b^3*v^13)) := by
    rw [show 1728*((u-v)*(b^3*v^13)) = 1728*b^3*(u-v)*v^13 by ring,h]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hcp 13) _
  rw [show (3:ℤ)^13=27*3^10 by decide,show (1728:ℤ)=27*64 by decide,mul_assoc (27:ℤ)] at hd
  have h1 := (mul_dvd_mul_iff_left (by decide : (27:ℤ) ≠ 0)).mp hd
  have hu : IsCoprime (3:ℤ) 64 := by rw [Int.isCoprime_iff_gcd_eq_one]; decide
  exact (((hb.of_isCoprime_of_dvd_left hcp).pow_right.mul_right hv.pow_right).pow_left
    ).dvd_of_dvd_mul_right (hu.pow_left.dvd_of_dvd_mul_left h1)

end FNSBridge.Descent
end

/- TwistOrbit13 -/
section
namespace FNSBridge.Descent
variable {u v b c x z r s : ℤ}
set_option maxHeartbeats 650000 in

def twistDelta (r s : ℤ) : Prop :=
  (r=1 ∧ s=0) ∨ (r=0 ∧ s=1) ∨ (r= -1 ∧ s= -1) ∨
  (r=4 ∧ s=1) ∨ (r= -1 ∧ s=3) ∨ (r= -3 ∧ s= -4) ∨
  (r=3 ∧ s= -1) ∨ (r=1 ∧ s=4) ∨ (r= -4 ∧ s= -3)
set_option maxHeartbeats 650000 in

def realC (x z : ℤ) : ℤ := x^3-z^3-3*x*z^2
set_option maxHeartbeats 650000 in
def imagC (x z : ℤ) : ℤ := -3*tri x z
set_option maxHeartbeats 650000 in
def twistA (r s x z : ℤ) : ℤ := r*realC x z-s*imagC x z
set_option maxHeartbeats 650000 in
def twistB (r s x z : ℤ) : ℤ := s*realC x z+(r-s)*imagC x z
set_option maxHeartbeats 650000 in

def cubicCover (u v x z r s : ℤ) : Prop := twistB r s x z*u + 3*twistA r s x z*v=0
set_option maxHeartbeats 650000 in

private theorem ramified (hr : ¬ 3 ∣ r+s) (hp : IsCoprime x z)
    (hd : 9 ∣ 3*twistA r s x z+twistB r s x z) : ¬ 3 ∣ x-z := by
  rintro ⟨k,hk⟩
  have hx : x=z+3*k := by omega
  have h3 : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hz : ¬ 3 ∣ z := by
    intro h
    exact h3.not_isUnit (hp.isUnit_of_dvd' (by rw [hx]; exact dvd_add h (dvd_mul_right _ _)) h)
  have h9 : (9:ℤ) ∣ 3*((r+s)*z^3) := by
    have hv : 9 ∣ (3*twistA r s x z+twistB r s x z) - 3*((r+s)*z^3) := by
      rw [hx]
      unfold twistA twistB realC imagC tri
      refine ⟨(3*r+s)*(3*k^3+3*k^2*z) - (r-4*s)*(3*k*z^2+3*k^2*z) +
        (-2*r+2*s)*z^3,?_⟩
      ring
    convert dvd_sub hd hv using 1
    ring
  rw [show (9:ℤ)=3*3 by decide] at h9
  exact (h3.dvd_or_dvd ((mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)).mp h9)).elim
    hr (fun he => hz (h3.dvd_of_dvd_pow he))
set_option maxHeartbeats 650000 in

theorem select_delta (h : ProjectInt b c u v) (hc : c ≠ 0) (hcp : 3 ∣ c)
    (hb : IsCoprime c b) (hu : IsCoprime u v) (hp : IsCoprime x z)
    (hδ : twistDelta r s) (he : cubicCover u v x z r s) : r= -1 ∧ s=3 := by
  have hv := h.unit hc hcp hb hu
  have h9 : (9:ℤ) ∣ u-v := (by decide : (9:ℤ) ∣ 3^10).trans (h.deep hc hcp hb hu)
  have hd : 9 ∣ 3*twistA r s x z+twistB r s x z := by
    have hu9 : IsCoprime 9 v := by rw [show (9:ℤ)=3^2 by decide];exact hv.pow_left
    apply hu9.dvd_of_dvd_mul_right
    convert dvd_mul_of_dvd_right h9 (-(twistB r s x z)) using 1
    unfold cubicCover at he
    linear_combination he
  have hr : ¬ 3 ∣ r+s := by unfold twistDelta at hδ;omega
  have hn := ramified hr hp hd
  have h3 : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hu3 : ¬ (3:ℤ) ∣ realC x z := by
    intro hq
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hq
    unfold realC at e
    push_cast at e
    rw [ZMod.pow_card,ZMod.pow_card,show (3:ZMod 3)=0 by decide] at e
    apply hn
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    simpa using e
  have htri : 3 ∣ tri x z := by
    have ne : (x:ZMod 3) - (z:ZMod 3) ≠ 0 := by
      intro e
      apply hn
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      simpa using e
    have eq : ∀ a b : ZMod 3, a-b ≠ 0 → a*b*(a+b)=0 := by decide
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    simpa [tri] using eq _ _ ne
  have hd' : 9 ∣ imagC x z := by
    obtain ⟨i,hi⟩ := htri
    exact ⟨-i,by unfold imagC;rw [hi];ring⟩
  have hl : (9:ℤ) ∣ 3*r+s := by
    have hy : IsCoprime 9 (realC x z) := by
      rw [show (9:ℤ)=3^2 by decide]
      exact (h3.coprime_iff_not_dvd.mpr hu3).pow_left
    apply hy.dvd_of_dvd_mul_right
    convert dvd_sub hd (dvd_mul_of_dvd_right hd' (r-4*s)) using 1
    unfold twistA twistB
    ring
  unfold twistDelta at hδ
  omega

end FNSBridge.Descent
end
