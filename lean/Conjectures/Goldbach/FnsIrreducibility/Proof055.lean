import Conjectures.Goldbach.FnsIrreducibility.Proof054
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.EisensteinRing

/- ExtractNorm13 -/
section
namespace FNSBridge.Descent
variable {u v b c H D W g t : ℤ}
set_option maxHeartbeats 650000 in

def jQuad (u v : ℤ) := u^2+3*u*v+9*v^2
set_option maxHeartbeats 650000 in
def jQuart (u v : ℤ) := u^4+3*u^3*v+5*u^2*v^2-4*u*v^3-4*v^4
set_option maxHeartbeats 650000 in

theorem quad_coprime (hp : IsCoprime u v) : IsCoprime (jQuad u v) v := by
  rw [show jQuad u v=u^2+(3*u+9*v)*v by unfold jQuad;ring]
  exact hp.pow_left.add_mul_right_left _
set_option maxHeartbeats 650000 in

theorem quart_coprime (hp : IsCoprime u v) : IsCoprime (jQuart u v) ((u-v)*v^13) := by
  have h1 : IsCoprime (jQuart u v) v := by
    rw [show jQuart u v=u^4+(3*u^3+5*u^2*v-4*u*v^2-4*v^3)*v by unfold jQuart;ring]
    exact hp.pow_left.add_mul_right_left _
  have h2 : IsCoprime (u-v) v := by simpa [sub_eq_add_neg] using hp.add_mul_right_left (-1)
  have h3 : jQuart u v=v^4+(u^3+4*u^2*v+9*u*v^2+5*v^3)*(u-v) := by
    unfold jQuart;ring
  refine IsCoprime.mul_right ?_ h1.pow_right
  rw [h3]
  exact h2.symm.pow_left.add_mul_right_left _
set_option maxHeartbeats 650000 in

private theorem unit_six (h : IsCoprime H D) (h6 : 6 ∣ D) : IsCoprime H 1728 := by
  have h2 := h.of_isCoprime_of_dvd_right ((by decide : (2:ℤ) ∣ 6).trans h6)
  have h3 := h.of_isCoprime_of_dvd_right ((by decide : (3:ℤ) ∣ 6).trans h6)
  rw [show (1728:ℤ)=2^6*3^3 by decide]
  exact h2.pow_right.mul_right h3.pow_right
set_option maxHeartbeats 650000 in

theorem reduced_cube (hc : 6 ∣ c) (hb : IsCoprime c b) (h0 : b ≠ 0)
    (hd : IsCoprime (H*W^3) D) (he : (1728*D)*b^3=(H*W^3)*c^13) :
    ∃ k : ℤ, H=k^3 := by
  have h6 : 6 ∣ D := by
    have hh : 1728*6 ∣ (1728*D)*b^3 := by
      rw [he]
      exact dvd_mul_of_dvd_right ((by decide : (1728:ℤ)*6 ∣ 6^13).trans
        (pow_dvd_pow_of_dvd hc _)) _
    rw [mul_assoc] at hh
    exact (hb.of_isCoprime_of_dvd_left hc).pow_right.dvd_of_dvd_mul_right
      ((mul_dvd_mul_iff_left (by decide : (1728:ℤ) ≠ 0)).mp hh)
  have hv : H*W^3 ∣ b^3 := by
    apply ((unit_six hd h6).mul_right hd).dvd_of_dvd_mul_left
    rw [he];exact dvd_mul_right _ _
  have hw : b^3 ∣ H*W^3 := by
    apply hb.symm.pow.dvd_of_dvd_mul_right (z:=c^13)
    rw [← he];exact dvd_mul_left _ _
  have hb' := (Int.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp ((dvd_mul_left (W^3) H).trans hv)
  obtain ⟨k,hk⟩ := hb'
  have hn : W^3 ≠ 0 := pow_ne_zero _ (fun e => h0 (by rw [hk,e,zero_mul]))
  rcases Int.associated_iff.mp (associated_of_dvd_dvd hv hw) with e|e
  · exact ⟨k,mul_right_cancel₀ hn (by rw [e,hk,mul_pow,mul_comm])⟩
  · exact ⟨-k,mul_right_cancel₀ hn (by rw [e,hk];ring)⟩
set_option maxHeartbeats 650000 in

theorem ProjectInt.norm_cube (h : ProjectInt b c u v) (hc : 6 ∣ c)
    (hb : IsCoprime c b) (hb0 : b ≠ 0) (hp : IsCoprime u v)
    (hg : g ≠ 0) (hd : u-v=g*t) (hh : jQuad u v=g*H) (hu : IsCoprime H t) :
    ∃ k : ℤ, H=k^3 := by
  have hm := quad_coprime hp
  rw [hh] at hm
  have hw := quart_coprime hp
  rw [hd,mul_assoc] at hw
  refine reduced_cube (D:=t*v^13) (W:=jQuart u v) hc hb hb0
    ((hu.mul_right hm.of_mul_left_right.pow_right).mul_left hw.of_mul_right_right.pow_left) ?_
  change 1728*b^3*(u-v)*v^13=jQuad u v*jQuart u v^3*c^13 at h
  rw [hd,hh] at h
  apply mul_left_cancel₀ hg
  linear_combination h
set_option maxHeartbeats 650000 in

theorem ProjectInt.ordinary (h : ProjectInt b c u v) (hc : 6 ∣ c)
    (hb : IsCoprime c b) (hb0 : b ≠ 0) (hp : IsCoprime u v)
    (ho : ¬ 13 ∣ u-v) : ∃ k : ℤ, jQuad u v=k^3 := by
  refine h.norm_cube hc hb hb0 hp (g:=1) (t:=u-v) (by decide) (one_mul _).symm (one_mul _).symm ?_
  have he : IsCoprime (u-v) v := by simpa [sub_eq_add_neg] using hp.add_mul_right_left (-1)
  have h13 : IsCoprime 13 (u-v) :=
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (13:ℤ).natAbs)).coprime_iff_not_dvd.mpr ho
  rw [show jQuad u v=13*v^2+(u+4*v)*(u-v) by unfold jQuad;ring]
  exact (h13.mul_left he.symm.pow_left).add_mul_right_left _
set_option maxHeartbeats 650000 in

theorem ProjectInt.special (h : ProjectInt b c u v) (hc : 6 ∣ c)
    (hb : IsCoprime c b) (hb0 : b ≠ 0) (hp : IsCoprime u v)
    (hd : u-v=13*t) : ∃ k : ℤ, v^2+5*t*v+13*t^2=k^3 := by
  refine h.norm_cube hc hb hb0 hp (by decide : (13:ℤ) ≠ 0) hd ?_ ?_
  · unfold jQuad
    linear_combination (u+4*v+13*t)*hd
  have he : IsCoprime (u-v) v := by simpa [sub_eq_add_neg] using hp.add_mul_right_left (-1)
  rw [hd] at he
  rw [show v^2+5*t*v+13*t^2=v^2+(5*v+13*t)*t by ring]
  exact he.of_mul_left_right.symm.pow_left.add_mul_right_left _

end FNSBridge.Descent
end

/- EisenOrbit13 -/
section
namespace FNSBridge.Descent
open HeathBrown2001
variable {a b k : ℤ}
set_option maxHeartbeats 750000 in

private theorem cop_conj (h : IsCoprime a b) (h3 : 3 ∣ b) :
    IsCoprime (EisInt.mk a b) (EisInt.mk a b).conj := by
  let w := EisInt.omega
  let x := EisInt.mk a b
  have e : x=(a:EisInt)+(b:EisInt)*w := by
    apply EisInt.ext <;> simp [x,w,EisInt.omega]
  have g : IsCoprime (a:EisInt) (b:EisInt) := h.map (Int.castRingHom EisInt)
  have hx : IsCoprime x (b:EisInt) := by rw [e]; exact g.add_mul_left_left _
  have ht : IsCoprime x 3 := by
    have hc : (3:EisInt) ∣ (b:EisInt) := by
      obtain ⟨k,hk⟩ := h3
      exact ⟨(k:EisInt),by rw [hk];push_cast;rfl⟩
    exact hx.of_isCoprime_of_dvd_right hc
  have hd : IsCoprime x (1+2*w) := by
    apply ht.neg_right.of_isCoprime_of_dvd_right
    exact ⟨1+2*w,by linear_combination -4*EisInt.omega_sq⟩
  have eq : (EisInt.mk a b).conj = x + (-((b:EisInt)*(1+2*w))) := by
    apply EisInt.ext <;> simp [x,w,EisInt.omega,show (2:EisInt).b=0 by rfl,show (2:EisInt).a=2 by rfl] <;> ring
  rw [eq]
  simpa [add_comm] using (hx.mul_right hd).neg_right.add_mul_left_right 1
set_option maxHeartbeats 750000 in

private theorem cube_b (w : EisInt) : 3 ∣ (w^3).b := by
  refine ⟨w.a*w.b*(w.a-w.b),?_⟩
  simp only [pow_three,EisInt.mul_b,EisInt.mul_a]
  ring
set_option maxHeartbeats 750000 in

private theorem remove_unit (h : IsCoprime a b) (h3 : 3 ∣ b) (w : EisInt)
    (e : EisIntˣ) (he : w^3*(e:EisInt) = ⟨a,b⟩) :
    ∃ z : EisInt, z^3=⟨a,b⟩ := by
  have hr : ¬ 3 ∣ a := fun ha =>
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (3:ℤ).natAbs)).not_isUnit
      (h.isUnit_of_dvd' ha h3)
  have hz := cube_b w
  let u := (e:EisInt)
  have hm : u.b=0 := by
    have hu := (EisInt.norm_eq_one_iff u).mp
      ((EisInt.isUnit_iff_norm_eq_one _).mp e.isUnit)
    have hb := congrArg EisInt.b he
    have ha := congrArg EisInt.a he
    change (w^3*u).b=b at hb
    change (w^3*u).a=a at ha
    rcases hu with H|H|H|H|H|H <;> rw [H] at ha hb ⊢ <;>
      simp only [EisInt.mul_a,EisInt.mul_b,mul_zero,mul_one,mul_neg] at ha hb <;> omega
  have hu : u = 1 ∨ u = -1 := by
    have hh := (EisInt.isUnit_iff_norm_eq_one u).mp e.isUnit
    unfold EisInt.norm at hh
    rw [hm] at hh
    have ha : u.a=1 ∨ u.a= -1 := sq_eq_one_iff.mp (by simpa using hh)
    rcases ha with ha|ha
    · left;exact EisInt.ext ha hm
    · right;apply EisInt.ext <;> simp [ha,hm]
  change w^3*u=⟨a,b⟩ at he
  rcases hu with hu|hu
  · exact ⟨w,by simpa [hu] using he⟩
  exact ⟨-w,by rw [← he,hu]; ring⟩
set_option maxHeartbeats 750000 in

private theorem cop_of_cube (x z : ℤ) (h : IsCoprime (realC x z) (imagC x z)) :
    IsCoprime x z := by
  obtain ⟨i,j,hij⟩ := h
  unfold realC imagC tri at hij
  exact ⟨i*(x^2-3*z^2)-3*j*z*(x+z),-i*z^2,by linear_combination hij⟩
set_option maxHeartbeats 750000 in

theorem primitive_cube (h : IsCoprime a b) (h3 : 3 ∣ b)
    (hn : a^2-a*b+b^2=k^3) :
    ∃ x z : ℤ, IsCoprime x z ∧ realC x z=a ∧ imagC x z=b := by
  have he : (EisInt.mk a b)*(EisInt.mk a b).conj=(k:EisInt)^3 := by
    rw [EisInt.mul_conj,show (EisInt.mk a b).norm = k^3 from hn,Int.cast_pow]
  obtain ⟨w,⟨e,hu⟩⟩ := exists_associated_pow_of_mul_eq_pow' (cop_conj h h3) he
  obtain ⟨d,hd⟩ := remove_unit h h3 w e hu
  have ha : realC d.a (-d.b)=a := by
    rw [← show (d^3).a=a by rw [hd]]
    simp only [realC,pow_three,EisInt.mul_b,EisInt.mul_a]
    ring
  have hb : imagC d.a (-d.b)=b := by
    rw [← show (d^3).b=b by rw [hd]]
    simp only [imagC,tri,pow_three,EisInt.mul_b,EisInt.mul_a]
    ring
  exact ⟨_,_,cop_of_cube _ _ (by rw [ha,hb];exact h),ha,hb⟩

end FNSBridge.Descent
end

/- ParamOrbit13 -/
section
namespace FNSBridge.Descent
open Mazur9 FNS29 Joint
variable {a b c u v : ℤ}
set_option maxHeartbeats 650000 in

theorem ProjectInt.level (h : ProjectInt b c u v) (hc : c ≠ 0) (h6 : 6 ∣ c)
    (hb : IsCoprime c b) (hb0 : b ≠ 0) (hp : IsCoprime u v) : 13 ∣ u-v := by
  have h3 := (by decide : (3:ℤ) ∣ 6).trans h6
  have hv := h.unit hc h3 hb hp
  have hd := h.deep hc h3 hb hp
  have hn : IsCoprime 3 u := by
    obtain ⟨k,hk⟩ := (dvd_pow_self _ (by decide : 10 ≠ 0)).trans hd
    rw [show u=v+3*k by omega]
    exact hv.add_mul_left_right _
  by_contra ho
  obtain ⟨k,hk⟩ := h.ordinary h6 hb hb0 hp ho
  obtain ⟨x,z,hxz,hx,hz⟩ := primitive_cube (hn.symm.neg_right.mul_right hp)
    (dvd_mul_of_dvd_left (by decide : (3:ℤ) ∣ -3) v)
    (k:=k) (by unfold jQuad at hk;linear_combination hk)
  have he : cubicCover u v x z 1 0 := by
    unfold cubicCover twistA twistB
    rw [hx,hz]
    ring
  have hδ : twistDelta 1 0 := .inl ⟨rfl,rfl⟩
  exact (by decide : (1:ℤ) ≠ -1) (select_delta h hc h3 hb hp hxz hδ he).1
set_option maxHeartbeats 650000 in

theorem ProjectInt.cubic (h : ProjectInt b c u v) (hc : c ≠ 0) (h6 : 6 ∣ c)
    (hb : IsCoprime c b) (hb0 : b ≠ 0) (hp : IsCoprime u v) :
    ∃ x z : ℤ, IsCoprime x z ∧ num13 x z=u ∧ den13 x z=v := by
  obtain ⟨t,ht⟩ := h.level hc h6 hb hb0 hp
  obtain ⟨k,hk⟩ := h.special h6 hb hb0 hp ht
  have h3 := (by decide : (3:ℤ) ∣ 6).trans h6
  have hv := h.unit hc h3 hb hp
  have hd := h.deep hc h3 hb hp
  have ht3 : 3 ∣ t := by omega
  have hg : IsCoprime (u-v) v := by simpa [sub_eq_add_neg] using hp.add_mul_right_left (-1)
  rw [ht] at hg
  have hx : IsCoprime (v+4*t) 3 := by
    obtain ⟨i,hi⟩ := ht3
    rw [show v+4*t=v+(4*i)*3 by omega]
    exact hv.symm.add_mul_right_left _
  have hz : IsCoprime (v+4*t) t := hg.of_mul_left_right.symm.add_mul_right_left _
  obtain ⟨x,z,hxz,h1,h2⟩ := primitive_cube (hx.mul_right hz) (dvd_mul_right _ t)
    (k:=k) (by linear_combination hk)
  have hv' : den13 x z=v := by
    unfold den13
    unfold realC at h1
    unfold imagC tri at h2
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination 3*h1 - 4*h2
  have hu' : num13 x z=u := by
    unfold num13
    unfold imagC at h2
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination 3*hv' + 13*h2 - 3*ht
  exact ⟨x,z,hxz,hu',hv'⟩
set_option maxHeartbeats 650000 in

theorem ProjectInt.impossible (h : ProjectInt b c u v) (hc : c ≠ 0) (h6 : 6 ∣ c)
    (hb : IsCoprime c b) (hb0 : b ≠ 0) (hp : IsCoprime u v) (hn : Negative a b c) : False := by
  obtain ⟨x,z,hxz,rfl,rfl⟩ := h.cubic hc h6 hb hb0 hp
  apply no_cubic_projection hc hb h6 hn hxz
  unfold ProjectInt jNumer num13 at h
  rw [← norm13_formula] at h
  unfold Relation13
  apply mul_left_cancel₀ (show (-13:ℤ) ≠ 0 by decide)
  linear_combination h
set_option maxHeartbeats 650000 in

theorem no_projective_parameter (h0 : a*b*c ≠ 0) (cop : a.natAbs.Coprime b.natAbs)
    (he : a^2+b^3=c^13) (hs : Survivor 13 a b c) (hn : Negative a b c)
    [(frey a b).IsElliptic] (hp : IsCoprime u v) : ¬ projects (frey a b).j u v := by
  have hc := right_ne_zero_of_mul h0
  have hb := (FNSBridge.signed (by decide : Nat.Prime 13) cop he).1
  have hbc : IsCoprime c b := by simpa using hb.symm.neg_right
  exact fun h => (int_of_project hc he h).impossible hc hs.1 hbc
    (right_ne_zero_of_mul (left_ne_zero_of_mul h0)) hp hn

end FNSBridge.Descent
end
