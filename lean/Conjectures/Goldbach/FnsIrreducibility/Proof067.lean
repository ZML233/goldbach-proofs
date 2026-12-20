import Conjectures.Goldbach.FnsIrreducibility.Proof066

/- Integral11 -/
section
namespace FNSBridge.Cubic11
set_option maxHeartbeats 850000 in

def eqn (x y : ℚ) : Prop := y^2=4*x^3-4*x^2+1
set_option maxHeartbeats 850000 in

theorem int_square {x : ℤ} {y : ℚ} (h : (x:ℚ)=y^2) : ∃ t : ℤ, x=t^2 := by
  obtain ⟨t,ht⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare (x:ℚ) from
    ⟨y,by rw [h,sq]⟩)
  exact ⟨t,ht.trans (sq t).symm⟩
set_option maxHeartbeats 850000 in

private theorem strip {b c d : ℤ} (hc : IsCoprime b c) (hp : 0 ≤ b)
    (he : b*c=d^2) : ∃ t : ℤ, b=t^2 := by
  obtain ⟨t,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hc he
  refine ⟨t,?_⟩
  rcases Int.units_eq_one_or u with rfl|rfl
  · simpa using hu.symm
  simp at hu
  nlinarith [sq_nonneg t]

variable {m n D : ℤ}
set_option maxHeartbeats 850000 in

theorem prime2 : Prime (2:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
set_option maxHeartbeats 850000 in
theorem prime11 : Prime (11:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
set_option maxHeartbeats 850000 in

theorem odd_norm (hm : IsCoprime m n) (hn : ¬ 2 ∣ n) :
    IsCoprime (4*m^3-4*m^2*n+n^3) n ∧ IsCoprime (4*m^3-4*m^2*n+n^3) m ∧
    IsCoprime (4*m^3-4*m^2*n+n^3) 2 := by
  have h := prime2.coprime_iff_not_dvd.mpr hn
  constructor
  · rw [show 4*m^3-4*m^2*n+n^3=2^2*m^3+(-4*m^2+n^2)*n by ring]
    exact (h.pow_left.mul_left hm.pow_left).add_mul_right_left _
  rw [show 4*m^3-4*m^2*n+n^3=n^3+(4*m^2-4*m*n)*m by ring]
  refine ⟨hm.symm.pow_left.add_mul_right_left _,?_⟩
  rw [show (4*m^2-4*m*n)*m=(2*m^3-2*m^2*n)*2 by ring]
  exact h.symm.pow_left.add_mul_right_left _
set_option maxHeartbeats 850000 in

theorem even_norm {r : ℤ} (hm : IsCoprime m (2*r)) :
    IsCoprime (m^3-2*m^2*r+2*r^3) (2*r) ∧ IsCoprime (m^3-2*m^2*r+2*r^3) m := by
  constructor
  · rw [show m^3-2*m^2*r+2*r^3=m^3+(-m^2+r^2)*(2*r) by ring]
    exact hm.pow_left.add_mul_right_left _
  · rw [show m^3-2*m^2*r+2*r^3=2*r^3+(m^2-2*m*r)*m by ring]
    exact (hm.of_mul_right_left.symm.mul_left hm.of_mul_right_right.symm.pow_left).add_mul_right_left _
set_option maxHeartbeats 850000 in

theorem factor_square {y : ℚ} (hn : 0 < n) (hd : IsCoprime D n) (he : (D:ℚ)*n=y^2) :
    (∃ t : ℤ, D=t^2) ∧ ∃ t : ℤ, n=t^2 := by
  obtain ⟨t,ht⟩ := int_square (x:=D*n) (by push_cast;exact he)
  exact ⟨strip hd (nonneg_of_mul_nonneg_left (ht.symm ▸ sq_nonneg t) hn) ht,
    strip hd.symm hn.le ((mul_comm n D).trans ht)⟩
set_option maxHeartbeats 850000 in

theorem smooth (hm : IsCoprime m n) (hd : IsCoprime D n) (hD : D ∣ 4*m^3-4*m^2*n+n^3)
    {z : ℤ} (hz : 4*m^3-4*m^2*n+n^3=z^2) : IsCoprime D (3*m-2*n) := by
  have e : 11*n^3=27*z^2-4*(3*m-2*n)^2*(3*m+n) := by linear_combination 27*hz
  have h11 : IsCoprime 11 (3*m-2*n) := by
    apply prime11.coprime_iff_not_dvd.mpr
    rintro ⟨k,hk⟩
    rw [hk] at e
    have h : (11:ℤ) ∣ 27*z^2 := ⟨n^3+44*k^2*(3*m+n),by linear_combination -e⟩
    obtain ⟨l,hl⟩ := prime11.dvd_of_dvd_pow ((prime11.dvd_mul.mp h).resolve_left (by decide))
    rw [hl] at e
    obtain ⟨b,hb⟩ := prime11.dvd_of_dvd_pow (show (11:ℤ) ∣ n^3 from
      ⟨27*l^2-4*k^2*(3*m+n),by apply mul_left_cancel₀ (by decide : (11:ℤ) ≠ 0);linear_combination e⟩)
    exact prime11.not_isUnit (hm.isUnit_of_dvd' (by omega) (by omega))
  apply IsRelPrime.isCoprime
  intro d h1 h2
  have h3 : d ∣ 11*n^3 := by
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right (h1.trans (hz ▸ hD)) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow h2 (by decide : 2 ≠ 0)) _) _)
  exact ((h11.symm.of_isCoprime_of_dvd_left h2).mul_right
    (hd.of_isCoprime_of_dvd_left h1).pow_right).isUnit_of_dvd' (dvd_refl d) h3

end FNSBridge.Cubic11
end

/- Square11 -/
section
namespace FNSBridge.Cubic11
open NumberField
set_option maxHeartbeats 1200000 in

private theorem extract {u v w D J z : ℤ} {α β r s : (𝓞 K)} (h : ¬ 2 ∣ u+v)
    (hc : IsCoprime D J) (hz : D=z^2) (he : α=(u:(𝓞 K))+v*A+w*A^2)
    (hn : Algebra.norm ℤ α=D) (ha : α*β=(D:(𝓞 K))) (hb : α*r+β*s=(J:(𝓞 K))) :
    ∃ t : (𝓞 K), α=t^2 := by
  let _ := cubic_pid
  have hp : IsCoprime α β := by
    have hd := hc.map (Int.castRingHom (𝓞 K))
    change IsCoprime (D:(𝓞 K)) (J:(𝓞 K)) at hd
    apply IsRelPrime.isCoprime
    intro x hx hy
    rw [← ha,← hb] at hd
    exact hd.isUnit_of_dvd' (dvd_mul_of_dvd_left hx _)
      (dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _))
  rw [hz,Int.cast_pow] at ha
  obtain ⟨t,b,ht⟩ := exists_associated_pow_of_mul_eq_pow' hp ha
  have hu : 0 < Algebra.norm ℤ (b:(𝓞 K)) := by
    have hne : α ≠ 0 := by
      intro h0
      apply no_twist h (w:=w) 0
      rw [← he,h0];ring
    have h0 : 0 < Algebra.norm ℤ α := by
      have h1 : Algebra.norm ℤ α ≠ 0 := Algebra.norm_ne_zero_iff.mpr hne
      rw [hn,hz] at h1 ⊢
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm h1)
    rw [← ht,map_mul,map_pow] at h0
    exact pos_of_mul_pos_right h0 (sq_nonneg _)
  rcases unit_cases b b.isUnit hu with ⟨c,hc⟩|⟨c,hc⟩
  · exact ⟨t*c,by rw [← ht,hc,mul_pow]⟩
  · apply (no_twist h (w:=w) (t*c) _).elim
    rw [← he,← ht,hc];ring

variable {m n z : ℤ}
set_option maxHeartbeats 1200000 in

theorem first_square (hm : IsCoprime m n) (hn : ¬ 2 ∣ n)
    (hz : 4*m^3-4*m^2*n+n^3=z^2) : ∃ t : (𝓞 K), (n:(𝓞 K))+A^2*m=t^2 := by
  obtain ⟨h1,h2,h3⟩ := odd_norm hm hn
  have h4 := smooth hm h1 (dvd_refl _) hz
  let β : (𝓞 K) := (n:(𝓞 K))^2-A^2*m*n+(A^4-4)*m^2
  apply extract (u:=n) (v:=0) (w:=m) (β:=β) (s:=A^2)
    (r:= -A^2*n+2*(A^4-4)*m) (by simpa using hn)
    ((h3.pow_right (n:=2)).mul_right h2 |>.mul_right h4) hz (by simp [mul_comm])
  · rw [show (n:(𝓞 K))+A^2*m=(n:(𝓞 K))+(0:ℤ)*A+(m:(𝓞 K))*A^2 by simp [mul_comm],norm_z]
    unfold N;ring
  · unfold β
    push_cast
    linear_combination (m:(𝓞 K))^3*(A^3+2*A^2+2*A+2)*A_relation
  · unfold β
    push_cast
    linear_combination 3*(m:(𝓞 K))^2*(A^3+2*A^2+2*A+2)*A_relation
set_option maxHeartbeats 1200000 in

theorem second_square (hm : IsCoprime m (2*n)) (hn : 2 ∣ n)
    (hz : m^3-2*m^2*n+2*n^3=z^2) : ∃ t : (𝓞 K), (m:(𝓞 K))+(A^2-A)*n=t^2 := by
  obtain ⟨h1,h2⟩ := even_norm hm
  have h3 : 4*m^3-4*m^2*(2*n)+(2*n)^3=(2*z)^2 := by linear_combination 4*hz
  have h4 := smooth hm h1 ⟨4,by ring⟩ h3
  have ho : ¬ 2 ∣ m := prime2.coprime_iff_not_dvd.mp hm.of_mul_right_left.symm
  let β : (𝓞 K) := (m:(𝓞 K))^2-(A^2-A+2)*n*m+(A^4-2*A^3+3*A^2-2*A)*n^2
  apply extract (u:=m) (v:= -n) (w:=n) (β:=β) (s:=1)
    (r:=2*m-(A^2-A+2)*n) (by omega) (h2.mul_right h4) hz (by push_cast;ring)
  · rw [show (m:(𝓞 K))+(A^2-A)*n=(m:(𝓞 K))+((-n:ℤ):(𝓞 K))*A+(n:(𝓞 K))*A^2 by push_cast;ring,norm_z]
    unfold N;ring
  · unfold β
    push_cast
    linear_combination (n:(𝓞 K))^3*(A^3-A^2+A+1)*A_relation
  · unfold β
    push_cast
    ring

end FNSBridge.Cubic11
end

/- Lift11 -/
section
namespace FNSBridge.Cubic11
open NumberField
set_option maxHeartbeats 1250000 in

theorem lift_root {x y : ℚ} (he : eqn x y) :
    ∃ d : K, (x:K)-(a-a^2)/2=d^2 := by
  let m := x.num
  let n : ℤ := x.den
  have hn : 0 < n := by unfold n;exact_mod_cast x.den_pos
  have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm : IsCoprime m n := x.isCoprime_num_den
  have hx : x=(m:ℚ)/n := by unfold m n;rw [Int.cast_natCast,Rat.num_div_den]
  unfold eqn at he
  rw [hx] at he ⊢
  have h : ((4*m^3-4*m^2*n+n^3:ℤ):ℚ)*n=(y*n^2)^2 := by
    push_cast
    field_simp at he
    linear_combination -(n:ℚ)*he
  push_cast
  by_cases ho : 2 ∣ n
  · obtain ⟨k,hk⟩ := ho
    rw [hk] at hm hn h ⊢
    have hh : ((m^3-2*m^2*k+2*k^3:ℤ):ℚ)*(2*k)=(y*((2*k:ℤ):ℚ)^2/2)^2 := by
      push_cast at h ⊢
      linear_combination h/4
    obtain ⟨⟨z,hz⟩,⟨b,hb⟩⟩ := factor_square (D:=m^3-2*m^2*k+2*k^3) hn
      (even_norm hm).1 (by push_cast at hh ⊢;exact hh)
    have hk2 : 2 ∣ k := by
      obtain ⟨i,hi⟩ := prime2.dvd_of_dvd_pow (show (2:ℤ) ∣ b^2 by rw [← hb];exact dvd_mul_right ..)
      rw [hi] at hb
      exact ⟨i^2,by nlinarith⟩
    obtain ⟨t,ht⟩ := second_square hm hk2 hz
    have hb0 : (b:K) ≠ 0 := by exact_mod_cast (show b≠0 by rintro rfl;norm_num at hb;omega)
    have h1 : (m:K)+(a^2-a)*k=(t:K)^2 := by
      have e := congrArg (algebraMap (𝓞 K) K) ht
      simp only [map_add,map_sub,map_mul,map_pow,map_intCast] at e
      exact e
    refine ⟨(t:K)/b,?_⟩
    rw [hb,Int.cast_pow,div_pow,← h1]
    have h2 : (b:K)^2=2*k := by exact_mod_cast hb.symm
    field_simp
    linear_combination (a^2-a)*h2
  · obtain ⟨⟨z,hz⟩,⟨b,hb⟩⟩ := factor_square hn (odd_norm hm ho).1 h
    obtain ⟨t,ht⟩ := first_square hm ho hz
    have hb0 : (b:K) ≠ 0 := by exact_mod_cast (show b≠0 by rintro rfl;norm_num at hb;omega)
    have ha : a ≠ 0 := by
      intro hz
      have h0 := a_relation
      rw [hz] at h0;norm_num at h0
    have h1 : (n:K)+a^2*m=(t:K)^2 := by
      have e := congrArg (algebraMap (𝓞 K) K) ht
      simp only [map_add,map_mul,map_pow,map_intCast] at e
      exact e
    refine ⟨(t:K)/(a*b),?_⟩
    rw [div_pow,← h1,hb,Int.cast_pow]
    field_simp
    ring_nf
    linear_combination (b:K)^2*(a+1)*a_relation

end FNSBridge.Cubic11
end
