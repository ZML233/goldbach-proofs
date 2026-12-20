import Conjectures.Goldbach.FnsIrreducibility.Proof067

/- Half11 -/
section
namespace FNSBridge.Cubic11
open Module
set_option maxHeartbeats 1200000 in

private theorem coords (d : K) : ∃ u v w : ℚ, d=(u:K)+v*a+w*a^2 := by
  let c := basis3.equivFun d
  refine ⟨c 0,c 1,c 2,?_⟩
  have h : basis3.equivFun.symm c=d := basis3.equivFun.symm_apply_apply d
  rw [← h,Basis.equivFun_symm_apply,Fin.sum_univ_three]
  norm_num [basis3_apply,Algebra.smul_def]
set_option maxHeartbeats 1200000 in

private theorem unique {u v w : ℚ} (he : (u:K)+v*a+w*a^2=0) : u=0 ∧ v=0 ∧ w=0 := by
  have hh : basis3.equivFun.symm ![u,v,w] = 0 := by
    rw [Basis.equivFun_symm_apply,Fin.sum_univ_three]
    norm_num [basis3_apply,Algebra.smul_def]
    exact he
  have hv := congrArg basis3.equivFun hh
  rw [LinearEquiv.apply_symm_apply,map_zero] at hv
  exact ⟨congrFun hv 0,congrFun hv 1,congrFun hv 2⟩
set_option maxHeartbeats 1200000 in

def S (u v _w : ℚ) := 3*u+2*v
set_option maxHeartbeats 1200000 in
def T (u v w : ℚ) := 3*u^2+4*u*v+2*v^2-2*v*w-4*w^2
set_option maxHeartbeats 1200000 in

private theorem symm_eq {x : ℚ} {d : K} (hd : (x:K)-(a-a^2)/2=d^2) :
    ∃ p q r : ℚ, p^2-2*q=3*x-1 ∧ q^2-2*p*r=3*x^2-2*x ∧ 4*r^2=4*x^3-4*x^2+1 := by
  obtain ⟨u,v,w,rfl⟩ := coords d
  let b := u^2+4*v*w+4*w^2
  let c := 2*u*v-4*v*w-2*w^2
  let e := 2*u*w+v^2+4*v*w+2*w^2
  obtain ⟨hb,hc,he⟩ := unique (u:=b-x) (v:=c+1/2) (w:=e-1/2) (by
    unfold b c e
    push_cast
    linear_combination -hd-(2*v*w+(a+2)*w^2)*a_relation)
  have h : b=x := sub_eq_zero.mp hb
  have i : c= -1/2 := by linarith
  have j : e=1/2 := sub_eq_zero.mp he
  refine ⟨S u v w,T u v w,N u v w,?_,?_,?_⟩
  · rw [← show S b c e=3*x-1 by rw [h,i,j];unfold S;ring]
    unfold S T b c
    ring
  · rw [← show T b c e=3*x^2-2*x by rw [h,i,j];unfold T;ring]
    unfold S T N b c e
    ring
  · rw [← show 4*N b c e=4*x^3-4*x^2+1 by rw [h,i,j];unfold N;ring]
    unfold N b c e
    ring
set_option maxHeartbeats 1200000 in

theorem half {x y : ℚ} (h : eqn x y) :
    ∃ u v : ℚ, eqn u v ∧ u^4-2*u+1=x*(4*u^3-4*u^2+1) := by
  obtain ⟨d,hd⟩ := lift_root h
  obtain ⟨p,q,r,h1,h2,h3⟩ := symm_eq hd
  refine ⟨x+q,2*(p*q-r),?_,?_⟩
  · unfold eqn
    linear_combination 4*q^2*h1+4*q*h2+h3
  · linear_combination 4*r^2*h1+(q^2-3*x^2+2*x+2*p*r)*h2+(2*q+3*x-1)*h3

end FNSBridge.Cubic11
end

/- Double11 -/
section
namespace FNSBridge.Cubic11
variable {m n : ℤ}
set_option maxHeartbeats 950000 in

def disc (m n : ℤ) := 4*m^3-4*m^2*n+n^3
set_option maxHeartbeats 950000 in
def top (m n : ℤ) := m^4-2*m*n^3+n^4
set_option maxHeartbeats 950000 in

theorem square_disc {v : ℚ} (hm : IsCoprime m n) (hn : 0 < n) (h : eqn ((m:ℚ)/n) v) :
    ∃ t : ℤ, disc m n=t^2 := by
  have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold eqn at h
  have e : ((disc m n):ℚ)*n=(v*n^2)^2 := by
    unfold disc
    push_cast
    field_simp at h
    linear_combination -(n:ℚ)*h
  by_cases ho : 2 ∣ n
  · obtain ⟨k,rfl⟩ := ho
    obtain ⟨b,hb⟩ := (factor_square (D:=m^3-2*m^2*k+2*k^3) (y:=v*(2*k)^2/2)
      hn (even_norm hm).1 (by
        unfold disc at e
        push_cast at e ⊢
        linear_combination e/4)).1
    refine ⟨2*b,?_⟩
    unfold disc
    linear_combination 4*hb
  · exact (factor_square hn (odd_norm hm ho).1 e).1
set_option maxHeartbeats 950000 in

theorem disc_pos {t : ℤ} (hm : IsCoprime m n) (hz : disc m n=t^2) : 0 < disc m n := by
  have h : disc m n ≠ 0 := by
    intro he
    have hf := (ZMod.intCast_zmod_eq_zero_iff_dvd (disc m n) 3).mpr (by rw [he];simp)
    unfold disc at hf
    push_cast at hf
    have hh : ∀ x y : ZMod 3, 4*x^3-4*x^2*y+y^3=0 → x=0 ∧ y=0 := by decide
    obtain ⟨a,b⟩ := hh _ _ hf
    exact (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (3:ℤ).natAbs)).not_isUnit
      (hm.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp a)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp b))
  exact lt_of_le_of_ne (by rw [hz];exact sq_nonneg _) (Ne.symm h)
set_option maxHeartbeats 950000 in

theorem reduced_double {t : ℤ} (hm : IsCoprime m n) (hz : disc m n=t^2) :
    IsCoprime (top m n) (n*disc m n) := by
  have h1 : IsCoprime (top m n) n := by
    rw [show top m n=m^4+(n^3-2*m*n^2)*n by unfold top;ring]
    exact hm.pow_left.add_mul_right_left _
  have h2 : IsCoprime (disc m n) m := by
    rw [show disc m n=n^3+(4*m^2-4*m*n)*m by unfold disc;ring]
    exact hm.symm.pow_left.add_mul_right_left _
  have h3 : IsCoprime (disc m n) (3*m-2*n) := by
    by_cases ho : 2 ∣ n
    · obtain ⟨k,rfl⟩ := ho
      have hd : disc m (2*k)=4*(m^3-2*m^2*k+2*k^3) := by unfold disc;ring
      have hn := smooth hm (even_norm hm).1 (dvd_of_mul_left_eq _ hd.symm) hz
      have ha : ¬ 2 ∣ m := prime2.coprime_iff_not_dvd.mp hm.of_mul_right_left.symm
      rw [hd,show (4:ℤ)=2^2 by decide]
      exact ((prime2.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ 3*m-2*(2*k))).pow_left).mul_left hn
    · exact smooth hm (odd_norm hm ho).1 (dvd_refl _) hz
  refine h1.mul_right ?_
  rw [show top m n=(m*(3*m-2*n))^2+(n-2*m)*disc m n by unfold top disc;ring]
  exact (h2.mul_right h3).symm.pow_left.add_mul_right_left _

end FNSBridge.Cubic11
end

/- Points11 -/
section
namespace FNSBridge.Cubic11
set_option maxHeartbeats 1000000 in

private theorem grow {m n : ℤ} (hn : 0 < n) (h : 0 < disc m n)
    (h0 : m ≠ 0) (h1 : m ≠ n) :
    m.natAbs+n.natAbs < (top m n).natAbs+(n*disc m n).natAbs := by
  have hd : 0 < n*disc m n := mul_pos hn h
  have g (r : ℤ) (hr : 1 ≤ r) : r ≤ r^4 := by
    simpa using (pow_le_pow_right₀ hr (by decide : 1 ≤ 4))
  by_cases hm : m < 0
  · have hx : -m+n ≤ top m n := by
      unfold top
      nlinarith only [g (-m) (by omega),g n hn,mul_nonpos_of_nonpos_of_nonneg hm.le
        (pow_nonneg hn.le 3)]
    omega
  have h2 : m+n < n*disc m n := by
    by_cases hu : n < m
    · have ht : 4*m^2 ≤ 4*m^2*(m-n) := le_mul_of_one_le_right (by positivity) (by omega)
      have hh : m+n < disc m n := by
        unfold disc
        nlinarith [show 0 < n^3 by positivity,show 1 ≤ m by omega]
      exact hh.trans_le (le_mul_of_one_le_left h.le hn)
    · have hl : 11*n^3 ≤ 27*disc m n := by
        unfold disc
        nlinarith only [mul_nonneg (sq_nonneg (3*m-2*n)) (show 0 ≤ 3*m+n by omega)]
      have h8 : 8 ≤ n^3 := by exact (show (2:ℤ)^3 ≤ n^3 from pow_le_pow_left₀ (by decide) (by omega) 3)
      have h3 : 3 ≤ disc m n := by omega
      nlinarith
  omega
set_option maxHeartbeats 1000000 in

def height (x : ℚ) := x.num.natAbs+x.den
set_option maxHeartbeats 1000000 in

theorem smaller {u v x : ℚ} (he : eqn u v) (hu : u^4-2*u+1=x*(4*u^3-4*u^2+1))
    (h0 : x ≠ 0) (h1 : x ≠ 1) : height u < height x := by
  let m := u.num
  let n : ℤ := u.den
  have hn : 0 < n := by unfold n;exact_mod_cast u.den_pos
  have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm : IsCoprime m n := u.isCoprime_num_den
  have e : u=(m:ℚ)/n := by unfold m n;rw [Int.cast_natCast,Rat.num_div_den]
  rw [e] at he hu
  obtain ⟨t,ht⟩ := square_disc hm hn he
  have hd := disc_pos hm ht
  have hnd := mul_pos hn hd
  have hcop := Int.isCoprime_iff_nat_coprime.mp (reduced_double hm ht)
  have hx : x=(top m n:ℚ)/((n*disc m n:ℤ):ℚ) := by
    rw [eq_div_iff (by exact_mod_cast hnd.ne')]
    unfold top disc
    push_cast
    field_simp at hu
    linear_combination -hu
  have hg : m ≠ 0 := by
    intro h
    rw [h] at hu
    simp at hu
    exact h1 hu.symm
  have hf : m ≠ n := by
    intro h
    rw [h,div_self hnq] at hu
    norm_num at hu
    exact h0 hu.symm
  unfold height
  rw [hx,Rat.num_div_eq_of_coprime hnd hcop]
  have hh := grow hn hd hg hf
  have hh' := Rat.den_div_eq_of_coprime hnd hcop
  change m.natAbs+u.den < _
  unfold n at hh hh' ⊢
  omega
set_option maxHeartbeats 1000000 in

theorem rational_points (x y : ℚ) (he : eqn x y) : x=0 ∨ x=1 := by
  induction x using (measure height).wf.induction generalizing y with
  | h x ih =>
    by_contra! hn
    obtain ⟨u,v,hv,hu⟩ := half he
    rcases ih u (smaller hv hu hn.1 hn.2) v hv with rfl|rfl <;> norm_num at hu <;> tauto

end FNSBridge.Cubic11
end

/- Velu11 -/
section
namespace FNSBridge.Mod11
set_option maxHeartbeats 1900000 in

def kernelD (x : ℚ) := 5*x^2+5*x-29
set_option maxHeartbeats 1900000 in
def quart0 (x : ℚ) := x^4+15*x^3+120*x^2+200*x+155
set_option maxHeartbeats 1900000 in
def quart1 (x : ℚ) := x^4+x^3+11*x^2+41*x+101
set_option maxHeartbeats 1900000 in
def dualB (x : ℚ) := x^6+3*x^5-54*x^4+613*x^3+1752*x^2+8585*x+6451
set_option maxHeartbeats 1900000 in

theorem no_extra (x : ℚ) : kernelD x ≠ 0 ∧ quart0 x ≠ 0 ∧ quart1 x ≠ 0 := by
  let m := x.num
  let n : ℤ := x.den
  have hn : (n:ℚ) ≠ 0 := by unfold n;exact_mod_cast x.den_ne_zero
  have hc : IsCoprime m n := x.isCoprime_num_den
  have ho : (m:ZMod 2) ≠ 0 ∨ (n:ZMod 2) ≠ 0 := by
    by_contra! h
    exact Cubic11.prime2.not_isUnit (hc.isUnit_of_dvd'
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h.1)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h.2))
  have h : ∀ i j : ZMod 2, i ≠ 0 ∨ j ≠ 0 →
      5*i^2+5*i*j-29*j^2 ≠ 0 ∧ i^4+15*i^3*j+120*i^2*j^2+200*i*j^3+155*j^4 ≠ 0 ∧
      i^4+i^3*j+11*i^2*j^2+41*i*j^3+101*j^4 ≠ 0 := by decide +kernel
  obtain ⟨h0,h1,h2⟩ := h m n ho
  have ne (r : ℤ) (hh : (r:ZMod 2) ≠ 0) : (r:ℚ) ≠ 0 := by
    intro e
    have h' : r=0 := by exact_mod_cast e
    simp [h'] at hh
  rw [show x=(m:ℚ)/n from by unfold m n; rw [Int.cast_natCast,Rat.num_div_den]]
  have a := ne (5*m^2+5*m*n-29*n^2) (by push_cast;exact h0)
  have b := ne (m^4+15*m^3*n+120*m^2*n^2+200*m*n^3+155*n^4) (by push_cast;exact h1)
  have c := ne (m^4+m^3*n+11*m^2*n^2+41*m*n^3+101*n^4) (by push_cast;exact h2)
  push_cast at a b c
  unfold kernelD quart0 quart1
  refine ⟨fun e => a ?_,fun e => b ?_,fun e => c ?_⟩ <;> field_simp at e <;> linear_combination e
set_option maxHeartbeats 1900000 in

theorem x0_points {x y : ℚ} (h : y^2=4*x^3-4*x^2-40*x-79) : x=5 ∨ x=16 := by
  obtain ⟨hd,h0,h1⟩ := no_extra x
  let u := (x-5)*quart0 x/kernelD x^2
  let v := y*dualB x/kernelD x^3
  have he : Cubic11.eqn u v := by
    unfold Cubic11.eqn u v
    rw [div_pow,mul_pow,h]
    field_simp
    unfold kernelD quart0 dualB
    ring
  rcases Cubic11.rational_points u v he with e|e
  · left
    rw [div_eq_zero_iff] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp (e.resolve_right (pow_ne_zero _ hd))).resolve_right h0)
  · right
    have hi : (x-16)*quart1 x=0 := by
      rw [div_eq_one_iff_eq (pow_ne_zero _ hd)] at e
      unfold quart1
      unfold kernelD quart0 at e
      linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right h1)

end FNSBridge.Mod11
end
