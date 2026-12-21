import Conjectures.Goldbach.FcxValues.FifteenGolden
import Conjectures.Goldbach.FcxValues.FifteenIntegral
import Conjectures.Goldbach.FcxValues.FifteenFactors

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.FifteenModular.
-/

/-
SPDX-License-Identifier: Apache-2.0
The case of exponent fifteen. Adapted from Conjectures.Goldbach.FctCube15
under a distinct namespace for this proof.
-/

/- GoldenMod -/
section
namespace LargeFifteen.Golden

theorem red2_zero (x : R) : red 2 x = 0 ↔ (2:R) ∣ x := by
  change _ ↔ algebraMap ℤ R 2 ∣ x
  rw [QuadraticAlgebra.algebraMap_dvd_iff]
  constructor
  · intro h
    have a := congrArg QuadraticAlgebra.re h
    have b := congrArg QuadraticAlgebra.im h
    rw [red_re,QuadraticAlgebra.re_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at a
    rw [red_im,QuadraticAlgebra.im_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    ext
    · rw [red_re,QuadraticAlgebra.re_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact a
    · rw [red_im,QuadraticAlgebra.im_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact b

private def small8 (x : Rn 8) : Prop := x=1 ∨ x=5

private def sq8 (x : Rn 8) : Prop := small8 x ∨ x=⟨1,1⟩ ∨ x=⟨5,5⟩ ∨
    x=⟨2,3⟩ ∨ x=⟨2,7⟩ ∨ x=0 ∨ x=4 ∨ x=⟨0,4⟩ ∨ x=⟨4,4⟩

private theorem square8 {x : R} (hx : IsSquare x) : sq8 (red 8 x) := by
  obtain ⟨⟨a,b⟩,h⟩ := hx.map (red 8)
  rw [h]
  exact (by unfold sq8 small8; decide +kernel :
     ∀ a b : ZMod 8, sq8 ((⟨a,b⟩:Rn 8)*⟨a,b⟩)) a b

private def even8 (x : Rn 8) : Prop := x.re.val % 2 = 0 ∧ x.im.val % 2 = 0

private theorem even8_of {x : R} (hx : red 2 x=0) : even8 (red 8 x) := by
  obtain ⟨ha,hb⟩ : 2 ∣ x.re ∧ 2 ∣ x.im := QuadraticAlgebra.algebraMap_dvd_iff.mp
    (show algebraMap ℤ R 2 ∣ x from (red2_zero x).mp hx)
  unfold even8
  rw [red_re,red_im]
  have a : ((x.re:ZMod 8).val:ℤ) = x.re % 8 := by rw [ZMod.val_intCast]; omega
  have b : ((x.im:ZMod 8).val:ℤ) = x.im % 8 := by rw [ZMod.val_intCast]; omega
  omega

private def X0 (x : Rn 8) : Prop := x=⟨0,3⟩ ∨ x=⟨0,7⟩
private def X1 (x : Rn 8) : Prop := x=⟨5,1⟩ ∨ x=⟨5,5⟩ ∨ x=⟨1,1⟩ ∨ x=⟨1,5⟩

private theorem terminal_table (x d : Rn 8) (hx : even8 (x-red 8 phi)) (hd : small8 d)
    (hy : sq8 (x*(x+red 8 A*d)*(x+red 8 B*d))) : X0 x ∧ X1 (x+red 8 A*d) := by
  have hs : ∀ a b : ZMod 8, let z := (⟨a,b⟩:Rn 8)
    even8 (z-red 8 phi) → (∀ m : ZMod 2, let k := ((1:Rn 8)+4*(m.val:Rn 8))
    sq8 (z*(z+red 8 A*k)*(z+red 8 B*k)) → X0 z ∧ X1 (z+red 8 A*k)) := by
      unfold even8 sq8 small8 X0 X1
      decide +kernel
  obtain ⟨a,b⟩ := x
  rcases hd with rfl|rfl
  · exact hs a b hx 0 hy
  · exact hs a b hx 1 hy

private theorem ktable (r p q : R) (hr : r=1 ∨ r= -1 ∨ r=phi ∨ r= -phi)
    (hp : p=1 ∨ p=3) (hq : q=1 ∨ q=delta) :
    ∀ a b : ZMod 8, let z := red 8 (r*p*q)*(⟨a,b⟩:Rn 8)^2
      (small8 z → r*p*q=1 ∨ r*p*q= -3) ∧
      (X0 z → r*p*q= -phi ∨ r*p*q= 3*phi) ∧
      (X1 z → r*p*q=1 ∨ r*p*q= -3 ∨ r*p*q= -delta*phi ∨ r*p*q=3*delta*phi) := by
  unfold small8 X0 X1
  rcases hr with rfl|rfl|rfl|rfl <;> rcases hp with rfl|rfl <;>
    rcases hq with rfl|rfl <;> decide +kernel

private theorem kcases {x : R} (hx : K x) :
    (small8 (red 8 x) → Small x) ∧
    (X0 (red 8 x) → IsSquareClass x (-phi) ∨ IsSquareClass x (3*phi)) ∧
    (X1 (red 8 x) → Small x ∨ IsSquareClass x (-delta*phi) ∨ IsSquareClass x (3*delta*phi)) := by
  obtain ⟨r,p,q,z,hr,hp,hq,e⟩ := hx
  have h := ktable r p q hr hp hq (red 8 z).re (red 8 z).im
  have ee : red 8 x = red 8 (r*p*q)*(⟨(red 8 z).re,(red 8 z).im⟩:Rn 8)^2 := by
    rw [e,map_mul,map_pow]
  rw [ee]
  refine ⟨?_,?_,?_⟩
  · intro h0
    rcases h.1 h0 with u|u
    · exact .inl ⟨z,by rw [e,u]⟩
    · exact .inr ⟨z,by rw [e,u]⟩
  · intro h0
    rcases h.2.1 h0 with u|u
    · exact .inl ⟨z,by rw [e,u]⟩
    · exact .inr ⟨z,by rw [e,u]⟩
  · intro h0
    rcases h.2.2 h0 with u|u|u|u
    · exact .inl (.inl ⟨z,by rw [e,u]⟩)
    · exact .inl (.inr ⟨z,by rw [e,u]⟩)
    · exact .inr (.inl ⟨z,by rw [e,u]⟩)
    · exact .inr (.inr ⟨z,by rw [e,u]⟩)

private theorem red_one_sq {x : R} (hx : red 2 x=1) : small8 (red 8 (x^2)) := by
  have he := even8_of (x:=x-1) (by rw [map_sub,map_one,hx,sub_self])
  rw [map_sub,map_one] at he
  rw [map_pow]
  rcases hq : red 8 x with ⟨a,b⟩
  rw [hq] at he
  exact (by unfold even8 small8; decide +kernel :
    ∀ a b : ZMod 8, even8 ((⟨a,b⟩:Rn 8)-1) → small8 ((⟨a,b⟩:Rn 8)^2)) a b he

theorem mod_term {x d : R} (h : P x d) (hx : red 2 x=red 2 phi) (hd : red 2 d=1)
    (h0 : K x) (h1 : K (x+A*d^2)) :
    (IsSquareClass x (-phi) ∨ IsSquareClass x (3*phi)) ∧
    (Small (x+A*d^2) ∨ IsSquareClass (x+A*d^2) (-delta*phi) ∨
      IsSquareClass (x+A*d^2) (3*delta*phi)) := by
  have hy := square8 h
  rw [map_mul,map_mul,map_add,map_mul,map_add,map_mul] at hy
  have he := even8_of (x:=x-phi) (by rw [map_sub,hx,sub_self])
  rw [map_sub] at he
  obtain ⟨ha,hb⟩ := terminal_table _ _ he (red_one_sq hd) hy
  rw [←map_mul,←map_add] at hb
  exact ⟨(kcases h0).2.1 ha,(kcases h1).2.2 hb⟩


private theorem main_table (x : Rn 8) (hx : even8 (x-1))
    (hs : sq8 (x*(x+4)*(x+4))) : small8 x ∧ small8 (x+4) := by
  obtain ⟨a,b⟩ := x
  exact (by unfold even8 sq8 small8; decide +kernel : ∀ a b : ZMod 8, let z := (⟨a,b⟩ : Rn 8)
    even8 (z-1) → sq8 (z*(z+4)*(z+4)) → small8 z ∧ small8 (z+4)) a b hx hs

theorem mod_main {x d : R} (h : P x (2*d)) (hx : red 2 x=1) (hd : red 2 d=0 ∨ red 2 d=1)
    (h0 : K x) (h1 : K (x+A*(2*d)^2)) (h2 : K (x+B*(2*d)^2)) :
    Small x ∧ Small (x+A*(2*d)^2) ∧ Small (x+B*(2*d)^2) := by
  have hy := square8 h
  rw [map_mul,map_mul,map_add,map_mul,map_add,map_mul] at hy
  have he := even8_of (x:=x-1) (by rw [map_sub,map_one,hx,sub_self])
  rw [map_sub,map_one] at he
  suffices hh : small8 (red 8 x) ∧ small8 (red 8 x + red 8 A * red 8 ((2*d)^2)) ∧
      small8 (red 8 x + red 8 B * red 8 ((2*d)^2)) by
    rw [← map_mul,← map_add,←map_mul,←map_add] at hh
    exact ⟨(kcases h0).1 hh.1,(kcases h1).1 hh.2.1,(kcases h2).1 hh.2.2⟩
  rcases hd with hz|hz
  · obtain ⟨z,rfl⟩ := (red2_zero d).mp hz
    have hm : red 8 ((2*(2*z))^2)=0 := by
      rw [show (2*(2*z))^2=(16:R)*z^2 by ring,map_mul,
        show red 8 16=0 by decide +kernel,zero_mul]
    rw [hm,mul_zero,mul_zero,add_zero] at hy ⊢
    have hh : small8 (red 8 x) := by
      rcases hq : red 8 x with ⟨a,b⟩
      rw [hq] at he hy
      exact (by unfold even8 sq8 small8; decide +kernel : ∀ a b : ZMod 8, let z := (⟨a,b⟩:Rn 8)
        even8 (z-1) → sq8 (z*z*z) → small8 z) a b he hy
    exact ⟨hh,hh,hh⟩
  · have hm : red 8 ((2*d)^2)=4 := by
      rw [mul_pow,map_mul]
      rcases red_one_sq hz with e|e <;> rw [e] <;> decide +kernel
    have ma : red 8 A*4=4 := by decide +kernel
    have mb : red 8 B*4=4 := by decide +kernel
    rw [hm,ma,mb] at hy ⊢
    have hh := main_table _ he hy
    exact ⟨hh.1,hh.2,hh.2⟩

end LargeFifteen.Golden
end

/- GoldenDescent -/
section
namespace LargeFifteen.Golden

private theorem red_ne {x : R} (h : red 2 x ≠ 0) : x≠0 := by
  intro e
  rw [e,map_zero] at h
  contradiction

private theorem classes {x d : R} (h : P x d) (h0 : red 2 x≠0) (h1 : red 2 (x+A*d^2)≠0)
    (h2 : red 2 (x+B*d^2)≠0) : K x ∧ K (x+A*d^2) ∧ K (x+B*d^2) := by
  exact squareclasses h (mt (red2_zero _).mpr h0) (mt (red2_zero _).mpr h1) (mt (red2_zero _).mpr h2)

private theorem terminal {x d : R} (h : P x d) (hx : red 2 x=red 2 phi) (hd : red 2 d=1) :
    False := by
  have h0 : red 2 x≠0 := by rw [hx]; decide +kernel
  have h1 : red 2 (x+A*d^2)≠0 := by rw [map_add,map_mul,map_pow,hx,hd]; decide +kernel
  have h2 : red 2 (x+B*d^2)≠0 := by rw [map_add,map_mul,map_pow,hx,hd]; decide +kernel
  obtain ⟨k0,k1,_⟩ := classes h h0 h1 h2
  obtain ⟨m0,m1⟩ := mod_term h hx hd k0 k1
  obtain ⟨s0,s1⟩ := signs_term h (red_ne h0) (red_ne h1) (red_ne h2) m0 m1
  exact no_three (red_ne h0) (red_ne (hd ▸ one_ne_zero)) s0 s1

private theorem square_point {x d : R} (h : P x (2*d)) (hx : red 2 x=1)
    (hd : red 2 d=0 ∨ red 2 d=1) :
    IsSquare x ∧ IsSquare (x+A*(2*d)^2) ∧ IsSquare (x+B*(2*d)^2) := by
  have h0 : red 2 x≠0 := by rw [hx]; exact one_ne_zero
  have h1 : red 2 (x+A*(2*d)^2)≠0 := by
    rw [map_add,map_mul,map_pow,map_mul,hx, show red 2 2=0 by decide +kernel,zero_mul]
    decide +kernel
  have h2 : red 2 (x+B*(2*d)^2)≠0 := by
    rw [map_add,map_mul,map_pow,map_mul,hx, show red 2 2=0 by decide +kernel,zero_mul]
    decide +kernel
  obtain ⟨k0,k1,k2⟩ := classes h h0 h1 h2
  obtain ⟨m0,m1,m2⟩ := mod_main h hx hd k0 k1 k2
  exact signs_main h (red_ne h0) (red_ne h1) (red_ne h2) m0 m1 m2

private theorem square_reduction {u : R} (hu : red 2 (u^2)=1) : red 2 u=1 := by
  rw [map_pow] at hu
  rcases he : red 2 u with ⟨a,b⟩
  rw [he] at hu
  exact (by decide +kernel : ∀ a b : ZMod 2, (⟨a,b⟩:Rn 2)^2=1 → (⟨a,b⟩:Rn 2)=1) a b hu

private theorem half_term {u d r : R} (hu : red 2 u=1) (hr : red 2 r=1)
    (hd : red 2 d=0 ∨ red 2 d=1) (hh : IsSquare (u^2+r*(2*d)^2)) :
    ∃ l : R, l*(u+l)=r*d^2 ∧ red 2 l=red 2 d*red 2 phi := by
  let _ := domain
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp hh
  have hv' : red 2 v=1 := by
    apply square_reduction
    rw [←hv,map_add,map_pow,map_mul,map_pow,map_mul,hu,hr,show red 2 2=0 by decide +kernel,zero_mul]
    decide +kernel
  obtain ⟨l,hl⟩ := (red2_zero (v-u)).mp (by rw [map_sub,hu,hv',sub_self])
  have he : l*(u+l)=r*d^2 := by
    rw [show v=u+2*l by linear_combination hl] at hv
    apply mul_left_cancel₀ (show (4:R) ≠ 0 by norm_num)
    linear_combination -hv
  have hmod := congrArg (red 2) he
  simp only [map_mul,map_add,map_pow,hu,hr,one_mul] at hmod
  have hr' : red 2 l=red 2 d*red 2 phi ∨ -1-red 2 l=red 2 d*red 2 phi := by
    rcases hf : red 2 l with ⟨a,b⟩
    rw [hf] at hmod
    rcases hd with hd|hd <;> rw [hd] at hmod ⊢
    · exact (by decide +kernel : ∀ a b : ZMod 2, let e := (⟨a,b⟩:Rn 2)
        e*(1+e)=0^2 → e=0*red 2 phi ∨ -1-e=0*red 2 phi) a b hmod
    · exact (by decide +kernel : ∀ a b : ZMod 2, let e := (⟨a,b⟩:Rn 2)
        e*(1+e)=1^2 → e=1*red 2 phi ∨ -1-e=1*red 2 phi) a b hmod
  rcases hr' with h|h
  · exact ⟨l,he,h⟩
  · exact ⟨-u-l,by linear_combination he,by rw [map_sub,map_neg,hu,h]⟩

private theorem halve {x d : R} (h : P x (2*d)) (hx : red 2 x=1)
    (hd : red 2 d=0 ∨ red 2 d=1) :
    ∃ y : R, P y d ∧ (red 2 d=0 → red 2 y=1) ∧ (red 2 d=1 → red 2 y=red 2 phi) := by
  obtain ⟨a,b,c⟩ := square_point h hx hd
  obtain ⟨u,rfl⟩ := (isSquare_iff_exists_sq _).mp a
  have hu := square_reduction hx
  obtain ⟨l,hl,hml⟩ := half_term hu (by decide +kernel : red 2 A=1) hd b
  obtain ⟨m,hm,hmm⟩ := half_term hu (by decide +kernel : red 2 B=1) hd c
  let y := (u+l)*(u+m)
  have hy : red 2 y=(1+red 2 d*red 2 phi)^2 := by
    unfold y
    rw [map_mul,map_add,map_add,hu,hml,hmm,sq]
  refine ⟨y,?_,fun he => by rw [hy,he,zero_mul,add_zero,one_pow],
    fun he => by rw [hy,he]; decide +kernel⟩
  have he : y+A*d^2=(u+l)*(u+l+m) := by unfold y; linear_combination -hl
  have hf : y+B*d^2=(u+m)*(u+l+m) := by unfold y; linear_combination -hm
  refine ⟨(u+l)*(u+m)*(u+l+m),?_⟩
  rw [he,hf]
  unfold y
  ring

private theorem descent (d : ℤ) (hd : d≠0) (x : R) (hx : red 2 x=1) (h : P x (2*d)) : False := by
  have hd' : red 2 (d:R)=0 ∨ red 2 (d:R)=1 := by
    rw [map_intCast]
    exact (by decide +kernel : ∀ e : ZMod 2, (⟨e,0⟩:Rn 2)=0 ∨ (⟨e,0⟩:Rn 2)=1) d
  obtain ⟨y,hy,h0,h1⟩ := halve h hx hd'
  rcases hd' with he|ho
  · have he' : (2:ℤ) ∣ d :=
      (QuadraticAlgebra.algebraMap_dvd_iff.mp
        (show algebraMap ℤ R 2 ∣ (d:R) from (red2_zero _).mp he)).1
    obtain ⟨z,hz⟩ := he'
    have hz' : (d:R)=2*z := by exact_mod_cast hz
    exact descent z (by omega) y (h0 he) (by rw [←hz']; exact hy)
  · exact terminal hy (h1 ho) ho
termination_by d.natAbs
decreasing_by omega

theorem no_point {c d : ℤ} (ho : c % 2 = 1) (he : d % 2 = 0) (hd : d ≠ 0)
    (h : P ((c:R)^2) (d:R)) : False := by
  obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero he
  have hz' : (d:R)=2*z := by exact_mod_cast hz
  rw [hz'] at h
  apply descent z (by omega) _ _ h
  have hc : red 2 (c:R)=1 := by
    have hc' : c=2*(c/2)+1 := by omega
    rw [map_intCast, hc',Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat]
    rw [show (2:Rn 2)=0 by decide +kernel,zero_mul,zero_add]
  rw [map_pow,hc,one_pow]

end LargeFifteen.Golden
end

/- ToGolden -/
section
namespace LargeFifteen.Golden

private theorem table4 (x : Rn 4) :
    (-1)*x^2 ≠ 1 ∧ red 4 phi*x^2 ≠ 1 ∧ -(red 4 phi)*x^2 ≠ 1 := by
  obtain ⟨a,b⟩ := x
  exact (by decide +kernel :
    ∀ a b : ZMod 4, let x := (⟨a,b⟩:Rn 4)
      (-1)*x^2 ≠ 1 ∧ red 4 phi*x^2 ≠ 1 ∧ -(red 4 phi)*x^2 ≠ 1) a b

private theorem sq_from_norm {x y z k : R} (hcop : IsCoprime (x*y) k)
    (hd : y-x ∣ k^2) (hn : x*y=z^2) (hr : red 4 x=1) : IsSquare x := by
  let _ := domain
  let _ := principal
  have hxy : IsCoprime x y := by
    have hh : IsCoprime x (y-x) := hcop.of_mul_left_left.pow_right.of_isCoprime_of_dvd_right hd
    exact IsCoprime.of_add_mul_left_right (z:= -1) (by simpa [sub_eq_add_neg] using hh)
  obtain ⟨d,⟨u,hu⟩⟩ := exists_associated_pow_of_mul_eq_pow' hxy hn
  obtain ⟨q,b,hq,hb⟩ := unit_class u.isUnit
  have hx : x=q*(d*b)^2 := by rw [← hu,hb]; ring
  rw [hx,map_mul,map_pow] at hr
  have ht := table4 (red 4 (d*b))
  rcases hq with rfl|rfl|rfl|rfl
  · rw [hx,one_mul]
    exact IsSquare.sq _
  · rw [map_neg,map_one] at hr
    exact False.elim (ht.1 hr)
  · exact False.elim (ht.2.1 hr)
  · rw [map_neg] at hr
    exact False.elim (ht.2.2 hr)

private theorem mod4 {c d : ℤ} (ho : c % 2 = 1) (he : d % 2 = 0) (k : R) :
    red 4 ((c:R)^2+k*(d:R)^2) = 1 := by
  have hc : c^2 % 4 = 1 := FctCube9.Quad.odd_sq_mod4 c ho
  have hd : (4:ℤ) ∣ d^2 := pow_dvd_pow_of_dvd (by omega : (2:ℤ) ∣ d) 2
  obtain ⟨m,hm⟩ := (show (4:ℤ) ∣ c^2-1 by omega)
  obtain ⟨n,hn⟩ := hd
  have hm' : (c:R)^2=4*(m:R)+1 := by exact_mod_cast (show c^2=4*m+1 by omega)
  have hn' : (d:R)^2=4*(n:R) := by exact_mod_cast hn
  rw [hm',hn',map_add,map_add,map_one,map_mul,map_mul,map_mul,map_ofNat,
    show (4:Rn 4)=0 by decide]
  ring

theorem to_Golden {a c d m : ℤ} (hc : IsCoprime c d) (ho : c % 2 = 1) (he : d % 2 = 0)
    (h3 : ¬(3:ℤ) ∣ c) (h5 : ¬(5:ℤ) ∣ c) (ha : a^2=G c d) (hm : m^2=c^4-45*d^4) :
    P ((c : R)^2) (d : R) := by
  have hp : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_five
  have h30 : IsCoprime c 30 :=
    (Int.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬(2:ℤ) ∣ c)).symm.mul_right
      ((Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.mul_right (hp.coprime_iff_not_dvd.mpr h5).symm)
  have hcp : IsCoprime (c^4) (30*d) := (h30.mul_right hc).pow_left
  have hcm : IsCoprime (m^2) (30*d) := by
    obtain ⟨u,hu⟩ := (show (2:ℤ) ∣ d by omega)
    rw [hm,show c^4-45*d^4=c^4+30*d*(-3*u*d^2) by rw [hu]; ring]
    exact hcp.add_mul_left_left _
  have hca : IsCoprime (a^2) (30*d) := by
    obtain ⟨u,hu⟩ := (show (2:ℤ) ∣ d by omega)
    rw [ha,show G c d=c^4+30*d*(c^2*d+3*u*d^2) by unfold G; rw [hu]; ring]
    exact hcp.add_mul_left_left _
  have hd : delta^2=5 := by decide
  have hs : IsSquare ((c:R)^2 + A*(d:R)^2) := by
    have hn : ((c:R)^2 + A*(d:R)^2)*((c:R)^2-A*(d:R)^2)=(m:R)^2 := by
      have hm' : (m:R)^2=(c:R)^4-45*(d:R)^4 := by exact_mod_cast hm
      unfold A
      linear_combination -hm'-9*(d:R)^4*hd
    apply sq_from_norm (k:=30*(d:R)) _ _ hn (mod4 ho he A)
    · rw [hn]
      simpa using hcm.map (Int.castRingHom R)
    · refine ⟨-30*delta,?_⟩
      unfold A
      linear_combination -180*(d:R)^2*hd
  have ht : IsSquare ((c:R)^2 + B*(d:R)^2) := by
    have hn : ((c:R)^2+B*(d:R)^2)*((c:R)^2+(15+6*delta)*(d:R)^2)=(a:R)^2 := by
      unfold G at ha
      have ha' : (a:R)^2=(c:R)^4+30*(c:R)^2*(d:R)^2+45*(d:R)^4 := by exact_mod_cast ha
      unfold B
      linear_combination -ha'-36*(d:R)^4*hd
    apply sq_from_norm (k:=30*(d:R)) _ _ hn (mod4 ho he B)
    · rw [hn]
      simpa using hca.map (Int.castRingHom R)
    · refine ⟨15*delta,?_⟩
      unfold B
      linear_combination -180*(d:R)^2*hd
  exact ((IsSquare.sq (c:R)).mul hs).mul ht

end LargeFifteen.Golden
end

/- CloseAB -/
section
namespace LargeFifteen

theorem excludeAB {s t σ h Y : ℤ} (ha : ABCandidate s t σ h Y) : False := by
  obtain ⟨v,w,hst,hs3,hc,h3,hv,hw,hy,hcases⟩ := reduceAB ha
  have hn : w ≠ 0 := by
    rintro rfl
    have hu := Int.isUnit_iff.mp (hc.isUnit_of_dvd (dvd_zero v))
    rcases hu with rfl|rfl <;> norm_num at hy
  rcases hcases with ⟨m,r,hm,hr,ht,hs⟩|⟨m,r,hm,hr,_,ht⟩|⟨hs,ht⟩
  · exact hn (HDescent.closeH hst hc h3 hs3 hv hm hr ht hs)
  · obtain ⟨a,c,d,hcd,ho,he,hd,h3c,h5c,ha,hm'⟩ := reduceG hc h3 hm hr ht hv hw hn
    exact Golden.no_point ho he hd (Golden.to_Golden hcd ho he h3c h5c ha hm')
  · exact no_plus_four hc h3 hv hw hs ht

end LargeFifteen
end
