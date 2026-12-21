import Conjectures.Goldbach.FcxValues.FifteenIntegral

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.FifteenFactors.
-/

/-
SPDX-License-Identifier: Apache-2.0
The case of exponent fifteen. Adapted from Conjectures.Goldbach.FctCube15
under a distinct namespace for this proof.
-/

/- Factors -/
section
namespace LargeFifteen

private theorem square_mod_eight {x : ℤ} (ho : x % 2 = 1) : x^2 % 8 = 1 := by
  rw [sq,Int.mul_emod]
  rcases (show x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 by omega) with h|h|h|h <;>
    rw [h] <;> decide

private theorem seven_table : ∀ x y : ZMod 7,
    let a := x^2
    let g := a^4+30*a^2*y^2+45*y^4
    let f := 5*a^4+30*a^2*y^2+9*y^4
    (∀ r : ZMod 7, g=r^2 → ∀ t : ZMod 7, t^2=a*g+2*(y*f) → y=0) := by
  decide +kernel

theorem moreG {v w m r t : ℤ} (hm : v=m^2) (hr : G v w = r^2)
    (ht : t^2=v*G v w+2*(w*H v w)) (ho : v % 2 = 1) (he : w % 2 = 0) :
    (28:ℤ) ∣ w := by
  have h7 : (7:ℤ) ∣ w := by
    change ((7:ℕ):ℤ) ∣ w
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    subst v
    unfold G H at *
    have hr' := congrArg (fun a : ℤ => (a : ZMod 7)) hr
    have ht' := congrArg (fun a : ℤ => (a : ZMod 7)) ht
    push_cast at hr' ht'
    exact seven_table m w r hr' t ht'
  have h4 : (4:ℤ) ∣ w := by
    have hm' : m % 2 = 1 := by
      by_contra h
      have hd : (2:ℤ) ∣ m := by omega
      have h' : (2:ℤ) ∣ v := hm ▸ dvd_pow hd (by decide)
      omega
    have hv := square_mod_eight hm'
    rw [← hm] at hv
    have hw : (2:ℤ) ∣ w^4 := dvd_pow (by omega) (by decide)
    have hv4 : v^4 % 2 = 1 := by
      rw [show v^4=(v^2)^2 by ring,sq,Int.mul_emod,show v^2 % 2 = 1 by rw [sq,Int.mul_emod,ho]; decide]
      decide
    have hh : H v w % 2 = 1 := by
      unfold H
      rw [mul_assoc 30]
      omega
    have hg : G v w % 2 = 1 := by
      unfold G
      rw [mul_assoc 30]
      omega
    have hg8 : G v w % 8 = 1 := by
      rw [hr] at hg ⊢
      apply square_mod_eight
      by_contra h
      have h' : (2:ℤ) ∣ r^2 := dvd_pow (by omega) (by decide)
      omega
    have hp : (v*G v w) % 8 = 1 := by rw [Int.mul_emod,hv,hg8]; decide
    have ht8 := square_mod_eight (x:=t) (by
      by_contra h
      have h' : (2:ℤ) ∣ t^2 := dvd_pow (by omega) (by decide)
      omega)
    have hc : IsCoprime (4:ℤ) (H v w) :=
      (Int.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ (2:ℤ) ∣ H v w)).pow_left (m:=2)
    exact hc.dvd_of_dvd_mul_right (by omega)
  omega

private theorem hp5 : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_five

theorem moreH {v w m r s t σ : ℤ} (hc : IsCoprime v w) (hm : w=10*m^2)
    (hr : H v w=5*r^2) (hs : s^2+3*σ*t^2=v*G v w) (ht : 2*t^2=w*H v w) :
    v^2 % 5 = 1 ∧ t^2=25*m^2*r^2 := by
  have ht' : t^2=25*m^2*r^2 := by
    rw [hr,hm] at ht
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination ht
  refine ⟨?_,ht'⟩
  have hw : (5:ℤ) ∣ w := by omega
  have hv : ¬ (5:ℤ) ∣ v := fun h => FctCube9.Mordell.no_common hc hp5 h hw
  have h5 : (5:ℤ) ∣ s^2-v^5 := by
    unfold G at hs
    refine ⟨v*(6*v^2*w^2+9*w^4)-15*σ*m^2*r^2,?_⟩
    linear_combination hs-3*σ*ht'
  have hs' : (s:ZMod 5)^2=(v:ZMod 5)^5 := by
    have h : ((s^2-v^5:ℤ):ZMod 5)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h5
    push_cast at h
    exact sub_eq_zero.mp h
  have hv' : (v:ZMod 5) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hv
  have h : ∀ a b : ZMod 5, a ≠ 0 → b^2=a^5 → a^2=1 := by decide
  have he : ((v^2:ℤ):ZMod 5) = ((1:ℤ):ZMod 5) := by push_cast; exact h v s hv' hs'
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp he


private theorem eighth_residue (x : ℤ) : x^8 % 8 = x % 2 ∧ (x^8 % 3 = 0 ∨ x^8 % 3 = 1) := by
  constructor
  · have h : x^8 % 8 = (x % 8)^8 % 8 :=
      (show x ≡ x % 8 [ZMOD 8] from (Int.emod_emod x 8).symm).pow 8
    rw [h,show x % 2 = x % 8 % 2 by omega]
    have h₀ := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
    interval_cases x % 8 <;> decide
  · have h : x^8 % 3 = (x % 3)^8 % 3 :=
      (show x ≡ x % 3 [ZMOD 3] from (Int.emod_emod x 3).symm).pow 8
    rw [h]
    rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h|h|h <;> rw [h] <;> decide

private theorem divisors8 {u v D n : ℤ} (hc : IsCoprime u v)
    (hD : D=1125 ∨ D=18000) (he : u*v=D*n^8) (ho : u % 2 = 1) :
    ∃ d e : ℤ, d ∣ u ∧ e ∣ v ∧ d*e=D ∧
      ((d=1 ∧ e=D) ∨ (d=9 ∧ (e=125 ∨ e=2000)) ∨ d=125 ∨ d=1125) := by
  have h2 : IsCoprime (2:ℤ) u := Int.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have h16 : D=18000 → (16:ℤ) ∣ v := by
    intro hd
    apply (h2.pow_left (m:=4)).dvd_of_dvd_mul_left
    rw [he,hd]
    exact dvd_mul_of_dvd_left (by decide) _
  have h9 : (9:ℤ) ∣ u ∨ (9:ℤ) ∣ v := by
    have h : (9:ℤ) ∣ u*v := by rw [he]; exact dvd_mul_of_dvd_left (by omega) _
    by_cases hd : (3:ℤ) ∣ u
    · exact .inl (((hc.of_isCoprime_of_dvd_left hd).pow_left (m:=2)).dvd_of_dvd_mul_right h)
    · exact .inr (((Int.prime_three.coprime_iff_not_dvd.mpr hd).pow_left (m:=2)).dvd_of_dvd_mul_left h)
  have h125 : (125:ℤ) ∣ u ∨ (125:ℤ) ∣ v := by
    have h : (125:ℤ) ∣ u*v := by rw [he]; exact dvd_mul_of_dvd_left (by omega) _
    by_cases hd : (5:ℤ) ∣ u
    · exact .inl (((hc.of_isCoprime_of_dvd_left hd).pow_left (m:=3)).dvd_of_dvd_mul_right h)
    · exact .inr (((hp5.coprime_iff_not_dvd.mpr hd).pow_left (m:=3)).dvd_of_dvd_mul_left h)
  rcases h9 with h|h <;> rcases h125 with k|k
  · rcases hD with rfl|rfl
    · exact ⟨1125,1,by omega,one_dvd _,by decide,by decide⟩
    · exact ⟨1125,16,by omega,h16 rfl,by decide,by decide⟩
  · rcases hD with rfl|rfl
    · exact ⟨9,125,h,k,by decide,by decide⟩
    · exact ⟨9,2000,h,by omega,by decide,by decide⟩
  · rcases hD with rfl|rfl
    · exact ⟨125,9,k,h,by decide,by decide⟩
    · exact ⟨125,144,k,by omega,by decide,by decide⟩
  · rcases hD with rfl|rfl
    · exact ⟨1,1125,one_dvd _,by omega,by decide,by decide⟩
    · exact ⟨1,18000,one_dvd _,by omega,by decide,by decide⟩

private theorem odd8 {d x a : ℤ} (hd : d=1 ∨ d=9 ∨ d=125 ∨ d=1125)
    (hx : x=a^8 ∨ x= -a^8) (h8 : d*x % 8 = 1) :
    (d=1 ∨ d=9) ∧ x=a^8 ∧ a % 2 = 1 := by
  have h := (eighth_residue a).1
  rcases hd with rfl|rfl|rfl|rfl <;> rcases hx with rfl|rfl <;> omega

private theorem split8_odd {u v D n : ℤ} (hc : IsCoprime u v)
    (hD : D=1125 ∨ D=18000) (he : u*v=D*n^8) (ho : u % 2 = 1)
    (h8 : (u+v) % 8 = 1) (h3 : (u+v) % 3 = 1) :
    ∃ a b : ℤ, IsCoprime a b ∧ a % 2 = 1 ∧ n^2 = (a*b)^2 ∧ u+v = a^8+D*b^8 ∧ ¬(3:ℤ)∣a := by
  have hu : u % 8 = 1 := by
    have h2 : IsCoprime (2:ℤ) u := Int.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have h : (8:ℤ) ∣ v := by
      apply (h2.pow_left (m:=3)).dvd_of_dvd_mul_left
      have hv : (2:ℤ) ∣ v := by omega

      have hd : (2:ℤ) ∣ D*n^8 := he ▸ dvd_mul_of_dvd_right hv u
      rw [he]
      rcases hD with rfl|rfl
      · have hn2 := (Int.prime_two.dvd_or_dvd hd).resolve_left (by decide)
        have hd2 := Int.prime_two.dvd_of_dvd_pow hn2
        have hn8 : (8:ℤ) ∣ n^8 := dvd_trans (pow_dvd_pow_of_dvd hd2 3)
          (pow_dvd_pow n (by decide : (3:ℕ) ≤ 8))
        exact dvd_mul_of_dvd_right hn8 _
      · exact dvd_mul_of_dvd_left (by decide) _
    omega
  obtain ⟨d,e,⟨x,rfl⟩,⟨y,rfl⟩,hde,hcase⟩ := divisors8 hc hD he ho
  have hxy : IsCoprime x y := (hc.of_isCoprime_of_dvd_left (dvd_mul_left x d)).of_isCoprime_of_dvd_right (dvd_mul_left y e)
  have he' : x*y=n^8 := by
    apply mul_left_cancel₀ (show D ≠ 0 by rcases hD with rfl|rfl <;> decide)
    rw [← hde,mul_mul_mul_comm,he,hde]
  obtain ⟨a,ha⟩ := exists_associated_pow_of_mul_eq_pow' hxy he'
  obtain ⟨hd,hx,hao⟩ := odd8 (by clear * - hcase; omega : d=1 ∨ d=9 ∨ d=125 ∨ d=1125)
    (Int.associated_iff.mp ha.symm) hu
  have hy : 0 ≤ y := by
    have hxp : 0 < x := by
      rw [hx]; have : a ≠ 0 := by clear * - hao; omega
      positivity
    exact nonneg_of_mul_nonneg_right (by rw [he']; positivity) hxp
  obtain ⟨b,_,hb⟩ := FctCube9.Mordell.power_of_product 4 hxy.symm hy ((mul_comm _ _).trans he')
  change y=b^8 at hb
  have hd1 : d=1 := by
    have hbr := (eighth_residue b).2
    rcases hd with h|h
    · exact h
    · have hec : e=125 ∨ e=2000 := by
        clear * - hcase h
        rcases hcase with he|he|he|he
        · exact False.elim (by omega)
        · exact he.2
        · exact False.elim (by omega)
        · exact False.elim (by omega)
      rw [h,hb,Int.add_emod,Int.mul_emod,Int.mul_emod e] at h3
      have he2 : e % 3 = 2 := by rcases hec with rfl|rfl <;> decide
      rw [he2, show (9:ℤ) % 3 = 0 by decide,zero_mul,Int.zero_emod,zero_add] at h3
      rcases hbr with hb'|hb' <;> rw [hb'] at h3 <;> contradiction
  rw [hd1,one_mul] at hde
  rw [hd1,one_mul,hde,hx,hb] at h3 ⊢
  rw [hx,hb] at he' hxy
  refine ⟨a,b,?_,hao,?_,rfl,?_⟩
  · exact (IsCoprime.pow_left_iff (by decide : 0<8)).mp
      ((IsCoprime.pow_right_iff (by decide : 0<8)).mp hxy)
  · apply (pow_left_inj₀ (sq_nonneg n) (sq_nonneg (a*b)) (by decide : (4:ℕ) ≠ 0)).mp
    rw [← pow_mul,← pow_mul,mul_pow]
    exact he'.symm
  · intro h
    have hd : (3:ℤ) ∣ a^8 := dvd_pow h (by decide)
    have hd' : (3:ℤ) ∣ a^8+D*b^8 :=
      dvd_add hd (dvd_mul_of_dvd_left (by rcases hD with rfl|rfl <;> decide) _)
    exact zero_ne_one (Int.emod_eq_zero_of_dvd hd' |>.symm.trans h3)

theorem split8 {u v D n : ℤ} (hc : IsCoprime u v) (hD : D=1125 ∨ D=18000)
    (he : u*v=D*n^8) (h8 : (u+v) % 8 = 1) (h3 : (u+v) % 3 = 1) :
    ∃ a b : ℤ, IsCoprime a b ∧ a % 2 = 1 ∧ n^2 = (a*b)^2 ∧ u+v = a^8+D*b^8 ∧ ¬(3:ℤ)∣a := by
  by_cases ho : u % 2 = 1
  · exact split8_odd hc hD he ho h8 h3
  · rw [add_comm u v] at h8 h3 ⊢
    exact split8_odd hc.symm hD ((mul_comm _ _).trans he) (by omega) h8 h3

end LargeFifteen
end

/- Quadratics -/
section
namespace LargeFifteen

def QuadraticCases (s t v w : ℤ) : Prop :=
  IsCoprime s t ∧ ¬(3:ℤ) ∣ s ∧ IsCoprime v w ∧ ¬(3:ℤ) ∣ v ∧
  v % 2 = 1 ∧ w % 2 = 0 ∧ 1 < (v^2 - 3*w^2).natAbs ∧
  ((∃ m r : ℤ, w=10*m^2 ∧ H v w=5*r^2 ∧
    2*t^2=w*H v w ∧ (s^2+3*t^2=v*G v w ∨ s^2-3*t^2=v*G v w)) ∨
   (∃ m r : ℤ, v=m^2 ∧ G v w=r^2 ∧
    s^2=v*G v w ∧ t^2=v*G v w+2*(w*H v w)) ∨
   (s^2-3*t^2=7*(v*G v w)+12*(w*H v w) ∧ 2*t^2=4*(v*G v w)+7*(w*H v w)))

private theorem no_equal_twist {s v w : ℤ} (hc : IsCoprime v w)
    (h3 : ¬ (3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2)
    (he : 2*s^2=v*G v w) : False := by
  have hv := even_v_of_even_vG h3 hp ⟨_,he.symm⟩
  exact excludeG hc h3 hv (by omega) he

private theorem eliminate_zero {t v w : ℤ} (hc : IsCoprime v w)
    (h3 : ¬ (3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2)
    (ho : t % 2=1) (he : t^2=w*H v w) : False := by
  have hv : v % 2 = 0 := by
    have h : t^2 % 2 = 1 := by rw [sq,Int.mul_emod,ho]; decide
    have hw : ¬ (2:ℤ) ∣ w := fun hd => by
      have h2 : (2:ℤ) ∣ t^2 := he.symm ▸ dvd_mul_of_dvd_left hd _
      omega
    omega
  exact excludeH hc h3 hv (by omega) he

theorem reduceAB {s t σ h Y : ℤ} (ha : ABCandidate s t σ h Y) :
    ∃ v w : ℤ, QuadraticCases s t v w := by
  obtain ⟨hc,hs,hσ,hh,hy,he⟩ := ha
  obtain ⟨v,w,a,b,hc',hp,h3,rfl,hab,hr,hi⟩ := norm_fifth s t σ h Y hc hs hσ hh he
  refine ⟨v,w,hc,hs,hc',h3,?_⟩
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|hb
  · rcases hh with ⟨rfl,_⟩|⟨rfl,_,_,ht⟩
    · have he' : 2*t^2 = w*H v w := by linear_combination hi
      have hv := odd_v_of_even_wH h3 hp ⟨_,he'.symm⟩
      obtain ⟨m,r,hm,hg⟩ := residualH hc' h3 hp he'
      refine ⟨hv,by omega,hy,.inl ⟨m,r,hm,hg,he',?_⟩⟩
      rcases hσ with rfl|rfl
      · left; linear_combination hr
      · right; linear_combination hr
    · exact False.elim (eliminate_zero hc' h3 hp ht (by linarith only [hi]))
  · rcases hh with ⟨rfl,_⟩|⟨rfl,rfl,_,ht⟩
    · exfalso
      rcases hσ with rfl|rfl
      · apply no_equal_twist (s:=s) hc' h3 hp
        linear_combination 2*hr-3*hi
      · apply no_six hc h3 hp (σ:= -1) (.inr rfl)
        linear_combination 2*hr-3*hi
    · have hs' : s^2=v*G v w := by linarith only [hr,hi]
      have ht' : t^2=v*G v w+2*(w*H v w) := by linarith only [hi]
      have hv : v % 2 = 1 := by
        have hodd : t^2 % 2 = 1 := by rw [sq,Int.mul_emod,ht]; decide
        by_contra hne
        have hd : (2:ℤ) ∣ v*G v w := dvd_mul_of_dvd_left (by omega) _
        omega
      obtain ⟨m,r,hm,hg⟩ := residualG hc' h3 hp hs'
      exact ⟨hv,by omega,hy,.inr (.inl ⟨m,r,hm,hg,hs',ht'⟩)⟩
  · exfalso
    rcases hh with ⟨rfl,_⟩|⟨rfl,rfl,_,_⟩
    · rcases hσ with rfl|rfl
      · apply no_six hc h3 hp (σ:=1) (.inl rfl)
        linear_combination 2*hr+3*hi
      · apply no_equal_twist (s:=s) hc' h3 hp
        linear_combination 2*hr+3*hi
    · apply no_neg_one hc hc' hp h3
      · change s^2 = 7*(v*G v w)-12*(w*H v w)
        linarith only [hr,hi]
      · change t^2 = -(v*G v w)+2*(w*H v w)
        linarith only [hi]
  · obtain ⟨rfl,htw⟩ : a=7 ∧ (b=4 ∨ b= -4) := by tauto
    rcases hσ with rfl|rfl
    · exact False.elim (no_two hc hs hp htw hr hi)
    · obtain ⟨rfl,_⟩ := hh.resolve_right (by omega)
      rcases htw with rfl|rfl
      · have hv := odd_v_of_even_wH h3 hp (by omega)
        refine ⟨hv,by omega,hy,.inr (.inr ⟨?_,?_⟩)⟩
        · linear_combination hr
        · linear_combination hi
      · exact False.elim (no_minus_two hc h3 hp hr hi)

end LargeFifteen
end

/- ReduceG -/
section
namespace LargeFifteen


private theorem fourth_residue (x : ℤ) : x^4 % 8 = x % 2 ∧ (x^4 % 3 = 0 ∨ x^4 % 3 = 1) := by
  constructor
  · have h : x^4 % 8 = (x % 8)^4 % 8 :=
      (show x ≡ x % 8 [ZMOD 8] from (Int.emod_emod x 8).symm).pow 4
    rw [h,show x % 2 = x % 8 % 2 by omega]
    have h₀ := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
    interval_cases x % 8 <;> decide
  · have h : x^4 % 3 = (x % 3)^4 % 3 :=
      (show x ≡ x % 3 [ZMOD 3] from (Int.emod_emod x 3).symm).pow 4
    rw [h]
    rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h|h|h <;> rw [h] <;> decide


private theorem divisors4 {u v n : ℤ} (hc : IsCoprime u v) (he : u*v=45*n^4) :
    ∃ d e : ℤ, d ∣ u ∧ e ∣ v ∧ d*e=45 ∧
      ((d=1 ∧ e=45) ∨ (d=9 ∧ e=5) ∨ d=5 ∨ d=45) := by
  have h9 : (9:ℤ) ∣ u ∨ (9:ℤ) ∣ v := by
    have h : (9:ℤ) ∣ u*v := by rw [he]; exact dvd_mul_of_dvd_left (by decide) _
    by_cases hd : (3:ℤ) ∣ u
    · exact .inl (((hc.of_isCoprime_of_dvd_left hd).pow_left (m:=2)).dvd_of_dvd_mul_right h)
    · exact .inr (((Int.prime_three.coprime_iff_not_dvd.mpr hd).pow_left (m:=2)).dvd_of_dvd_mul_left h)
  have h5 : (5:ℤ) ∣ u ∨ (5:ℤ) ∣ v :=
    hp5.dvd_or_dvd (by rw [he]; exact dvd_mul_of_dvd_left (by decide) _)
  rcases h9 with h|h <;> rcases h5 with k|k
  · exact ⟨45,1,by omega,one_dvd _,by decide,by decide⟩
  · exact ⟨9,5,h,k,by decide,by decide⟩
  · exact ⟨5,9,k,h,by decide,by decide⟩
  · exact ⟨1,45,one_dvd _,by omega,by decide,by decide⟩

private theorem odd4 {d x a : ℤ} (hd : d=1 ∨ d=9 ∨ d=5 ∨ d=45)
    (hx : x=a^4 ∨ x= -a^4) (h8 : d*x % 8 = 1) :
    (d=1 ∨ d=9) ∧ x=a^4 ∧ a % 2 = 1 := by
  have h := (fourth_residue a).1
  rcases hd with rfl|rfl|rfl|rfl <;> rcases hx with rfl|rfl <;> omega

private theorem split4_odd {u v n : ℤ} (hc : IsCoprime u v)
    (he : u*v=45*n^4) (ho : u % 2 = 1)
    (h8 : (u+v) % 8 = 1) (h3 : (u+v) % 3 = 1) :
    ∃ a b : ℤ, IsCoprime a b ∧ a % 2 = 1 ∧ n^2 = (a*b)^2 ∧ u=a^4 ∧ v=45*b^4 := by
  have hu : u % 8 = 1 := by
    have h2 : IsCoprime (2:ℤ) u := Int.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have h : (8:ℤ) ∣ v := by
      apply (h2.pow_left (m:=3)).dvd_of_dvd_mul_left
      have hv : (2:ℤ) ∣ v := by omega
      have hd : (2:ℤ) ∣ 45*n^4 := he ▸ dvd_mul_of_dvd_right hv u
      have hn2 := (Int.prime_two.dvd_or_dvd hd).resolve_left (by decide)
      have hd2 := Int.prime_two.dvd_of_dvd_pow hn2
      have hn8 : (8:ℤ) ∣ n^4 := dvd_trans (pow_dvd_pow_of_dvd hd2 3)
        (pow_dvd_pow n (by decide : (3:ℕ) ≤ 4))
      rw [he]
      exact dvd_mul_of_dvd_right hn8 _
    omega
  obtain ⟨d,e,⟨x,rfl⟩,⟨y,rfl⟩,hde,hcase⟩ := divisors4 hc he
  have hxy : IsCoprime x y := (hc.of_isCoprime_of_dvd_left (dvd_mul_left x d)).of_isCoprime_of_dvd_right (dvd_mul_left y e)
  have he' : x*y=n^4 := by
    apply mul_left_cancel₀ (by decide : (45:ℤ) ≠ 0)
    rw [← hde,mul_mul_mul_comm,he,hde]
  obtain ⟨a,ha⟩ := exists_associated_pow_of_mul_eq_pow' hxy he'
  obtain ⟨hd,hx,hao⟩ := odd4 (by clear * - hcase; omega : d=1 ∨ d=9 ∨ d=5 ∨ d=45)
    (Int.associated_iff.mp ha.symm) hu
  have hy : 0 ≤ y := by
    have hxp : 0 < x := by
      rw [hx]; have : a ≠ 0 := by clear * - hao; omega
      positivity
    exact nonneg_of_mul_nonneg_right (by rw [he']; positivity) hxp
  obtain ⟨b,_,hb⟩ := FctCube9.Mordell.power_of_product 2 hxy.symm hy ((mul_comm _ _).trans he')
  change y=b^4 at hb
  have hd1 : d=1 := by
    have hbr := (fourth_residue b).2
    rcases hd with h|h
    · exact h
    · have hec : e=5 := by clear * - hcase h; omega
      rw [h,hb,hec] at h3
      clear * - hbr h3
      omega
  rw [hd1,one_mul] at hde
  rw [hd1,one_mul,hde,hx,hb]
  rw [hx,hb] at he' hxy
  refine ⟨a,b,?_,hao,?_,rfl,rfl⟩
  · exact (IsCoprime.pow_left_iff (by decide : 0<4)).mp
      ((IsCoprime.pow_right_iff (by decide : 0<4)).mp hxy)
  · apply (pow_left_inj₀ (sq_nonneg n) (sq_nonneg (a*b)) (by decide : (2:ℕ) ≠ 0)).mp
    rw [← pow_mul,← pow_mul,mul_pow]
    exact he'.symm

private theorem split4 {A x n : ℤ} (hc : IsCoprime A (45*n))
    (he : A^2-x^2=180*n^4) (h8 : A % 8 = 1) (h3 : A % 3 = 1) :
    ∃ a b : ℤ, IsCoprime a b ∧ a % 2 = 1 ∧ n^2 = (a*b)^2 ∧
      A=a^4+45*b^4 ∧ (x=a^4-45*b^4 ∨ x=45*b^4-a^4) := by
  have ho : A % 2 = 1 := by omega
  have ha : A^2 % 2 = 1 := by rw [sq,Int.mul_emod,ho]; decide
  have hx : x % 2 = 1 := by
    by_contra h
    have hz : x^2 % 2 = 0 := by rw [sq,Int.mul_emod,show x % 2=0 by omega]; decide
    omega
  let u := (A+x)/2
  let v := (A-x)/2
  have hu : 2*u = A+x := by unfold u; omega
  have hv : 2*v = A-x := by unfold v; omega
  have hs : u+v=A := by omega
  have hm : u*v=45*n^4 := by
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    rw [show 4*(u*v)=(2*u)*(2*v) by ring,hu,hv]
    linear_combination he
  have huv : IsCoprime (u+v) (u*v) := by
    rw [hs,hm]
    exact hc.of_mul_right_left.mul_right hc.of_mul_right_right.pow_right
  have hcp : IsCoprime u v :=
    IsCoprime.of_add_mul_right_left (z:=1) (by simpa using huv.of_mul_right_right)
  by_cases huo : u % 2 = 1
  · obtain ⟨a,b,c,o,h,ha,hb⟩ := split4_odd hcp hm huo (by rwa [hs]) (by rwa [hs])
    exact ⟨a,b,c,o,h,by omega,.inl (by omega)⟩
  · obtain ⟨a,b,c,o,h,ha,hb⟩ := split4_odd hcp.symm ((mul_comm _ _).trans hm)
      (by omega) (by rwa [add_comm,hs]) (by rwa [add_comm,hs])
    exact ⟨a,b,c,o,h,by omega,.inr (by omega)⟩


private theorem shift4 {x y k : ℤ} (hc : IsCoprime x y)
    (h3 : ¬ (3:ℤ) ∣ x) (h5 : ¬ (5:ℤ) ∣ x)
    (ho : x % 2 = 1) (h8 : (8:ℤ) ∣ k*y^2) (hk : (15:ℤ) ∣ k) :
    IsCoprime (x^2+k*y^2) (45*y) ∧ (x^2+k*y^2) % 8 = 1 ∧ (x^2+k*y^2) % 3 = 1 := by
  have h15 : IsCoprime x 15 :=
    (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.mul_right (hp5.coprime_iff_not_dvd.mpr h5).symm
  have hb : IsCoprime (x^2+k*y^2) (15*y) := by
    obtain ⟨m,hm⟩ := mul_dvd_mul hk (dvd_pow_self y (by decide : (2:ℕ) ≠ 0))
    rw [hm]
    exact (h15.mul_right hc).pow_left.add_mul_left_left _
  have hx : x^2 % 8 = 1 := by
    rw [sq,Int.mul_emod]
    rcases (show x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 by omega) with h|h|h|h <;>
      rw [h] <;> decide
  have h3' := FctCube9.Quad.sq_mod3 x (by omega)
  have h3k : (3:ℤ) ∣ k*y^2 := dvd_mul_of_dvd_left (by omega) _
  exact ⟨((hb.of_mul_right_left.pow_right (n:=2)).of_isCoprime_of_dvd_right
    (by decide : (45:ℤ) ∣ 15^2)).mul_right hb.of_mul_right_right,by omega,by omega⟩

private theorem not_five {v w r : ℤ} (hc : IsCoprime v w) (hr : G v w = r^2) :
    ¬(5:ℤ) ∣ v := by
  intro h
  have hv2 : (25:ℤ) ∣ v^2 := pow_dvd_pow_of_dvd h 2
  have hv4 : (25:ℤ) ∣ v^4 := dvd_trans hv2 (pow_dvd_pow v (by decide : 2≤4))
  have hvw : (25:ℤ) ∣ v^2*w^2 := dvd_mul_of_dvd_left hv2 _
  unfold G at hr
  rw [mul_assoc 30] at hr
  have hd : (5:ℤ) ∣ r := hp5.dvd_of_dvd_pow (by omega : (5:ℤ) ∣ r^2)
  have hd2 : (25:ℤ) ∣ r^2 := pow_dvd_pow_of_dvd hd 2
  have hw : (5:ℤ) ∣ w^4 := by omega
  exact FctCube9.Mordell.no_common hc hp5 h (hp5.dvd_of_dvd_pow hw)

private theorem primFour {v w a b : ℤ} (h3 : ¬ (3:ℤ) ∣ v) (h5 : ¬ (5:ℤ) ∣ v)
    (ha : v^2+15*w^2=a^4+45*b^4) : ¬(3:ℤ) ∣ a ∧ ¬(5:ℤ) ∣ a := by
  constructor
  · intro h
    have hd : (3:ℤ) ∣ a^4 := dvd_pow h (by decide)
    exact h3 (Int.prime_three.dvd_of_dvd_pow (by omega : (3:ℤ) ∣ v^2))
  · intro h
    have hd : (5:ℤ) ∣ a^4 := dvd_pow h (by decide)
    exact h5 (hp5.dvd_of_dvd_pow (by omega : (5:ℤ) ∣ v^2))

theorem reduceG {v w m r t : ℤ} (hc : IsCoprime v w) (h3 : ¬(3:ℤ) ∣ v)
    (hm : v=m^2) (hr : G v w = r^2) (ht : t^2=v*G v w+2*(w*H v w))
    (ho : v % 2 = 1) (he : w % 2 = 0) (hw : w ≠ 0) :
    ∃ a c d : ℤ, IsCoprime c d ∧ c % 2 = 1 ∧ d % 2 = 0 ∧ d ≠ 0 ∧
      ¬(3:ℤ) ∣ c ∧ ¬(5:ℤ) ∣ c ∧ a^2=G c d ∧ m^2=c^4-45*d^4 := by
  have h5 := not_five hc hr
  have h4 : (4:ℤ) ∣ w := dvd_trans (by decide) (moreG hm hr ht ho he)
  have h16 : (16:ℤ) ∣ w^2 := pow_dvd_pow_of_dvd h4 2
  obtain ⟨cp,h8,h3'⟩ := shift4 hc h3 h5 ho (by omega : (8:ℤ) ∣ 15*w^2) (by decide)
  have prod : (v^2+15*w^2)^2-r^2=180*w^4 := by unfold G at hr; linear_combination hr
  obtain ⟨a,b,cab,hao,hwab,ha,_⟩ := split4 cp prod h8 h3'
  obtain ⟨ha3,ha5⟩ := primFour h3 h5 ha
  have hb4 : (4:ℤ) ∣ b := by
    have h2 : IsCoprime (2:ℤ) a := Int.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hab : (4:ℤ) ∣ a*b := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hwab with h|h <;> omega
    exact (h2.pow_left (m:=2)).dvd_of_dvd_mul_left hab
  obtain ⟨B,hB⟩ := (show (2:ℤ) ∣ b by omega)
  have hb2 : (2:ℤ) ∣ B := by omega
  have hB4 : (4:ℤ) ∣ B^2 := pow_dvd_pow_of_dvd hb2 2
  have caB : IsCoprime a B := cab.of_isCoprime_of_dvd_right ⟨2, by omega⟩
  obtain ⟨cp',h8',h3''⟩ := shift4 caB ha3 ha5 hao (by omega : (8:ℤ) ∣ (-30)*B^2) (by decide)
  have prod' : (a^2+(-30)*B^2)^2-v^2=180*B^4 := by
    rw [hB] at ha hwab
    linear_combination -ha + 15*hwab
  obtain ⟨c,d,ccd,hco,hBcd,ha',hv⟩ := split4 cp' prod' h8' h3''
  have hd : d % 2 = 0 := by
    have h : (2:ℤ) ∣ c*d := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hBcd with h|h <;> omega
    exact Int.emod_eq_zero_of_dvd ((Int.prime_two.dvd_or_dvd h).resolve_left (by omega))
  have hd' : d ≠ 0 := by
    rintro rfl
    simp only [mul_zero,zero_pow (by decide : (2:ℕ)≠0)] at hBcd
    have h : B = 0 := by nlinarith
    simp [h] at hB
    simp [hB] at hwab
    exact hw hwab
  have hc3 : ¬(3:ℤ) ∣ c := by
    intro h
    have hd : (3:ℤ) ∣ c^4 := dvd_pow h (by decide)
    omega
  have hc5 : ¬(5:ℤ) ∣ c := by
    intro h
    have hd : (5:ℤ) ∣ c^4 := dvd_pow h (by decide)
    exact ha5 (hp5.dvd_of_dvd_pow (by omega : (5:ℤ) ∣ a^2))
  refine ⟨a,c,d,ccd,hco,hd,hd',hc3,hc5,?_,?_⟩
  · unfold G; linear_combination ha' + 30*hBcd
  · rw [←hm]
    rcases hv with h|h
    · exact h
    have hcc : c^4 % 3 = 1 := by
      rcases (fourth_residue c).2 with h0|h1
      · exact False.elim (hc3 (Int.prime_three.dvd_of_dvd_pow (Int.dvd_of_emod_eq_zero h0)))
      exact h1
    have hmm : m^2 % 3 = 1 := FctCube9.Quad.sq_mod3 m (by
      intro h
      have hd : (3:ℤ) ∣ m^2 := dvd_pow (Int.dvd_of_emod_eq_zero h) (by decide)
      omega)
    omega

end LargeFifteen
end

/- EvenH -/
section
namespace LargeFifteen
namespace EvenAux

private theorem swap {a r k : ℤ} (hr : 0 ≤ r) (hro : r % 2 = 1) (ha : a % 2 = 1)
    (he : r % 4 = 1 ∨ a % 4 = 1)
    (hj : jacobiSym r a.natAbs = k) : jacobiSym a r.natAbs = k := by
  have hq := jacobiSym.quadratic_reciprocity_if
    (by omega : a.natAbs % 2 = 1) (by omega : r.natAbs % 2 = 1)
  rw [Int.natAbs_of_nonneg hr, hj] at hq
  by_cases h : 0 ≤ a
  · rw [Int.natAbs_of_nonneg h, ite_eq_right (by omega)] at hq
    exact hq.symm
  have hjm : jacobiSym (-1) r.natAbs = (if r.natAbs % 4 = 1 then 1 else -1) := by
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd r.natAbs)]
    change jacobiSym (-1) (r.natAbs % 4) = _
    rcases (show r.natAbs % 4 = 1 ∨ r.natAbs % 4 = 3 by omega) with e|e <;>
      rw [e] <;> norm_num
  have hx : a = -1*(a.natAbs:ℤ) := by omega
  rw [hx,jacobiSym.mul_left,hjm,← hq]
  split_ifs <;> simp <;> omega

private theorem square {x y : ℤ} (hc : IsCoprime x y) :
    jacobiSym (x^2) y.natAbs = 1 := by
  apply jacobiSym.sq_one'
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact Int.isCoprime_iff_nat_coprime.mp hc

private theorem resid {v w s t : ℤ} (h3 : ¬(3:ℤ) ∣ v) (hs3 : ¬(3:ℤ) ∣ s)
    (hv : v % 2 = 1) (hw : w % 8 = 2) (ht : 2*t^2=w*H v w)
    (hs : s^2+3*t^2=v*G v w ∨ s^2-3*t^2=v*G v w) :
    v % 3 = 1 ∧ (s^2+3*t^2=v*G v w → v % 4 = 3) ∧
      (s^2-3*t^2=v*G v w → v % 4 = 1) := by
  have h := modGH (w:=w) h3 (by omega)
  have g3 : G v w % 3 = 1 := h.1
  obtain ⟨g8,h8⟩ : G v w % 8 = 1 ∧ H v w % 8 = 5 := h.2.2.2 hv
  have pv : (v*G v w) % 3 = v % 3 := by rw [Int.mul_emod,g3,mul_one,Int.emod_emod]
  have pv' : (v*G v w) % 8 = v % 8 := by rw [Int.mul_emod,g8,mul_one,Int.emod_emod]
  have pw : (w*H v w) % 8 = 2 := by rw [Int.mul_emod,hw,h8]; decide
  have sp : s^2 % 3 = 1 := FctCube9.Quad.sq_mod3 s (by omega)
  have sp' : s^2 % 2 = s % 2 := FctCube9.Quad.sq_mod2 s
  have sq : s^2 % 4 = 0 := by
    have h : (2:ℤ) ∣ s := by omega
    exact Int.emod_eq_zero_of_dvd (pow_dvd_pow_of_dvd h 2)
  omega

private theorem branchA {s t v w : ℤ} (hc : IsCoprime v w) (h3 : v % 3 = 1)
    (hv : v % 4 = 3) (hw : w % 8 = 2) (ht : 2*t^2=w*H v w)
    (hs : s^2+3*t^2=v*G v w) : False := by
  let r := v^2-2*v*w+3*w^2
  let a := v-6*w
  have hr : 0 ≤ r := by unfold r; nlinarith [sq_nonneg (v-w),sq_nonneg w]
  have hr4 : r % 4 = 1 := by
    have h : r ≡ (v % 4)^2 - 2*(v % 4)*(w % 4)+3*(w % 4)^2 [ZMOD 4] := by
      have u := (Int.mod_modEq v 4).symm
      have z := (Int.mod_modEq w 4).symm
      exact ((u.pow 2).sub ((u.mul_left 2).mul z)).add ((z.pow 2).mul_left 3)
    rw [h.eq,hv,show w % 4 = 2 by omega]; decide
  have ha : a % 12 = 7 := by unfold a; omega
  have hja : jacobiSym a r.natAbs = -1 := by
    apply swap hr (by omega) (by omega) (by omega)
    have hc3 : IsCoprime 3 a := Int.prime_three.coprime_iff_not_dvd.mpr (by omega)
    have hcw : IsCoprime w a := by
      rw [show a=v+(-6)*w by unfold a; ring]
      exact hc.symm.add_mul_right_right _
    have hmod : r ≡ 3*(3*w)^2 [ZMOD (a.natAbs:ℤ)] := by
      rw [Int.modEq_iff_dvd, Int.natAbs_dvd]
      exact ⟨-(v+4*w),by unfold r a; ring⟩
    rw [jacobiSym.mod_left' hmod,jacobiSym.mul_left,square (hc3.mul_left hcw),mul_one]
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd a.natAbs)]
    change jacobiSym 3 (a.natAbs % 12) = -1
    rcases (show a.natAbs % 12=7 ∨ a.natAbs % 12=5 by omega) with h|h <;> rw [h] <;> norm_num
  have hc2 : IsCoprime 2 r := Int.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcw : IsCoprime w r := by
    rw [show r=v^2+w*(-2*v+3*w) by unfold r; ring]
    exact hc.symm.pow_right.add_mul_left_right _
  have hm : (2*s)^2 ≡ a*(4*w^2)^2 [ZMOD (r.natAbs:ℤ)] := by
    rw [Int.modEq_iff_dvd, Int.natAbs_dvd]
    refine ⟨-2*(2*v^3 - 11*v^2*w + 32*v*w^2 + 7*w^3),?_⟩
    unfold r a
    unfold G at hs
    unfold H at ht
    linear_combination -4*hs + 6*ht
  have e := jacobiSym.mod_left' hm
  have hc4 : IsCoprime 4 r := hc2.pow_left (m:=2)
  rw [jacobiSym.pow_left, jacobiSym.mul_left a, square (hc4.mul_left hcw.pow_left), hja] at e
  nlinarith only [e,sq_nonneg (jacobiSym (2*s) r.natAbs)]

private theorem bmod {v w s : ℤ} (hv : v % 4 = 1) (hw : w % 8 = 2)
    (he : 2*s^2=2*(v*G v w)+3*(w*H v w)) :
    (2*v^2+3*v*w+3*w^2) % 32=20 ∨ (2*v^2+3*v*w+3*w^2) % 32=28 := by
  have g : G v w % 16 = 9 ∧ H v w % 16 = 13 := by
    have a := (Int.mod_modEq v 16).symm
    have b := (Int.mod_modEq w 16).symm
    have c := ((a.pow 2).mul_left 30).mul (b.pow 2)
    unfold G H
    rw [(((a.pow 4).add c).add ((b.pow 4).mul_left 45)).eq,
      ((((a.pow 4).mul_left 5).add c).add ((b.pow 4).mul_left 9)).eq]
    rcases (show v % 16=1 ∨ v % 16=5 ∨ v % 16=9 ∨ v % 16=13 by omega) with i|i|i|i <;>
      rcases (show w % 16=2 ∨ w % 16=10 by omega) with j|j <;> rw [i,j] <;> decide
  have g' : (v*G v w) % 16 = (9*v) % 16 := by
    rw [Int.mul_emod,g.1,Int.mul_emod 9,mul_comm]; rfl
  have k' : (w*H v w) % 32 = (13*w) % 32 := by
    obtain ⟨e,he⟩ : (2:ℤ) ∣ w := by omega
    obtain ⟨b,hb⟩ : (16:ℤ) ∣ H v w-13 := by omega
    rw [← Int.ModEq, Int.modEq_iff_dvd]
    exact ⟨-e*b,by rw [show H v w=16*b+13 by omega,he]; ring⟩
  have ss : s^2 % 16=0 ∨ s^2 % 16=1 ∨ s^2 % 16=4 ∨ s^2 % 16=9 := by
    rw [← ((Int.mod_modEq s 16).pow 2).eq]
    have h₀ := Int.emod_nonneg s (by decide : (16:ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos s (by decide : (0:ℤ) < 16)
    interval_cases (s % 16) <;> decide
  have rm : 2*v^2+3*v*w+3*w^2 ≡ 10*v+3*w+4 [ZMOD 32] := by
    obtain ⟨i,hi⟩ : (4:ℤ) ∣ v-1 := by omega
    obtain ⟨j,hj⟩ : (8:ℤ) ∣ w-2 := by omega
    rw [Int.modEq_iff_dvd,show v=4*i+1 by omega,show w=8*j+2 by omega]
    exact ⟨-(i^2+3*i*j+6*j^2+3*j),by ring⟩
  rw [rm.eq]
  omega

private theorem branchB {s t v w : ℤ} (hc : IsCoprime v w) (h3 : v % 3 = 1)
    (hv : v % 4 = 1) (hw : w % 8 = 2) (ht : 2*t^2=w*H v w)
    (hs : s^2-3*t^2=v*G v w) : False := by
  have he : 2*s^2=2*(v*G v w)+3*(w*H v w) := by linear_combination 2*hs + 3*ht
  have hmod := bmod hv hw he
  let r := (2*v^2+3*v*w+3*w^2)/4
  let a := -(5*v+3*w)
  have hr4 : 4*r=2*v^2+3*v*w+3*w^2 := by unfold r; omega
  have hr : 0 ≤ r := by nlinarith [sq_nonneg (4*v+3*w),sq_nonneg w]
  have hr8 : r % 8 = 5 ∨ r % 8 = 7 := by omega
  have ha : a % 12 = 1 := by unfold a; omega
  have hja : jacobiSym a r.natAbs = 1 := by
    apply swap hr (by omega) (by omega) (by omega)
    have hc3 : IsCoprime v 3 := (Int.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
    have hcv : IsCoprime v a := by
      rw [show a=-(3*w)+v*(-5) by unfold a; ring]
      exact (hc3.mul_right hc).neg_right.add_mul_left_right _
    have hc4 : IsCoprime 4 a := (Int.prime_two.coprime_iff_not_dvd.mpr
      (by omega : ¬(2:ℤ) ∣ a)).pow_left (m:=2)
    have hm : 3*((2:ℤ)^2*r) ≡ (4*v)^2 [ZMOD (a.natAbs:ℤ)] := by
      rw [Int.modEq_iff_dvd, Int.natAbs_dvd]
      refine ⟨-2*v+3*w,?_⟩
      unfold a
      linear_combination -3*hr4
    have h3a : jacobiSym 3 a.natAbs = 1 := by
      rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd a.natAbs)]
      change jacobiSym 3 (a.natAbs % 12) = 1
      rcases (show a.natAbs % 12=1 ∨ a.natAbs % 12=11 by omega) with h|h <;> rw [h] <;> norm_num
    have ej := jacobiSym.mod_left' hm
    rw [jacobiSym.mul_left 3,jacobiSym.mul_left (2^2),h3a, square (Int.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬(2:ℤ) ∣ a)),
      square (hc4.mul_left hcv),one_mul,one_mul] at ej
    exact ej
  have hc2 : IsCoprime 2 r := Int.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hc3 : IsCoprime 3 r := by
    apply IsCoprime.of_mul_right_right (y:=4)
    rw [hr4,show 2*v^2+3*v*w+3*w^2=2*v^2+3*(v*w+w^2) by ring]
    exact ((Int.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬(3:ℤ)∣2)).mul_right
      (Int.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬(3:ℤ)∣v)).pow_right).add_mul_left_right _
  have hcw : IsCoprime w r := by
    obtain ⟨b,hb⟩ : (2:ℤ) ∣ w := by omega
    have hbc := hc.symm.of_isCoprime_of_dvd_left (show b ∣ w by rw [hb]; exact dvd_mul_left _ _)
    have h' : IsCoprime b (2*r) := by
      rw [show 2*r=v^2+b*(3*v+6*b) by rw [hb] at hr4; linarith]
      exact hbc.pow_right.add_mul_left_right _
    rw [hb]
    exact hc2.mul_left h'.of_mul_right_right
  have hm : (4*s)^2 ≡ -2*a*(3*w^2)^2 [ZMOD (r.natAbs:ℤ)] := by
    rw [Int.modEq_iff_dvd, Int.natAbs_dvd]
    let l := 4*v^3+24*v^2*w+78*v*w^2+27*w^3
    refine ⟨-8*l,?_⟩
    unfold a l
    unfold G H at he
    linear_combination -8*he + 2*(4*v^3+24*v^2*w+78*v*w^2+27*w^3)*hr4
  have hj2 : jacobiSym (-2) r.natAbs = -1 := by
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd r.natAbs)]
    change jacobiSym (-2) (r.natAbs % 8) = -1
    rcases (show r.natAbs % 8=5 ∨ r.natAbs % 8=7 by omega) with h|h <;> rw [h] <;> norm_num
  have e := jacobiSym.mod_left' hm
  rw [jacobiSym.pow_left, jacobiSym.mul_left (-2*a),jacobiSym.mul_left (-2),
    square (hc3.mul_left hcw.pow_left), hja,hj2] at e
  nlinarith only [e,sq_nonneg (jacobiSym (4*s) r.natAbs)]

end EvenAux
open EvenAux

theorem evenH {s t v w m : ℤ} (_hc : IsCoprime s t) (hvw : IsCoprime v w)
    (h3 : ¬(3:ℤ) ∣ v) (hs3 : ¬(3:ℤ) ∣ s) (hv : v % 2 = 1)
    (hw : w=10*m^2) (ht : 2*t^2=w*H v w)
    (hs : s^2+3*t^2=v*G v w ∨ s^2-3*t^2=v*G v w) : m % 2 = 0 := by
  by_contra h
  have hw8 : w % 8 = 2 := by
    have hm := FctCube9.Quad.odd_sq_mod4 m (by omega)
    omega
  obtain ⟨h3',ha,hb⟩ := resid h3 hs3 hv hw8 ht hs
  rcases hs with h|h
  · exact branchA hvw h3' (ha h) hw8 ht h
  · exact branchB hvw h3' (hb h) hw8 ht h

end LargeFifteen
end

/- Cycle -/
section
namespace LargeFifteen.HDescent

def Good (a b : ℤ) : Prop := IsCoprime a b ∧ a % 2 = 1 ∧ ¬(3:ℤ) ∣ a ∧ ¬(5:ℤ) ∣ a

def Split : Prop := ∀ {u v D n : ℤ}, IsCoprime u v → (D=1125 ∨ D=18000) →
    u*v=D*n^8 → (u+v) % 8 = 1 → (u+v) % 3 = 1 →
    ∃ a b : ℤ, IsCoprime a b ∧ a % 2 = 1 ∧ n^2 = (a*b)^2 ∧ u+v = a^8+D*b^8 ∧ ¬(3:ℤ) ∣ a

private theorem fourth (a : ℤ) : a^4 % 16 = a % 2 := by
  have h : a ≡ a % 16 [ZMOD 16] := (Int.emod_emod ..).symm
  have h1 := h.pow 4
  unfold Int.ModEq at h1
  rw [h1,show a % 2 = a % 16 % 2 by omega]
  have := Int.emod_nonneg a (by decide : (16:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 16)
  interval_cases a % 16 <;> decide

private theorem four3 {a : ℤ} (ha : ¬ (3:ℤ) ∣ a) : a^4 % 3 = 1 := by
  have h := FctCube9.Quad.sq_mod3 a (by omega)
  rw [show a^4 = a^2*a^2 by ring,Int.mul_emod,h]
  decide

private theorem splitStep (sp : Split) {U D n x : ℤ} (hc : IsCoprime U (D*n))
    (hD : D=1125 ∨ D=18000) (h8 : U % 8 = 1) (h3 : U % 3 = 1)
    (he : U^2-x^2 = 4*D*n^8) :
    ∃ a b : ℤ, Good a b ∧ n^4=(a*b)^4 ∧ U=a^8+D*b^8 ∧
      b.natAbs ≤ n.natAbs ∧ (n ≠ 0 → b ≠ 0) ∧ (n % 2 = 0 → b % 2 = 0) := by
  obtain ⟨u,v,huv,hu,hv⟩ := halves hc (by omega) he
  obtain ⟨a,b,hab,ha,hn,hU,h3a⟩ := sp huv hD hu (by rwa [hv]) (by rwa [hv])
  rw [hv] at hU
  have h5 : ¬(5:ℤ) ∣ a := by
    intro h
    have hd : (5:ℤ) ∣ D := by omega
    exact FctCube9.Mordell.no_common hc (Nat.prime_iff_prime_int.mp Nat.prime_five)
      (hU.symm ▸ dvd_add (dvd_pow h (by decide)) (dvd_mul_of_dvd_left hd _))
      (dvd_mul_of_dvd_left hd _)
  have hnn : n.natAbs = (a*b).natAbs := by
    exact Int.natAbs_eq_natAbs_iff.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hn)
  have hb0 : (1:ℕ) ≤ a.natAbs := by omega
  rw [Int.natAbs_mul] at hnn
  refine ⟨a,b,⟨hab,ha,h3a,h5⟩,?_,hU,?_,?_,?_⟩
  · rw [show (4:ℕ) = 2*2 by rfl, pow_mul, pow_mul, hn]
  · rw [hnn]
    exact Nat.le_mul_of_pos_left _ hb0
  · rintro h rfl
    simp at hn
    exact h hn
  · intro h
    have heq := congrArg (fun t : ℤ => t % 2) hn
    simp only [sq, Int.mul_emod n n, Int.mul_emod (a*b) (a*b),Int.mul_emod a b,ha,h] at heq
    by_contra hb
    rw [show b % 2 = 1 by omega] at heq
    contradiction

private theorem smallStep (sp : Split) {a b x K D : ℤ} (hg : Good a b)
    (hD : D=1125 ∨ D=18000) (hK : (3:ℤ) ∣ K)
    (hc : IsCoprime (a^4+K*b^4) (D*b)) (h8 : (8:ℤ) ∣ K*b^4)
    (he : (a^4+K*b^4)^2-x^2=4*D*b^8) :
    ∃ c d : ℤ, Good c d ∧ a^4=c^8-K*c^4*d^4+D*d^8 ∧
      d.natAbs ≤ b.natAbs ∧ (b ≠ 0 → d ≠ 0) ∧ (b % 2 = 0 → d % 2 = 0) := by
  have h1 := fourth a
  have h2 := four3 hg.2.2.1
  have h3 := dvd_mul_of_dvd_left hK (b^4)
  have ha := hg.2.1
  obtain ⟨c,d,hg',hb,heq,hs⟩ := splitStep sp hc hD (by omega) (by omega) he
  rw [hb] at heq
  exact ⟨c,d,hg',by linear_combination heq,hs⟩

private theorem d8 {b : ℤ} (hb : b % 2 = 0) : (8:ℤ) ∣ b^4 := by
  have := fourth b
  omega

private theorem evenTail {e j k : ℤ} (he : e % 2 = 1) (hj : j % 2 = 1)
    (h : e^4=j^8-(-600)*j^4*k^4+18000*k^8) : k % 2 = 0 := by
  by_contra hne
  have hk : k % 2 = 1 := by omega
  have hm := congrArg (fun x : ℤ => x % 16) h
  have h8 : j^8 % 16 = 1 := by rw [show j^8=j^4*j^4 by ring, Int.mul_emod, fourth,hj]; decide
  rw [Int.add_emod,Int.sub_emod,Int.mul_emod 18000,Int.mul_emod (-600*j^4),
    Int.mul_emod (-600),h8,fourth e,fourth j,fourth k,he,hj,hk] at hm
  norm_num at hm

theorem cycle (sp : Split) {a b x : ℤ} (hg : Good a b) (hb : b % 2=0)
    (hx : x^2=a^8-300*a^4*b^4+18000*b^8) : b = 0 := by
  by_contra hn
  have h1 := copShift (K := -150) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    (.inl rfl) (by decide)
  obtain ⟨c,d,hc,ea,ld,nd,ed⟩ := smallStep sp hg (.inl rfl) (by decide) h1
    (dvd_mul_of_dvd_right (d8 hb) _) (x:=x) (by linear_combination -hx)
  have h2 := copShift75 hc.1 hc.2.2.1 hc.2.2.2
  obtain ⟨e,f,he,ec,lf,nf,ef⟩ := smallStep sp hc (.inl rfl) (by decide) h2
    (dvd_mul_of_dvd_right (d8 (ed hb)) _) (x:=a^2) (by linear_combination -ea)
  obtain ⟨g,rfl⟩ : (2:ℤ) ∣ f := by have := ef (ed hb); omega
  have heg : Good e g := ⟨he.1.of_mul_right_right,he.2⟩
  have h3 := copShift (K := -600) heg.1 he.2.1 he.2.2.1 he.2.2.2
    (.inr rfl) (by decide)
  obtain ⟨j,k,hj,ee,lk,nk,_⟩ := smallStep sp heg (.inr rfl) (by decide) h3
    (dvd_mul_of_dvd_left (by decide) _) (x:=c^2) (by linear_combination -ec)
  have hk := evenTail he.2.1 hj.2.1 ee
  have h4 := copShift (K := 300) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
    (.inr rfl) (by decide)
  obtain ⟨l,m,hl,ej,lm,nm,em⟩ := smallStep sp hj (.inr rfl) (by decide) h4
    (dvd_mul_of_dvd_right (d8 hk) _) (x:=e^2) (by linear_combination -ee)
  have ng : g ≠ 0 := right_ne_zero_of_mul (nf (nd hn))
  have lt : m.natAbs < b.natAbs := by rw [Int.natAbs_mul] at lf; norm_num at lf; omega
  exact nm (nk ng) (cycle sp hl (em hk) (x:=j^2) (by linear_combination ej))
termination_by b.natAbs

theorem closeH {s t v w m r : ℤ} (hc : IsCoprime s t) (hvw : IsCoprime v w)
    (h3 : ¬(3:ℤ) ∣ v) (hs3 : ¬(3:ℤ) ∣ s) (hv : v % 2 = 1)
    (hw : w=10*m^2) (hr : H v w=5*r^2) (ht : 2*t^2=w*H v w)
    (hs : s^2+3*t^2=v*G v w ∨ s^2-3*t^2=v*G v w) : w = 0 := by
  have hm := evenH hc hvw h3 hs3 hv hw ht hs
  have h5 : ¬(5:ℤ) ∣ v := fun h => FctCube9.Mordell.no_common hvw
    (Nat.prime_iff_prime_int.mp Nat.prime_five) h (by omega)
  have he : (v^2+300*m^4)^2-r^2=4*18000*m^8 := by
    unfold H at hr
    rw [hw] at hr
    apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
    linear_combination hr
  have hcv : IsCoprime v (18000*m) := by
    have hc' := (Int.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬(2:ℤ) ∣ v)).symm
    have hcm : IsCoprime v m := hvw.of_isCoprime_of_dvd_right ⟨10*m,by rw [hw];ring⟩
    rw [show (18000:ℤ)=2^4*3^2*5^3 by decide]
    exact ((hc'.pow_right.mul_right
      (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right).mul_right
      ((Nat.prime_iff_prime_int.mp Nat.prime_five).coprime_iff_not_dvd.mpr h5).symm.pow_right).mul_right hcm
  have hcu : IsCoprime (v^2+300*m^4) (18000*m) := by

    rw [show (18000:ℤ)=2^4*3^2*5^3 by decide]
    have hz : IsCoprime (v^2+300*m^4) (2*3*5*m) := by
      rw [show 300*m^4=(2*3*5*m)*(10*m^3) by ring]
      exact ((hcv.pow_left (m:=2)).of_isCoprime_of_dvd_right
        (mul_dvd_mul_right (by decide : (2:ℤ)*3*5 ∣ 18000) m)).add_mul_left_left _
    exact (hz.pow_right (n:=4)).of_isCoprime_of_dvd_right ⟨45*m^3,by ring⟩
  have h8 : v^2 % 8 = 1 := by
    rw [sq,Int.mul_emod]
    rcases (show v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 by omega) with e|e|e|e <;> rw [e] <;> decide
  have h3' := FctCube9.Quad.sq_mod3 v (by omega)
  have hm' := d8 hm
  obtain ⟨a,b,hg,h4,hU,_,hn,hb⟩ := splitStep (@split8) hcu (.inr rfl) (by omega) (by omega) he
  rw [h4] at hU
  have hb0 := cycle (@split8) hg (hb hm) (x:=v) (by linear_combination hU)
  have hm0 : m=0 := by by_contra h; exact hn h hb0
  simp [hw,hm0]

end LargeFifteen.HDescent
end

/- Plus -/
section
namespace LargeFifteen

private theorem square_mod_four (x : ℤ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  rw [sq, Int.mul_emod]
  rcases (show x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 by omega)
    with e|e|e|e <;> rw [e] <;> decide

private theorem plus_residues {s t v w : ℤ} (h3 : ¬ (3:ℤ) ∣ v)
    (hv : v % 2 = 1) (hw : w % 2 = 0)
    (hs : s^2-3*t^2=7*(v*G v w)+12*(w*H v w))
    (ht : 2*t^2=4*(v*G v w)+7*(w*H v w)) :
    v % 4 = 3 ∧ (w % 8 = 2 ∨ w % 8 = 4) := by
  obtain ⟨hg,hh⟩ : G v w % 8 = 1 ∧ H v w % 8 = 5 :=
    (modGH (w:=w) h3 (by omega)).2.2.2 hv
  have p : (v * G v w) % 8 = v % 8 := by
    rw [Int.mul_emod, hg, mul_one, Int.emod_emod]
  have q : (w * H v w) % 8 = (5*w) % 8 := by
    rw [Int.mul_emod w, hh, Int.mul_emod 5 w, mul_comm]
    rfl
  have := square_mod_four s
  have := square_mod_four t
  omega

private theorem form_residues {v w : ℤ} (hv : v % 4 = 3)
    (hw : w % 8 = 2 ∨ w % 8 = 4) :
    ((v^2+3*v*w+3*w^2) % 8 = 7 ∧ (v+w) % 4 = 1) ∨
      (v^2+3*v*w+3*w^2) % 8 = 5 := by
  have hm : (v^2+3*v*w+3*w^2) % 8 =
      ((v % 8)^2+3*(v % 8)*(w % 8)+3*(w % 8)^2) % 8 := by
    have a := (Int.mod_modEq v 8).symm
    have b := (Int.mod_modEq w 8).symm
    exact ((a.pow 2).add ((a.mul_left 3).mul b)).add ((b.pow 2).mul_left 3)
  rw [hm]
  rcases hw with e|e
  · left
    refine ⟨?_, by omega⟩
    rcases (show v % 8 = 3 ∨ v % 8 = 7 by omega) with a|a <;> rw [a,e] <;> decide
  · right
    rcases (show v % 8 = 3 ∨ v % 8 = 7 by omega) with a|a <;> rw [a,e] <;> decide

private theorem swap_character {a r : ℤ} (hr : 0 ≤ r) (hro : r % 2 = 1) (ha : a % 2 = 1)
    (he : r % 4 = 1 ∨ a % 4 = 1)
    (hj : jacobiSym r a.natAbs = 1) : jacobiSym a r.natAbs = 1 := by
  have hq := jacobiSym.quadratic_reciprocity_if
    (by omega : a.natAbs % 2 = 1) (by omega : r.natAbs % 2 = 1)
  rw [Int.natAbs_of_nonneg hr, hj] at hq
  by_cases h : 0 ≤ a
  · rw [Int.natAbs_of_nonneg h, ite_eq_right (by omega)] at hq
    exact hq.symm
  have hjm : jacobiSym (-1) r.natAbs = (if r.natAbs % 4 = 1 then 1 else -1) := by
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd r.natAbs)]
    change jacobiSym (-1) (r.natAbs % 4) = _
    rcases (show r.natAbs % 4 = 1 ∨ r.natAbs % 4 = 3 by omega) with e|e <;>
      rw [e] <;> norm_num
  have hx : a = -1*(a.natAbs:ℤ) := by omega
  rw [hx,jacobiSym.mul_left,hjm,← hq]
  split_ifs <;> norm_num <;> omega

private theorem square_character {x y : ℤ} (hc : IsCoprime x y) :
    jacobiSym (x^2) y.natAbs = 1 := by
  apply jacobiSym.sq_one'
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact Int.isCoprime_iff_nat_coprime.mp hc

theorem no_plus_four {s t v w : ℤ} (hc : IsCoprime v w) (h3 : ¬ (3:ℤ) ∣ v)
    (hv : v % 2 = 1) (hw : w % 2 = 0)
    (hs : s^2-3*t^2=7*(v*G v w)+12*(w*H v w))
    (ht : 2*t^2=4*(v*G v w)+7*(w*H v w)) : False := by
  let r := v^2+3*v*w+3*w^2
  have hr : 0 ≤ r := by
    unfold r
    nlinarith [sq_nonneg (2*v+3*w), sq_nonneg w]
  obtain ⟨ha,hb⟩ := plus_residues h3 hv hw hs ht
  have h8 : (r % 8 = 7 ∧ (v+w) % 4 = 1) ∨ r % 8 = 5 := form_residues ha hb
  have hro : r % 2 = 1 := by omega
  have hj2 : jacobiSym (-2) r.natAbs = -1 := by
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega) : Odd r.natAbs)]
    change jacobiSym (-2) (r.natAbs % 8) = -1
    rcases (show r.natAbs % 8 = 7 ∨ r.natAbs % 8 = 5 by omega) with e|e <;>
      rw [e] <;> norm_num
  have hjv : jacobiSym (v+w) r.natAbs = 1 := by
    apply swap_character hr hro (by omega) (by omega)
    have hmod : r ≡ w^2 [ZMOD ((v+w).natAbs:ℤ)] := by
      rw [Int.modEq_iff_dvd, Int.natAbs_dvd]
      exact ⟨-(v+2*w), by unfold r; ring⟩
    rw [jacobiSym.mod_left' hmod]
    exact square_character (by simpa using (hc.add_mul_right_left 1).symm)
  have hc3 : IsCoprime 3 r := by
    rw [show r=v^2+3*(v*w+w^2) by unfold r; ring]
    exact (Int.prime_three.coprime_iff_not_dvd.mpr h3).pow_right.add_mul_left_right _
  have hcw : IsCoprime w r := by
    rw [show r=v^2+w*(3*v+3*w) by unfold r; ring]
    exact hc.symm.pow_right.add_mul_left_right _
  have hmod : (2*t)^2 ≡ -2*(v+w)*(3*w^2)^2 [ZMOD (r.natAbs:ℤ)] := by
    rw [Int.modEq_iff_dvd, Int.natAbs_dvd]
    refine ⟨-2*(4*v^3+23*v^2*w+39*v*w^2+24*w^3), ?_⟩
    unfold r
    unfold G H at ht
    linear_combination -2*ht
  have hj := jacobiSym.mod_left' hmod
  rw [jacobiSym.pow_left, jacobiSym.mul_left (-2*(v+w)), jacobiSym.mul_left (-2),
    square_character (hc3.mul_left hcw.pow_left), hjv, hj2] at hj
  nlinarith only [hj, sq_nonneg (jacobiSym (2*t) r.natAbs)]

end LargeFifteen
end
