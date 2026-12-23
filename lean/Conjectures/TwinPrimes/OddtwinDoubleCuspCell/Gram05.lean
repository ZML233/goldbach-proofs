import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram01

/- SPDX-License-Identifier: Apache-2.0
   Complementary divisor estimates for the left Gram form. -/

-- LGGeomHead
section
/-! A mark is equivalent to a specified coefficient and arbitrary shorter digits.
The leading coefficient of S is kept, including the nonmonic case. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {f n r z s m H l : ℕ}
  {L D B W P R S a u e v c E A : F[X]}

set_option maxHeartbeats 1600000 in
def tiny (N x : F[X]) (l : ℕ) : Prop :=
  ∃ j : F[X], x-N*j ∈ V F l

set_option maxHeartbeats 1600000 in
theorem tiny_neg (N x : F[X]) (l : ℕ) : tiny N (-x) l ↔ tiny N x l := by
  constructor <;> rintro ⟨j,hj⟩ <;> refine ⟨-j,?_⟩ <;>
    convert (V F _).neg_mem hj using 1 <;> ring

set_option maxHeartbeats 1600000 in
theorem mark_iff_tiny (hm : D.Monic) :
    Mark D H W ↔ tiny D (W-X^(D.natDegree-H)) (D.natDegree-H) := by
  let d := D.natDegree-H
  let v := W-X^d
  constructor
  · intro h
    refine ⟨v /ₘ D,?_⟩
    change v-D*(v /ₘ D) ∈ V F d
    rw [←eq_sub_of_add_eq (modByMonic_add_div v D)]
    exact h
  · rintro ⟨j,hj⟩
    change v-D*j ∈ V F d at hj
    change v %ₘ D ∈ V F d
    have he : v %ₘ D = (v-D*j) %ₘ D := by
      apply modByMonic_eq_of_dvd_sub hm
      rw [sub_sub_cancel]
      exact dvd_mul_right _ _
    rw [he,(modByMonic_eq_self_iff hm).mpr (by
      rw [degree_eq_natDegree hm.ne_zero]
      exact mem_degreeLT.mp (LT_mono (Nat.sub_le _ _) hj))]
    exact hj

set_option maxHeartbeats 1600000 in
theorem mark_head (hL : L ≠ 0) (hm : D.Monic)
    (hn : l+f=D.natDegree+f-H+L.natDegree)
    (h : L*W-B*X^f ∈ V F (l+f)) :
    Mark (D*X^f) H W ↔ tiny (L*D) (B-C L.leadingCoeff * X^l) l := by
  rw [mark_iff_tiny (hm.mul (monic_X_pow _)),hm.natDegree_mul (monic_X_pow _),natDegree_X_pow]
  let d := D.natDegree+f-H
  have hl : L-C L.leadingCoeff * X^L.natDegree ∈ V F L.natDegree := by
    rw [self_sub_C_mul_X_pow,mem_degreeLT,← degree_eq_natDegree hL]
    exact degree_eraseLead_lt hL
  have hq : L * X^d - C L.leadingCoeff * X^l * X^f ∈ V F (l+f) := by
    rw [mul_assoc (C _) (X^l) (X^f),←pow_add,hn,add_comm _ L.natDegree, pow_add]
    rw [←mul_assoc,←sub_mul]
    exact X_pow_mul_LT _ _ _ hl
  unfold tiny
  refine exists_congr fun j => ?_
  let p := W-X^d-D*X^f*j
  let q := B-C L.leadingCoeff * X^l-L*D*j
  have hsmall : L*p-q*X^f ∈ V F (l+f) := by
    convert (V F _).sub_mem h hq using 1
    unfold p q
    ring
  change p ∈ V F d ↔ q ∈ V F l
  rw [←mul_lt_iff hL p d,show d+L.natDegree=l+f from hn.symm]
  constructor
  · intro hp
    apply LT_of_X_pow_mul _ l f
    simpa only [sub_sub_cancel] using (V F _).sub_mem hp hsmall
  · intro hq'
    simpa only [sub_add_cancel] using (V F _).add_mem hsmall (X_pow_mul_LT _ _ f hq')

set_option maxHeartbeats 1600000 in
theorem sharp_err (ha : a ∈ V F m) (hv : u-v ∈ V F n)
    (h : m+n ≤ f+l+1) :
    a*u-(a*v) /ₘ X^f * X^f ∈ V F (l+f) := by
  by_cases hm : m=0
  · subst m
    simp [(mem_V_zero_iff F).mp ha]
  have ha' : a ∈ V F (m-1+1) := LT_mono (by omega) ha
  have hh := mul_mem_LT _ _ _ _ ha' hv
  convert (V F (l+f)).add_mem (LT_mono (by omega) hh)
    (LT_mono (Nat.le_add_left _ _) (xrem (a*v) f)) using 1
  ring

set_option maxHeartbeats 1600000 in
theorem sharp_pair {y y' : Fin f → F} (h : Trunc c y y' E A e)
    (ha : a ∈ V F m) (hs : m+c.natDegree ≤ f+l+1) :
    c * (a * PP f 1 y) - (plusShift f c.natDegree e a - a * E) * X^f ∈ V F (l+f) ∧
    c * (a * PP f 1 y') - (a * A - minusShift f c.natDegree e a) * X^f ∈ V F (l+f) := by
  let v := c * PP f 1 y' - (A - 1) * X^f
  have hv : Tail f c.natDegree e v := ⟨_, h.1.2.1, h.1.2.2.1, h.2, h.1.2.2.2⟩
  constructor
  · unfold plusShift
    convert sharp_err ha h.2 hs using 1
    ring
  · unfold minusShift
    convert sharp_err ha (tail_mate hv) hs using 1
    unfold v
    ring

end FruitG1.LeftGain
end
end

-- LGGeomWave
section
/-! Exact real normalization of the centered completed packet. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {f n k r z s m H l b d : ℕ}
  {J L D B W P R S a u e v c E A : F[X]}

set_option maxHeartbeats 2000000 in
theorem single_mark (hP : P ∈ M F z) (hD : D ∈ M F r)
    (hS : S ≠ 0) (hHz : H ≤ z) (hH : H ≤ f+r)
    {y : Fin f → F} (t : F[X])
    (h : P*R*S*(a*PP f 1 y)-B*X^f ∈ V F (z-H+r+S.natDegree+f)) :
    Mark (D*X^f) H (R*(a*PP f 1 y+t*X^f)) ↔
    tiny (P*S*D) (B+P*R*S*t-C S.leadingCoeff*X^(z-H+r+S.natDegree)) (z-H+r+S.natDegree) := by
  have he : (P*S)* (R*(a*PP f 1 y+t*X^f))-(B+P*R*S*t)*X^f ∈ V F (z-H+r+S.natDegree+f) := by
    convert h using 1
    ring
  rw [mark_head (mul_ne_zero hP.1.ne_zero hS) hD.1 _ he]
  · rw [leadingCoeff_mul,hP.1.leadingCoeff,one_mul]
  · rw [natDegree_mul hP.1.ne_zero hS,hP.2,hD.2]
    omega

set_option maxHeartbeats 2000000 in
theorem both_marks (hP : P ∈ M F z) (hR : R ∈ M F z) (hD : D ∈ M F r)
    (hS : S ≠ 0) (hHz : H ≤ z) (hH : H ≤ f+r)
    {y : Fin f → F} (t : F[X])
    (h : P*R*S*(a*PP f 1 y)-B*X^f ∈ V F (z-H+r+S.natDegree+f)) :
    let U := B+P*R*S*t-C S.leadingCoeff*X^(z-H+r+S.natDegree)
    Both P R D H a t y ↔
    tiny (P*S*D) U (z-H+r+S.natDegree) ∧ tiny (R*S*D) U (z-H+r+S.natDegree) := by
  have h' := h
  rw [mul_comm P R] at h'
  have hm := single_mark hR hD hS hHz hH t h'
  rw [mul_comm R P] at hm
  dsimp only [Both]
  rw [hm,single_mark hP hD hS hHz hH t h,and_comm]

variable [Fintype F]

set_option maxHeartbeats 2000000 in
def pulse (P R D a : F[X]) (H r : ℕ) (y : Fin f → F) : ℝ :=
  ∑ t : V F r, ((if Both P R D H a t.val y then (Fintype.card F:ℝ)^(2*H) else 0) - 1)

set_option maxHeartbeats 2000000 in
def totalPulse (P R D : F[X]) (H b r : ℕ) (y : Fin f → F) : ℝ :=
  ∑ a ∈ frequencies F (b-r), pulse P R D a.val H r y

set_option maxHeartbeats 2000000 in
theorem pulse_center (hD : D ∈ M F r) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (hH : 0 < H) (hf : H ≤ f+r) (hf0 : 0 < f) (b : ℕ) (y : Fin f → F) :
    (Fintype.card F:ℂ)^r * centered ψ P R D H b f y = (totalPulse P R D H b r y : ℂ) := by
  rw [centered,mul_sub,weightPlus_eq hψ P R hD.1 hD.2 b hH hf hf0,zeroMode,hD.2]
  simp only [totalPulse,pulse,sum_sub_distrib,sum_const,card_univ,card_V,
    nsmul_eq_mul,Nat.cast_pow,mul_one,Complex.ofReal_sub,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,apply_ite Complex.ofReal,Complex.ofReal_zero]
  ring

set_option maxHeartbeats 2000000 in
theorem pulse_product (hD : D ∈ M F r) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (hH : 0 < H) (hf : H ≤ f+r) (hf0 : 0 < f) (b : ℕ) (y y' : Fin f → F) :
    (conj (centered ψ P R D H b f y') * centered ψ P R D H b f y).re =
      ((Fintype.card F:ℝ)^(2*r))⁻¹ * (totalPulse P R D H b r y * totalPulse P R D H b r y') := by
  rw [←div_eq_inv_mul]
  apply (eq_div_iff (by positivity : (Fintype.card F:ℝ)^(2*r) ≠ 0)).mpr
  have he := congrArg Complex.re (congrArg₂ (·*·)
    (congrArg (starRingEnd ℂ) (pulse_center (P:=P) (R:=R) hD hψ hH hf hf0 b y'))
    (pulse_center (P:=P) (R:=R) hD hψ hH hf hf0 b y))
  rw [map_mul,map_pow,map_natCast,Complex.conj_ofReal,
    mul_mul_mul_comm,←pow_add,←Complex.ofReal_natCast,←Complex.ofReal_pow,
    Complex.re_ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re] at he
  rw [mul_comm,two_mul,he,mul_comm]

end FruitG1.LeftGain
end
end

-- LGGeomParam
section
/-! Exact parameterization of the nondiagonal relation by a unit and its inverse,
together with the leading coefficients of the lower polynomial. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {f k n : ℕ} {c E A e : F[X]}

set_option maxHeartbeats 1600000 in
lemma rem_exists (hc : c ≠ 0) (a : F[X]) :
    ∃ v ∈ V F c.natDegree, c ∣ a-v := by
  refine ⟨a % c, ?_,a/c,?_⟩
  · rw [mem_degreeLT,←degree_eq_natDegree hc]
    exact Polynomial.degree_mod_lt a hc
  · linear_combination -EuclideanDomain.mod_add_div a c

set_option maxHeartbeats 1600000 in
lemma tail_exists (hu : e ∈ V F f) :
    ∃ v ∈ V F f, (e-v)*X^f-e*v ∈ V F f := by
  obtain ⟨hm,hd⟩ := monic_of_sub f (X^f+e) (by simpa using hu)
  obtain ⟨r,hr,v,hv⟩ := rem_exists hm.ne_zero (e*X^f)
  rw [hd] at hr
  refine ⟨v,LT_of_monic_mul _ _ f f hm hd ?_,?_⟩
  · rw [←hv]
    exact (V F _).sub_mem (X_pow_mul_LT _ f f hu) (LT_mono (by omega) hr)
  · rw [show (e-v)*X^f-e*v = r by linear_combination hv]
    exact hr

set_option maxHeartbeats 1600000 in
lemma polynomial_PP [Fintype F] (ha : e ∈ V F f) :
    ∃ y : Fin f → F, PP f 1 y=e := by
  let g : (Fin f → F) → V F f := fun y => ⟨PP f 1 y,PP_mem' f 1 y⟩
  have h : Function.Bijective g := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ he => PP_inj (congrArg Subtype.val he),by rw [card_V,Fintype.card_fun,Fintype.card_fin]⟩
  obtain ⟨y,hy⟩ := h.surjective ⟨e,ha⟩
  exact ⟨y,congrArg Subtype.val hy⟩

set_option maxHeartbeats 1600000 in
lemma inner_digits [Fintype F] (hc : c ≠ 0)
    (he : e ∈ V F f) {B : F[X]} (hb : B ∈ V F c.natDegree) :
    ∃ y : Fin f → F, c*PP f 1 y + B*X^f - e ∈ V F c.natDegree := by
  obtain ⟨v,hv,Y,hY⟩ := rem_exists hc (e-B*X^f)
  have hY' : Y ∈ V F f := by
    apply (mul_lt_iff hc _ _).mp
    rw [←hY,add_comm f]
    exact (V F _).sub_mem ((V F _).sub_mem
      (LT_mono (Nat.le_add_left ..) he) (X_pow_mul_LT _ _ _ hb))
      (LT_mono (Nat.le_add_right ..) hv)
  obtain ⟨y,hy⟩ := polynomial_PP hY'
  refine ⟨y,?_⟩
  rw [hy,←hY]
  convert (V F _).neg_mem hv using 1
  ring

set_option maxHeartbeats 1600000 in
lemma trunc_lift [Fintype F] (hc : c ≠ 0) (hn : 0 < c.natDegree)
    (hf : k+c.natDegree=f) (he : e ∈ V F k) (hE : E ∈ V F c.natDegree)
    (hA : A ∈ V F c.natDegree) (hae : c ∣ A*E-1) :
    ∃ y y' : Fin f → F, Trunc c y y' E A e := by
  let U := e*X^c.natDegree
  have hu : U ∈ V F f := hf ▸ X_pow_mul_LT _ _ _ he
  obtain ⟨v,hv,hv'⟩ := tail_exists hu
  have hone : (1:F[X]) ∈ V F c.natDegree := by
    rw [mem_lt_iff one_ne_zero,natDegree_one];exact hn
  obtain ⟨y,hy⟩ := inner_digits hc hu ((V F _).sub_mem hE hone)
  obtain ⟨y',hy'⟩ := inner_digits hc hv ((V F _).sub_mem hone hA)
  let u' := c*PP f 1 y + (E-1)*X^f
  let v' := c*PP f 1 y' - (A-1)*X^f
  have hu' : u'-U ∈ V F c.natDegree := hy
  have hv'' : v'-v ∈ V F c.natDegree := by
    convert hy' using 1
    unfold v'
    ring
  have hu0 : u' ∈ V F f := by
    simpa using (V F f).add_mem (LT_mono (by omega) hu') hu
  have hv0 : v' ∈ V F f := by
    simpa using (V F f).add_mem (LT_mono (by omega) hv'') hv
  have ht : (X:F[X])^f ∈ V F (f+1) := by
    rw [mem_degreeLT,degree_X_pow,Nat.cast_lt];omega
  refine ⟨y,y',⟨hae,hu0,hv0,?_⟩,hy⟩
  change (u'-v')*X^f-u'*v' ∈ V F (f+c.natDegree)
  have h₁ := mul_mem_LT _ _ _ _ ((V F (f+1)).sub_mem ht (LT_mono (by omega) hv)) hu'
  have h₂ := mul_mem_LT _ _ _ _ ((V F (f+1)).add_mem ht (LT_mono (by omega) hu0)) hv''
  convert (V F _).sub_mem ((V F _).add_mem
    (LT_mono (Nat.le_add_right ..) hv') h₁) h₂ using 1
  ring

set_option maxHeartbeats 1600000 in
lemma trunc_keys {y y' : Fin f → F} {A' E' e' : F[X]}
    (h : Trunc c y y' E A e) (h' : Trunc c y y' E' A' e') :
    E=E' ∧ A=A' ∧ e=e' := by
  obtain ⟨rfl,rfl⟩ := link_uniq h.1 h'.1
  refine ⟨rfl,rfl,eq_of_small_mul (k:=c.natDegree) ?_⟩
  convert (V F _).sub_mem h'.2 h.2 using 1
  ring

end FruitG1.LeftGain
end
end

-- LGGeomTiny
section
/-! The common residue of the two short representatives determines a translation
in the D-coordinate, and the remaining digits run independently modulo P and R. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {f n k r z s m H l b d : ℕ}
  {J L D B W P R S a u e v c E A : F[X]}

set_option maxHeartbeats 2000000 in
lemma tiny_quotient (hS : S ≠ 0) (B Y : F[X]) (d : ℕ) :
    tiny (P*S*D) (B+S*Y) (d+S.natDegree) ↔ tiny (P*D) (B/S+Y) d := by
  unfold tiny
  refine exists_congr fun j => ?_
  have hm : B % S ∈ V F (d+S.natDegree) := by
    apply LT_mono (Nat.le_add_left ..)
    rw [mem_degreeLT,←degree_eq_natDegree hS]
    exact Polynomial.degree_mod_lt B hS
  rw [←mul_lt_iff hS (B/S+Y-P*D*j) d]
  have hh : B+S*Y-P*S*D*j = B % S+S*(B/S+Y-P*D*j) := by
    linear_combination -EuclideanDomain.mod_add_div B S
  rw [hh]
  constructor
  · intro h
    simpa only [add_sub_cancel_left] using (V F _).sub_mem h hm
  · exact (V F _).add_mem hm

set_option maxHeartbeats 2000000 in
def preimage (P D w : F[X]) (d : ℕ) : Prop := ∃ x : V F d, P ∣ w-D*x.val

set_option maxHeartbeats 2000000 in
lemma tiny_translate (hD : D ∈ M F r) (hpd : IsCoprime P D)
    {w : F[X]} (t : V F r) (hw : D ∣ w+t.val) (d : ℕ) :
    tiny (P*D) w (d+r) ↔ preimage P D (-w-t.val) d := by
  obtain ⟨u,hu⟩ := hw
  have hsmall : t.val ∈ V F (d+r) := LT_mono (Nat.le_add_left ..) t.property
  constructor
  · rintro ⟨j,hj⟩
    have hx : P*j-u ∈ V F d := by
      apply (mul_lt_iff hD.1.ne_zero _ d).mp
      rw [hD.2]
      convert (V F _).neg_mem ((V F _).add_mem hj hsmall) using 1
      linear_combination hu
    exact ⟨⟨_,hx⟩,-(D*j),by change -w-t.val-D*(P*j-u)=_;linear_combination -hu⟩
  · rintro ⟨x,hx⟩
    have hp : P ∣ D*(u+x.val) := by
      rw [mul_add,←hu,show w+t.val+D*x.val= -(-w-t.val-D*x.val) by ring]
      exact dvd_neg.mpr hx
    obtain ⟨j,hj⟩ := hpd.dvd_of_dvd_mul_left hp
    have he := (mul_lt_iff hD.1.ne_zero (-x.val) d).mpr ((V F _).neg_mem x.property)
    rw [hD.2] at he
    refine ⟨j,?_⟩
    convert (V F _).sub_mem he hsmall using 1
    linear_combination hu + D*hj

set_option maxHeartbeats 2000000 in
lemma preimage_congr {x y : F[X]} (h : P ∣ x-y) (d : ℕ) :
    preimage P D x d ↔ preimage P D y d := by
  unfold preimage
  refine exists_congr fun a => ?_
  constructor
  · intro hd
    simpa only [sub_sub_sub_cancel_left] using dvd_sub hd h
  · intro hd
    simpa only [sub_add_sub_cancel] using dvd_add h hd

set_option maxHeartbeats 2000000 in
lemma preimage_axis (hS : S≠0) (hD : D ∈ M F r) (hpd : IsCoprime P D)
    (B Y a x : F[X]) (t : V F r)
    (ht : D ∣ B/S + Y + t.val) (hx : P ∣ Y + a*x) (d : ℕ) :
    tiny (P*S*D) (B+S*Y) (d+r+S.natDegree) ↔ preimage P D (a*x-(B/S+t.val)) d := by
  rw [tiny_quotient hS, tiny_translate hD hpd t ht d]
  apply preimage_congr
  rw [show -(B/S+Y)-t.val-(a*x-(B/S+t.val)) = -(Y+a*x) by ring]
  exact dvd_neg.mpr hx

set_option maxHeartbeats 2000000 in
lemma residue_congruence (hD : D ∈ M F r) (w : F[X]) :
    ∃ t : V F r, D ∣ w+t.val := by
  obtain ⟨a,ha,hd⟩ := rem_exists hD.1.ne_zero w
  rw [hD.2] at ha
  exact ⟨⟨-a,(V F _).neg_mem ha⟩,by change D ∣ w + -a; rwa [←sub_eq_add_neg]⟩

variable [Fintype F]

set_option maxHeartbeats 2000000 in
lemma sum_transfer_d (hD : D ∈ M F r) {N : F[X]} (hn : IsCoprime N D)
    (w : F[X]) (f g : V F r → ℝ)
    (h : ∀ t t' : V F r, D ∣ w+N*t.val+t'.val → f t=g t') :
    ∑ t, f t = ∑ t, g t := by
  choose T hT using fun t : V F r => residue_congruence hD (w+N*t.val)
  have hi : Function.Injective T := by
    intro t u he
    have hd := dvd_sub (hT t) (hT u)
    rw [he,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,←mul_sub] at hd
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply small_dvd _ (hn.symm.dvd_of_dvd_mul_left hd)
    rw [hD.2]
    exact (V F _).sub_mem t.property u.property
  exact Fintype.sum_equiv (Equiv.ofBijective T
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)) f g fun i => h _ _ (hT i)

end FruitG1.LeftGain
end
end

-- LGGeomCRT
section
/-! Simultaneous reduction modulo PS and RS. The common S need not be squarefree
or relatively prime to either remaining modulus. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {f n k r z s m H l b d : ℕ}
  {J L D B W P R S a u e v c E A : F[X]}

set_option maxHeartbeats 2000000 in
def Coord (S P R w u x y : F[X]) : Prop :=
  ∃ h : F[X], w = u+S*h ∧ P ∣ h-x ∧ R ∣ h-y

variable {w x y w' u' x' y' : F[X]}

set_option maxHeartbeats 2000000 in
lemma coord_project (hS : S ≠ 0) (hP : P ≠ 0) (hR : R ≠ 0) (w : F[X]) :
    ∃ (u : V F S.natDegree) (x : V F P.natDegree) (y : V F R.natDegree),
      Coord S P R w u.val x.val y.val := by
  obtain ⟨t,ht,q,hq⟩ := rem_exists hS w
  obtain ⟨a,ha,h₁⟩ := rem_exists hP q
  obtain ⟨b,hb,h₂⟩ := rem_exists hR q
  exact ⟨⟨t,ht⟩,⟨a,ha⟩,⟨b,hb⟩,q,by change w=t+S*q;linear_combination hq,h₁,h₂⟩

set_option maxHeartbeats 2000000 in
lemma coord_unique (hS : S ≠ 0) (h : Coord S P R w u x y)
    (h' : Coord S P R w u' x' y')
    (hu : u ∈ V F S.natDegree) (hu' : u' ∈ V F S.natDegree)
    (hx : x ∈ V F P.natDegree) (hx' : x' ∈ V F P.natDegree)
    (hy : y ∈ V F R.natDegree) (hy' : y' ∈ V F R.natDegree) :
    u=u' ∧ x=x' ∧ y=y' := by
  obtain ⟨a,ha,h₁,h₂⟩ := h
  obtain ⟨b,hb,h₁',h₂'⟩ := h'
  have he : u=u' := by
    apply sub_eq_zero.mp
    exact small_dvd ((V F _).sub_mem hu hu') ⟨b-a,by linear_combination hb-ha⟩
  subst u'
  have hab := mul_left_cancel₀ hS (add_left_cancel (ha.symm.trans hb))
  subst b
  exact ⟨rfl,sub_eq_zero.mp (small_dvd ((V F _).sub_mem hx hx') (by
    simpa only [sub_sub_sub_cancel_left] using dvd_sub h₁' h₁)),
    sub_eq_zero.mp (small_dvd ((V F _).sub_mem hy hy') (by
    simpa only [sub_sub_sub_cancel_left] using dvd_sub h₂' h₂))⟩

set_option maxHeartbeats 2000000 in
lemma coord_lift (hS : S ≠ 0) (hP : P ≠ 0) (hR : R ≠ 0)
    (hpr : IsCoprime P R) (u : V F S.natDegree) (x y : F[X]) :
    ∃ w : V F (P*R*S).natDegree, Coord S P R w.val u.val x y := by
  obtain ⟨a,b,he⟩ := hpr
  obtain ⟨q,hq,h⟩ := rem_exists (mul_ne_zero hP hR) (b*R*x+a*P*y)
  have hs : u.val+S*q ∈ V F (P*R*S).natDegree := by
    rw [natDegree_mul (mul_ne_zero hP hR) hS]
    exact (V F _).add_mem (LT_mono (Nat.le_add_left ..) u.property)
      ((mul_lt_iff hS _ _).mpr hq)
  obtain ⟨t,ht⟩ := h
  refine ⟨⟨_,hs⟩,q,rfl,⟨a*(y-x)-R*t,?_⟩,⟨b*(x-y)-P*t,?_⟩⟩
  · linear_combination x * he - ht
  · linear_combination y * he - ht

set_option maxHeartbeats 2000000 in
lemma coord_fixed (hpr : IsCoprime P R)
    (h : Coord S P R w u x y) (h' : Coord S P R w' u x y)
    (hw : w ∈ V F (P*R*S).natDegree) (hw' : w' ∈ V F (P*R*S).natDegree) :
    w=w' := by
  obtain ⟨a,ha,h₁,h₂⟩ := h
  obtain ⟨b,hb,h₁',h₂'⟩ := h'
  have hd : P*R ∣ a-b := hpr.mul_dvd
    (by simpa only [sub_sub_sub_cancel_right] using dvd_sub h₁ h₁')
    (by simpa only [sub_sub_sub_cancel_right] using dvd_sub h₂ h₂')
  apply sub_eq_zero.mp
  apply small_dvd ((V F _).sub_mem hw hw')
  rw [ha,hb,add_sub_add_left_eq_sub,←mul_sub,mul_comm S]
  exact mul_dvd_mul_right hd _

set_option maxHeartbeats 2000000 in
lemma coord_mod (h : Coord S P R w u x y) :
    P*S ∣ w-(u+S*x) ∧ R*S ∣ w-(u+S*y) ∧ S ∣ w-u := by
  obtain ⟨a,ha,h₁,h₂⟩ := h
  rw [ha,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,add_sub_cancel_left,
    ←mul_sub,←mul_sub,mul_comm P,mul_comm R]
  exact ⟨mul_dvd_mul_left S h₁,mul_dvd_mul_left S h₂,dvd_mul_right _ _⟩

set_option maxHeartbeats 2000000 in
lemma det_congr {M X Y A B : F[X]} (hx : M ∣ X-A) (hy : M ∣ Y-B) :
    M ∣ X*Y-1 ↔ M ∣ A*B-1 := by
  have h : M ∣ (X*Y-1)-(A*B-1) := by
    convert dvd_add (dvd_mul_of_dvd_left hx Y) (dvd_mul_of_dvd_right hy A) using 1
    ring
  constructor
  · intro h'
    simpa only [sub_sub_cancel] using dvd_sub h' h
  · intro h'
    simpa only [sub_add_cancel] using dvd_add h h'

set_option maxHeartbeats 2000000 in
lemma coord_det (hpr : IsCoprime P R)
    (h : Coord S P R w u x y) (h' : Coord S P R w' u' x' y') :
    P*R*S ∣ w*w'-1 ↔
    S ∣ u*u'-1 ∧ P*S ∣ (u+S*x)*(u'+S*x')-1 ∧ R*S ∣ (u+S*y)*(u'+S*y')-1 := by
  obtain ⟨hp,hr,hs⟩ := coord_mod h
  obtain ⟨hp',hr',hs'⟩ := coord_mod h'
  rw [←det_congr hs hs',←det_congr hp hp',←det_congr hr hr']
  constructor
  · intro hd
    exact ⟨(dvd_mul_left ..).trans hd,
      (mul_dvd_mul_right (dvd_mul_right P R) S).trans hd,
      (mul_dvd_mul_right (dvd_mul_left R P) S).trans hd⟩
  · rintro ⟨⟨t,ht⟩,h₁,h₂⟩
    rw [ht,mul_comm P S] at h₁
    rw [ht,mul_comm R S] at h₂
    obtain ⟨α,β,he⟩ := hpr
    obtain ⟨a,ha⟩ := h₁
    obtain ⟨b,hb⟩ := h₂
    rw [ht]
    exact ⟨α*b+β*a,by linear_combination α*P*hb+β*R*ha-S*t*he⟩

end FruitG1.LeftGain
end
end

-- LGGeomLocal
section
/-! The local pair count is a product of short averages on individual lifts. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {f n k r z s m H l b d : ℕ}
  {J L D B W P R S a u e v c E A : F[X]}
variable [Fintype F]

set_option maxHeartbeats 2000000 in
def short (P D w : F[X]) (d : ℕ) : ℝ :=
  (∑ x : V F d, if P ∣ w-D*x.val then (1:ℝ) else 0)/(Fintype.card F:ℝ)^d

set_option maxHeartbeats 2000000 in
def contrast (P R D x y : F[X]) (z d : ℕ) : ℝ :=
  short P D x d * short R D y d - short P D x z * short R D y z

set_option maxHeartbeats 2000000 in
theorem geom_box (S E A a a' D P β γ : F[X]) (i j : ℕ) :
    boxNu S E A a a' D P β γ i j =
      ∑ p ∈ lifts S E A P,
        short P D (a*p.1.val-β) i * short P D (a'*p.2.val-γ) j := by
  have h (x : V F i) (y : V F j) :
      (nu S E A a a' P (β+D*x.val) (γ+D*y.val) : ℝ) =
        ∑ p ∈ lifts S E A P,
          (if P ∣ a*p.1.val-β-D*x.val then (1:ℝ) else 0) *
          (if P ∣ a'*p.2.val-γ-D*y.val then (1:ℝ) else 0) := by
    have h1 (p q : Prop) [Decidable p] [Decidable q] :
        (if p then (1:ℝ) else 0)*(if q then (1:ℝ) else 0) = if p∧q then (1:ℝ) else 0 := by
      by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]
    simp only [sub_sub,h1,←sum_filter,sum_const,nsmul_eq_mul,mul_one,nu]
  unfold boxNu
  simp_rw [h]
  rw [pow_add]
  simp_rw [show ∀ x : V F i, (∑ y : V F j, ∑ p ∈ lifts S E A P,
      (if P ∣ a*p.1.val-β-D*x.val then (1:ℝ) else 0) *
      (if P ∣ a'*p.2.val-γ-D*y.val then (1:ℝ) else 0)) = ∑ p ∈ lifts S E A P,
        ∑ y : V F j, (if P ∣ a*p.1.val-β-D*x.val then (1:ℝ) else 0) *
        (if P ∣ a'*p.2.val-γ-D*y.val then (1:ℝ) else 0) from fun _ => sum_comm]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun p _ => ?_
  unfold short
  rw [div_mul_div_comm,sum_mul]
  simp only [mul_sum]

set_option maxHeartbeats 2000000 in
theorem geom_product (S E A a a' D P R β γ : F[X]) (i j : ℕ) :
    boxNu S E A a a' D P β γ i j * boxNu S E A a a' D R β γ i j =
    ∑ p ∈ lifts S E A P, ∑ r ∈ lifts S E A R,
      (short P D (a*p.1.val-β) i * short R D (a*r.1.val-β) i) *
      (short P D (a'*p.2.val-γ) j * short R D (a'*r.2.val-γ) j) := by
  rw [geom_box,geom_box,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  ring

set_option maxHeartbeats 2000000 in
theorem geom_corr (S E A a a' D P R β γ : F[X]) (z d : ℕ) :
    localCorr S E A a a' D P R β γ z d =
    ∑ p ∈ lifts S E A P, ∑ r ∈ lifts S E A R,
      contrast P R D (a*p.1.val-β) (a*r.1.val-β) z d *
      contrast P R D (a'*p.2.val-γ) (a'*r.2.val-γ) z d := by
  simp only [localCorr,geom_product,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
  unfold contrast
  ring

end FruitG1.LeftGain
end
end

-- LGGeomAxes
section
/-! Short multiplicative coordinates, with the unmarked axis integrated at full width. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {f n k r z s m H l b d : ℕ}
  {J L D B W P R S a u e v c E A : F[X]}
variable [Fintype F]

set_option maxHeartbeats 2000000 in
theorem short_value (hP : P ∈ M F z) (hpd : IsCoprime P D) (w : F[X])
    (hd : d ≤ z) :
    short P D w d = (if preimage P D w d then (1:ℝ) else 0)/(Fintype.card F:ℝ)^d := by
  unfold short
  congr 1
  by_cases hp : preimage P D w d
  · rw [ite_eq_left hp]
    obtain ⟨x,hx⟩ := hp
    rw [sum_eq_single_of_mem x (mem_univ _), ite_eq_left hx]
    intro y _ hxy
    refine ite_eq_right (fun hy => hxy ?_)
    have he : P ∣ D*(y.val-x.val) := by
      simpa only [sub_sub_sub_cancel_left, mul_sub] using dvd_sub hx hy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply small_dvd _ (hpd.dvd_of_dvd_mul_left he)
    rw [hP.2]
    exact LT_mono hd ((V F _).sub_mem y.property x.property)
  · rw [ite_eq_right hp]
    exact sum_eq_zero fun x _ => ite_eq_right fun h => hp ⟨x,h⟩

set_option maxHeartbeats 2000000 in
theorem short_full (hP : P ∈ M F z) (hpd : IsCoprime P D) (w : F[X]) :
    short P D w z = 1/(Fintype.card F:ℝ)^z := by
  rw [short_value hP hpd w le_rfl]
  suffices hp : preimage P D w z by rw [ite_eq_left hp]
  obtain ⟨α,β,he⟩ := hpd
  obtain ⟨x,hx,k,hk⟩ := rem_exists hP.1.ne_zero (β*w)
  rw [hP.2] at hx
  exact ⟨⟨_,hx⟩,α*w+D*k,by change w-D*x=_;linear_combination D*hk-w*he⟩

set_option maxHeartbeats 2000000 in
theorem short_pair (hP : P ∈ M F z) (hR : R ∈ M F z) (hpd : IsCoprime P D)
    (hrd : IsCoprime R D) (w w' : F[X]) (hh : H ≤ z) :
    (Fintype.card F:ℝ)^(2*z)*contrast P R D w w' z (z-H) =
    (if preimage P D w (z-H) ∧ preimage R D w' (z-H)
      then (Fintype.card F:ℝ)^(2*H) else 0)-1 := by
  let q := (Fintype.card F:ℝ)
  have hq : q ≠ 0 := by unfold q; positivity
  have he : q^(2*z) = q^(z-H) * q^(z-H) * q^(2*H) := by
    rw [←pow_add,←pow_add,show z-H+(z-H)+2*H=2*z by omega]
  have he' : q^(2*z) = q^z * q^z := by rw [←pow_add,two_mul]
  unfold contrast
  rw [short_full hP hpd,short_full hR hrd,short_value hP hpd w (Nat.sub_le ..),
    short_value hR hrd w' (Nat.sub_le ..),mul_sub]
  change q^(2*z)*_ - q^(2*z)*_ = _
  nth_rw 1 [he]
  nth_rw 1 [he']
  have hc : q^z*q^z*(1/q^z*(1/q^z))=1 := by field_simp
  rw [hc]
  congr 1
  by_cases h : preimage P D w (z-H) <;> by_cases h' : preimage R D w' (z-H) <;>
    simp only [h,h',and_true,and_false,ite_true,ite_false,zero_div,mul_zero,zero_mul]
  change q^(z-H) * q^(z-H) * q^(2*H) * (1 / q^(z-H) * (1 / q^(z-H)))=q^(2*H)
  field_simp

set_option maxHeartbeats 2000000 in
def tinyBoth (P R S D W : F[X]) (d r : ℕ) : Prop :=
  tiny (P*S*D) W (d+r+S.natDegree) ∧ tiny (R*S*D) W (d+r+S.natDegree)

set_option maxHeartbeats 2000000 in
theorem axis_sum (hP : P ∈ M F z) (hR : R ∈ M F z) (hD : D ∈ M F r)
    (hS : S ≠ 0) (hpc : IsCoprime P D) (hrc : IsCoprime R D)
    {G : F[X]} (hgd : IsCoprime G D) (hgp : P ∣ G) (hgr : R ∣ G)
    (hHz : H ≤ z) {x y : F[X]} (hE : Coord S P R E u x y)
    (B a : F[X]) :
    (∑ t : V F r, ((if tinyBoth P R S D (B-a*E+S*G*t.val) (z-H) r then
      (Fintype.card F:ℝ)^(2*H) else 0)-1)) =
    (Fintype.card F:ℝ)^(2*z)* ∑ t : V F r, contrast P R D
      (a*x-((B-a*u)/S+t.val)) (a*y-((B-a*u)/S+t.val)) z (z-H) := by
  obtain ⟨U,hU,hx,hy⟩ := hE
  rw [mul_sum]
  apply sum_transfer_d hD hgd ((B-a*u)/S-a*U)
  intro t t' ht
  rw [short_pair hP hR hpc hrc _ _ hHz]
  let Y := G*t.val-a*U
  have ht' : D ∣ (B-a*u)/S+Y+t'.val := by
    convert ht using 1
    unfold Y
    ring
  have hx' : P ∣ Y+a*x := by
    convert dvd_sub (dvd_mul_of_dvd_left hgp t.val) (dvd_mul_of_dvd_right hx a) using 1
    unfold Y
    ring
  have hy' : R ∣ Y+a*y := by
    convert dvd_sub (dvd_mul_of_dvd_left hgr t.val) (dvd_mul_of_dvd_right hy a) using 1
    unfold Y
    ring
  rw [show B-a*E+S*G*t.val=B-a*u+S*Y by rw [hU];unfold Y;ring,tinyBoth,
    preimage_axis hS hD hpc _ _ a x t' ht' hx',preimage_axis hS hD hrc _ _ a y t' ht' hy']
  split_ifs <;> rfl

end FruitG1.LeftGain
end
end

-- LGGeomSides
section
/-! The two translated axes have opposite leading signs. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {f n k r z s m H l b d : ℕ}
  {J L D B W P R S a u e v c E A : F[X]}
variable [Fintype F]

set_option maxHeartbeats 2000000 in
def pulseL (S u a b₁ D P R x y : F[X]) (z H r : ℕ) : ℝ :=
  ∑ t : V F r, contrast P R D
    (a*x-baseL S u a b₁ (z-H) r t.val) (a*y-baseL S u a b₁ (z-H) r t.val) z (z-H)

set_option maxHeartbeats 2000000 in
def pulseR (S v a b₂ D P R x y : F[X]) (z H r : ℕ) : ℝ :=
  ∑ t : V F r, contrast P R D
    (a*x-baseR S v a b₂ (z-H) r t.val) (a*y-baseR S v a b₂ (z-H) r t.val) z (z-H)

set_option maxHeartbeats 2000000 in
lemma both_left (hP : P ∈ M F z) (hR : R ∈ M F z) (hD : D ∈ M F r)
    (hS : S ≠ 0) (hpc : IsCoprime P D) (hrc : IsCoprime R D)
    (hHz : H ≤ z) (hH : H ≤ f+r)
    {x y : F[X]} (hE : Coord S P R E u x y)
    {Y : Fin f → F}
    (h : P*R*S*(a*PP f 1 Y)-(B-a*E)*X^f ∈ V F (z-H+r+S.natDegree+f)) :
    pulse P R D a H r Y = (Fintype.card F:ℝ)^(2*z)*pulseL S u a B D P R x y z H r := by
  let K := C S.leadingCoeff * X^(z-H+r+S.natDegree)
  have hb := axis_sum hP hR hD hS hpc hrc (hpc.mul_left hrc)
    (dvd_mul_right P R) (dvd_mul_left R P) hHz hE (B-K) a
  rw [show B-K-a*u=B-a*u-K by ring] at hb
  refine Eq.trans ?_ hb
  unfold pulse
  refine sum_congr rfl fun t _ => ?_
  have hh := both_marks hP hR hD hS hHz hH t.val h
  dsimp only at hh
  rw [hh,show B-a*E+P*R*S*t.val-C S.leadingCoeff * X^(z-H+r+S.natDegree) =
    B-K-a*E+S*(P*R)*t.val by unfold K;ring]
  unfold tinyBoth
  split_ifs <;> rfl

set_option maxHeartbeats 2000000 in
lemma both_right (hP : P ∈ M F z) (hR : R ∈ M F z) (hD : D ∈ M F r)
    (hS : S ≠ 0) (hpc : IsCoprime P D) (hrc : IsCoprime R D)
    (hHz : H ≤ z) (hH : H ≤ f+r)
    {x y : F[X]} (hA : Coord S P R A v x y)
    {Y : Fin f → F}
    (h : P*R*S*(a*PP f 1 Y)-(a*A-B)*X^f ∈ V F (z-H+r+S.natDegree+f)) :
    pulse P R D a H r Y = (Fintype.card F:ℝ)^(2*z)*pulseR S v a B D P R x y z H r := by
  let K := C S.leadingCoeff * X^(z-H+r+S.natDegree)
  have hb := axis_sum hP hR hD hS hpc hrc (hpc.mul_left hrc).neg_left
    (dvd_neg.mpr (dvd_mul_right P R)) (dvd_neg.mpr (dvd_mul_left R P)) hHz hA (B+K) a
  rw [show B+K-a*v=B-a*v+K by ring] at hb
  refine Eq.trans ?_ hb
  unfold pulse
  refine sum_congr rfl fun t _ => ?_
  have hh := both_marks hP hR hD hS hHz hH t.val h
  dsimp only at hh
  rw [hh,show a*A-B+P*R*S*t.val-C S.leadingCoeff * X^(z-H+r+S.natDegree) =
    -(B+K-a*A+S*(-(P*R))*t.val) by unfold K;ring,tiny_neg,tiny_neg]
  unfold tinyBoth
  split_ifs <;> rfl

set_option maxHeartbeats 2000000 in
lemma axis_marked (hP : P ∈ M F z) (hR : R ∈ M F z) (hD : D ∈ M F r)
    (hS : S ≠ 0) (hpc : IsCoprime P D) (hrc : IsCoprime R D)
    (hHz : H < z) (hrb : r < b) (hf : f+2*r+1=z+H+b)
    {Y Y' : Fin f → F} (h : Trunc (P*R*S) Y Y' E A e)
    {x y x' y' : F[X]} (hE : Coord S P R E u x y) (hA : Coord S P R A v x' y')
    (ha : a ∈ V F (b-r)) :
    pulse P R D a H r Y = (Fintype.card F:ℝ)^(2*z) *
      pulseL S u a (plusShift f (2*z+S.natDegree) e a) D P R x y z H r ∧
    pulse P R D a H r Y' = (Fintype.card F:ℝ)^(2*z) *
      pulseR S v a (minusShift f (2*z+S.natDegree) e a) D P R x' y' z H r := by
  have he : (P*R*S).natDegree=2*z+S.natDegree := by
    rw [natDegree_mul (mul_ne_zero hP.1.ne_zero hR.1.ne_zero) hS,hP.1.natDegree_mul hR.1,
      hP.2,hR.2,two_mul]
  have hw := sharp_pair (l:=z-H+r+S.natDegree) h ha (by omega)
  rw [he] at hw
  exact ⟨both_left hP hR hD hS hpc hrc hHz.le (by omega) hE hw.1,
    both_right hP hR hD hS hpc hrc hHz.le (by omega) hA hw.2⟩

end FruitG1.LeftGain
end
end
