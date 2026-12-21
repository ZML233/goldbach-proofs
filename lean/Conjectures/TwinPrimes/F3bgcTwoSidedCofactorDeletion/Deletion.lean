import Conjectures.TwinPrimes.F3bgcTwoSidedCofactorDeletion.Vaughan

/-
SPDX-License-Identifier: Apache-2.0
Cofactor deletion, with the coprimality condition at the shift retained.
-/
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Cofactor
open FlatThree

variable {n s k a b j u v H : ℕ} {P A B D E F G S J Q h Z : R} {l : ZMod 3}

def triples (n u v : ℕ) (l : ZMod 3) (h D E P : R) :=
  (M (n-v) ×ˢ primeSet (M u) ×ˢ M (n-u)).filter fun z =>
    z.2.1 ∈ primeSet (M u) ∧ D ∣ z.1 ∧ E ∣ z.2.2 ∧ IsCoprime (P*z.1) h ∧
      z.2.1*z.2.2 = C l*(P*z.1)+h

def φ (h : R) := ((V h.natDegree).filter fun F => IsCoprime F h).card

def allowance (n u v d e j : ℕ) := v+d-(n-u-e-j)

structure Instance (n s : ℕ) where
  u : ℕ
  v : ℕ
  l : ZMod 3
  h : R
  D : R
  E : R
  hs : Budget n s
  ulo : 100000*s ≤ u
  vlo : 100000*s ≤ v
  uhi : u+100000*s ≤ n
  vhi : v+100000*s ≤ n
  lh : l ≠ 0
  hn : h ≠ 0
  hd : h.natDegree ≤ n
  lc : 1-h.coeff n = l
  dm : D.Monic
  em : E.Monic
  dc : IsCoprime D E
  dh : IsCoprime (D*E) h
  size : D.natDegree+E.natDegree ≤ s
  space : ∀ j ≤ 500*s, Bands s u v (allowance n u v D.natDegree E.natDegree j)

theorem unit_cop (hl : l ≠ 0) (P : R) : IsCoprime (C l) P :=
  (isCoprime_one_left : IsCoprime (1:R) P).of_isCoprime_of_dvd_left
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hl)).dvd

theorem cop_norm (Q h : R) : IsCoprime (normalize h) Q ↔ IsCoprime Q h :=
  ⟨fun he => he.symm.of_isCoprime_of_dvd_right (dvd_normalize_iff.mpr (dvd_refl _)),
    fun he => he.symm.of_isCoprime_of_dvd_left (normalize_dvd_iff.mpr (dvd_refl _))⟩

theorem shift_mu (hh : h ≠ 0) (A : R) :
    (if IsCoprime A h then (1:ℂ) else 0) =
      ∑ B ∈ divs h, if B ∣ A then mob B else 0 := by
  have hdiv : divs (normalize h) = divs h := by
    ext B
    rw [div_mem (monic_normalize hh).ne_zero,div_mem hh,dvd_normalize_iff]
  simpa only [cop_norm,hdiv] using cop_sieve (monic_normalize hh) A

theorem phi_mul (hh : h ≠ 0) :
    (φ h:ℂ) = ∑ B ∈ divs h, mob B * (q ((h.natDegree:ℤ)-B.natDegree):ℂ) := by
  rw [φ,← sum_boole]
  simp_rw [shift_mu hh]
  rw [sum_comm]
  refine sum_congr rfl fun B hb => ?_
  obtain ⟨hm,hd⟩ := (div_mem hh).mp hb
  have he := natDegree_le_of_dvd hd hh
  have ho := card_res_long hm he 0
  simp only [map_zero,rz] at ho
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at ho
  rw [← sum_filter,sum_const,nsmul_eq_mul,ho,← Nat.cast_sub he,cqnat,mul_comm]

namespace Instance
variable (d : Instance n s)

def Ps := picks d.v d.h
def As (P : R) := picks d.u (d.h*(P*d.D))
def pairs (P : R) :=
  (d.As P ×ˢ M (n-d.u)).filter fun z =>
    d.E ∣ z.2 ∧ P*d.D ∣ z.1*z.2-d.h ∧ IsCoprime z.2 d.h

def pre (A S : R) := C d.l⁻¹ * (A*S-d.h)
def post (P F : R) := C d.l * (P*F)+d.h
def back (P A S : R) := d.pre A S / P

theorem ub : d.u ≤ n := by have := d.uhi;omega
theorem vb : d.v ≤ n := by have := d.vhi;omega
theorem up : 0 < d.u := by have := d.ulo;have := d.hs.big;omega
theorem vp : 0 < d.v := by have := d.vlo;have := d.hs.big;omega
include d in
theorem sn : s ≤ n := by have := d.uhi;omega

theorem mp (hp : P ∈ d.Ps) : P ∈ M d.v := (pick_mem.mp hp).1
theorem ip (hp : P ∈ d.Ps) : Irreducible P := (pick_mem.mp hp).2.1
theorem mh (hp : P ∈ d.Ps) : P.Monic := (mMem.mp (d.mp hp)).1
theorem dp (hp : P ∈ d.Ps) : P.natDegree = d.v := (mMem.mp (d.mp hp)).2

theorem pdh (hp : P ∈ d.Ps) : IsCoprime (P*d.D) d.h :=
  (pick_cop hp).mul_left d.dh.of_mul_left_left

theorem pde (hp : P ∈ d.Ps) : IsCoprime (P*d.D) d.E := by
  refine IsCoprime.mul_left ((d.ip hp).coprime_iff_not_dvd.mpr ?_) d.dc
  intro h
  have h₁ := natDegree_le_of_dvd h d.em.ne_zero
  have := d.dp hp
  have := d.hs.big
  have := d.size
  have := d.vlo
  omega

theorem pdm (hp : P ∈ d.Ps) : (P*d.D).Monic := (d.mh hp).mul d.dm
theorem pdd (hp : P ∈ d.Ps) : (P*d.D).natDegree = d.v + d.D.natDegree := by
  rw [(d.mh hp).natDegree_mul d.dm,d.dp hp]

theorem as_mem (ha : A ∈ d.As P) : A ∈ M d.u := (pick_mem.mp ha).1
theorem as_prime (ha : A ∈ d.As P) : A ∈ primeSet (M d.u) :=
  prime_mem.mpr ⟨d.as_mem ha,(pick_mem.mp ha).2.1⟩
theorem as_cop (ha : A ∈ d.As P) : IsCoprime A d.h ∧ IsCoprime A (P*d.D) :=
  cop_iff.mp (pick_cop ha)
theorem ae_cop (hp : P ∈ d.Ps) (ha : A ∈ d.As P) : IsCoprime (A*d.E) (P*d.D) :=
  (d.as_cop ha).2.mul_left (d.pde hp).symm

theorem joint (ha : A ∈ M d.u) (hs : S ∈ M (n-d.u)) : A*S ∈ M n := by
  have he := mMul ha hs
  rw [Nat.add_sub_of_le d.ub] at he
  exact he

theorem pre_mem (ha : A ∈ M d.u) (hs : S ∈ M (n-d.u)) : d.pre A S ∈ M n := by
  obtain ⟨hl,hh⟩ := mCoeff.mp (d.joint ha hs)
  refine mCoeff.mpr ⟨?_,fun i hi => ?_⟩
  · rw [pre,coeff_C_mul,coeff_sub,hl,d.lc,inv_mul_cancel₀ d.lh]
  rw [pre,coeff_C_mul,coeff_sub,hh i hi,coeff_eq_zero_of_natDegree_lt
    (d.hd.trans_lt hi),sub_zero,mul_zero]

theorem pre_eq (A S : R) : C d.l*d.pre A S = A*S-d.h := by
  rw [pre,← mul_assoc,← C_mul,mul_inv_cancel₀ d.lh,C_1,one_mul]

theorem post_eq : d.post P F = A*S ↔ P*F = d.pre A S := by
  rw [post,← eq_sub_iff_add_eq,← d.pre_eq,mul_right_inj' (C_ne_zero.mpr d.lh)]

theorem cop_pre (A S : R) : IsCoprime (d.pre A S) d.h ↔ IsCoprime (A*S) d.h := by
  have he : red d.h (C d.l*d.pre A S) = red d.h (A*S) := by
    rw [d.pre_eq,map_sub,rSelf,sub_zero]
  rw [← cop_congr he,copL_iff,and_iff_right (unit_cop d.lh _)]

theorem pre_dvd (ha : P*d.D ∣ A*S-d.h) : P*d.D ∣ d.pre A S :=
  dvd_mul_of_dvd_right ha _

theorem back_mul (hp : P ∈ d.Ps) (he : P*d.D ∣ A*S-d.h) :
    P*d.back P A S = d.pre A S :=
  EuclideanDomain.mul_div_cancel' (d.mh hp).ne_zero ((dvd_mul_right P d.D).trans (d.pre_dvd he))

theorem back_mem (hp : P ∈ d.Ps) (ha : A ∈ M d.u) (hs : S ∈ M (n-d.u))
    (he : P*d.D ∣ A*S-d.h) : d.back P A S ∈ M (n-d.v) :=
  mDiv (d.pre_mem ha hs) (d.mp hp) ((dvd_mul_right P d.D).trans (d.pre_dvd he))

theorem back_dvd (hp : P ∈ d.Ps) (he : P*d.D ∣ A*S-d.h) : d.D ∣ d.back P A S := by
  rw [← mul_dvd_mul_iff_left (d.mh hp).ne_zero,d.back_mul hp he]
  exact d.pre_dvd he

def original (P : R) := triples n d.u d.v d.l d.h d.D d.E P

theorem in_pair : (A,S) ∈ d.pairs P ↔
    A ∈ d.As P ∧ S ∈ M (n-d.u) ∧ d.E ∣ S ∧ P*d.D ∣ A*S-d.h ∧ IsCoprime S d.h := by
  simp only [pairs,mem_filter,mem_product,and_assoc]

theorem in_original : (F,A,S) ∈ d.original P ↔
    F ∈ M (n-d.v) ∧ A ∈ primeSet (M d.u) ∧ S ∈ M (n-d.u) ∧
      d.D ∣ F ∧ d.E ∣ S ∧ IsCoprime (P*F) d.h ∧ d.post P F = A*S := by
  simp only [original,triples,post,mem_filter,mem_product]
  exact ⟨fun h => ⟨h.1.1,h.2.1,h.1.2.2,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.symm⟩,
    fun h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.symm⟩⟩

theorem as_of (hp : P ∈ d.Ps) (ha : A ∈ primeSet (M d.u)) (he : P*d.D ∣ A*S-d.h)
    (hc : IsCoprime A d.h) : A ∈ d.As P := by
  obtain ⟨hm,hi⟩ := prime_mem.mp ha
  have hh : IsCoprime (A*S) (P*d.D) := (cop_congr (req.mpr he)).mpr (d.pdh hp).symm
  exact pick_mem.mpr ⟨hm,hi,hi.coprime_iff_not_dvd.mp (hc.mul_right hh.of_mul_left_left)⟩

theorem proj (hp : P ∈ d.Ps) (hz : (F,A,S) ∈ d.original P) : (A,S) ∈ d.pairs P := by
  obtain ⟨_,ha,hs,hd,he,hc,hh⟩ := d.in_original.mp hz
  have hmul := d.post_eq.mp hh
  rw [hmul,d.cop_pre] at hc
  have hdiv : P*d.D ∣ A*S-d.h := by
    rw [← d.pre_eq,← hmul]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left P hd) _
  exact d.in_pair.mpr ⟨d.as_of hp ha hdiv hc.of_mul_left_left,hs,he,hdiv,hc.of_mul_left_right⟩

theorem recover (hp : P ∈ d.Ps) (hz : (A,S) ∈ d.pairs P) :
    (d.back P A S,A,S) ∈ d.original P := by
  obtain ⟨ha,hs,he,hd,hc⟩ := d.in_pair.mp hz
  have hh := d.back_mul hp hd
  refine d.in_original.mpr ⟨d.back_mem hp (d.as_mem ha) hs hd,d.as_prime ha,hs,
    d.back_dvd hp hd,he,?_,d.post_eq.mpr hh⟩
  rw [hh,d.cop_pre]
  exact (d.as_cop ha).1.mul_left hc

theorem count_pairs (hp : P ∈ d.Ps) : (d.original P).card = (d.pairs P).card := by
  refine card_bij' (fun z _ => z.2) (fun z _ => (d.back P z.1 z.2,z)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨F,A,S⟩ hz
    exact d.proj hp hz
  · rintro ⟨A,S⟩ hz
    exact d.recover hp hz
  rintro ⟨F,A,S⟩ hz
  have hh := d.post_eq.mp (d.in_original.mp hz).2.2.2.2.2.2
  exact Prod.ext (show d.back P A S = F by rw [back,← hh,div_mul_cancel (d.mh hp)]) rfl

def atB (P B : R) :=
  (d.As P ×ˢ M (n-d.u)).filter fun z => d.E*B ∣ z.2 ∧ P*d.D ∣ z.1*z.2-d.h

theorem in_atB : (A,S) ∈ d.atB P B ↔ A ∈ d.As P ∧ S ∈ M (n-d.u) ∧
    d.E*B ∣ S ∧ P*d.D ∣ A*S-d.h := by
  simp only [atB,mem_filter,mem_product,and_assoc]

theorem ebe (hb : B ∈ divs d.h) : IsCoprime d.E B :=
  d.dh.of_mul_left_right.of_isCoprime_of_dvd_right ((div_mem d.hn).mp hb).2

theorem atB_mul (hb : B ∈ divs d.h) (S : R) : d.E*B ∣ S ↔ d.E ∣ S ∧ B ∣ S :=
  ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
    fun h => (d.ebe hb).mul_dvd h.1 h.2⟩

theorem pair_sieve (P A S : R) :
    (if d.E ∣ S ∧ P*d.D ∣ A*S-d.h ∧ IsCoprime S d.h then (1:ℂ) else 0) =
      ∑ B ∈ divs d.h, mob B * (if d.E*B ∣ S ∧ P*d.D ∣ A*S-d.h then 1 else 0) := by
  have he (B : R) (hb : B ∈ divs d.h) :
      mob B * (if d.E*B ∣ S ∧ P*d.D ∣ A*S-d.h then 1 else 0) =
      if d.E ∣ S ∧ P*d.D ∣ A*S-d.h then (if B ∣ S then mob B else 0) else 0 := by
    simp only [d.atB_mul hb S]
    split_ifs <;> simp <;> tauto
  rw [sum_congr rfl he,sum_ite_irrel,sum_const_zero,← shift_mu d.hn]
  by_cases h : d.E ∣ S ∧ P*d.D ∣ A*S-d.h
  · simp [h.1,h.2]
  simp only [← and_assoc,ite_eq_right h]
  split <;> tauto

theorem count_sieve (hp : P ∈ d.Ps) :
    ((d.original P).card:ℂ) = ∑ B ∈ divs d.h, mob B * ((d.atB P B).card:ℂ) := by
  rw [d.count_pairs hp,pairs,← sum_boole]
  simp only [atB,← sum_boole,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => d.pair_sieve P z.1 z.2

/- The exact contribution of one divisor before its Möbius factor. -/
def main (B : R) := (q (-(d.D.natDegree:ℤ)-d.E.natDegree-B.natDegree):ℂ)
def weighted (P B : R) := (q (d.v-(n:ℤ)):ℂ)*(d.u:ℂ)*((d.atB P B).card:ℂ)
def error (P B : R) := d.weighted P B - d.main B
def mass := (φ d.h:ℝ) / (q d.h.natDegree * q (d.D.natDegree+d.E.natDegree))
def scaled (P : R) := (d.u:ℝ)*(d.original P).card / q (n-d.v:ℕ)

theorem mass_eq :
    (d.mass:ℂ) = ∑ B ∈ divs d.h, mob B * d.main B := by
  rw [mass,div_eq_mul_inv,qm,qi,Complex.ofReal_mul,Complex.ofReal_natCast,phi_mul d.hn,sum_mul]
  refine sum_congr rfl fun B _ => ?_
  rw [mul_assoc,← Complex.ofReal_mul,qm,main]
  congr 3
  omega

theorem scaled_eq (hp : P ∈ d.Ps) :
    (d.scaled P:ℂ) = ∑ B ∈ divs d.h, mob B * d.weighted P B := by
  rw [scaled,div_eq_mul_inv,qi,Nat.cast_sub d.vb,neg_sub,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_natCast,d.count_sieve hp,mul_sum,sum_mul]
  refine sum_congr rfl fun B _ => ?_
  unfold weighted
  ring

theorem point_error (hp : P ∈ d.Ps) :
    |d.scaled P-d.mass| ≤ ∑ B ∈ divs d.h, ‖d.error P B‖ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,d.scaled_eq hp,d.mass_eq,
    ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun B _ => ?_)
  rw [← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (sfw_norm true _)

theorem cop_pb (hp : P ∈ d.Ps) (hb : B ∈ divs d.h) : IsCoprime (P*d.D) B :=
  (d.pdh hp).of_isCoprime_of_dvd_right ((div_mem d.hn).mp hb).2

theorem backB (hp : P ∈ d.Ps) (hb : B ∈ divs d.h) (hz : (A,S) ∈ d.atB P B) :
    d.back P A S ∈ M (n-d.v) ∧ B ∣ d.back P A S ∧ d.post P (d.back P A S) = A*S := by
  obtain ⟨ha,hs,he,hd⟩ := d.in_atB.mp hz
  have hh := d.back_mul hp hd
  refine ⟨d.back_mem hp (d.as_mem ha) hs hd,?_,d.post_eq.mpr hh⟩
  apply (d.cop_pb hp hb).of_mul_left_left.symm.dvd_of_dvd_mul_left
  rw [hh,pre]
  exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right ((d.atB_mul hb _).mp he).2 _)
    ((div_mem d.hn).mp hb).2) _

def fb (P : R) (z : R × R) := d.back P z.1 z.2

theorem fiber_card (hp : P ∈ d.Ps) (hb : B ∈ divs d.h) (F : R) :
    (((d.atB P B).filter fun z => d.fb P z = F).card:ℝ) ≤ q s := by
  let T := (d.atB P B).filter fun z => d.fb P z = F
  have he (z : R × R) (hz : z ∈ T) : d.post P F = z.1*z.2 := by
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    rw [← e]
    exact (d.backB hp hb hz).2.2
  have hx (z : R × R) (hz : z ∈ T) : z.1 ∈ M d.u ∧ z.2 ∈ M (n-d.u) := by
    have ht := d.in_atB.mp (mem_filter.mp hz).1
    exact ⟨d.as_mem ht.1,ht.2.1⟩
  rcases T.eq_empty_or_nonempty with h|⟨z,hz⟩
  · change (T.card:ℝ) ≤ _
    rw [h,card_empty,Nat.cast_zero]
    exact qn _
  have hF : d.post P F ∈ M n := by rw [he z hz];exact d.joint (hx _ hz).1 (hx _ hz).2
  obtain ⟨hm,hd⟩ := mMem.mp hF
  refine le_trans ?_ (d.hs.dv hm.ne_zero (by omega))
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro u hu
    exact (div_mem hm.ne_zero).mpr ⟨(mMem.mp (hx u hu).1).1,_,he u hu⟩
  intro u hu w hw e
  have hh := (he u hu).symm.trans (he w hw)
  rw [show w.1 = u.1 from e.symm] at hh
  exact Prod.ext e (mul_left_cancel₀ (mMem.mp (hx u hu).1).1.ne_zero hh)

theorem atB_card (hp : P ∈ d.Ps) (hb : B ∈ divs d.h) :
    ((d.atB P B).card:ℝ) ≤ q ((n:ℤ)-d.v-B.natDegree+s) := by
  obtain ⟨hm,hd⟩ := (div_mem d.hn).mp hb
  have hf (z : R × R) (hz : z ∈ d.atB P B) :
      d.fb P z ∈ (M (n-d.v)).filter (fun F => B ∣ F) :=
    mem_filter.mpr ⟨(d.backB hp hb hz).1,(d.backB hp hb hz).2.1⟩
  rcases (d.atB P B).eq_empty_or_nonempty with hh|⟨z,hz⟩
  · rw [hh,card_empty,Nat.cast_zero];exact qn _
  obtain ⟨ht,hb'⟩ := mem_filter.mp (hf z hz)
  obtain ⟨hmon,hdeg⟩ := mMem.mp ht
  have he := (natDegree_le_of_dvd hb' hmon.ne_zero).trans hdeg.le
  have hcard : (((M (n-d.v)).filter (fun F => B ∣ F)).card:ℝ) ≤ q (n-d.v-B.natDegree:ℕ) := by
    rw [full_count hm he,qnat]
    exact_mod_cast le_refl _
  refine (card_by hf hcard (fun F _ => d.fiber_card hp hb F)).trans (qle ?_)
  have := d.vb
  omega

theorem main_bound (B : R) : ‖d.main B‖ ≤ q (-(B.natDegree:ℤ)) := by
  rw [main,cq_norm]
  exact qle (by omega)

theorem weighted_bound (hp : P ∈ d.Ps) (hb : B ∈ divs d.h) :
    ‖d.weighted P B‖ ≤ q (2*(s:ℤ)-B.natDegree) := by
  rw [weighted,norm_mul,norm_mul,cq_norm,Complex.norm_natCast,Complex.norm_natCast]
  refine (qmul (qmul (le_refl _) (d.hs.num (d.ub.trans (by omega))) (qn _))
    (d.atB_card hp hb) (mul_nonneg (qn _) (by positivity))).trans (qle ?_)
  omega

theorem tail_error (hb : B ∈ divs d.h) (hk : 500*s < B.natDegree) :
    (∑ P ∈ d.Ps, ‖d.error P B‖) ≤ q ((d.v:ℤ)-450*s) := by
  refine sum_q' (picks_card _ _) (y := -450*(s:ℤ)) ?_ (by omega)
  intro P hp
  unfold error
  exact (norm_sub_le _ _).trans (qsum (d.weighted_bound hp hb)
    (d.main_bound B) (by omega) (by omega))

def sizeZ (B : R) := n-d.u-d.E.natDegree-B.natDegree
def width (B : R) := allowance n d.u d.v d.D.natDegree d.E.natDegree B.natDegree

theorem short_len (hk : B.natDegree ≤ 500*s) :
    d.u+d.E.natDegree+B.natDegree+d.sizeZ B = n := by
  have := d.uhi
  have := d.size
  unfold sizeZ
  omega

theorem width_eq (hp : P ∈ d.Ps) (B : R) :
    (P*d.D).natDegree-d.sizeZ B = d.width B := by
  rw [d.pdd hp]
  rfl

theorem hB_eq (hb : B ∈ divs d.h) : B*(d.h/B) = d.h :=
  EuclideanDomain.mul_div_cancel' ((div_mem d.hn).mp hb).1.ne_zero ((div_mem d.hn).mp hb).2

theorem hB_ne (hb : B ∈ divs d.h) : d.h/B ≠ 0 :=
  right_ne_zero_of_mul (by rw [d.hB_eq hb];exact d.hn)

theorem hB_deg (hb : B ∈ divs d.h) :
    B.natDegree+(d.h/B).natDegree = d.h.natDegree := by
  rw [← natDegree_mul ((div_mem d.hn).mp hb).1.ne_zero (d.hB_ne hb),d.hB_eq hb]

theorem eb_dvd (hp : P ∈ d.Ps) (hb : B ∈ divs d.h) (A Z : R) :
    P*d.D ∣ A*(d.E*B*Z)-d.h ↔ P*d.D ∣ A*d.E*Z-d.h/B := by
  have he : A*(d.E*B*Z)-d.h = B*(A*d.E*Z-d.h/B) := by
    linear_combination d.hB_eq hb
  rw [he]
  exact ⟨(d.cop_pb hp hb).dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

theorem atB_sum (hp : P ∈ d.Ps) (hb : B ∈ divs d.h) (hk : B.natDegree ≤ 500*s) :
    ((d.atB P B).card:ℂ) =
    ∑ A ∈ d.As P, ∑ Z ∈ M (d.sizeZ B),
      if P*d.D ∣ A*d.E*Z-d.h/B then (1:ℂ) else 0 := by
  rw [atB,← sum_boole,sum_product]
  refine sum_congr rfl fun A _ => ?_
  have hm := ((div_mem d.hn).mp hb).1
  have he : (d.E*B).natDegree ≤ n-d.u := by
    have := d.short_len hk
    rw [d.em.natDegree_mul hm]
    omega
  calc
    _ = ∑ S ∈ (M (n-d.u)).filter (fun S => d.E*B ∣ S),
        if P*d.D ∣ A*S-d.h then (1:ℂ) else 0 := by
      rw [sum_filter]
      exact sum_congr rfl fun S _ => by dsimp;split_ifs <;> tauto
    _ = _ := by
      rw [full_mult (d.em.mul hm) he,sum_image (fun _ _ _ _ =>
        mul_left_cancel₀ (d.em.mul hm).ne_zero),d.em.natDegree_mul hm,
        ← Nat.sub_sub,sizeZ]
      exact sum_congr rfl fun Z _ => if_congr (d.eb_dvd hp hb A Z) rfl rfl

end Instance

theorem cong_inverse (hc : IsCoprime A Q) (Z h : R) :
    Q ∣ A*Z-h ↔ red Q Z = red Q (h*iv Q A) := by
  rw [← req,map_mul,map_mul]
  constructor
  · intro he
    rw [← he,mul_right_comm,ir hc,one_mul]
  intro he
  rw [he,mul_left_comm,ir hc,mul_one]

def freqTail (H : ℕ) (Q h E A : R) :=
  ∑ t ∈ Nz H, ψ Q (h*t*iv Q (A*E)) * ω H t

theorem freqTail_zero (Q h E A : R) : freqTail 0 Q h E A = 0 := by
  have he : Nz 0 = ∅ := by ext; simp [nzMem,v0]
  rw [freqTail,he,sum_empty]

theorem zpow_q (k : ℤ) : (3:ℂ)^k = (q k:ℂ) := by
  unfold q
  rw [Complex.ofReal_zpow]
  norm_num

theorem detect (hm : Q.Monic) (hc : IsCoprime (A*E) Q)
    (hw : Q.natDegree-j = H) (h : R) :
    (∑ Z ∈ M j, if Q ∣ A*E*Z-h then (1:ℂ) else 0) =
      (q ((j:ℤ)-Q.natDegree):ℂ) * (1+freqTail H Q h E A) := by
  simp only [cong_inverse hc,poisson hm,hw,zpow_q]
  have hz := vZero H
  rw [← add_sum_erase _ _ hz,mul_zero,ψ_zero,freqTail]
  refine congrArg (_ * ·) (congrArg (1 + ·) (sum_congr rfl ?_))
  intro t ht
  obtain ⟨hn,hv⟩ := nzMem.mp ht
  have hh := vLt hv hn
  have hl := ψ_top hm hv (memX j) (by omega) (by omega)
  rw [sub_mul,ψ_sub,mul_comm (X^j : R),hl,mul_right_comm h]
  rw [ω,AddChar.map_neg_eq_conj]

namespace Instance
variable (d : Instance n s)

def tailSum (P B : R) :=
  (d.u:ℂ) * ∑ A ∈ d.As P, freqTail (d.width B) (P*d.D) (d.h/B) d.E A

theorem tailSum_zero (hw : d.width B = 0) (P : R) : d.tailSum P B = 0 := by
  simp [tailSum,hw,freqTail_zero]

theorem fourier (hp : P ∈ d.Ps) (hb : B ∈ divs d.h) (hk : B.natDegree ≤ 500*s) :
    ((d.atB P B).card:ℂ) = (q ((d.sizeZ B:ℤ)-(P*d.D).natDegree):ℂ) *
      (↑(d.As P).card + ∑ A ∈ d.As P, freqTail (d.width B) (P*d.D) (d.h/B) d.E A) := by
  rw [d.atB_sum hp hb hk,sum_congr rfl (fun A ha =>
    detect (d.pdm hp) (d.ae_cop hp ha) (d.width_eq hp B) (d.h/B)),← mul_sum,
    sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]

def makeRow (hb : B ∈ divs d.h) (hk : B.natDegree ≤ 500*s)
    (hw : 0 < d.width B) : Row n s where
  u := d.u
  v := d.v
  H := d.width B
  h := d.h/B
  D := d.D
  E := d.E
  Ps := d.Ps
  hs := d.hs
  hu := d.ub
  hv := d.vb
  hVs := by have := d.vlo;have := d.hs.big;omega
  hH := hw
  hHv := by
    have := d.hs.big
    have := d.uhi
    have := d.size
    have := d.vlo
    unfold width allowance
    omega
  hhh := d.hB_ne hb
  hd := by have := d.hB_deg hb;have := d.hd;omega
  hmax := by
    have := d.hB_deg hb
    have := d.hd
    have := d.short_len hk
    unfold sizeZ at *
    unfold width allowance at *
    omega
  hD := d.dm
  hE := d.em
  hDE := d.dc
  hsize := d.size
  hPs := by
    intro P hp
    refine ⟨d.mp hp,d.ip hp,?_⟩
    exact fun he => (pick_mem.mp hp).2.2 (he.trans
      (show d.h/B ∣ d.h from ⟨B,(d.hB_eq hb).symm.trans (mul_comm _ _)⟩))

theorem row_sums (hb : B ∈ divs d.h) (hk : B.natDegree ≤ 500*s)
    (hw : 0 < d.width B) (P : R) :
    d.tailSum P B = (d.u:ℂ)*∑ A ∈ d.As P, (d.makeRow hb hk hw).block P A := by
  rw [tailSum]
  refine congrArg (_ * ·) (sum_congr rfl fun A ha => ?_)
  rw [Row.block]
  exact (ite_eq_left (show IsCoprime A (P*(d.makeRow hb hk hw).D) from (d.as_cop ha).2)).symm

theorem over_tail (hb : B ∈ divs d.h) (hk : B.natDegree ≤ 500*s) :
    (∑ P ∈ d.Ps, ‖d.tailSum P B‖) ≤ q ((d.v:ℤ)+d.u-1800*s) := by
  rcases Nat.eq_zero_or_pos (d.width B) with hw|hw
  · simp only [d.tailSum_zero hw,norm_zero,sum_const_zero]
    exact qn _
  simp_rw [d.row_sums hb hk hw]
  exact (d.makeRow hb hk hw).over_primes (d.space _ hk) d.hn d.hd

def bias (P : R) := (d.u:ℂ)*((d.As P).card:ℂ)-(q d.u:ℂ)
def factor (B : R) := (q (-(d.u:ℤ)-d.D.natDegree-d.E.natDegree-B.natDegree):ℂ)

theorem factor_norm (B : R) : ‖d.factor B‖ ≤ q (-(d.u:ℤ)) := by
  rw [factor,cq_norm]
  exact qle (by omega)

theorem bias_bound (hp : P ∈ d.Ps) : ‖d.bias P‖ ≤ q ((d.u:ℤ)-1800*s) := by
  have h₁ := d.dp hp
  have h₂ := d.vb
  have h₃ := d.sn
  have h₄ := d.hd
  have h₅ := d.size
  have h₆ := d.ulo
  have hh : d.h*(P*d.D) ≠ 0 := mul_ne_zero d.hn (d.pdm hp).ne_zero
  have hk : (d.h*(P*d.D)).natDegree ≤ 100*n := by
    rw [natDegree_mul d.hn (d.pdm hp).ne_zero,d.pdd hp]
    omega
  have he := pnt d.hs d.ub d.up hh hk
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_natCast] at he
  exact he.trans (qle (by omega))

theorem factor_eq (hp : P ∈ d.Ps) (hk : B.natDegree ≤ 500*s) :
    (q (d.v-(n:ℤ)):ℂ)*(q ((d.sizeZ B:ℤ)-(P*d.D).natDegree):ℂ) = d.factor B := by
  rw [factor,← Complex.ofReal_mul,qm,d.pdd hp]
  have := d.short_len hk
  congr 2
  omega

theorem factor_main (B : R) : d.factor B*(q d.u:ℂ) = d.main B := by
  rw [factor,main,← Complex.ofReal_mul,qm]
  congr 2
  omega

theorem error_eq (hp : P ∈ d.Ps) (hb : B ∈ divs d.h) (hk : B.natDegree ≤ 500*s) :
    d.error P B = d.factor B * (d.bias P + d.tailSum P B) := by
  rw [error,weighted,d.fourier hp hb hk,← d.factor_main B,bias,tailSum,← d.factor_eq hp hk]
  ring

theorem short_error (hb : B ∈ divs d.h) (hk : B.natDegree ≤ 500*s) :
    (∑ P ∈ d.Ps, ‖d.error P B‖) ≤ q ((d.v:ℤ)-450*s) := by
  have ht (P : R) (hp : P ∈ d.Ps) : ‖d.error P B‖ ≤
      q (-(d.u:ℤ)) * (‖d.bias P‖+‖d.tailSum P B‖) := by
    rw [d.error_eq hp hb hk,norm_mul]
    exact mul_le_mul (d.factor_norm B) (norm_add_le _ _) (norm_nonneg _) (qn _)
  refine (sum_le_sum ht).trans ?_
  rw [← mul_sum,sum_add_distrib]
  have := d.hs.big
  have hu := sum_q (picks_card d.v d.h) (fun _ hp => d.bias_bound hp)
  refine (qmul (le_refl _) (qsum hu (d.over_tail hb hk)
    (z := (d.v:ℤ)+d.u-1700*s) (by omega) (by omega)) (qn _)).trans (qle ?_)
  omega

theorem sum_error (hb : B ∈ divs d.h) :
    (∑ P ∈ d.Ps, ‖d.error P B‖) ≤ q ((d.v:ℤ)-450*s) := by
  rcases le_or_gt B.natDegree (500*s) with h|h
  · exact d.short_error hb h
  exact d.tail_error hb h

theorem mean_error :
    ∑ P ∈ d.Ps, |d.scaled P-d.mass| ≤ q ((d.v:ℤ)-449*s) := by
  refine (sum_le_sum (fun _ hp => d.point_error hp)).trans ?_
  rw [sum_comm]
  exact sum_q' (d.hs.dv d.hn (d.hd.trans (by omega))) (fun B hB => d.sum_error hB) (by omega)

theorem estimate :
    ((d.v:ℝ)/q d.v)*(∑ P ∈ d.Ps, |d.scaled P-d.mass|) ≤ q (-(s:ℤ)) := by
  rw [div_eq_mul_inv,qi]
  have hb := d.hs.num (d.vb.trans (by omega))
  exact (qmul (qmul hb (le_refl _) (by positivity)) d.mean_error
    (mul_nonneg (by positivity) (qn _))).trans (qle (by omega))

end Instance

/- Real parameters and integer margins. -/
def top (n : ℕ) := Nat.floor ((n:ℝ)^((1:ℝ)/6))

def given (η : ℝ) (n u v : ℕ) :=
  (((8 * min u v + 7 * max u v : ℕ) : ℝ) ≤ (8 - η) * (n : ℝ) ∨
   (((2 * min u v + 5 * max u v : ℕ) : ℝ) ≤ (4 - η) * (n : ℝ) ∧
    ((min ((19 * min u v + 16 * max u v : ℤ) - 19 * (n : ℤ))
      ((11 * min u v + 4 * max u v : ℤ) - 8 * (n : ℤ)) : ℝ) ≤ -η * (n : ℝ))))

def interior (n s u v : ℕ) :=
  8*min u v+7*max u v+100000000*s ≤ 8*n ∨
  (2*min u v+5*max u v+100000000*s ≤ 4*n ∧
    (19*min u v+16*max u v+100000000*s ≤ 19*n ∨
     11*min u v+4*max u v+100000000*s ≤ 8*n))

variable {η : ℝ}

theorem translate (h : given η n u v) (he : 100000000*(s:ℝ) ≤ η*n) :
    interior n s u v := by
  rcases h with h|⟨h,h'⟩
  · left
    push_cast at h
    exact_mod_cast (show 8*(min u v:ℕ)+7*(max u v:ℕ)+100000000*(s:ℝ) ≤ 8*n by push_cast;linarith)
  right
  constructor
  · push_cast at h
    exact_mod_cast (show 2*(min u v:ℕ)+5*(max u v:ℕ)+100000000*(s:ℝ) ≤ 4*n by push_cast;linarith)
  rcases min_le_iff.mp h' with h'|h'
  · left
    push_cast at h'
    exact_mod_cast (show 19*(min u v:ℕ)+16*(max u v:ℕ)+100000000*(s:ℝ) ≤ 19*n by push_cast;linarith)
  right
  push_cast at h'
  exact_mod_cast (show 11*(min u v:ℕ)+4*(max u v:ℕ)+100000000*(s:ℝ) ≤ 8*n by push_cast;linarith)

theorem lower (hu : n/2-2*top n < u) (ht : top n ≤ s) : n ≤ 2*u+4*s := by omega

theorem inner_geometry (hn : 100000000*s ≤ n)
    (hu : n ≤ 2*u+4*s) (hv : n ≤ 2*v+4*s) (h : interior n s u v) :
    (100000*s ≤ u ∧ 100000*s ≤ v ∧ u+100000*s ≤ n ∧ v+100000*s ≤ n) := by
  unfold interior at h
  omega

theorem valid_bands {d e : ℕ} (hn : 100000000*s ≤ n)
    (hu : n ≤ 2*u+4*s) (hv : n ≤ 2*v+4*s) (h : interior n s u v)
    (hd : d+e ≤ s) (hj : j ≤ 500*s) : Bands s u v (allowance n u v d e j) := by
  have heq : min u v + max u v = u+v := min_add_max _ _
  unfold interior at h
  unfold allowance
  refine ⟨by omega,by omega,?_⟩
  omega

theorem top_le (hn : 0 < n) (hs : n ≤ s^2) : top n ≤ s := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ)/6 ≤ 1/2)
  rw [← Real.sqrt_eq_rpow] at h₁
  have h₂ : Real.sqrt n ≤ s := (Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hs⟩)
  exact Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (by positivity)).trans (h₁.trans h₂))

theorem parameters (hη : 0 < η) :
    ∃ (ρ : ℝ) (n₀ : ℕ), 0 < ρ ∧ ∀ n ≥ n₀, ∃ s : ℕ, Budget n s ∧
      100000000*s ≤ n ∧ top n ≤ s ∧ ρ*n ≤ s ∧ 100000000*(s:ℝ) ≤ η*n := by
  obtain ⟨W,hW⟩ := exists_nat_gt (max 100000000 (100000000/η))
  have h₁ : 100000000 ≤ W := by exact_mod_cast (le_max_left _ _).trans hW.le
  have h₂ := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hW.le)
  have hp : 0 < W := by omega
  obtain ⟨K,hK⟩ := budget_params W hp
  refine ⟨1/(W:ℝ)/2,(K+2*W)*W,by positivity,?_⟩
  intro n hn
  let s := n/W
  have hk : K+2*W ≤ s := (Nat.le_div_iff_mul_le hp).mpr hn
  have hl : W*s ≤ n := Nat.mul_div_le _ _
  have hr : n < W*(s+1) := Nat.lt_mul_div_succ n hp
  have hnp := lt_of_lt_of_le (Nat.mul_pos (by omega : 0 < K+2*W) hp) hn
  have ht : n ≤ s^2 := calc
    _ ≤ W*(s+s) := hr.le.trans (Nat.mul_le_mul_left _ (by omega))
    _ = (2*W)*s := by ring
    _ ≤ s^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨s,hK _ _ (by omega) hnp hr,(Nat.mul_le_mul_right s h₁).trans hl,
    top_le hnp ht,?_,?_⟩
  · linarith [rate_eps hp (by omega : 1 ≤ s) hr]
  refine (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg s)).trans ?_
  rw [mul_comm (W:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hη.le

theorem shift_info
    (hc : (l = 1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨
      (l = -1 ∧ h.natDegree ≤ n ∧ h.coeff n = 2)) :
    h ≠ 0 ∧ h.natDegree ≤ n ∧ 1-h.coeff n = l := by
  rcases hc with ⟨rfl,h,h'⟩|⟨rfl,h,h'⟩
  · exact ⟨h,h'.le,by rw [coeff_eq_zero_of_natDegree_lt h',sub_zero]⟩
  refine ⟨fun e => ?_,h,by rw [h'];ring⟩
  rw [e,coeff_zero] at h'
  exact (by decide : (0:ZMod 3) ≠ 2) h'

def rawCount (n u v : ℕ) (l : ZMod 3) (h D E P : R) : ℕ :=
  (@Finset.filter (R × R × R)
    (fun z => z.2.1 ∈ primeSet (M u) ∧ D ∣ z.1 ∧ E ∣ z.2.2 ∧ IsCoprime (P*z.1) h ∧
      z.2.1*z.2.2 = C l*(P*z.1)+h)
    (Classical.decPred _) (M (n-v) ×ˢ (primeSet (M u) ×ˢ M (n-u)))).card

def rawPhi (h : R) : ℝ :=
  ((@Finset.filter R (fun x => IsCoprime x h) (Classical.decPred _) (V h.natDegree)).card:ℝ)

def rawPs (v : ℕ) (h : R) :=
  @Finset.filter R (fun P => ¬ P ∣ h) (Classical.decPred _) (primeSet (M v))

def average (n u v : ℕ) (l : ZMod 3) (h D E : R) : ℝ :=
  ((v:ℝ)/(3:ℝ)^v) * ∑ P ∈ rawPs v h, |((u:ℝ)*(rawCount n u v l h D E P:ℝ))/(3:ℝ)^(n-v) -
    rawPhi h / ((3:ℝ)^h.natDegree * (3:ℝ)^(D.natDegree+E.natDegree))|

theorem raw_count_eq (n u v : ℕ) (l : ZMod 3) (h D E P : R) :
    rawCount n u v l h D E P = (triples n u v l h D E P).card := by
  unfold rawCount triples
  congr 2

theorem raw_phi_eq (h : R) : rawPhi h = (φ h:ℝ) := by
  unfold rawPhi φ
  congr 3

theorem raw_ps_eq (v : ℕ) (h : R) : rawPs v h = picks v h := by
  unfold rawPs picks
  congr 1

theorem as_average (d : Instance n s) :
    average n d.u d.v d.l d.h d.D d.E =
      ((d.v:ℝ)/q d.v)*(∑ P ∈ d.Ps, |d.scaled P-d.mass|) := by
  have he : (d.D.natDegree:ℤ)+d.E.natDegree = ((d.D.natDegree+d.E.natDegree:ℕ):ℤ) :=
    (Nat.cast_add _ _).symm
  simp only [average,raw_count_eq,raw_ps_eq,raw_phi_eq,Instance.scaled,Instance.Ps,
    Instance.original,Instance.mass,he,qnat]

theorem power_rate {ρ : ℝ} (hr : ρ*n ≤ s) : q (-(s:ℤ)) ≤ 1*(3:ℝ)^(-ρ*(n:ℝ)) := by
  rw [one_mul,neg_mul,← qi,qnat,← Real.rpow_natCast,
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hr)

theorem deletion {ρ : ℝ} (hs : Budget n s) (hn : 100000000*s ≤ n) (ht : top n ≤ s)
    (hρ : ρ*n ≤ s) (hη : 100000000*(s:ℝ) ≤ η*n)
    (hl : l ≠ 0) (hc : (l = 1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨
      (l = -1 ∧ h.natDegree ≤ n ∧ h.coeff n = 2))
    (hu : n/2-2*top n < u) (hv : n/2-2*top n < v) (hh : given η n u v)
    (hd : D.Monic) (he : E.Monic) (hde : ((D.natDegree+E.natDegree:ℕ):ℝ) ≤ ρ*n)
    (hc' : IsCoprime D E) (hg : IsCoprime (D*E) h) :
    average n u v l h D E ≤ 1*(3:ℝ)^(-ρ*(n:ℝ)) := by
  have hu' := lower hu ht
  have hv' := lower hv ht
  have hi := translate hh hη
  obtain ⟨h₁,h₂,h₃,h₄⟩ := inner_geometry hn hu' hv' hi
  obtain ⟨hf,hfd,hfl⟩ := shift_info hc
  have hsize : D.natDegree+E.natDegree ≤ s := by exact_mod_cast hde.trans hρ
  let d : Instance n s := ⟨u,v,l,h,D,E,hs,h₁,h₂,h₃,h₄,hl,hf,hfd,hfl,hd,he,hc',hg,hsize,
    fun _ hj => valid_bands hn hu' hv' hi hsize hj⟩
  exact (as_average d).le.trans (d.estimate.trans (power_rate hρ))

end Cofactor
