import Mathlib

/- Trace37 -/
section
namespace Mazur8

def residueTrace (p : ℕ) [NeZero p] (a b : ℤ) : ZMod p :=
  ∑ x : ZMod p, (x^3 + 3*(b : ZMod p)*x - 2*(a : ZMod p))^((p-1)/2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem base37 :
    (∑ x : ZMod 37, (x^3 + 3*14*x + 2*14)^18) = 8 := by
  decide +kernel

local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem twist37 (d : ZMod 37) (hd : d ≠ 0) :
    (∑ x : ZMod 37, (x^3 + 3*(14*d^2)*x - 2*(-(14*d^3)))^18)^2 = 64 := by
  have hchange : (∑ x : ZMod 37, (x^3 + 3*(14*d^2)*x - 2*(-(14*d^3)))^18) =
      (d^3)^18 * ∑ x : ZMod 37, (x^3 + 3*14*x + 2*14)^18 := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ d hd)
      (fun x => (x^3 + 3*(14*d^2)*x - 2*(-(14*d^3)))^18),Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    change ((d*x)^3 + 3*(14*d^2)*(d*x) - 2*(-(14*d^3)))^18 = _
    rw [← mul_pow]
    congr 1
    ring
  have he : ((d^3)^18)^2 = 1 := by
    rw [← pow_mul,← pow_mul,show 3*18*2 = (37-1)*3 by decide, pow_mul,
      ZMod.pow_card_sub_one_eq_one hd, one_pow]
  rw [hchange,base37,mul_pow,he,one_mul]
  decide

theorem trace37 {a b c : ℤ} (he : a^2 + b^3 = c^37) (hc : ¬ (37 : ℤ) ∣ c)
    (hj : (1728 : ZMod 37)*(b : ZMod 37)^3 = 7*(c : ZMod 37)^37) :
    (residueTrace 37 a b)^2 = 64 := by
  have hc' : (c : ZMod 37) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd c 37).mp hc
  have hb : (b : ZMod 37) ≠ 0 := by
    intro hb
    apply mul_ne_zero (by decide : (7 : ZMod 37) ≠ 0) (pow_ne_zero 37 hc')
    rw [← hj,hb]
    simp
  have he' : (a : ZMod 37)^2 + (b : ZMod 37)^3 = (c : ZMod 37)^37 := by
    simpa only [map_add,map_pow,Int.coe_castRingHom] using congrArg (Int.castRingHom (ZMod 37)) he
  have hr : (b : ZMod 37)^3 = 14*(a : ZMod 37)^2 := by
    rw [show (1728 : ZMod 37) = 19+7 by decide,← he'] at hj
    have ht : (19 : ZMod 37)*(b : ZMod 37)^3 = 7*(a : ZMod 37)^2 := by
      linear_combination hj
    calc
      _ = 2*(19*(b : ZMod 37)^3) := by
        rw [← mul_assoc,show (2 : ZMod 37)*19 = 1 by decide,one_mul]
      _ = _ := by rw [ht]; ring
  have ha : (a : ZMod 37) ≠ 0 := by
    intro ha
    apply pow_ne_zero 3 hb
    rw [hr,ha]
    simp
  let d : ZMod 37 := -(a : ZMod 37) / (b : ZMod 37)
  have hd : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hb
  have hdb : (b : ZMod 37) = 14*d^2 := by
    unfold d
    rw [div_pow,neg_sq,← mul_div_assoc,eq_div_iff (pow_ne_zero _ hb)]
    rw [← hr]
    ring
  have hda : (a : ZMod 37) = -(14*d^3) := by
    rw [pow_succ,← mul_assoc,← hdb]
    unfold d
    rw [mul_div_cancel₀ _ hb,neg_neg]
  unfold residueTrace
  rw [hda,hdb]
  exact twist37 d hd

end Mazur8
end

/- TraceCount -/
section
namespace Mazur8
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section

def residueFrey (p : ℕ) (a b : ℤ) : WeierstrassCurve (ZMod p) :=
  ⟨0,0,0,3*(b : ZMod p),-2*(a : ZMod p)⟩

def pointCount (p : ℕ) (a b : ℤ) : ℕ :=
  Nat.card (residueFrey p a b).toAffine.Point

variable {p : ℕ} [hp : Fact p.Prime] {a b c : ℤ}

theorem residue_elliptic (hp3 : 3 < p) (he : a^2+b^3=c^p) (hc : ¬ (p : ℤ) ∣ c) :
    (residueFrey p a b).IsElliptic := by
  have e : (a : ZMod p)^2 + (b : ZMod p)^3 = (c : ZMod p)^p := by
    simpa only [map_add,map_pow,Int.coe_castRingHom] using congrArg (Int.castRingHom (ZMod p)) he
  have hd : (residueFrey p a b).Δ = -1728*(c : ZMod p)^p := by
    simp only [residueFrey,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    rw [← e]
    ring
  have hn : ¬ p ∣ 1728 := by
    rw [show (1728 : ℕ) = 2^6*3^3 by decide]
    intro hx
    rcases hp.out.dvd_mul.mp hx with hx | hx
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.out.dvd_of_dvd_pow hx)
      omega
    have := Nat.le_of_dvd (by decide : 0 < 3) (hp.out.dvd_of_dvd_pow hx)
    omega
  have h1728 : (1728 : ZMod p) ≠ 0 := by
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 1728 p).mp hn)
  rw [isElliptic_iff,hd,isUnit_iff_ne_zero]
  exact mul_ne_zero (neg_ne_zero.mpr h1728)
    (pow_ne_zero _ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc))

theorem count_sqrts (hp3 : 3 < p) (z : ZMod p) :
    (Fintype.card {y : ZMod p // y^2 = z} : ZMod p) = z^((p-1)/2) + 1 := by
  have hr : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hodd := hp.out.odd_of_ne_two (by omega)
  have hn : p/2 = (p-1)/2 := by obtain ⟨k,hk⟩ := hodd; omega
  have hs := quadraticChar_card_sqrts hr z
  rw [Set.toFinset_card] at hs
  have h := congrArg (Int.castRingHom (ZMod p)) hs
  rw [map_add,map_one,map_natCast,Int.coe_castRingHom] at h
  dsimp only at h
  rw [quadraticChar_eq_pow_of_char_ne_two' hr,ZMod.card,hn] at h
  exact h

theorem residue_count_of_elliptic (hp3 : 3 < p) (hE : (residueFrey p a b).IsElliptic) :
    (pointCount p a b : ZMod p) = residueTrace p a b + 1 := by
  let := hE
  let f (x : ZMod p) := x^3 + 3*(b : ZMod p)*x - 2*(a : ZMod p)
  have heq (z : ZMod p × ZMod p) :
      (residueFrey p a b).toAffine.Equation z.1 z.2 ↔ z.2^2 = f z.1 := by
    rw [equation_iff]
    simp [residueFrey,f,sub_eq_add_neg]
  let e : (residueFrey p a b).toAffine.Point ≃
      Option (Σ x : ZMod p, {y : ZMod p // y^2 = f x}) :=
    (residueFrey p a b).toAffine.pointEquiv.trans
      ((Equiv.subtypeEquivProp (funext fun z => propext (heq z))).trans
        (Equiv.subtypeProdEquivSigmaSubtype (fun x y => y^2 = f x))).optionCongr
  rw [pointCount,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,
    Fintype.card_sigma,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  simp_rw [count_sqrts hp3]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_one,
    ZMod.natCast_self,add_zero]
  rfl

theorem residue_count_trace (hp3 : 3 < p) (he : a^2+b^3=c^p) (hc : ¬ (p : ℤ) ∣ c) :
    (pointCount p a b : ZMod p) = residueTrace p a b + 1 :=
  residue_count_of_elliptic hp3 (residue_elliptic hp3 he hc)

theorem trace_sq_iff_count (hp3 : 3 < p) (he : a^2+b^3=c^p) (hc : ¬ (p : ℤ) ∣ c) :
    (residueTrace p a b)^2 = 1 ↔
      (pointCount p a b : ZMod p) = 0 ∨ (pointCount p a b : ZMod p) = 2 := by
  rw [residue_count_trace hp3 he hc,sq_eq_one_iff]
  constructor
  · rintro (h|h)
    · right
      rw [h,one_add_one_eq_two]
    left
    rw [h,neg_add_cancel]
  rintro (h|h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  left
  linear_combination h
theorem residue_twist_elliptic (hE : (residueFrey p a b).IsElliptic)
    {d : ℤ} (hd : (d : ZMod p) ≠ 0) :
    (residueFrey p (a*d^3) (b*d^2)).IsElliptic := by
  have hΔ : (residueFrey p (a*d^3) (b*d^2)).Δ = (residueFrey p a b).Δ * (d : ZMod p)^6 := by
    simp only [residueFrey,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈,Int.cast_mul,Int.cast_pow]
    ring
  rw [isElliptic_iff,hΔ]
  exact ((isElliptic_iff _).mp hE).mul ((isUnit_iff_ne_zero.mpr hd).pow _)

theorem residue_twist_trace (a b : ℤ) {d : ℤ} (hd : (d : ZMod p) ≠ 0)
    (hn : (d : ZMod p)^((p-1)/2) = -1) :
    residueTrace p (a*d^3) (b*d^2) = -residueTrace p a b := by
  unfold residueTrace
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (d : ZMod p) hd)
    (fun x => (x^3 + 3*((b*d^2 : ℤ) : ZMod p)*x - 2*((a*d^3 : ℤ) : ZMod p))^((p-1)/2)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : ((d : ZMod p)*x)^3 + 3*((b*d^2 : ℤ) : ZMod p)*(d*x) -
      2*((a*d^3 : ℤ) : ZMod p) = (d : ZMod p)^3 *
        (x^3 + 3*(b : ZMod p)*x - 2*(a : ZMod p)) := by
    push_cast
    ring
  change (((d : ZMod p)*x)^3 + 3*((b*d^2 : ℤ) : ZMod p)*(d*x) -
    2*((a*d^3 : ℤ) : ZMod p))^((p-1)/2) = _
  rw [hx,mul_pow,← pow_mul,pow_mul' (d : ZMod p),hn]
  ring

theorem trace_sq_iff_twist (hp3 : 3 < p) (he : a^2+b^3=c^p) (hc : ¬ (p : ℤ) ∣ c)
    {d : ℤ} (hd : (d : ZMod p) ≠ 0) (hn : (d : ZMod p)^((p-1)/2) = -1) :
    (residueTrace p a b)^2 = 1 ↔
      p ∣ pointCount p a b ∨ p ∣ pointCount p (a*d^3) (b*d^2) := by
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff,
    residue_count_trace hp3 he hc,
    residue_count_of_elliptic hp3 (residue_twist_elliptic (residue_elliptic hp3 he hc) hd),
    residue_twist_trace _ _ hd hn,sq_eq_one_iff]
  constructor
  · rintro (h|h)
    · exact Or.inr (by rw [h,neg_add_cancel])
    exact Or.inl (by rw [h,neg_add_cancel])
  rintro (h|h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  exact Or.inl (by linear_combination -h)

theorem trace37_iff_twist {a b c : ℤ} (he : a^2+b^3=c^37) (hc : ¬ (37 : ℤ) ∣ c) :
    (residueTrace 37 a b)^2 = 1 ↔
      37 ∣ pointCount 37 a b ∨ 37 ∣ pointCount 37 (a*8) (b*4) := by
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  simpa only [show (2 : ℤ)^3 = 8 by decide,show (2 : ℤ)^2 = 4 by decide] using
    trace_sq_iff_twist (p := 37) (by decide) he hc (d := 2) (by decide) (by decide)

def ResidueTorsion (p : ℕ) [Fact p.Prime] (a b : ℤ) : Prop :=
  ∃ P : (residueFrey p a b).toAffine.Point, P ≠ 0 ∧ p • P = 0

theorem point_count_iff_torsion (p : ℕ) [hp : Fact p.Prime] (a b : ℤ) :
    p ∣ pointCount p a b ↔ ResidueTorsion p a b := by
  constructor
  · intro h
    have : Finite (residueFrey p a b).toAffine.Point :=
      Finite.of_equiv (Option {xy : ZMod p × ZMod p //
        (residueFrey p a b).toAffine.Nonsingular xy.1 xy.2})
        (residueFrey p a b).toAffine.nonsingularPointEquiv.symm
    let := Fintype.ofFinite (residueFrey p a b).toAffine.Point
    rw [pointCount,Nat.card_eq_fintype_card] at h
    obtain ⟨P,hP⟩ := exists_prime_addOrderOf_dvd_card p h
    have hm := addOrderOf_nsmul_eq_zero P
    rw [hP] at hm
    refine ⟨P,?_,hm⟩
    intro hz
    rw [hz,addOrderOf_zero] at hP
    exact hp.out.ne_one hP.symm
  rintro ⟨P,hP,he⟩
  have hd := addOrderOf_dvd_natCard P
  rw [addOrderOf_eq_prime he hP] at hd
  exact hd

theorem trace_sq_iff_torsion (hp3 : 3 < p) (he : a^2+b^3=c^p) (hc : ¬ (p : ℤ) ∣ c)
    {d : ℤ} (hd : (d : ZMod p) ≠ 0) (hn : (d : ZMod p)^((p-1)/2) = -1) :
    (residueTrace p a b)^2 = 1 ↔
      ResidueTorsion p a b ∨ ResidueTorsion p (a*d^3) (b*d^2) := by
  rw [trace_sq_iff_twist hp3 he hc hd hn,point_count_iff_torsion,point_count_iff_torsion]

local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

theorem trace37_iff_torsion {a b c : ℤ} (he : a^2+b^3=c^37) (hc : ¬ (37 : ℤ) ∣ c) :
    (residueTrace 37 a b)^2 = 1 ↔
      ResidueTorsion 37 a b ∨ ResidueTorsion 37 (a*8) (b*4) := by
  rw [trace37_iff_twist he hc,point_count_iff_torsion,point_count_iff_torsion]

theorem no_torsion_at_seven {a b c : ℤ} (he : a^2+b^3=c^37) (hc : ¬ (37 : ℤ) ∣ c)
    (hj : (1728 : ZMod 37)*(b : ZMod 37)^3 = 7*(c : ZMod 37)^37) :
    ¬ (ResidueTorsion 37 a b ∨ ResidueTorsion 37 (a*8) (b*4)) := by
  rw [← trace37_iff_torsion he hc,trace37 he hc hj]
  decide

end
end Mazur8
end

/- TraceHasse -/
section
namespace Mazur8
open Polynomial
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem sum_polynomial_low (P : Polynomial (ZMod p)) (hP : P.natDegree < 2*(p-1)) :
    ∑ x : ZMod p, P.eval x = -P.coeff (p-1) := by
  have hp1 := hp.out.one_lt
  have htop : ∑ x : ZMod p, x^(p-1) = -1 := by
    have hx (x : ZMod p) : x^(p-1) = 1 - if x = 0 then 1 else 0 := by
      by_cases h : x = 0
      · rw [h,zero_pow (by omega : p-1 ≠ 0),ite_eq_left rfl,sub_self]
      rw [ZMod.pow_card_sub_one_eq_one h,ite_eq_right h,sub_zero]
    simp_rw [hx]
    simp [Finset.sum_sub_distrib,ZMod.card]
  have he (n : ℕ) (hn : n < 2*(p-1)) (hne : n ≠ p-1) : ∑ x : ZMod p, x^n = 0 := by
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; exact hlt)
    have hx (x : ZMod p) : x^n = x^(n-(p-1)) := by
      by_cases h : x = 0
      · rw [h,zero_pow (by omega : n ≠ 0),zero_pow (by omega : n-(p-1) ≠ 0)]
      nth_rw 1 [show n = p-1+(n-(p-1)) by omega]
      rw [pow_add,ZMod.pow_card_sub_one_eq_one h,one_mul]
    simp_rw [hx]
    exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)
  simp_rw [eval_eq_sum_range' hP]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem (p-1) (Finset.mem_range.mpr (by omega))
    (fun n hn hne => by rw [he n (Finset.mem_range.mp hn) hne,mul_zero]),htop,mul_neg_one]

def freyCubic (p : ℕ) (a b : ℤ) : Polynomial (ZMod p) :=
  X^3 + C (3*(b : ZMod p))*X - C (2*(a : ZMod p))

def residueHasse (p : ℕ) (a b : ℤ) : ZMod p :=
  (freyCubic p a b ^ ((p-1)/2)).coeff (p-1)

theorem trace_eq_neg_hasse (p : ℕ) [hp : Fact p.Prime] (a b : ℤ) :
    residueTrace p a b = -residueHasse p a b := by
  have hd : (freyCubic p a b).natDegree ≤ 3 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
    exact (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  have hdeg : (freyCubic p a b ^ ((p-1)/2)).natDegree < 2*(p-1) := by
    rw [natDegree_pow]
    apply (Nat.mul_le_mul_left _ hd).trans_lt
    have hp1 := hp.out.one_lt
    omega
  unfold residueHasse
  rw [← sum_polynomial_low _ hdeg]
  simp [residueTrace,freyCubic]

theorem count_eq_one_sub_hasse {a b c : ℤ} (hp3 : 3 < p) (he : a^2+b^3=c^p)
    (hc : ¬ (p : ℤ) ∣ c) : (pointCount p a b : ZMod p) = 1 - residueHasse p a b := by
  rw [residue_count_trace hp3 he hc,trace_eq_neg_hasse,sub_eq_add_neg,add_comm]

theorem hasse37 {a b c : ℤ} (he : a^2+b^3=c^37) (hc : ¬ (37 : ℤ) ∣ c)
    (hj : (1728 : ZMod 37)*(b : ZMod 37)^3 = 7*(c : ZMod 37)^37) :
    (residueHasse 37 a b)^2 = 64 := by
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  have ht := trace37 he hc hj
  rwa [trace_eq_neg_hasse,neg_sq] at ht

end
end Mazur8
end

/- TraceFrob -/
section
namespace Mazur8
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]
  {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]

private theorem power_sum {L : Type*} [Field L] [Fintype L] {n : ℕ}
    (hn : n < 2*(Fintype.card L-1)) :
    ∑ x : L, x^n = if n = Fintype.card L-1 then -1 else 0 := by
  classical
  have hq := Fintype.one_lt_card (α := L)
  rcases lt_trichotomy n (Fintype.card L-1) with h|h|h
  · rw [ite_eq_right h.ne,FiniteField.sum_pow_lt_card_sub_one L n h]
  · subst n
    have hx (x : L) : x^(Fintype.card L-1) = 1 - if x = 0 then 1 else 0 := by
      by_cases hz : x = 0
      · rw [hz,zero_pow (by omega : Fintype.card L-1 ≠ 0),ite_eq_left rfl,sub_self]
      rw [FiniteField.pow_card_sub_one_eq_one x hz,ite_eq_right hz,sub_zero]
    simp_rw [hx]
    simp [Finset.sum_sub_distrib]
  have hx (x : L) : x^n = x^(n-(Fintype.card L-1)) := by
    by_cases hz : x = 0
    · rw [hz,zero_pow (by omega : n ≠ 0),zero_pow (by omega : n-(Fintype.card L-1) ≠ 0)]
    nth_rw 1 [show n = Fintype.card L-1+(n-(Fintype.card L-1)) by omega]
    rw [pow_add,FiniteField.pow_card_sub_one_eq_one x hz,one_mul]
  simp_rw [hx]
  rw [ite_eq_right h.ne',FiniteField.sum_pow_lt_card_sub_one _ _ (by omega)]

private theorem pair_bounds {i j : ℕ} (hi : i < 2*(p-1)) (hj : j < 2*(p-1)) :
    i+j*p < 2*(p^2-1) ∧ (i+j*p = p^2-1 ↔ i = p-1 ∧ j = p-1) := by
  have hp1 := hp.out.one_lt
  have h1 : p-1+1 = p := by omega
  have h2 : p^2-1+1 = p^2 := Nat.sub_add_cancel (by nlinarith)
  constructor
  · nlinarith [Nat.mul_le_mul_right p hj.le, congrArg (· * p) h1]
  constructor
  · intro h
    have hj' : j = p-1 := by
      rcases lt_trichotomy j (p-1) with hl|he|hg
      · nlinarith [Nat.mul_le_mul_right p (show j+2 ≤ p by omega)]
      · exact he
      · nlinarith [Nat.mul_le_mul_right p (show p ≤ j by omega)]
    exact ⟨by nlinarith [congrArg (· * p) hj',congrArg (· * p) h1],hj'⟩
  rintro ⟨rfl,rfl⟩
  nlinarith [congrArg (· * p) h1]

theorem sum_frob (hc : Fintype.card K = p^2) (P : Polynomial (ZMod p))
    (hd : P.natDegree < 2*(p-1)) :
    (∑ x : K, P.eval₂ (algebraMap (ZMod p) K) x *
      P.eval₂ (algebraMap (ZMod p) K) (x^p)) =
      -((algebraMap (ZMod p) K) (P.coeff (p-1)))^2 := by
  let f := algebraMap (ZMod p) K
  let S := Finset.range (2*(p-1))
  have hm : p-1 ∈ S := Finset.mem_range.mpr (by have := hp.out.one_lt; omega)
  have he (x : K) : P.eval₂ f x * P.eval₂ f (x^p) =
      ∑ i ∈ S, ∑ j ∈ S, (f (P.coeff i) * f (P.coeff j)) * x^(i+j*p) := by
    rw [eval₂_eq_sum_range' f hd,eval₂_eq_sum_range' f hd,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add,pow_mul']
    ring
  change (∑ x : K, P.eval₂ f x * P.eval₂ f (x^p)) = _
  simp_rw [he]
  rw [Finset.sum_comm]
  have hs (i : ℕ) (hi : i ∈ S) :
      (∑ x : K, ∑ j ∈ S, (f (P.coeff i) * f (P.coeff j)) * x^(i+j*p)) =
        if i = p-1 then -(f (P.coeff (p-1)))^2 else 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hsum (j : ℕ) (hj : j ∈ S) :
        (∑ x : K, x^(i+j*p)) = if i = p-1 ∧ j = p-1 then -1 else 0 := by
      obtain ⟨hb,he'⟩ := pair_bounds (p := p) (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      rw [power_sum (by rw [hc]; exact hb),hc]
      simp only [he']
    rw [Finset.sum_eq_single_of_mem _ hm (fun j hj hn => by
      rw [hsum _ hj]; simp [hn]),hsum _ hm]
    by_cases hh : i = p-1
    · subst i; simp [sq]
    simp [hh]
  rw [Finset.sum_congr rfl hs,Finset.sum_ite_eq' _ _ _,ite_eq_left hm]

variable {a b c : ℤ}

theorem sum_cubic (hp3 : 3 < p) (hc : Fintype.card K = p^2) (a b : ℤ) :
    (∑ x : K, (x^3 + 3*(b : K)*x - 2*(a : K))^(Fintype.card K / 2)) =
      -((algebraMap (ZMod p) K) (residueTrace p a b))^2 := by
  let : CharP K p := (Algebra.charP_iff (ZMod p) K p).mp inferInstance
  have hd : (freyCubic p a b).natDegree ≤ 3 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
    exact (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  have hdeg : (freyCubic p a b ^ ((p-1)/2)).natDegree < 2*(p-1) := by
    rw [natDegree_pow]
    apply (Nat.mul_le_mul_left _ hd).trans_lt
    have hp1 := hp.out.one_lt
    omega
  have he : Fintype.card K / 2 = (p-1)/2 + (p-1)/2*p := by
    rw [hc]
    have ho := hp.out.odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := ho
    rw [hk,show (2*k+1-1)/2 = k by omega]
    rw [show (2*k+1)^2 = 2*(k+k*(2*k+1))+1 by ring]
    omega
  rw [trace_eq_neg_hasse,map_neg,neg_sq,residueHasse,← sum_frob hc _ hdeg]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [he,pow_add,pow_mul]
  have hr : (x^3 + 3*(b : K)*x - 2*(a : K))^p =
      (x^p)^3 + 3*(b : K)*x^p - 2*(a : K) := by
    rw [← frobenius_def]
    simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_intCast,frobenius_def]
  rw [pow_right_comm _ ((p-1)/2) p,hr]
  have ev (y : K) : (freyCubic p a b).eval₂ (algebraMap (ZMod p) K) y =
      y^3 + 3*(b : K)*y - 2*(a : K) := by
    rw [freyCubic,eval₂_sub,eval₂_add,eval₂_mul,eval₂_C,eval₂_C,eval₂_pow,eval₂_X,
      map_mul,map_mul,map_ofNat,map_ofNat,map_intCast,map_intCast]
  rw [eval₂_pow,eval₂_pow,ev,ev]

theorem count_quadratic (hp3 : 3 < p) (hk : Fintype.card K = p^2)
    (hE : (residueFrey p a b).IsElliptic) :
    (Nat.card ((residueFrey p a b).toAffine.baseChange K).Point : K) =
      1 - ((algebraMap (ZMod p) K) (residueTrace p a b))^2 := by
  classical
  let : CharP K p := (Algebra.charP_iff (ZMod p) K p).mp inferInstance
  let W := (residueFrey p a b).toAffine.baseChange K
  let f (x : K) := x^3 + 3*(b : K)*x - 2*(a : K)
  have heq (z : K × K) : W.Equation z.1 z.2 ↔ z.2^2 = f z.1 := by
    rw [equation_iff]
    simp [W,Affine.baseChange,residueFrey,f,sub_eq_add_neg,map_ofNat]
  have : W.IsElliptic := by
    let := hE
    change ((residueFrey p a b).map (algebraMap (ZMod p) K)).IsElliptic
    infer_instance
  let e : W.Point ≃ Option (Σ x : K, {y : K // y^2 = f x}) :=
    W.pointEquiv.trans ((Equiv.subtypeEquivProp (funext fun z => propext (heq z))).trans
      (Equiv.subtypeProdEquivSigmaSubtype (fun x y => y^2 = f x))).optionCongr
  have hn : ringChar K ≠ 2 := by rw [ringChar.eq K p]; omega
  have hs (z : K) : (Fintype.card {y : K // y^2 = z} : K) = z^(Fintype.card K/2) + 1 := by
    have hr := quadraticChar_card_sqrts hn z
    rw [Set.toFinset_card] at hr
    have h := congrArg (Int.castRingHom K) hr
    rw [map_add,map_one,map_natCast,Int.coe_castRingHom] at h
    dsimp only at h
    rw [quadraticChar_eq_pow_of_char_ne_two' hn] at h
    exact h
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,
    Fintype.card_sigma,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  simp_rw [hs]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_one,
    FiniteField.cast_card_eq_zero,add_zero]
  unfold f
  rw [sum_cubic hp3 hk,sub_eq_add_neg,add_comm]

theorem trace_sq_of_quadratic [DecidableEq K] (hp3 : 3 < p) (hk : Fintype.card K = p^2)
    (hE : (residueFrey p a b).IsElliptic)
    {P : ((residueFrey p a b).toAffine.baseChange K).Point} (hn : P ≠ 0) (ht : p • P = 0) :
    (residueTrace p a b)^2 = 1 := by
  let : CharP K p := (Algebra.charP_iff (ZMod p) K p).mp inferInstance
  have hd := addOrderOf_dvd_natCard P
  rw [addOrderOf_eq_prime ht hn] at hd
  have he := (CharP.cast_eq_zero_iff K p _).mpr hd
  rw [count_quadratic hp3 hk hE,sub_eq_zero] at he
  apply (algebraMap (ZMod p) K).injective
  rw [map_pow,map_one,he.symm]

variable {L : Type*} [Field L] [DecidableEq L] [Algebra (ZMod p) L]

omit [DecidableEq L] in
private theorem desc_coord (hk : Fintype.card K = p^2) (i : K →ₐ[ZMod p] L)
    (x : L) (hx : x^(p^2) = x) : ∃ y : K, i y = x := by
  have hsp : (X^(p^2) - X : Polynomial K).Splits := by
    simpa only [Polynomial.map_sub,Polynomial.map_pow,map_X,hk] using
      (FiniteField.splits_X_pow_card_sub_X p (K := K))
  have hne : (1 : ℕ) < p^2 := by have := hp.out.one_lt; nlinarith
  have hm : x ∈ ((X^(p^2)-X : Polynomial K).map i.toRingHom).roots := by
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,mem_roots (X_pow_sub_X_ne_zero hne),
      IsRoot.def,eval_sub,eval_pow,eval_X,hx,sub_self]
  rw [hsp.roots_map_of_injective i.toRingHom.injective] at hm
  obtain ⟨y,_,hy⟩ := Multiset.mem_map.mp hm
  exact ⟨y,hy⟩

def residueFrob (p : ℕ) [Fact p.Prime] (a b : ℤ)
    (L : Type*) [Field L] [DecidableEq L] [Algebra (ZMod p) L] :=
  Point.map (W' := (residueFrey p a b).toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L)

theorem trace_sq_of_frob_sq [IsAlgClosed L]
    (hp3 : 3 < p) (hE : (residueFrey p a b).IsElliptic)
    {P : ((residueFrey p a b).toAffine.baseChange L).Point} (hn : P ≠ 0) (ht : p • P = 0)
    (hf : residueFrob p a b L (residueFrob p a b L P) = P) :
    (residueTrace p a b)^2 = 1 := by
  classical
  let M := GaloisField p 2
  let : Fintype M := Fintype.ofFinite _
  have hk : Fintype.card M = p^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by decide)
  let i : M →ₐ[ZMod p] L := IsAlgClosed.lift
  cases P with
  | zero => exact False.elim (hn rfl)
  | some x y h =>
    unfold residueFrob at hf
    rw [Point.map_some,Point.map_some] at hf
    have hh := Point.some.inj hf
    simp only [FiniteField.frobeniusAlgHom_apply,ZMod.card,← pow_mul,← sq] at hh
    obtain ⟨u,hu⟩ := desc_coord hk i x hh.1
    obtain ⟨v,hv⟩ := desc_coord hk i y hh.2
    subst x
    subst y
    let W := (residueFrey p a b).toAffine
    have h' := (W.baseChange_nonsingular i.injective u v).mp h
    have hq : p • Point.some u v h' = 0 := by
      apply Point.map_injective (W' := W) i
      rw [map_nsmul,Point.map_some,map_zero]
      exact ht
    exact trace_sq_of_quadratic hp3 hk hE (Point.some_ne_zero h') hq

end
end Mazur8
end
