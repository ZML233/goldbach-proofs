import Conjectures.Oeis.A160324Goal1.Charts

-- SPDX-License-Identifier: Apache-2.0

section
/-! Local lower bounds in the point supply. -/

noncomputable section
namespace Polygonal456.Ideals
open Polygonal345 PrimeSum Polygonal456.Frame

variable {N p : ℕ}

def weightAt (p : ℕ) := (p:ℝ)*weight p/8713509707750570526720000

lemma is_square (hp : picked N p) : IsSquare ((-2*(N:ℤ) : ℤ) : ZMod p) := by
  obtain ⟨t,ht⟩ := hp
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨(t:ZMod p),?_⟩
  push_cast at h ⊢
  linear_combination -h

lemma symbol_one (hp : p.Prime) (hl : 5 ≤ p) (hd : ¬p ∣ N) (h : picked N p) :
    symbol N p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  rcases trich N p with ht|ht|ht
  · rw [symbol,ite_eq_left ho] at ht
    obtain ⟨_,he⟩ := jacobiSym.eq_zero_iff.mp ht
    rw [Int.gcd_eq_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at he
    exact False.elim (he (show Nat.Coprime (2*N) p from
      (Nat.coprime_two_right.mpr ho).symm.mul_left (hp.coprime_iff_not_dvd.mpr hd).symm))
  · exact ht
  · rw [symbol,ite_eq_left ho] at ht
    exact False.elim (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp ht (is_square h))

lemma symbol_zero (hp : p.Prime) (hl : 5 ≤ p) (hd : p ∣ N) : symbol N p = 0 := by
  have ho := hp.odd_of_ne_two (by omega)
  rw [symbol,ite_eq_left ho,jacobiSym.eq_zero_iff]
  refine ⟨hp.ne_zero,?_⟩
  rw [Int.gcd_eq_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  intro hh
  exact hp.coprime_iff_not_dvd.mp (show Nat.Coprime (2*N) p from hh).symm
    (dvd_mul_of_dvd_right hd _)

lemma split_gain (hp : p.Prime) (hl : 5 ≤ p) (hd : ¬p ∣ N) (h : picked N p) :
    (p:ℝ)*gain N p = 2*weightAt p := by
  have ht := at_power N hp (k:=1) (by decide)
  unfold gain saved weightAt
  rw [ite_eq_left ⟨hp,hl⟩]
  norm_num [symbol_one hp hl hd h] at ht ⊢
  rw [ht]
  ring

lemma common_gain (hp : p.Prime) (hl : 5 ≤ p) (hd : p ∣ N) :
    weightAt p - 52/(100*(p:ℝ)) ≤ (p:ℝ)*gain N p := by
  have ht := at_power N hp (k:=1) (by decide)
  norm_num [symbol_zero hp hl hd] at ht
  unfold gain saved weightAt
  rw [ite_eq_left ⟨hp,hl⟩,ite_eq_left (symbol_zero hp hl hd),ht]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)) (Nat.cast_nonneg p))
  unfold reserve
  have := hp.pos
  exact le_of_eq (by field_simp;ring)

lemma small_gain (hp : p.Prime) (hl : 5 ≤ p) (hd : p ∣ N) {w : ℚ}
    (h : w ≤ raw p/8713509707750570526720000 - 52/(100*(p:ℚ)^2)) :
    (w:ℝ) ≤ gain N p := by
  have hx := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hx
  have hr := raw_le hp.pos
  have hu := common_gain hp hl hd
  have hv := hp.pos
  unfold weightAt at hu
  field_simp at hu hx
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)^2 by positivity)
  linarith only [hu,hx,mul_le_mul_of_nonneg_right hr (sq_nonneg (p:ℝ))]

end Polygonal456.Ideals
end
end

section
/-! On [16,∞), the prime weight after multiplication by the
prime is decreasing. Bernstein coefficients certify its derivative. -/

noncomputable section
namespace Polygonal456.Ideals
open Real

def shape (y : ℝ) := y^3 * polyW y
def derivative (y : ℝ) := y^2 * (6351102955785235845515673600*y^0 - 55575810537198068887883366400*y^1 + 
    207903563743816760438316733000*y^2 - 430750547977024704087599170560*y^3 + 
    533480661409987769858244247656*y^4 - 394753600211315627322460995584*y^5 + 
    161542980470579694705956966400*y^6 - 28198660116222396338571264000*y^7)

lemma monotone_shape : MonotoneOn shape (Set.Icc 0 (1/2)) := by
  have h (y : ℝ) : HasDerivAt shape (derivative y) y := by
    unfold shape polyW derivative
    convert (hasDerivAt_pow 3 y).mul (((((((((hasDerivAt_pow 0 y).const_mul 2117034318595078615171891200).sub
      (((hasDerivAt_pow 1 y).const_mul 13893952634299517221970841600))).add
      (((hasDerivAt_pow 2 y).const_mul 41580712748763352087663346600))).sub
      (((hasDerivAt_pow 3 y).const_mul 71791757996170784014599861760))).add
      (((hasDerivAt_pow 4 y).const_mul 76211523058569681408320606808))).sub
      (((hasDerivAt_pow 5 y).const_mul 49344200026414453415307624448))).add
      (((hasDerivAt_pow 6 y).const_mul 17949220052286632745106329600))).sub
      (((hasDerivAt_pow 7 y).const_mul 2819866011622239633857126400))) using 1
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).hasDerivWithinAt) ?_
  intro y hy
  obtain ⟨h₁,h₂⟩ := interior_subset hy
  have h₃ : 0 ≤ 1-2*y := by linarith
  have he : 128*derivative y = y^2*(812941178340510188226006220800*(2*y)^0*(1-2*y)^7 + 2133736374002894908757508096000*(2*y)^1*(1-2*y)^6 + 
    2383567538668791833825053395200*(2*y)^2*(1-2*y)^5 + 1472724557585996860271276535040*(2*y)^3*(1-2*y)^4 + 
    544854373076012848940470361408*(2*y)^4*(1-2*y)^3 + 120595894662003535537951040448*(2*y)^5*(1-2*y)^2 + 
    14605163670954320589249124032*(2*y)^6*(1-2*y)^1 + 712767389151490675472165952*(2*y)^7*(1-2*y)^0) := by
    unfold derivative;ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<128)
  rw [he]
  positivity

lemma profile {n : ℕ} (hn : 0 < n) :
    weightAt n = shape ((n:ℝ)^(-(1/4):ℝ))/8713509707750570526720000 := by
  let y := (n:ℝ)^(-(1/4):ℝ)
  have he : (n:ℝ)*y^4 = 1 := by
    unfold y
    rw [← rpow_mul_natCast (by positivity),show -(1/4:ℝ)*↑(4:ℕ) = -1 by norm_num,
      rpow_neg_one,mul_inv_cancel₀ (by positivity)]
  rw [weightAt,weight_eq hn]
  change (n:ℝ)*(y^7*polyW y)/_ = (y^3*polyW y)/_
  rw [show y^7=y^4*y^3 by ring, mul_assoc (y^4),← mul_assoc (n:ℝ),he,one_mul]

lemma shape_lower {n : ℕ} {y : ℝ} (hn : 16 ≤ n) (hy : 0 ≤ y)
    (h : y^4*n ≤ 1) : shape y/8713509707750570526720000 ≤ weightAt n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let t := (n:ℝ)^(-(1/4):ℝ)
  have he : t^4 = 1/(n:ℝ) := by
    unfold t
    rw [← rpow_mul_natCast hp.le,show -(1/4:ℝ)*↑(4:ℕ) = -1 by norm_num,
      rpow_neg_one,one_div]
  have ht : 0 ≤ t := by unfold t;positivity
  have hu : t ≤ 1/2 := by
    apply (pow_le_pow_iff_left₀ ht (by norm_num) (by decide : (4:ℕ) ≠ 0)).mp
    rw [he,div_le_iff₀ hp]
    linarith [show (16:ℝ) ≤ n by exact_mod_cast hn]
  have hl : y ≤ t := by
    apply (pow_le_pow_iff_left₀ hy ht (by decide : (4:ℕ) ≠ 0)).mp
    rw [he,le_div_iff₀ hp]
    exact h
  rw [profile (by omega : 0 < n)]
  exact div_le_div_of_nonneg_right (monotone_shape ⟨hy,hl.trans hu⟩ ⟨ht,hu⟩ hl) (by norm_num)

end Polygonal456.Ideals
end
end

section
/-! We will charge only the prime factors above three. The discarded
parts of the logarithm of d yield multiplicative savings in the bound. -/

noncomputable section
namespace Polygonal456.Sieve
open Real Finset

def binaryFactor (j : ℕ) : ℝ := 1 - 9/250*(min j 5:ℕ)
def ternaryFactor (j : ℕ) : ℝ := (469/500:ℝ)^j

def massLog (d : ℕ) :=
  (d.factorization 2:ℝ)*log 2 + (d.factorization 3:ℝ)*log 3

def savings (d : ℕ) := binaryFactor (d.factorization 2)*ternaryFactor (d.factorization 3)

lemma binary_range (j : ℕ) : 0 ≤ binaryFactor j ∧ binaryFactor j ≤ 1 := by
  have h : ((min j 5:ℕ):ℝ) ≤ 5 := by exact_mod_cast min_le_right j 5
  unfold binaryFactor
  constructor <;> linarith [show (0:ℝ) ≤ (min j 5:ℕ) by positivity]

lemma ternary_pos (j : ℕ) : 0 ≤ ternaryFactor j := by unfold ternaryFactor; positivity

lemma binary_factor (j : ℕ) : (961/1000:ℝ) ^ min j 5 ≤ binaryFactor j := by
  unfold binaryFactor
  generalize ht : min j 5 = t
  have : t ≤ 5 := by omega
  interval_cases t <;> norm_num

lemma pay {p q : ℝ} (j k : ℕ) (hp : 1 ≤ p) (hq : 0 < q) (he : 1 ≤ q^17*p) :
    exp (-(j*log p)/17) ≤ q^min j k := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hl := log_le_log zero_lt_one he
  rw [log_one,log_mul (pow_pos hq _).ne' hp'.ne',log_pow] at hl
  have hu := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (min j k))
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left j k) : ((min j k:ℕ):ℝ) ≤ j)
    (log_nonneg hp)
  rw [← log_le_log_iff (exp_pos _) (pow_pos hq _),log_exp,log_pow]
  norm_num only [Nat.cast_ofNat] at hu
  linarith only [hu,ht]

lemma savings_pos (d : ℕ) : 0 ≤ savings d := mul_nonneg (binary_range _).1 (ternary_pos _)

lemma pay_savings (d : ℕ) : exp (-(massLog d)/17) ≤ savings d := by
  rw [massLog,neg_add,add_div,exp_add]
  apply mul_le_mul _ _ (exp_pos _).le (binary_range _).1
  · exact (pay _ 5 (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0:ℝ)<961/1000)
      (by norm_num)).trans (binary_factor _)
  · simpa only [min_self,ternaryFactor] using pay (d.factorization 3) (d.factorization 3) (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (0:ℝ)<469/500) (by norm_num)

def coupon3 : ℕ → ℕ
  | 0 => 1000
  | 1 => 876
  | 2 => 764
  | 3 => 662
  | 4 => 570
  | 5 => 487
  | 6 => 411
  | 7 => 344
  | 8 => 283
  | 9 => 228
  | 10 => 179
  | 11 => 135
  | 12 => 96
  | 13 => 62
  | 14 => 31
  | 15 => 4
  | _ => 0

def factor3 (e : ℕ) : ℝ := coupon3 e/1000

lemma coupon_off {e : ℕ} (h : 16 ≤ e) : factor3 e = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 16 k]
  change (0:ℕ)/(1000:ℝ) = 0
  norm_num

lemma range3 (e : ℕ) : 0 ≤ factor3 e ∧ factor3 e ≤ 1 := by
  by_cases he : 16 ≤ e
  · rw [coupon_off he];norm_num
  interval_cases e <;> norm_num [factor3,coupon3]

lemma factor_step (e : ℕ) :
    ((e:ℝ)+2)*ternaryFactor (e+1) ≤ ((e:ℝ)+1)*ternaryFactor e + factor3 (e+1) := by
  by_cases he : 15 ≤ e
  · have he' : (15:ℝ) ≤ e := by exact_mod_cast he
    rw [ternaryFactor,ternaryFactor,pow_succ,coupon_off (by omega)]
    linarith only [mul_le_mul_of_nonneg_right he' (show (0:ℝ) ≤ (469/500)^e by positivity),
      show (0:ℝ) ≤ (469/500)^e by positivity]
  interval_cases e <;> norm_num [factor3,coupon3,ternaryFactor]

lemma rate3 (e : ℕ) : ((e:ℝ)+1)*ternaryFactor e ≤ ∑ i ∈ range (e+1),factor3 i := by
  induction e with
  | zero => norm_num [factor3,coupon3,ternaryFactor]
  | succ e ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih,factor_step e]

end Polygonal456.Sieve
end
end

section
/-! Linear upper bound for (d/(4X))^(1/17). -/

noncomputable section
namespace Polygonal456.Sieve
open Real

def ratio : ℝ := 923/1000

lemma ratio_pos : 0 < ratio := by unfold ratio;norm_num

variable {d : ℕ} {X : ℝ}

lemma linear_exp (x : ℝ) (hx : 0 < x) : exp (log x / 17) ≤ (16+x)/17 := by
  have he : (exp (log x/17))^17 = x := by
    rw [← exp_nat_mul,show ↑(17:ℕ)*(log x/17) = log x by push_cast;ring,exp_log hx]
  have h := one_add_mul_le_pow (show -2 ≤ exp (log x/17) - 1 by linarith [exp_pos (log x/17)]) 17
  rw [show 1+(exp (log x/17)-1)=exp (log x/17) by ring,he,Nat.cast_ofNat] at h
  linarith only [h]

lemma distance_exp (hx : 100 ≤ X) (hd : 0 < d) :
    exp (-log (4*X/d)/17) ≤ ratio*tilt X d := by
  have hx' : 0 < X := by linarith
  have hd' : (0:ℝ) < d := by positivity
  have h := pay 1 5 (show (1:ℝ) ≤ 4 by norm_num) (show (0:ℝ) < 922/1000 by norm_num) (by norm_num)
  norm_num only [Nat.cast_one,one_mul,show min 1 5 = (1:ℕ) by decide,pow_one] at h
  rw [show -log (4*X/d)/17 = -log 4/17+log (d/X)/17 by
    rw [log_div (by positivity) hd'.ne',log_mul (by norm_num) hx'.ne',
      log_div hd'.ne' hx'.ne'];ring,exp_add]
  apply (mul_le_mul h (linear_exp _ (div_pos hd' hx')) (exp_pos _).le (by norm_num)).trans
  unfold ratio tilt
  field_simp
  linarith only [hx,hd']

lemma rebate (V : ℝ) (hx : 100 ≤ X) (hd : 0 < d) :
    exp (V-(massLog d+log (4*X/d))/17) ≤ exp V * ratio * (savings d * tilt X d) := by
  rw [show V-(massLog d+log (4*X/d))/17 =
    V+(-massLog d)/17+(-log (4*X/d))/17 by ring,exp_add,exp_add]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (pay_savings d) (exp_pos V).le)
    (distance_exp hx hd) (exp_pos _).le (mul_nonneg (exp_pos _).le (savings_pos _))
  exact h.trans_eq (by ring)

end Polygonal456.Sieve
end
end

section
/-! A bound for products of divisor counts by an additive weight.
We use the tangent to the logarithm at the final upper bound. -/

noncomputable section
namespace Polygonal456.Sieve
open Real Finset

variable {r B W F t L ρ : ℝ}

def Charge (r B F : ℝ) := r * log 2 ≤ log (B + r*F)

lemma log_tangent {x : ℝ} (hx : 0 < x) (hw : 0 < W) :
    W*log x ≤ W*log W + x-W := by
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hx hw)) hw.le
  rw [log_div hx.ne' hw.ne',sub_mul,sub_mul,div_mul_cancel₀ _ hw.ne'] at h
  linarith only [h]

lemma log_nat {n : ℕ} {x y : ℝ} (hx : 0 < x) (_hy : 0 < y) (h : x^n ≤ y) :
    (n:ℝ) * log x ≤ log y := by
  rw [← log_pow]
  exact log_le_log (pow_pos hx _) h

lemma increment (e : ℕ) (he : 3 ≤ e) (hr : 0 ≤ r) (hr' : r ≤ 12)
    (hb : (16:ℝ) ≤ B) :
    r * log ((e:ℝ)+2) ≤ r * log ((e:ℝ)+1) + log B := by
  have h' : (3:ℝ) ≤ e := by exact_mod_cast he
  have h := log_le_log (by positivity : 0 < (e:ℝ)+2)
    (show (e:ℝ)+2 ≤ (5/4)*((e:ℝ)+1) by linarith)
  rw [log_mul (by norm_num) (by positivity)] at h
  have hv : (12:ℝ) * log (5/4) ≤ log B := by
    simpa only [Nat.cast_ofNat] using log_nat (n := 12) (by norm_num : (0:ℝ)<5/4)
      (by linarith : 0 < B) (le_trans (by norm_num) hb)
  linarith only [mul_le_mul_of_nonneg_left h hr,hv,
    mul_le_mul_of_nonneg_right hr' (log_nonneg (by norm_num : (1:ℝ) ≤ 5/4))]

def tangent (W B : ℝ) := W*log W+B-W

lemma start_charge (hr : 0 ≤ r) (hb : (16:ℝ) ≤ B) (hw : 0 < W)
    (hf : 0 ≤ F) (ha : Charge r B F) :
    W*(r*log 2) ≤ tangent W B+r*F := by
  have hp : 0 < B := by linarith
  unfold tangent
  exact (mul_le_mul_of_nonneg_left ha hw.le).trans (by
    linarith only [log_tangent (by positivity : 0 < B+r*F) hw])

lemma small_charge {e : ℝ} (he : e = 2 ∨ e = 3) (hr : 0 ≤ r) (hb : (16:ℝ) ≤ B)
    (hw : 0 < W) (hf : 0 ≤ F) (ha : Charge r B F) :
    W*(r*log (e+1)) ≤ e*tangent W B+r*F := by
  have hx : 0 < B := by linarith
  have ht : W*log 16 ≤ tangent W B :=
    (log_tangent (by norm_num : (0:ℝ)<16) hw).trans (by unfold tangent;linarith)
  have he' : 0 < e := by rcases he with rfl|rfl <;> norm_num
  have hg : 1 ≤ e+1 := by linarith
  rcases le_total r 5 with h|h
  · have hj : 5*log (e+1) ≤ e*log 16 := by
      rcases he with rfl|rfl
      · have hk := log_nat (n:=5) (by norm_num : (0:ℝ)<2+1) (by positivity : (0:ℝ)<16^2) (by norm_num)
        rw [log_pow] at hk;norm_num at hk ⊢;exact hk
      · have hk := log_nat (n:=5) (by norm_num : (0:ℝ)<3+1) (by positivity : (0:ℝ)<16^3) (by norm_num)
        rw [log_pow] at hk;norm_num at hk ⊢;exact hk
    have hz := (mul_le_mul_of_nonneg_right h (log_nonneg hg)).trans hj
    linarith only [mul_le_mul_of_nonneg_left hz hw.le,
      mul_le_mul_of_nonneg_left ht he'.le,mul_nonneg hr hf]
  · have h₁ : e*log e ≤ 5*(e*log 2-log (e+1)) := by
      rcases he with rfl|rfl
      · have hk := log_nat (n:=5) (by norm_num : (0:ℝ)<2+1) (by positivity : (0:ℝ)<2^8) (by norm_num)
        rw [log_pow] at hk;norm_num at hk ⊢;linarith only [hk]
      · have hk := log_nat (n:=3) (by norm_num : (0:ℝ)<3) (by positivity : (0:ℝ)<2^5) (by norm_num)
        rw [log_pow] at hk;norm_num at hk
        rw [show (3:ℝ)+1=2^2 by norm_num,log_pow]
        norm_num;linarith only [hk]
    have h₂ : 0 ≤ e*log 2-log (e+1) := by
      have : 0 ≤ log e := log_nonneg (by rcases he with rfl|rfl <;> norm_num)
      linarith only [h₁,mul_nonneg he'.le this]
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h h₂)
    have ht := log_tangent (by positivity : 0 < (B+r*F)/e) hw
    rw [log_div (by positivity) he'.ne'] at ht
    have hd := mul_le_mul_of_nonneg_right ht he'.le
    rw [sub_mul,add_mul,div_mul_cancel₀ _ he'.ne'] at hd
    unfold Charge at ha
    unfold tangent
    linarith only [hd,mul_le_mul_of_nonneg_left ha (mul_pos hw he').le,
      mul_le_mul_of_nonneg_left h₃ hw.le,mul_le_mul_of_nonneg_right (sub_nonneg.mpr
        (show (1:ℝ) ≤ e by rcases he with rfl|rfl <;> norm_num)) hx.le]

lemma tangent_charge (e : ℕ) (he : 0 < e) (hr : 0 ≤ r) (hr' : r ≤ 12)
    (hb : (16:ℝ) ≤ B) (hw : 0 < W) (hf : 0 ≤ F) (ha : Charge r B F) :
    W*(r*log ((e:ℝ)+1)) ≤ e*tangent W B+r*F := by
  induction e with
  | zero => omega
  | succ e ih =>
    rcases show e=0 ∨ e=1 ∨ e=2 ∨ 3 ≤ e by omega with h|h|h|h
    · subst e
      simpa only [Nat.zero_add,Nat.cast_one,one_mul,one_add_one_eq_two] using start_charge hr hb hw hf ha
    · subst e
      push_cast
      exact small_charge (.inl rfl) hr hb hw hf ha
    · subst e
      push_cast
      exact small_charge (.inr rfl) hr hb hw hf ha
    · rw [Nat.cast_succ,add_assoc,one_add_one_eq_two]
      have ht := log_tangent (by linarith : 0 < B) hw
      change W*log B ≤ tangent W B at ht
      linarith only [ht,ih (by omega),mul_le_mul_of_nonneg_left (increment _ h hr hr' hb) hw.le]

end Polygonal456.Sieve
end
end

section
/-! Separate the contribution above a fixed logarithmic scale L
from the explicit additive majorant at scale L. -/

noncomputable section
namespace Polygonal456.Sieve
open Real Finset

def growth (L ρ U : ℝ) := exp (ρ*(U-L))

structure Local (L ρ B t F a : ℝ) : Prop where
  fee : 0 ≤ F
  slow : log a ≤ ρ*t
  est : ∀ W, B ≤ W → W*L*log a ≤ t*tangent W B+L*F

variable {L ρ B t F a U : ℝ}

lemma tangent_nonneg (hb : 1 ≤ B) {W : ℝ} (hw : B ≤ W) : 0 ≤ tangent W B := by
  have hp := zero_lt_one.trans_le hb
  exact (mul_nonneg (hp.le.trans hw) (log_nonneg hb)).trans (log_tangent hp (hp.trans_le hw))

lemma inactive (hl : 0 ≤ L) (hr : 0 ≤ ρ) (hb : 1 ≤ B) (ht : 0 ≤ t)
    (hf : 0 ≤ F) (ha : a = 0 ∨ a = 1) : Local L ρ B t F a := by
  have hz : log a = 0 := by rcases ha with rfl|rfl <;> simp
  constructor
  · exact hf
  · rw [hz];exact mul_nonneg hr ht
  · intro W hw; rw [hz,mul_zero];exact add_nonneg (mul_nonneg ht (tangent_nonneg hb hw)) (mul_nonneg hl hf)

lemma log_growth (e : ℕ) : log ((e:ℝ)+1) ≤ e*log 2 := by
  rw [← log_pow]
  apply log_le_log (by positivity)
  have h : e+1 ≤ 2^e := Nat.lt_two_pow_self
  exact_mod_cast h

lemma local_of_charge (e : ℕ) (he : 0 < e)
    (hl : 0 < L) (ht : 0 < t) (hr : log 2 ≤ ρ*t)
    (hl' : L ≤ 12*t) (hb : 16 ≤ B) (hf : 0 ≤ F)
    (ha : Charge (L/t) B F) :
    Local L ρ B (e*t) F ((e:ℝ)+1) := by
  refine ⟨hf,(log_growth e).trans ?_,?_⟩
  · rw [mul_left_comm ρ]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  intro W hw
  have hm := tangent_charge e he (div_nonneg hl.le ht.le) ((div_le_iff₀ ht).mpr hl') hb
    (by linarith : 0 < W) hf ha
  have hh := mul_le_mul_of_nonneg_left hm ht.le
  apply le_trans (le_of_eq _) (le_trans hh (le_of_eq _))
  · field_simp
  · field_simp

lemma Local.extend (h : Local L ρ B t F a) (hb : 1 ≤ B) (hr : 0 ≤ ρ)
    {t' : ℝ} (ht : t ≤ t') :
    Local L ρ B t' F a :=
  ⟨h.fee,h.slow.trans (mul_le_mul_of_nonneg_left ht hr),
    fun W hw => (h.est W hw).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right ht (tangent_nonneg hb hw)) _)⟩

lemma combine_product {ι : Type*} {s : Finset ι} {x c f : ι → ℝ}
    (hl : 0 < L) (hr : 0 ≤ ρ) (hb : 1 ≤ B) (hu : L ≤ U)
    {D : ℝ} (hd : 0 ≤ D) (hb' : L ≤ 17*log B) (hr' : 1 ≤ 17*ρ)
    (h : ∀ i ∈ s, Local L ρ B (c i) (f i) (x i)) (ht : ∑ i ∈ s,c i ≤ U-D)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∏ i ∈ s,x i ≤ exp (ρ*(U-L)-D/17) * (B + ∑ i ∈ s,f i) ∧
    ∏ i ∈ s,x i ≤ exp (ρ*U-D/17) := by
  let W := B + ∑ i ∈ s,f i
  have hw : B ≤ W := le_add_of_nonneg_right (sum_nonneg fun i hi => (h _ hi).fee)
  have hp : 0 < W := zero_lt_one.trans_le (hb.trans hw)
  have hm : 0 ≤ ∏ i ∈ s,x i := prod_nonneg hx
  by_cases hz : ∏ i ∈ s,x i = 0
  · change _ ≤ exp (ρ*(U-L)-D/17) * W ∧ _
    rw [hz]
    exact ⟨mul_nonneg (exp_pos _).le hp.le,(exp_pos _).le⟩
  have ha : ∀ i ∈ s, x i ≠ 0 := prod_ne_zero_iff.mp hz
  have hc := lt_of_le_of_ne' hm hz
  change _ ≤ exp (ρ*(U-L)-D/17) * W ∧ _
  rw [← log_le_log_iff hc (mul_pos (exp_pos _) hp),← log_le_log_iff hc (exp_pos _),
    log_mul (exp_pos _).ne' hp.ne',log_exp,log_exp,log_prod ha]
  have hs : ∑ i ∈ s,log (x i) ≤ ρ*(U-D) := by
    exact (sum_le_sum fun i hi => (h _ hi).slow).trans (by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ht hr)
  have hs₀ : ∑ i ∈ s,log (x i) ≤ ρ*U-D/17 := by
    linarith only [hs,mul_le_mul_of_nonneg_right hr' hd]
  refine ⟨?_,hs₀⟩
  rcases le_total (ρ*L) (log W) with he|he
  · linarith only [hs₀,he]
  have hj := sum_le_sum fun i hi => (h i hi).est W hw
  rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum] at hj
  have ht' := hj.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right ht (tangent_nonneg hb hw)) _)
  have he' : tangent W B ≤ W*(ρ*L) := by
    unfold tangent;linarith only [hw,mul_le_mul_of_nonneg_left he hp.le]
  apply le_of_mul_le_mul_left _ (mul_pos hp hl)
  have hW : ∑ i ∈ s,f i = W-B := by unfold W;ring
  rw [hW] at ht'
  have hi := mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr hu)
  have ht₀ : W*L ≤ 17*tangent W B := by
    unfold tangent
    linarith only [log_tangent (zero_lt_one.trans_le hb) hp,mul_le_mul_of_nonneg_left hb' hp.le]
  have ht₁ := mul_le_mul_of_nonneg_left ht₀ hd
  unfold tangent at ht' hi ht₁
  linarith only [ht',hi,ht₁]

end Polygonal456.Sieve
end
end

section
/-! For larger primes, a bound by two progressions per prime.
At a ramified prime both progressions coincide. -/

noncomputable section
namespace Polygonal456.Sieve
open Real Finset Polygonal456.Frame
open scoped Classical

structure Admissible (N p : ℕ) (L ρ B F : ℝ) : Prop where
  pos : 0 ≤ F
  common : p ∣ N →
    log 2 ≤ ρ*(2*log p) ∧ L ≤ 12*(2*log p) ∧ Charge (L/(2*log p)) B (2*F)
  split : ¬p ∣ N → picked N p →
    log 2 ≤ ρ*log p ∧ L ≤ 12*log p ∧ Charge (L/log p) B F

variable {N C p h d a : ℕ} {L ρ B F : ℝ}

def offset (N C p : ℕ) : ℕ :=
  if h : 0 < p ∧ p.Coprime C then Classical.choose (residue_exists N h.1 h.2) else 0

def fee (N C d p : ℕ) (F : ℝ) :=
  F * (hit p 0 d + hit p (offset N C p) d)

def logPart (a p : ℕ) := ((a.factorization p):ℝ) * log p

lemma fee_nonneg (N C d p : ℕ) (hf : 0 ≤ F) : 0 ≤ fee N C d p F := by
  unfold fee hit
  split_ifs <;> positivity

lemma fee_eq (hp : p.Prime) (hc : p.Coprime C) (he : h+C*d=N) :
    fee N C d p F = F * ((if p ∣ d then 1 else 0) + (if p ∣ h then 1 else 0)) := by
  have hr : C*offset N C p ≡ N [MOD p] := by
    rw [offset,dite_eq_left ⟨hp.pos,hc⟩]
    exact Classical.choose_spec (residue_exists N hp.pos hc)
  simp only [fee,hit,div_residue hc hr he,Nat.modEq_zero_iff_dvd]

lemma parts_log (ha : 0 < a) :
    ∑ p ∈ a.primeFactors,logPart a p = log a := by
  have ht : ∀ p ∈ a.primeFactors,(p:ℝ)^a.factorization p ≠ 0 := by
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  simp_rw [logPart,← log_pow]
  rw [← log_prod ht]
  exact congrArg log (by exact_mod_cast (Nat.prod_primeFactors_pow_factorization ha.ne').symm)

lemma local_fee (hp : p.Prime) (hc : p.Coprime C) (hC : 0 < C)
    (hh : 0 < h) (hd : 0 < d) (he : h+C*d=N) (hdiv : p ∣ h*(C*d))
    (hl : 0 < L) (hr : 0 ≤ ρ) (hb : 16 ≤ B) (ha : Admissible N p L ρ B F) :
    Local L ρ B (logPart (h*d) p) (fee N C d p F) (toll h (C*d) p) := by
  have ht : 0 < log (p:ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  have hh' := hp.dvd_mul.mp hdiv
  have hd' : p ∣ h*d := hp.dvd_mul.mpr (hh'.imp_right hc.dvd_of_dvd_mul_left)
  have hv := hp.factorization_pos_of_dvd (mul_pos hh hd).ne' hd'
  have hn : 0 ≤ logPart (h*d) p := by unfold logPart;positivity
  have hf := fee_nonneg N C d p ha.pos
  have h₁ : 1 ≤ B := by linarith
  have zi : ∀ w : ℕ, w=0 ∨ w=1 → Local L ρ B (logPart (h*d) p) (fee N C d p F) (w:ℝ) :=
    fun w hw => inactive hl.le hr h₁ hn hf (by exact_mod_cast hw)
  unfold toll
  rw [he]
  split_ifs with hN hdv hok hx hs
  · have hdv' := hc.dvd_of_dvd_mul_left hdv
    have hv' : p ∣ h := (Nat.dvd_add_iff_left hdv).mpr (he.symm ▸ hN)
    have hm := (hp.pow_dvd_iff_le_factorization (mul_pos hh hd).ne').mp
      (show p^2 ∣ h*d by rw [sq];exact mul_dvd_mul hv' hdv')
    rw [fee_eq hp hc he,ite_eq_left hdv',ite_eq_left hv',one_add_one_eq_two,mul_comm F]
    obtain ⟨ht',hc',ha'⟩ := ha.common hN
    have hq := local_of_charge 1 (by decide) hl (by positivity) ht' hc' hb
      (mul_nonneg (by norm_num) ha.pos) ha'
    norm_num at hq ⊢
    exact hq.extend h₁ hr (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ht.le)
  · exact zi _ (.inl rfl)
  · exact zi _ (.inr rfl)
  · have hg : h.factorization p + (C*d).factorization p = (h*d).factorization p := by
      rw [Nat.factorization_mul hC.ne' hd.ne',Nat.factorization_mul hh.ne' hd.ne',
        Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
          (hp.coprime_iff_not_dvd.mp hc),zero_add]
    have hz : fee N C d p F = F := by
      rw [fee_eq hp hc he]
      split_ifs with h₁ h₂ h₃
      · exact False.elim (hN (he ▸ dvd_add h₂ (dvd_mul_of_dvd_right h₁ C)))
      · ring
      · ring
      · exact False.elim ((hp.dvd_mul.mp hd').elim h₃ h₁)
    obtain ⟨h₀,h₄,h₅⟩ := ha.split hN hx
    rw [hz,hg,Nat.cast_add,Nat.cast_one]
    exact local_of_charge _ hv hl ht h₀ h₄ hb ha.pos h₅
  · exact zi _ (.inr rfl)
  · exact zi _ (.inl rfl)

end Polygonal456.Sieve
end
end

section
/-! A weighted dyadic sieve. After extracting the factors of two,
the two signed residue classes at each level still cancel in pairs. -/

noncomputable section
namespace Polygonal456.Sieve
open Finset

def shade (l : Lanes) (d : ℕ) := binaryFactor (d.factorization 2) * layer l d

lemma shade_range (l : Lanes) (d : ℕ) : 0 ≤ shade l d ∧ shade l d ≤ 1 :=
  ⟨mul_nonneg (binary_range _).1 (layer_range _ _).1,
    (mul_le_of_le_one_left (layer_range _ _).1 (binary_range _).2).trans (layer_range _ _).2⟩

variable {m q r j e d w : ℕ}

lemma amount_two (hd : 0 < d) :
    (↑(min (d.factorization 2) 5):ℝ) = ∑ k ∈ range 5,hit (2^(k+1)) 0 d := by
  have he : (range 5).filter (fun k => d ≡ 0 [MOD 2^(k+1)]) =
      range (min (d.factorization 2) 5) := by
    ext k
    simp only [mem_range,mem_filter,Nat.modEq_zero_iff_dvd,
      Nat.prime_two.pow_dvd_iff_le_factorization hd.ne']
    omega
  simp only [hit,← sum_filter,he,sum_const,card_range,nsmul_eq_mul,mul_one]

lemma mass_power (m r k : ℕ) (hq : 0 < q) (hc : q.Coprime 2) :
    |mass m q r (hit (2^k) 0) - (m:ℝ)/q/2^k| ≤ 1 := by
  rw [mass_hit _ _ _ (hc.pow_right k)]
  have h := mass_one m (Nat.chineseRemainder (hc.pow_right k) r 0).val (mul_pos hq (Nat.two_pow_pos k))
  rwa [mass_const,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← div_div] at h

lemma penalties (m r : ℕ) (hq : 0 < q) (hc : q.Coprime 2) :
    |mass m q r (fun i => binaryFactor (i.factorization 2)) - (m:ℝ)/q*(7721/8000)| ≤ 59/50 := by
  let g (k : ℕ) := mass m q r (hit (2^(k+1)) 0)
  have hb : |∑ k ∈ range 5,(g k-(m:ℝ)/q/2^(k+1))| ≤ (5:ℝ) :=
    (abs_sum_le_sum_abs _ _).trans (by
      simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
        using sum_le_sum (s:=range 5) (fun k _ => mass_power m r (k+1) hq hc))
  have he : mass m q r (fun i => binaryFactor (i.factorization 2)) =
      mass m q r (fun _ => 1) - 9/250 * ∑ k ∈ range 5,g k := by
    unfold g mass
    rw [sum_comm,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    simp only [binaryFactor,amount_two (mem_cell.mp hi).1]
  have he' : (∑ k ∈ range 5,(m:ℝ)/q/2^(k+1)) = (m:ℝ)/q*(31/32) := by
    norm_num [sum_range_succ];ring
  rw [sum_sub_distrib,he'] at hb
  rw [he]
  have hh := abs_le.mp (mass_one m r hq)
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [hh,hb]

def drift (t : ℕ) : ℝ := min (t+109/100) (82/100*t+163/100)

lemma drift_pos (t : ℕ) : 0 ≤ drift t := by unfold drift;exact le_min (by positivity) (by positivity)

lemma binary_sum (t : ℕ) :
    (∑ j ∈ range t, binaryFactor j) + 109/100 ≤ drift t := by
  apply le_min
  · refine add_le_add_left ?_ _
    simpa using sum_le_sum (s:=range t) fun i _ => (binary_range i).2
  by_cases ht : t ≤ 5
  · interval_cases t <;> norm_num [sum_range_succ,binaryFactor,min_def]
  have h : ∑ j ∈ range 5,binaryFactor j = (116:ℝ)/25 := by norm_num [sum_range_succ,binaryFactor,min_def]
  rw [← sum_range_add_sum_Ico _ (by omega : 5 ≤ t),h]
  have h' : ∑ j ∈ Ico 5 t,binaryFactor j = (t-5:ℝ)*(82/100) := by
    rw [sum_congr (g:=fun _ => (82/100:ℝ)) rfl (by
      intro j hj
      rw [binaryFactor,min_eq_right (mem_Ico.mp hj).1]
      norm_num),sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub (by omega : 5 ≤ t)]
    norm_num
  rw [h']
  linarith

def spin (l : Lanes) (i : ℕ) :=
  binaryFactor (i.factorization 2) * sign l (i.factorization 2) i

lemma spin_mass (l : Lanes) (m r t : ℕ) (hq : 0 < q) (hc : q.Coprime 2) :
    |mass m q r (spin l)| ≤ (m:ℝ)/q/2^t+1 + 2 * ∑ j ∈ range t,binaryFactor j := by
  let u := cell m q r
  let g (i : ℕ) := ∑ j ∈ range t,binaryFactor j * sign l j i
  have he (i : ℕ) : g i = binaryFactor (i.factorization 2) * ∑ j ∈ range t,sign l j i := by
    unfold g
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases hx : i.factorization 2 = j
    · rw [hx]
    rw [sign_off l hx,mul_zero,mul_zero]
  have h₁ : |∑ i ∈ u,(spin l i - g i)| ≤ (m:ℝ)/q/2^t+1 := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum ?_).trans (tail_mass m r t hq hc)
    intro i hi
    rw [spin,he,← mul_sub,abs_mul,abs_of_nonneg (binary_range _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (binary_range _).2).trans
      (part_error l i t (mem_cell.mp hi).1)
  have h₂ : |∑ i ∈ u,g i| ≤ 2 * ∑ j ∈ range t,binaryFactor j := by
    unfold g
    rw [sum_comm,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j _
    rw [← mul_sum,abs_mul,abs_of_nonneg (binary_range _).1,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (bound_sign l m r j hq hc) (binary_range _).1
  rw [sum_sub_distrib] at h₁
  simpa only [mass,u,sub_add_cancel] using (abs_add_le _ _).trans (add_le_add h₁ h₂)

lemma shade_mass (l : Lanes) (m r t : ℕ) (hq : 0 < q) (hc : q.Coprime 2) :
    |mass m q r (shade l) - (m:ℝ)/q*(7721/8000)/2| ≤ ((m:ℝ)/q/2^t)/2 + drift t := by
  have he : mass m q r (shade l) =
      (mass m q r (fun i => binaryFactor (i.factorization 2)) + mass m q r (spin l))/2 := by
    simp only [mass,shade,layer,spin,mul_div_assoc',mul_add,mul_one,← sum_div,sum_add_distrib]
  rw [he,abs_le]
  have ht := abs_le.mp (spin_mass l m r t hq hc)
  have hb := abs_le.mp (penalties m r hq hc)
  constructor <;> linarith only [ht,hb,binary_sum t]

variable {M : ℕ} {X : ℝ}

lemma weighted_shade (S : Sample M X) (l : Lanes) (r t : ℕ) (hq : 0 < q) (hc : q.Coprime 2) :
    |load S q r (shade l) - X/q*(7721/8000)/2| ≤
      (19*(X/q/2^t)/2 + 18*drift t)/17 := by
  let v := 1/(q:ℝ)*(7721/8000)/2
  let b := 1/(q:ℝ)/2/2^t
  have h := sample_load S q r (shade l) (v:=v) (b:=b) (by unfold b;positivity) (drift_pos t)
    (fun m => by
      convert shade_mass l m r t hq hc using 2
      · unfold v;congr 1;ring
      · unfold b;ring)
  convert h using 2
  · unfold v;congr 1;ring
  · unfold b;ring

end Polygonal456.Sieve
end
end

section
/-! A pair of integer bounds for a scaled sum. Keeping a common
denominator makes the recursion use only natural-number arithmetic. -/

namespace Polygonal456.Sieve
open Finset

structure Box where
  lo : ℕ
  hi : ℕ

def Box.Holds (b : Box) (x : ℝ) := b.lo ≤ x ∧ x ≤ b.hi

def lowerWeight (p : ℕ) := p^2+2-2*p

def upperWeight (p : ℕ) := p^2+1

def multiplier (N p : ℕ) := if p ∣ N then lowerWeight p else upperWeight p

def combine (p : ℕ) (a b c : Box) : Box :=
  let t := 2*(p/2+1)
  let h := upperWeight p
  let k := lowerWeight p
  ⟨min (h*(a.lo + 2*c.lo - 2*b.hi)) (k*(a.lo + t*c.lo - b.hi)),
    max (h*min a.hi (a.hi + 2*c.hi - 2*b.lo))
      (k*min (a.hi+b.hi) (a.hi + t*c.hi - b.lo))⟩

variable {p q m r N d Y V : ℕ} {a b c : Box} {x y z T : ℝ}

lemma sub_lower {u v : ℕ} (hx : 0 ≤ x) (he : (u:ℝ)-v ≤ x) : ((u-v:ℕ):ℝ) ≤ x := by
  rcases le_total v u with h|h
  · rwa [Nat.cast_sub h]
  · rwa [Nat.sub_eq_zero_of_le h,Nat.cast_zero]

lemma sub_upper {u v : ℕ} (he : x ≤ (u:ℝ)-v) : x ≤ ((u-v:ℕ):ℝ) :=
  he.trans (by
    rcases le_total v u with h|h
    · rw [Nat.cast_sub h]
    · exact (sub_nonpos.mpr (by exact_mod_cast h)).trans (by positivity))

lemma combine_inert (hx : 0 ≤ x) (hu : x ≤ a.hi)
    (hl : (a.lo:ℝ) + 2*c.lo - 2*b.hi ≤ x) (hr : x ≤ (a.hi:ℝ)+2*c.hi-2*b.lo) (p : ℕ) :
    (combine p a b c).Holds ((upperWeight p:ℝ)*x) := by
  unfold Box.Holds combine
  dsimp only
  rw [Nat.cast_min,Nat.cast_max,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  constructor
  · apply le_trans (min_le_left _ _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sub_lower hx (by push_cast;exact hl)
  · refine le_trans ?_ (le_max_left _ _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Nat.cast_min]
    exact le_min hu (sub_upper (by push_cast;exact hr))

lemma combine_ram (hx : 0 ≤ x) (hu : x ≤ (a.hi:ℝ)+b.hi)
    (hl : (a.lo:ℝ) + 2*(((p/2:ℕ):ℝ)+1)*c.lo - b.hi ≤ x)
    (hr : x ≤ (a.hi:ℝ) + 2*(((p/2:ℕ):ℝ)+1)*c.hi - b.lo) :
    (combine p a b c).Holds ((lowerWeight p:ℝ)*x) := by
  unfold Box.Holds combine
  dsimp only
  rw [Nat.cast_min,Nat.cast_max,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  constructor
  · apply le_trans (min_le_right _ _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sub_lower hx (by push_cast;exact hl)
  · refine le_trans ?_ (le_max_right _ _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Nat.cast_min,Nat.cast_add]
    exact le_min hu (sub_upper (by push_cast;exact hr))

-- Pick the dyadic truncation on a binary search tree.
def truncIndex (Y V : ℕ) : ℕ :=
  if Y >>> 5 ≤ V then
    if Y >>> 2 ≤ V then
      if Y >>> 1 ≤ V then 0 else 1
    else if Y >>> 3 ≤ V then 2 else if Y >>> 4 ≤ V then 3 else 4
  else
    if Y >>> 8 ≤ V then
      if Y >>> 6 ≤ V then 5 else if Y >>> 7 ≤ V then 6 else 7
    else if Y >>> 9 ≤ V then 8 else if Y >>> 10 ≤ V then 9 else 10

def center (Y : ℕ) := (Y*7721)/8000
def errNumer (j : ℕ) := min (100*j+109) (82*j+163)
def cutError (Y V j : ℕ) := (19*(Y >>> j)+18*(errNumer j*V/100))/17 + 5

def startBox (Y V : ℕ) : Box :=
  let x := cutError Y V (truncIndex Y V)
  ⟨center Y-x,center Y+x⟩

lemma center_bounds (Y : ℕ) :
    center Y ≤ (Y:ℝ)*(7721/8000) ∧ (Y:ℝ)*(7721/8000) ≤ center Y + 1 := by
  have h₀ : center Y * 8000 ≤ Y*7721 := Nat.div_mul_le_self _ _
  have h₁ : Y*7721 ≤ (center Y+1)*8000 := by
    rw [Nat.add_mul,one_mul,center];exact (Nat.lt_div_mul_add (by decide : 0 < 8000)).le
  have h₂ : (center Y:ℝ)*8000 ≤ (Y:ℝ)*7721 := by exact_mod_cast h₀
  have h₃ : (Y:ℝ)*7721 ≤ ((center Y:ℝ)+1)*8000 := by exact_mod_cast h₁
  constructor <;> linarith only [h₂,h₃]

lemma drift_ub (t V : ℕ) :
    drift t * V ≤ ((errNumer t*V/100:ℕ):ℝ) + 1 := by
  have ht : drift t = (errNumer t:ℝ)/100 := by
    simp only [drift,errNumer,Nat.cast_min,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      ← min_div_div_right (by norm_num : (0:ℝ) ≤ 100)]
    congr 1 <;> ring
  rw [ht]
  have h₀ : errNumer t*V ≤ (errNumer t*V/100+1)*100 := by omega
  have h₁ : (errNumer t:ℝ)*V ≤ (((errNumer t*V/100:ℕ):ℝ)+1)*100 := by exact_mod_cast h₀
  linarith only [h₁]

lemma cut_le (t : ℕ)
    (h : ∀ j : ℕ, x ≤ (19*((Y:ℝ)/2^j)+18*drift j*V)/17) :
    x + 1 ≤ (cutError Y V t:ℝ) := by
  rw [cutError,Nat.shiftRight_eq_div_pow]
  have hu : (Y:ℝ)/2^t < ((Y/2^t:ℕ):ℝ)+1 := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast (show Y < (Y/2^t+1)*2^t by
      rw [Nat.add_mul,Nat.one_mul,mul_comm (Y / _)]
      have := Nat.mod_add_div Y (2^t)
      have := Nat.mod_lt Y (Nat.two_pow_pos t)
      omega)
  have hh : 19*(Y/2^t)+18*(errNumer t*V/100) ≤
      ((19*(Y/2^t)+18*(errNumer t*V/100))/17+1)*17 := by omega
  have hh' : 19*((Y/2^t:ℕ):ℝ)+18*((errNumer t*V/100:ℕ):ℝ) ≤
      ((((19*(Y/2^t)+18*(errNumer t*V/100))/17:ℕ):ℝ)+1)*17 := by exact_mod_cast hh
  simp only [Nat.cast_add,Nat.cast_ofNat]
  linarith only [h t,hu,drift_ub t V,hh']

variable {M : ℕ} {X : ℝ} {S : Sample M X} {f g : ℕ → ℝ}

def Range (S : Sample M X) (f : ℕ → ℝ) (q : ℕ) (T : ℝ) (a : Box) :=
  ∀ r, a.Holds (T*load S q r f)

lemma load_nonneg (S : Sample M X) (q r : ℕ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ load S q r f :=
  sum_nonneg (s := cell M q r) fun i _ => mul_nonneg (S.nonneg i) (hf i)

lemma start_range (S : Sample M X) (l : Lanes) (hq : 0 < q) (hc : q.Coprime 2)
    (hT : 0 ≤ T) (he : T*(X/q) = 2*Y) (hV : T ≤ V) :
    Range S (shade l) q T (startBox Y V) := by
  intro r
  have hh : |T*load S q r (shade l)-(Y:ℝ)*(7721/8000)| + 1 ≤ cutError Y V (truncIndex Y V) := by
    apply cut_le
    intro j
    rw [show T*load S q r (shade l)-(Y:ℝ)*(7721/8000) =
      T*(load S q r (shade l)-X/q*(7721/8000)/2) by
        linear_combination he*7721/16000,abs_mul,abs_of_nonneg hT]
    apply (mul_le_mul_of_nonneg_left (weighted_shade S l r j hq hc) hT).trans
    rw [show T*((19*(X/q/2^j)/2 + 18*drift j)/17) = (19*((Y:ℝ)/2^j)+18*drift j*T)/17 by
      rw [show (Y:ℝ)=T*(X/q)/2 by linarith];ring]
    linarith only [mul_le_mul_of_nonneg_left hV (drift_pos j)]
  have hb := center_bounds Y
  constructor
  · apply sub_lower (mul_nonneg hT (load_nonneg _ _ _ (fun i => (shade_range l i).1)))
    linarith only [hb,hh,neg_le_abs (T*load S q r (shade l)-(Y:ℝ)*(7721/8000))]
  · change _ ≤ ((center Y+cutError Y V (truncIndex Y V):ℕ):ℝ)
    rw [Nat.cast_add]
    linarith only [hb,hh,le_abs_self (T*load S q r (shade l)-(Y:ℝ)*(7721/8000))]

end Polygonal456.Sieve
end

section
/-! Adding a prime to the progression sieve. -/

noncomputable section
namespace Polygonal456.Sieve
open Finset

variable {M p N q : ℕ} {X T : ℝ} {S : Sample M X}
  {f g : ℕ → ℝ} {a b c : Box}

lemma load_le (S : Sample M X) (q r : ℕ) (hT : 0 ≤ T) (hh : ∀ i, f i ≤ g i) :
    T*load S q r f ≤ T*load S q r g := by
  apply mul_le_mul_of_nonneg_left _ hT
  exact mono fun i _ => mul_le_mul_of_nonneg_left (hh i) (S.nonneg i)

lemma Range.restrict (h : Range S f (q*p) T a) (hc : q.Coprime p) (r s : ℕ) :
    a.Holds (T*load S q r (fun i => hit p s i * f i)) := by
  rw [load_hit _ _ _ hc]
  exact h _

lemma Range.group (h : Range S f (q*p^2) T c) (hc : q.Coprime p) (r : ℕ)
    (s : Finset ℕ) :
    let z := T*load S q r (fun i => (∑ j ∈ s, hit (p^2) (p*j) i) * f i)
    s.card*(c.lo:ℝ) ≤ z ∧ z ≤ s.card*(c.hi:ℝ) := by
  let F (j : ℕ) := T*load S q r (fun i => hit (p^2) (p*j) i * f i)
  have he : T*load S q r (fun i => (∑ j ∈ s, hit (p^2) (p*j) i) * f i) =
      ∑ j ∈ s,F j := by
    unfold F load mass
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
  dsimp only
  rw [he,← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const]
  exact ⟨sum_le_sum fun j _ => (h.restrict (hc.pow_right 2) r (p*j)).1,
    sum_le_sum fun j _ => (h.restrict (hc.pow_right 2) r (p*j)).2⟩

lemma sieve_step (hT : 0 ≤ T) (hf : ∀ i, 0 ≤ f i) (hg : Pattern N p g)
    (hc : q.Coprime p) (ha : Range S f q T a) (hb : Range S f (q*p) T b)
    (hd : Range S f (q*p^2) T c) :
    Range S (fun i => g i * f i) q (multiplier N p*T) (combine p a b c) := by
  intro r
  have hu := ha r
  have hx := hb.restrict hc r 0
  have hz := mul_nonneg hT (load_nonneg S q r (fun i => mul_nonneg (hg.nonneg i) (hf i)))
  rw [mul_assoc,multiplier]
  by_cases hp : p ∣ N
  · rw [ite_eq_left hp]
    obtain ⟨hl,s,hcard,hg'⟩ := hg.common hp
    have he : T*load S q r (fun i => g i*f i) =
        T*load S q r f - T*load S q r (fun i => hit p 0 i*f i) +
        2*(T*load S q r (fun i => (∑ j ∈ s, hit (p^2) (p*j) i)*f i)) := by
      simp only [load,mass,hg',add_mul,sub_mul,one_mul,mul_add,mul_sub,
        sum_add_distrib,sum_sub_distrib,mul_assoc]
      simp only [mul_left_comm (S.w _) (2:ℝ), ← mul_sum,mul_left_comm (2:ℝ) T]
    have high : T*load S q r (fun i => g i*f i) ≤
        T*load S q r f + T*load S q r (fun i => hit p 0 i*f i) := by
      have h := load_le S q r hT (fun i => mul_le_mul_of_nonneg_right (hl i) (hf i))
      simpa only [load,mass,add_mul,one_mul,mul_add,sum_add_distrib] using h
    have hy := hd.group hc r s
    dsimp only at hy
    rw [hcard,Nat.cast_add,Nat.cast_one] at hy
    apply combine_ram hz (high.trans (add_le_add hu.2 hx.2))
    · linarith only [hu.1,hx.2,hy.1,he]
    · linarith only [hu.2,hx.1,hy.2,he]
  · rw [ite_eq_right hp]
    obtain ⟨hl,s,hg'⟩ := hg.inert hp
    have hv := hb.restrict hc r s
    have hw := hd.restrict (hc.pow_right 2) r 0
    have ht := hd.restrict (hc.pow_right 2) r s
    have he : T*load S q r (fun i => g i*f i) =
        T*load S q r f - T*load S q r (fun i => hit p 0 i*f i) -
        T*load S q r (fun i => hit p s i*f i) +
        T*load S q r (fun i => hit (p^2) 0 i*f i) +
        T*load S q r (fun i => hit (p^2) s i*f i) := by
      simp only [load,mass,hg',add_mul,sub_mul,one_mul,mul_add,mul_sub,
        sum_add_distrib,sum_sub_distrib]
    have high := (load_le S q r hT (fun i => mul_le_of_le_one_left (hf i) (hl i))).trans hu.2
    apply combine_inert hz high
    · linarith only [hu.1,hx.2,hv.2,hw.1,ht.1,he]
    · linarith only [hu.2,hx.1,hv.1,hw.2,ht.2,he]

end Polygonal456.Sieve
end
end

section
/-! An integer recursion controlling all the progressions left after
sieving by a fixed finite list of primes. -/

namespace Polygonal456.Sieve
open Polygonal456.Frame Finset

def scale (N : ℕ) : List ℕ → ℕ
  | [] => 1
  | p::l => multiplier N p * scale N l

def box : List ℕ → ℕ → ℕ → Box
  | [], Y, V => startBox Y V
  | p::l, Y, V =>
    combine p (box l Y V) (box l (Y/p) V) (box l (Y/p^2) V)

inductive Sieved (N : ℕ) : List ℕ → (ℕ → ℝ) → Prop where
  | start (lanes : Lanes) : Sieved N [] (shade lanes)
  | step {l : List ℕ} {p : ℕ} {f g : ℕ → ℝ} (hp : 0 < p)
    (hc : p.Coprime (2*l.prod)) (h : Sieved N l f) (hg : Pattern N p g) :
      Sieved N (p::l) (fun i => g i * f i)

variable {N M p q V Y : ℕ} {l : List ℕ} {X T : ℝ} {f g : ℕ → ℝ}

lemma Sieved.nonneg (h : Sieved N l f) (i : ℕ) : 0 ≤ f i := by
  induction h with
  | start lanes => exact (shade_range lanes i).1
  | step _ _ _ hg ih => exact mul_nonneg (hg.nonneg i) ih

lemma subscale (hp : 0 < p) (hy : p ∣ Y) (hq : 0 < q) (he : T*(X/q) = 2*Y) :
    T*(X/((q*p:ℕ):ℝ)) = 2*((Y/p:ℕ):ℝ) := by
  rw [Nat.cast_mul]
  apply mul_right_cancel₀ (show (p:ℝ) ≠ 0 by positivity)
  rw [mul_assoc T,show X/((q:ℝ)*p)*p = X/q by field_simp,he,
    mul_assoc (2:ℝ),← Nat.cast_mul,Nat.div_mul_cancel hy]

lemma bound_sieve (h : Sieved N l f) (S : Sample M X)
    (hq : 0 < q) (hc : q.Coprime (2*l.prod)) (hT : 0 ≤ T) (hV : T ≤ V)
    (hy : l.prod^2 ∣ Y) (he : T*(X/q) = 2*Y) :
    Range S f q ((scale N l:ℝ)*T) (box l Y V) := by
  induction h generalizing q Y with
  | start lanes =>
    rw [scale,box,Nat.cast_one,one_mul]
    rw [List.prod_nil,mul_one] at hc
    exact start_range S lanes hq hc hT he hV
  | @step l p f g hp hpl hf hg ih =>
    rw [List.prod_cons,mul_pow] at hy
    rw [List.prod_cons,mul_left_comm] at hc
    have hqp := (Nat.coprime_mul_iff_right.mp hc).1
    have hql := (Nat.coprime_mul_iff_right.mp hc).2
    have h' (a : ℕ) (ha : 0 < a) (ha' : a ∣ p^2) :
        Range S f (q*a) ((scale N l:ℝ)*T) (box l (Y/a) V) := by
      have hm := (show p^2 ∣ Y from (dvd_mul_right _ _).trans hy)
      refine ih (mul_pos hq ha) (hql.mul_left ((hpl.pow_left 2).of_dvd_left ha')) ?_
        (subscale ha (ha'.trans hm) hq he)
      rw [Nat.dvd_div_iff_mul_dvd (ha'.trans hm)]
      exact (mul_dvd_mul_right ha' _).trans hy
    rw [scale,Nat.cast_mul,mul_assoc,box]
    exact sieve_step (by positivity) hf.nonneg hg hqp (ih hq hql ((dvd_mul_left _ _).trans hy) he)
      (h' p hp (dvd_pow_self _ (by decide))) (h' (p^2) (pow_pos hp 2) dvd_rfl)

inductive Clean (N C : ℕ) : List ℕ → Prop where
  | start : Clean N C []
  | step {l : List ℕ} {p : ℕ} (hp : p.Prime) (hc : p.Coprime (2*l.prod))
    (hC : p.Coprime C) (hn : NoSplit N p) (h : Clean N C l) : Clean N C (p::l)

lemma majorant {C : ℕ} (hs : Squarefree N) (h : Clean N C l) (lanes : Lanes) :
    ∃ f, Sieved N l f ∧ ∀ d z, z+C*d=N →
      shade lanes d * ∏ p ∈ l.toFinset,(toll z (C*d) p:ℝ) ≤ f d := by
  induction h with
  | start => exact ⟨_,Sieved.start lanes,fun _ _ _ => by simp⟩
  | @step l p hp hc hC hn h ih =>
    obtain ⟨f,hf,hf'⟩ := ih
    obtain ⟨g,hg,hg'⟩ := pattern_exists hp hC hn hs
    have hn' : p ∉ l.toFinset := by
      intro ht
      have hd := List.dvd_prod (List.mem_toFinset.mp ht)
      exact hp.coprime_iff_not_dvd.mp hc (dvd_mul_of_dvd_right hd _)
    refine ⟨_,Sieved.step hp.pos hc hf hg,?_⟩
    intro d z he
    rw [List.toFinset_cons,prod_insert hn',mul_left_comm]
    exact mul_le_mul (hg' d z he) (hf' d z he)
      (mul_nonneg (shade_range _ _).1 (by positivity)) (hg.nonneg d)

end Polygonal456.Sieve
end

section
/-! Separate the small and large prime estimates. -/

noncomputable section
namespace Polygonal456.Sieve
open Polygonal456.Frame Finset Real
open scoped Classical

structure Tariff (N C : ℕ) (l : List ℕ) (P : Finset ℕ) (L ρ B : ℝ) (F : ℕ → ℝ) : Prop where
  pos : 0 < L
  nonneg : 0 ≤ ρ
  base : 16 ≤ B
  save_log : L ≤ 17*log B
  save_rate : 1 ≤ 17*ρ
  cop : ∀ p : ℕ, p.Prime → 3 < p → p.Coprime C
  mem : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ l
  finite : ∀ p ∉ P, F p = 0
  charge : ∀ p : ℕ, p.Prime → 3 < p → p ∉ l → Admissible N p L ρ B (F p)

variable {N C p h d M : ℕ} {l : List ℕ} {P : Finset ℕ} {L ρ B U : ℝ} {F : ℕ → ℝ}

lemma Tariff.pos_fee (z : Tariff N C l P L ρ B F) {p} (hp : p ∈ P) : 0 ≤ F p :=
  (z.charge p (z.mem _ hp).1 (z.mem _ hp).2.1 (z.mem _ hp).2.2).pos

lemma pad_places (hc : Clean N C l) (h3 : 3 ∣ C) (hh : 0 < h) (hd : 0 < d) :
    (price h d:ℝ) =
    (∏ p ∈ l.toFinset,(toll h d p:ℝ)) * ∏ p ∈ places h d \ l.toFinset,(toll h d p:ℝ) := by
  have hl (p) (hp : p ∈ l.toFinset) : Nat.Prime p ∧ 3 < p := by
    induction hc with
    | start => simp at hp
    | @step l q hq h₁ h₂ h₃ h₄ ih =>
      rw [List.toFinset_cons,mem_insert] at hp
      rcases hp with rfl|hp
      · have ht := hq.two_le
        have hn := hq.coprime_iff_not_dvd.mp h₁
        have hne : p ≠ 2 := by rintro rfl; exact hn (dvd_mul_right _ _)
        have hne' : p ≠ 3 := fun he => hq.coprime_iff_not_dvd.mp h₂ (he.symm ▸ h3)
        exact ⟨hq,by omega⟩
      · exact ih hp
  unfold price
  rw [Nat.cast_prod]
  have hs : l.toFinset ⊆ places h d ∪ l.toFinset := subset_union_right
  rw [← union_sdiff_right, mul_comm,prod_sdiff hs]
  apply prod_subset subset_union_left
  intro p hp hn
  have hp' := hl p ((mem_union.mp hp).resolve_left hn)
  have hx : ¬p ∣ h*d := fun t => hn (mem_places.mpr ⟨⟨hp'.1,t,by positivity⟩,hp'.2⟩)
  have hv : ¬p ∣ h := fun t => hx (dvd_mul_of_dvd_left t _)
  have hw : ¬p ∣ d := fun t => hx (dvd_mul_of_dvd_right t _)
  simp [toll,hv,hw,Nat.factorization_eq_zero_of_not_dvd hv,Nat.factorization_eq_zero_of_not_dvd hw]
  
def factor (N C d : ℕ) (P : Finset ℕ) (B : ℝ) (F : ℕ → ℝ) :=
  B + ∑ p ∈ P,fee N C d p (F p)

lemma logPart_pos (a p : ℕ) : 0 ≤ logPart a p := by
  by_cases hp : p = 0
  · simp [hp,logPart]
  exact mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp))

lemma massLog_pos (d : ℕ) : 0 ≤ massLog d :=
  (add_nonneg) (logPart_pos d 2) (logPart_pos d 3)

lemma remainder_log {s : Finset ℕ} (hh : 0 < h) (hd : 0 < d)
    (hl : ∀ p ∈ s, 3 < p) (hdv : s ⊆ (h*d).primeFactors) :
    (∑ p ∈ s,logPart (h*d) p) + massLog d ≤ log (h*d:ℕ) := by
  let u := insert 2 (insert 3 (h*d).primeFactors)
  have hu : ∑ p ∈ u,logPart (h*d) p = log (h*d:ℕ) := by
    rw [← parts_log (mul_pos hh hd)]
    symm
    apply sum_subset (show (h*d).primeFactors ⊆ u from
      fun p hp => mem_insert_of_mem (mem_insert_of_mem hp))
    intro p hp hn
    have hne : ¬p ∣ h*d := by
      have hq : Nat.Prime p := by
        simp only [u,mem_insert] at hp
        rcases hp with rfl|rfl|ht
        · decide
        · decide
        · exact Nat.prime_of_mem_primeFactors ht
      intro hdiv
      exact hn (Nat.mem_primeFactors.mpr ⟨hq,hdiv,by positivity⟩)
    simp [logPart,Nat.factorization_eq_zero_of_not_dvd hne]
  have h₂ : 2 ∉ s := fun hp => (by decide : ¬((3:ℕ)<2)) (hl 2 hp)
  have h₃ : 3 ∉ s := fun hp => lt_irrefl _ (hl 3 hp)
  have hv := sum_le_sum_of_subset_of_nonneg
    (show insert 2 (insert 3 s) ⊆ u from insert_subset_insert 2 (insert_subset_insert 3 hdv))
    (fun p _ _ => logPart_pos (h*d) p)
  rw [hu,sum_insert (by simp [h₂]),sum_insert h₃] at hv
  have he (p : ℕ) : logPart d p ≤ logPart (h*d) p := by
    rw [logPart,logPart,Nat.factorization_mul hh.ne' hd.ne',Finsupp.add_apply,Nat.cast_add,add_mul]
    exact le_add_of_nonneg_left (logPart_pos h p)
  have hf : massLog d = logPart d 2 + logPart d 3 := by norm_num [massLog,logPart]
  rw [hf]
  linarith only [hv,he 2,he 3]

lemma Tariff.product (z : Tariff N C l P L ρ B F)
    (hC : 0 < C) (hh : 0 < h) (hd : 0 < d) (he : h+C*d=N)
    {X : ℝ} (hX : 100 ≤ X) (hbX : (d:ℝ) ≤ 4*X)
    (hu : L ≤ U) (hx : log (h*d:ℕ) + log (4*X/d) ≤ U) :
    let A := ∏ p ∈ places h (C*d) \ l.toFinset,(toll h (C*d) p:ℝ)
    A ≤ growth L ρ U * ratio * (savings d * tilt X d) * factor N C d P B F ∧ A ≤ exp (ρ*U) * ratio * (savings d * tilt X d) := by
  let s := places h (C*d) \ l.toFinset
  have h' (p) (hp : p ∈ s) :
      p.Prime ∧ 3 < p ∧ p ∣ h*(C*d) ∧ p ∉ l := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨⟨h₃,h₄,_⟩,h₅⟩ := mem_places.mp h₁
    exact ⟨h₃,h₅,h₄,fun j => h₂ (List.mem_toFinset.mpr j)⟩
  have hv (p) (hp : p ∈ s) :
      Local L ρ B (logPart (h*d) p) (fee N C d p (F p)) (toll h (C*d) p) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h' p hp
    exact local_fee h₁ (z.cop p h₁ h₂) hC hh hd he h₃ z.pos z.nonneg z.base (z.charge _ h₁ h₂ h₄)
  have hdX : 0 ≤ log (4*X/d) := log_nonneg ((one_le_div (by positivity)).mpr hbX)
  have ht : ∑ p ∈ s,logPart (h*d) p ≤ U-(massLog d+log (4*X/d)) := by
    apply le_sub_iff_add_le.mpr
    rw [← add_assoc]
    apply le_trans _ hx
    apply add_le_add_left
    apply remainder_log hh hd (fun p hp => (h' p hp).2.1)
    intro p hp
    obtain ⟨h₁,h₂,h₃,_⟩ := h' p hp
    exact Nat.mem_primeFactors.mpr ⟨h₁,h₁.dvd_mul.mpr
      ((h₁.dvd_mul.mp h₃).imp_right (z.cop p h₁ h₂).dvd_of_dvd_mul_left),by positivity⟩
  have hb := z.base
  have H := combine_product z.pos z.nonneg (by linarith : 1 ≤ B) hu
    (add_nonneg (massLog_pos d) hdX) z.save_log z.save_rate hv ht (by intros;positivity)
  refine ⟨H.1.trans (mul_le_mul (rebate _ hX hd) (add_le_add_right ?_ _) ?_
    (mul_nonneg (mul_nonneg (exp_pos _).le ratio_pos.le)
      (mul_nonneg (savings_pos _) (tilt_positive (by linarith : 0 < X) hd).le))),H.2.trans (rebate _ hX hd)⟩
  · apply le_trans (le_of_eq (sum_subset (inter_subset_left (s₁:=s) (s₂:=P)) ?_).symm)
    · apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      exact fun p hp _ => fee_nonneg _ _ _ _ (z.pos_fee hp)
    · intro p hp hn
      have := z.finite p (fun h => hn (mem_inter.mpr ⟨hp,h⟩))
      simp [this,fee]
  · exact add_nonneg (by linarith) (sum_nonneg fun p hp => (hv p hp).fee)

end Polygonal456.Sieve
end
end

section
/-! Normalize the estimates for arithmetic progressions to a lower
bound on the mean length. The same integer table works for all
longer samples, and for all moduli in an interval. -/

noncomputable section
namespace Polygonal456.Sieve
open Finset

def peak : List ℕ → ℕ
  | [] => 1
  | p::l => (max (lowerWeight p) (upperWeight p)) * peak l

def discount (N : ℕ) (l : List ℕ) := (scale N l:ℝ) / peak l

def trips (s : Finset ℕ) (d : ℕ) := ∑ e ∈ s,factor3 e * hit (3^e) 0 d

def table (l : List ℕ) (s : Finset ℕ) (Y V : ℕ) :=
  ∑ e ∈ s,(coupon3 e * (box l (Y/3^e) V).hi / 1000 + 1)

def Rate (l : List ℕ) (s : Finset ℕ) (Y V : ℕ) (R : ℝ) :=
  (table l s Y V:ℝ) ≤ 2*Y*peak l*R

variable {l : List ℕ} {N M q Y V : ℕ} {X R : ℝ} {s : Finset ℕ} {f : ℕ → ℝ}

lemma peak_pos (l : List ℕ) : 0 < peak l := by
  induction l with
  | nil => decide
  | cons p l ih => exact mul_pos (lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ (upperWeight p))) ih

lemma scale_range (N : ℕ) (l : List ℕ) : 0 < scale N l ∧ scale N l ≤ peak l := by
  induction l with
  | nil => exact ⟨zero_lt_one,le_rfl⟩
  | cons p l ih =>
    have h : 0 < multiplier N p ∧ multiplier N p ≤ max (lowerWeight p) (upperWeight p) := by
      unfold multiplier lowerWeight upperWeight
      split
      · have := sq_nonneg ((p:ℤ)-1)
        have : 2*p+1 ≤ p^2+2 := by exact_mod_cast (show 2*(p:ℤ)+1 ≤ p^2+2 by nlinarith)
        by_cases hp : p=0
        · subst p;decide
        · omega
      · exact ⟨by omega,le_max_right _ _⟩
    exact ⟨mul_pos h.1 ih.1,Nat.mul_le_mul h.2 ih.2⟩

lemma discount_range (N : ℕ) (l : List ℕ) : 0 < discount N l ∧ discount N l ≤ 1 := by
  have hp : 0 < (peak l:ℝ) := by exact_mod_cast peak_pos l
  have ht := scale_range N l
  exact ⟨div_pos (by exact_mod_cast ht.1) hp,(div_le_one hp).mpr (by exact_mod_cast ht.2)⟩

lemma trips_pos (s : Finset ℕ) (d : ℕ) : 0 ≤ trips s d := by
  apply sum_nonneg
  intro i _
  apply mul_nonneg (range3 _).1
  unfold hit
  split <;> norm_num

lemma quote_rate (e n : ℕ) :
    factor3 e*n ≤ ((coupon3 e * n / 1000 + 1:ℕ):ℝ) := by
  have h : coupon3 e * n ≤ (coupon3 e * n / 1000 + 1) * 1000 := by
    rw [Nat.add_mul,one_mul];exact (Nat.lt_div_mul_add (by decide : 0 < 1000)).le
  have ht : (coupon3 e:ℝ)*n ≤ ((coupon3 e * n / 1000 + 1:ℕ):ℝ)*1000 := by exact_mod_cast h
  unfold factor3
  linarith only [ht]

lemma Rate.bound (h : Rate l s Y V R) (S : Sample M X)
    (hf : Sieved N l f) (hX : 0 < X) (hy : 0 < Y)
    (hv : (2:ℝ)*Y*q ≤ V*X) (hd : ∀ e ∈ s,3^e*l.prod^2 ∣ Y)
    (ht : Nat.Coprime 3 (2*l.prod)) (hq : 0 < q)
    (hc : q.Coprime (2*l.prod)) (h3 : q.Coprime 3) (r : ℕ) :
    discount N l*q*load S q r (fun i => trips s i * f i) ≤ X*R := by
  let T := 2*(Y:ℝ)*q/X
  have hp := peak_pos l
  have hT : 0 ≤ T := by unfold T;positivity
  have hV : T ≤ V := (div_le_iff₀ hX).mpr hv
  have he : T*(X/q) = 2*Y := by unfold T;field_simp
  have H (e : ℕ) (hh : e ∈ s) : (scale N l:ℝ)*T*
      load S q r (fun i => hit (3^e) 0 i*f i) ≤ (box l (Y/3^e) V).hi := by
    have h₁ : 3^e ∣ Y := (dvd_mul_right _ _).trans (hd e hh)
    have h₂ := bound_sieve hf S (mul_pos hq (pow_pos (by decide : 0<3) e))
      (hc.mul_left (ht.pow_left e)) hT hV
      ((Nat.dvd_div_iff_mul_dvd h₁).mpr (hd e hh))
      (subscale (by positivity) h₁ hq he)
    rw [load_hit S _ _ (h3.pow_right e)]
    exact (h₂ _).2
  have H' (e : ℕ) (hh : e ∈ s) : (scale N l:ℝ)*T*
      load S q r (fun i => factor3 e * hit (3^e) 0 i*f i) ≤
        ((coupon3 e*(box l (Y/3^e) V).hi/1000+1:ℕ):ℝ) := by
    apply le_trans _ (quote_rate e _)
    apply le_trans _ (mul_le_mul_of_nonneg_left (H e hh) (range3 _).1)
    unfold load mass
    simp only [mul_sum]
    exact le_of_eq (sum_congr rfl (fun _ _ => by ring))
  have hu := sum_le_sum H'
  have hj : (scale N l:ℝ)*T*load S q r (fun i => trips s i * f i) ≤ (table l s Y V:ℝ) := by
    unfold table
    rw [Nat.cast_sum]
    simp only [trips,load,mass,sum_mul,mul_sum] at hu ⊢
    rw [sum_comm]
    exact hu
  have hd' := hj.trans h
  have h₂ := (show 0 < (2:ℝ)*Y*peak l/X by positivity)
  apply le_of_mul_le_mul_left _ h₂
  unfold discount
  unfold T at hd'
  convert hd' using 1 <;> field_simp

end Polygonal456.Sieve
end
end

section
/-! Count the possible positions of the first disagreement by
progressions modulo powers of three, with a geometric tail. -/

noncomputable section
namespace Polygonal456.Sieve
open Finset

variable {N M J R d q : ℕ} {X : ℝ} {f : ℕ → ℝ} {l : List ℕ}

lemma Sieved.upper (h : Sieved N l f) (i : ℕ) : f i ≤ (2:ℝ)^l.length := by
  induction h with
  | start lanes => simpa using (shade_range lanes i).2
  | @step l p f g _ _ h hg ih =>
    have ht : g i ≤ 2 := by
      by_cases hp : p ∣ N
      · apply ((hg.common hp).1 i).trans
        unfold hit;split <;> norm_num
      · exact ((hg.inert hp).1 i).trans (by norm_num)
    rw [List.length_cons,pow_succ']
    exact mul_le_mul ht ih (h.nonneg i) (by norm_num)

lemma trips_count (hd : 0 < d) (hm : d ≤ M) (hj : J ≤ R) :
    ((d.factorization 3:ℝ)+1)*ternaryFactor (d.factorization 3) ≤
      trips (range J) d + trips (Ico J R) d + trips (Ico R (R+M+1)) d := by
  let v := d.factorization 3
  have hv : v < R+M+1 := by
    have h := Nat.le_of_dvd hd (Nat.prime_three.pow_dvd_iff_le_factorization hd.ne' |>.mpr
      (le_refl v))
    have : v < 3^v := Nat.lt_pow_self (by decide)
    omega
  apply (rate3 _).trans
  have hu : ∑ e ∈ range (v+1),factor3 e * hit (3^e) 0 d = ∑ e ∈ range (v+1),factor3 e := by
    apply sum_congr rfl
    intro i hi
    rw [hit,ite_eq_left (Nat.modEq_zero_iff_dvd.mpr ((Nat.prime_three.pow_dvd_iff_le_factorization hd.ne').mpr
      (Nat.le_of_lt_succ (mem_range.mp hi)))),mul_one]
  unfold trips
  rw [← hu,sum_range_add_sum_Ico _ hj,sum_range_add_sum_Ico _ (by omega : R ≤ R+M+1)]
  apply sum_le_sum_of_subset_of_nonneg (range_mono hv)
  intro i _ _
  apply mul_nonneg (range3 _).1
  unfold hit
  split <;> norm_num

lemma card_zero (M : ℕ) (hq : 0 < q) : ((cell M q 0).card:ℝ) ≤ M/(q:ℝ) := by
  have hl : (cell M q 0).card ≤ M/q := by
    rw [show M/q = (Ioc 0 (M/q)).card by simp]
    refine card_le_card_of_injOn (fun i => i/q) ?_ ?_
    · intro i hi
      obtain ⟨ha,hb,hc⟩ := mem_cell.mp hi
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha (Nat.modEq_zero_iff_dvd.mp hc)) hq,
        Nat.div_le_div_right hb⟩
    · intro i hi j hj he
      change i/q=j/q at he
      have hh (x) (hx : x ∈ cell M q 0) := Nat.div_mul_cancel
        (Nat.modEq_zero_iff_dvd.mp (mem_cell.mp hx).2.2)
      exact (hh i hi).symm.trans (by rw [he,hh j hj])
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_trans (Nat.mul_le_mul_right q hl) (Nat.div_mul_le_self M q))

lemma one_tail (S : Sample M X) (hf : Sieved N l f) (e : ℕ) :
    ∑ i ∈ Ioc 0 M,S.w i * (factor3 e * hit (3^e) 0 i*f i) ≤ (M:ℝ)/3^e * 2^l.length := by
  apply le_trans (b:=∑ i ∈ Ioc 0 M,S.w i*(hit (3^e) 0 i*f i))
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (S.nonneg _)
    apply mul_le_mul_of_nonneg_right _ (hf.nonneg i)
    apply mul_le_of_le_one_left _ (range3 _).2
    unfold hit;split <;> norm_num
  simp only [hit,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,← sum_filter]
  change ∑ i ∈ cell M (3^e) 0, S.w i * f i ≤ _
  apply le_trans (b:=∑ _ ∈ cell M (3^e) 0, (2:ℝ)^l.length)
  · exact sum_le_sum fun i hi => (mul_le_of_le_one_left (hf.nonneg _)
      (S.bound i (mem_cell.mp hi).2.1)).trans (hf.upper i)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using card_zero M (pow_pos (by decide : 0<3) e))
      (by positivity)

lemma tail_sum (S : Sample M X) (hf : Sieved N l f) (hm : (M:ℝ) ≤ 4*X)
    (R K : ℕ) (hR : R ≤ K) :
    ∑ i ∈ Ioc 0 M,S.w i * (trips (Ico R K) i*f i) ≤ X*(6*2^l.length/3^R) := by
  simp only [trips,sum_mul,mul_sum]
  rw [sum_comm]
  apply (sum_le_sum (s:=Ico R K) fun e _ => one_tail S hf e).trans
  let g (e : ℕ) := ((M:ℝ)/3^e * 2^l.length)*(3/2)
  have he (e : ℕ) : (M:ℝ)/3^e * 2^l.length = g e - g (e+1) := by
    unfold g
    rw [pow_succ]
    ring
  simp_rw [he]
  have hh := sum_Ico_sub g hR
  rw [sum_sub_distrib] at hh ⊢
  rw [← neg_sub,hh,neg_sub]
  apply (sub_le_self _ (by unfold g; positivity)).trans
  unfold g
  apply le_trans (b:=(4*X)/3^R * 2^l.length * (3/2))
  · gcongr
  · exact le_of_eq (by ring)

end Polygonal456.Sieve
end
end

section
/-! Accumulate the estimates for the two residue classes at each
prime. -/

noncomputable section
namespace Polygonal456.Sieve
open Finset

variable {N C M q : ℕ} {l : List ℕ} {s P : Finset ℕ} {X B D R : ℝ}
    {f F A : ℕ → ℝ} {S : Sample M X}

def total (S : Sample M X) (f : ℕ → ℝ) := ∑ i ∈ Ioc 0 M,S.w i * f i

def Against (S : Sample M X) (f : ℕ → ℝ) (q : ℕ) (D R : ℝ) :=
  ∀ r, D * load S q r f ≤ X*R

lemma one_load (S : Sample M X) (f : ℕ → ℝ) : load S 1 0 f = total S f := by
  have h : cell M 1 0 = Ioc 0 M := by ext;simp [cell,Nat.ModEq];omega
  rw [load,mass,h,total]

lemma Against.one (h : Against S f 1 D R) : D * total S f ≤ X*R := by
  rw [← one_load]
  exact h 0

lemma Against.single (h : Against S f q D R) (r : ℕ) :
    D * total S (fun i => f i * hit q r i) ≤ X * R := by
  simpa only [total,hit,mul_ite,mul_zero,mul_one,← sum_filter,load,mass,cell] using h r

lemma Against.fee_bound (h : Against S f q D R) {w : ℝ} (hw : 0 ≤ w) (N C : ℕ) :
    D * total S (fun i => f i * fee N C i q w) ≤ X * (2*w*R) := by
  have he : total S (fun i => f i * fee N C i q w) =
      w * (total S (fun i => f i*hit q 0 i) + total S (fun i => f i*hit q (offset N C q) i)) := by
    unfold total
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold fee;ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (h.single 0) (h.single (offset N C q))) hw]

def mainCost (P : Finset ℕ) (B R : ℝ) (F A : ℕ → ℝ) :=
  B*R+∑ p ∈ P,2*F p*A p

lemma amount (ha : Against S f 1 D R) (hb : 0 ≤ B)
    (hf : ∀ p ∈ P,0 ≤ F p) (hp : ∀ p ∈ P, Against S f p D (A p)) (N C : ℕ) :
    D * total S (fun i => f i * factor N C i P B F) ≤ X * mainCost P B R F A := by
  have he : total S (fun i => f i * factor N C i P B F) =
      total S f * B + ∑ p ∈ P,total S (fun i => f i * fee N C i p (F p)) := by
    simp only [total,factor,mul_add,mul_sum,sum_mul,sum_add_distrib,mul_assoc]
    rw [sum_comm]
  rw [he,mainCost,mul_add,mul_add,mul_sum,mul_sum]
  apply add_le_add
  · linarith only [mul_le_mul_of_nonneg_right ha.one hb]
  · exact sum_le_sum fun p h => (hp _ h).fee_bound (hf _ h) _ _

end Polygonal456.Sieve
end
end

section
noncomputable section
namespace Polygonal456.Sieve
open Finset Real Polygonal456.Frame

variable {N C M d J R : ℕ} {l : List ℕ} {P : Finset ℕ} {L ρ B U X : ℝ}
    {f F : ℕ → ℝ} {S : Sample M X} {b : Lanes}

def piece (s : Finset ℕ) (f : ℕ → ℝ) (i : ℕ) := trips s i * f i

def weighted (N C : ℕ) (P : Finset ℕ) (B : ℝ) (F : ℕ → ℝ) (J : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  piece (range J) f i * factor N C i P B F

lemma point_charge (z : Tariff N C l P L ρ B F) (hc : Clean N C l) (hC : 0 < C) (h3 : 3 ∣ C)
    (hX : 100 ≤ X) (hM : (M:ℝ) ≤ 4*X)
    (hu : L ≤ U) (hx : log (N*(4*X):ℝ) ≤ U) (hm : C*M < N) (hj : J ≤ R)
    (hf : Sieved N l f)
    (hh : ∀ d h,h+C*d=N → shade b d * ∏ p ∈ l.toFinset,(toll h (C*d) p:ℝ) ≤ f d)
    (hd : d ∈ Ioc 0 M) :
    cost N C b d / tilt X d ≤ growth L ρ U * ratio * (weighted N C P B F J f d +
      exp (ρ*L) * (piece (Ico J R) f d + piece (Ico R (R+M+1)) f d)) := by
  obtain ⟨hd,hd'⟩ := mem_Ioc.mp hd
  let h := N-C*d
  have hh' : C*d < N := lt_of_le_of_lt (Nat.mul_le_mul_left _ hd') hm
  have hp : 0 < h := Nat.sub_pos_of_lt hh'
  have he : h+C*d=N := Nat.sub_add_cancel hh'.le
  let a := ∏ p ∈ places h (C*d) \ l.toFinset,(toll h (C*d) p:ℝ)
  have hv : 0 ≤ a := by unfold a;positivity
  have hx' : 0 < X := by linarith only [hX]
  have hu'' : log (h*d:ℕ) + log (4*X/d) ≤ U := by
    rw [← log_mul (by positivity) (by positivity),Nat.cast_mul,
      mul_assoc,mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
    exact (log_le_log (by positivity) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le N (C*d))) (by positivity))).trans hx
  have h₀ := z.product hC hp hd he hX ((Nat.cast_le.mpr hd').trans hM) hu hu''
  let a' := a / (savings d * tilt X d)
  have hu' : 0 < savings d * tilt X d :=
    mul_pos ((exp_pos _).trans_le (pay_savings d)) (tilt_positive hx' hd)
  have h' : a' ≤ growth L ρ U * ratio * factor N C d P B F := by
    apply (div_le_iff₀ hu').mpr
    rw [mul_right_comm]
    exact h₀.1
  have h₁ : a' ≤ growth L ρ U * ratio * exp (ρ*L) := by
    apply (div_le_iff₀ hu').mpr
    unfold growth
    rw [mul_right_comm (exp _) ratio,← exp_add,show ρ*(U-L)+ρ*L=ρ*U by ring]
    exact h₀.2
  have hs : shade b d * price h (C*d) / (savings d * tilt X d) ≤ f d * a' := by
    rw [pad_places hc h3 hp (mul_pos hC hd),← mul_assoc,show f d*a'= f d*a / (savings d * tilt X d) from
      (mul_div_assoc ..).symm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hh d h he) hv) hu'.le
  have h₂ : 0 ≤ shade b d * price h (C*d) / (savings d * tilt X d) :=
    div_nonneg (mul_nonneg (shade_range _ _).1 (by positivity)) hu'.le
  have hz : cost N C b d / tilt X d =
      (((d.factorization 3):ℝ)+1)*ternaryFactor (d.factorization 3) *
        (shade b d * price h (C*d) / (savings d * tilt X d)) := by
    rw [← mul_div_assoc,eq_div_iff hu'.ne',mul_comm (savings d),
      ← mul_assoc,div_mul_cancel₀ _ (tilt_positive hx' hd).ne']
    unfold cost shade savings h
    ring
  rw [hz]
  apply (mul_le_mul (trips_count hd hd' hj) hs h₂
    (add_nonneg (add_nonneg (trips_pos _ _) (trips_pos _ _)) (trips_pos _ _))).trans
  unfold weighted piece
  have h₃ := mul_le_mul_of_nonneg_left h' (mul_nonneg (trips_pos (range J) d) (hf.nonneg d))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg
    (add_nonneg (trips_pos (Ico J R) d) (trips_pos (Ico R (R+M+1)) d)) (hf.nonneg d))
  linarith only [h₃,h₄]

lemma charge_total (z : Tariff N C l P L ρ B F) (hc : Clean N C l) (hC : 0 < C) (h3 : 3 ∣ C)
    (hX : 100 ≤ X) (hM : (M:ℝ) ≤ 4*X)
    (hu : L ≤ U) (hx : log (N*(4*X):ℝ) ≤ U) (hm : C*M < N) (hj : J ≤ R)
    (hf : Sieved N l f)
    (hh : ∀ d h,h+C*d=N → shade b d * ∏ p ∈ l.toFinset,(toll h (C*d) p:ℝ) ≤ f d)
    (S : Sample M X) :
    total S (fun d => cost N C b d / tilt X d) ≤ growth L ρ U * ratio * (total S (weighted N C P B F J f) +
      exp (ρ*L) * (total S (piece (Ico J R) f)+total S (piece (Ico R (R+M+1)) f))) := by
  apply (sum_le_sum (s:=Ioc 0 M) fun i hi => mul_le_mul_of_nonneg_left
    (point_charge z hc hC h3 hX hM hu hx hm hj hf hh hi) (S.nonneg i)).trans
  apply le_of_eq
  unfold total
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

end Polygonal456.Sieve
end
end

section
/-! The mean divisor estimate. It remains to bound finite tables of
progressions and the prime sum in mainCost. -/

noncomputable section
namespace Polygonal456.Sieve
open Real Finset

variable {l : List ℕ} {P s : Finset ℕ} {N C M q J R Y V : ℕ} {U L ρ B X H W : ℝ}
    {S : Sample M X} {f F A : ℕ → ℝ}

def Normal (l : List ℕ) (s : Finset ℕ) (X : ℝ) (q : ℕ) (W : ℝ) : Prop :=
  ∀ {N M} {f : ℕ → ℝ}, Sieved N l f → ∀ S : Sample M X,
    Against S (piece s f) q (discount N l) W

lemma normal_rate (h : Rate l s Y V (q*W)) (hX : 0 < X) (hy : 0 < Y)
    (hv : (2:ℝ)*Y*q ≤ V*X) (hd : ∀ e ∈ s,3^e*l.prod^2 ∣ Y)
    (ht : Nat.Coprime 3 (2*l.prod)) (hq : 0 < q)
    (hc : q.Coprime (2*l.prod)) (h3 : q.Coprime 3) : Normal l s X q W := by
  intro N M f hf S r
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<q)
  rw [← mul_assoc,mul_comm (q:ℝ),mul_left_comm (q:ℝ) X]
  exact h.bound S hf hX hy hv hd ht hq hc h3 r

lemma Normal.weaken (h : Normal l s X q W) (hX : 0 ≤ X) (hh : W ≤ H) : Normal l s X q H := by
  intro N M f hf S r
  exact (h hf S r).trans (mul_le_mul_of_nonneg_left hh hX)

def allowance (l : List ℕ) (R : ℕ) (L ρ H : ℝ) := exp (ρ*L) * (H+6*2^l.length/3^R)

theorem invoice (hs : Squarefree N) (hc : Clean N C l) (z : Tariff N C l P L ρ B F)
    (hC : 0 < C) (h3 : 3 ∣ C)
    (hX : 100 ≤ X) (hu : L ≤ U) (hx : log (N*(4*X):ℝ) ≤ U) (hm : C*M < N) (hM : (M:ℝ) ≤ 4*X)
    (hj : J ≤ R)
    (hW : Normal l (range J) X 1 W) (hH : Normal l (Ico J R) X 1 H)
    (hA : ∀ p ∈ P, Normal l (range J) X p (A p)) :
    Budget N C M X
      (growth L ρ U * ratio * (mainCost P B W F A + allowance l R L ρ H) / discount N l) := by
  intro b S
  obtain ⟨f,hf,hh⟩ := majorant hs hc b
  have hp := discount_range N l
  have h₁ := charge_total z hc hC h3 hX hM hu hx hm hj hf hh S
  have h₂ := amount (hW hf S) (le_trans (by norm_num : (0:ℝ) ≤ 16) z.base)
    (fun p h => z.pos_fee h) (fun p h => hA p h hf S) N C
  have h₃ := (hH hf S).one
  have h₄ : discount N l*total S (piece (Ico R (R+M+1)) f) ≤ X*(6*2^l.length/3^R) := by
    apply (mul_le_of_le_one_left _ hp.2).trans (tail_sum S hf hM R _ (by omega))
    exact sum_nonneg fun i _ => mul_nonneg (S.nonneg i) (mul_nonneg (trips_pos _ _) (hf.nonneg i))
  rw [div_mul_eq_mul_div,le_div_iff₀ hp.1,mul_comm _ (discount N l)]
  apply (mul_le_mul_of_nonneg_left h₁ hp.1.le).trans
  unfold allowance
  change discount N l * total S (weighted N C P B F J f) ≤ _ at h₂
  have hg := mul_le_mul_of_nonneg_left (add_le_add h₂
    (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (exp_pos (ρ*L)).le)) (show 0 ≤ growth L ρ U * ratio from mul_nonneg (exp_pos _).le ratio_pos.le)
  linarith only [hg]

end Polygonal456.Sieve
end
end

section
/-! Integer certificates for the logarithmic inequalities in each
interval of primes. Powers certify both ends of the comparison. -/

noncomputable section
namespace Polygonal456.Sieve
open Real Finset

structure Spec where
  H : ℕ
  X : ℕ
  B : ℕ
  K : ℕ
  T : ℕ
  u : ℕ
  v : ℕ
  j : ℕ
  Y : ℕ

def Spec.ρ (z : Spec) : ℝ := z.u / (z.v:ℝ)
def Spec.L (z : Spec) := log z.H
abbrev Spec.Valid (z : Spec) := 1 < z.H ∧ 0 < z.X ∧ 16 ≤ z.B ∧ 0 < z.v ∧
  z.j ≤ 16 ∧ 17 ≤ z.Y ∧ 13 ≤ z.T ∧ z.H ≤ z.B^17 ∧ z.v ≤ 17*z.u

variable {z : Spec} {a n f p : ℕ} {r t B F : ℝ}

lemma Spec.Valid.pos (h : z.Valid) : 0 < z.L := log_pos (by exact_mod_cast h.1)

lemma Spec.Valid.base (h : z.Valid) : (16:ℝ) ≤ z.B := by exact_mod_cast h.2.2.1

lemma shrink (ht : 0 < t) (he : t ≤ r) (hb : 16 ≤ B) (hf : 0 ≤ F)
    (ha : Charge r B F) : Charge t B F := by
  let W := B + t*F
  have hp : B ≤ W := le_add_of_nonneg_right (by positivity)
  have hw : 0 < W := by linarith
  have hr := ht.trans_le he
  have hu := start_charge hr.le hb hw hf ha
  have hx := tangent_nonneg (show 1 ≤ B by linarith) hp
  apply le_of_mul_le_mul_left _ hr
  apply le_of_mul_le_mul_left _ hw
  have hy : W*log (B+t*F) = tangent W B + t*F := by unfold tangent W; ring
  rw [mul_left_comm W r (log _),hy]
  linarith only [mul_le_mul_of_nonneg_left hu ht.le,mul_le_mul_of_nonneg_right he hx]

abbrev feeTest (z : Spec) (a n f : ℕ) :=
  2^z.v ≤ a^z.u ∧ z.H^128 ≤ a^n ∧ n ≤ 12*128 ∧
  2^n*(128*10000)^128 ≤ (128*10000*z.B+n*f)^128

lemma test_charge (hz : z.Valid) (h : feeTest z a n f)
    (hp : a ≤ p) (hp' : 1 < p) :
    log 2 ≤ z.ρ*log p ∧ z.L ≤ 12*log p ∧
    Charge (z.L/log p) z.B ((f:ℝ)/10000) := by
  have ht : 0 < log (p:ℝ) := log_pos (by exact_mod_cast hp')
  have hv := hz.2.2.2.1
  have hb := hz.base
  have hb' : 0 < (z.B:ℝ) := by linarith
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hu : (2:ℝ)^z.v ≤ (p:ℝ)^z.u := by exact_mod_cast h₁.trans (Nat.pow_le_pow_left hp _)
  have hw : (z.H:ℝ)^128 ≤ (p:ℝ)^n := by exact_mod_cast h₂.trans (Nat.pow_le_pow_left hp _)
  have hu' := log_le_log (by positivity) hu
  have hj := hz.1
  have hw' := log_le_log (by positivity) hw
  rw [log_pow,log_pow] at hu' hw'
  have hh : z.L/log p ≤ (n:ℝ)/128 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    unfold Spec.L
    push_cast at hw'
    linarith
  refine ⟨?_,?_,shrink (div_pos hz.pos ht) hh hb (by positivity) ?_⟩
  · rw [Spec.ρ,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (log 2)]
    exact hu'
  · apply (div_le_iff₀ ht).mp
    exact hh.trans ((div_le_iff₀ (by norm_num : (0:ℝ)<128)).mpr (by exact_mod_cast h₃))
  have hw : (2:ℝ)^n*(128*10000)^128 ≤ (128*10000*(z.B:ℝ)+(n:ℝ)*f)^128 := by
    exact_mod_cast h₄
  have he : (2:ℝ)^n ≤ ((z.B:ℝ)+(n:ℝ)/128*(f/10000:ℝ))^128 := by
    rw [show (z.B:ℝ)+(n:ℝ)/128*(f/10000:ℝ) = (128*10000*z.B+(n:ℝ)*f)/(128*10000) by ring,
      div_pow,le_div_iff₀ (by positivity)]
    exact hw
  have hc := log_le_log (by positivity) he
  rw [log_pow,log_pow] at hc
  unfold Charge
  push_cast at hc
  linarith only [hc]

lemma test_charge_two (hz : z.Valid) (h : feeTest z (a^2) n f)
    (hp : a ≤ p) (hp' : 1 < p) :
    log 2 ≤ z.ρ*(2*log p) ∧ z.L ≤ 12*(2*log p) ∧
    Charge (z.L/(2*log p)) z.B (2*((f:ℝ)/20000)) := by
  have hh := test_charge hz h (Nat.pow_le_pow_left hp 2) (one_lt_pow₀ hp' (by decide))
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at hh
  rw [show 2*((f:ℝ)/20000) = f/10000 by ring]
  exact hh

lemma beyond (hz : z.Valid) (h : feeTest z z.Y n 0)
    (N : ℕ) (hp : z.Y ≤ p) : Admissible N p z.L z.ρ z.B 0 := by
  have hp' := (show 1 < 17 by decide).trans_le (hz.2.2.2.2.2.1.trans hp)
  have ht := test_charge hz h hp hp'
  have hv := test_charge hz h (hp.trans (Nat.le_self_pow (by decide : 2 ≠ 0) p))
    (one_lt_pow₀ hp' (by decide))
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at hv
  simp only [Nat.cast_zero,zero_div] at ht hv
  exact ⟨le_rfl,fun _ => by rw [mul_zero];exact hv, fun _ _ => ht⟩

end Polygonal456.Sieve
end
end

section
/-! Lower bounds for gains and upper bounds for the residual
at primes in a single interval. -/

noncomputable section
namespace Polygonal456.Sieve
open Ideals Polygonal456.Frame

def plusPart (h : ℕ) := 2117034318595078615171891200*h^3*262144^7 +
    41580712748763352087663346600*h^5*262144^5 +
    76211523058569681408320606808*h^7*262144^3 +
    17949220052286632745106329600*h^9*262144^1

def minusPart (h : ℕ) := 13893952634299517221970841600*h^4*262144^6 +
    71791757996170784014599861760*h^6*262144^4 +
    49344200026414453415307624448*h^8*262144^2 +
    2819866011622239633857126400*h^10*262144^0

abbrev weightTest (b h w : ℕ) :=
  h^4*b ≤ 262144^4 ∧ w*8713509707750570526720000*262144^10 + 1000000*minusPart h ≤ 1000000*plusPart h

variable {z : Spec} {N a b p f g R h w e : ℕ}

lemma test_weight (ht : weightTest b h w) (hl : 16 ≤ p) (hp : p ≤ b) :
    (w:ℝ)/1000000 ≤ weightAt p := by
  have hu : (h:ℝ)^4*p ≤ 262144^4 := by exact_mod_cast (Nat.mul_le_mul_left _ hp).trans ht.1
  have hv : ((h:ℝ)/262144)^4*p ≤ 1 := by
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by norm_num),one_mul]
    exact hu
  apply le_trans _ (shape_lower hl (by positivity) hv)
  have hs : (w:ℝ)*8713509707750570526720000*262144^10 + 1000000*(minusPart h:ℝ) ≤
      1000000*(plusPart h:ℝ) := by exact_mod_cast ht.2
  unfold plusPart minusPart at hs
  push_cast at hs
  unfold shape polyW
  linarith only [hs]

abbrev splitTest (a K f R w e : ℕ) :=
  2*f*R ≤ 2*K*w*1000 + a*e*10
abbrev ramTest (a K g R w e : ℕ) :=
  g*R*a + K*52*10000000 ≤ K*w*a*1000 + a^2*e*10

lemma test_split (ht : splitTest a z.K f R w e)
    (hw : (w:ℝ)/1000000 ≤ weightAt p)
    (ha : 5 ≤ a) (hl : a ≤ p) (hp : p.Prime) (hd : ¬p ∣ N) (hc : picked N p) :
    2*((f:ℝ)/10000)*(R/100000/(p:ℝ)) ≤ z.K*gain N p+e/100000000 := by
  have hh : 2*(f:ℝ)*R ≤ 2*(z.K:ℝ)*w*1000 + (a:ℝ)*e*10 := by exact_mod_cast ht
  have h₁ := split_gain hp (ha.trans hl) hd hc
  have h₂ := mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ p by exact_mod_cast hl) (Nat.cast_nonneg e)
  have h₃ : (w:ℝ)/1000000*2 ≤ (p:ℝ)*gain N p := by linarith only [h₁,hw]
  have hv : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  apply le_of_mul_le_mul_left _ hv
  rw [mul_left_comm (p:ℝ),mul_div_cancel₀ _ hv.ne']
  linarith only [hh,h₂,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg z.K)]

lemma test_ram (ht : ramTest a z.K g R w e)
    (hw : (w:ℝ)/1000000 ≤ weightAt p)
    (ha : 5 ≤ a) (hl : a ≤ p) (hp : p.Prime) (hd : p ∣ N) :
    2*((g:ℝ)/20000)*(R/100000/(p:ℝ)) ≤ z.K*gain N p+e/100000000 := by
  have hh : (g:ℝ)*R*a + (z.K:ℝ)*52*10000000 ≤
      (z.K:ℝ)*w*a*1000 + (a:ℝ)^2*e*10 := by exact_mod_cast ht
  have h₁ := common_gain hp (ha.trans hl) hd
  have h₂ := mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ p by exact_mod_cast hl) (Nat.cast_nonneg e)
  have hv : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hu : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have h₃ : (w:ℝ)/1000000-52/(100*a) ≤ (p:ℝ)*gain N p := by
    apply le_trans _ h₁
    exact sub_le_sub hw (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by norm_num)))
  field_simp at h₃
  apply le_of_mul_le_mul_left _ hv
  rw [mul_left_comm (p:ℝ),mul_div_cancel₀ _ hv.ne']
  apply le_of_mul_le_mul_left _ hu
  linarith only [hh,mul_le_mul_of_nonneg_left h₂ hu.le,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg z.K)]

end Polygonal456.Sieve
end
end

section
/-! A table of rates indexed by upper bounds for q/X. -/

noncomputable section
namespace Polygonal456.Sieve
open Finset

def small : List ℕ := [13,11,7,5]
def unitScale := small.prod^2*3^16
def qBase : ℕ := 10000000000

abbrev rateTest (s : Finset ℕ) (x Q R : ℕ) :=
  table small s (unitScale*x) (2*unitScale*Q) * 100000 ≤ 2*(unitScale*x)*peak small*R

abbrev Curve := List (ℕ × ℕ)
def checkedCurve (j : ℕ) (c : Curve) :=
  c.all fun z => decide (rateTest (range j) qBase z.1 z.2)

variable {s : Finset ℕ} {z : Spec} {c : Curve} {x Q R q : ℕ} {X : ℝ}

lemma checked_rate (ht : rateTest s x Q R)
    (hs : ∀ i ∈ s,i ≤ 16) (hx : 0 < x)
    (hu : x*q ≤ (Q:ℝ)*X) (hX : 0 < X)
    (hp : 0 < q) (hc : q.Coprime (2*small.prod)) (h3 : q.Coprime 3) :
    Normal small s X q (R/100000/(q:ℝ)) := by
  have hv : 0 < unitScale := by decide
  intro N M f hf S
  refine normal_rate (s:=s) (W:=R/100000/(q:ℝ)) (Y:=unitScale*x) (V:=2*unitScale*Q) ?_ hX (by positivity) ?_
    ?_ (by decide) hp hc h3 hf S
  · unfold Rate
    rw [mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0),← mul_div_assoc,
      le_div_iff₀ (by norm_num)]
    exact_mod_cast ht
  · push_cast
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg unitScale)]
  · intro i hi
    apply dvd_mul_of_dvd_left
    rw [mul_comm]
    exact mul_dvd_mul_left _ (pow_dvd_pow 3 (hs i hi))

lemma Spec.Valid.Xpos (hz : z.Valid) (hX : (z.X:ℝ) ≤ X) : 0 < X :=
  lt_of_lt_of_le (by exact_mod_cast hz.2.1) hX

lemma one_rate (hz : z.Valid) (ht : rateTest s z.X 1 R)
    (hs : ∀ i ∈ s,i ≤ 16) (hX : (z.X:ℝ) ≤ X) : Normal small s X 1 (R/100000) := by
  intro N M f hf S
  simpa only [Nat.cast_one,div_one] using checked_rate (s:=s) (R:=R) (x:=z.X) (Q:=1) ht hs hz.2.1
    (q:=1) (by simpa only [Nat.cast_one,mul_one,one_mul] using hX)
    (hz.Xpos hX) (by decide) (by decide) (by decide) hf S

lemma coprime_small (hp : q.Prime) (hl : 17 ≤ q) : q.Coprime (2*small.prod) := by
  simp only [small,List.prod_cons,List.prod_nil,Nat.coprime_mul_iff_right]
  exact ⟨hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),Nat.coprime_one_right _⟩

lemma curve_rate (hz : z.Valid) (ht : checkedCurve z.j c = true)
    (hm : (Q,R) ∈ c) (h : qBase*q ≤ Q*z.X) (hX : (z.X:ℝ) ≤ X)
    (hp : q.Prime) (hl : 17 ≤ q) : Normal small (range z.j) X q (R/100000/(q:ℝ)) := by
  intro N M f hf S
  unfold checkedCurve at ht
  have ht' := List.all_eq_true.mp ht (Q,R) hm
  have hr : rateTest (range z.j) qBase Q R := of_decide_eq_true ht'
  refine checked_rate (s:=range z.j) (x:=qBase) (Q:=Q) (R:=R) hr (fun i hi => (mem_range.mp hi).le.trans hz.2.2.2.2.1)
    (by decide) ?_ (hz.Xpos hX) hp.pos (coprime_small hp hl) ?_ hf S
  · exact le_trans (by exact_mod_cast h) (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg Q))
  · exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

end Polygonal456.Sieve
end
end

section
/-! Certification of a whole prime interval. We use the same scale and
the same two fees throughout the interval. -/

noncomputable section
namespace Polygonal456.Sieve
open Real Ideals Polygonal456.Frame Finset

structure Band where
  b : ℕ
  Q : ℕ
  R : ℕ
  n : ℕ
  f : ℕ
  m : ℕ
  g : ℕ
  h : ℕ
  w : ℕ
  e : ℕ

abbrev Band.Pass (d : Band) (z : Spec) (c : Curve) (a : ℕ) :=
  a < d.b ∧ (d.Q,d.R) ∈ c ∧ qBase*(d.b-1) ≤ d.Q*z.X ∧
  weightTest (d.b-1) d.h d.w ∧
  feeTest z (a^2) d.m d.g ∧ ramTest a z.K d.g d.R d.w d.e ∧
  (d.b ≤ z.T+1 ∨ (feeTest z a d.n d.f ∧ splitTest a z.K d.f d.R d.w d.e))


def Priced (N : ℕ) (z : Spec) (X : ℝ) (p : ℕ) (E : ℝ) :=
  ∃ F A, Admissible N p z.L z.ρ z.B F ∧ Normal small (range z.j) X p A ∧
    2*F*A ≤ z.K*gain N p+E

variable {z : Spec} {N a p : ℕ} {X : ℝ} {d : Band} {c : Curve}

lemma Band.price (hd : d.Pass z c a) (hz : z.Valid) (ht : checkedCurve z.j c = true)
    (hN : Limited N z.T) (hX : (z.X:ℝ) ≤ X) (ha : 17 ≤ a)
    (hp : p.Prime) (hl : a ≤ p) (hu : p < d.b) : Priced N z X p (d.e/100000000) := by
  obtain ⟨_,hm,hq,hw,hg,hr,hs⟩ := hd
  have hp' : 17 ≤ p := ha.trans hl
  have hc : qBase*p ≤ d.Q*z.X := (Nat.mul_le_mul_left _ (by omega)).trans hq
  have hw' := test_weight hw (by omega : 16 ≤ p) (by omega)
  have hq' : Normal small (range z.j) X p (d.R/100000/(p:ℝ)) := by
    intro _ _ _ h S
    exact curve_rate hz ht hm hc hX hp hp' h S
  by_cases h : p ∣ N
  · refine ⟨d.g/20000,_,⟨by positivity,fun _ => test_charge_two hz hg hl hp.one_lt,
      fun hn => False.elim (hn h)⟩,hq',?_⟩
    exact test_ram hr hw' (by omega) hl hp h
  by_cases hi : picked N p
  · obtain ⟨hf,hs'⟩ := hs.resolve_left (fun h' => h (hN p hp (by omega) (by omega) hi))
    refine ⟨d.f/10000,_,⟨by positivity,fun hn => False.elim (h hn),
      fun _ _ => test_charge hz hf hl hp.one_lt⟩,hq',?_⟩
    exact test_split hs' hw' (by omega) hl hp h hi
  · refine ⟨0,_,⟨le_rfl,fun hn => False.elim (h hn),fun _ he => False.elim (hi he)⟩,hq',?_⟩
    rw [mul_zero,zero_mul]
    exact add_nonneg (mul_nonneg (by positivity) (gain_nonneg _ _)) (by positivity)

end Polygonal456.Sieve
end
end

section
namespace Polygonal456.Sky.SkyA

set_option maxRecDepth 32000 in
lemma valid : ready 124 55 = true := by decide +kernel

set_option maxRecDepth 32000 in
lemma run0 :
    faceValue 124 55 5 5 .X false = 46201099030 := by decide +kernel

set_option maxRecDepth 32000 in
lemma run1 :
    faceValue 124 55 5 5 .X true = 7838721672 := by decide +kernel

set_option maxRecDepth 32000 in
lemma run2 :
    faceValue 124 55 5 5 .B false = 17933869358 := by decide +kernel

set_option maxRecDepth 32000 in
lemma run3 :
    faceValue 124 55 5 5 .B true = 21397288114 := by decide +kernel

set_option maxRecDepth 32000 in
lemma run4 :
    faceValue 124 55 5 5 .Y false = 34755469846 := by decide +kernel

set_option maxRecDepth 32000 in
lemma run5 :
    faceValue 124 55 5 5 .Y true = 15727516800 := by decide +kernel

lemma mean10 : Mean 124 55 5 5 1500 :=
  mean_sum (by decide)
    (fast_record valid (by decide) (by decide) run0)
    (fast_record valid (by decide) (by decide) run1)
    (fast_record valid (by decide) (by decide) run2)
    (fast_record valid (by decide) (by decide) run3)
    (fast_record valid (by decide) (by decide) run4)
    (fast_record valid (by decide) (by decide) run5)
    (by decide +kernel)

end Polygonal456.Sky.SkyA
end

section
namespace Polygonal456.PlaneTest.Packet
open Wire

def list101 : List Packet := [
  ⟨⟨⟨101,0,10,0x645862045b0a635a595b4b6457575822f86e218da4a77d3a98e1465573102055b615556541e6558585722f86ddf8da4a886c667614611d1b5e4e65171f1c1ee1611d0000a2f8921e922357614c9e1ff6000402f3e001b0201031e60001d1da2f705fd609d27e6128559c630e18042b64520c0f0de163040e0462f891e2922358a2b4621ff62041f114801320605074b620e040e62f70603609d281dee7ad9c50351e3b453c473734364b5d321f0d1e783dd95da0283e12aae14521f3d083820381d1e1c1e5c0d353221786ddb639d27a576a3614513254100f29543033311e5f350d1f1e76ee0387a028e5168b614530d250a1845060f0c0e4b5e1f323521771de98d9d28bd226ee14543a0f562e2a64383b391e544a426525f7c5f578a1a72642a961456422b1644590d4043414b55653a4a217915fb60a1a85e6680e5c554a5718603b5a484b494b563a6542217705efa2a1a7fe1e6ee5c5765132c380c266464651e57424a3a22f7962172a4a8853a676145864620b2f26416565644b58454d3d22f795df72a4a77ec698e145a4d22244108214f4c4e1e593d64452179160560a1a7a59a7f65c59454860263f1d4744461e5a643d4d21770611a2a1a805e29165c5b3d2623415d463f3c3e4b5b4d456425f7c60b78a1a8ddbe56e145c1e37250819291c1f1d1e52360f3121771e178d9d2746de916145e0f114222611c0d0e0c4b53311e3621786e25639d285e8a5ce145d361940124c313437354b501e310f1e76edfd87a0271eea74e145f3105162004003330321e510f361e1e783e275da027c5ee55614432f40262135092d2e2ce14956021b5e76fa0c8f2118d1288f2234102410f1d3d08000301e14b1b2f566177ea28951b17d2c09b1f342560d632830035457554b4a2f1b026176ee059fa1a85d9a80e5c401b533e132851191a184b4802562f5e789e21999d287ea29ede44707362159273d050604e14e225916a178aa207d1b1892f0771f3455948174839205b585a1e4d160722a178fdef5da1a8061e9165c46220751533e2a202321e14f0716599e7879dc5f21185248a722344161c19112c391417151e4c5922079e78ce1b939d28a6c6975e44b03645e5e5f2e010200e141552d196178a9e07d1b177110891f3492d4d536154252f2c2ee1431903555e787a245f2117b1b8592234a55384604065c5754564b4203192d6178fe115da1a7fde26ee5c481912265411351b181a4b402d55035e78cde5939d275d3a68de44f230b00350e1a212220e146055a179e76f9f48f211732d8712234d5a582b02413c585b591e45172305a176edfb9fa1a7a6667f65c4e051719015742070406e14723175aa177e9d8951b183140651f34c17622038242d1516141e445a05239e789ddf999d27855e615e43b3e3f4b201a553c3f3db439543f345ab891f86e1c3892309b24d393f10243f23493d3e3cb43b343e545ab771f8921c3772306524d3a546447124b4e5655571e3a3e343f65f83e0b87a1a725bea96143834593b2d425f3635371e383f543e5cf83e2387a627e52e855cc3f392f500d1d593b383ab43e3b5b339ab892086e1c3771d06524d3d5b30415d0712595a584b3d33393ba5f83df587a1a8de4256e143e3b16464d484a393a38b43f39335b9ab77208921c3891d09b24d3c33374d195e073132304b3c5b3b399cf83ddd87a6281ed27adcc302e1b572f210c2c2f2d4b305f513c25f856078a9d273dd6a4dcc32514b5f3431135350521e313c2e5f1e7915fd78a028e6ea8b614315f5d642c444f5d5e5c1e322e3c511e77c5d9a2a027c61255614333c11402c34343e3d3f4b33515f2e1cf7c62378a6281d2e7adcc343804113b14143a393b1e34505d211cf7c5dd78a627e6d2855cc365d5b5a3b60165f5c5e4b352138501e79160378a0271d1674e1435502e231e51365251534b3638215d1e77c627a2a0283deeaae143721630b2c054d2320221e375d503825f855f98a9d28c62a5b5cc234f49612e25114d4e4ce1224637249e790a0c7121173128712232137145e44470e3536341e21244f46a5f7ae07759d28c5d65b5cc2246562e214005444745e1234f24379e778a24a1211851b8a722320245a024b1e482625271e2037464f9cf74de769a4a7c6968b5b427114a27461210131012b4250112205ab819ea711b7881ac9e2412512265957495b101311b4272011015ab78a0e831b776284682412601445053535d0300021e2611201265f8260d84a4a765b29d6442420572d121c4c2221231e241201115cf8b61996a4a7c56a8b5b42b094851611f4b0b080ab42a0a062c9ab81a16711b77825462241290645453258570407054b292c090aa5f825f384a4a89e4e62e442a0a3e443f462f080b09b42b092c069ab789f2831b78a17c98241282c3263150d402e2d2f4b28060a099cf8b5e796a4a83e9674db42f434403020f3e414240e12d3049285e7909f4712118d2d88f2232d493739161b184b484ae12f2843305e7789dca12117b248592232e303a630256373231334b2e43284965f7adf9759d273e2aa4dcc2c2807123b4a5e2a292b4b2c4930435cf74e1969a4a83d6a74db40f5e34074710275c5f5d4b0d635308617795db9c9d285d765ce140d53606205132c5152504b0f085e636178e617729d28bede6ee140e6339611f553b636262e10e5e085362f7721e6e2358a14c621ff0c08531f5352280a090be10c53635e65f862028c1a57c1f48c19f174c4c1f4862224e4d4f1e16441a109e776621669d2786a2615e4151a611259433f181b19e115104c44a5f8020e80265801ac8025f16442a026203534645471e174c101a9e7735e56c9d28a53a975e414104911282201121113e1141a444c9cf8f20a9e2357e1c48619f1b40113f57630a4241434b1915480b5e7765df669d287d5e9ede41948174f0b320b4a494b4b1b0b40155e77361b6c9d275ec668de41a155857200202171416e11a400b4865f801f280265802548025f180b5b630e3333090a08e1184815405cf8f1f69e2358223c7a19f080c1d5a22361e0e0d0fe1082b2a1825f7a1fe741a57c20c8c19f0a2a3d31083a2b282b29b409180c2b1ab87a0e7d1b78a28498241092b1705412f44292a28b40a0c182a1ab7e9ea8f1b7781ac622410b183d4a262b1f1a191be10b2a2b0c1cf7120a62235821c47a19f1f52150a410b235053511e1e5c6113a17796259c9d27a68aa36141d613439542e43606160e11d13525ca2f771e26e235762b49e1ff1e5c06395f5a245e5d5f1e1f521361a178e5e9729d274522916141c130505343758111210e11c615c52a5f861fe8c1a58420c7419f10144e5840160f161517e11027251c1cf711f6622357e23c8619f12253431381765272426b4111c14271ab879f27d1b77617c6824111275b39404f04252624b412141c251ab7ea168f1b7882549e241131c3e26324e561e1d1fe11325271425f7a202741a5841f47419f034b083d0d383a494a48e102412660a1775a20831b1772f0891f30126264b455c452427251e01604b41a5f7ddf37ba4a7664e9d64402415d38382d30434042e1034b6026a17819d86b1b17d1409b1f3006060213909506160611e0026414ba2f8fe039f9d27e5ee8559c07471857514d19454644e105294e62617759e0831b189110771f3054e51004e15154c4f4de10762472961781a286b1b1832c0651f306290f230518602b282a4b0647624e65f7de0d7ba4a89db262e4404621e465b50626263634b044e294762f8fdfd9f9d281e127ad9c⟩, [⟨1,0x15501554455104414150455545⟩,⟨2,0x3002010322200333311133022⟩,⟨4,0x30b0b05030b0b0a0a0c0a0005⟩,⟨8,0xf400c3003600f900de00a6⟩,⟨16,0xfffe0000edf200007954⟩,⟨32,0x3f00000000af3561cb⟩,⟨64,0x973debffc⟩,⟨32,0x2400000000820771c2⟩,⟨16,0x21d30000fffe00000dd3⟩,⟨8,0xb500b000bb003900120005⟩,⟨4,0x20207020b0b0a0b090e0e070a⟩,⟨2,0x322132022131123203110021⟩,⟨1,0x14040155500410454511000555⟩], [⟨1,0x15555554545455454554554545⟩,⟨2,0x3333333333333333333333333⟩,⟨4,0x30f000f0f0f0f0f0f0f0f000f⟩,⟨8,0xff00ff00ff00ff00ff000f⟩,⟨16,0xffff0000ffff0000ffff⟩,⟨32,0x3f00000000ffffffff⟩,⟨32,0x3f00000000ffffffff⟩,⟨16,0xffff0000ffff00000ff0⟩,⟨8,0xf00ff00ff00000000000f⟩,⟨4,0x30f0000000000000000000f00⟩,⟨2,0x312121200212112102021⟩,⟨1,0x5500001010100101001001010⟩],
    (fun | .Z => [⟨1,0x5555555555555555555555555⟩,⟨2,0x333333333333333333333333⟩] | .U => [⟨1,0x14555555555555555555555555⟩] | .W => [⟨1,0x11000000000000000000000000⟩,⟨2,0x333333333333333333333333⟩])⟩,[⟨1,0x15444444444444444444444444⟩,⟨2,0x3333333333333333333333333⟩,⟨4,0x30f0f0f0f0f0f0f0f0f0f000f⟩,⟨8,0xff00ff00ff00ff00ff000f⟩,⟨16,0xffff0000ffff0000ffff⟩,⟨32,0x3f00000000ffffffff⟩,⟨32,0x3f00000000ffffffff⟩,⟨16,0xffff0000ffff00000ff0⟩,⟨8,0xff00000000000f⟩,⟨4,0x3000000000000000000000f00⟩,⟨2,0x222211111122111111121211⟩,⟨1,0x5444444444444444444444444⟩],4,20,0⟩,
  ⟨⟨⟨103,2,43,0x584605184019464447454e5c31610f25b825ed6f9fe72de2ac6045a6143660756486360624e5d0f46311fb8fdeb60a1686e7e9464c59313c343f615e3330324e5e460f6121371de7a29fe84dbe6464c5b0f2b004246540d0e0c4e5f6131462137361d7ba468ad0a766045c4e2b455f221e4c4f4d1b5866270d25b77e05849fe71672a7e045e27505f295c552526241b590d4e662139160b639fe8969671e4c5d663338124b656467651b5a4e0d271fb705eb9fa167967e6be4c5f0d024747035a0f0c0e1b5b27664e2137de2966a46835525fe046002361a3855320003014e645a3f412137ddd766a467ceaea0604623f084c02652f3d3e3c4e6541025a213915f5639fe76d6a8e64c615a2e03603402585b594e6602413f1fb706159fa1686d829464c6341465f513f624340424e673f5a0225b77dfb849fe8ed8e58604640300361916050102001b60365d49213735e37ba46756f689e04665d280b35601a5f5c5e1b614903361fb8fe1560a16795826be4c653601353d3b413437351b6203495d21371e19a29fe7b6429be4c67491021370e1f4b484a1b635d360325b826136f9fe8d61e53e04501e182b4f45101c1f1de45032265425b8620e8c207721acaa1fb52260b1e493e66242725e451541e32213909f07722b8d2f07d21f51323b4f2f625f303331e4521e54262137b9d8a122b812605921f535441354e644a565557e45326321e1fb8022a8026780104801fb5453662614350d515250e454353d151fb801d680267802fc801fb563d0b0e6233403f3c3ee45515533521390a107722b731108321f55352858050242373436e45653153d2137ba28a122b7f1a0a721f57155333474433171416e4573d355325b861f28c2078e254561fb4345071f630623474446e44a2a63449cb8f20a621d77a1c46e25b4163325132201b6162604e4944452aa5b886057b9fe8ee7258604422a5853624a00282b29b14b4544639a77d214921d18b218a7231404451271311354645471b48632a459cb83ddd78a5e856d28fdd447216657570161232022b14d5843405a7892047a1d18d278a1231454302194d544d414240e44f4021585cb711f69e1d77a23c6e25b465836652626205a595b4e4e21404365b7de13909fe72e1eac6044440384b5766254241431b4c4358215cb7c62387a5e8552e8fdd44b2d223b35183d2f2c2eb1424f674c9a7891fc7a1d1731885f231496728264967646566641b414c2d4fa5b7dded909fe8d5e253e044a4f4d011800574d4e4ce4432d4c679cb7120a9e1d7861c49225b484c5350251e504e4d4f4e40674f2d9cb7c5dd87a5e7aed2705d44f4a444344360e484b49e4455c3a485cb8f1f6621d78623c9225b4d3a0b41445139383b39b147484a5c5a77d1ec921d1751e8592314e5c31545f592d5e5d5f1b464a483a65b885fb7b9fe7158ea7e044c48651036522b4a494b4e443a5c4a5cb83e2378a5e7ad2e705d4275e531e10395c5c5f5d1b31520b286136edf59c9fe8956a71e4c250b1819051d56090a084e33285e525fb8b6218d9b688eea8e5ec26523e125a4721505351e4325e280b6136fa108922b8d1107d21f2428315d4538152a292bb1300b525e63784a22951ad7e29c981c528243714172359262527b12c2e42122377b9de6b1ad7e164981c52a424855432713404341b12d12242e1a7831ec6e1d18b1e8a7231292e5b1f08423f2c2f2db12e2412421d77a1dc8c1a183128772312b120b3a5d323c101311b12f422e241d76f9fa6b20d8c14c921c53309263d54101c0b080a1b2551592c5fb86dd9969b67b53a65dec31592f344d2a435b585a4e272c09516138e6195d9fe84e426464c32513d00624c53535052e426092c5961384a285f22b811a05921f302c5d2e392d5d2e2d2fb1245951096378a9e6891ad78134861c537064c3e4650520407054e3e6555239fb86e27969b684ec69a5ec35551e45595f38575456e43d230665a13849d85f22b7f260a721f3665655b210d276764661b3f062355a138e5e75d9fe7b5be9be4c3423575a1d0908212220b13c556506a378aa1a891ad882cc7a1c52019232c335e0f1b181ab1384739341d7759e25f20d861dca41c5223911393f130c3b383ab1393419471d7861dc741a17d12889231214755414e4134454644b13a1934391a7771fc861d18d188a12312334483d5a1712363537b13b394719237759e6771ad881347a1c5381a1321334006181b19b120224d3c1d76fa066b20d742b46e1c53a4d073f2e29364f4c4eb1213c1a221a7832146e1d17521859231392213143e052a202321b1221a3c4d1d77a2248c1a17d2d8892313b3c005c07250a3e3d3fb1234d221a2377ba226b1ad8229c681c53f62393c14313a6063614e3607563ba136ee0b9c9fe76e968e64c3d5624080d0a49545755e4353b6207a136f9f08922b732f08321f3e0725273c48280506041b37623b569fb8b5df8d9b67751671dec3c3b0c66241517393a38b134560762a37849de951ad82164681c52c30510d534f3b323133b1284b291123775a1a771ad782cc861c52e291646641b632b282ab12911304b1d786224741a1832d8772312d4b15483e3d18494a48b12a3011291a777204861d1732785f2312f112b0d37494e131012b12b294b301d775a1e5f20d7a2245c1c5171d2a023d58011f1c1e4e161f57139cb8b61969a1674d6a5e61c15575208386344555654e415131d1fa5b7a20e742078e1ac561fb161f563c361a3e1d1e1c1b171d13579cb74e1996a168b56aa1e1c1413100d1d3704111210b114571f1d9a77a1f0742617f260831a1100e3b36424e220c0f0db1102f2b142378f2089e1d17b1d08f1a1122b5154425a1d292a28b111140e2f1d790a069520d8c2b4921c5112f5a531308672d2e2cb1120e142b1d78a9e2a120d7a1dc5c1c5131464400b2147161517b1132b2f0e1a7862108c2617f1a0831a11f164d202c242c1417151b1d5017185cb8b5e769a168b696a1e1c1d17171b2b0c5b1516144e1f1816505cb74de796a1674e965e61c1e503754323c24525153e41e16181765b7a1f27420772254aa1fb1c185a4a2d14141a191bb11c1750165a77a21074261811a07d1a1181c2d0f103a2e1e1d1fb1182038011a7861f08c261812607d1a11a3815455a2c093a393bb119011c201d7909fa9520d7414c6e1c519201a0544074c222123b11a1c01381d78aa1ea120d86224a41c51b01550f465737030002b11b38201c2378f1f89e1d185230711a103643018662f0b6665671b02601b04a138ce1d84a467550a89e04011b174b614358191a18b101046460a3771208621d1851d0711a10260031b6253316261634e0364041ba138262999a467cd52a060400044d0f192e16060507e4001b60649fb6e1fa5c2077e2248619b073e1209270f073c3f3d1b063705009fb74e21729b6776ea71dec05055560162826070406b105003e37a6780200802617b2008f26106370f424112303536344e073e00059fb795d9699b684d3a9a5ec04001036043019020103e40405373e9fb92206a42077e1dc8619b0b253e1d240b112724264e090a330c5fb74ddf729b688d168e5ec09331c4d5a2b4f3132301b0b0c250a5fb79627699b67b6c665dec0a0a191a0e5b29080b09b10a250c3366780200802618520071261080c1237411c030e0d0fe408330a255fb921faa4207822247a19b0f5b0c2c450460595a584e0d105f086138cde384a468aef6766040d5f0452225d515d5e5c1b0f085b10613825d799a46836ae5fe040e100a1b471f4b121113b10e5b085f637711f8621d17b2308f1a10c082e1c594d450a090be40c5f105b5fb6e2065c207821dc7a19b⟩, [⟨1,0x44041405014040441551505155⟩,⟨2,0x30332112220332031032313330⟩,⟨4,0xf0b060f0c030f030c0d0d080b⟩,⟨8,0x2e00f9007b0095009d00db⟩,⟨16,0xfffa0000aeb700007dab⟩,⟨32,0xff00000000ffff5bf9⟩,⟨64,0x526240bf9c⟩,⟨32,0xaa00000000faedadeb⟩,⟨16,0xbeae0000bb5800004fe9⟩,⟨8,0x7c004600a6001d00150034⟩,⟨4,0x40100080f0f050c0507010e0d⟩,⟨2,0x21003303333203120123302023⟩,⟨1,0x44041405014040441551105155⟩], [⟨1,0x55555545455554554545554455⟩,⟨2,0x33333333333333333333333333⟩,⟨4,0xf0f0f0f0f0f0f0f000f0f0f0f⟩,⟨8,0xff00ff00ff000000ff00ff⟩,⟨16,0xffff0000ffff0000ffff⟩,⟨32,0xff00000000ffffffff⟩,⟨32,0xffffffff⟩,⟨16,0xffff0000f00f0000ffff⟩,⟨8,0xff00ff000000ff00000000⟩,⟨4,0xf0f0000000000000f0f0f0000⟩,⟨2,0x21211012002020102211⟩,⟨1,0x10100001001010001100⟩],
    (fun | .Z => [⟨1,0x55555555555555555555555555⟩,⟨2,0x33333333333333333333333333⟩] | .U => [⟨1,0x55555555555555555555555555⟩] | .W => [⟨2,0x33333333333333333333333333⟩])⟩,[⟨1,0x44444444444444444444444444⟩,⟨2,0x33333333333333333333333333⟩,⟨4,0xf0f0f0f0f0f0f00000f0f0f0f⟩,⟨8,0xff00ff00ff000f00ff00ff⟩,⟨16,0xffff0000ffff0000ffff⟩,⟨32,0xff00000000ffffffff⟩,⟨32,0xffffffff⟩,⟨16,0xffff0000ff000000ffff⟩,⟨8,0xff000000ff00f000000000⟩,⟨4,0xf0f0f0f0000⟩,⟨2,0x22222211111211221212121111⟩,⟨1,0x44444444444444444444444444⟩],4,18,0⟩]

set_option maxRecDepth 65535 in
theorem good101 : Good list101 := by
  unfold Good
  decide +kernel

end Polygonal456.PlaneTest.Packet
end

