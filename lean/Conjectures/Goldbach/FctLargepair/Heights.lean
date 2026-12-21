import Mathlib
import Conjectures.Erdos.Oai14OrderTriple.FourthRoots
import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2
import Conjectures.Goldbach.FctLargepair.PairPrices

/-
SPDX-License-Identifier: Apache-2.0
Bounds and finite certificates for the primitive equation with powers 2,j,k.
The comparison and mask arguments adapt the registered FctQuartic and
OpenAI NumberTheory Beal and OrderTriple constructions to these signatures.
All arithmetic checks use closed natural number expressions.
-/

-- BoundSeven
noncomputable section
namespace Quartic.OrderFive
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OrderTriple

variable {A J C : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma inverse_log (δ : ℝ) (h : 0<δ) : 1-δ⁻¹ ≤ log δ := by
  have z := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at z
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma dominance {δ : ℝ} (h : PrimitiveSum A J C) (hδ : 0<δ) (hd : δ^3<1)
    (ha : log A < logHt A J C+3*log δ) :
    (A:ℝ) ≤ δ^3*(max C (max J A):ℕ) ∧
    logHt A J C + (1-(1-δ^3)⁻¹) ≤ log C := by
  let M := max A (max J C)
  have hm' : 0<M := lt_of_lt_of_le h.a_pos (le_max_left ..)
  have hm : 0<(M:ℝ) := by exact_mod_cast hm'
  have hA : (A:ℝ) ≤ δ^3*M := by
    by_contra! hx
    have h₁ := log_le_log (show (0:ℝ)<δ^3*M by positivity) hx.le
    rw [log_mul (by positivity) hm.ne',log_pow] at h₁
    change log A < log M+3*log δ at ha
    push_cast at h₁
    linarith only [h₁,ha]
  constructor
  · rwa [show max C (max J A)=M by unfold M; omega]
  have hmz : (M:ℝ) ≤ (A:ℝ)+C := by
    exact_mod_cast (show M≤A+C by unfold M; have := h.b_le; omega)
  have hc : (0:ℝ)<1-δ^3 := sub_pos.mpr hd
  have h₂ := log_le_log (mul_pos hc hm)
    (show ((1:ℝ)-δ^3)*M ≤ C by linarith only [hmz,hA])
  rw [log_mul hc.ne' hm.ne'] at h₂
  change log M + _ ≤ _
  linarith only [h₂,inverse_log _ hc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma height_ge {n : ℕ} (hh : 2^n ≤ max A (max J C)) :
    n*log 2 ≤ logHt A J C := by
  have he : (2:ℝ)^n ≤ (max A (max J C):ℕ) := by exact_mod_cast hh
  have hz := log_le_log (by positivity) he
  rwa [log_pow] at hz

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value_lt {n : ℕ} (hh : log A < n*log 2) : A < 2^n := by
  by_contra! he
  have hv : (2:ℝ)^n ≤ (A:ℝ) := by exact_mod_cast he
  have hz := log_le_log (by positivity) hv
  rw [log_pow] at hz
  exact not_lt_of_ge hz hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem bound_even_z
    (h : PrimitiveSum A J C)
    (ha : Estimates (fivePrice (1/12)) A J C)
    (hc : Estimates (sevenPrice (0.2476)) C J A) :
    A<2^128 ∧ max A (max J C)<2^134 := by
  have h₁ := ha.standard
  norm_num [Pricing.fee,fivePrice] at h₁
  have hh : logHt A J C < 133.58 * log 2 := by
    by_contra! hH
    have hlδ : -(1287354415/1000000000) ≤ log ((2760:ℝ)/10000) := by
      have hz : log ((10000:ℝ)/2760) ≤ 1287354415/1000000000 := by
        simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
          (enclose 10000 2760 1287354412 1287354415 (by decide) (by decide +kernel)).2
      rw [show (2760:ℝ)/10000 = ((10000:ℝ)/2760)⁻¹ by norm_num,log_inv]
      linarith only [hz]
    have hlt : log ((14780:ℝ)/10000) ≤ 390689824/1000000000 := by
      simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
        (enclose 14780 10000 390689821 390689824 (by decide) (by decide +kernel)).2
    obtain ⟨hr,hs⟩ := dominance (δ:=2760/10000) h (by norm_num) (by norm_num)
      (by linarith only [h₁,hH,hlδ,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9])
    have h₂ := hc.refined (t:=14780/10000) (by norm_num) (by norm_num) hr (by norm_num)
    rw [show logHt C J A = logHt A J C by unfold logHt; rw [show max C (max J A)=max A (max J C) by omega]] at h₂
    norm_num [Pricing.fee,sevenPrice] at h₂ hlt
    norm_num at hs
    linarith only [h₁,h₂,hH,hs,hlt,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]
  refine ⟨value_lt ?_,?_⟩
  · push_cast
    linarith only [hh,h₁,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]
  by_contra! he
  have hl := height_ge he
  norm_num at hl
  linarith only [hl,hh,log_two_gt_d9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma x_last (h : PrimitiveSum A J C)
    (ha : Estimates (fivePrice (1/6)) A J C)
    (hc : Estimates (sevenPrice (1/6)) C J A) :
    C < 2^129 := by
  by_contra! he
  have hm : 0 < max A (max J C) := lt_of_lt_of_le h.a_pos (le_max_left ..)
  have hv : (2:ℝ)^129 ≤ (C:ℝ) := by exact_mod_cast he
  have hc0 := log_le_log (by positivity) hv
  rw [log_pow,Nat.cast_ofNat] at hc0
  have hH := height_ge (show 2^129 ≤ max A (max J C) by omega)
  norm_num at hH
  by_cases hs : (C:ℝ) ≤ ((986:ℝ)/1000)^3*(max A (max J C):ℕ)
  · have hlu : log ((19908:ℝ)/10000) ≤ 688536570/1000000000 := by
        simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
          (enclose 19908 10000 688536567 688536570 (by decide) (by decide +kernel)).2
    have h₁ := ha.refined (δ:=986/1000) (t:=19908/10000)
      (by norm_num) (by norm_num) hs (by norm_num)
    norm_num [Pricing.fee,fivePrice] at h₁ hlu
    have hlδ : -(983232139/1000000000) ≤ log ((3741:ℝ)/10000) := by
      have hz : log ((10000:ℝ)/3741) ≤ 983232139/1000000000 := by
        simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
          (enclose 10000 3741 983232136 983232139 (by decide) (by decide +kernel)).2
      rw [show (3741:ℝ)/10000 = ((10000:ℝ)/3741)⁻¹ by norm_num,log_inv]
      linarith only [hz]
    have hlt : log ((15526:ℝ)/10000) ≤ 439930946/1000000000 := by
        simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
          (enclose 15526 10000 439930943 439930946 (by decide) (by decide +kernel)).2
    obtain ⟨hr,hcomp⟩ := dominance (δ:=3741/10000) h (by norm_num) (by norm_num)
      (by linarith only [h₁,hH,hlδ,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,hlu])
    have h₂ := hc.refined (t:=15526/10000) (by norm_num) (by norm_num) hr (by norm_num)
    rw [show logHt C J A = logHt A J C by unfold logHt; rw [show max C (max J A)=max A (max J C) by omega]] at h₂
    norm_num [Pricing.fee,sevenPrice] at h₂ hlt
    norm_num at hcomp
    linarith only [h₁,h₂,hc0,hcomp,hlt,hlu,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]
  · have h₁ := ha.standard
    norm_num [Pricing.fee,fivePrice] at h₁
    have hlδ : -(974979730/1000000000) ≤ log ((3772:ℝ)/10000) := by
      have hz : log ((10000:ℝ)/3772) ≤ 974979730/1000000000 := by
        simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
          (enclose 10000 3772 974979727 974979730 (by decide) (by decide +kernel)).2
      rw [show (3772:ℝ)/10000 = ((10000:ℝ)/3772)⁻¹ by norm_num,log_inv]
      linarith only [hz]
    have hlt : log ((15550:ℝ)/10000) ≤ 441475547/1000000000 := by
        simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
          (enclose 15550 10000 441475544 441475547 (by decide) (by decide +kernel)).2
    obtain ⟨hr,hcomp⟩ := dominance (δ:=3772/10000) h (by norm_num) (by norm_num)
      (by linarith only [h₁,hH,hlδ,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9])
    have h₂ := hc.refined (t:=15550/10000) (by norm_num) (by norm_num) hr (by norm_num)
    rw [show logHt C J A = logHt A J C by unfold logHt; rw [show max C (max J A)=max A (max J C) by omega]] at h₂
    norm_num [Pricing.fee,sevenPrice] at h₂ hlt
    have hv := inverse_log (986/1000) (by norm_num)
    have hl := log_le_log (show (0:ℝ)<((986:ℝ)/1000)^3*(max A (max J C):ℕ)
      by positivity) (le_of_not_ge hs)
    rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at hl
    change 3*log ((986:ℝ)/1000) + logHt A J C ≤ log C at hl
    norm_num at hv hl
    linarith only [h₁,h₂,hc0,hl,hv,hlt,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem bound_even_x
    (h : PrimitiveSum A J C)
    (ha : Estimates (fivePrice (1/6)) A J C)
    (hc : Estimates (sevenPrice (1/6)) C J A) :
    A<2^125 ∧ C<2^129 := by
  have h₁ := ha.standard
  norm_num [Pricing.fee,fivePrice] at h₁
  have hh : logHt A J C < 129.24 * log 2 := by
    by_contra! hH
    have hlδ : -(980029574/1000000000) ≤ log ((3753:ℝ)/10000) := by
      have hz : log ((10000:ℝ)/3753) ≤ 980029574/1000000000 := by
        simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
          (enclose 10000 3753 980029571 980029574 (by decide) (by decide +kernel)).2
      rw [show (3753:ℝ)/10000 = ((10000:ℝ)/3753)⁻¹ by norm_num,log_inv]
      linarith only [hz]
    have hlt : log ((15536:ℝ)/10000) ≤ 440574820/1000000000 := by
      simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
        (enclose 15536 10000 440574817 440574820 (by decide) (by decide +kernel)).2
    obtain ⟨hr,hs⟩ := dominance (δ:=3753/10000) h (by norm_num) (by norm_num)
      (by linarith only [h₁,hH,hlδ,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9])
    have h₂ := hc.refined (t:=15536/10000) (by norm_num) (by norm_num) hr (by norm_num)
    rw [show logHt C J A = logHt A J C by unfold logHt; rw [show max C (max J A)=max A (max J C) by omega]] at h₂
    norm_num [Pricing.fee,sevenPrice] at h₂ hlt
    norm_num at hs
    linarith only [h₁,h₂,hH,hs,hlt,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]
  refine ⟨value_lt ?_,?_⟩
  · push_cast
    linarith only [hh,h₁,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]
  exact x_last h ha hc

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem bound_even_y
    (h : PrimitiveSum A J C)
    (ha : Estimates (fivePrice (0.3025)) A J C)
    (hc : Estimates (sevenPrice (1/6)) C J A) :
    A<2^135 ∧ max A (max J C)<2^138 := by
  have h₁ := ha.standard
  norm_num [Pricing.fee,fivePrice] at h₁
  have hu : max A (max J C)<2^138 := by
    by_contra! he
    have hH := height_ge he
    norm_num at hH
    have hlδ : -(846298362/1000000000) ≤ log ((429:ℝ)/1000) := by
      have hz : log ((1000:ℝ)/429) ≤ 846298362/1000000000 := by
        simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
          (enclose 1000 429 846298359 846298362 (by decide) (by decide +kernel)).2
      rw [show (429:ℝ)/1000 = ((1000:ℝ)/429)⁻¹ by norm_num,log_inv]
      linarith only [hz]
    have hlt : log ((1595:ℝ)/1000) ≤ 466873738/1000000000 := by
      simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
        (enclose 1595 1000 466873735 466873738 (by decide) (by decide +kernel)).2
    obtain ⟨hr,hs⟩ := dominance (δ:=429/1000) h (by norm_num) (by norm_num)
      (by linarith only [h₁,hH,hlδ,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9])
    have h₂ := hc.refined (t:=1595/1000) (by norm_num) (by norm_num) hr (by norm_num)
    rw [show logHt C J A = logHt A J C by unfold logHt; rw [show max C (max J A)=max A (max J C) by omega]] at h₂
    norm_num [Pricing.fee,sevenPrice] at h₂
    norm_num at hs
    linarith only [h₁,h₂,hH,hs,hlt,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]
  refine ⟨value_lt ?_,hu⟩
  have hh : logHt A J C ≤ 138*log 2 := by
    have hm : 0 < max A (max J C) := lt_of_lt_of_le h.a_pos (le_max_left ..)
    have hM : ((max A (max J C):ℕ):ℝ) ≤ 2^138 := by exact_mod_cast hu.le
    have hlog := log_le_log (by positivity) hM
    rw [log_pow] at hlog
    simpa only [Nat.cast_ofNat,logHt] using hlog
  push_cast
  linarith only [hh,h₁,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

end Quartic.OrderFive
end

-- DyadicX
noncomputable section
namespace Quartic.OrderFive
open Real OrderTriple OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

namespace Dyadic
section
variable {p : ℕ} [Fact p.Prime]
variable {w i x y r : PadicAlgCl p}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma split_depth (hp : p=2) {m : ℝ} (hm : m<2)
    (h : VExact p (1-r^2) m) :
    VExact p (1+r) (m/2) ∧ VExact p (1-r) (m/2) := by
  rw [show 1-r^2=(1+r)*(1-r) by ring] at h
  have h₂ : VExact p (1+r+(1-r)) 1 := by
    rw [show 1+r+(1-r)=(2:PadicAlgCl p) by ring]
    simpa [hp] using (VExact.two (p:=p))
  obtain ⟨a,ha⟩ := VExact.exists (p:=p) (left_ne_zero_of_mul h.ne)
  obtain ⟨b,hb⟩ := VExact.exists (p:=p) (right_ne_zero_of_mul h.ne)
  have hab := (ha.mul hb).unique h
  have e : a=b := by
    by_contra ne
    have eq := (ha.add_of_ne hb ne).unique h₂
    linarith only [hab,hm,eq,min_le_left a b,min_le_right a b]
  exact ⟨by rwa [show m/2=a by linarith],by rwa [show m/2=b by linarith]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma unit_ratio (hp : p=2) (hw : Shape.hex.Root w) (hi : i^2 = -1)
    (hr : JExact (r^4) 0 0) (he : VExact p (1-r^4) 1) :
    Local .X w (i*(1+r)) (1-r) (-1/3) := by
  rw [show r^4=(r^2)^2 by ring] at he
  have hsq := (split_depth hp (by norm_num) he).2
  obtain ⟨ha,hb⟩ := split_depth hp (by norm_num) hsq
  have h₄ := (show JExact (r^4) 0 (0-0) by simpa using hr).of_pow four_val
  have h₀ : JExact r 0 (-2) := by simpa [hp] using h₄
  have hi' : JExact i 0 (-1) := by
    have hh : JExact (i^2) 0 0 := by rw [hi]; exact JExact.one.neg
    simpa using root_square hh
  have hd : JExact (1-r) (1/4) (-2) := by
    have h := (JExact.one.bound.sub_min h₀.bound).exact hb
    norm_num [min_def] at h ⊢; exact h
  have ht : VExact p (2:PadicAlgCl p) 1 := by simpa [hp] using (VExact.two (p:=p))
  have ht' : JExact (2:PadicAlgCl p) 1 0 := by simpa using JExact.two_of ht
  have hq : JExact (2/(1-r)) (3/4) (-3/2) := by
    have h := ht'.div hd
    norm_num [min_def] at h ⊢; exact h
  have ha' : VExact p (i*(1+r)) (1/4) := by
    have h := hi'.val.mul ha
    norm_num [min_def] at h ⊢; exact h
  refine local_given (r:=-5/12) ha' hd.val ?_ (by norm_num)
  intro z hz
  have hz' : JExact (z^3) 0 (0-3/2) := by
    rw [hz,show i*(1+r)/(1-r) = i*(-(1-2/(1-r))) by field_simp [hd.val.ne]; ring]
    have h := hi'.mul (JExact.one.sub_of_lt hq.bound (by norm_num)).neg
    norm_num [min_def] at h ⊢; exact h
  refine net_off (d:=-(3/2)) hw hz' (fun h => by omega) ?_ ?_ ?_
  · norm_num [Shape.vd,Shape.wild,Shape.n,hp]
  · norm_num [Shape.vd,Shape.wild,Shape.n,hp]
  intro s
  rw [hp]
  exact Offer.twoX (ℓ:=3/2) rfl (by norm_num) (by norm_num [zeroX2,min_def])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma local_one (hp : p=2) (hw : Shape.hex.Root w) (hi : i^2 = -1)
    (hx : JExact (x^4) 0 0) (hy : JExact (y^4) 0 0) (he : VExact p (x^4-y^4) 1) :
    Local .X w (i*(x+y)) (x-y) (-1/3) := by
  have hv : VExact p x 0 := by simpa using hx.val.of_pow (by decide)
  apply local_lift hv
  apply unit_ratio hp hw hi
  · rw [div_pow]
    simpa using hy.div hx
  · rw [div_pow,show 1-y^4/x^4=(x^4-y^4)/x^4 by rw [sub_div,div_self hx.val.ne]]
    simpa using he.div hx.val
end

variable {t u v z : ℕ} {X Y : ℤ}
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma order_case (ht : 0<t) (hz : t=z^3 ∨ t=2*z^3)
    (p : Nat.Primes) (hd : p.val ∣ t) :
    3 ≤ t.factorization p.val ∨ (p.val=2 ∧ t.factorization p.val=1) := by
  have hpos : 0<z := by
    by_contra! h
    have h0 : z=0 := by omega
    simp [h0] at hz; omega
  have hf := Full.pow hpos 3
  rcases hz with rfl|rfl
  · exact .inl (hf _ p.property hd)
  rw [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) (pow_ne_zero 3 hpos.ne'),
    Finsupp.add_apply]
  by_cases h : p.val ∣ z^3
  · have hh := hf _ p.property h
    exact .inl (by omega)
  have e : p.val=2 := (Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp
    ((p.property.dvd_mul.mp hd).resolve_right h)
  right
  refine ⟨e,?_⟩
  rw [Nat.factorization_eq_zero_of_not_dvd h,add_zero,e,Nat.prime_two.factorization,
    Finsupp.single_eq_same]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def price (t u v : ℕ) (p : Nat.Primes) : ℝ :=
  xTarget t u v p - (0.441-xEven t)*(if p.val=2 then 1 else 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma lower (p : Nat.Primes) : price t u v p ≤ xTarget t u v p := by
  unfold price xEven
  split_ifs <;> linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma local_price (h : OrderTriple.Signed t u v X Y) (hz : t=z^3 ∨ t=2*z^3)
    (fu : Full 3 u) (fv : Full 3 v)
    (p : Nat.Primes) {w i x y : PadicAlgCl p.val}
    (hw : Shape.hex.Root w) (hi : i^2 = -1) (hx : x^4 = X) (hy : y^4 = Y) :
    paidOrbit w i x y (price t u v p) := by
  suffices hs : paidOrbit w i x y (xTarget t u v p) ∨
      paidOrbit w i x y (price t u v p) by
    rcases hs with ⟨d,hd,he⟩|hpaid
    · exact ⟨d,hd,by linarith only [he,lower (t:=t) (u:=u) (v:=v) p]⟩
    · exact hpaid
  by_cases ht : p.val ∣ t
  · have hu := cop_not h.sum.ab ht
    have hv := cop_not h.sum.ac ht
    rcases order_case h.sum.a_pos hz p ht with hm|⟨hp,hm⟩
    · left
      exact paid_measured hi hw hm (hx.symm ▸ h.at_left hv)
        (by rw [hx,hy]; exact h.jet_diff) (price_X_on ht hm hu hv)
    right
    apply paid_uniform hi
    intro r hr
    rw [hy] at hr
    have he : VExact p.val (x^4-r^4) 1 := by
      rw [hx,hr]
      have hv' := (h.jet_diff (p:=p.val)).val
      rwa [hm,Nat.cast_one] at hv'
    apply (local_one hp hw hi (hx.symm ▸ h.at_left hv) (hr.symm ▸ h.at_right hu) he).mono
    rw [price,xTarget,cost_zero hu,cost_zero hv,hm]
    norm_num [cost,hp]
  left
  apply paid_uniform hi
  intro r hr
  rw [hy] at hr
  by_cases hu : p.val ∣ u
  · have hv := cop_not h.sum.bc hu
    rw [price_X_off ht hv]
    exact local_X_off hw hi (fu _ p.property hu)
      (hx.symm ▸ h.at_left hv) (hr.symm ▸ h.jet_right) (rational_power (p:=p) hx hr)
  by_cases hv : p.val ∣ v
  · rw [show xTarget t u v p = xTarget t v u p by simp only [xTarget,add_comm (cost u p)],
      price_X_off ht hu]
    apply local_swap
    simpa [add_comm r x] using local_X_off hw (by rw [neg_sq,hi] : (-i)^2 = -1)
      (fv _ p.property hv) (x:=r) (y:=x)
      (hr.symm ▸ h.at_right hu) (hx.symm ▸ h.jet_left) (rational_power (p:=p) hr hx)
  have hp : p.val ≠ 2 := by
    intro he
    rw [he] at ht hu hv
    exact hv (h.even ht hu)
  rw [price_X_off ht hv,xOff,ite_eq_right hp,vanishes hu]
  simp only [show (0:ℕ) ≠ 3 by decide,↓reduceIte,neg_zero,zero_div]
  exact local_X_unit hp hw hi (hx.symm ▸ h.at_left hv) (hr.symm ▸ h.at_right hu)
    (by rw [hx,hr]; exact (h.at_diff ht).val)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma price_sum (t u v : ℕ) : HasPrimeSum (price t u v)
    (0.10729*log t - 0.00720*mass t - (mass u + mass v)/24 -
      xEven t*log 2 - 5/36*log 3 - (0.441-xEven t)*log 2) :=
  (sum_x t u v).sub (HasPrimeSum.two.const_mul (0.441-xEven t))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma master (hg : Comparison .X) (h : PrimitiveSum t u v)
    (hz : t=z^3 ∨ t=2*z^3) (fu : Full 3 u) (fv : Full 3 v) (huv : u ≤ v) :
    primeSum (price t u v) ≤ logHt t u v / 12 +
      (if u+v=t then 0.368 else 0.3652) + log 3 / 4 + phiX := by
  obtain ⟨X,Y,hs⟩ := OrderTriple.signed h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 4 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 4 by decide)
  obtain ⟨i,hi⟩ := Shape.square.exists_root Qbar
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  have hy' (j) : rot i y j ^ 4 = Y := (rot_pow i y hi j).trans hy
  have hn (j) := hs.branch_ne (by decide) hx (hy' j)
  have ha (j) : i*(x+rot i y j) ≠ 0 := mul_ne_zero hi.ne_zero (hn j).1
  refine hg w (fun j => i*(x+rot i y j)) (fun j => x-rot i y j) _ _ hw
    (fun j => ⟨ha j,(hn j).2⟩) ?_ (price_sum t u v).fin ?_ ?_
  · intro j z hz
    have hnz : z^3 ≠ 0 := hz.symm ▸ div_ne_zero (ha j) (hn j).2
    exact Quadratic.fourth_mark hw hs.ne hx (hy' j) (square_root hi)
      ((eq_div_iff (hn j).2).mp hz) hnz
  · intro σ
    simp only [map_mul,map_add,map_sub,rot_map,Fintype.card_fin,Nat.cast_ofNat]
    rw [branch_sum _ _ (square_root (hi.map σ))]
    exact mul_le_mul_of_nonneg_left (hs.archX huv (square_root (hi.map σ))
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])) (by norm_num)
  · intro p σ
    simp only [map_mul,map_add,map_sub,rot_map,Fintype.card_fin,Nat.cast_ofNat]
    exact local_price hs hz fu fv p (hw.map σ) (square_root (hi.map σ))
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem pairMassBound {n : ℕ} (hn : 0 < n) : mass n ≤ log n := by
  have hd : (base n)^3 ∣ n := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero 3 (base_pos n).ne') hn.ne').mp
    rw [Nat.factorization_pow]
    intro p
    rw [Finsupp.smul_apply, base_factorization]
    split
    · rename_i h
      rw [(Finset.mem_filter.mp h).2.2]
      norm_num
    · simp
  have hle : ((base n : ℝ)^3) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd hn hd
  have hpos : 0 < (base n : ℝ) := by exact_mod_cast base_pos n
  have hl := log_le_log (pow_pos hpos 3) hle
  rw [log_pow, Nat.cast_ofNat] at hl
  exact hl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma sorted_bound (h : PrimitiveSum t u v)
    (hz : t=z^3 ∨ t=2*z^3) (fu : Full 3 u) (fv : Full 3 v)
    (mu : mass u=0) (mv : mass v=0) (huv : u ≤ v)
    (hH : 4 * max t (max u v) ≤ 5*t) : max t (max u v) < 2^70 := by
  have hg : Comparison .X :=
    Completion.Suffices.comparison (Realization.suffices_bound .X)
  have he := master hg h hz fu fv huv
  rw [(price_sum t u v).eq,mu,mv] at he
  have hc : (if u+v=t then (0.368:ℝ) else 0.3652) ≤ 0.368 := by split <;> norm_num
  have ht := h.a_pos
  have hp : 0 < max t (max u v) := lt_of_lt_of_le ht (le_max_left ..)
  have hr : logHt t u v ≤ log t+1/4 := by
    have hh : (max t (max u v):ℕ) ≤ (5/4:ℝ)*t := by
      have hh' : (4:ℝ)*(max t (max u v):ℕ) ≤ 5*t := by exact_mod_cast hH
      linarith only [hh']
    have hl := log_le_log (by exact_mod_cast hp) hh
    rw [log_mul (by norm_num) (by positivity)] at hl
    unfold logHt
    linarith only [hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)]
  by_contra! hhi
  have hv : (2:ℝ)^70 ≤ (max t (max u v):ℕ) := by exact_mod_cast hhi
  have hl := log_le_log (by positivity) hv
  rw [log_pow,Nat.cast_ofNat] at hl
  change 70*log 2 ≤ logHt t u v at hl
  linarith only [he,hc,hr,hl,pairMassBound ht,phiX_lt,
    log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

end Dyadic

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_height {J A B z : ℕ} (h : PrimitiveSum J A B)
    (hj : J=z^3 ∨ J=2*z^3) (ha : Full 3 A) (hb : Full 3 B)
    (ma : OrderTriple.mass A=0) (mb : OrderTriple.mass B=0)
    (hH : 4 * max J (max A B) ≤ 5*J) : max J (max A B) < 2^70 := by
  rcases le_total A B with hle|hle
  · exact Dyadic.sorted_bound h hj ha hb ma mb hle hH
  · rw [max_comm A B] at hH ⊢
    exact Dyadic.sorted_bound h.acb hj hb ha mb ma hle hH

end Quartic.OrderFive
end

-- SixthUpper
namespace LargePairReview
open OAI.NumberTheory.Beal

structure SixthSmall : Prop where
  odd : ∀ a b z : ℕ, Odd a → Odd b → b < a → a ≤ 16384 → b ≤ 16384 →
    0 < z → Nat.Coprime a b →
    (a^5+b^5=2*z^3 ∨ a^5=2*z^3+b^5) → False
  dyadic : ∀ a b z : ℕ, Odd a → 0 < b → a ≤ 16384 → b ≤ 16384 →
    0 < z → Nat.Coprime a b →
    (a^5+8*b^5=z^3 ∨ a^5=z^3+8*b^5 ∨ 8*b^5=z^3+a^5) → False

namespace SixthUpper

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma mass_zero {n : ℕ}
    (hf : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n → 5 ≤ n.factorization p) :
    OrderTriple.mass n=0 := by
  have he : OrderTriple.selected n = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hpr := OrderTriple.selected_prime hp
    rw [OrderTriple.selected,Finset.mem_filter] at hp
    obtain ⟨hp',hp5,hp3⟩ := hp
    have ht := hf p hpr hp5 (Nat.mem_primeFactors.mp hp').2.1
    omega
  simp [OrderTriple.mass,OrderTriple.base,he]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma mass_fifth {a : ℕ} (ha : 0 < a) : OrderTriple.mass (a^5)=0 :=
  mass_zero (fun p hp _ hd => Full.pow ha 5 p hp hd)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma eight_fifth {b : ℕ} (hb : 0 < b) :
    Full 3 (8*b^5) ∧ OrderTriple.mass (8*b^5)=0 := by
  have h8 : Full 3 8 := Full.pow (by decide : 0 < (2:ℕ)) 3
  have hb5 := Full.pow hb 5
  have add (p : ℕ) : (8*b^5).factorization p =
      (8:ℕ).factorization p+(b^5).factorization p := by
    rw [Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply]
  constructor
  · intro p hp hd
    rw [add]
    rcases hp.dvd_or_dvd hd with h2|h5
    · exact (h8 _ hp h2).trans (Nat.le_add_right ..)
    · exact ((hb5.mono (by decide : 3 ≤ 5)) _ hp h5).trans (Nat.le_add_left ..)
  · apply mass_zero
    intro p hp hp5 hd
    rw [add]
    rcases hp.dvd_or_dvd hd with h2|h5
    · have hp2 := hp.dvd_of_dvd_pow (show p ∣ 2^3 by exact h2)
      have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
      omega
    · exact (hb5 _ hp h5).trans (Nat.le_add_left ..)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma first {A B J : ℕ} (hA : 0 < A) (hB : 0 < B) (hJ : 0 < J)
    (hc : Nat.Coprime A B) (he : A+B=J ∨ A=J+B ∨ B=J+A) :
    PrimitiveSum J A B := by
  have h := Quartic.primitive hA hB hJ hc he
  exact ⟨hJ,hA,hB,h.ab.symm,hc,h.bc,by omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma base_bound {a : ℕ} (h : a^5 < 2^70) : a ≤ 16384 := by
  by_contra! h'
  have hp := Nat.pow_le_pow_left h'.le 5
  exact h.not_ge (by exact hp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma small_odd {a b z : ℕ} (tests : SixthSmall) (ha : Odd a) (hb : Odd b)
    (hz : 0 < z) (hab : Nat.Coprime a b)
    (he : a^5+b^5=2*z^3 ∨ a^5=2*z^3+b^5)
    (hlt : b^5 < a^5) (hclose : 4*a^5 ≤ 5*(2*z^3)) : False := by
  have ha0 : 0 < a := by have := Nat.odd_iff.mp ha; omega
  have hb0 : 0 < b := by have := Nat.odd_iff.mp hb; omega
  have h : PrimitiveSum (2*z^3) (a^5) (b^5) :=
    first (pow_pos ha0 5) (pow_pos hb0 5) (by positivity) (hab.pow 5 5) (by omega)
  have bd := Quartic.OrderFive.dyadic_height h (z:=z) (.inr rfl)
    ((Full.pow ha0 5).mono (by decide)) ((Full.pow hb0 5).mono (by decide))
    (mass_fifth ha0) (mass_fifth hb0) (by omega)
  have hba : b < a := by
    by_contra! hn
    exact hlt.not_ge (Nat.pow_le_pow_left hn 5)
  exact tests.odd a b z ha hb hba (base_bound (by omega)) (base_bound (by omega)) hz hab he

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma small_even {a b z : ℕ} (tests : SixthSmall) (ha : Odd a) (hb : 0 < b)
    (hz : 0 < z) (hab : Nat.Coprime a b)
    (he : a^5+8*b^5=z^3 ∨ a^5=z^3+8*b^5 ∨ 8*b^5=z^3+a^5)
    (ha' : 4*a^5 ≤ 5*z^3) (hb' : 4*(8*b^5) ≤ 5*z^3) : False := by
  have ha0 : 0 < a := by have := Nat.odd_iff.mp ha; omega
  have hc : Nat.Coprime (a^5) (8*b^5) :=
    ((ha.coprime_two_right.pow_right 3).mul_right (hab.pow_right 5)).pow_left 5
  have h : PrimitiveSum (z^3) (a^5) (8*b^5) :=
    first (pow_pos ha0 5) (by positivity) (by positivity) hc he
  obtain ⟨fb,mb⟩ := eight_fifth hb
  have bd := Quartic.OrderFive.dyadic_height h (z:=z) (.inl rfl)
    ((Full.pow ha0 5).mono (by decide)) fb (mass_fifth ha0) mb (by omega)
  exact tests.dyadic a b z ha hb (base_bound (by omega)) (base_bound (by omega)) hz hab he

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma split_larger {u v y z : ℕ} (tests : SixthSmall)
    (hu : 0 < u) (hv : 0 < v) (hy : 1 < y) (hz : 0 < z)
    (hco : Nat.Coprime u v) (he : v^2+y^5=u^2)
    (hside : u=z^3 ∨ v=z^3) (hc : y^5<(z^3)^2) : False := by
  have hlt : v < u := by
    have hpos : 0 < y^5 := by positivity
    by_contra! hle
    exact (Nat.pow_le_pow_left hle 2).not_gt (by omega)
  have hclose : 2*(u+v) ≤ 5*z^3 := by
    rcases hside with h | h
    · omega
    · rw [← h] at hc ⊢
      by_contra! hn
      have hh := Nat.pow_le_pow_left (show 3*v ≤ 2*u by omega) 2
      nlinarith only [he,hc,hh,sq_nonneg v]
  rcases FctQuarticProof.split_diff hu hv hy (by decide : 5 ≤ 5) hco he with
    ⟨a,b,hab,ha,hb,hplus,hminus,_⟩ | ⟨a,b,hab,ha,hyab,heq⟩
  · exact small_odd tests ha hb hz hab (by omega) (by omega) (by omega)
  · have hb : 0 < b := by
      by_contra! h0
      rw [show b=0 by omega,mul_zero] at hyab
      omega
    rw [show (2:ℕ)^(5-1)=16 by decide] at heq
    exact small_even tests ha hb hz hab (by omega) (by omega) (by omega)

end SixthUpper

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem sixth_larger {x y z : ℕ} (tests : SixthSmall) (hx : 1 < x) (hy : 1 < y)
    (hz : 1 < z) (_hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z)
    (_hyz : Nat.Coprime y z) (he : Eqn x y z 5 6) (hc : y^5 < z^6) : False := by
  have hsq : (z^3)^2=z^6 := by rw [← pow_mul]
  have hz3 : 0 < z^3 := by positivity
  have hy5 : y^5 < (z^3)^2 := by rw [hsq]; exact hc
  unfold Eqn at he
  rcases he with he | he | he
  · exact SixthUpper.split_larger tests hz3 (by omega) hy (by omega)
      (hxz.symm.pow_left 3) (by rw [hsq,he]) (.inl rfl) hy5
  · omega
  · exact SixthUpper.split_larger tests (by omega) hz3 hy (by omega)
      (hxz.pow_right 3) (by rw [hsq,add_comm,he]) (.inr rfl) hy5

end LargePairReview

-- SlimFinish
namespace LargePairReview
open OAI.NumberTheory.Beal Quartic.OrderFive
variable {x y z k : ℕ}
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma fifth_primitive (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z) (hyz : Nat.Coprime y z)
    (he : Eqn x y z 5 k) : PrimitiveSum (y^5) (x^2) (z^k) := by
  refine ⟨pow_pos (by omega) _,pow_pos (by omega) _,pow_pos (by omega) _,
    hxy.symm.pow _ _,hxz.pow _ _,hyz.pow _ _,?_⟩
  unfold Eqn at he
  omega

end LargePairReview
