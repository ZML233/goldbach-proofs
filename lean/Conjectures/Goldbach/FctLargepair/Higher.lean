import Mathlib
import Conjectures.Erdos.Oai14Beal.EdwardsPart01
import Conjectures.Goldbach.FctLargepair.Bridge.QHexBox
import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2
import Conjectures.Goldbach.FctLargepair.Heights

/-
SPDX-License-Identifier: Apache-2.0
Bounds and finite certificates for the primitive equation with powers 2,j,k.
The comparison and mask arguments adapt the registered FctQuartic and
OpenAI NumberTheory Beal and OrderTriple constructions to these signatures.
All arithmetic checks use closed natural number expressions.
-/

-- SevenRegular
noncomputable section
namespace LargePairReview
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Quartic Quartic.OrderFive

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def SevenChecks : Prop :=
  ∀ i u k w x : ℕ, 5 ≤ i → i ≤ 58 → u ≤ 3326 →
    7 ≤ k → k ≤ 73 → Odd k → 1 ≤ w → w ≤ 189 →
    (3*w^2)^k < 2^117 → Nat.Coprime (u^(2*i)) ((3*w^2)^k) →
    x^2+(3*w^2)^k=u^(2*i) → False

namespace HighPair
variable {A J C x y z j k : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def price : Pricing := ⟨0.104482,0.2476,5/36,0⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma local_pair (h : PrimitiveSum A J C) (fa : Full 7 A)
    (fj : Full 2 J) (fc : Full 7 C) :
    LocalPairWith A J C (price.gain A C) := by
  intro X Y hX hY hd p ω x y a b hw hx hy ha hb
  by_cases hp : p.val ∣ A
  · obtain ⟨f,g,hf,hg,hs⟩ := Active.measured (s:=true) p h fa hp hX hY hd hw hx hy ha hb
    refine ⟨f,g,hf,hg,?_⟩
    simp only [price,Pricing.gain,Active.target,Active.rate,Active.cost2,
      Active.cost3,ite_true,zero_mul,sub_zero] at hs ⊢
    linarith only [hs,(Hex.bounds3 p).1]
  have hh : price.gain A C p ≤ Off.base p.val := by
    have hz := Nat.factorization_eq_zero_of_not_dvd hp
    simp only [price,Pricing.gain,hz,Nat.cast_zero,zero_mul,mul_zero,sub_zero]
    unfold Off.base DegreeSix.w Hex.w3
    split_ifs <;> norm_num
  have hc : Full 6 C := fc.mono (by decide)
  refine ⟨Off.base p.val,Off.base p.val,
    Off.unmeasured_six p h fj hc hp hX hY hd hw hx hy ha hb,
    Off.unmeasured_six p h fj hc hp hX hY hd hw hx hy (by rw [neg_sq,ha] : (-a)^2=y+x) hb,
    by linarith only [hh]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma regular (h : PrimitiveSum A J C) (hc : C ≤ A)
    (e : Estimates price A J C) : max A (max J C) < 2^48 := by
  have hm : logHt A J C ≤ log A + log 2 := by
    rw [← log_mul (by have := h.a_pos; positivity) (by norm_num)]
    apply log_le_log
    · exact_mod_cast lt_of_lt_of_le h.a_pos (le_max_left A (max J C))
    exact_mod_cast (show max A (max J C) ≤ A*2 by have := h.b_le; omega)
  have hn := e.standard
  norm_num [price,Pricing.fee] at hn
  by_contra! hh
  have hM : (2:ℝ)^48 ≤ (max A (max J C) : ℕ) := by exact_mod_cast hh
  have hl := log_le_log (by positivity) hM
  rw [log_pow,Nat.cast_ofNat] at hl
  change 48*log 2 ≤ logHt A J C at hl
  linarith only [hm,hn,hl,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma cancel_square {n r : ℕ} (hr : 0< r) (hs : IsSquare (r^2*n)) : IsSquare n := by
  obtain ⟨s,es⟩ := hs
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(s:ℚ)/r,?_⟩
  rw [← sq,div_pow,eq_div_iff (by positivity)]
  exact_mod_cast (show n*r^2=s^2 by rw [mul_comm n,es,sq s])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma normalize_left (hy : 1< y) (hj : 7≤ j) (hn : j≠8)
    (hs : IsSquare (y^j)) : ∃ u i : ℕ, 1< u ∧ 5≤ i ∧ y^j=u^(2*i) := by
  rcases Nat.even_or_odd j with ⟨m,hm⟩ | ⟨m,hm⟩
  · exact ⟨y,m,hy,by omega,by rw [show j=2*m by omega]⟩
  have hi : IsSquare y := by
    apply cancel_square (r:=y^m) (by positivity)
    rwa [←pow_mul,Nat.mul_comm m 2,←pow_succ,←hm]
  obtain ⟨u,hu⟩ := hi
  have hpos : 1< u := by
    by_contra! hle
    have := Nat.mul_le_mul hle hle
    omega
  exact ⟨u,j,hpos,by omega,by rw [hu,←sq,pow_mul]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma normalize_right (hz : 1< z) (hs : IsSquare (3*z^k)) :
    Odd k ∧ ∃ w : ℕ, 1≤ w ∧ z=3*w^2 := by
  rcases Nat.even_or_odd k with ⟨m,hm⟩ | ho
  · have h3 : IsSquare (3:ℕ) := by
      apply cancel_square (r:=z^m) (by positivity)
      rwa [mul_comm,←pow_mul,show m*2=k by omega]
    obtain ⟨n,hn⟩ := h3
    rcases le_or_gt n 1 with h|h
    · have := Nat.mul_le_mul h h
      omega
    · have := Nat.mul_le_mul (show 2≤ n by omega) (show 2≤ n by omega)
      omega
  refine ⟨ho,?_⟩
  obtain ⟨m,hm⟩ := ho
  have h3 : IsSquare (3*z) := by
    apply cancel_square (r:=z^m) (by positivity)
    rwa [←pow_mul,show m*2=2*m by omega,
      show z^(2*m)*(3*z)=3*z^(2*m+1) by rw [pow_succ]; ring,←hm]
  obtain ⟨u,hu⟩ := h3
  have hd : 3 ∣ u*u := by rw [←hu]; exact dvd_mul_right _ _
  obtain ⟨w,hw⟩ := (Nat.prime_three.dvd_mul.mp hd).elim id id
  rw [hw] at hu
  have he : z=3*w^2 := by nlinarith only [hu]
  exact ⟨w,by by_contra! h0; rw [show w=0 by omega] at he; norm_num at he; omega,he⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma exceptional (checks : SevenChecks) (hy : 1< y) (hz : 1< z)
    (hj : 7≤ j) (hk : 7≤ k) (hn : j≠8)
    (h : PrimitiveSum (y^j) (x^2) (z^k)) (hc : z^k≤ y^j)
    {X Y : ℤ} (hX : X.natAbs=y^j) (hY : Y.natAbs=x^2) (hd : Y-X=z^k)
    (hb : IsSquare (-4*(X:ℚ)/(3*((z^k:ℕ):ℚ)))) : False := by
  obtain ⟨e,sa⟩ := dominant_bad h ⟨x,sq x⟩ hc hX hY hd hb
  obtain ⟨u,i,hu,hi,eu⟩ := normalize_left hy hj hn sa
  have ha : Full 10 (y^j) := by
    rw [eu]
    exact (Full.pow (by omega : 0< u) (2*i)).mono (by omega)
  have fc : Full 4 (z^k) := (Full.pow (by omega : 0< z) k).mono (by omega)
  have bd := exceptional_bound h ha (square_full ⟨x,sq x⟩ h.b_pos) fc e
  have hf := (bad_product h hX hb).2
  have sc : IsSquare (3*z^k) := by
    apply cancel_square (r:=u^i) (by positivity)
    rw [←pow_mul,show i*2=2*i by omega,←eu,
      show y^j*(3*z^k)=3*y^j*z^k by ring]
    exact hf
  obtain ⟨ho,w,hw,ew⟩ := normalize_right hz sc
  have ac := h.ac
  rw [eu,ew] at bd e ac
  have hi' : i≤58 := by
    by_contra! hh
    have hm := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show 117≤2*i by omega)).trans (Nat.pow_le_pow_left (show 2≤ u by omega) (2*i))
    omega
  have hu' : u≤3326 := by
    by_contra! hh
    have hm := (Nat.pow_le_pow_left (show 3327≤ u by omega) 10).trans
      (Nat.pow_le_pow_right (by omega : 0< u) (show 10≤2*i by omega))
    have hn' : 2^117 ≤ (3327:ℕ)^10 := by decide
    omega
  have hk' : k≤73 := by
    by_contra! hh
    have h3 : 3≤3*w^2 := by simpa using Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hw 2)
    have hm := (Nat.pow_le_pow_right (by decide : 0<(3:ℕ))
      (show 74≤ k by omega)).trans (Nat.pow_le_pow_left h3 k)
    have hn' : 2^117 ≤ (3:ℕ)^74 := by decide
    omega
  have hw' : w≤189 := by
    by_contra! hh
    have h3 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (show 190≤ w by omega) 2)
    have hwpos : 0< w := by omega
    have hm := (Nat.pow_le_pow_left h3 7).trans
      (Nat.pow_le_pow_right (by positivity : 0<3*w^2) hk)
    have hn' : 2^117 ≤ (3*(190:ℕ)^2)^7 := by decide
    omega
  exact checks i u k w x hi hi' hu' hk hk' ho hw hw' (by omega) ac e.symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma cut8 (hk : 7≤ k) : Cut 8 k := by
  intro x y z hx hy hz hxy hxz hyz he
  have hh := LargePairReview.quarticBound k (by omega) x (y^2) z hx
    (Nat.one_lt_pow (by decide : 2 ≠ 0) hy) hz (hxy.pow_right 2) hxz (hyz.pow_left 2)
  rw [show (y^2)^4=y^8 by rw [←pow_mul]] at hh
  apply hh
  unfold Eqn at he
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma ordered (checks : SevenChecks) (hj : 7≤ j) (hk : 7≤ k) (hn : j≠8)
    (hy : 1< y) (hz : 1< z) (h : PrimitiveSum (y^j) (x^2) (z^k))
    (hc : z^k ≤ y^j) : max (x^2) (max (y^j) (z^k)) ≤ 902576261010649 := by
  obtain ⟨X,Y,hX,hY,hd⟩ := DegreeSix.signed h
  by_cases hb : IsSquare (-4*(X:ℚ)/(3*((z^k:ℕ):ℚ)))
  · exact False.elim (exceptional checks hy hz hj hk hn h hc hX hY hd hb)
  have hl : LocalPairWith (y^j) (x^2) (z^k) (price.gain (y^j) (z^k)) :=
    local_pair h ((Full.pow (by omega : 0< y) j).mono hj)
      (square_full ⟨x,sq x⟩ h.b_pos) ((Full.pow (by omega : 0< z) k).mono hk)
  have he := regular_estimates (P:=price) hl h hX hY hd hb
  have hm := regular h hc he
  omega
end HighPair

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem seven_regular (checks : SevenChecks) (j k : ℕ) (hj : 7≤ j) (hk : 7≤ k) : Cut j k := by
  by_cases he : j=8
  · subst j; exact HighPair.cut8 hk
  by_cases he' : k=8
  · subst k; exact swap_cut (HighPair.cut8 hj)
  intro x y z hx hy hz hxy hxz hyz hn
  have h : PrimitiveSum (y^j) (x^2) (z^k) := by
    refine ⟨pow_pos (by omega) _,pow_pos (by omega) _,pow_pos (by omega) _,
      hxy.symm.pow _ _,hxz.pow _ _,hyz.pow _ _,?_⟩
    unfold Eqn at hn
    omega
  rcases le_total (z^k) (y^j) with h₁|h₂
  · exact HighPair.ordered checks hj hk he hy hz h h₁
  · rw [max_comm (y^j) (z^k)]
    exact HighPair.ordered checks hk hj he' hz hy h.cba h₂

end LargePairReview
end

-- SevenCheck
noncomputable section
namespace LargePairReview.SevenCheck
open OAI.NumberTheory.Beal

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def mods : List ℕ :=
  [16,5,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,
    193,197,229,233,241,257,269]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def mask (i C q : ℕ) : ℕ := Pair.basic 2 (2*i) q 1 0 3327 C

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def reject (i C u : ℕ) : Bool := (u.pow (2*i)).gcd C != 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def row (i C : ℕ) : Bool :=
  (2^117:ℕ).ble C ||
    Pair.allBits (reject i C) 12 0 (Pair.sift (mask i C) mods (Pair.low 3327))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def block (i : ℕ) : Bool :=
  (List.range' 3 34).all fun j =>
    (List.range' 1 189).all fun w => row i ((3*w^2)^(2*j+1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Certified : Prop := ∀ i : ℕ, 5 ≤ i → i ≤ 58 → block i = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma exclude {i u C x : ℕ} (hu : u ≤ 3326) (hc : C < 2^117)
    (hco : Nat.Coprime (u^(2*i)) C) (he : x^2+C=u^(2*i))
    (hr : row i C = true) : False := by
  have hp : Pair.HasPower 2 (2*i) C (u:ℤ) := by
    refine ⟨x,?_⟩
    have hi : (x:ℤ)^2+(C:ℤ)=(u:ℤ)^(2*i) := by exact_mod_cast he
    rw [←hi,show (C:ℤ)-((x:ℤ)^2+C) = -((x^2:ℕ):ℤ) by push_cast; ring,
      Int.natAbs_neg,Int.natAbs_natCast]
  have hm (q : ℕ) (hq : q ∈ mods) : (mask i C q).testBit u := by
    have hpos : ∀ q ∈ mods, 0 < q := by decide
    unfold mask
    apply Pair.basic_bit' hp (hpos q hq) (by omega : u<3327)
    simp
  have hb := Pair.sift_bit (f:=mask i C) (l:=mods) hm (Pair.testBit_low (by omega : u<3327))
  rw [row,Bool.or_eq_true,Nat.ble_eq] at hr
  have hv := Pair.allBits_ok (hr.resolve_left (not_le.mpr hc)) hb
  rw [zero_add] at hv
  change (Nat.gcd (u^(2*i)) C != 1) = true at hv
  simp [hco.gcd_eq_one] at hv

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem complete (c : Certified) : SevenChecks := by
  intro i u k w x hi hi' hu hk hk' ho hw hw' hc hco he
  have hb := c i hi hi'
  unfold block at hb
  obtain ⟨j,hj⟩ := ho
  have hm : j ∈ List.range' 3 34 := List.mem_range'.mpr ⟨j-3,by omega,by omega⟩
  have hn : w ∈ List.range' 1 189 := List.mem_range'.mpr ⟨w-1,by omega,by omega⟩
  have hr := List.all_eq_true.mp (List.all_eq_true.mp hb j hm) w hn
  rw [hj] at hc hco he
  exact exclude hu hc hco he hr
end LargePairReview.SevenCheck
end

-- SevenBlocks
namespace LargePairReview.SevenCheck
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot05 : block 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot06 : block 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot07 : block 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot08 : block 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot09 : block 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot10 : block 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot11 : block 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot12 : block 12 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot13 : block 13 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot14 : block 14 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot15 : block 15 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot16 : block 16 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot17 : block 17 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot18 : block 18 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot19 : block 19 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot20 : block 20 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot21 : block 21 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot22 : block 22 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot23 : block 23 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot24 : block 24 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot25 : block 25 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot26 : block 26 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot27 : block 27 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot28 : block 28 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot29 : block 29 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot30 : block 30 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot31 : block 31 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot32 : block 32 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot33 : block 33 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot34 : block 34 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot35 : block 35 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot36 : block 36 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot37 : block 37 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot38 : block 38 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot39 : block 39 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot40 : block 40 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot41 : block 41 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot42 : block 42 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot43 : block 43 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot44 : block 44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot45 : block 45 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot46 : block 46 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot47 : block 47 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot48 : block 48 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot49 : block 49 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot50 : block 50 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot51 : block 51 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot52 : block 52 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot53 : block 53 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot54 : block 54 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot55 : block 55 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot56 : block 56 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot57 : block 57 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot58 : block 58 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem certified : Certified := by
  intro i h₁ h₂
  interval_cases i
  · exact slot05
  · exact slot06
  · exact slot07
  · exact slot08
  · exact slot09
  · exact slot10
  · exact slot11
  · exact slot12
  · exact slot13
  · exact slot14
  · exact slot15
  · exact slot16
  · exact slot17
  · exact slot18
  · exact slot19
  · exact slot20
  · exact slot21
  · exact slot22
  · exact slot23
  · exact slot24
  · exact slot25
  · exact slot26
  · exact slot27
  · exact slot28
  · exact slot29
  · exact slot30
  · exact slot31
  · exact slot32
  · exact slot33
  · exact slot34
  · exact slot35
  · exact slot36
  · exact slot37
  · exact slot38
  · exact slot39
  · exact slot40
  · exact slot41
  · exact slot42
  · exact slot43
  · exact slot44
  · exact slot45
  · exact slot46
  · exact slot47
  · exact slot48
  · exact slot49
  · exact slot50
  · exact slot51
  · exact slot52
  · exact slot53
  · exact slot54
  · exact slot55
  · exact slot56
  · exact slot57
  · exact slot58
end LargePairReview.SevenCheck

namespace LargePairReview

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem sevenChecks : SevenChecks := SevenCheck.complete SevenCheck.certified

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem seven_all (j k : ℕ) (hj : 7 ≤ j) (hk : 7 ≤ k) : Cut j k :=
  seven_regular sevenChecks j k hj hk

end LargePairReview

-- FiveExceptional
noncomputable section
namespace LargePairReview.FiveBox
open OAI.NumberTheory.Beal

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
def block (i : ℕ) : Bool :=
  (List.range' 1 1920).all fun w => SevenCheck.row i ((3*w^2)^5)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot05 : block 5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot06 : block 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot07 : block 7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot08 : block 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot09 : block 9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot10 : block 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot11 : block 11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot12 : block 12 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot13 : block 13 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot14 : block 14 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot15 : block 15 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot16 : block 16 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot17 : block 17 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot18 : block 18 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot19 : block 19 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot20 : block 20 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot21 : block 21 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot22 : block 22 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot23 : block 23 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot24 : block 24 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot25 : block 25 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot26 : block 26 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot27 : block 27 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot28 : block 28 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot29 : block 29 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot30 : block 30 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot31 : block 31 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot32 : block 32 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot33 : block 33 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot34 : block 34 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot35 : block 35 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot36 : block 36 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot37 : block 37 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot38 : block 38 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot39 : block 39 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot40 : block 40 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot41 : block 41 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot42 : block 42 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot43 : block 43 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot44 : block 44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot45 : block 45 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot46 : block 46 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot47 : block 47 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot48 : block 48 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot49 : block 49 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot50 : block 50 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot51 : block 51 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot52 : block 52 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot53 : block 53 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot54 : block 54 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot55 : block 55 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot56 : block 56 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot57 : block 57 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem slot58 : block 58 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem certified (i : ℕ) (h₁ : 5≤ i) (h₂ : i≤58) : block i = true := by
  interval_cases i
  · exact slot05
  · exact slot06
  · exact slot07
  · exact slot08
  · exact slot09
  · exact slot10
  · exact slot11
  · exact slot12
  · exact slot13
  · exact slot14
  · exact slot15
  · exact slot16
  · exact slot17
  · exact slot18
  · exact slot19
  · exact slot20
  · exact slot21
  · exact slot22
  · exact slot23
  · exact slot24
  · exact slot25
  · exact slot26
  · exact slot27
  · exact slot28
  · exact slot29
  · exact slot30
  · exact slot31
  · exact slot32
  · exact slot33
  · exact slot34
  · exact slot35
  · exact slot36
  · exact slot37
  · exact slot38
  · exact slot39
  · exact slot40
  · exact slot41
  · exact slot42
  · exact slot43
  · exact slot44
  · exact slot45
  · exact slot46
  · exact slot47
  · exact slot48
  · exact slot49
  · exact slot50
  · exact slot51
  · exact slot52
  · exact slot53
  · exact slot54
  · exact slot55
  · exact slot56
  · exact slot57
  · exact slot58

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
lemma exclude {i u w x : ℕ} (hi : 5≤ i) (hi' : i≤58) (hu : u≤3326)
    (hw : 1≤ w) (hw' : w≤1920) (hc : (3*w^2)^5 < 2^117)
    (hco : Nat.Coprime (u^(2*i)) ((3*w^2)^5))
    (he : x^2+(3*w^2)^5=u^(2*i)) : False := by
  have h := certified i hi hi'
  unfold block at h
  have hn : w ∈ List.range' 1 1920 := List.mem_range'.mpr ⟨w-1,by omega,by omega⟩
  exact SevenCheck.exclude hu hc hco he (List.all_eq_true.mp h w hn)
end LargePairReview.FiveBox

namespace LargePairReview.HighPair
open OAI.NumberTheory.Beal Quartic.OrderFive
variable {x y z j : ℕ}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
lemma exceptional_five (hy : 1< y) (hz : 1< z) (hj : 7≤ j) (hn : j≠8)
    (h : PrimitiveSum (y^j) (x^2) (z^5)) (hc : z^5≤ y^j)
    {X Y : ℤ} (hX : X.natAbs=y^j) (hY : Y.natAbs=x^2) (hd : Y-X=z^5)
    (hb : IsSquare (-4*(X:ℚ)/(3*((z^5:ℕ):ℚ)))) : False := by
  obtain ⟨e,sa⟩ := dominant_bad h ⟨x,sq x⟩ hc hX hY hd hb
  obtain ⟨u,i,hu,hi,eu⟩ := normalize_left hy hj hn sa
  have ha : Full 10 (y^j) := by
    rw [eu]
    exact (Full.pow (by omega : 0< u) (2*i)).mono (by omega)
  have fc : Full 4 (z^5) := (Full.pow (by omega : 0< z) 5).mono (by decide)
  have bd := exceptional_bound h ha (square_full ⟨x,sq x⟩ h.b_pos) fc e
  have hf := (bad_product h hX hb).2
  have sc : IsSquare (3*z^5) := by
    apply cancel_square (r:=u^i) (by positivity)
    rw [←pow_mul,show i*2=2*i by omega,←eu,
      show y^j*(3*z^5)=3*y^j*z^5 by ring]
    exact hf
  obtain ⟨_,w,hw,ew⟩ := normalize_right hz sc
  have ac := h.ac
  rw [eu,ew] at bd e ac
  have hi' : i≤58 := by
    by_contra! hh
    have hm := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show 117≤2*i by omega)).trans (Nat.pow_le_pow_left (show 2≤ u by omega) (2*i))
    omega
  have hu' : u≤3326 := by
    by_contra! hh
    have hm := (Nat.pow_le_pow_left (show 3327≤ u by omega) 10).trans
      (Nat.pow_le_pow_right (by omega : 0< u) (show 10≤2*i by omega))
    have hn' : 2^117 ≤ (3327:ℕ)^10 := by decide
    omega
  have hw' : w≤1920 := by
    by_contra! hh
    have h3 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (show 1921≤ w by omega) 2)
    have hm := Nat.pow_le_pow_left h3 5
    have hn' : 2^117 ≤ (3*(1921:ℕ)^2)^5 := by decide
    omega
  exact FiveBox.exclude hi hi' hu' hw hw' (by omega) ac e.symm

end LargePairReview.HighPair
end

-- WideMeasured
noncomputable section
namespace Quartic.OrderFive.Wide
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OrderTriple Shape DegreeSix

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower175by106 : 501346878/1000000000 ≤ log ((175:ℝ)/106) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 175 106 501346878 501346881 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower275by106 : 953332002/1000000000 ≤ log ((275:ℝ)/106) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 275 106 953332002 953332005 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain90S : 1.32166 ≤ gainX (fee true) 2.12 (9/2) (7/2) := by
  rw [gainX_cuts, cut_eval (z := 175/106), cut_eval (z := 275/106)] <;> norm_num <;>
    linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4, lower175by106, lower275by106]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower50by23 : 776528788/1000000000 ≤ log ((50:ℝ)/23) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 23 776528788 776528791 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower550by161 : 1228513912/1000000000 ≤ log ((550:ℝ)/161) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 550 161 1228513912 1228513915 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain90L : 0.64400 ≤ gainX (fee false) 1.61 (9/2) (7/2) := by
  rw [gainX_cuts, cut_eval (z := 50/23), cut_eval (z := 550/161)] <;> norm_num <;>
    linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, lower50by23, lower550by161]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower125by97 : 253602757/1000000000 ≤ log ((125:ℝ)/97) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 125 97 253602757 253602760 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower325by97 : 1209114202/1000000000 ≤ log ((325:ℝ)/97) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 325 97 1209114202 1209114205 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain92S : 1.09248 ≤ gainX (fee true) 1.94 (9/2) (5/2) := by
  rw [gainX_cuts, cut_eval (z := 125/97), cut_eval (z := 325/97)] <;> norm_num <;>
    linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4, lower125by97, lower325by97]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower125by67 : 623621116/1000000000 ≤ log ((125:ℝ)/67) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 125 67 623621116 623621119 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain92L : 0.4788 ≤ gainX (fee false) 1.34 (9/2) (5/2) := by
  rw [gainX_cuts, cut_eval (z := 125/67), cut_eval (z := 4)] <;> norm_num <;>
    linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, lower125by67]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower25by17 : 385662479/1000000000 ≤ log ((25:ℝ)/17) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 17 385662479 385662482 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower50by17 : 1078809660/1000000000 ≤ log ((50:ℝ)/17) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 17 1078809660 1078809663 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain93S : 0.81900 ≤ gainX (fee true) 1.36 (3) (2) := by
  rw [gainX_cuts, cut_eval (z := 25/17), cut_eval (z := 50/17)] <;> norm_num <;>
    linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4, lower25by17, lower50by17]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower150by71 : 747955416/1000000000 ≤ log ((150:ℝ)/71) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 150 71 747955416 747955419 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower250by71 : 1258781039/1000000000 ≤ log ((250:ℝ)/71) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 250 71 1258781039 1258781042 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain93L : 0.55925 ≤ gainX (fee false) 1.42 (4) (3) := by
  rw [gainX_cuts, cut_eval (z := 150/71), cut_eval (z := 250/71)] <;> norm_num <;>
    linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, lower150by71, lower250by71]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower50by29 : 544727174/1000000000 ≤ log ((50:ℝ)/29) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 29 544727174 544727177 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower650by261 : 912451954/1000000000 ≤ log ((650:ℝ)/261) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 650 261 912451954 912451957 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain110S : 1.64486 ≤ gainX (fee true) 2.61 (11/2) (9/2) := by
  rw [gainX_cuts, cut_eval (z := 50/29), cut_eval (z := 650/261)] <;> norm_num <;>
    linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4, lower50by29, lower650by261]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower25by11 : 820980551/1000000000 ≤ log ((25:ℝ)/11) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 11 820980551 820980554 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower325by99 : 1188705331/1000000000 ≤ log ((325:ℝ)/99) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 325 99 1188705331 1188705334 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain110L : 0.80952 ≤ gainX (fee false) 1.98 (11/2) (9/2) := by
  rw [gainX_cuts, cut_eval (z := 25/11), cut_eval (z := 325/99)] <;> norm_num <;>
    linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, lower25by11, lower325by99]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower350by247 : 348544816/1000000000 ≤ log ((350:ℝ)/247) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 350 247 348544816 348544819 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower750by247 : 1110684868/1000000000 ≤ log ((750:ℝ)/247) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 750 247 1110684868 1110684871 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain112S : 1.46167 ≤ gainX (fee true) 2.47 (11/2) (7/2) := by
  rw [gainX_cuts, cut_eval (z := 350/247), cut_eval (z := 750/247)] <;> norm_num <;>
    linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4, lower350by247, lower750by247]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower175by94 : 621491190/1000000000 ≤ log ((175:ℝ)/94) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 175 94 621491190 621491193 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower375by94 : 1383631242/1000000000 ≤ log ((375:ℝ)/94) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 375 94 1383631242 1383631245 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain112L : 0.67032 ≤ gainX (fee false) 1.88 (11/2) (7/2) := by
  rw [gainX_cuts, cut_eval (z := 175/94), cut_eval (z := 375/94)] <;> norm_num <;>
    linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, lower175by94, lower375by94]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower300by187 : 472673856/1000000000 ≤ log ((300:ℝ)/187) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 300 187 472673856 472673859 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower500by187 : 983499480/1000000000 ≤ log ((500:ℝ)/187) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 500 187 983499480 983499483 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain113S : 1.15745 ≤ gainX (fee true) 1.87 (4) (3) := by
  rw [gainX_cuts, cut_eval (z := 300/187), cut_eval (z := 500/187)] <;> norm_num <;>
    linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4, lower300by187, lower500by187]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower20by9 : 798507695/1000000000 ≤ log ((20:ℝ)/9) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 20 9 798507695 798507698 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower10by3 : 1203972803/1000000000 ≤ log ((10:ℝ)/3) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 10 3 1203972803 1203972806 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain113L : 0.72728 ≤ gainX (fee false) 1.80 (5) (4) := by
  rw [gainX_cuts, cut_eval (z := 20/9), cut_eval (z := 10/3)] <;> norm_num <;>
    linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, lower20by9, lower10by3]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def order (s : Bool) : ℕ := if s then 11 else 9
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rate (s : Bool) : ℝ := if s then 0.11155 else 0.1092
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def cost2 (s : Bool) : ℝ := if s then 1/6 else 0.1972
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def cost3 (s : Bool) : ℝ := if s then 0.035 else 0.0437
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def slope (j : Bool) : ℝ := if j then 0.15488 else 0.07765
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def base0 (s j : Bool) : ℝ :=
  if s then (if j then 1.64486 else 0.80952)
  else (if j then 1.32166 else 0.64400)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def base2 (s j : Bool) : ℝ :=
  if s then (if j then 1.46167 else 0.67032)
  else (if j then 1.09248 else 0.4788)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def base3 (s j : Bool) : ℝ :=
  if s then (if j then 1.15745 else 0.72728)
  else (if j then 0.81900 else 0.55925)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma extendOffer {p : ℕ} {j : Bool} {x y c d r : ℝ}
    (hr : r ≤ gainX (fee j) y c d) (hy : 0 ≤ y) (hd : d ≤ c) (hx : 0 ≤ x) :
    Offer (fee j) (c+x) (d+x) .X p (r+2*x*slope j) := by
  let u : ℝ := if j then 0.48 else 0.37
  have hu : 0 ≤ u := by cases j <;> norm_num [u]
  have lo : 2*slope j ≤ gainX (fee j) u 1 1 := by
    cases j <;> norm_num [u,slope] <;> linarith only [rowX1short,rowX1long]
  refine Offer.isoX (show 0 ≤ y+x*u by positivity) ?_
  have hi := gainX_inc (s:=fee j) (u:=u) (w:=y) hd hx
  linarith only [hi,hr,mul_le_mul_of_nonneg_left lo hx]

variable {s j : Bool} {p : Nat.Primes} {m : ℝ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma offer0 (j : Bool) (hm : (order s:ℝ) ≤ m) :
    Offer (fee j) (m/2) (m/2-1) .X p.val (base0 s j+(m-order s)*slope j) := by
  cases s <;> cases j
  · norm_num [order] at hm
    unfold base0 order
    convert extendOffer (p:=p.val) (x:=(m-9)/2) gain90L (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base0 order
    convert extendOffer (p:=p.val) (x:=(m-9)/2) gain90S (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base0 order
    convert extendOffer (p:=p.val) (x:=(m-11)/2) gain110L (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base0 order
    convert extendOffer (p:=p.val) (x:=(m-11)/2) gain110S (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma offer2 (j : Bool) (hm : (order s:ℝ) ≤ m) :
    Offer (fee j) (m/2) (m/2-2) .X p.val (base2 s j+(m-order s)*slope j) := by
  cases s <;> cases j
  · norm_num [order] at hm
    unfold base2 order
    convert extendOffer (p:=p.val) (x:=(m-9)/2) gain92L (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base2 order
    convert extendOffer (p:=p.val) (x:=(m-9)/2) gain92S (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base2 order
    convert extendOffer (p:=p.val) (x:=(m-11)/2) gain112L (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base2 order
    convert extendOffer (p:=p.val) (x:=(m-11)/2) gain112S (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma offer3 (j : Bool) (hm : (order s:ℝ) ≤ m) :
    Offer (fee j) (contact3 j (m/2)) (der3 j (m/2)) .X 3 (base3 s j+(m-order s)*slope j) := by
  have hh : 2 ≤ m/2 := by cases s <;> norm_num [order] at hm <;> linarith
  rw [der3_eq j hh]
  cases s <;> cases j
  · norm_num [order] at hm
    unfold base3 order
    unfold contact3 extra
    convert extendOffer (p:=3) (x:=(m-9)/2) gain93L (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base3 order
    unfold contact3 extra
    convert extendOffer (p:=3) (x:=(m-9)/2) gain93S (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base3 order
    unfold contact3 extra
    convert extendOffer (p:=3) (x:=(m-11)/2) gain113L (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base3 order
    unfold contact3 extra
    convert extendOffer (p:=3) (x:=(m-11)/2) gain113S (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def prize (s j : Bool) (p : Nat.Primes) (m : ℝ) : ℝ :=
  if p.val=2 then base2 s j+(m-order s)*slope j
  else if p.val=3 then base3 s j+(m-order s)*slope j + extra j
  else base0 s j+(m-order s)*slope j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def target (s : Bool) (p : Nat.Primes) (m : ℝ) : ℝ :=
  rate s*m - cost2 s*w p - cost3 s*Hex.w3 p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma prize_bound (p : Nat.Primes) (hm : (order s:ℝ) ≤ m) :
    2*target s p m ≤ prize s true p m + prize s false p m := by
  by_cases h₂ : p.val=2
  · cases s <;>
      norm_num [target,rate,cost2,cost3,w,Hex.w3,prize,h₂,base2,slope,order] at * <;> linarith
  by_cases h₃ : p.val=3
  · cases s <;>
      norm_num [target,rate,cost2,cost3,w,Hex.w3,prize,h₃,base3,slope,order,extra] at * <;> linarith
  cases s <;>
    norm_num [target,rate,cost2,cost3,w,Hex.w3,prize,h₂,h₃,base0,slope,order] at * <;> linarith

variable {ω x y a b t : PadicAlgCl p.val}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma near_local (j : Bool) (hm : (order s:ℝ) ≤ m)
    (hw : hex.Root ω) (va : VExact p.val a 0) (vb : VExact p.val b 0)
    (hz : JBound (a/b-ε j) (m/2) (m/2-w p-1)) :
    Local .X ω a b (prize s j p m) := by
  have h5 : 5 ≤ m := by cases s <;> norm_num [order] at hm <;> linarith
  apply local_zeros va vb
  intro u hu
  rw [← hu] at hz
  by_cases h₂ : p.val=2
  · rw [prize,if_pos h₂]
    have ht : JBound (u^3-ε j) (m/2) (m/2-2) := by
      exact hz.mono le_rfl (by norm_num [w,h₂] <;> linarith)
    exact net_active_two (by omega) hw ht (by linarith) (offer2 j hm)
  rw [show w p=0 by simp [w,h₂],sub_zero] at hz
  rw [prize,if_neg h₂]
  by_cases h₃ : p.val=3
  · rw [if_pos h₃]
    exact active3 h₃ hw (by linarith) (fun _ => by linarith) hz (offer3 j hm)
  rw [if_neg h₃]
  exact active_large h₃ hw (by linarith) hz (offer0 j hm)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma choose_sign (h : VBound p.val (t^2-1) (m/2+w p)) :
    VBound p.val (t-1) (m/2) ∨ VBound p.val (-t-1) (m/2) := by
  have v : VExact p.val (2 : PadicAlgCl p.val) (w p) := VExact.two
  rw [show t^2-1=(t-1)*(t+1) by ring] at h
  by_cases ha : VBound p.val (t-1) (m/2)
  · exact .inl ha
  right
  have hh : t-1 ≠ 0 := by intro he; exact ha (he ▸ VBound.zero)
  have hv := VExact.of_log (p:=p.val) hh
  have hlt := lt_of_not_ge (mt hv.bound_iff.mpr ha)
  have hz : VExact p.val (t-1) (w p) := by
    have hy := h.mul hv.inv.bound
    rw [mul_comm (t-1), mul_assoc, mul_inv_cancel₀ hh, mul_one] at hy
    have hv' := v.neg.add_of_lt hy (by linarith)
    rwa [show -(2:PadicAlgCl p.val)+(t+1)=t-1 by ring] at hv'
  have hu := h.mul hz.inv.bound
  rw [mul_comm (t-1), mul_assoc, mul_inv_cancel₀ hh, mul_one] at hu
  rw [show -t-1 = -(t+1) by ring]
  exact hu.neg.mono (by linarith)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma pair_core (hm : (order s:ℝ) ≤ m) (hw : hex.Root ω)
    (va : VExact p.val a 0) (vb : VExact p.val b 0)
    (hj : JBound ((a/b)^2-1) (m/2) (m/2-1))
    (hv : VBound p.val ((a/b)^2-1) (m/2+w p)) :
    ∃ f g : ℝ, Local .X ω a b f ∧ Local .X ω (-a) b g ∧ 2*target s p m ≤ f+g := by
  have h5 : 5 ≤ m := by cases s <;> norm_num [order] at hm <;> linarith
  have hw' := w_bounds p
  have aux {d : PadicAlgCl p.val} (vd : VExact p.val d 0)
      (hj' : JBound ((d/b)^2-1) (m/2) (m/2-1))
      (h : VBound p.val (d/b-1) (m/2)) :
      Local .X ω d b (prize s true p m) ∧ Local .X ω (-d) b (prize s false p m) := by
    have hh := (hj'.peel_one (two p) hw'.2 (h.mono (by linarith)) (by linarith)).tighten h
    refine ⟨near_local true hm hw vd vb hh, near_local false hm hw vd.neg vb ?_⟩
    simpa [ε,neg_div,sub_eq_add_neg,add_comm] using hh.neg
  rcases choose_sign hv with a₁|a₂
  · obtain ⟨h₁,h₂⟩ := aux va hj a₁
    exact ⟨_,_,h₁,h₂,prize_bound p hm⟩
  · obtain ⟨h₁,h₂⟩ := aux va.neg (by rw [neg_div,neg_sq]; exact hj)
      (by rw [neg_div]; exact a₂)
    rw [neg_neg] at h₂
    exact ⟨_,_,h₂,h₁,by rw [add_comm]; exact prize_bound p hm⟩

variable {A J C : ℕ} {X Y : ℤ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem measured (p : Nat.Primes) (h : PrimitiveSum A J C)
    (hf : Full (order s) A) (pa : p.val ∣ A)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    {ω x y a b : PadicAlgCl p.val} (hw : hex.Root ω)
    (hx : x^2=X) (hy : y^2=Y) (ha : a^2=y+x) (hb : b^2=y-x) :
    ∃ f g : ℝ, Local .X ω a b f ∧ Local .X ω (-a) b g ∧
      2*target s p (A.factorization p.val) ≤ f+g := by
  have pc : ¬p.val ∣ C := by
    intro d
    exact p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd pa d)
  have pj : ¬p.val ∣ J := by
    intro d
    exact p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa d)
  have hor : (order s:ℝ) ≤ A.factorization p.val := by
    exact_mod_cast hf _ p.property pa
  have hin : DegreeSix.Input p x (A.factorization p.val) :=
    DegreeSix.input hX h.a_pos hf (by cases s <;> norm_num [order]) hx
  have hn := Quartic.weak (p:=p) hY h.b_pos hy (u:=0)
    (fun d => (pj d).elim) (le_refl _)
  rw [zero_mul,sub_zero] at hn
  have hc := int_exact p (X := Y-X) (by omega) h.c_pos
  rw [Int.cast_sub,← hy,← hx,Nat.factorization_eq_zero_of_not_dvd pc,
      Nat.cast_zero,sq_sub_sq] at hc
  obtain ⟨va,vb⟩ := unit_factors hc.val (hn.val.add hin.bound.val) (hn.val.sub hin.bound.val)
  have near := hin.two_div ((hn.sub hin.bound).exact vb)
  have vv : VExact p.val (2:PadicAlgCl p.val) (w p) := VExact.two
  have hv := ((vv.mul hin.jet.val).div vb).bound
  have eq : 2*x/(y-x)=(a/b)^2-1 := by
    rw [div_pow,ha,hb]
    field_simp [vb.ne] <;> ring
  rw [eq] at near hv
  rw [← ha] at va
  rw [← hb] at vb
  apply pair_core hor hw
  · simpa using va.of_pow (by decide)
  · simpa using vb.of_pow (by decide)
  · exact near.mono le_rfl (le_max_right ..)
  · exact hv.mono (by linarith)

end Quartic.OrderFive.Wide
end

-- WideHeight
noncomputable section
namespace Quartic.OrderFive
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OrderTriple Shape DegreeSix
variable {A J C : ℕ}

namespace Wide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def price (s : Bool) : Pricing := ⟨rate s,cost2 s,5/36,1/60⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma local_pair {s : Bool} (h : PrimitiveSum A J C) (fa : Full (order s) A)
    (fj : Full 2 J) (fc : Full 5 C) : LocalPairWith A J C ((price s).gain A C) := by
  intro X Y hX hY hd p ω x y a b hw hx hy ha hb
  by_cases hp : p.val ∣ A
  · obtain ⟨f,g,hf,hg,hs⟩ := measured (s:=s) p h fa hp hX hY hd hw hx hy ha hb
    refine ⟨f,g,hf,hg,?_⟩
    have h3 : cost3 s * Hex.w3 p ≤ 5/36 * Hex.w3 p :=
      mul_le_mul_of_nonneg_right (by cases s <;> norm_num [cost3]) (Hex.bounds3 p).1
    simp only [price,Pricing.gain,target] at hs ⊢
    linarith only [hs,h3,show 0≤(C.factorization p.val:ℝ) by positivity]
  have hh : (price s).gain A C p ≤ Off.base p.val-Off.debit (C.factorization p.val) := by
    have hz := Nat.factorization_eq_zero_of_not_dvd hp
    simp only [price,Pricing.gain,hz,Nat.cast_zero,mul_zero]
    apply sub_le_sub
    · cases s <;> unfold Off.base w Hex.w3 cost2 <;> split_ifs <;> norm_num
    · unfold Off.debit
      split
      next hn => rw [hn]; norm_num
      next => positivity
  refine ⟨_,_,Off.unmeasured p h fj fc hp hX hY hd hw hx hy ha hb,
    Off.unmeasured p h fj fc hp hX hY hd hw hx hy (by rw [neg_sq,ha] : (-a)^2=y+x) hb,
    by linarith only [hh]⟩

end Wide
end Quartic.OrderFive
end

-- WideBox
noncomputable section
namespace LargePairReview
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Quartic Quartic.OrderFive OrderTriple

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def WideChecks : Prop :=
  ∀ k x y z : ℕ, 9 ≤ k → k ≠ 10 → 1 < x → 1 < y → 1 < z → Nat.Coprime y z →
    y^5 < 2^(if k=9 then 102 else 93) → z^k < 2^(if k=9 then 102 else 93) →
    Eqn x y z 5 k → False

namespace WideBox
variable {A J C x y z k : ℕ} {P : Pricing}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma cap (h : PrimitiveSum A J C) (e : Estimates P A J C)
    {r q d t v u b : ℝ} (hr : (C:ℝ) ≤ r*A) (hr0 : 0< r)
    (hq : 1 ≤ q) (hqr : r ≤ q)
    (hd : 0 ≤ d) (hd0 : 1 ≤ d^3 ∨ r ≤ d^3)
    (ht : 0< t) (htc : 2+3*d*t ≤ t^3)
    (hv : 0 ≤ v) (hv1 : v^3 ≤ 1) (hv2 : r ≤ v^3*(1+r))
    (hu : 0< u) (huc : 2+3*v*u ≤ u^3)
    (h0 : log q/12+log t/2 ≤ b) (h1 : log (1+r)/12+log u/2 ≤ b) :
    P.rate*log A < log A/12+b+P.fee+P.loss*log C := by
  let M := max A (max J C)
  have ha : 0<(A:ℝ) := by exact_mod_cast h.a_pos
  have hm : 0<(M:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le h.a_pos (le_max_left A (max J C)))
  have aux {Q D T : ℝ} (hq0 : 0< Q) (hD : 0≤ D) (hT : 0< T)
      (hct : 2+3*D*T ≤ T^3) (hb : log Q/12+log T/2 ≤ b)
      (hM : (M:ℝ) ≤ Q*A) (hC : (C:ℝ) ≤ D^3*M) :
      P.rate*log A < log A/12+b+P.fee+P.loss*log C := by
    have hn := e.refined hD hT hC hct
    have hl := log_le_log hm hM
    rw [log_mul hq0.ne' ha.ne'] at hl
    change logHt A J C ≤ _ at hl
    linarith only [hl,hn,hb]
  have he := h.eqn
  by_cases hj : A+C=J
  · have hmj : (M:ℝ) = (A:ℝ)+C := by
      exact_mod_cast (show M=A+C by unfold M; omega)
    refine aux (by positivity) hv hu huc h1 ?_ ?_
    · rw [hmj]
      linarith only [hr]
    · rw [hmj]
      linarith only [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hv1),
        mul_le_mul_of_nonneg_right hv2 ha.le]
  have hc : (C:ℝ) ≤ M := by exact_mod_cast (show C≤ M by unfold M; omega)
  have hA : (A:ℝ) ≤ M := by exact_mod_cast (show A≤ M by unfold M; omega)
  refine aux (lt_of_lt_of_le zero_lt_one hq) hd ht htc h0 ?_ ?_
  · rcases (show M=A ∨ M=C by unfold M; omega) with hM|hM
    · rw [hM]
      simpa using mul_le_mul_of_nonneg_right hq ha.le
    · rw [hM]
      exact hr.trans (mul_le_mul_of_nonneg_right hqr ha.le)
  · rcases hd0 with h0'|h0'
    · exact hc.trans (by simpa using mul_le_mul_of_nonneg_right h0' hm.le)
    · exact hr.trans (mul_le_mul h0' hA ha.le (pow_nonneg hd 3))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma reciprocal_bound {r : ℝ} (h : PrimitiveSum A J C) (hr : (A:ℝ) ≤ r*C)
    (hr0 : 0< r) : log A ≤ log r + log C := by
  have hl := log_le_log (by exact_mod_cast h.a_pos) hr
  rw [log_mul hr0.ne' (by have := h.c_pos; positivity)] at hl
  exact hl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma lift {n : ℕ} (h : log A < (n:ℝ)*log 2) : A < 2^n := by
  by_contra! hn
  have hd : (2:ℝ)^n ≤ A := by exact_mod_cast hn
  have he := log_le_log (by positivity) hd
  rw [log_pow] at he
  exact h.not_ge he

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma upper77by40 : log ((77:ℝ)/40) ≤ 654925969/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 77 40 654925966 654925969 (by decide) (by decide +kernel)).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma upper17by10 : log ((17:ℝ)/10) ≤ 530628253/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 17 10 530628250 530628253 (by decide) (by decide +kernel)).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma upper73by40 : log ((73:ℝ)/40) ≤ 601579989/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 73 40 601579986 601579989 (by decide) (by decide +kernel)).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma upper869by500 : log ((869:ℝ)/500) ≤ 552735028/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 869 500 552735025 552735028 (by decide) (by decide +kernel)).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma upper31by25 : log ((31:ℝ)/25) ≤ 215111381/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 31 25 215111378 215111381 (by decide) (by decide +kernel)).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma upper853by500 : log ((853:ℝ)/500) ≤ 534151451/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 853 500 534151448 534151451 (by decide) (by decide +kernel)).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma upper10by7 : log ((10:ℝ)/7) ≤ 356674945/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 10 7 356674942 356674945 (by decide) (by decide +kernel)).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma upper17by7 : log ((17:ℝ)/7) ≤ 887303197/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 17 7 887303194 887303197 (by decide) (by decide +kernel)).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma upper1891by1000 : log ((1891:ℝ)/1000) ≤ 637105791/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 1891 1000 637105788 637105791 (by decide) (by decide +kernel)).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma upper25by6 : log ((25:ℝ)/6) ≤ 1427116357/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 25 6 1427116354 1427116357 (by decide) (by decide +kernel)).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma upper31by6 : log ((31:ℝ)/6) ≤ 1642227737/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 31 6 1642227734 1642227737 (by decide) (by decide +kernel)).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma upper977by500 : log ((977:ℝ)/500) ≤ 669878555/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 977 500 669878552 669878555 (by decide) (by decide +kernel)).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma left9 (h : PrimitiveSum A J C) (e : Estimates (fivePrice 0.3025) A J C)
    (hr : (C:ℝ) ≤ (7/10:ℝ)*A) : A < 2^102 := by
  have h0 : log (1:ℝ)/12 + log (1.925:ℝ)/2 ≤ 0.3451 := by
    rw [show (1.925:ℝ)=(77:ℝ)/40 by norm_num]
    linarith only [log_one, upper77by40]
  have h1 : log (1+(7/10:ℝ))/12 + log (1.825:ℝ)/2 ≤ 0.3451 := by
    rw [show 1+(7/10:ℝ)=(17:ℝ)/10 by norm_num,
      show (1.825:ℝ)=(73:ℝ)/40 by norm_num]
    linarith only [upper17by10,upper73by40]
  have hi := cap (q:=1) (d:=0.888) (t:=1.925) (v:=0.744) (u:=1.825) (b:=0.3451) h e hr (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h0 h1
  norm_num [fivePrice,Wide.price,Wide.rate,Wide.cost2,Pricing.fee] at hi
  apply lift
  push_cast
  linarith only [hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma left11 (h : PrimitiveSum A J C) (e : Estimates (fivePrice 0.3025) A J C)
    (hr : (C:ℝ) ≤ (6/25:ℝ)*A) : A < 2^93 := by
  have h0 : log (1:ℝ)/12 + log (1.738:ℝ)/2 ≤ 0.2851 := by
    rw [show (1.738:ℝ)=(869:ℝ)/500 by norm_num]
    linarith only [log_one, upper869by500]
  have h1 : log (1+(6/25:ℝ))/12 + log (1.706:ℝ)/2 ≤ 0.2851 := by
    rw [show 1+(6/25:ℝ)=(31:ℝ)/25 by norm_num,
      show (1.706:ℝ)=(853:ℝ)/500 by norm_num]
    linarith only [upper31by25,upper853by500]
  have hi := cap (q:=1) (d:=0.622) (t:=1.738) (v:=0.579) (u:=1.706) (b:=0.2851) h e hr (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h0 h1
  norm_num [fivePrice,Wide.price,Wide.rate,Wide.cost2,Pricing.fee] at hi
  apply lift
  push_cast
  linarith only [hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma right9 (h : PrimitiveSum A J C) (e : Estimates (Wide.price false) A J C)
    (hr : (C:ℝ) ≤ (10/7:ℝ)*A) : C < 2^102 ∧ A < 2^102 := by
  have h0 : log (10/7:ℝ)/12 + log (2:ℝ)/2 ≤ 0.3926 := by
    linarith only [upper10by7, log_two_lt_d9]
  have h1 : log (1+(10/7:ℝ))/12 + log (1.891:ℝ)/2 ≤ 0.3926 := by
    rw [show 1+(10/7:ℝ)=(17:ℝ)/7 by norm_num,
      show (1.891:ℝ)=(1891:ℝ)/1000 by norm_num]
    linarith only [upper17by7,upper1891by1000]
  have hi := cap (q:=10/7) (d:=1) (t:=2) (v:=0.838) (u:=1.891) (b:=0.3926) h e hr (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h0 h1
  norm_num [fivePrice,Wide.price,Wide.rate,Wide.cost2,Pricing.fee] at hi
  have hl := reciprocal_bound h.cba hr (by norm_num)
  constructor <;> apply lift <;> push_cast <;>
    linarith only [hi,hl,upper10by7,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma right11 (h : PrimitiveSum A J C) (e : Estimates (Wide.price true) A J C)
    (hr : (C:ℝ) ≤ (25/6:ℝ)*A) : C < 2^93 ∧ A < 2^93 := by
  have h0 : log (25/6:ℝ)/12 + log (2:ℝ)/2 ≤ 0.4719 := by
    linarith only [upper25by6, log_two_lt_d9]
  have h1 : log (1+(25/6:ℝ))/12 + log (1.954:ℝ)/2 ≤ 0.4719 := by
    rw [show 1+(25/6:ℝ)=(31:ℝ)/6 by norm_num,
      show (1.954:ℝ)=(977:ℝ)/500 by norm_num]
    linarith only [upper31by6,upper977by500]
  have hi := cap (q:=25/6) (d:=1) (t:=2) (v:=0.931) (u:=1.954) (b:=0.4719) h e hr (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h0 h1
  norm_num [fivePrice,Wide.price,Wide.rate,Wide.cost2,Pricing.fee] at hi
  have hl := reciprocal_bound h.cba hr (by norm_num)
  constructor <;> apply lift <;> push_cast <;>
    linarith only [hi,hl,upper25by6,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma estimates {s : Bool} (hy : 1< y) (hz : 1< z) (hk : 9≤ k) (hs : Wide.order s ≤ k)
    (h : PrimitiveSum (y^5) (x^2) (z^k)) :
    Estimates (fivePrice 0.3025) (y^5) (x^2) (z^k) ∧
    Estimates (Wide.price s) (z^k) (x^2) (y^5) := by
  obtain ⟨X,Y,hX,hY,hd⟩ := DegreeSix.signed h
  obtain ⟨U,V,hU,hV,he⟩ := DegreeSix.signed h.cba
  have ha : ¬ IsSquare (-4*(X:ℚ)/(3*((z^k:ℕ):ℚ))) ∧
      ¬ IsSquare (-4*(U:ℚ)/(3*((y^5:ℕ):ℚ))) := by
    rcases le_total (y^5) (z^k) with hac|hca
    · have hr : ¬ IsSquare (-4*(U:ℚ)/(3*((y^5:ℕ):ℚ))) :=
        HighPair.exceptional_five hz hy (by omega) (by omega) h.cba hac hU hV he
      exact ⟨regular_small_of_large h hac hX hY hd hU hV he hr,hr⟩
    · have hl : ¬ IsSquare (-4*(X:ℚ)/(3*((z^k:ℕ):ℚ))) := by
        intro hb
        have sqY := (dominant_bad h ⟨x,sq x⟩ hca hX hY hd hb).2
        have sy : IsSquare y := by
          apply HighPair.cancel_square (r:=y^2) (by positivity)
          rw [show (y^2)^2 * y = y^5 by ring]
          exact sqY
        obtain ⟨a,hya⟩ := sy
        have hy' : 1< a := by
          by_contra! hh
          have := Nat.mul_le_mul hh hh
          omega
        have ey : y^5=a^10 := by rw [hya]; ring
        rw [ey] at h hca hX
        exact HighPair.exceptional sevenChecks hy' hz (by decide : 7≤(10:ℕ))
          (by omega) (by decide) h hca hX hY hd hb
      exact ⟨hl,regular_small_of_large h.cba hca hU hV he hX hY hd hl⟩
  have hj := square_full (J:=x^2) ⟨x,sq x⟩ h.b_pos
  have fa := Full.pow (by omega : 0< y) 5
  have fc := Full.pow (by omega : 0< z) k
  have hl : LocalPairWith (y^5) (x^2) (z^k) ((fivePrice 0.3025).gain (y^5) (z^k)) :=
    five_pair (β:=0.3025) h fa hj (fc.mono (by omega))
      (fun _ => le_rfl) (fun _ => Or.inl (by norm_num))
  have hr : LocalPairWith (z^k) (x^2) (y^5) ((Wide.price s).gain (z^k) (y^5)) :=
    Wide.local_pair (s:=s) h.cba (fc.mono hs) hj fa
  exact ⟨regular_estimates (P:=fivePrice 0.3025) hl h hX hY hd ha.1,
    regular_estimates (P:=Wide.price s) hr h.cba hU hV he ha.2⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma box (hy : 1< y) (hz : 1< z) (hk : 9≤ k) (hne : k≠10)
    (h : PrimitiveSum (y^5) (x^2) (z^k)) :
    y^5 < 2^(if k=9 then 102 else 93) ∧ z^k < 2^(if k=9 then 102 else 93) := by
  have h₀ : (0:ℝ) ≤ ((y^5:ℕ):ℝ) := by positivity
  by_cases h9 : k=9
  · rw [if_pos h9]
    obtain ⟨hl,hr⟩ := estimates (s:=false) hy hz hk hk h
    by_cases hs : ((z^k:ℕ):ℝ) ≤ (7/10:ℝ)*((y^5:ℕ):ℝ)
    · have hb := left9 h hl hs
      have hac : z^k ≤ y^5 := by
        exact_mod_cast (show ((z^k:ℕ):ℝ) ≤ ((y^5:ℕ):ℝ) by linarith only [hs,h₀])
      exact ⟨hb,hac.trans_lt hb⟩
    · exact right9 h.cba hr (by linarith only [hs])
  · rw [if_neg h9]
    have h11 : 11≤ k := by omega
    obtain ⟨hl,hr⟩ := estimates (s:=true) hy hz hk h11 h
    by_cases hs : ((z^k:ℕ):ℝ) ≤ (6/25:ℝ)*((y^5:ℕ):ℝ)
    · have hb := left11 h hl hs
      have hac : z^k ≤ y^5 := by
        exact_mod_cast (show ((z^k:ℕ):ℝ) ≤ ((y^5:ℕ):ℝ) by linarith only [hs,h₀])
      exact ⟨hb,hac.trans_lt hb⟩
    · exact right11 h.cba hr (by linarith only [hs])

end WideBox

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem wide_excluded (checks : WideChecks) (k : ℕ) (hk : 9≤ k) (hne : k≠10) : Cut 5 k := by
  intro x y z hx hy hz hxy hxz hyz he
  have h : PrimitiveSum (y^5) (x^2) (z^k) := by
    refine ⟨pow_pos (by omega) _,pow_pos (by omega) _,pow_pos (by omega) _,
      hxy.symm.pow _ _,hxz.pow _ _,hyz.pow _ _,?_⟩
    unfold Eqn at he
    omega
  obtain ⟨a,c⟩ := WideBox.box hy hz hk hne h
  exact False.elim (checks k x y z hk hne hx hy hz hyz a c he)

end LargePairReview
end

-- EvenD
noncomputable section
namespace Quartic.OrderFive.EvenD
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OrderTriple Shape DegreeSix

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower10over7 : 356674942/1000000000 ≤ log ((10:ℝ)/7) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 10 7 356674942 356674945 (by decide) (by decide +kernel)).1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower50over21 : 867500566/1000000000 ≤ log ((50:ℝ)/21) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 50 21 867500566 867500569 (by decide) (by decide +kernel)).1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower15over8 : 628608658/1000000000 ≤ log ((15:ℝ)/8) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 15 8 628608658 628608661 (by decide) (by decide +kernel)).1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower25over8 : 1139434282/1000000000 ≤ log ((25:ℝ)/8) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 25 8 1139434282 1139434285 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma rowShort : 0.65461 ≤ gainD (fee true) 1.05 (5/2) (3/2) := by
  rw [gainD_cuts,cut_eval (z:=10/7),cut_eval (z:=50/21)] <;> norm_num <;>
    linarith only [fee_short,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,lower10over7,lower50over21]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma rowLong : 0.26646 ≤ gainD (fee false) 0.8 (5/2) (3/2) := by
  rw [gainD_cuts,cut_eval (z:=15/8),cut_eval (z:=25/8)] <;> norm_num <;>
    linarith only [fee_long,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,lower15over8,lower25over8]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def slope (j : Bool) : ℝ := if j then 0.145 else 0.052
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def stepRate (j : Bool) : ℝ := if j then 0.50 else 0.34
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def base0 (j : Bool) : ℝ := if j then 0.65461 else 0.26646
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def base2 (j : Bool) : ℝ := if j then 0.604 else 0.461
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def base3 (j : Bool) : ℝ := if j then 0.102 else 0.205

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma stepBound (j : Bool) : 2*slope j ≤ gainD (fee j) (stepRate j) 1 1 := by
  cases j <;> norm_num [slope,stepRate] <;> linarith only [rowD1short,rowD1long]

variable {m : ℝ}
section
variable {p : Nat.Primes}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma offer0 (j : Bool) (hm : 5 ≤ m) :
    Offer (fee j) (m/2) (m/2-1) .D p.val (base0 j+(m-5)*slope j) := by
  let u : ℝ := if j then 1.05 else 0.8
  have hu : 0 ≤ u := by cases j <;> norm_num [u]
  have hu' : 2*u ≤ 5/2 := by cases j <;> norm_num [u]
  have hb : base0 j ≤ gainD (fee j) u (5/2) (3/2) := by
    cases j
    · exact rowLong
    · exact rowShort
  have hx : 0 ≤ (m-5)/2 := by linarith
  have hv : 0 ≤ stepRate j := by cases j <;> norm_num [stepRate]
  have hi := gainD_inc (s:=fee j) (d:=3/2) hu hu' hv (by cases j <;> norm_num [stepRate]) hx
  rw [show 5/2+(m-5)/2=m/2 by ring,show 3/2+(m-5)/2=m/2-1 by ring] at hi
  exact Offer.isoD (w:=u+(m-5)/2*stepRate j) (by positivity)
    (by linarith only [hi,hb,mul_le_mul_of_nonneg_left (stepBound j) hx])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma offer2 (j : Bool) (hm : m=5 ∨ 6 ≤ m) :
    Offer (fee j) (m/2) (m/2-2) .D 2 (base2 j+(m-5)*slope j) := by
  rcases hm with rfl|hm
  · rw [show (5:ℝ)/2-2=1/2 by norm_num]
    cases j
    · apply Offer.fourth (by norm_num) (by norm_num) fourth_long
      have ht := two_D3_long
      norm_num [base2,rateD] at ht ⊢ <;> linarith
    · apply Offer.fourth (by norm_num) (by norm_num) fourth_short
      have ht := two_D3_short
      norm_num [base2,rateD] at ht ⊢ <;> linarith
  let u : ℝ := if j then 7/8 else 1/2
  have hu : 0 ≤ u := by cases j <;> norm_num [u]
  have hu' : 2*u ≤ 3 := by cases j <;> norm_num [u]
  have hb : base2 j+slope j ≤ atTwo (fee j) u 3 1 := by
    cases j
    · have ht := two_D4_long
      norm_num [u,base2,slope,rateD] at ht ⊢ <;> linarith
    · have ht := two_D4_short
      norm_num [u,base2,slope,rateD] at ht ⊢ <;> linarith
  have hx : 0 ≤ (m-6)/2 := by linarith
  have hv : 0 ≤ stepRate j := by cases j <;> norm_num [stepRate]
  have hv' : 2*stepRate j ≤ 1 := by cases j <;> norm_num [stepRate]
  have hi := atTwo_inc (fee j) u 3 1 hv hv' hx
  rw [show 3+(m-6)/2=m/2 by ring,show 1+(m-6)/2=m/2-2 by ring] at hi
  refine Offer.two (w:=u+(m-6)/2*stepRate j) (by positivity) ?_ ?_
  · linarith only [hu',mul_le_mul_of_nonneg_left hv' hx]
  · linarith only [hi,hb,mul_le_mul_of_nonneg_left (stepBound j) hx]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma offer3 (j : Bool) (hm : 5 ≤ m) :
    Offer (fee j) (contact3 j (m/2)) (der3 j (m/2)) .D 3 (base3 j+(m-5)*slope j) := by
  let c : ℝ := if j then 1 else 2
  have hc : 0 ≤ c := by cases j <;> norm_num [c]
  have hb : base3 j ≤ atThree (fee j) 0 c (c-1) := by
    rw [atThree_zero _ _ _ hc]
    cases j <;> norm_num [base3,c,joint]
  have hx : 0 ≤ (m-5)/2 := by linarith
  have hv : 0 ≤ stepRate j := by cases j <;> norm_num [stepRate]
  have hv' : 2*stepRate j ≤ 1 := by cases j <;> norm_num [stepRate]
  have hi := atThree_inc (fee j) 0 c (c-1) hv hv' hx
  rw [der3_eq (b:=m/2) j (by linarith),show contact3 j (m/2)=c+(m-5)/2 by
    cases j <;> norm_num [contact3,c,extra] <;> ring,
    show c+(m-5)/2-1=c-1+(m-5)/2 by ring]
  refine Offer.three (w:=0+(m-5)/2*stepRate j) (by positivity) ?_ ?_
  · linarith only [hc,mul_le_mul_of_nonneg_left hv' hx]
  · linarith only [hi,hb,mul_le_mul_of_nonneg_left (stepBound j) hx]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def prize (j : Bool) (p : Nat.Primes) (m : ℝ) : ℝ :=
  if p.val=2 then base2 j+(m-5)*slope j
  else if p.val=3 then base3 j+(m-5)*slope j + extra j
  else base0 j+(m-5)*slope j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def target (p : Nat.Primes) (m : ℝ) : ℝ :=
  0.0921*m + 0.071*w p - 7/78*Hex.w3 p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma prize_bound (p : Nat.Primes) (hm : 5 ≤ m) :
    2*target p m ≤ prize true p m + prize false p m := by
  by_cases h₂ : p.val=2
  · norm_num [target,w,Hex.w3,prize,h₂,base2,slope] <;> linarith
  by_cases h₃ : p.val=3
  · norm_num [target,w,Hex.w3,prize,h₃,base3,slope,extra] <;> linarith
  norm_num [target,w,Hex.w3,prize,h₂,h₃,base0,slope] <;> linarith

section
variable {ω x y a b t : PadicAlgCl p.val}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma near_local (j : Bool) (hm : 5 ≤ m) (hdis : m=5 ∨ 6 ≤ m)
    (hw : hex.Root ω) (va : VExact p.val a 0) (vb : VExact p.val b 0)
    (hz : JBound (a/b-ε j) (m/2) (m/2-w p-1)) :
    Local .D ω a b (prize j p m) := by
  apply local_zeros va vb
  intro u hu
  rw [← hu] at hz
  by_cases h₂ : p.val=2
  · rw [prize,if_pos h₂]
    have ht : JBound (u^3-ε j) (m/2) (m/2-2) := by
      exact hz.mono le_rfl (by norm_num [w,h₂] <;> linarith)
    exact net_active_two (by omega) hw ht (by linarith) (by rw [h₂]; exact offer2 j hdis)
  rw [show w p=0 by simp [w,h₂],sub_zero] at hz
  rw [prize,if_neg h₂]
  by_cases h₃ : p.val=3
  · rw [if_pos h₃]
    exact active3 h₃ hw (by linarith) (fun _ => by linarith) hz (offer3 j hm)
  rw [if_neg h₃]
  exact active_large h₃ hw (by linarith) hz (offer0 j hm)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma pair_core (hm : 5 ≤ m) (hdis : m=5 ∨ 6 ≤ m) (hw : hex.Root ω)
    (va : VExact p.val a 0) (vb : VExact p.val b 0)
    (hj : JBound ((a/b)^2-1) (m/2) (m/2-1))
    (hv : VBound p.val ((a/b)^2-1) (m/2+w p)) :
    ∃ f g : ℝ, Local .D ω a b f ∧ Local .D ω (-a) b g ∧ 2*target p m ≤ f+g := by
  have hw' := w_bounds p
  have aux {d : PadicAlgCl p.val} (vd : VExact p.val d 0)
      (hj' : JBound ((d/b)^2-1) (m/2) (m/2-1))
      (h : VBound p.val (d/b-1) (m/2)) :
      Local .D ω d b (prize true p m) ∧ Local .D ω (-d) b (prize false p m) := by
    have hh := (hj'.peel_one (two p) hw'.2 (h.mono (by linarith)) (by linarith)).tighten h
    refine ⟨near_local true hm hdis hw vd vb hh, near_local false hm hdis hw vd.neg vb ?_⟩
    simpa [ε,neg_div,sub_eq_add_neg,add_comm] using hh.neg
  rcases Active.choose_sign hv with a₁|a₂
  · obtain ⟨h₁,h₂⟩ := aux va hj a₁
    exact ⟨_,_,h₁,h₂,prize_bound p hm⟩
  · obtain ⟨h₁,h₂⟩ := aux va.neg (by rw [neg_div,neg_sq]; exact hj)
      (by rw [neg_div]; exact a₂)
    rw [neg_neg] at h₂
    exact ⟨_,_,h₂,h₁,by rw [add_comm]; exact prize_bound p hm⟩

variable {A J C : ℕ} {X Y : ℤ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem measured (p : Nat.Primes) (h : PrimitiveSum A J C)
    (hf : Full 5 A) (pa : p.val ∣ A)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    {ω x y a b : PadicAlgCl p.val} (hw : hex.Root ω)
    (hx : x^2=X) (hy : y^2=Y) (ha : a^2=y+x) (hb : b^2=y-x) :
    ∃ f g : ℝ, Local .D ω a b f ∧ Local .D ω (-a) b g ∧
      2*target p (A.factorization p.val) ≤ f+g := by
  have pc : ¬p.val ∣ C := by
    intro d
    exact p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd pa d)
  have pj : ¬p.val ∣ J := by
    intro d
    exact p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa d)
  have hor : (5:ℝ) ≤ A.factorization p.val := by
    exact_mod_cast hf _ p.property pa
  have hin : DegreeSix.Input p x (A.factorization p.val) :=
    DegreeSix.input hX h.a_pos hf (by norm_num) hx
  have hn := Quartic.weak (p:=p) hY h.b_pos hy (u:=0)
    (fun d => (pj d).elim) (le_refl _)
  rw [zero_mul,sub_zero] at hn
  have hc := int_exact p (X := Y-X) (by omega) h.c_pos
  rw [Int.cast_sub,← hy,← hx,Nat.factorization_eq_zero_of_not_dvd pc,
      Nat.cast_zero,sq_sub_sq] at hc
  obtain ⟨va,vb⟩ := unit_factors hc.val (hn.val.add hin.bound.val) (hn.val.sub hin.bound.val)
  have near := hin.two_div ((hn.sub hin.bound).exact vb)
  have vv : VExact p.val (2:PadicAlgCl p.val) (w p) := VExact.two
  have hv := ((vv.mul hin.jet.val).div vb).bound
  have eq : 2*x/(y-x)=(a/b)^2-1 := by
    rw [div_pow,ha,hb]
    field_simp [vb.ne] <;> ring
  rw [eq] at near hv
  rw [← ha] at va
  rw [← hb] at vb
  have hdis : (A.factorization p.val:ℝ)=5 ∨ 6≤(A.factorization p.val:ℝ) := by
    have hn := hf _ p.property pa
    exact_mod_cast (show A.factorization p.val=5 ∨ 6≤ A.factorization p.val by omega)
  apply pair_core hor hdis hw
  · simpa using va.of_pow (by decide)
  · simpa using vb.of_pow (by decide)
  · exact near.mono le_rfl (le_max_right ..)
  · exact hv.mono (by linarith)

end

end

section
variable {p : ℕ} [Fact p.Prime]
variable {ω x y a b : PadicAlgCl p} {α β : ℝ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def off (p : ℕ) : ℝ := if p=3 then -7/78 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma passive_core (hp : p≠2) (hw : hex.Root ω)
    (ha : JExact (a^2) α (α-1)) (hb : JExact (b^2) β (β-1))
    (hmin : min α β = 0) (hm : 6 ≤ α+β) :
    Local .D ω a b (off p) := by
  have hj : JExact ((a/b)^2) (α-β) (α-β-1) := by
    rw [div_pow]
    exact ha.div_loss hb
  have va := ha.val.of_pow (by decide)
  have vb := hb.val.of_pow (by decide)
  rw [Nat.cast_ofNat] at va vb
  have he : 3 ≤ |(α-β)/2| := by
    rcases le_total α β with h|h
    · rw [min_eq_left h] at hmin
      linarith only [hmin,hm,neg_le_abs ((α-β)/2)]
    · rw [min_eq_right h] at hmin
      linarith only [hmin,hm,le_abs_self ((α-β)/2)]
  refine local_given (r:=off p) va vb ?_ ?_
  · intro z hz
    have htwo : VExact p ((2:ℕ):PadicAlgCl p) 0 := by simpa using two_unit hp
    have ht' : JExact (z^3) ((α-β)/2) ((α-β)/2-1) := by
      rw [hz]
      simpa only [Nat.cast_ofNat,sub_zero] using hj.of_pow htwo
    simpa [off] using net_far hw he ht' .D
  · rcases le_total α β with h|h
    · rw [min_eq_left h] at hmin
      rw [min_eq_left (by linarith only [h])]
      linarith
    · rw [min_eq_right h] at hmin
      rw [min_eq_right (by linarith only [h])]
      linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma passive (hp : p≠2) (hw : hex.Root ω)
    (hx : JExact (x^2) 0 0) (hc : JExact (y^2-x^2) m (m-1))
    (ha : a^2=y+x) (hb : b^2=y-x) (hm : 6 ≤ m) :
    Local .D ω a b (off p) := by
  rcases hc.peel_sq (root_square hx) (two_unit hp) (by linarith) (by linarith) with
      ⟨v,u⟩ | ⟨u,v⟩
  · rw [← ha] at u
    rw [← hb] at v
    exact passive_core hp hw u v (min_eq_left (by linarith)) (by linarith)
  · rw [← ha] at u
    rw [← hb] at v
    exact passive_core hp hw u v (min_eq_right (by linarith)) (by linarith)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma middle_odd (hp : p ≠ 2) (hw : hex.Root ω)
    (hx : JExact (x^2) 0 0) (hy : JBound y 0 0)
    (hc : VExact p (y^2-x^2) 0) (ha : a^2=y+x) (hb : b^2=y-x) :
    Local .D ω a b (off p) := by
  have hx' := square_unit hx hp
  have hf (r s : PadicAlgCl p) (hh : VExact p (r*s) 0)
      (hr : JBound r 0 0) (hs : JBound s 0 0) : JExact r 0 0 := by
    obtain ⟨q,hq⟩ := VExact.exists (p:=p) (left_ne_zero_of_mul hh.ne)
    have he := hq.bound_iff.mp hr.val
    have he' := hh.bound_iff.mp (hq.bound.mul hs.val)
    rw [show q=0 by linarith] at hq
    exact hr.exact hq
  rw [sq_sub_sq] at hc
  have hu := hf _ _ hc (hy.add hx'.bound) (hy.sub hx'.bound)
  have hv := hf _ _ (mul_comm (y+x) (y-x) ▸ hc) (hy.sub hx'.bound) (hy.add hx'.bound)
  have va : VExact p a 0 := by rw [← ha] at hu; simpa using hu.val.of_pow (by decide)
  have vb : VExact p b 0 := by rw [← hb] at hv; simpa using hv.val.of_pow (by decide)
  have he : JExact ((a/b)^2) 0 0 := by rw [div_pow,ha,hb]; simpa using hu.div hv
  have ht := square_unit he hp
  apply local_zeros va vb
  intro z hz
  have h₃ : JExact (z^3) 0 0 := by rw [hz]; exact ht
  by_cases h3 : p=3
  · have hd : VExact p ((a/b)^2-1^2) 0 := by
      rw [div_pow,ha,hb,one_pow,show (y+x)/(y-x)-1 = 2*x/(y-x) by field_simp [hv.val.ne]; ring]
      simpa using ((two_unit hp).mul hx'.val).div hv.val
    have h₁ : VExact p (z^3-1) 0 := by
      rw [hz]; exact (unit_add_sub ht JExact.one hd).2.val
    simpa [h3,off] using net_at_three .D h3 hw h₃ le_rfl h₁
  simpa [hp,h3,off] using net_unit .D h3 hw h₃

end

section
variable {A J C : ℕ} {X Y : ℤ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma unmeasured (p : Nat.Primes) (hp : p.val ≠ 2) (h : PrimitiveSum A J C)
    (hj : Full 2 J) (hc : Full 6 C) (hA : ¬p.val ∣ A)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    {ω x y a b : PadicAlgCl p.val} (hw : hex.Root ω)
    (hx : x^2=X) (hy : y^2=Y) (ha : a^2=y+x) (hb : b^2=y-x) :
    Local .D ω a b (off p.val) := by
  have hx' : JExact (x^2) 0 0 := by
    rw [hx]; exact int_unit hX h.a_pos hA
  have hc' : (Y-X).natAbs = C := by rw [hd,Int.natAbs_natCast]
  have hym : JExact (y^2) (J.factorization p.val) ((J.factorization p.val:ℝ)-1) := by
    rw [hy]; exact int_jet hY h.b_pos
  have hm (hj' : p.val ∣ J) : (2:ℝ) ≤ J.factorization p.val := by
    exact_mod_cast hj _ p.property hj'
  by_cases hC : p.val ∣ C
  · have he := int_jet (p:=p.val) hc' h.c_pos
    rw [Int.cast_sub,← hy,← hx] at he
    have h6 : 6 ≤ C.factorization p.val := hc _ p.property hC
    exact passive hp hw hx' he ha hb (by exact_mod_cast h6)
  have hc₀ := int_unit (p:=p.val) hc' h.c_pos hC
  rw [Int.cast_sub,← hy,← hx] at hc₀
  refine middle_odd hp hw hx' ?_ hc₀.val ha hb
  by_cases hJ : p.val ∣ J
  · have hv : VExact p.val ((2:ℕ):PadicAlgCl p.val) 0 := by
      simpa using two_unit hp
    have hh := hym.of_pow hv
    rw [Nat.cast_ofNat] at hh
    exact hh.bound.mono (by linarith [hm hJ]) (by linarith [hm hJ])
  have hy' : JExact (y^2) 0 0 := by rw [hy]; exact int_unit hY h.b_pos hJ
  exact (square_unit hy' hp).bound

end

variable {A J C : ℕ} {X Y : ℤ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def LocalPairWith (A J C : ℕ) (G : Nat.Primes → ℝ) : Prop :=
  ∀ {X Y : ℤ}, X.natAbs=A → Y.natAbs=J → Y-X=C →
    ∀ (p : Nat.Primes) {ω x y a b : PadicAlgCl p.val}, hex.Root ω →
      x^2=X → y^2=Y → a^2=y+x → b^2=y-x →
      ∃ f g : ℝ, OrderTriple.Local .D ω a b f ∧ OrderTriple.Local .D ω (-a) b g ∧
        2*G p ≤ f+g

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def gain (A : ℕ) (p : Nat.Primes) := target p (A.factorization p.val)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma gain_sum (A : ℕ) :
    HasPrimeSum (gain A) (0.0921*log A+0.071*log 2-7/78*log 3) :=
  (((HasPrimeSum.factorization A).const_mul 0.0921).add
    (HasPrimeSum.two.const_mul 0.071)).sub (HasPrimeSum.three.const_mul (7/78))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma local_pair (h : PrimitiveSum A J C) (ha : Full 5 A) (hj : Full 2 J)
    (hc : Full 6 C) (he : 2 ∣ A) : LocalPairWith A J C (gain A) := by
  intro X Y hX hY hd p ω x y a b hw hx hy ha' hb
  by_cases hp : p.val ∣ A
  · exact measured p h ha hp hX hY hd hw hx hy ha' hb
  have h2 : p.val≠2 := by intro h'; rw [h'] at hp; exact hp he
  have eq : gain A p=off p.val := by
    have hz := Nat.factorization_eq_zero_of_not_dvd hp
    by_cases h3 : p.val=3
    · norm_num [gain,target,off,w,Hex.w3,h3,show A.factorization 3=0 by rwa [h3] at hz]
    · norm_num [gain,target,off,w,Hex.w3,h2,h3,hz]
  refine ⟨_,_,unmeasured p h2 h hj hc hp hX hY hd hw hx hy ha' hb,
    unmeasured p h2 h hj hc hp hX hY hd hw hx hy (by rw [neg_sq,ha'] : (-a)^2=y+x) hb,
    by rw [eq,two_mul] <;> exact le_rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma spectral : OrderTriple.Comparison .D :=
  OrderTriple.Completion.Suffices.comparison (OrderTriple.Realization.suffices_bound .D)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem global_with_cap {D : ℝ} {G : Nat.Primes → ℝ} {L : ℝ} (hl : LocalPairWith A J C G)
    (hG : HasPrimeSum G L) (h : PrimitiveSum A J C)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    (hn : ¬ IsSquare (-4*(X:ℚ)/(3*C)))
    (arch : ∀ {x y a b : ℂ}, x^2=X → y^2=Y → a^2=y+x → b^2=y-x →
      log (‖a‖ ^ ((2:ℝ)/hex.n) + ‖b‖ ^ ((2:ℝ)/hex.n)) ≤ logHt A J C/6+D) :
    L ≤ logHt A J C / 12 + D / 2 + log 3 / 4 + OrderTriple.phiD := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (by decide : 0 < 2)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (by decide : 0 < 2)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (y+x) (by decide : 0 < 2)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (y-x) (by decide : 0 < 2)
  obtain ⟨ω,hω⟩ := hex.exists_root Qbar
  have hab : (a*b)^2=(C:Qbar) := by
    rw [mul_pow,ha,hb,← sq_sub_sq,hy,hx,← Int.cast_sub,hd]
    simp
  have hne : a*b ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by decide)] at hab
    exact (show (C:Qbar) ≠ 0 by exact_mod_cast h.c_pos.ne') hab.symm
  have hna := left_ne_zero_of_mul hne
  have hnb := right_ne_zero_of_mul hne
  rw [← hG.eq]
  refine spectral ω (Quartic.sign a) (fun _ => b) (logHt A J C/12+D/2) G hω
    (fun i => ⟨by cases i <;> simp [Quartic.sign,hna],hnb⟩) ?_ hG.fin ?_ ?_
  · intro i u hu
    exact hex_mark hω h.c_pos hd hn hx hy
      (a:=Quartic.sign a i) (by cases i <;> simp [Quartic.sign,ha]) hb hu
  · intro σ
    have he := arch (x:=σ x) (y:=σ y) (a:=σ a) (b:=σ b)
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
      (by rw [← map_pow,ha,map_add]) (by rw [← map_pow,hb,map_sub])
    rw [show (hex.n:ℝ)=3 by norm_num [Shape.n]] at he
    simp only [Fintype.sum_bool,Fintype.card_bool,Quartic.sign,ite_true,Bool.false_eq_true,
      ite_false,map_neg,OrderTriple.termInfinity,norm_neg,Nat.cast_ofNat]
    linarith only [he]
  · intro p σ
    obtain ⟨f,g,hf,hg,ht⟩ := hl hX hY hd p (x:=σ x) (y:=σ y) (a:=σ a) (b:=σ b)
      (hω.map σ) (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
      (by rw [← map_pow,ha,map_add]) (by rw [← map_pow,hb,map_sub])
    refine ⟨fun i => if i then f else g,?_,?_⟩
    · intro i
      cases i
      · simpa [Quartic.sign] using hg
      · exact hf
    · simp only [Fintype.sum_bool,Fintype.card_bool,ite_true,Bool.false_eq_true,
        ite_false,Nat.cast_ofNat]
      linarith only [ht]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem global_of_local {G : Nat.Primes → ℝ} {L : ℝ} (hl : LocalPairWith A J C G)
    (hG : HasPrimeSum G L) (h : PrimitiveSum A J C)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    (hn : ¬ IsSquare (-4*(X:ℚ)/(3*C))) :
    L ≤ logHt A J C / 12 + log 2 / 2 + log 3 / 4 + OrderTriple.phiD := by
  refine global_with_cap hl hG h hX hY hd hn ?_
  intro x y a b hx hy ha hb
  rw [add_comm (logHt A J C / 6)]
  exact Hex.arch_bound h hX hY hd hx hy ha hb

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
theorem bound_even_y7
    (h : PrimitiveSum A J C) (fa : Full 5 A) (fj : IsSquare J) (fc : Full 7 C)
    (fc' : IsSquare C → Full 10 C) (ha : 2 ∣ A) (hac : A ≤ C)
    (hc : Estimates (sevenPrice (1/6)) C J A) :
    A<2^117 ∧ max A (max J C)<2^121 := by
  obtain ⟨X,Y,hX,hY,hd⟩ := DegreeSix.signed h
  obtain ⟨U,V,hU,hV,hd'⟩ := DegreeSix.signed h.cba
  by_cases hb : IsSquare (-4*(U:ℚ)/(3*A))
  · obtain ⟨e,hs⟩ := dominant_bad h.cba fj hac hU hV hd' hb
    have he := exceptional_bound h.cba (fc' hs) (square_full fj h.b_pos) (fa.mono (by decide)) e
    omega
  have hn := regular_small_of_large h hac hX hY hd hU hV hd' hb
  have h₀ := global_of_local (local_pair h fa (square_full fj h.b_pos) (fc.mono (by decide)) ha)
    (gain_sum A) h hX hY hd hn
  have h₁ : 0.0921*log A < logHt A J C/12 + 0.429*log 2 + (1/4+7/78)*log 3 - 0.25604 := by
    linarith only [h₀, OrderTriple.phiD_lt]
  have hu : max A (max J C)<2^121 := by
    by_contra! he
    have hH := height_ge he
    norm_num at hH
    have hlδ : -(1158362295/1000000000) ≤ log ((314:ℝ)/1000) := by
      have hz : log ((1000:ℝ)/314) ≤ 1158362295/1000000000 := by
        simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
          (enclose 1000 314 1158362292 1158362295 (by decide) (by decide +kernel)).2
      rw [show (314:ℝ)/1000 = ((1000:ℝ)/314)⁻¹ by norm_num,log_inv]
      linarith only [hz]
    have hlt : log ((1507:ℝ)/1000) ≤ 410120921/1000000000 := by
      simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
        (enclose 1507 1000 410120918 410120921 (by decide) (by decide +kernel)).2
    obtain ⟨hr,hs⟩ := dominance (δ:=314/1000) h (by norm_num) (by norm_num)
      (by linarith only [h₁,hH,hlδ,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9])
    have h₂ := hc.refined (t:=1507/1000) (by norm_num) (by norm_num) hr (by norm_num)
    rw [show logHt C J A = logHt A J C by unfold logHt; rw [show max C (max J A)=max A (max J C) by omega]] at h₂
    norm_num [Pricing.fee,sevenPrice] at h₂
    norm_num at hs
    linarith only [h₁,h₂,hH,hs,hlt,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]
  refine ⟨value_lt ?_,hu⟩
  have hh : logHt A J C ≤ 121*log 2 := by
    have hm : 0 < max A (max J C) := lt_of_lt_of_le h.a_pos (le_max_left ..)
    have hM : ((max A (max J C):ℕ):ℝ) ≤ 2^121 := by exact_mod_cast hu.le
    have hlog := log_le_log (by positivity) hM
    rw [log_pow] at hlog
    simpa only [Nat.cast_ofNat,logHt] using hlog
  push_cast
  linarith only [hh,h₁,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem bound_even_y {y x z : ℕ} (hy : 0< y) (hz : 0< z)
    (h : PrimitiveSum (y^5) (x^2) (z^7)) (ha : 2 ∣ y^5) (hac : y^5 ≤ z^7)
    (hc : Estimates (sevenPrice (1/6)) (z^7) (x^2) (y^5)) :
    y^5<2^117 ∧ max (y^5) (max (x^2) (z^7))<2^121 :=
  bound_even_y7 h (Full.pow hy 5) ⟨x,sq x⟩ (Full.pow hz 7)
    (full_ten_of_odd hz (by decide) (by decide)) ha hac hc

end Quartic.OrderFive.EvenD
end

-- EvenDLarge
noncomputable section
namespace LargePairReview
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Quartic Quartic.OrderFive OrderTriple

namespace DominantCore
variable {A J C : ℕ} {X Y : ℤ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma arch_cost (h : PrimitiveSum A J C) (hle : C ≤ A)
    {r b : ℝ}
    (h0 : r*log A < logHt A J C/12 + log 2/2 + b)
    (h1 : (C:ℝ) ≤ (0.794:ℝ)^3*(max A (max J C):ℕ) →
      r*log A < logHt A J C/12 + log 1.861/2 + b) :
    r*log A < log A/12 + 0.36832 + b := by
  have he := h.eqn
  by_cases hj : J=A+C
  · have hh : logHt A J C ≤ log A + log 2 := by
      rw [←log_mul (by have := h.a_pos; positivity) (by norm_num)]
      apply log_le_log
      · exact_mod_cast lt_of_lt_of_le h.a_pos (le_max_left A (max J C))
      exact_mod_cast (show max A (max J C) ≤ A*2 by omega)
    have hc : (C:ℝ) ≤ (0.794:ℝ)^3*(max A (max J C):ℕ) := by
      have h2 : (2:ℝ)*C ≤ (max A (max J C):ℕ) := by
        exact_mod_cast (show 2*C ≤ max A (max J C) by omega)
      linarith only [h2,show 0 ≤ (C:ℝ) by positivity]
    have ht : log ((1861:ℝ)/1000) ≤ 621113979/1000000000 := by
      simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
        (enclose 1861 1000 621113976 621113979 (by decide) (by decide +kernel)).2
    rw [show (1861:ℝ)/1000=1.861 by norm_num] at ht
    linarith only [h1 hc,hh,ht,log_two_lt_d9]
  rw [logHt,show max A (max J C)=A by omega] at h0
  linarith only [h0,log_two_lt_d9]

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
lemma even_bound (h : PrimitiveSum A J C) (fa : Full 5 A) (fj : Full 2 J)
    (fc : Full 7 C) (ha : 2 ∣ A) (hle : C ≤ A)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    (hn : ¬ IsSquare (-4*(X:ℚ)/(3*C))) : A < 2^72 := by
  have hl : EvenD.LocalPairWith A J C (EvenD.gain A) :=
    EvenD.local_pair h fa fj (fc.mono (by decide)) ha
  have h0 := EvenD.global_of_local hl (EvenD.gain_sum A) h hX hY hd hn
  have hc : 0.0921*log A < log A/12+0.36832+
      (-0.071*log 2+(1/4+7/78)*log 3-0.25604) := by
    apply arch_cost h hle
    · linarith only [h0,OrderTriple.phiD_lt]
    intro hr
    have hi := EvenD.global_with_cap hl (EvenD.gain_sum A) h hX hY hd hn (D:=log 1.861)
      (fun hx hy ha hb => exact_arch (δ:=0.794) (t:=1.861) h
        (by norm_num) (by norm_num) hr (by norm_num) hX hY hd hx hy ha hb)
    linarith only [hi,OrderTriple.phiD_lt]
  apply value_lt
  push_cast
  linarith only [hc,log_two_gt_d9,log_three_lt_d9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma odd_bound (h : PrimitiveSum A J C) (fa : Full 5 A) (fj : Full 2 J)
    (fc : Full 7 C) (ha : ¬2 ∣ A) (hle : C ≤ A)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    (hn : ¬ IsSquare (-4*(X:ℚ)/(3*C))) {β : ℝ} {n : ℕ}
    (hb : OffTwo C β) (hbn : (β=1/12 ∧ n=82) ∨ (β=1/6 ∧ n=91)) :
    A < 2^n := by
  have he := regular_estimates (P:=fivePrice β)
    (five_pair (β:=β) h fa fj (fc.mono (by decide))
      (fun h2 => (ha h2).elim) (fun _ => hb)) h hX hY hd hn
  have hh : 0.092747*log A < log A/12+0.36832+(fivePrice β).fee := by
    apply arch_cost h hle
    · simpa only [fivePrice,zero_mul,add_zero] using he.standard
    intro hr
    simpa only [fivePrice,zero_mul,add_zero] using
      he.refined (δ:=0.794) (t:=1.861) (by norm_num) (by norm_num) hr (by norm_num)
  apply value_lt
  rcases hbn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [fivePrice,Pricing.fee] at hh ⊢ <;>
    linarith only [hh,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

end DominantCore
variable {x y z : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem core_exact (hy : 1< y) (hz : 1< z) (h : PrimitiveSum (y^5) (x^2) (z^7))
    (hle : z^7 ≤ y^5) :
    y^5 < 2^(if 2 ∣ y^5 then 72 else if 2 ∣ z^7 then 82 else 91) := by
  obtain ⟨X,Y,hX,hY,hd⟩ := DegreeSix.signed h
  have hn : ¬ IsSquare (-4*(X:ℚ)/(3*((z^7:ℕ):ℚ))) := by
    intro hb
    have sqY := (dominant_bad h ⟨x,sq x⟩ hle hX hY hd hb).2
    have sy : IsSquare y := by
      apply HighPair.cancel_square (r:=y^2) (by positivity)
      rw [show (y^2)^2 * y = y^5 by ring]
      exact sqY
    obtain ⟨a,hya⟩ := sy
    have hy' : 1< a := by
      by_contra! hh
      have := Nat.mul_le_mul hh hh
      omega
    have ey : y^5=a^10 := by rw [hya]; ring
    rw [ey] at h hle hX
    exact HighPair.exceptional sevenChecks hy' hz (by decide : 7≤(10:ℕ))
      (by decide) (by decide) h hle hX hY hd hb
  have hj := square_full (J:=x^2) ⟨x,sq x⟩ h.b_pos
  have fa := Full.pow (by omega : 0< y) 5
  have fc := Full.pow (by omega : 0< z) 7
  by_cases ha : 2 ∣ y^5
  · rw [if_pos ha]
    exact DominantCore.even_bound h fa hj fc ha hle hX hY hd hn
  rw [if_neg ha]
  by_cases hc : 2 ∣ z^7
  · rw [if_pos hc]
    exact DominantCore.odd_bound h fa hj fc ha hle hX hY hd hn
      (off_seven fc hc) (.inl ⟨rfl,rfl⟩)
  rw [if_neg hc]
  exact DominantCore.odd_bound (β:=1/6) h fa hj fc ha hle hX hY hd hn
    (.inl le_rfl) (.inr ⟨rfl,rfl⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem core_small (hy : 1< y) (hz : 1< z) (h : PrimitiveSum (y^5) (x^2) (z^7))
    (hle : z^7 ≤ y^5) : y^5 < 2^91 := by
  have ht := core_exact hy hz h hle
  split_ifs at ht <;> omega

end LargePairReview
end

-- Stairs
noncomputable section
namespace Quartic.OrderFive.Stairs
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OrderTriple

variable {A J C : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def xHi (C : ℕ) : ℕ :=
  if C < 2^111 then 111 else if C < 2^120 then 117 else
  if C < 2^124 then 121 else if C < 2^128 then 124 else 125

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def zHi (C : ℕ) : ℕ :=
  if C < 2^121 then 117 else if C < 2^125 then 121 else
  if C < 2^129 then 124 else if C < 2^131 then 126 else 128

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma ratio (h : PrimitiveSum A J C) (b n : ℕ)
    (hc : C < 2^(b+n)) (ha : 2^b ≤ A) :
    logHt A J C ≤ log A + n*log 2 + 1/(2:ℝ)^n := by
  let M := max A (max J C)
  have hp : 0 < (A:ℝ) := by exact_mod_cast h.a_pos
  have hm : 0 < (M:ℝ) := by
    exact_mod_cast lt_of_lt_of_le h.a_pos (le_max_left A (max J C))
  have h₀ : C ≤ 2^n * A := by
    rw [pow_add,mul_comm] at hc
    exact hc.le.trans (Nat.mul_le_mul_left _ ha)
  have hm' : (M:ℝ) ≤ (1 + 2^n) * (A:ℝ) := by
    have h₁ : M ≤ (1+2^n)*A := by
      rw [add_mul,one_mul]
      unfold M
      have := h.b_le
      omega
    exact_mod_cast h₁
  have hl := log_le_log hm hm'
  rw [log_mul (by positivity) hp.ne',
    show (1:ℝ) + 2^n = (1+1/2^n)*2^n by
      rw [add_mul,one_mul,div_mul_cancel₀ _ (by positivity),add_comm],
    log_mul (by positivity) (by positivity),log_pow] at hl
  change log M ≤ _
  linarith only [hl,log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+1/2^n)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma stair (h : PrimitiveSum A J C) {r : ℝ}
    (he : Estimates (fivePrice r) A J C) (b n : ℕ)
    (hc : C < 2^(b+n))
    (hnum : n*log 2/12 + (1/(2:ℝ)^n)/12 + log 2/2 +
        r*log 2 + (1/4+5/36)*log 3 - 0.31891 <
        (0.092747-1/12)*(b*log 2)) :
    A < 2^b := by
  by_contra! ha
  have hl := log_le_log (by positivity : (0:ℝ) < 2^b)
    (show (2:ℝ)^b ≤ (A:ℝ) by exact_mod_cast ha)
  rw [log_pow] at hl
  have h₁ := he.standard
  norm_num [Pricing.fee,fivePrice] at h₁
  linarith only [hnum,hl,h₁,ratio h b n hc ha]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem x_ok (h : PrimitiveSum A J C) (hac : A ≤ C) (hg : A < 2^125)
    (hd : max A (max J C) < 2^117 ∨ Estimates (fivePrice (1/6)) A J C) :
    A < 2^(xHi C) := by
  unfold xHi
  split
  · omega
  rcases hd with hs | he
  · split_ifs <;> omega
  split
  next hc =>
    refine stair h he 117 3 hc ?_
    norm_num
    linarith only [log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  split
  next hc =>
    refine stair h he 121 3 hc ?_
    norm_num
    linarith only [log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  split
  next hc =>
    refine stair h he 124 4 hc ?_
    norm_num
    linarith only [log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  exact hg

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem z_ok (h : PrimitiveSum A J C) (hg : A < 2^128)
    (hd : max A (max J C) < 2^117 ∨ Estimates (fivePrice (1/12)) A J C) :
    A < 2^(zHi C) := by
  unfold zHi
  rcases hd with hs | he
  · split_ifs <;> omega
  split
  next hc =>
    refine stair h he 117 4 hc ?_
    norm_num
    linarith only [log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  split
  next hc =>
    refine stair h he 121 4 hc ?_
    norm_num
    linarith only [log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  split
  next hc =>
    refine stair h he 124 5 hc ?_
    norm_num
    linarith only [log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  split
  next hc =>
    refine stair h he 126 5 hc ?_
    norm_num
    linarith only [log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  exact hg

end Quartic.OrderFive.Stairs
end

-- ZFour
noncomputable section
namespace Quartic.OrderFive.ZFour
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OrderTriple

variable {A J C x y z : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma pricing (hz : 0 < z) (hz4 : 4 ∣ z) : OffTwo (z^7) (-1/6) := by
  have hval : 2 ≤ z.factorization 2 := by
    have h := (Nat.factorization_le_iff_dvd (by decide : (4:ℕ) ≠ 0) hz.ne').mpr hz4 2
    have h4 : (4:ℕ).factorization 2 = 2 := by
      rw [show (4:ℕ)=2^2 by decide,Nat.factorization_pow,Finsupp.smul_apply,
          Nat.prime_two.factorization,Finsupp.single_eq_same] <;>
        norm_num
    rwa [h4] at h
  have hd : 2 ∣ z := by omega
  have hb : 14 ≤ (z^7).factorization 2 := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul]
    omega
  have hb' : (14:ℝ) ≤ (z^7).factorization 2 := by exact_mod_cast hb
  exact .inr ⟨dvd_pow hd (by decide),le_min (by norm_num) (by linarith)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma price_bound (h : PrimitiveSum A J C)
    (ha : Estimates (fivePrice (-1/6)) A J C)
    (hc : Estimates (sevenPrice 0.2476) C J A) :
    A < 2^117 ∧ max A (max J C) < 2^121 := by
  have h₁ := ha.standard
  norm_num [Pricing.fee,fivePrice] at h₁
  have hu : max A (max J C) < 2^121 := by
    by_contra! he
    have he' : (2:ℝ)^121 ≤ (max A (max J C):ℕ) := by exact_mod_cast he
    have hH := log_le_log (by positivity) he'
    rw [log_pow,Nat.cast_ofNat] at hH
    change 121*log 2 ≤ logHt A J C at hH
    have hlδ : -(1614450456/1000000000) ≤ log ((199:ℝ)/1000) := by
      have hv : log ((1000:ℝ)/199) ≤ 1614450456/1000000000 := by
        simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
          (enclose 1000 199 1614450453 1614450456 (by decide) (by decide +kernel)).2
      rw [show (199:ℝ)/1000 = ((1000:ℝ)/199)⁻¹ by norm_num,log_inv]
      linarith only [hv]
    have hlt : log ((1418:ℝ)/1000) ≤ 349247430/1000000000 := by
      simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
        (enclose 1418 1000 349247427 349247430 (by decide) (by decide +kernel)).2
    obtain ⟨hr,hs⟩ := dominance (δ:=199/1000) h (by norm_num) (by norm_num)
      (by linarith only [h₁,hH,hlδ,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9])
    have h₂ := hc.refined (t:=1418/1000) (by norm_num) (by norm_num) hr (by norm_num)
    rw [show logHt C J A = logHt A J C by
      unfold logHt; rw [show max C (max J A)=max A (max J C) by omega]] at h₂
    norm_num [Pricing.fee,sevenPrice] at h₂
    norm_num at hs
    linarith only [h₁,h₂,hH,hs,hlt,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]
  refine ⟨?_,hu⟩
  by_contra! he
  have hv : (2:ℝ)^117 ≤ (A:ℝ) := by exact_mod_cast he
  have hl := log_le_log (by positivity) hv
  rw [log_pow,Nat.cast_ofNat] at hl
  have hm : 0 < max A (max J C) := lt_of_lt_of_le h.a_pos (le_max_left ..)
  have hM : ((max A (max J C):ℕ):ℝ) ≤ 2^121 := by exact_mod_cast hu.le
  have hlog := log_le_log (by positivity) hM
  rw [log_pow,Nat.cast_ofNat] at hlog
  change logHt A J C ≤ 121*log 2 at hlog
  linarith only [hlog,hl,h₁,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem small (hy : 0 < y) (hz : 0 < z)
    (h : PrimitiveSum (y^5) (x^2) (z^7)) (hle : y^5 ≤ z^7) (hz4 : 4 ∣ z) :
    y^5 < 2^117 ∧ z^7 < 2^121 := by
  have hz2 : 2 ∣ z^7 := dvd_pow (show 2 ∣ z by omega) (by decide)
  have hy2 : ¬ 2 ∣ y^5 := by
    intro hd
    have hh := Nat.dvd_gcd hd hz2
    rw [h.ac.gcd_eq_one] at hh
    omega
  have hj := square_full (J:=x^2) ⟨x,sq x⟩ h.b_pos
  have hl : LocalPairWith (y^5) (x^2) (z^7) ((fivePrice (-1/6)).gain (y^5) (z^7)) :=
    five_pair (β:=-1/6) h (Full.pow hy 5) hj ((Full.pow hz 7).mono (by decide))
      (fun hd => (hy2 hd).elim) (fun _ => pricing hz hz4)
  have hr : LocalPairWith (z^7) (x^2) (y^5) ((sevenPrice 0.2476).gain (z^7) (y^5)) :=
    seven_pair (γ:=0.2476) h.cba (Full.pow hz 7) hj (Full.pow hy 5)
      (fun _ => le_rfl) (fun hn => (hn hz2).elim)
  rcases two_sided (P:=fivePrice (-1/6)) (Q:=sevenPrice 0.2476) hl hr h ⟨x,sq x⟩
    ((Full.pow hy 5).mono (by decide)) (full_ten_of_odd hz (by decide) (by decide)) hle
      with hm | ⟨h₁,h₂⟩
  · constructor <;> omega
  obtain ⟨hu,hv⟩ := price_bound h h₁ h₂
  exact ⟨hu,by omega⟩

end Quartic.OrderFive.ZFour
end

-- ZThree
noncomputable section
namespace Quartic.OrderFive.ZThree
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OrderTriple

variable {A J C x y z : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def price : Pricing := ⟨0.104482,0.2476,0.0668,1/60⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma price_pair (h : PrimitiveSum C J A) (fc : Full 7 C)
    (fj : Full 2 J) (fa : Full 5 A) (hc3 : 3 ∣ C) :
    LocalPairWith C J A (price.gain C A) := by
  intro X Y hX hY hd p ω u v a b hw hx hy ha hb
  by_cases hp : p.val=3
  · have hd3 : p.val ∣ C := by rwa [hp]
    obtain ⟨f,g,hf,hg,hs⟩ := Active.measured (s:=true) p h fc hd3 hX hY hd hw hx hy ha hb
    refine ⟨f,g,hf,hg,?_⟩
    norm_num [price,Pricing.gain,Active.target,Active.rate,Active.cost2,Active.cost3] at hs ⊢
    linarith only [hs,show 0 ≤ (A.factorization p.val:ℝ) by positivity]
  have ho := seven_pair (γ:=0.2476) h fc fj fa
    (fun _ => le_rfl) (fun _ => by norm_num) hX hY hd p hw hx hy ha hb
  simpa only [price,sevenPrice,Pricing.gain,Hex.w3,if_neg hp,mul_zero] using ho

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma price_bound (h : PrimitiveSum A J C)
    (ha : Estimates (fivePrice (1/12)) A J C)
    (hc : Estimates (price) C J A) :
    A < 2^118 ∧ max A (max J C) < 2^122 := by
  have h₁ := ha.standard
  norm_num [Pricing.fee,fivePrice] at h₁
  have hu : max A (max J C) < 2^122 := by
    by_contra! he
    have he' : (2:ℝ)^122 ≤ (max A (max J C):ℕ) := by exact_mod_cast he
    have hH := log_le_log (by positivity) he'
    rw [log_pow,Nat.cast_ofNat] at hH
    change 122*log 2 ≤ logHt A J C at hH
    have hlδ : -(1016111069/1000000000) ≤ log ((362:ℝ)/1000) := by
      have hv : log ((1000:ℝ)/362) ≤ 1016111069/1000000000 := by
        simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
          (enclose 1000 362 1016111066 1016111069 (by decide) (by decide +kernel)).2
      rw [show (362:ℝ)/1000 = ((1000:ℝ)/362)⁻¹ by norm_num,log_inv]
      linarith only [hv]
    have hlt : log ((1544:ℝ)/1000) ≤ 434376453/1000000000 := by
      simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
        (enclose 1544 1000 434376450 434376453 (by decide) (by decide +kernel)).2
    obtain ⟨hr,hs⟩ := dominance (δ:=362/1000) h (by norm_num) (by norm_num)
      (by linarith only [h₁,hH,hlδ,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9])
    have h₂ := hc.refined (t:=1544/1000) (by norm_num) (by norm_num) hr (by norm_num)
    rw [show logHt C J A = logHt A J C by
      unfold logHt; rw [show max C (max J A)=max A (max J C) by omega]] at h₂
    norm_num [Pricing.fee,price] at h₂
    norm_num at hs
    linarith only [h₁,h₂,hH,hs,hlt,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]
  refine ⟨?_,hu⟩
  by_contra! he
  have hv : (2:ℝ)^118 ≤ (A:ℝ) := by exact_mod_cast he
  have hl := log_le_log (by positivity) hv
  rw [log_pow,Nat.cast_ofNat] at hl
  have hm : 0 < max A (max J C) := lt_of_lt_of_le h.a_pos (le_max_left ..)
  have hM : ((max A (max J C):ℕ):ℝ) ≤ 2^122 := by exact_mod_cast hu.le
  have hlog := log_le_log (by positivity) hM
  rw [log_pow,Nat.cast_ofNat] at hlog
  change logHt A J C ≤ 122*log 2 at hlog
  linarith only [hlog,hl,h₁,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem small (hy : 0 < y) (hz : 0 < z)
    (h : PrimitiveSum (y^5) (x^2) (z^7)) (hle : y^5 ≤ z^7) (hz2 : 2 ∣ z^7) (hz3 : 3 ∣ z) :
    y^5 < 2^118 ∧ z^7 < 2^122 := by
  have hy2 : ¬ 2 ∣ y^5 := by
    intro hd
    have hh := Nat.dvd_gcd hd hz2
    rw [h.ac.gcd_eq_one] at hh
    omega
  have hj := square_full (J:=x^2) ⟨x,sq x⟩ h.b_pos
  have hl : LocalPairWith (y^5) (x^2) (z^7) ((fivePrice (1/12)).gain (y^5) (z^7)) :=
    five_pair (β:=1/12) h (Full.pow hy 5) hj ((Full.pow hz 7).mono (by decide))
      (fun hd => (hy2 hd).elim) (fun _ => off_seven (Full.pow hz 7) hz2)
  have hr : LocalPairWith (z^7) (x^2) (y^5) ((price).gain (z^7) (y^5)) :=
    price_pair h.cba (Full.pow hz 7) hj (Full.pow hy 5) (dvd_pow hz3 (by decide))
  rcases two_sided (P:=fivePrice (1/12)) (Q:=price) hl hr h ⟨x,sq x⟩
    ((Full.pow hy 5).mono (by decide)) (full_ten_of_odd hz (by decide) (by decide)) hle
      with hm | ⟨h₁,h₂⟩
  · constructor <;> omega
  obtain ⟨hu,hv⟩ := price_bound h h₁ h₂
  exact ⟨hu,by omega⟩

end Quartic.OrderFive.ZThree
end

-- FifthSide7
namespace LargePairReview.Side7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Class (y z rY rZ : ℕ) (sub : Bool) : Prop :=
  (rY % 2=0 ∧ rZ=1 ∧ y^5<2^116 ∧ z^7<2^121 ∧ (4 ∣ y → y^5 < 2^91 ∧ z^7 < 2^91)) ∨
  (rZ % 2=0 ∧ rY=(if sub then 7 else 1) ∧ y^5<2^128 ∧ z^7<2^134 ∧ (4 ∣ z → y^5 < 2^117 ∧ z^7 < 2^121) ∧ (3 ∣ z → y^5 < 2^118 ∧ z^7 < 2^122) ∧ y^5 < 2^(Quartic.OrderFive.Stairs.zHi (z^7))) ∨
  (rY % 2=1 ∧ rZ % 2=1 ∧ (if sub then rZ % 4=rY % 4 else (rZ+rY) % 4=0) ∧
    y^5<2^125 ∧ z^7<2^129 ∧ y^5 < 2^(Quartic.OrderFive.Stairs.xHi (z^7)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Checks : Prop :=
  ∀ (y z rY rZ : ℕ) (sub : Bool), 1< y → 1< z → Nat.Coprime y z →
    y^5≤ z^7 → y % 8=rY → z % 8=rZ → Class y z rY rZ sub →
    IsSquare (if sub then z^7-y^5 else z^7+y^5) → False

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Bounds (y z : ℕ) : Prop :=
  (2 ∣ y^5 ∧ y^5 < 2^116 ∧ z^7 < 2^121 ∧ (4 ∣ y → y^5 < 2^91 ∧ z^7 < 2^91)) ∨
  (¬2 ∣ y^5 ∧ 2 ∣ z^7 ∧ y^5 < 2^128 ∧ z^7 < 2^134 ∧ (4 ∣ z → y^5 < 2^117 ∧ z^7 < 2^121) ∧ (3 ∣ z → y^5 < 2^118 ∧ z^7 < 2^122) ∧ y^5 < 2^(Quartic.OrderFive.Stairs.zHi (z^7))) ∨
  (¬2 ∣ y^5 ∧ ¬2 ∣ z^7 ∧ y^5 < 2^125 ∧ z^7 < 2^129 ∧ y^5 < 2^(Quartic.OrderFive.Stairs.xHi (z^7)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma squares (x : ℕ) : x^2 % 8=0 ∨ x^2 % 8=1 ∨ x^2 % 8=4 := by
  rw [Nat.pow_mod]
  have h : x % 8<8 := Nat.mod_lt _ (by decide)
  generalize x % 8 = i at *
  interval_cases i <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma powers (v : ℕ) :
    (v % 8 % 2=0 ∧ v^5 % 8=0 ∧ v^7 % 8=0) ∨
    (v % 8 % 2=1 ∧ v^5 % 8=v % 8 ∧ v^7 % 8=v % 8) := by
  rw [show v^5 % 8=(v % 8)^5 % 8 by rw [Nat.pow_mod],
      show v^7 % 8=(v % 8)^7 % 8 by rw [Nat.pow_mod]]
  have h : v % 8<8 := Nat.mod_lt _ (by decide)
  generalize v % 8 = i at *
  interval_cases i <;> decide

variable {x y z : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma classify (sub : Bool) (hc : Nat.Coprime y z) (hb : Bounds y z)
    (e : if sub then x^2+y^5=z^7 else z^7+y^5=x^2) :
    Class y z (y % 8) (z % 8) sub := by
  have he : ¬(2 ∣ y ∧ 2 ∣ z) := by
    rintro ⟨h₁,h₂⟩
    have hh := Nat.dvd_gcd h₁ h₂
    rw [hc.gcd_eq_one] at hh
    omega
  have hs := squares x
  have hy := powers y
  have hz := powers z
  rcases hb with ⟨hy₀,hy₁,hz₁,hy4⟩ | ⟨hy₀,hz₀,hy₁,hz₁,h4,h3,hsz⟩ | ⟨hy₀,hz₀,hy₁,hz₁,hsx⟩
  · refine Or.inl ⟨by omega,?_,hy₁,hz₁,hy4⟩
    cases sub <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e <;> omega
  · refine Or.inr (Or.inl ⟨by omega,?_,hy₁,hz₁,h4,h3,hsz⟩)
    cases sub <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e ⊢ <;> omega
  · refine Or.inr (Or.inr ⟨by omega,by omega,?_,hy₁,hz₁,hsx⟩)
    cases sub <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e ⊢ <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem close (checks : Checks) (x y z : ℕ) (hx : 1< x) (hy : 1< y) (hz : 1< z)
    (hc : Nat.Coprime y z) (hle : y^5≤ z^7) (hb : Bounds y z)
    (e : Eqn x y z 5 7) : False := by
  unfold Eqn at e
  rcases e with h|h|h
  · apply checks y z (y % 8) (z % 8) true hy hz hc hle rfl rfl
      (classify (x:=x) true hc hb (by simpa using h))
    refine ⟨x,?_⟩
    change z^7-y^5=x*x
    rw [←sq]
    omega
  · have hp : 0< x^2 := by positivity
    omega
  · apply checks y z (y % 8) (z % 8) false hy hz hc hle rfl rfl
      (classify (x:=x) false hc hb (by simpa [add_comm] using h))
    exact ⟨x,by simpa [sq,add_comm] using h⟩

end LargePairReview.Side7
