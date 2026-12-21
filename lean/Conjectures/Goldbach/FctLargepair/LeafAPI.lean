import Mathlib
import Conjectures.Goldbach.FctLargepair.Higher
import Conjectures.Goldbach.FctLargepair.Six

/-
SPDX-License-Identifier: Apache-2.0
Bounds and finite certificates for the primitive equation with powers 2,j,k.
The comparison and mask arguments adapt the registered FctQuartic and
OpenAI NumberTheory Beal and OrderTriple constructions to these signatures.
All arithmetic checks use closed natural number expressions.
-/

-- FifthMasks
noncomputable section
namespace LargePairReview.FifthMasks
open OAI.NumberTheory.Beal

structure Job where
  k : ℕ
  hy : ℕ
  hz : ℕ
  dy : ℕ
  ry : ℕ
  dz : ℕ
  rz : ℕ
  ny : Bool
  nz : Bool

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def mods : List ℕ :=
  [64,9,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,
   193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,
   293,307,311,313,317]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma pos : ∀ q ∈ mods, 0< q := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Need (j : Job) (y z : ℕ) : Prop :=
  ∀ q : ℕ, 0< q → ∃ v : ZMod q,
    (if j.nz then -(z:ZMod q)^j.k else (z:ZMod q)^j.k) +
    (if j.ny then -(y:ZMod q)^5 else (y:ZMod q)^5) = v^2

open Quartic.OrderFive.Stairs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Job.hAt (j : Job) (z : ℕ) :=
  if j.dy=1 then j.hy else if j.hy=125 then xHi (z^7)
  else if j.hy=128 then zHi (z^7) else j.hy

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def No (j : Job) : Prop :=
  ∀ y z : ℕ, 1< y → 1< z → Nat.Coprime y z →
    y^5<2^j.hy → z^j.k<2^j.hz → y % j.dy=j.ry → z % j.dz=j.rz → y^5 < 2^(j.hAt z) → Need j y z → False

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def bound (i h : ℕ) := Pair.bisect i (2^h-1) 30 0 + 1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Job.m (j : Job) := (bound j.k j.hz - 1) / j.dz + 1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Job.y (j : Job) (t : ℕ) := j.dy*t+j.ry
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Job.z (j : Job) (i : ℕ) := j.dz*i+j.rz

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def signed (q u : ℕ) (neg : Bool) := if neg then (q-u % q) % q else u % q

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def pattern (dy ry q : ℕ) (ny : Bool) : ℕ :=
  let f := PowerMasks.column 2 1 q
  let t := f ||| (f <<< (q*q))
  Pair.unionBits q fun b =>
    t >>> (PowerMasks.rot q ((dy*b+ry)^5) ny * q - b)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def word (j : Job) (z q : ℕ) :=
  (pattern j.dy j.ry q j.ny >>> (signed q (z^j.k) j.nz*q)) &&& Pair.low q

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def mask (j : Job) (n z q : ℕ) : ℕ :=
  Pair.copies q (n/q+1) (word j z q)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def reject (j : Job) (z t : ℕ) : Bool :=
  let y := j.y t
  (y.ble 1 || (bound 5 j.hy).ble y || y.gcd z != 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def test (j : Job) (n i : ℕ) : Bool :=
  let z := j.z i
  z.ble 1 || (bound j.k j.hz).ble z ||
    (((2:ℕ)^(j.hAt z)).ble ((j.dy*n)^5) &&
      Pair.allBits (reject j z) 28 0 (Pair.sift (mask j n z) mods (Pair.low n)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Span (j : Job) (lo hi : ℕ) : Prop :=
  ∀ i : ℕ, lo ≤ i → i < hi → ∃ n : ℕ, test j n i = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem fixed {j : Job} {L U n : ℕ}
    (h : (List.range' L (U-L)).all (test j n) = true) : Span j L U := by
  intro i hl hu
  exact ⟨n,AllSix.inrow (a:=i) (L:=L) (U:=U) (f:=test j n) h hl hu⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Bounds (j : Job) : Prop :=
  0< j.dy ∧ 0< j.dz ∧ 2^j.hy ≤ (bound 5 j.hy)^5 ∧ 2^j.hz ≤ (bound j.k j.hz)^j.k

variable {j : Job} {q y z t i x : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma plus (hy : j.ny=false) (hz : j.nz=false) (he : z^j.k+y^5=x^2) : Need j y z := by
  intro q _
  refine ⟨x,?_⟩
  simpa [hy,hz] using congrArg (fun t : ℕ => (t:ZMod q)) he

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma subY (hy : j.ny=true) (hz : j.nz=false) (he : x^2+y^5=z^j.k) : Need j y z := by
  intro q _
  refine ⟨x,?_⟩
  simp only [hy,hz,Bool.false_eq_true,ite_true,ite_false,← sub_eq_add_neg,sub_eq_iff_eq_add]
  simpa using congrArg (fun t : ℕ => (t:ZMod q)) he.symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma subZ (hy : j.ny=false) (hz : j.nz=true) (he : x^2+z^j.k=y^5) : Need j y z := by
  intro q _
  refine ⟨x,?_⟩
  simp only [hy,hz,Bool.false_eq_true,ite_true,ite_false]
  rw [add_comm,← sub_eq_add_neg,sub_eq_iff_eq_add]
  simpa using congrArg (fun t : ℕ => (t:ZMod q)) he.symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma signed_cast (hq : 0< q) (a : ℕ) (s : Bool) :
    (signed q a s:ZMod q) = if s then -(a:ZMod q) else a := by
  cases s
  · simp [signed]
  change (((q-a % q) % q:ℕ):ZMod q) = -(a:ZMod q)
  rw [ZMod.natCast_mod,Nat.cast_sub (Nat.mod_lt _ hq).le,
    ZMod.natCast_self,ZMod.natCast_mod,zero_sub]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma rot_cast (hq : 0< q) (a : ℕ) (s : Bool) :
    (PowerMasks.rot q a s:ZMod q) = if s then -(a:ZMod q) else a := by
  cases s
  · change ((q-(q-a % q) % q:ℕ):ZMod q)=(a:ZMod q)
    rw [Nat.cast_sub (Nat.mod_lt _ hq).le,ZMod.natCast_mod,
      Nat.cast_sub (Nat.mod_lt _ hq).le,ZMod.natCast_self,ZMod.natCast_mod]
    simp
  change ((q-a % q:ℕ):ZMod q) = -(a:ZMod q)
  rw [Nat.cast_sub (Nat.mod_lt _ hq).le,ZMod.natCast_self,ZMod.natCast_mod,zero_sub]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma word_hit (h : Need j (j.y t) z) (hq : 0< q) : (word j z q).testBit (t % q) := by
  let r := t % q
  let u := (j.dy*r+j.ry)^5
  let k := PowerMasks.rot q u j.ny
  let s := signed q (z^j.k) j.nz
  have hr : r < q := Nat.mod_lt _ hq
  have hs : s < q := by dsimp [s,signed]; split <;> exact Nat.mod_lt _ hq
  have hk : 1 ≤ k ∧ k ≤ q := by
    have h₁ := Nat.mod_lt u hq
    have h₂ := Nat.mod_lt (q-u % q) hq
    dsimp [k,PowerMasks.rot]
    split <;> omega
  have hm : r ≤ k*q := calc
    r ≤ q := hr.le
    _ = 1*q := (one_mul _).symm
    _ ≤ k*q := Nat.mul_le_mul_right q hk.1
  change ((pattern j.dy j.ry q j.ny >>> (s*q)) &&& Pair.low q).testBit r = true
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight]
  refine ⟨?_,Pair.testBit_low hr⟩
  unfold pattern
  apply Pair.unionBit hr
  change ((PowerMasks.column 2 1 q ||| (PowerMasks.column 2 1 q <<< (q*q))) >>>
     (k*q-r)).testBit (s*q+r) = true
  rw [Nat.testBit_shiftRight,show k*q-r+(s*q+r) = (s+k)*q by rw [add_mul]; omega]
  apply PowerMasks.twice (v:=s+k) hq (by omega)
  obtain ⟨v,hv⟩ := h q hq
  refine ⟨v,?_⟩
  rw [Nat.cast_add, Nat.cast_one, one_mul]
  dsimp only [s,k]
  rw [signed_cast hq,rot_cast hq]
  simpa [Job.y,u,r] using hv

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma mask_hit {n : ℕ} (h : Need j (j.y t) z) (hq : 0< q) (ht : t < n) :
    (mask j n z q).testBit t := by
  have hs : t < q*(n/q+1) := by
    rw [mul_add,mul_one]
    have h₁ := Nat.mod_add_div n q
    have h₂ := Nat.mod_lt n hq
    omega
  have hl : word j z q ≤ Pair.low q := Nat.and_le_right
  rw [Pair.low_eq] at hl
  have he : word j z q < 2^q := by have := Nat.two_pow_pos q; omega
  rw [mask, Pair.copies_bit hq he hs]
  exact word_hit h hq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem join {L U M : ℕ} (ha : Span j L M) (hb : Span j M U) : Span j L U := by
  intro v hl hu
  by_cases h : v < M
  · exact ha v hl h
  · exact hb v (le_of_not_gt h) hu

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem close (hb : Bounds j) (hs : Span j 0 j.m) : No j := by
  intro y z hy hz hc hye hze hmy hmz hat h
  obtain ⟨hdy,hdz,hyb,hzb⟩ := hb
  have hY : y < bound 5 j.hy := by
    by_contra! he
    exact (hyb.trans (Nat.pow_le_pow_left he 5)).not_gt hye
  have hZ : z < bound j.k j.hz := by
    by_contra! he
    exact (hzb.trans (Nat.pow_le_pow_left he j.k)).not_gt hze
  let t := y/j.dy
  let i := z/j.dz
  have hi : i< j.m := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : z≤ bound j.k j.hz-1))
  have ey : j.y t=y := by rw [Job.y,←hmy,add_comm]; exact Nat.mod_add_div _ _
  have ez : j.z i=z := by rw [Job.z,←hmz,add_comm]; exact Nat.mod_add_div _ _
  obtain ⟨n,hh⟩ := hs i (Nat.zero_le _) hi
  simp only [test] at hh
  rw [ez] at hh
  have hz₁ : z.ble 1=false := by rw [←Bool.not_eq_true,Nat.ble_eq]; omega
  have hz₂ : (bound j.k j.hz).ble z=false := by rw [←Bool.not_eq_true,Nat.ble_eq]; omega
  simp only [hz₁,hz₂,Bool.false_or] at hh
  have hf : Need j (j.y t) z := by rw [ey]; exact h
  obtain ⟨hn,hr₀⟩ := LargePairReview.joinedBool.mp hh
  rw [Nat.ble_eq] at hn
  have ht' : t < n := by
    by_contra! hnt
    have hy₀ : j.dy*t ≤ y := by
      unfold Job.y at ey
      omega
    exact (hn.trans (Nat.pow_le_pow_left ((Nat.mul_le_mul_left j.dy hnt).trans hy₀) 5)).not_gt hat
  have hk := Pair.sift_bit (f:=mask j n z) (l:=mods)
    (fun q hq => mask_hit hf (pos q hq) ht') (Pair.testBit_low ht')
  have hr := Pair.allBits_ok hr₀ hk
  simp only [zero_add,reject] at hr
  rw [ey] at hr
  have hy₁ : y.ble 1=false := by rw [←Bool.not_eq_true,Nat.ble_eq]; omega
  have hy₂ : (bound 5 j.hy).ble y=false := by rw [←Bool.not_eq_true,Nat.ble_eq]; omega
  simp [hy₁,hy₂,hc.gcd_eq_one] at hr

end LargePairReview.FifthMasks
end

-- YFour
noncomputable section
namespace Quartic.OrderFive.YFour
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OrderTriple Shape DegreeSix

variable {A J C x y z : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma large_order (hy : 0 < y) (hd : 4 ∣ y) :
    10 ≤ (y^5).factorization 2 := by
  have hv : 2 ≤ y.factorization 2 := by
    have h := (Nat.factorization_le_iff_dvd (by decide : (4:ℕ) ≠ 0) hy.ne').mpr hd 2
    have h4 : (4:ℕ).factorization 2 = 2 := by
      rw [show (4:ℕ)=2^2 by decide,Nat.factorization_pow,Finsupp.smul_apply,
          Nat.prime_two.factorization,Finsupp.single_eq_same] <;> norm_num
    rwa [h4] at h
  rw [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul]
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma price_pair (h : PrimitiveSum C J A) (fc : Full 7 C)
    (fj : Full 2 J) (fa : Full 5 A) (hC : ¬ 2 ∣ C)
    (hm : 10 ≤ A.factorization 2) :
    LocalPairWith C J A ((sevenPrice (-1/3)).gain C A) := by
  intro X Y hX hY hd p ω u v a b hw hx hy ha hb
  by_cases hp : p.val=2
  · have h5 : 5 ≤ A.factorization p.val := by rw [hp]; omega
    have hn : ¬ p.val ∣ C := by rwa [hp]
    have hf := Off.unmeasured_two_div p hp h h5 hn hX hd hw hx hy ha hb
    have hg := Off.unmeasured_two_div p hp h h5 hn hX hd hw hx hy
      (by rw [neg_sq,ha] : (-a)^2=v+u) hb
    have hh : (10:ℝ) ≤ (A.factorization p.val:ℝ) := by rw [hp]; exact_mod_cast hm
    have hw₂ : w p = 1 := by simp [w,hp]
    have hw₃ : Hex.w3 p = 0 := by simp [Hex.w3,hp]
    have hz₀ : C.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hn
    have ht : (sevenPrice (-1/3)).gain C A p ≤
        min (1/6) (((A.factorization p.val:ℝ)-8)/12) := by
      change 0.104482*(C.factorization p.val:ℝ) - (-1/3)*w p -
        (5/36)*Hex.w3 p - (1/60)*(A.factorization p.val:ℝ) ≤ _
      rw [hw₂,hw₃,hz₀,Nat.cast_zero]
      apply le_min <;> linarith only [hh]
    exact ⟨_,_,hf,hg,by linarith only [ht]⟩
  have ho := seven_pair (γ:=1/6) h fc fj fa
    (fun hd => (hC hd).elim) (fun _ => le_rfl) hX hY hd p hw hx hy ha hb
  simpa only [sevenPrice,Pricing.gain,w,if_neg hp,mul_zero] using ho

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma fourth_bound (h : PrimitiveSum A J C) (hle : A ≤ C)
    (ha : 0.0921*log A < logHt A J C/12 + 0.429*log 2 + (1/4+7/78)*log 3 - 0.25604)
    (hc : Estimates (sevenPrice (-1/3)) C J A) : A < 2^91 ∧ C < 2^91 := by
  have he := h.eqn
  have hh : logHt A J C ≤ log C + log 2 := by
    rw [←log_mul (by have := h.c_pos; positivity) (by norm_num)]
    apply log_le_log
    · exact_mod_cast lt_of_lt_of_le h.a_pos (le_max_left A (max J C))
    exact_mod_cast (show max A (max J C) ≤ C*2 by omega)
  have hr := hc.standard
  rw [show logHt C J A = logHt A J C by
    unfold logHt; rw [show max C (max J A)=max A (max J C) by omega]] at hr
  norm_num [Pricing.fee,sevenPrice] at hr
  have hu : C < 2^91 := by
    by_contra! hm
    have hv : (2:ℝ)^91 ≤ (C:ℝ) := by exact_mod_cast hm
    have hl := log_le_log (by positivity) hv
    rw [log_pow,Nat.cast_ofNat] at hl
    linarith only [ha,hr,hh,hl,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  exact ⟨hle.trans_lt hu,hu⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem small (hy : 1 < y) (hz : 1 < z) (h : PrimitiveSum (y^5) (x^2) (z^7))
    (hle : y^5 ≤ z^7) (ha : 2 ∣ y^5) :
    y^5 < 2^116 ∧ z^7 < 2^121 ∧ (4 ∣ y → y^5 < 2^91 ∧ z^7 < 2^91) := by
  have hn : ¬ 2 ∣ z^7 := by
    intro hd
    have hh := Nat.dvd_gcd ha hd
    rw [h.ac.gcd_eq_one] at hh
    omega
  have fa := Full.pow (by omega : 0 < y) 5
  have fc := Full.pow (by omega : 0 < z) 7
  have fj := square_full (J:=x^2) ⟨x,sq x⟩ h.b_pos
  obtain ⟨X,Y,hX,hY,hd⟩ := DegreeSix.signed h
  obtain ⟨U,V,hU,hV,hd'⟩ := DegreeSix.signed h.cba
  have hb : ¬ IsSquare (-4*(U:ℚ)/(3*((y^5:ℕ):ℚ))) :=
    LargePairReview.HighPair.exceptional_five hz hy (by decide : 7≤(7:ℕ))
      (by decide) h.cba hle hU hV hd'
  have hg := regular_small_of_large h hle hX hY hd hU hV hd' hb
  have h₀ := EvenD.global_of_local
    (EvenD.local_pair h fa fj (fc.mono (by decide)) ha) (EvenD.gain_sum (y^5)) h hX hY hd hg
  have h₁ : 0.0921*log (y^5:ℕ) < logHt (y^5) (x^2) (z^7)/12 + 0.429*log 2 +
      (1/4+7/78)*log 3 - 0.25604 := by
    linarith only [h₀,OrderTriple.phiD_lt]
  have hc := regular_estimates (P:=sevenPrice (1/6))
    (seven_pair (γ:=1/6) h.cba fc fj fa (fun d => (hn d).elim) (fun _ => le_rfl))
    h.cba hU hV hd' hb
  have hu := (EvenD.bound_even_y (by omega) (by omega) h ha hle hc).2
  have hy' : y^5 < 2^116 := by
    by_contra! he
    have hv : (2:ℝ)^116 ≤ ((y^5:ℕ):ℝ) := by exact_mod_cast he
    have hl := log_le_log (by positivity) hv
    rw [log_pow,Nat.cast_ofNat] at hl
    have hm : 0 < max (y^5) (max (x^2) (z^7)) := lt_of_lt_of_le h.a_pos (le_max_left ..)
    have hM : ((max (y^5) (max (x^2) (z^7)):ℕ):ℝ) ≤ 2^121 := by exact_mod_cast hu.le
    have hlog := log_le_log (by positivity) hM
    rw [log_pow,Nat.cast_ofNat] at hlog
    change logHt (y^5) (x^2) (z^7) ≤ 121*log 2 at hlog
    linarith only [hl,hlog,h₁,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]
  refine ⟨hy',by omega,?_⟩
  intro hf
  have hr := regular_estimates (P:=sevenPrice (-1/3))
    (price_pair h.cba fc fj fa hn (large_order (by omega) hf)) h.cba hU hV hd' hb
  exact fourth_bound h hle h₁ hr

end Quartic.OrderFive.YFour
end

-- LeafJoin
namespace LargePairReview.FifthMasks
open Quartic.OrderFive
variable {y z x k : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rectangular (k h : ℕ) (ny nz : Bool) : Job := ⟨k,h,h,1,0,1,0,ny,nz⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def width (k : ℕ) := if k=9 then 102 else 93
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def WideRows : Prop :=
  ∀ k : ℕ, 9 ≤ k → k ≠ 10 → k ≤ 92 →
    No (rectangular k (width k) false false) ∧
    No (rectangular k (width k) false true) ∧
    No (rectangular k (width k) true false)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem wide_ok (c : WideRows) : WideChecks := by
  intro k x y z hk hn hx hy hz hc hY hZ e
  have ht : k≤92 := by
    by_cases h : k=9
    · omega
    rw [if_neg h] at hZ
    by_contra! hl
    have hg := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hl).trans
      (Nat.pow_le_pow_left (show 2≤ z by omega) k)
    omega
  obtain ⟨cp,cz,cy⟩ := c k hk hn ht
  rcases e with e|e|e
  · apply cy y z hy hz hc hY hZ (by change y % 1=0; omega) (by change z % 1=0; omega) hY
    exact subY rfl rfl e
  · apply cz y z hy hz hc hY hZ (by change y % 1=0; omega) (by change z % 1=0; omega) hY
    exact subZ rfl rfl e
  · apply cp y z hy hz hc hY hZ (by change y % 1=0; omega) (by change z % 1=0; omega) hY
    exact plus (x:=x) rfl rfl (by change z^k+y^5=x^2; omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Core7 : Prop :=
  No (rectangular 7 91 false false) ∧ No (rectangular 7 91 false true)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def yEven (s : Bool) : Job := ⟨7,116,121,4,2,8,1,s,false⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def yFour (s : Bool) : Job := ⟨7,91,91,4,0,8,1,s,false⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def zry (s : Bool) : ℕ → ℕ
  | 0 => if s then 23 else 1
  | 1 => if s then 15 else 9
  | 2 => if s then 7 else 17
  | 3 => if s then 23 else 49
  | 4 => if s then 55 else 17
  | 5 => if s then 47 else 25
  | 6 => if s then 7 else 65
  | 7 => if s then 71 else 1
  | _ => if s then 31 else 41

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def zrz : ℕ → ℕ
  | 0 => 6
  | 1 => 10
  | 2 => 2
  | 3 => 2
  | 4 => 10
  | 5 => 14
  | 6 => 22
  | 7 => 26
  | _ => 34

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def zslot (s : Bool) (j : ℕ) : Job :=
  ⟨7, if j=0 then 118 else 128, if j=0 then 122 else 134,
    if j<3 then 24 else 72, zry s j, if j<3 then 12 else 36, zrz j, s, false⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def ZRows (s : Bool) : Prop := ∀ j : ℕ, j<9 → No (zslot s j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def zscore (s : Bool) (a b : ℕ) : ℕ :=
  if s then (b^7 % 9+9-a^5 % 9) % 9 else (b^7 % 9+a^5 % 9) % 9

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem zgrid (s : Bool) :
    ∀ i l : Fin 9,
    let a := 8*i.val + (if s then 7 else 1 : ℕ)
    let b := 4*l.val + 2
    ¬(3 ∣ a ∧ 3 ∣ b) →
    (zscore s a b=0 ∨ zscore s a b=1 ∨ zscore s a b=4 ∨ zscore s a b=7) →
    ∃ j : Fin 9, a % (zslot s j.val).dy=(zslot s j.val).ry ∧
                 b % (zslot s j.val).dz=(zslot s j.val).rz := by
  cases s <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma zlocate (s : Bool) (hy : y % 8 = if s then 7 else 1)
    (hz : z % 4=2) (hc : Nat.Coprime y z) (hle : y^5≤ z^7)
    (ep : IsSquare (if s then z^7-y^5 else z^7+y^5)) :
    ∃ j : ℕ, j<9 ∧ y % (zslot s j).dy=(zslot s j).ry ∧
      z % (zslot s j).dz=(zslot s j).rz := by
  obtain ⟨u,hu⟩ := ep
  rw [←sq] at hu
  have hn : ¬(3 ∣ y % 72 ∧ 3 ∣ z % 36) := by
    rintro ⟨ha,hb⟩
    have hd := Nat.dvd_gcd (show 3 ∣ y by omega) (show 3 ∣ z by omega)
    rw [hc.gcd_eq_one] at hd
    omega
  have hv : zscore s (y % 72) (z % 36)=u^2 % 9 := by
    have h₁ : (y % 72)^5 % 9=y^5 % 9 := by
      rw [Nat.pow_mod (y % 72),show y % 72 % 9=y % 9 by omega,← Nat.pow_mod y]
    have h₂ : (z % 36)^7 % 9=z^7 % 9 := by
      rw [Nat.pow_mod (z % 36),show z % 36 % 9=z % 9 by omega,← Nat.pow_mod z]
    unfold zscore
    rw [h₁,h₂]
    cases s <;> simp at hu ⊢ <;> omega
  have hsq : ∀ i : Fin 9, i.val^2 % 9=0 ∨ i.val^2 % 9=1 ∨ i.val^2 % 9=4 ∨ i.val^2 % 9=7 :=
    by decide
  have hsq' : u^2 % 9=0 ∨ u^2 % 9=1 ∨ u^2 % 9=4 ∨ u^2 % 9=7 := by
    rw [Nat.pow_mod u]
    exact hsq ⟨u % 9,Nat.mod_lt _ (by decide)⟩
  rw [← hv] at hsq'
  have aux := zgrid s ⟨y % 72/8,by omega⟩ ⟨z % 36/4,by omega⟩
  dsimp only at aux
  rw [show 8*(y % 72/8)+(if s then 7 else 1 : ℕ)=y % 72 by omega,
      show 4*(z % 36/4)+2=z % 36 by omega] at aux
  obtain ⟨⟨j,hj⟩,hr,ht⟩ := aux hn hsq'
  refine ⟨j,hj,?_,?_⟩
  · change y % 72 % (if j<3 then 24 else 72)=zry s j at hr
    change y % (if j<3 then 24 else 72)=zry s j
    split_ifs at hr ⊢ <;> omega
  · change z % 36 % (if j<3 then 12 else 36)=zrz j at ht
    change z % (if j<3 then 12 else 36)=zrz j
    split_ifs at ht ⊢ <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def zFour (s : Bool) : Job := ⟨7,117,121,8,if s then 7 else 1,4,0,s,false⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def xcell (s : Bool) (ry rz : ℕ) : Job := ⟨7,125,129,64,ry,64,rz,s,false⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def xres (s : Bool) (rz t : ℕ) : ℕ :=
  ((if s then (rz^7 % 64+64-t) % 64 else (t+64-rz^7 % 64) % 64)^13) % 64

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def xjob (s : Bool) (j t : ℕ) : Job :=
  xcell s (xres s (2*j+1) t) (2*j+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def XRows (s : Bool) : Prop :=
  ∀ j : ℕ, j<32 →
    No (xjob s j 0) ∧ No (xjob s j 4) ∧ No (xjob s j 16) ∧ No (xjob s j 36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Edge7 : Prop :=
  ∀ s : Bool, No (yEven s) ∧ No (yFour s) ∧ ZRows s ∧ No (zFour s) ∧ XRows s

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem fifth_inverse64 (v : ℕ) (hv : v % 2=1) : (v^5 % 64)^13 % 64=v % 64 := by
  have h : ∀ i : Fin 64, i.val % 2=1 → (i.val^5 % 64)^13 % 64=i.val := by decide
  rw [show v^5 % 64=(v % 64)^5 % 64 by rw [Nat.pow_mod]]
  exact h ⟨v % 64,Nat.mod_lt _ (by decide)⟩ (show v % 64 % 2=1 by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem even_square64 (u : ℕ) (hu : u^2 % 2=0) :
    u^2 % 64=0 ∨ u^2 % 64=4 ∨ u^2 % 64=16 ∨ u^2 % 64=36 := by
  have h : ∀ i : Fin 64, i.val^2 % 64 % 2=0 →
      i.val^2 % 64=0 ∨ i.val^2 % 64=4 ∨ i.val^2 % 64=16 ∨ i.val^2 % 64=36 := by decide
  have hh : u^2 % 64 % 2=0 := by omega
  rw [show u^2 % 64=(u % 64)^2 % 64 by rw [Nat.pow_mod]] at hh ⊢
  exact h ⟨u % 64,Nat.mod_lt _ (by decide)⟩ hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma locate64 (s : Bool) (hy : y % 2=1) (hz : z % 2=1) (hle : y^5≤ z^7)
    (ep : IsSquare (if s then z^7-y^5 else z^7+y^5)) :
    ∃ t : ℕ, (t=0 ∨ t=4 ∨ t=16 ∨ t=36) ∧ y % 64=xres s (z % 64) t := by
  obtain ⟨u,hu⟩ := ep
  rw [←sq] at hu
  have he : y^5 % 2=1 := by rw [Nat.pow_mod,hy] <;> decide
  have hf : z^7 % 2=1 := by rw [Nat.pow_mod,hz] <;> decide
  have h0 : u^2 % 2=0 := by cases s <;> simp at hu <;> omega
  refine ⟨u^2 % 64,even_square64 u h0,?_⟩
  unfold xres
  rw [← show z^7 % 64=(z % 64)^7 % 64 by rw [Nat.pow_mod],← fifth_inverse64 y hy]
  have ht : (if s then (z^7 % 64+64-u^2 % 64) % 64 else (u^2 % 64+64-z^7 % 64) % 64) = y^5 % 64 := by
    cases s <;> simp at hu ⊢ <;> omega
  rw [ht]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma edgeNeed {j : Job} {s : Bool} (hk : j.k=7) (hy : j.ny=s)
    (hz : j.nz=false) (hle : y^5≤ z^7)
    (ep : IsSquare (if s then z^7-y^5 else z^7+y^5)) :
    Need j y z := by
  obtain ⟨u,hu⟩ := ep
  rw [←sq] at hu
  cases s
  · exact plus (x:=u) hy hz (by rw [hk]; exact hu)
  · change z^7-y^5=u^2 at hu
    exact subY (x:=u) hy hz (by rw [hk]; omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem edge_ok (c : Edge7) : Side7.Checks := by
  intro y z rY rZ s hy hz hc hle hry hrz cls ep
  obtain ⟨ye,yf,ze,zf,xe⟩ := c s
  rcases cls with ⟨hy₀,hz₀,hY,hZ,hy4⟩ | ⟨hz₀,hy₀,hY,hZ,h4,h3,hsz⟩ | ⟨hy₀,hz₀,h₂,hY,hZ,hsx⟩
  · by_cases hd : 4 ∣ y
    · obtain ⟨u,v⟩ := hy4 hd
      apply yf y z hy hz hc u v (by change y % 4=0; omega) (by change z % 8=1; omega) u
      exact edgeNeed rfl rfl rfl hle ep
    apply ye y z hy hz hc hY hZ (by change y % 4=2; omega) (by change z % 8=1; omega) hY
    exact edgeNeed rfl rfl rfl hle ep
  · by_cases hd : 4 ∣ z
    · obtain ⟨u,v⟩ := h4 hd
      apply zf y z hy hz hc u v (by change y % 8=(if s then 7 else 1); omega)
        (by change z % 4=0; omega) u
      exact edgeNeed rfl rfl rfl hle ep
    obtain ⟨j,hj,ry,rz⟩ := zlocate (y:=y) (z:=z) s (by omega) (by omega) hc hle ep
    have hb : y^5 < 2^(zslot s j).hy ∧ z^7 < 2^(zslot s j).hz := by
      by_cases h0 : j=0
      · subst j
        change z % 12=6 at rz
        exact h3 (by omega)
      · simpa only [zslot,if_neg h0] using And.intro hY hZ
    have hat : y^5 < 2^((zslot s j).hAt z) := by
      by_cases h0 : j=0
      · subst j
        exact hb.1
      · have hd : (zslot s j).dy ≠ 1 := by
          change (if j<3 then (24:ℕ) else 72) ≠ 1
          split <;> decide
        have hh : (zslot s j).hy = 128 := by
          change (if j=0 then (118:ℕ) else 128) = 128
          rw [if_neg h0]
        rw [Job.hAt,if_neg hd,hh]
        exact hsz
    apply ze j hj y z hy hz hc hb.1 hb.2 ry rz hat
    exact edgeNeed rfl rfl rfl hle ep
  · obtain ⟨t,ht,hy'⟩ := locate64 (y:=y) (z:=z) s (by omega) (by omega) hle ep
    let j := z % 64/2
    have hj : j<32 := by unfold j; omega
    have hz' : z % 64=2*j+1 := by unfold j; omega
    rw [hz'] at hy'
    obtain ⟨e₀,e₄,e₁₆,e₃₆⟩ := xe j hj
    have ht' : No (xjob s j t) := by
      rcases ht with rfl|rfl|rfl|rfl
      · exact e₀
      · exact e₄
      · exact e₁₆
      · exact e₃₆
    apply ht' y z hy hz hc hY hZ hy' hz' hsx
    exact edgeNeed rfl rfl rfl hle ep

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem five_seven (base : Core7) (edge : Edge7) : Cut 5 7 := by
  intro x y z hx hy hz hxy hxz hyz e
  have h := fifth_primitive hx hy hz hxy hxz hyz e
  exfalso
  rcases lt_or_ge (z^7) (y^5) with hC|hA
  · have hY : y^5 < 2^91 := core_small hy hz h hC.le
    have hZ : z^7 < 2^91 := by omega
    have hy₀ : y % 1=0 := by omega
    have hz₀ : z % 1=0 := by omega
    rcases e with e|e|e
    · omega
    · exact base.2 y z hy hz hyz hY hZ hy₀ hz₀ hY (subZ rfl rfl e)
    · exact base.1 y z hy hz hyz hY hZ hy₀ hz₀ hY (plus rfl rfl ((Nat.add_comm _ _).trans e))
  apply Side7.close (edge_ok edge) x y z hx hy hz hyz hA _ e
  by_cases hY : 2∣y^5
  · exact .inl ⟨hY,YFour.small hy hz h hA hY⟩
  rcases both_or_small (by omega) (by omega) (by decide) (by decide : Odd 7) h with hm|⟨_,hl,hr⟩
  · unfold Side7.Bounds
    by_cases hZ : 2∣z^7
    · exact .inr (.inl ⟨hY,hZ,by omega,by omega,fun _ => ⟨by omega,by omega⟩,fun _ => ⟨by omega,by omega⟩,Stairs.z_ok h (by omega) (.inl hm)⟩)
    exact .inr (.inr ⟨hY,hZ,by omega,by omega,Stairs.x_ok h hA (by omega) (.inl hm)⟩)
  rw [bothPrices,if_neg hY] at hl hr
  by_cases hZ : 2∣z^7
  · rw [if_pos hZ] at hl hr
    obtain ⟨u,v⟩ := bound_even_z h hl hr
    exact .inr (.inl ⟨hY,hZ,u,by omega,ZFour.small (by omega) (by omega) h hA,ZThree.small (by omega) (by omega) h hA hZ,Stairs.z_ok h u (.inr hl)⟩)
  rw [if_neg hZ] at hl hr
  obtain ⟨u,v⟩ := bound_even_x h hl hr
  exact .inr (.inr ⟨hY,hZ,u,by omega,Stairs.x_ok h hA u (.inr hl)⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem fifth_closed (w : WideRows) (core : Core7) (edge : Edge7) :
    ∀ k : ℕ, 5≤ k → Cut 5 k := by
  intro k hk
  have first : Cut 5 5 := by
    intro x y z hx hy hz _ _ hyz he
    exact False.elim (FiveFive.fifth_nat hx hy hz hyz he)
  by_cases h10 : k=10
  · exact raise_right first (by omega) (by omega)
  by_cases h9 : 9≤ k
  · exact wide_excluded (wide_ok w) k h9 h10
  rcases (show k=5 ∨ k=6 ∨ k=7 ∨ k=8 by omega) with rfl|rfl|rfl|rfl
  · exact first
  · exact full_56
  · exact five_seven core edge
  · exact quartic_multiple (by decide) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem finish (w : WideRows) (core : Core7) (edge : Edge7) :
    ∀ j k : ℕ, 5≤ j → j≤ k → Cut j k := by
  intro j k hj hk
  have five := fifth_closed w core edge
  by_cases hj7 : 7≤ j
  · exact seven_all j k hj7 (hj7.trans hk)
  rcases (show j=5 ∨ j=6 by omega) with rfl|rfl
  · exact five k hk
  by_cases hk11 : 11≤ k
  · exact six_full AllSix.sixthFull hk11
  rcases (show k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact six_six
  · exact cube_to_six Conjectures.Goldbach.FctCube7
  · exact quartic_multiple (by decide) (by decide) (by decide)
  · exact cube_to_six Conjectures.Goldbach.FctCube9
  · exact raise_right (swap_cut (five 6 (by decide))) (by decide) (by decide)

end LargePairReview.FifthMasks
