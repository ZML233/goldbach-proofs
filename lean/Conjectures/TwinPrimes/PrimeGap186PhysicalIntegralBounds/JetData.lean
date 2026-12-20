import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Foundations
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors. PrimeGaps186
61340d0b74163003b32756bb16e91d9209a5e330
Physical186 proofs and data by yiffyi
d03234d8a7495217b2e3fccba57e0a33779c804a
ea08ef071faebd2412afb4c9b7c6276974c8a92d
c4660c14445e965d4c92c365c41b98148fcaaa55
febd98c09fd93f4ecaf817ccebae23cc2c7b8d8f
5317bfccf4075c14ed128254de25344daefed9b4
1863941bce5870af51bad59cdd9cef7590358eb3
-/

namespace Outer186.Low
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols
noncomputable section

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
def bankR : {x : ℕ // x = mapFields 1 lanes (fun i _ => recipDigit 1 49152 i) 17 49152 0 0} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce

end
end Outer186.Low

/-
SPDX-License-Identifier: Apache-2.0
Paired evaluation of the jet recurrences. Adapted from yiffyi,
JetBase and SourceReaders, d03234d8a7495217b2e3fccba57e0a33779c804a
and GridRateCore, ea08ef071faebd2412afb4c9b7c6276974c8a92d.
Underlying packed arithmetic from yiffyi,
5317bfccf4075c14ed128254de25344daefed9b4.
-/

namespace Outer186.Low
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
noncomputable section

def unit (v : ℕ) : Eval := ⟨⟨v,totalDigits lanes v,N⟩,true⟩

def plusE (a b : Eval) : Eval :=
  ⟨added a.row b.row, a.ok && b.ok && decide (a.row.massBound+b.row.massBound < 1 <<< 480)⟩

def timesE (a b : Eval) : Eval :=
  ⟨leftRounded lanes precision N a.row b.row,
    a.ok && b.ok && decide (a.row.massBound*b.row.massBound < 1 <<< 480)⟩

def once (a : Eval) : Eval :=
  ⟨multiplied 1 a.row,a.ok && decide (1*a.row.massBound < 1 <<< 480)⟩

def invE (k : ℕ) := unit (scale/k)

def carry (m : ℕ) := unit (mapFields 1 lanes (fun i _ => carryDigit m i) 6 m 0 0)


def reciprocal (a b : ℕ) :=
  if 0<b ∧ b≤49152 then
    let v := lowField lanes b bankR.val
    unit (v-lowField lanes a v)
  else recipRow a b

private theorem bankR_get {i : ℕ} (hi : i<49152) :
    get lanes bankR.val i = scale/i := by
  rw [bankR.property,mapFields_eq (by decide : 0<49152) (by decide),get_pack hi]
  · rw [zero_add,recipDigit]
    by_cases h : i=0
    · subst i; simp
    · rw [ite_eq_left (by omega : 1 ≤ i ∧ i<49152)]
  · intro j _
    unfold recipDigit
    split
    · exact (Nat.div_le_self ..).trans_lt (by decide +kernel)
    · exact Nat.two_pow_pos _

private theorem low_get {i n : ℕ} (x : ℕ) :
    get lanes (lowField lanes n x) i = if i<n then get lanes x i else 0 := by
  split
  · exact get_lowField _ _ (by assumption)
  · next h =>
    have hu : lowField lanes n x < (2^lanes)^i := by
      rw [lowField_pack]
      exact (pack_lt _ (fun _ _ => get_lt ..)).trans_le (Nat.pow_le_pow_right (by positivity) (by omega))
    rw [get_eq_div_mod,Nat.div_eq_of_lt hu,Nat.zero_mod]

theorem unit_eq (v : ℕ) : unit v = constantRow v := by
  rw [unit,constantRow,digits_eq]

theorem plusE_eq (a b : Eval) : plusE a b = plus a b := by
  have h : (1 <<< 480:ℕ) = 2^lanes := by decide +kernel
  simp only [plusE,plus,h]

theorem timesE_eq (a b : Eval) : timesE a b = shortTimes a b := by
  have h : (1 <<< 480:ℕ) = 2^lanes := by decide +kernel
  simp only [timesE,shortTimes,times,h]

theorem once_eq (a : Eval) : once a = integer 1 a := by
  have h : (1 <<< 480:ℕ) = 2^lanes := by decide +kernel
  simp only [once,integer,h]

theorem invE_eq (k : ℕ) : invE k = invConst k := unit_eq _

theorem carry_eq (m : ℕ) : carry m = carryRow m := unit_eq _

theorem reciprocal_eq (a b : ℕ) : reciprocal a b = recipRow a b := by
  unfold reciprocal
  split
  · rename_i h
    let v := lowField lanes b bankR.val
    have ht : lowField lanes a v = pack (2^lanes) b (get lanes (lowField lanes a v)) := by
      rw [← lowField_pack,low_of_lt (x:=lowField lanes a v) (n:=b)]
      exact lt_of_le_of_lt Nat.and_le_left (by
        change v < (2^lanes)^b
        rw [show v = lowField lanes b bankR.val by rfl,lowField_pack]
        exact pack_lt _ (fun _ _ => get_lt ..))
    change unit (v-lowField lanes a v) = _
    rw [unit_eq,recipRow]
    apply congrArg constantRow
    rw [mapFields_eq h.1 (h.2.trans (by decide)),ht]
    have hv : v = pack (2^lanes) b (get lanes bankR.val) := lowField_pack ..
    have hl (i : ℕ) (hi : i<b) :
        get lanes (lowField lanes a v) i = if i<a then get lanes bankR.val i else 0 := by
      rw [low_get,show v = lowField lanes b bankR.val by rfl,get_lowField _ _ hi]
    have hs (i : ℕ) (hi : i<b) : get lanes (lowField lanes a v) i ≤ get lanes bankR.val i := by
      rw [hl i hi]; split <;> omega
    conv_lhs => arg 1; rw [hv]
    rw [pack_subtract _ _ _ _ hs,pack,pack]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [hl _ hi',bankR_get (hi'.trans_le h.2),zero_add,recipDigit]
    by_cases ha : i<a
    · rw [ite_eq_left ha,Nat.sub_self,ite_eq_right (by omega : ¬(a ≤ i ∧ i<b))]
    · rw [ite_eq_right ha,Nat.sub_zero,ite_eq_left (by omega : a ≤ i ∧ i<b)]
  · rfl

structure State where
  power : Eval
  left : Eval
  right : Eval

def state (q : Eval) (j : ℕ) : State :=
  ⟨orderPower q j,onlySum q 0 j,onlySum q 1 j⟩

def base : State := ⟨invE 1,unit 0,unit 0⟩

def next (q : Eval) (j : ℕ) (s : State) : State :=
  ⟨timesE s.power (timesE (invE (j+1)) q),
   plusE s.left (once (timesE s.power (carry (j+1)))),
   plusE s.right (once (timesE s.power (carry (j+2))))⟩

def steps (q : Eval) (j : ℕ) (s : State) : ℕ → State
  | 0 => s
  | k+1 => next q (j+k) (steps q j s k)

theorem base_eq (q : Eval) : base = state q 0 := by
  rw [base,invE_eq,unit_eq]
  rfl

theorem next_eq (q : Eval) (j : ℕ) :
    next q j (state q j) = state q (j+1) := by
  simp only [state,next,invE_eq,carry_eq,timesE_eq,once_eq,plusE_eq,orderPower,onlySum,termsAt]
  rfl

theorem steps_eq (q : Eval) (j k : ℕ) : steps q j (state q j) k = state q (j+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [steps,ih,next_eq,Nat.add_assoc]

def doubles (r : Eval) : ℕ → Eval × Eval
  | 0 => (r,invE 1)
  | t+1 =>
    let p := doubles r t
    (timesE p.1 p.1,timesE p.2 (plusE (invE 1) p.1))

def tail (q : Eval) (k t : ℕ) :=
  (doubles (timesE (timesE (invE (k+1)) q) (unit (scale+(scale <<< lanes)))) t).2

theorem doubles_eq (r : Eval) (t : ℕ) : doubles r t = doubled r t := by
  induction t with
  | zero => rw [doubles,doubled,invE_eq]; rfl
  | succ t ih =>
    simp only [doubles,doubled,ih,invE_eq,plusE_eq,timesE_eq,shortTimes_eq,identity]

theorem tail_eq (q : Eval) (k t : ℕ) :
    tail q k t = (doubled (times (scaledPower q k) linear) t).2 := by
  simp only [tail,doubles_eq,invE_eq,unit_eq,timesE_eq,shortTimes_eq,scaledPower,linear]

def tilt (a z : ℕ) :=
  let n := tiltSize a
  let p := stripeRun n z (rhoRow a n) 17
  unit (append lanes n p (DickmanNat.rep lanes (N-n)))

def finish (a b k : ℕ) (y t : Eval) (s : State) (e : Fin 2) :=
  let sum := if e=0 then s.left else s.right
  let term := timesE s.power (carry (k+e.val+1))
  let f := plusE sum (timesE term t)
  let m := if e=0 then invE 1 else reciprocal a b
  timesE (timesE y m) f

theorem finish_eq (a b cap z : ℕ) (e : Fin 2) :
    finish a b (exactOrder a) (tilt a z)
      (tail (reciprocal a cap) (exactOrder a) (tailDepth a))
      (state (reciprocal a cap) (exactOrder a)) e = DualInput.data a b cap z e := by
  have he (q : Eval) (k : ℕ) :
      (if e=0 then onlySum q 0 k else onlySum q 1 k) = onlySum q e k := by
    fin_cases e <;> rfl
  simp only [finish,state,he,tail_eq,tilt,unit_eq,carry_eq,reciprocal_eq,invE_eq,
    plusE_eq,timesE_eq,DualInput.data,markFactor,identity,sharedBackground,termsAt]

def valid (a : Eval) :=
  a.ok && decide (a.row.massBound+a.row.loss ≤ 1 <<< 479) &&
    DickmanNat.comparePrefix 479 N N 1 0 (DickmanNat.rep lanes N * (2*scale), padded a)

theorem valid_eq (a : Eval) : valid a = check a := by
  have h : (1 <<< 479:ℕ) = 2^479 := by decide +kernel
  simp only [valid,check,h]

def result (a : ℕ) (l r : Eval) : ℕ :=
  let p := raw 0 l
  if valid l && valid r && decide (p < 1 <<< (lanes*N)) then
    append lanes N p (raw a r) + 1
  else 0

theorem result_eq (a b cap z : ℕ) :
    result a (DualInput.data a b cap z 0) (DualInput.data a b cap z 1) =
      DualInput.pair a b cap z := by
  simp only [result,DualInput.pair,valid_eq]

end
end Outer186.Low

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors. PrimeGaps186
61340d0b74163003b32756bb16e91d9209a5e330
Physical186 proofs and data by yiffyi
d03234d8a7495217b2e3fccba57e0a33779c804a
ea08ef071faebd2412afb4c9b7c6276974c8a92d
c4660c14445e965d4c92c365c41b98148fcaaa55
febd98c09fd93f4ecaf817ccebae23cc2c7b8d8f
5317bfccf4075c14ed128254de25344daefed9b4
1863941bce5870af51bad59cdd9cef7590358eb3
-/

namespace Outer186.High
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open Outer186.Low
noncomputable section

def multiple (c : ℕ) (a : Eval) : Eval :=
  ⟨multiplied c a.row, a.ok && decide (c*a.row.massBound < 1 <<< 480)⟩

theorem multiple_eq (c : ℕ) (a : Eval) : multiple c a = integer c a := by
  have h : (1 <<< 480 : ℕ) = 2^lanes := by decide +kernel
  simp only [multiple,integer,h]

def series (q : Eval) (k : ℕ) : ℕ → Eval × Eval
  | 0 => (invE 1,unit 0)
  | n+1 =>
    let p := series q k n
    (timesE p.1 (timesE (invE (n+1)) q),
      plusE p.2 (multiple (n.choose k) (timesE p.1 (carry (n+1)))))

theorem series_eq (q : Eval) (k n : ℕ) : series q k n = partialSum q 0 k n := by
  induction n with
  | zero => rw [series,invE_eq,unit_eq]; rfl
  | succ n ih =>
    simp only [series,partialSum,ih,invE_eq,plusE_eq,multiple_eq,timesE_eq,
      shortTimes_eq,carry_eq,layerStep,scaledPower]
    rfl

def eval (a : ℕ) (r q : Eval) (k : ℕ) :=
  timesE r (series q k a).2

theorem eval_eq (b : Fin 6) (k : ℕ) :
    eval (highCount b) (unit (rhoRow (splitIndex b) N))
      (reciprocal (splitIndex b) (hardCap b)) k = highEval b k := by
  simp only [eval,series_eq,unit_eq,reciprocal_eq,timesE_eq,shortTimes_eq,highEval]

def use (b : Fin 6) (v0 v1 v2 v3 : ℕ) : Family :=
  ⟨3,splitIndex b,fun k => if k=0 then v0 else if k=1 then v1 else if k=2 then v2
    else if k=3 then v3 else highInput b k⟩

theorem use_eq (b : Fin 6) :
    use b (highInput b 0) (highInput b 1) (highInput b 2) (highInput b 3) = highFamily b := by
  unfold use highFamily
  congr 1
  funext k
  split_ifs <;> simp_all

end
end Outer186.High

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors. PrimeGaps186
61340d0b74163003b32756bb16e91d9209a5e330
Physical186 proofs and data by yiffyi
d03234d8a7495217b2e3fccba57e0a33779c804a
ea08ef071faebd2412afb4c9b7c6276974c8a92d
c4660c14445e965d4c92c365c41b98148fcaaa55
febd98c09fd93f4ecaf817ccebae23cc2c7b8d8f
5317bfccf4075c14ed128254de25344daefed9b4
1863941bce5870af51bad59cdd9cef7590358eb3
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols
noncomputable section

def quickCenter (bits off n j : ℕ) :=
  let m : ℤ := (↑(1 <<< 1408 : ℕ))
  let adj := ((rootOffset:ℤ)+1)*m-↑(1 <<< 800 : ℕ)
  let src := ((DickmanNat.rep rootWidth n:ℤ)*adj+
    rootIntRow j off n*(2:ℤ)^bits*(m/rootDen)).toNat
  resize rootWidth lanes (n.log2+1) n
    (floorPacked rootDrop src (highMask rootWidth rootDrop n))

theorem quickCenter_eq (bits off n j : ℕ) :
    quickCenter bits off n j = centerRow bits off n j := by
  have hm : (↑(1 <<< 1408 : ℕ) : ℤ) = rootScale := by decide +kernel
  have hs : (↑(1 <<< 800 : ℕ) : ℤ) = rootSlack := by decide +kernel
  simp only [quickCenter,hm,hs,centerRow,rootVector,rootAdjust,rootRecip]

def binCost (off n j : ℕ) : SignedWeight :=
  let a := quickCenter 144 off n j
  let m := DickmanNat.rep lanes n * rootOffset
  let p := clipDiff 479 n a m
  let q := clipDiff 479 n m a
  ⟨p,q,totalDigits lanes p,totalDigits lanes q,2^219⟩

theorem binCost_eq (off n j : ℕ) :
    binCost off n j = fastRootDigits 144 off n (2^219) j := by
  simp only [binCost,fastRootDigits,quickCenter_eq,digits_eq]

def via {α : Type} (f : ℕ → α) (m : ℕ)
    (v : {vs : List α // vs = (List.range m).map f}) (j : ℕ) :=
  v.val.getD j (f j)

theorem via_eq {α : Type} {f : ℕ → α} {m : ℕ}
    (v : {vs : List α // vs = (List.range m).map f}) : via f m v = f := by
  funext j
  rw [via,v.property,List.getD,List.getElem?_map]
  by_cases h : j < m
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp
  · rw [List.getElem?_eq_none (by simpa using le_of_not_gt h)]
    rfl

def binary (b : Fin 6) (l r : ℕ) (w : ℕ → SignedWeight) : OnePack := fun y first n =>
  if first ≤ l ∧ first+n=r then padWeight 0 lanes (w (y/4)) else binaryRoot b y first n

theorem binary_eq {b : Fin 6} {l r : ℕ} (hl : l=rankMaskFirst b 40)
    (hr : r=rankMaskEnd b) :
    binary b l r (binCost l (r-l)) = binaryRoot b := by
  funext y first n
  rw [binary]
  split
  · rename_i h
    rw [binaryRoot,← hl,← hr,h.2,max_eq_right h.1,min_self,Nat.sub_self,binCost_eq]
  · rfl

def lowPrice (b : Fin 6) (q l r factor : ℕ) : OnePack := fun y first n =>
  if first≤l ∧ first+n=r then
    roundedWeight lanes (r-l) 208
      (batchWeight (r-l) (centerRow 128 l (r-l) (y/4)) factor)
  else lowRoot b q y first n

theorem lowPrice_eq {b : Fin 6} {q l r x : ℕ} (hl : l=firstRadial b q 40)
    (hr : r=endRadial b q) (hle : l≤r) (hrn : r≤N) (hc : radialCheck b q 40=true)
    (hx : x = shortFactor b q l (r-l)) : lowPrice b q l r x = batchLow b q := by
  funext y first n
  simp only [lowPrice,batchLow,hx,← hl,← hr,hle,hrn,hc,and_true]

end
end Outer186

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors. PrimeGaps186
61340d0b74163003b32756bb16e91d9209a5e330
Physical186 proofs and data by yiffyi
d03234d8a7495217b2e3fccba57e0a33779c804a
ea08ef071faebd2412afb4c9b7c6276974c8a92d
c4660c14445e965d4c92c365c41b98148fcaaa55
febd98c09fd93f4ecaf817ccebae23cc2c7b8d8f
5317bfccf4075c14ed128254de25344daefed9b4
1863941bce5870af51bad59cdd9cef7590358eb3
-/

namespace Outer186.Bin0
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart0 : {v : List SignedWeight // v = (List.range' 0 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart3 : {v : List SignedWeight // v = (List.range' 3 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart6 : {v : List SignedWeight // v = (List.range' 6 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart9 : {v : List SignedWeight // v = (List.range' 9 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart12 : {v : List SignedWeight // v = (List.range' 12 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart15 : {v : List SignedWeight // v = (List.range' 15 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart18 : {v : List SignedWeight // v = (List.range' 18 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart21 : {v : List SignedWeight // v = (List.range' 21 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart24 : {v : List SignedWeight // v = (List.range' 24 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart27 : {v : List SignedWeight // v = (List.range' 27 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart30 : {v : List SignedWeight // v = (List.range' 30 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart33 : {v : List SignedWeight // v = (List.range' 33 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart36 : {v : List SignedWeight // v = (List.range' 36 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart39 : {v : List SignedWeight // v = (List.range' 39 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart42 : {v : List SignedWeight // v = (List.range' 42 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart45 : {v : List SignedWeight // v = (List.range' 45 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart48 : {v : List SignedWeight // v = (List.range' 48 3).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart51 : {v : List SignedWeight // v = (List.range' 51 2).map (binCost 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCost : {v : List SignedWeight // v = (List.range 53).map (binCost 89197 6442)} :=
  ⟨allCostPart0.val ++ allCostPart3.val ++ allCostPart6.val ++ allCostPart9.val ++ allCostPart12.val ++ allCostPart15.val ++ allCostPart18.val ++ allCostPart21.val ++ allCostPart24.val ++ allCostPart27.val ++ allCostPart30.val ++ allCostPart33.val ++ allCostPart36.val ++ allCostPart39.val ++ allCostPart42.val ++ allCostPart45.val ++ allCostPart48.val ++ allCostPart51.val, by
    rw [allCostPart0.property,
    allCostPart3.property,
    allCostPart6.property,
    allCostPart9.property,
    allCostPart12.property,
    allCostPart15.property,
    allCostPart18.property,
    allCostPart21.property,
    allCostPart24.property,
    allCostPart27.property,
    allCostPart30.property,
    allCostPart33.property,
    allCostPart36.property,
    allCostPart39.property,
    allCostPart42.property,
    allCostPart45.property,
    allCostPart48.property,
    allCostPart51.property,
    List.range_eq_range',
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append]
    rfl⟩

def pack := binary 0 89197 95639 (via (binCost 89197 6442) 53 allCost)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem packEq : pack = binaryRoot 0 := by
  rw [pack,via_eq]
  exact binary_eq (by decide +kernel) (by decide +kernel)

end
end Outer186.Bin0

namespace Outer186.Bin1
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart0 : {v : List SignedWeight // v = (List.range' 0 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart3 : {v : List SignedWeight // v = (List.range' 3 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart6 : {v : List SignedWeight // v = (List.range' 6 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart9 : {v : List SignedWeight // v = (List.range' 9 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart12 : {v : List SignedWeight // v = (List.range' 12 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart15 : {v : List SignedWeight // v = (List.range' 15 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart18 : {v : List SignedWeight // v = (List.range' 18 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart21 : {v : List SignedWeight // v = (List.range' 21 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart24 : {v : List SignedWeight // v = (List.range' 24 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart27 : {v : List SignedWeight // v = (List.range' 27 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart30 : {v : List SignedWeight // v = (List.range' 30 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart33 : {v : List SignedWeight // v = (List.range' 33 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart36 : {v : List SignedWeight // v = (List.range' 36 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart39 : {v : List SignedWeight // v = (List.range' 39 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart42 : {v : List SignedWeight // v = (List.range' 42 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart45 : {v : List SignedWeight // v = (List.range' 45 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart48 : {v : List SignedWeight // v = (List.range' 48 3).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCostPart51 : {v : List SignedWeight // v = (List.range' 51 2).map (binCost 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def allCost : {v : List SignedWeight // v = (List.range 53).map (binCost 95599 2665)} :=
  ⟨allCostPart0.val ++ allCostPart3.val ++ allCostPart6.val ++ allCostPart9.val ++ allCostPart12.val ++ allCostPart15.val ++ allCostPart18.val ++ allCostPart21.val ++ allCostPart24.val ++ allCostPart27.val ++ allCostPart30.val ++ allCostPart33.val ++ allCostPart36.val ++ allCostPart39.val ++ allCostPart42.val ++ allCostPart45.val ++ allCostPart48.val ++ allCostPart51.val, by
    rw [allCostPart0.property,
    allCostPart3.property,
    allCostPart6.property,
    allCostPart9.property,
    allCostPart12.property,
    allCostPart15.property,
    allCostPart18.property,
    allCostPart21.property,
    allCostPart24.property,
    allCostPart27.property,
    allCostPart30.property,
    allCostPart33.property,
    allCostPart36.property,
    allCostPart39.property,
    allCostPart42.property,
    allCostPart45.property,
    allCostPart48.property,
    allCostPart51.property,
    List.range_eq_range',
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append]
    rfl⟩

def pack := binary 1 95599 98264 (via (binCost 95599 2665) 53 allCost)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem packEq : pack = binaryRoot 1 := by
  rw [pack,via_eq]
  exact binary_eq (by decide +kernel) (by decide +kernel)

end
end Outer186.Bin1

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols
noncomputable section

def keptPrice (b : Fin 6) (q l r factor : ℕ) (w : ℕ → ℕ) : OnePack := fun y first n =>
  if first≤l ∧ first+n=r then
    roundedWeight lanes (r-l) 208
      (batchWeight (r-l) (w (y/4)) factor)
  else lowRoot b q y first n

theorem kept_eq (b : Fin 6) (q l r factor : ℕ) (w : ℕ → ℕ)
    (hw : w = centerRow 128 l (r-l)) : keptPrice b q l r factor w = lowPrice b q l r factor := by
  rw [hw]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part0 : {v : List ℕ // v = (List.range' 0 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part3 : {v : List ℕ // v = (List.range' 3 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part6 : {v : List ℕ // v = (List.range' 6 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part9 : {v : List ℕ // v = (List.range' 9 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part12 : {v : List ℕ // v = (List.range' 12 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part15 : {v : List ℕ // v = (List.range' 15 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part18 : {v : List ℕ // v = (List.range' 18 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part21 : {v : List ℕ // v = (List.range' 21 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part24 : {v : List ℕ // v = (List.range' 24 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part27 : {v : List ℕ // v = (List.range' 27 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part30 : {v : List ℕ // v = (List.range' 30 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part33 : {v : List ℕ // v = (List.range' 33 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part36 : {v : List ℕ // v = (List.range' 36 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part39 : {v : List ℕ // v = (List.range' 39 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part42 : {v : List ℕ // v = (List.range' 42 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part45 : {v : List ℕ // v = (List.range' 45 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part48 : {v : List ℕ // v = (List.range' 48 3).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0Part51 : {v : List ℕ // v = (List.range' 51 2).map (quickCenter 128 89197 6442)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool0 : {v : List ℕ // v = (List.range 53).map (quickCenter 128 89197 6442)} :=
  ⟨pool0Part0.val ++ pool0Part3.val ++ pool0Part6.val ++ pool0Part9.val ++ pool0Part12.val ++ pool0Part15.val ++ pool0Part18.val ++ pool0Part21.val ++ pool0Part24.val ++ pool0Part27.val ++ pool0Part30.val ++ pool0Part33.val ++ pool0Part36.val ++ pool0Part39.val ++ pool0Part42.val ++ pool0Part45.val ++ pool0Part48.val ++ pool0Part51.val, by
    rw [pool0Part0.property,
    pool0Part3.property,
    pool0Part6.property,
    pool0Part9.property,
    pool0Part12.property,
    pool0Part15.property,
    pool0Part18.property,
    pool0Part21.property,
    pool0Part24.property,
    pool0Part27.property,
    pool0Part30.property,
    pool0Part33.property,
    pool0Part36.property,
    pool0Part39.property,
    pool0Part42.property,
    pool0Part45.property,
    pool0Part48.property,
    pool0Part51.property,
    List.range_eq_range',
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append]
    rfl⟩

def central0 := via (quickCenter 128 89197 6442) 53 pool0

theorem central0_eq : central0 = centerRow 128 89197 6442 := by
  rw [central0,via_eq]
  exact funext (quickCenter_eq 128 89197 6442)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part0 : {v : List ℕ // v = (List.range' 0 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part3 : {v : List ℕ // v = (List.range' 3 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part6 : {v : List ℕ // v = (List.range' 6 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part9 : {v : List ℕ // v = (List.range' 9 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part12 : {v : List ℕ // v = (List.range' 12 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part15 : {v : List ℕ // v = (List.range' 15 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part18 : {v : List ℕ // v = (List.range' 18 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part21 : {v : List ℕ // v = (List.range' 21 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part24 : {v : List ℕ // v = (List.range' 24 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part27 : {v : List ℕ // v = (List.range' 27 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part30 : {v : List ℕ // v = (List.range' 30 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part33 : {v : List ℕ // v = (List.range' 33 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part36 : {v : List ℕ // v = (List.range' 36 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part39 : {v : List ℕ // v = (List.range' 39 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part42 : {v : List ℕ // v = (List.range' 42 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part45 : {v : List ℕ // v = (List.range' 45 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part48 : {v : List ℕ // v = (List.range' 48 3).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1Part51 : {v : List ℕ // v = (List.range' 51 2).map (quickCenter 128 95599 2665)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pool1 : {v : List ℕ // v = (List.range 53).map (quickCenter 128 95599 2665)} :=
  ⟨pool1Part0.val ++ pool1Part3.val ++ pool1Part6.val ++ pool1Part9.val ++ pool1Part12.val ++ pool1Part15.val ++ pool1Part18.val ++ pool1Part21.val ++ pool1Part24.val ++ pool1Part27.val ++ pool1Part30.val ++ pool1Part33.val ++ pool1Part36.val ++ pool1Part39.val ++ pool1Part42.val ++ pool1Part45.val ++ pool1Part48.val ++ pool1Part51.val, by
    rw [pool1Part0.property,
    pool1Part3.property,
    pool1Part6.property,
    pool1Part9.property,
    pool1Part12.property,
    pool1Part15.property,
    pool1Part18.property,
    pool1Part21.property,
    pool1Part24.property,
    pool1Part27.property,
    pool1Part30.property,
    pool1Part33.property,
    pool1Part36.property,
    pool1Part39.property,
    pool1Part42.property,
    pool1Part45.property,
    pool1Part48.property,
    pool1Part51.property,
    List.range_eq_range',
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append,
    ← List.map_append]
    rfl⟩

def central1 := via (quickCenter 128 95599 2665) 53 pool1

theorem central1_eq : central1 = centerRow 128 95599 2665 := by
  rw [central1,via_eq]
  exact funext (quickCenter_eq 128 95599 2665)

end
end Outer186
