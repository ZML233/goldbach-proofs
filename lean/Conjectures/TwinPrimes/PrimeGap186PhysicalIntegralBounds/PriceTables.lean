import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Edges
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Angular1Proof
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Angular2Proof
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Angular3
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Weights
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.JetData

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

def table : FaceTable := signs [
  ⟨(1,0,0),prod1_0_0⟩,
  ⟨(1,0,1),prod1_0_1⟩,
  ⟨(1,0,2),prod1_0_2⟩,
  ⟨(1,0,3),prod1_0_3⟩,
  ⟨(1,0,4),prod1_0_4⟩,
  ⟨(1,0,5),prod1_0_5⟩,
  ⟨(1,0,6),prod1_0_6⟩,
  ⟨(1,0,7),prod1_0_7⟩,
  ⟨(1,0,8),prod1_0_8⟩,
  ⟨(1,0,9),prod1_0_9⟩,
  ⟨(1,0,10),prod1_0_10⟩,
  ⟨(1,1,1),prod1_1_1⟩,
  ⟨(1,1,2),prod1_1_2⟩,
  ⟨(1,1,3),prod1_1_3⟩,
  ⟨(1,1,4),prod1_1_4⟩,
  ⟨(1,1,5),prod1_1_5⟩,
  ⟨(1,1,6),prod1_1_6⟩,
  ⟨(1,1,7),prod1_1_7⟩,
  ⟨(1,1,8),prod1_1_8⟩,
  ⟨(1,1,9),prod1_1_9⟩,
  ⟨(1,1,10),prod1_1_10⟩,
  ⟨(1,2,2),prod1_2_2⟩,
  ⟨(1,2,3),prod1_2_3⟩,
  ⟨(1,2,4),prod1_2_4⟩,
  ⟨(1,2,5),prod1_2_5⟩,
  ⟨(1,2,6),prod1_2_6⟩,
  ⟨(1,2,7),prod1_2_7⟩,
  ⟨(1,2,8),prod1_2_8⟩,
  ⟨(1,2,9),prod1_2_9⟩,
  ⟨(1,2,10),prod1_2_10⟩,
  ⟨(1,3,3),prod1_3_3⟩,
  ⟨(1,3,4),prod1_3_4⟩,
  ⟨(1,3,5),prod1_3_5⟩,
  ⟨(1,3,6),prod1_3_6⟩,
  ⟨(1,3,7),prod1_3_7⟩,
  ⟨(1,3,8),prod1_3_8⟩,
  ⟨(1,3,9),prod1_3_9⟩,
  ⟨(1,3,10),prod1_3_10⟩,
  ⟨(1,4,4),prod1_4_4⟩,
  ⟨(1,4,5),prod1_4_5⟩,
  ⟨(1,4,6),prod1_4_6⟩,
  ⟨(1,4,7),prod1_4_7⟩,
  ⟨(1,4,8),prod1_4_8⟩,
  ⟨(1,4,9),prod1_4_9⟩,
  ⟨(1,4,10),prod1_4_10⟩,
  ⟨(1,5,5),prod1_5_5⟩,
  ⟨(1,5,6),prod1_5_6⟩,
  ⟨(1,5,7),prod1_5_7⟩,
  ⟨(1,5,8),prod1_5_8⟩,
  ⟨(1,5,9),prod1_5_9⟩,
  ⟨(1,5,10),prod1_5_10⟩,
  ⟨(1,6,6),prod1_6_6⟩,
  ⟨(1,6,7),prod1_6_7⟩,
  ⟨(1,6,8),prod1_6_8⟩,
  ⟨(1,6,9),prod1_6_9⟩,
  ⟨(1,6,10),prod1_6_10⟩,
  ⟨(1,7,7),prod1_7_7⟩,
  ⟨(1,7,8),prod1_7_8⟩,
  ⟨(1,7,9),prod1_7_9⟩,
  ⟨(1,7,10),prod1_7_10⟩,
  ⟨(1,8,8),prod1_8_8⟩,
  ⟨(1,8,9),prod1_8_9⟩,
  ⟨(1,8,10),prod1_8_10⟩,
  ⟨(1,9,9),prod1_9_9⟩,
  ⟨(1,9,10),prod1_9_10⟩,
  ⟨(1,10,10),prod1_10_10⟩,
  ⟨(2,0,0),prod2_0_0⟩,
  ⟨(2,0,1),prod2_0_1⟩,
  ⟨(2,0,2),prod2_0_2⟩,
  ⟨(2,0,3),prod2_0_3⟩,
  ⟨(2,0,4),prod2_0_4⟩,
  ⟨(2,0,5),prod2_0_5⟩,
  ⟨(2,0,6),prod2_0_6⟩,
  ⟨(2,0,7),prod2_0_7⟩,
  ⟨(2,0,8),prod2_0_8⟩,
  ⟨(2,0,9),prod2_0_9⟩,
  ⟨(2,0,10),prod2_0_10⟩,
  ⟨(2,1,1),prod2_1_1⟩,
  ⟨(2,1,2),prod2_1_2⟩,
  ⟨(2,1,3),prod2_1_3⟩,
  ⟨(2,1,4),prod2_1_4⟩,
  ⟨(2,1,5),prod2_1_5⟩,
  ⟨(2,1,6),prod2_1_6⟩,
  ⟨(2,1,7),prod2_1_7⟩,
  ⟨(2,1,8),prod2_1_8⟩,
  ⟨(2,1,9),prod2_1_9⟩,
  ⟨(2,1,10),prod2_1_10⟩,
  ⟨(2,2,2),prod2_2_2⟩,
  ⟨(2,2,3),prod2_2_3⟩,
  ⟨(2,2,4),prod2_2_4⟩,
  ⟨(2,2,5),prod2_2_5⟩,
  ⟨(2,2,6),prod2_2_6⟩,
  ⟨(2,2,7),prod2_2_7⟩,
  ⟨(2,2,8),prod2_2_8⟩,
  ⟨(2,2,9),prod2_2_9⟩,
  ⟨(2,2,10),prod2_2_10⟩,
  ⟨(2,3,3),prod2_3_3⟩,
  ⟨(2,3,4),prod2_3_4⟩,
  ⟨(2,3,5),prod2_3_5⟩,
  ⟨(2,3,6),prod2_3_6⟩,
  ⟨(2,3,7),prod2_3_7⟩,
  ⟨(2,3,8),prod2_3_8⟩,
  ⟨(2,3,9),prod2_3_9⟩,
  ⟨(2,3,10),prod2_3_10⟩,
  ⟨(2,4,4),prod2_4_4⟩,
  ⟨(2,4,5),prod2_4_5⟩,
  ⟨(2,4,6),prod2_4_6⟩,
  ⟨(2,4,7),prod2_4_7⟩,
  ⟨(2,4,8),prod2_4_8⟩,
  ⟨(2,4,9),prod2_4_9⟩,
  ⟨(2,4,10),prod2_4_10⟩,
  ⟨(2,5,5),prod2_5_5⟩,
  ⟨(2,5,6),prod2_5_6⟩,
  ⟨(2,5,7),prod2_5_7⟩,
  ⟨(2,5,8),prod2_5_8⟩,
  ⟨(2,5,9),prod2_5_9⟩,
  ⟨(2,5,10),prod2_5_10⟩,
  ⟨(2,6,6),prod2_6_6⟩,
  ⟨(2,6,7),prod2_6_7⟩,
  ⟨(2,6,8),prod2_6_8⟩,
  ⟨(2,6,9),prod2_6_9⟩,
  ⟨(2,6,10),prod2_6_10⟩,
  ⟨(2,7,7),prod2_7_7⟩,
  ⟨(2,7,8),prod2_7_8⟩,
  ⟨(2,7,9),prod2_7_9⟩,
  ⟨(2,7,10),prod2_7_10⟩,
  ⟨(2,8,8),prod2_8_8⟩,
  ⟨(2,8,9),prod2_8_9⟩,
  ⟨(2,8,10),prod2_8_10⟩,
  ⟨(2,9,9),prod2_9_9⟩,
  ⟨(2,9,10),prod2_9_10⟩,
  ⟨(2,10,10),prod2_10_10⟩]

theorem table_eq (s : Fin 3) (u v : Basis) :
    table s u v = fullSigns s u v := signs_eq _ s u v

end
end Outer186

/-
SPDX-License-Identifier: Apache-2.0
Adapted the angular and radial identifications of yiffyi in SourceReaders
and JetRowsCore, d03234d8a7495217b2e3fccba57e0a33779c804a.
Rate interface from GridRateCore, ea08ef071faebd2412afb4c9b7c6276974c8a92d.
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat Coarse SourceCertificate
open SourceCertificate.Jets SourceCertificate.Symbols
noncomputable section

structure Rounding (c d u prec : ℕ) : Prop where
  lo : 99≤u
  hi : u≤197
  cap : c≤164
  shift : d≤prec
  scale : c+u=108+(prec-d)

theorem rounding_ok {c d u prec : ℕ}
    (h : 99≤u ∧ u≤197 ∧ c≤164 ∧ d≤prec ∧ c+u=108+(prec-d)) :
    Rounding c d u prec := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

set_option maxHeartbeats 800000 in
theorem jet_rate {skip : ℕ → ℕ} {m c d u : ℕ} {f : Family} (hf : f.Bounded) {W : ℕ → ℝ} {x : ℕ}
    (hx : RadialTable W x) {corr : ℕ → ℕ}
    (he : ∀ k≤f.channels,corr k = priceCorr (pairCorr x (f.raw k)))
    (b : Fin 6) (hr : Rounding c d u 448) :
    (costs m c u skip (linesOf table b u) (fixed Wide d u (fun i => corr (f.channels-i)))).Sound m 164
      (fun y r => 10^10*price (combined (erasedV (jetDensity f W)) b) y r) := by
  have hl := hr.shift
  have hy (j : ℕ) : ∀ i<N, get lanes (f.raw (f.channels-j)) i ≤ 2^225 :=
    (hf _ (Nat.sub_le ..)).1
  apply costs_sound table_eq (by decide) (by unfold Wide; omega) hr.hi hr.lo hr.scale hr.cap
  · intro y i hi
    rw [he _ (Nat.sub_le ..)]
    exact (priced_lt hx.cap (hy _) hi).trans (by decide +kernel)
  · intro y i hi
    rw [he _ (Nat.sub_le ..),Nat.add_sub_of_le hl,priced_real hx (hy _) hi]
    exact AngleSum.keys_angle b (jetDensity f W) y i

set_option maxHeartbeats 800000 in
theorem palm_rate {skip : ℕ → ℕ} {m c d u : ℕ} {p : RankData} {b : Fin 6} {q : ℕ}
    (ctx : PalmSetup p b q) (hl : rankMaskFirst b 40≤rankMaskEnd b)
    {corr : ℕ → ℕ} (he : ∀ k≤3,corr k = palmCorr p b k) (hr : Rounding c d u 192) :
    (costs m c u skip (linesOf table b u) (fixed lanes d u (fun i => corr (3-i)))).Sound m 164
      (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask b q 40)) b) y r) := by
  have hd := hr.shift
  have hbound (k i : ℕ) (hi : i<N) :
      priceNum i * get lanes (p.erasedPacked k (rankMaskFirst b 40) (rankMaskEnd b)) i < 2^(lanes-1) :=
    (Nat.mul_le_mul (priceNum_le _) (erasedPacked_bound ctx.hr ctx.ho _ hl ctx.hn hi)).trans_lt
      (by decide +kernel)
  have hprod (k i : ℕ) (hi : i<N) :
      get lanes (palmCorr p b k) i =
        priceNum i * get lanes (p.erasedPacked k (rankMaskFirst b 40) (rankMaskEnd b)) i :=
    pricedFields_get hi (fun j hj => (hbound k j hj).trans (by decide +kernel))
  apply costs_sound table_eq (by decide) (by unfold lanes; omega) hr.hi hr.lo hr.scale hr.cap
  · intro y i hi
    rw [he _ (Nat.sub_le ..),hprod _ _ hi]
    exact hbound _ i hi
  · intro y i hi
    have hRaw : (RankData.rawScale:ℝ) = 2^192 := by
      exact_mod_cast (show RankData.rawScale=2^192 by decide)
    rw [he _ (Nat.sub_le ..),Nat.add_sub_of_le hd,hprod _ _ hi,
      Nat.cast_mul,priceNum_eq,mul_div_assoc,← hRaw,
      p.erasedPacked_get ctx.hr ctx.ho _ hl ctx.hn hi,window_eq ctx.hq ctx.nonlow]
    exact AngleSum.keys_angle b (fun k r => p.erasedDensity (palmWindow b) (3-k) r) y i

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

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols
noncomputable section

def shortPrice (l n : ℕ) (u : Pair) :=
  windowRawFace table l n (stride u*2^194) (stride u) 2 u.1 u.2

theorem shortPrice_eq {l n : ℕ} (h : l+n≤N) (u : Pair) :
    shortPrice l n u = rawFaceWeight l n (stride u*2^194) (stride u) 2 u.1 u.2 := by
  rw [shortPrice,windowRawFace_eq table_eq h,batchRawFaceWeight_eq 2 _ _ h]

def charged (n x : ℕ) (z : SignedWeight) : SignedWeight :=
  let p := Batch.fast lanes 16 n z.positiveReversed x
  let q := Batch.fast lanes 16 n z.negativeReversed x
  ⟨p,q,digitSum lanes p,digitSum lanes q,z.errorWeight*2^245⟩

variable {b : Fin 6} {q l r n x : ℕ}

theorem charged_eq (hn : l+n≤N) (hc : radialCheck b q 39=true)
    (hx : x=lowFactor b q 39 l n) (u : Pair) :
    roundedWeight lanes n 224 (charged n x (shortPrice l n u)) = lowFaceInside b q l n u := by
  have hz := rawFaceWeight_room (cap:=stride u*2^194) 2 u.1 u.2 hn
    ((stride_le u).trans (by decide : 2 ≤ 2^10))
  have hf (i : ℕ) (hi : i<n) : get lanes x i < 2^251 := by
    rw [hx,lowFactor_get b q _ hn hi]
    exact (lowDigit_bound hc _).trans (by decide +kernel)
  have hp := Batch.fast_mixed (k:=16) (by decide) (by decide) (by decide : 208≤251)
    (by decide) (fun i hi => (hz i hi).1) hf
  have hm := Batch.fast_mixed (k:=16) (by decide) (by decide) (by decide : 208≤251)
    (by decide) (fun i hi => (hz i hi).2) hf
  unfold charged
  rw [shortPrice_eq hn,hp,hm,hx]
  rfl

def lowInvoice (b : Fin 6) (q l r x : ℕ) : OnePack := fun y first len =>
  if first≤l ∧ first+len=r then
    combineWeight (fun u => padWeight 0 lanes
      (roundedWeight lanes (r-l) 224 (charged (r-l) x (shortPrice l (r-l) u)))) (pairs (y/4))
  else lowFace b q y first len

theorem lowInvoice_eq (hl : l=firstRadial b q 39) (hr : r=endRadial b q)
    (hle : l≤r) (hrn : r≤N) (hc : radialCheck b q 39=true)
    (hx : x=lowFactor b q 39 l (r-l)) : lowInvoice b q l r x = lowFace b q := by
  funext y first len
  rw [lowInvoice]
  split
  · rename_i h
    rw [lowFace]
    apply congrArg (fun f => combineWeight f (pairs (y/4)))
    funext u
    simp only [charged_eq (by omega : l+(r-l)≤N) hc hx,lowFacePair,lowWindowed,
      ← hl,← hr,h.2,max_eq_right h.1,min_eq_right hle,min_self,max_eq_right hle,Nat.sub_self]
  · rfl

def upperInvoice (b : Fin 6) (l r : ℕ) : OnePack := fun y first len =>
  if first≤l ∧ first+len=r then
    combineWeight (fun u => padWeight 0 lanes (shortPrice l (r-l) u)) (pairs (y/4))
  else binaryFace b y first len

theorem upperInvoice_eq (hl : l=rankMaskFirst b 39) (hr : r=rankMaskEnd b)
    (hle : l≤r) (hrn : r≤N) : upperInvoice b l r = binaryFace b := by
  funext y first len
  rw [upperInvoice]
  split
  · rename_i h
    rw [binaryFace]
    apply congrArg (fun f => combineWeight f (pairs (y/4)))
    funext u
    simp only [shortPrice_eq (by omega : l+(r-l)≤N),rankInnerPair,
      ← hl,← hr,h.2,max_eq_right h.1,min_self,Nat.sub_self]
  · rfl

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

namespace Outer186.Lines0U112
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart0 : {v : List Line // v = (List.range' 0 5).map (linesOf table 0 112 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart5 : {v : List Line // v = (List.range' 5 5).map (linesOf table 0 112 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart10 : {v : List Line // v = (List.range' 10 5).map (linesOf table 0 112 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart15 : {v : List Line // v = (List.range' 15 5).map (linesOf table 0 112 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart20 : {v : List Line // v = (List.range' 20 5).map (linesOf table 0 112 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart25 : {v : List Line // v = (List.range' 25 5).map (linesOf table 0 112 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart30 : {v : List Line // v = (List.range' 30 5).map (linesOf table 0 112 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart35 : {v : List Line // v = (List.range' 35 5).map (linesOf table 0 112 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart40 : {v : List Line // v = (List.range' 40 5).map (linesOf table 0 112 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart45 : {v : List Line // v = (List.range' 45 5).map (linesOf table 0 112 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart50 : {v : List Line // v = (List.range' 50 3).map (linesOf table 0 112 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choices : {v : List Line // v = (List.range 53).map (linesOf table 0 112 95639)} :=
  ⟨choicesPart0.val ++ choicesPart5.val ++ choicesPart10.val ++ choicesPart15.val ++ choicesPart20.val ++ choicesPart25.val ++ choicesPart30.val ++ choicesPart35.val ++ choicesPart40.val ++ choicesPart45.val ++ choicesPart50.val, by
    rw [choicesPart0.property,
    choicesPart5.property,
    choicesPart10.property,
    choicesPart15.property,
    choicesPart20.property,
    choicesPart25.property,
    choicesPart30.property,
    choicesPart35.property,
    choicesPart40.property,
    choicesPart45.property,
    choicesPart50.property,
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
    ← List.map_append]
    rfl⟩

def read (n : ℕ) :=
  if n=95639 then via (linesOf table 0 112 95639) 53 choices else linesOf table 0 112 n

theorem read_eq : read = linesOf table 0 112 := by
  funext n
  rw [read,via_eq]
  split
  · next h => rw [h]
  · rfl

end
end Outer186.Lines0U112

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

namespace Outer186.Lines1U112
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart0 : {v : List Line // v = (List.range' 0 5).map (linesOf table 1 112 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart5 : {v : List Line // v = (List.range' 5 5).map (linesOf table 1 112 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart10 : {v : List Line // v = (List.range' 10 5).map (linesOf table 1 112 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart15 : {v : List Line // v = (List.range' 15 5).map (linesOf table 1 112 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart20 : {v : List Line // v = (List.range' 20 5).map (linesOf table 1 112 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart25 : {v : List Line // v = (List.range' 25 5).map (linesOf table 1 112 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart30 : {v : List Line // v = (List.range' 30 5).map (linesOf table 1 112 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart35 : {v : List Line // v = (List.range' 35 5).map (linesOf table 1 112 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart40 : {v : List Line // v = (List.range' 40 5).map (linesOf table 1 112 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart45 : {v : List Line // v = (List.range' 45 5).map (linesOf table 1 112 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart50 : {v : List Line // v = (List.range' 50 3).map (linesOf table 1 112 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choices : {v : List Line // v = (List.range 53).map (linesOf table 1 112 98264)} :=
  ⟨choicesPart0.val ++ choicesPart5.val ++ choicesPart10.val ++ choicesPart15.val ++ choicesPart20.val ++ choicesPart25.val ++ choicesPart30.val ++ choicesPart35.val ++ choicesPart40.val ++ choicesPart45.val ++ choicesPart50.val, by
    rw [choicesPart0.property,
    choicesPart5.property,
    choicesPart10.property,
    choicesPart15.property,
    choicesPart20.property,
    choicesPart25.property,
    choicesPart30.property,
    choicesPart35.property,
    choicesPart40.property,
    choicesPart45.property,
    choicesPart50.property,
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
    ← List.map_append]
    rfl⟩

def read (n : ℕ) :=
  if n=98264 then via (linesOf table 1 112 98264) 53 choices else linesOf table 1 112 n

theorem read_eq : read = linesOf table 1 112 := by
  funext n
  rw [read,via_eq]
  split
  · next h => rw [h]
  · rfl

end
end Outer186.Lines1U112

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

namespace Outer186.Lines0U128
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart0 : {v : List Line // v = (List.range' 0 5).map (linesOf table 0 128 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart5 : {v : List Line // v = (List.range' 5 5).map (linesOf table 0 128 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart10 : {v : List Line // v = (List.range' 10 5).map (linesOf table 0 128 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart15 : {v : List Line // v = (List.range' 15 5).map (linesOf table 0 128 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart20 : {v : List Line // v = (List.range' 20 5).map (linesOf table 0 128 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart25 : {v : List Line // v = (List.range' 25 5).map (linesOf table 0 128 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart30 : {v : List Line // v = (List.range' 30 5).map (linesOf table 0 128 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart35 : {v : List Line // v = (List.range' 35 5).map (linesOf table 0 128 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart40 : {v : List Line // v = (List.range' 40 5).map (linesOf table 0 128 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart45 : {v : List Line // v = (List.range' 45 5).map (linesOf table 0 128 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart50 : {v : List Line // v = (List.range' 50 3).map (linesOf table 0 128 95639)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choices : {v : List Line // v = (List.range 53).map (linesOf table 0 128 95639)} :=
  ⟨choicesPart0.val ++ choicesPart5.val ++ choicesPart10.val ++ choicesPart15.val ++ choicesPart20.val ++ choicesPart25.val ++ choicesPart30.val ++ choicesPart35.val ++ choicesPart40.val ++ choicesPart45.val ++ choicesPart50.val, by
    rw [choicesPart0.property,
    choicesPart5.property,
    choicesPart10.property,
    choicesPart15.property,
    choicesPart20.property,
    choicesPart25.property,
    choicesPart30.property,
    choicesPart35.property,
    choicesPart40.property,
    choicesPart45.property,
    choicesPart50.property,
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
    ← List.map_append]
    rfl⟩

def read (n : ℕ) :=
  if n=95639 then via (linesOf table 0 128 95639) 53 choices else linesOf table 0 128 n

theorem read_eq : read = linesOf table 0 128 := by
  funext n
  rw [read,via_eq]
  split
  · next h => rw [h]
  · rfl

end
end Outer186.Lines0U128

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

namespace Outer186.Lines1U128
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart0 : {v : List Line // v = (List.range' 0 5).map (linesOf table 1 128 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart5 : {v : List Line // v = (List.range' 5 5).map (linesOf table 1 128 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart10 : {v : List Line // v = (List.range' 10 5).map (linesOf table 1 128 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart15 : {v : List Line // v = (List.range' 15 5).map (linesOf table 1 128 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart20 : {v : List Line // v = (List.range' 20 5).map (linesOf table 1 128 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart25 : {v : List Line // v = (List.range' 25 5).map (linesOf table 1 128 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart30 : {v : List Line // v = (List.range' 30 5).map (linesOf table 1 128 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart35 : {v : List Line // v = (List.range' 35 5).map (linesOf table 1 128 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart40 : {v : List Line // v = (List.range' 40 5).map (linesOf table 1 128 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart45 : {v : List Line // v = (List.range' 45 5).map (linesOf table 1 128 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choicesPart50 : {v : List Line // v = (List.range' 50 3).map (linesOf table 1 128 98264)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def choices : {v : List Line // v = (List.range 53).map (linesOf table 1 128 98264)} :=
  ⟨choicesPart0.val ++ choicesPart5.val ++ choicesPart10.val ++ choicesPart15.val ++ choicesPart20.val ++ choicesPart25.val ++ choicesPart30.val ++ choicesPart35.val ++ choicesPart40.val ++ choicesPart45.val ++ choicesPart50.val, by
    rw [choicesPart0.property,
    choicesPart5.property,
    choicesPart10.property,
    choicesPart15.property,
    choicesPart20.property,
    choicesPart25.property,
    choicesPart30.property,
    choicesPart35.property,
    choicesPart40.property,
    choicesPart45.property,
    choicesPart50.property,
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
    ← List.map_append]
    rfl⟩

def read (n : ℕ) :=
  if n=98264 then via (linesOf table 1 128 98264) 53 choices else linesOf table 1 128 n

theorem read_eq : read = linesOf table 1 128 := by
  funext n
  rw [read,via_eq]
  split
  · next h => rw [h]
  · rfl

end
end Outer186.Lines1U128
