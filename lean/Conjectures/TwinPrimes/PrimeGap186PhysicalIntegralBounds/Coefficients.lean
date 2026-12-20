import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Foundations

/-
SPDX-License-Identifier: Apache-2.0
Based on the profile bound from jinyouzhi,
67b164ca6823006b855d81be24f36d746509e7ca and the packed
arithmetic by yiffyi, d03234d8a7495217b2e3fccba57e0a33779c804a,
c4660c14445e965d4c92c365c41b98148fcaaa55.

Square the fixed upper vector once. Every channel uses a window of
this same vector, regardless of the row endpoints.
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets Finset
noncomputable section

open Coarse
def trim (w n x : ℕ) := resize lanes w (n.log2+1) n x

def slab (w n b x y i k : ℕ) := directProduct w n b (x >>> i) y k <<< i

theorem slabb (w n b x y f g h : ℕ) :
    slab w n b x y 0 f + slab w n b x y f g + slab w n b x y (f+g) h =
      directProduct w n b x y (f+g+h) := by
  rw [direct_add _ _ _ _ _ (f+g) h,direct_add _ _ _ _ _ f g]
  simp [slab]

def chain : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | _, 0, _, _, x => x
  | k, j+1, w, W, x => chain (k-1) j (2*w) (2*W) (swapPairs w W (k-1) x)

open FiberCache
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def basePiece0 : {v : ℕ // v = FiberCache.fixed0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def basePiece1 : {v : ℕ // v = FiberCache.fixed1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def basePiece2 : {v : ℕ // v = FiberCache.fixed2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def basePiece3 : {v : ℕ // v = FiberCache.fixed3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def basePiece4 : {v : ℕ // v = FiberCache.fixed4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def backwardsG : {v : ℕ // v = FiberTable.reversedG} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    rw [FiberTable.reversedG, ← basePiece0.property, ← basePiece1.property, ← basePiece2.property, ← basePiece3.property, ← basePiece4.property]
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def revG4 : {v : ℕ // v = chain 17 4 832 480 (lowField 832 N backwardsG.val)} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def revG8 : {v : ℕ // v = chain 13 4 13312 7680 revG4.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def revG12 : {v : ℕ // v = chain 9 4 212992 122880 revG8.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def revG16 : {v : ℕ // v = chain 5 4 3407872 1966080 revG12.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def revG17 : {v : ℕ // v = chain 1 1 54525952 31457280 revG16.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem chain17 (w W x : ℕ) :
    chain 1 1 (65536*w) (65536*W)
      (chain 5 4 (4096*w) (4096*W)
        (chain 9 4 (256*w) (256*W)
          (chain 13 4 (16*w) (16*W) (chain 17 4 w W x)))) =
      swap 17 w W x := by
  simp only [chain,swap,Nat.reduceSub,← mul_assoc,Nat.reduceMul]

theorem fromRevG (x y : ℕ) (hy : y = FiberTable.reversedG)
    (hx : x = swap 17 832 480 (lowField 832 N y)) :
    (x >>> (480*(2^17-N))) + DickmanNat.rep 480 N = FiberTable.directGUp := by
  rw [hx,hy,FiberTable.directGUp,FiberTable.directG,revResize]

def upperG : {x : ℕ // x = FiberTable.directGUp} :=
  ⟨(revG17.val >>> (480*(2^17-N))) + DickmanNat.rep 480 N,
    by
      apply fromRevG _ _ backwardsG.property
      rw [revG17.property, revG16.property, revG12.property, revG8.property,
          revG4.property]
      exact chain17 832 480 _⟩

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def cachedG : {v : ℕ // v = upperG.val} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def squareBlock0 : {v : ℕ // v = slab lanes N 69 cachedG.val cachedG.val 0 23} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def squareBlock1 : {v : ℕ // v = slab lanes N 69 cachedG.val cachedG.val 23 23} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def squareBlock2 : {v : ℕ // v = slab lanes N 69 cachedG.val cachedG.val 46 23} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def combineBlocks {w n b x y a c d : ℕ}
    (u : {z : ℕ // z = slab w n b x y 0 a})
    (v : {z : ℕ // z = slab w n b x y a c})
    (t : {z : ℕ // z = slab w n b x y (a+c) d}) :
    {z : ℕ // z = directProduct w n b x y (a+c+d)} :=
  ⟨u.val + v.val + t.val, by rw [u.property,v.property,t.property,slabb]⟩

def whole : {z : ℕ // z = mixedHadamard lanes N 69 69 cachedG.val cachedG.val} :=
  combineBlocks (a:=23) (c:=23) (d:=23) squareBlock0 squareBlock1 squareBlock2

theorem g_square (x : ℕ) (h : x = FiberTable.directGUp) :
    mixedHadamard lanes N 69 69 x x = Swift.mulN N 138 69 69 FiberTable.directGUp FiberTable.directGUp := by
  have hb (i : ℕ) (hi : i<N) : get lanes FiberTable.directGUp i < 2^69 := by
    rw [show lanes=480 by decide,FiberTable.directGUp_get hi]
    exact (Nat.add_le_add_right (FiberTable.G_le hi) 1).trans_lt (by decide)
  rw [h]
  exact (mixedHadamard_eq (by decide) le_rfl hb hb).trans
    (Swift.mulN_eq (by decide) (by decide) le_rfl hb hb).symm

def squaresG : {v : ℕ // v = Swift.mulN N 138 69 69 FiberTable.directGUp FiberTable.directGUp} :=
  ⟨whole.val,whole.property.trans (g_square _ (cachedG.property.trans upperG.property))⟩

theorem square_between {first n : ℕ} (h : first+n≤N) :
    Swift.between first n squaresG.val = Swift.mulN n 138 69 69
      (Swift.between first n FiberTable.directGUp) (Swift.between first n FiberTable.directGUp) := by
  have hb (i : ℕ) (hi : i<N) : get lanes FiberTable.directGUp i < 2^69 := by
    rw [show lanes=480 by decide,FiberTable.directGUp_get hi]
    exact (Nat.add_le_add_right (FiberTable.G_le hi) 1).trans_lt (by decide)
  have hs (i : ℕ) (hi : i<n) : get lanes (Swift.between first n FiberTable.directGUp) i < 2^69 := by
    rw [Swift.between_get first n _ hi]
    exact hb _ (by omega)
  have ht (i : ℕ) (hi : i<N) :
      get lanes FiberTable.directGUp i * get lanes FiberTable.directGUp i < 2^lanes :=
    (Nat.mul_lt_mul_of_lt_of_lt (hb i hi) (hb i hi)).trans_le (by decide +kernel)
  rw [squaresG.property,Swift.mulN_eq (by decide) (by decide) le_rfl hb hb,
    Swift.mulN_eq (by decide) (by decide) le_rfl hs hs]
  conv_lhs => rw [Swift.between,lowField_pack,pack]
  conv_rhs => rw [pack]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [get_shiftRight, get_pack (by omega : first+i<N) _ ht, Swift.between_get first n _ hi']

def fromSquare (n bits shift x sq : ℕ) : Row :=
  let u := Swift.mulN n (138+bits) 138 bits sq x <<< shift
  let v := divBase n (floorPacked 104 u (highMask lanes 104 n)) <<< 104
  let a := v + divBase n (u-v*zBase)
  ⟨a,totalDigits lanes a,n⟩

theorem fromSquare_eq {first n : ℕ} (h : first+n≤N) (bits shift x : ℕ) :
    fromSquare n bits shift x (Swift.between first n squaresG.val) =
      profile n bits shift x (Swift.between first n FiberTable.directGUp) := by
  rw [square_between h]
  rfl

theorem jetSquare_eq (f : Family) (k : ℕ) {first n : ℕ} (h : first+n≤N) :
    fromSquare n 226 72 (Swift.between first n (f.raw k)) (Swift.between first n squaresG.val) =
      jetProfile f k first n := fromSquare_eq h _ _ _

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

open Coarse
def liftBits (w n shift v : ℕ) : Row :=
  let u := widen w lanes (n.log2+1) n v <<< shift
  let z := divBase n (floorPacked 104 u (highMask lanes 104 n)) <<< 104
  let a := z + divBase n (u-z*zBase)
  ⟨a,totalDigits lanes a,n⟩

theorem liftBits_eq (n bits shift x sq : ℕ) (w : ℕ) (hw : w=138+bits) :
    liftBits w n shift
      (slab w n bits (trim w n sq) (trim w n x) 0 46 +
       slab w n bits (trim w n sq) (trim w n x) 46 46 +
       slab w n bits (trim w n sq) (trim w n x) 92 46) =
    fromSquare n bits shift x sq := by
  subst w
  let a := trim (138+bits) n sq
  let b := trim (138+bits) n x
  exact congrArg (liftBits (138+bits) n shift)
    (slabb (138+bits) n bits a b 46 46 46)

def grow (xs ys : List Row) := xs.dropLast ++ ys

theorem upList_add (off n k l : ℕ) (a : Row) :
    grow (Swift.upList off n k a)
      (Swift.upList off n l ((Swift.upList off n k a).getLastD zero)) =
    Swift.upList off n (k+l) a := by
  induction k generalizing a with
  | zero => simp [grow,Swift.upList]
  | succ k ih =>
    have ne : Swift.upList off n k (Swift.liftFrom off n a) ≠ [] := by
      cases k <;> simp [Swift.upList]
    rw [Nat.succ_add,Swift.upList]
    conv_rhs => rw [Swift.upList]
    simp only [grow] at ih ⊢
    rw [List.dropLast_cons_of_ne_nil ne,List.cons_append]
    simp only [List.getLastD_eq_getLast?,List.getLast?_cons_of_ne_nil ne] at ih ⊢
    rw [ih]

end
end Outer186

/-
SPDX-License-Identifier: Apache-2.0
Physical186 packed Palm coefficients adapted from yiffyi, JetMarks,
SourcePriceCore, and SourcePackedCore, d03234d8a7495217b2e3fccba57e0a33779c804a.
Channel layout follows jinyouzhi, 67b164ca6823006b855d81be24f36d746509e7ca.
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate
open SourceCertificate.Jets SourceCertificate.Symbols Finset
noncomputable section

variable {p : RankData} {b : Fin 6} {q : ℕ}

theorem raw_slice (ctx : PalmSetup p b q) (k : ℕ) (hk : k ≤ 3)
    {first stop : ℕ} (h : first ≤ stop) (hn : stop ≤ N) :
    Swift.between first (stop-first) (p.packedRaw k) =
      Swift.baseFast p (p.fastFields (N+1)) k first (stop-first) := by
  have hh (i : ℕ) (hi : i<N) : p.fullRaw k i < 2^lanes :=
    (p.fullRaw_le ctx.hr ctx.ho k hi).trans_lt (by decide +kernel)
  rw [Swift.baseFast_eq ctx.hr ctx.ho (by omega) ctx.hb ctx.ha hk]
  conv_lhs => rw [Swift.between,lowField_pack,pack]
  conv_rhs => rw [pack]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [get_shiftRight,p.packedRaw_eq ctx.hr ctx.ho,get_pack (by omega : first+i<N) _ hh,
    p.rawPrefix_agree k (Nat.le_add_right ..) (by omega : first+i < stop)]

theorem palm_orders (ctx : PalmSetup p b q) {first stop k : ℕ} (e : ℕ)
    (h : k ≤ 3 ∧ first < stop ∧ stop ≤ N) {x : ℕ} (hx : x=p.packedRaw k) :
    Swift.shortPowers first stop e (fromSquare (stop-first) 193 104
      (Swift.between first (stop-first) x) (Swift.between first (stop-first) squaresG.val)) =
      Swift.power p (p.fastFields (N+1)) k first stop e := by
  rw [fromSquare_eq (by omega),profile_eq,hx,raw_slice ctx k h.1 h.2.1.le h.2.2]
  rfl

def allPalm (a : RankData) (as : List RankAtom) (k : ℕ) :=
  let (l,r,e) := layout k as
  Swift.power a (a.fastFields (N+1)) k l r e

theorem allPalm_eq (a : RankData) (as : List RankAtom) :
    loadAtoms as (allPalm a as 0) (allPalm a as 1) (allPalm a as 2) (allPalm a as 3) =
      a.packedAtoms as := by rfl

theorem raw_eq {k : ℕ} (hk : k ≤ 3) {v : RankFields} (hv : p.fastFields (N+1) = v)
    {x : ℕ} (hx : x=Swift.baseFast p v k 0 N) : x=p.packedRaw k := by
  rw [RankData.packedRaw,min_eq_left hk,hv,hx]

theorem corr_eq {x : ℕ} {k : ℕ} (hx : x=p.packedRaw k) (b : Fin 6) :
    pricedFields lanes (correlate lanes N (forwardWindow (rankMaskFirst b 40) (rankMaskEnd b))
      (revResize lanes lanes 17 N x)) = palmCorr p b k := by rw [hx]; rfl

end
end Outer186

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets Finset
open SourceCertificate.Symbols Coarse
noncomputable section

namespace FlatLog

def channelOne (p : RankData) (v : RankFields) :=
  Swift.between 0 N (rankResidue lanes N p.bUp v.owner)

def channelThree (p : RankData) (v : RankFields) :=
  let x := Swift.between 0 N (rankResidue lanes N p.bUp v.ordinary)
  let y := Swift.between 1 N (rankResidue lanes (N+1) p.aDown v.lower)
  clipDiff (lanes-1) N x y

theorem one_eq (p : RankData) (v : RankFields) :
    Swift.baseFast p v 1 0 N =
      Swift.mulN N 194 97 97 (channelOne p v) (p.globalLogWindow rawOwner lanes 0 N) := rfl

theorem three_eq (p : RankData) (v : RankFields) :
    Swift.baseFast p v 3 0 N =
      Swift.mulN N 194 97 97 (channelThree p v) (p.globalLogWindow p.rawSame lanes 0 N) := rfl

def product (a k c x z : ℕ) :=
  let t := Swift.mulN k 194 97 97 (Swift.between a k x) (Swift.between a k z)
  append lanes (a+k) (append lanes a 0 t) (Swift.between (a+k) (N-(a+k)) x * c)

def valid (a k c x z : ℕ) :=
  fitsWord lanes N 97 x && fitsWord lanes N 97 z &&
    decide (a+k≤N ∧ c<2^97 ∧ lowField lanes a z = 0 ∧
      Swift.between (a+k) (N-(a+k)) z = DickmanNat.rep lanes (N-(a+k))*c)

theorem product_eq {a k c x z : ℕ} (h : valid a k c x z = true) :
    product a k c x z = Swift.mulN N 194 97 97 x z := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hx,hz⟩,ha,hc,h0,hr⟩ := h
  have tx := fitsWord_lt (by decide : 0<lanes) (by decide : 97≤lanes) hx
  have tz := fitsWord_lt (by decide : 0<lanes) (by decide : 97≤lanes) hz
  have short {v : ℕ} (hv : ∀ i<N, get lanes v i < 2^97) (i : ℕ) (hi : i<k) :
      get lanes (Swift.between a k v) i < 2^97 := by
    rw [Swift.between_get _ _ _ hi]
    exact hv _ (by omega)
  let f := fun i => get lanes x i * get lanes z i
  have he : pack (2^lanes) a f = 0 := by
    unfold pack
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    dsimp only [f]
    rw [← get_lowField lanes z hi',h0]
    simp [PackedNat.get]
  have hm : Swift.mulN k 194 97 97 (Swift.between a k x) (Swift.between a k z) =
      pack (2^lanes) k (fun i => f (a+i)) := by
    rw [Swift.mulN_eq (by decide) le_rfl le_rfl (short tx) (short tz)]
    unfold pack
    refine sum_congr rfl fun i hi => ?_
    dsimp only [f]
    rw [Swift.between_get _ _ _ (mem_range.mp hi),Swift.between_get _ _ _ (mem_range.mp hi)]
  have ht : Swift.between (a+k) (N-(a+k)) x * c =
      pack (2^lanes) (N-(a+k)) (fun i => f (a+k+i)) := by
    rw [Swift.between,lowField_pack,pack_scalar]
    unfold pack
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have eq := Swift.between_get (a+k) (N-(a+k)) z hi'
    rw [hr,rep_const (by decide : 0<lanes),get_pack hi'
      _ (fun _ _ => hc.trans_le (by decide +kernel : 2^97 ≤ 2^lanes))] at eq
    dsimp only [f]
    rw [get_shiftRight,← eq]
  have split := PackedNat.pack_append (2^lanes) (a+k) (N-(a+k)) f
  rw [Nat.add_sub_of_le ha,PackedNat.pack_append (2^lanes) a k,he] at split
  rw [product,hm,ht,Swift.mulN_eq (by decide) le_rfl le_rfl tx tz]
  change _ = pack (2^lanes) N f
  rw [split,append,append,Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_mul,pow_mul]
  ring

theorem certify1 {p : RankData} {v : RankFields} {x z t a k c : ℕ}
    (hx : x = channelOne p v) (hz : p.globalLogWindow rawOwner lanes 0 N = z)
    (he : t = product a k c x z) (h : valid a k c x z = true) :
    t = Swift.baseFast p v 1 0 N := by
  rw [he,product_eq h,hx,one_eq,hz]

theorem certify3 {p : RankData} {v : RankFields} {x z t a k c : ℕ}
    (hx : x = channelThree p v) (hz : p.globalLogWindow p.rawSame lanes 0 N = z)
    (he : t = product a k c x z) (h : valid a k c x z = true) :
    t = Swift.baseFast p v 3 0 N := by
  rw [he,product_eq h,hx,three_eq,hz]

end FlatLog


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

Binary stripes for successive powers and for decay factors.
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets Finset
open SourceCertificate.Symbols Coarse
noncomputable section

namespace Steps
open Swift

theorem tight_and (w n x y : ℕ) : x &&& lowField w n y = lowField w n x &&& y := by
  unfold lowField
  rw [Nat.and_comm y, Nat.and_assoc]


set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_0 : {v : ℕ // v = stripe lanes 0 16} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_1 : {v : ℕ // v = stripe lanes 1 15} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_2 : {v : ℕ // v = stripe lanes 2 14} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_3 : {v : ℕ // v = stripe lanes 3 13} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_4 : {v : ℕ // v = stripe lanes 4 12} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_5 : {v : ℕ // v = stripe lanes 5 11} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_6 : {v : ℕ // v = stripe lanes 6 10} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_7 : {v : ℕ // v = stripe lanes 7 9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_8 : {v : ℕ // v = stripe lanes 8 8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_9 : {v : ℕ // v = stripe lanes 9 7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_10 : {v : ℕ // v = stripe lanes 10 6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_11 : {v : ℕ // v = stripe lanes 11 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_12 : {v : ℕ // v = stripe lanes 12 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_13 : {v : ℕ // v = stripe lanes 13 3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_14 : {v : ℕ // v = stripe lanes 14 2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_15 : {v : ℕ // v = stripe lanes 15 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s17_16 : {v : ℕ // v = stripe lanes 16 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def apply17 (x : ℕ) :=
  0 +
    ((x &&& s17_0.val) <<< 0) +
    ((x &&& s17_1.val) <<< 1) +
    ((x &&& s17_2.val) <<< 2) +
    ((x &&& s17_3.val) <<< 3) +
    ((x &&& s17_4.val) <<< 4) +
    ((x &&& s17_5.val) <<< 5) +
    ((x &&& s17_6.val) <<< 6) +
    ((x &&& s17_7.val) <<< 7) +
    ((x &&& s17_8.val) <<< 8) +
    ((x &&& s17_9.val) <<< 9) +
    ((x &&& s17_10.val) <<< 10) +
    ((x &&& s17_11.val) <<< 11) +
    ((x &&& s17_12.val) <<< 12) +
    ((x &&& s17_13.val) <<< 13) +
    ((x &&& s17_14.val) <<< 14) +
    ((x &&& s17_15.val) <<< 15) +
    ((x &&& s17_16.val) <<< 16)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem apply17_eq (x n : ℕ) :
    apply17 (lowField lanes n x) = tightIndex lanes n 17 x 17 := by
  simp only [apply17,s17_0.property,s17_1.property,s17_2.property,s17_3.property,s17_4.property,s17_5.property,s17_6.property,s17_7.property,s17_8.property,s17_9.property,s17_10.property,s17_11.property,s17_12.property,s17_13.property,s17_14.property,s17_15.property,s17_16.property,tightIndex,
    tight_and]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_0 : {v : ℕ // v = stripe lanes 0 15} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_1 : {v : ℕ // v = stripe lanes 1 14} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_2 : {v : ℕ // v = stripe lanes 2 13} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_3 : {v : ℕ // v = stripe lanes 3 12} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_4 : {v : ℕ // v = stripe lanes 4 11} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_5 : {v : ℕ // v = stripe lanes 5 10} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_6 : {v : ℕ // v = stripe lanes 6 9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_7 : {v : ℕ // v = stripe lanes 7 8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_8 : {v : ℕ // v = stripe lanes 8 7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_9 : {v : ℕ // v = stripe lanes 9 6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_10 : {v : ℕ // v = stripe lanes 10 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_11 : {v : ℕ // v = stripe lanes 11 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_12 : {v : ℕ // v = stripe lanes 12 3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_13 : {v : ℕ // v = stripe lanes 13 2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_14 : {v : ℕ // v = stripe lanes 14 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def s16_15 : {v : ℕ // v = stripe lanes 15 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def apply16 (x : ℕ) :=
  0 +
    ((x &&& s16_0.val) <<< 0) +
    ((x &&& s16_1.val) <<< 1) +
    ((x &&& s16_2.val) <<< 2) +
    ((x &&& s16_3.val) <<< 3) +
    ((x &&& s16_4.val) <<< 4) +
    ((x &&& s16_5.val) <<< 5) +
    ((x &&& s16_6.val) <<< 6) +
    ((x &&& s16_7.val) <<< 7) +
    ((x &&& s16_8.val) <<< 8) +
    ((x &&& s16_9.val) <<< 9) +
    ((x &&& s16_10.val) <<< 10) +
    ((x &&& s16_11.val) <<< 11) +
    ((x &&& s16_12.val) <<< 12) +
    ((x &&& s16_13.val) <<< 13) +
    ((x &&& s16_14.val) <<< 14) +
    ((x &&& s16_15.val) <<< 15)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem apply16_eq (x n : ℕ) :
    apply16 (lowField lanes n x) = tightIndex lanes n 16 x 16 := by
  simp only [apply16,s16_0.property,s16_1.property,s16_2.property,s16_3.property,s16_4.property,s16_5.property,s16_6.property,s16_7.property,s16_8.property,s16_9.property,s16_10.property,s16_11.property,s16_12.property,s16_13.property,s16_14.property,s16_15.property,tightIndex,
    tight_and]

def advance (n h x : ℕ) :=
  if h = 17 then apply17 (lowField lanes n x) else
  if h = 16 then apply16 (lowField lanes n x) else
  tightIndex lanes n h x h

def liftStep (off n : ℕ) (a : Row) : Row :=
  let h := n.log2+1
  let y := lowField lanes n a.packed*(2*off+1)+(advance n h a.packed <<< 1)
  let p := floorPacked 224 (y*midpointFactor) (highMask lanes 224 n)
  ⟨p,2*a.massBound,2*a.loss+(2*N+1)*a.massBound/SourceCertificate.scale+(off+n)+1⟩

def climb (off n : ℕ) : ℕ → Row → List Row
  | 0, a => [a]
  | k+1, a => a::climb off n k (liftStep off n a)

theorem advance_eq (n h x : ℕ) : advance n h x = tightIndex lanes n h x h := by
  unfold advance
  split_ifs with a b
  
  · rw [a,apply17_eq]
  · rw [b,apply16_eq]
  · rfl

theorem liftStep_eq (off n : ℕ) (a : Row) : liftStep off n a = Swift.liftFrom off n a := by
  simp only [liftStep,advance_eq,Swift.liftFrom]

theorem climb_eq (off n t : ℕ) (a : Row) : climb off n t a = Swift.upList off n t a := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [climb,ih,liftStep_eq,Swift.upList]

end Steps

namespace Steps

def fade (n k z x : ℕ) (m : {v : ℕ // v = stripe lanes k (17-(k+1))}) :=
  x - floorPacked SourceCertificate.precision ((x &&& m.val) * (SourceCertificate.scale - squares z k))
    (highMask lanes SourceCertificate.precision n)

theorem fade_eq (n k z x : ℕ) (m : {v : ℕ // v = stripe lanes k (17-(k+1))}) :
    fade n k z x m = shrinkPass n k (squares z k) x := by
  simp only [fade,m.property,shrinkPass]

def decayed (n z x : ℕ) :=
  let x := fade n 0 z x s17_0
  let x := fade n 1 z x s17_1
  let x := fade n 2 z x s17_2
  let x := fade n 3 z x s17_3
  let x := fade n 4 z x s17_4
  let x := fade n 5 z x s17_5
  let x := fade n 6 z x s17_6
  let x := fade n 7 z x s17_7
  let x := fade n 8 z x s17_8
  let x := fade n 9 z x s17_9
  let x := fade n 10 z x s17_10
  let x := fade n 11 z x s17_11
  let x := fade n 12 z x s17_12
  let x := fade n 13 z x s17_13
  let x := fade n 14 z x s17_14
  let x := fade n 15 z x s17_15
  let x := fade n 16 z x s17_16
  x

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem decayed_eq (n z x : ℕ) : decayed n z x = stripeRun n z x 17 := by
  simp only [decayed,fade_eq]
  rfl

end Steps


end
end Outer186
