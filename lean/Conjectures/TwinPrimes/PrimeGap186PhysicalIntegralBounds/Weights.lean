import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Foundations
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile

/-
SPDX-License-Identifier: Apache-2.0
The packed arithmetic used here is from yiffyi, Physical186.
5317bfccf4075c14ed128254de25344daefed9b4
febd98c09fd93f4ecaf817ccebae23cc2c7b8d8f
c4660c14445e965d4c92c365c41b98148fcaaa55
-/

namespace Outer186
open Physical186 Physical186.PackedNat Finset

def enc (u n x y : ℕ) :=
  upWord 200 n u (x + (DickmanNat.rep 200 n <<< 197) - y)

theorem enc_digit {n u i : ℕ} {p q : ℕ → ℕ} (hu : u ≤ 197)
    (hp : ∀ j<n, p j ≤ 2^197) (hq : ∀ j<n, q j ≤ 2^197) (hi : i<n) :
    get 200 (enc u n (pack (2^200) n p) (pack (2^200) n q)) i = code u (p i) (q i) := by
  rw [enc, Nat.shiftLeft_eq, rep_const (by decide), pack_additive,
    pack_subtract _ _ _ _ (fun j hj => (hq j hj).trans (Nat.le_add_left ..)),
    upWord_digit hi (by omega)]
  · rfl
  · intro j hj
    have := hp j hj
    omega

def span (w first x : ℕ) := x >>> (w*first)

theorem get_span (w first x i : ℕ) :
    get w (span w first x) i = get w x (first+i) := by
  rw [PackedNat.get,span,PackedNat.get,← Nat.shiftRight_add,Nat.mul_add]

structure Factor where
  ok : Bool
  pos : ℕ
  neg : ℕ
  expanded : ℕ

def lowerWord (w n d x : ℕ) := floorPacked d x (highMask w d n)
def upperWord (w n d x : ℕ) := upWord w n d (lowField w n x)

def factor (w first n d u x : ℕ) : Factor :=
  let v := span w first x
  let a := upperWord w n d v
  let b := lowerWord w n d v
  let k := n.log2+1
  let l := revResize w 200 k n b <<< (197-u)
  ⟨fitsWord w n (u+1) a, revResize w 200 k n a,
    l, widen 200 512 k n l⟩

theorem up_get {w n d x i : ℕ} (hd : d<w)
    (h : ∀ j<n, get w x j < 2^(w-1)) (hi : i<n) :
    get w (upperWord w n d x) i = ceilBits (get w x i) d := by
  rw [upperWord,lowField_pack,upWord_digit hi hd _ h]

def atRev (w first n x i : ℕ) := get w x (first+(n-1-i))

structure Bounded (n x : ℕ) (a : ℕ → ℕ) : Prop where
  eq : x = pack (2^200) n a
  bound : ∀ i<n, a i < 2^200

theorem Bounded.digit {n x : ℕ} {a : ℕ → ℕ} (h : Bounded n x a) {i : ℕ} (hi : i<n) :
    get 200 x i = a i := by rw [h.eq,get_pack hi _ h.bound]

theorem Bounded.fits {n x : ℕ} {a : ℕ → ℕ} (h : Bounded n x a) :
    x < (2^200)^n := by
  rw [h.eq]
  exact pack_lt _ h.bound

theorem wide_mass {n x : ℕ} (hn : n ≤ 2^17) :
    (∑ i ∈ range n, get 200 x i) =
      digitSum 512 (widen 200 512 (n.log2+1) n x) := by
  rw [widen_eq (by decide) (by decide) Nat.lt_log2_self.le, digitSum_pack]
  calc
    _ ≤ ∑ _i ∈ range n, 2^200 :=
      sum_le_sum (fun i _ => (get_lt 200 x i).le)
    _ = n * 2^200 := by rw [sum_const,card_range,smul_eq_mul]
    _ ≤ 2^17 * 2^200 := Nat.mul_le_mul_right _ hn
    _ < _ := by decide +kernel

structure FactorSpec (n d u : ℕ) (z : Factor) (a : ℕ → ℕ) : Prop where
  pos : ∀ i<n, get 200 z.pos i = ceilBits (a i) d
  cap : ∀ i<n, get 200 z.pos i < 2^(u+1)
  neg : Bounded n z.neg (fun i => a i / 2^d * 2^(197-u))
  expanded : z.expanded = widen 200 512 (n.log2+1) n z.neg

set_option maxHeartbeats 900000 in
theorem factor_spec {w first n d u x : ℕ} (hw : 200 ≤ w) (hd : d<w)
    (hu : u ≤ 197) (hx : ∀ j<n, get w x (first+j) < 2^(w-1))
    (ho : (factor w first n d u x).ok = true) :
    FactorSpec n d u (factor w first n d u x) (atRev w first n x) := by
  let v := span w first x
  let a := upperWord w n d v
  let b := lowerWord w n d v
  have hn := Nat.lt_log2_self (n := n) |>.le
  have hw' : 0<w := by omega
  have hv (i : ℕ) (hi : i<n) : get w v i < 2^(w-1) := by
    rw [show v = span w first x by rfl, get_span]
    exact hx _ hi
  have ha (i : ℕ) (hi : i<n) : get w a i < 2^(u+1) :=
    fitsWord_lt hw' (by omega) ho i hi
  have hA (i : ℕ) (hi : i<n) : get w a i < 2^200 :=
    (ha i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hdown (i : ℕ) (hi : i<n) : get w b i = get w v i / 2^d :=
    get_rounded hw' hd.le hi
  have hb (i : ℕ) (hi : i<n) : get w b i < 2^(u+1) := by
    refine lt_of_le_of_lt ?_ (ha i hi)
    rw [hdown i hi, show get w a i = ceilBits (get w v i) d from up_get hd hv hi]
    exact Nat.div_le_div_right (Nat.le_add_right ..)
  have hB (i : ℕ) (hi : i<n) : get w b i < 2^200 :=
    (hb i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨?_,?_,⟨?_,?_⟩,rfl⟩
  · intro i hi
    change get 200 (revResize w 200 (n.log2+1) n a) i = _
    rw [get_revResize hw hn hA hi,up_get hd hv (by omega : n-1-i<n),get_span]
    rfl
  · intro i hi
    change get 200 (revResize w 200 (n.log2+1) n a) i < _
    rw [get_revResize hw hn hA hi]
    exact ha _ (by omega)
  · change revResize w 200 (n.log2+1) n b <<< (197-u) = _
    rw [Nat.shiftLeft_eq,revResize_eq hw hn hB,mirror,pack_scalar]
    unfold pack
    apply sum_congr rfl
    intro i hi
    have hl := mem_range.mp hi
    dsimp only
    rw [hdown _ (by omega),get_span]
    rfl
  · intro i hi
    have hj : n-1-i<n := by omega
    have lt := hb _ hj
    rw [hdown _ hj,get_span] at lt
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt (Nat.two_pow_pos (197-u)))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

def prod (n u x : ℕ) (z : Factor) :=
  mixedHadamard 200 n (199-u) (u+1) x z.pos

theorem prod_spec {n d u : ℕ} {z : Factor} {a p q : ℕ → ℕ}
    (hu : u ≤ 197) (hl : 99 ≤ u) (h : FactorSpec n d u z a)
    (hp : ∀ i<n, p i ≤ 2^197) (hq : ∀ i<n, q i ≤ 2^197) :
    Bounded n (prod n u (enc u n (pack (2^200) n p) (pack (2^200) n q)) z)
      (fun i => code u (p i) (q i) * ceilBits (a i) d) := by
  let x := enc u n (pack (2^200) n p) (pack (2^200) n q)
  have hb (i : ℕ) (hi : i<n) : get 200 x i < 2^(199-u) := by
    rw [show x = _ from rfl,enc_digit hu hp hq hi]
    exact code_bound hu (hp i hi)
  constructor
  · rw [prod,mixedHadamard_eq (by omega) (by omega) hb h.cap]
    unfold pack
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [enc_digit hu hp hq (mem_range.mp hi), h.pos _ (mem_range.mp hi)]
  · intro i hi
    have hv := h.cap i hi
    rw [h.pos _ hi] at hv
    refine (Nat.mul_lt_mul_of_lt_of_lt (code_bound hu (hp i hi)) hv).trans_le ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end Outer186

/-
SPDX-License-Identifier: Apache-2.0
Uses the signed-weight framework of yiffyi, Physical186.
d03234d8a7495217b2e3fccba57e0a33779c804a
5317bfccf4075c14ed128254de25344daefed9b4
c4660c14445e965d4c92c365c41b98148fcaaa55

A single digit bounds the pointwise error term. The two widened sums
are used separately for the total variation estimate.
-/

namespace Outer186
open Physical186 PackedNat SourceCertificate Finset

def weights (n p : ℕ) (z : Factor) : SignedWeight :=
  ⟨p, z.neg, digitSum 512 (widen 200 512 (n.log2+1) n p), digitSum 512 z.expanded, 2^200⟩

theorem weights_sound {n u d f c : ℕ} {z : Factor} {x a b : ℕ → ℕ} {V : Fin n → ℝ}
    (hn : n ≤ 2^17) (hu : u ≤ 197) (hl : 99 ≤ u) (hc : c + u = 108 + f)
    (hz : FactorSpec n d u z x)
    (ha : ∀ i<n, a i ≤ 2^197) (hb : ∀ i<n, b i ≤ 2^197)
    (hv : ∀ i, V i ≤ ((a (n-1-i.val):ℝ) - b (n-1-i.val))/2^108) :
    WeightSound 200 c n (fun i => (x (n-1-i.val):ℝ)/2^(d+f) * V i)
      (weights n (prod n u (enc u n (pack (2^200) n a) (pack (2^200) n b)) z) z) := by
  let p := prod n u (enc u n (pack (2^200) n a) (pack (2^200) n b)) z
  have hp := prod_spec hu hl hz ha hb
  have above (i : Fin n) : (x (n-1-i.val):ℝ)/2^(d+f) * V i ≤
      weightAt 200 c n (weights n p z) i := by
    have hi : n-1-i.val<n := by have := i.isLt; omega
    simp only [weightAt,weights,p,hp.digit hi,hz.neg.digit hi]
    exact weighted_upper hu hc (hv i)
  refine ⟨hp.fits, hz.neg.fits, (wide_mass hn).le, ?_, above, ?_⟩
  · simp only [weights,hz.expanded,wide_mass hn,le_refl]
  · intro i
    apply (above i).trans
    change ((get 200 p (n-1-i.val):ℝ) - get 200 z.neg (n-1-i.val))/2^c ≤ ((2^200:ℕ):ℝ)/2^c
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (sub_le_self _ (by positivity)).trans
    exact_mod_cast (get_lt 200 p (n-1-i.val)).le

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
Angular sum and pair length lemmas adapted from SourceReaders.
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets
open SourceCertificate.Symbols hiding keys
noncomputable section

open Finset AngleSum
private theorem mul_pack (m B n : ℕ) (f : ℕ → ℕ) :
    m*pack B n f = pack B n (fun i => m*f i) := by
  simp only [pack,Finset.mul_sum,mul_assoc]

private theorem add_pack (B n : ℕ) (f g : ℕ → ℕ) :
    pack B n f+pack B n g = pack B n (fun i => f i+g i) := by
  simp only [pack,add_mul,sum_add_distrib]

private theorem narrow_eq (t : FaceTable) (xs : List Key) (pos : Bool) (first len : ℕ) :
    AngleSum.narrow t xs pos first len = pack (2^200) len (fun i => digit t xs pos (N-(first+len)+i)) := by
  induction xs with
  | nil => simp [AngleSum.narrow,digit,pack]
  | cons a xs ih =>
    have h : extract 200 (N-(first+len)) len (column t pos a) =
        pack (2^200) len (fun i => get 200 (column t pos a) (N-(first+len)+i)) := by
      rw [extract,lowField_pack]
      congr 1
      funext i
      exact get_shiftRight _ _ _ _
    unfold AngleSum.narrow digit at ih ⊢
    simp only [List.map_cons,List.sum_cons,ih,h,mul_pack,add_pack]

private theorem one_lt {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (pos : Bool) (a : Key) {i : ℕ} (hi : i<N) : get 200 (column t pos a) i < 2^194 := by
  cases pos
  · exact (by simpa only [column,Bool.false_eq_true,ite_false,ht] using
      (MergedAngles.angularDigits a.1 a.2.1 a.2.2 hi).2)
  · exact (by simpa only [column,ite_true,ht] using (MergedAngles.angularDigits a.1 a.2.1 a.2.2 hi).1)

private theorem digit_bound {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (xs : List Key) (pos : Bool) {i : ℕ} (hi : i<N) :
    digit t xs pos i ≤ strideSum xs * 2^194 := by
  induction xs with
  | nil => simp [digit,strideSum]
  | cons a xs ih =>
    simp only [digit,strideSum,List.map_cons,List.sum_cons,add_mul] at ih ⊢
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (one_lt ht pos a hi).le) ih

private theorem pairsLength (j : ℕ) : (pairs j).length≤2 := by
  by_cases h : j<53
  · exact (show ∀ k : Fin 53, (pairs k).length≤2 by decide +kernel) ⟨j,h⟩
  · rw [pairs,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by
      rw [show pairTable.length=53 by decide]; omega)]
    decide

private theorem stride_le_length (xs : List Key) : strideSum xs≤2*xs.length := by
  induction xs with
  | nil => simp [strideSum]
  | cons a xs ih =>
    simp only [strideSum,List.map_cons,List.sum_cons,List.length_cons,mul_add,mul_one] at ih ⊢
    have ha := stride_le a.2
    omega

theorem keys_max (b : Fin 6) (y : ℕ) : strideSum (keys b y)≤8 := by
  have ht := pairsLength (y/4)
  have hl : (keys b y).length ≤ 4 := by
    unfold keys
    split <;> simp only [List.length_append,List.length_map,List.length_nil] <;> omega
  exact ((stride_le_length _).trans (Nat.mul_le_mul_left 2 hl)).trans (by decide)


def positive (t : FaceTable) (b : Fin 6) (u y first n : ℕ) (z : Factor) :=
  let keys := AngleSum.keys b y
  prod n u (enc u n (AngleSum.narrow t keys true first n)
    (AngleSum.narrow t keys false first n)) z

set_option maxHeartbeats 1000000 in
theorem angular {t : FaceTable} (ht : ∀ s u v, t s u v = fullSigns s u v)
    {b : Fin 6} {y first n u c d f : ℕ} {x : ℕ → ℕ} {z : Factor}
    (h : first+n≤N) (hu : u ≤ 197) (hl : 99 ≤ u) (hc : c + u = 108 + f)
    (hz : FactorSpec n d u z x) :
    WeightSound 200 c n (fun i => (x (n-1-i.val):ℝ)/2^(d+f) *
      (List.map (angle (first+i.val)) (keys b y)).sum)
      (weights n (positive t b u y first n z) z) := by
  let D (pos : Bool) (i : ℕ) := digit t (keys b y) pos (N-(first+n)+i)
  have hlen : n ≤ 2^17 := (Nat.le_add_left ..).trans (h.trans (by decide))
  have hd (pos : Bool) (i : ℕ) (hi : i<n) : D pos i ≤ 2^197 :=
    (digit_bound ht (keys b y) pos (by omega)).trans
      ((Nat.mul_le_mul_right _ (keys_max b y)).trans (by decide))
  have htight (pos : Bool) (i : ℕ) (hi : i<n) : D pos i < 2^200 :=
    (hd pos i hi).trans_lt (by decide)
  simp only [positive,narrow_eq]
  apply weights_sound (a:=D true) (b:=D false) hlen hu hl hc hz (hd true) (hd false)
  intro i
  have hi : n-1-i.val<n := by have := i.isLt; omega
  have hw := (weight_sound ht (keys b y) h (keys_room b y)).above i
  simp only [weightAt,AngleSum.weight,wide,get_widen (by decide : 200≤lanes)
    (by decide : 0<lanes) Nat.lt_log2_self.le hi,narrow_eq] at hw
  change _ ≤ ((get 200 (pack (2^200) n (D true)) (n-1-i.val):ℝ)-
    get 200 (pack (2^200) n (D false)) (n-1-i.val))/2^108 at hw
  rw [get_pack hi _ (htight true),get_pack hi _ (htight false)] at hw
  exact hw

def digits (b : Fin 6) (y : ℕ) :=
  (if b.val=0 then [151,159,168,175,180,185,188,188,188,184,189,185,188,189,178,187,188,180,187,184,185,169,179,188,188,183,187,188,174,183,187,188,178,179,158,169,176,188,184,188,189,171,175,176,164,178,183,184,169,186,188,169,188]
   else [150,158,167,174,179,184,187,187,187,183,188,184,187,188,177,186,187,179,186,183,184,168,178,187,187,182,186,187,173,182,186,187,177,178,157,168,175,187,183,187,188,170,174,175,163,177,182,183,168,185,187,168,187] : List ℕ).getD (y/4) 197

structure Line where
  bits : ℕ
  offset : ℕ
  coeffs : ℕ

def shorten (n u m x : ℕ) : Line :=
  let t := min (197-u) (m-u)
  let c := 2^(197-u) - 2^t
  let r := DickmanNat.rep 200 n * c
  let a := x-r
  if r ≤ x ∧ a = lowField 200 n a ∧ fitsWord 200 n (t+1) a = true then
    ⟨t+1,c,a⟩
  else ⟨199-u,0,x⟩

def GoodLine (n u x : ℕ) (d : Line) : Prop :=
  d.bits ≤ u+1 ∧ (∀ i<n, get 200 d.coeffs i < 2^d.bits) ∧
    ∀ i<n, get 200 x i = get 200 d.coeffs i + d.offset

private theorem offset_line {n u x a t c : ℕ} (hl : 99 ≤ u)
    (ht : t ≤ 197-u) (hc : c ≤ 2^(197-u))
    (he : a+DickmanNat.rep 200 n*c = x)
    (hlo : a = lowField 200 n a) (hf : fitsWord 200 n (t+1) a = true) :
    GoodLine n u x ⟨t+1,c,a⟩ := by
  have ha := fitsWord_lt (by decide) (by omega) hf
  have e : x = pack (2^200) n (fun i => get 200 a i + c) := by
    rw [lowField_pack] at hlo
    rw [← he,rep_const (by decide)]
    exact (congrArg (· + pack (2^200) n (fun _ => c)) hlo).trans (pack_additive _ _ _ _)
  have hcap (i : ℕ) (hi : i<n) : get 200 a i + c < 2^200 := by
    have ha' : get 200 a i < 2^99 := (ha i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hc' : c ≤ 2^98 := hc.trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  refine ⟨by change t+1 ≤ u+1; omega,ha,?_⟩
  intro i hi
  rw [e,get_pack hi _ hcap]

theorem shorten_good {n u m x : ℕ} (hl : 99 ≤ u)
    (hx : ∀ i<n, get 200 x i < 2^(199-u)) : GoodLine n u x (shorten n u m x) := by
  unfold shorten
  dsimp only
  split
  · rename_i h
    exact offset_line hl (min_le_left ..) (Nat.sub_le ..)
      (Nat.sub_add_cancel h.1) h.2.1 h.2.2
  · exact ⟨by change 199-u ≤ u+1; omega,hx,fun _ _ => rfl⟩

def applyLine (n u : ℕ) (d : Line) (y : ℕ) :=
  mixedHadamard 200 n d.bits (u+1) (lowField 200 n d.coeffs) y + lowField 200 n y * d.offset

theorem applyLine_eq {n k u x x' y : ℕ} {d : Line} (hk : n ≤ k)
    (hu : u ≤ 197) (hl : 99 ≤ u) (h : GoodLine k u x d)
    (hs : ∀ i<n, get 200 x' i = get 200 x i)
    (hx : ∀ i<n, get 200 x' i < 2^(199-u)) (hy : ∀ i<n, get 200 y i < 2^(u+1)) :
    applyLine n u d y = mixedHadamard 200 n (199-u) (u+1) x' y := by
  have ha (i : ℕ) (hi : i<n) : get 200 (lowField 200 n d.coeffs) i < 2^d.bits := by
    rw [get_lowField _ _ hi]
    exact h.2.1 _ (hi.trans_le hk)
  rw [applyLine,mixedHadamard_eq (by omega) h.1 ha hy,
    lowField_pack 200 n y,pack_scalar,pack_additive,mixedHadamard_eq (by omega) (by omega) hx hy]
  unfold pack
  apply sum_congr rfl
  intro i hi
  have hj := mem_range.mp hi
  dsimp only
  rw [hs _ hj,h.2.2 _ (hj.trans_le hk),get_lowField _ _ hj]
  ring

def encoded (t : FaceTable) (b : Fin 6) (u y first n : ℕ) :=
  let keys := AngleSum.keys b y
  enc u n (AngleSum.narrow t keys true first n)
    (AngleSum.narrow t keys false first n)

def linesOf (t : FaceTable) (b : Fin 6) (u len j : ℕ) :=
  shorten len u (digits b (4*j)) (encoded t b u (4*j) 0 len)

def fromLine (u : ℕ) (ls : ℕ → ℕ → Line) (y first n : ℕ) (z : Factor) :=
  applyLine n u (ls (first+n) (y/4)) z.pos

theorem encoded_spec {t : FaceTable} (ht : ∀ s u v, t s u v = fullSigns s u v)
    {b : Fin 6} {y first n u : ℕ} (h : first+n≤N) (hu : u ≤ 197)
    (i : ℕ) (hi : i<n) :
    get 200 (encoded t b u y first n) i =
      code u (digit t (keys b y) true (N-(first+n)+i))
        (digit t (keys b y) false (N-(first+n)+i)) ∧
    get 200 (encoded t b u y first n) i < 2^(199-u) := by
  have hd (pos : Bool) (j : ℕ) (hj : j<n) :
      digit t (keys b y) pos (N-(first+n)+j) ≤ 2^197 :=
    (digit_bound ht (keys b y) pos (by omega)).trans
      ((Nat.mul_le_mul_right _ (keys_max b y)).trans (by decide))
  simp only [encoded,narrow_eq]
  rw [enc_digit hu (hd true) (hd false) hi]
  exact ⟨rfl,code_bound hu (hd true i hi)⟩

theorem fromLine_eq {t : FaceTable} (ht : ∀ s u v, t s u v = fullSigns s u v)
    {b : Fin 6} {y first n u : ℕ} {z : Factor}
    (h : first+n≤N) (hu : u≤197) (hl : 99≤u)
    (hy : ∀ i<n, get 200 z.pos i < 2^(u+1)) :
    fromLine u (linesOf t b u) y first n z = positive t b u y first n z := by
  have hh : 0+(first+n)≤N := by omega
  have e1 := encoded_spec (b:=b) (y:=y) ht h hu
  have e2 := encoded_spec (b:=b) (y:=4*(y/4)) ht hh hu
  refine applyLine_eq (x:=encoded t b u (4*(y/4)) 0 (first+n))
    (x':=encoded t b u y first n) (Nat.le_add_left ..) hu hl
    (shorten_good hl (fun i hi => (e2 i hi).2)) ?_ (fun i hi => (e1 i hi).2) hy
  intro i hi
  rw [(e1 i hi).1,(e2 i (by omega)).1,zero_add]
  simp only [keys,Nat.mul_div_cancel_left _ (by decide : 0<4)]

end
end Outer186

/-
SPDX-License-Identifier: Apache-2.0
Blocked form of the GridCore projection by yiffyi.
d03234d8a7495217b2e3fccba57e0a33779c804a
Filter kernel by yiffyi, 1863941bce5870af51bad59cdd9cef7590358eb3
-/

namespace Outer186
open Physical186 PackedNat Coarse SourceCertificate

noncomputable section
open PrimeGap186
open Polynomial
open Finset

/- Each operand digit has width 200. The fourth kernel has column mass at most
2^304. After subtraction, the product fits in a signed field of width 512.
The sample is taken into the original width-640 format and its bias restored. -/
def widenShort (k n x : ℕ) :=
  byBlock 200 512 (2^k) n (widen 200 512 k (2^k)) x

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1800000 in
theorem widenShort_eq (k : ℕ) {n : ℕ} (hn : 0<n) (x : ℕ) :
    widenShort k n x = widen 200 512 (n.log2+1) n x := by
  rw [widenShort,widen_eq (by decide) (by decide) Nat.lt_log2_self.le]
  exact byBlock_eq (g:=id) hn (Nat.two_pow_pos _) rfl
    (fun _ => widen_eq (by decide) (by decide) le_rfl) x

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1800000 in
theorem laneMask {w u k i : ℕ} (hu : 0 < u) (hw : w ≤ u) (hi : i<2^k) :
    get u (gapMask w u k) i = 2^w-1 := by
  rw [gapMask_eq _ hu,DickmanNat.rep_eq_pack hu,DickmanNat.pack_eq_packedNat,
    Nat.shiftLeft_eq,one_mul]
  exact get_pack hi _ (fun _ _ => (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
    (Nat.pow_le_pow_right (by decide) hw))

theorem rowMask {w u W k : ℕ} (hu : 0 < u) (hw : w ≤ W) (hW : W ≤ u) (x : ℕ) :
    resize u W k (2^k) (x &&& gapMask w u k) =
    pack (2^W) (2^k) (fun i => get u x i % 2^w) := by
  have h (i : ℕ) (hi : i<2^k) :
      get u (x &&& gapMask w u k) i = get u x i % 2^w := by
    rw [get_land,laneMask hu (hw.trans hW) hi,Nat.and_two_pow_sub_one_eq_mod]
  rw [resize_eq hW le_rfl
    (fun i hi => (h i hi).trans_lt ((Nat.mod_lt _ (Nat.two_pow_pos w)).trans_le
      (Nat.pow_le_pow_right (by decide) hw))),pack,pack]
  exact sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

def sampled (first len x : ℕ) :=
  byBlock 8192 640 (2^9) len (fun a => resize 8192 640 9 (2^9) (a &&& gapMask 512 8192 9))
    (x >>> (512*first))

def allowance : ℕ := 2^639 - 2^511

def rebias (len v : ℕ) := v + DickmanNat.rep 640 len * allowance

theorem sample_add {w W stride first len x i a k : ℕ}
    (hw : 0 < w) (hs : 0 < stride) (hwW : w ≤ W) (hW : W ≤ w*stride)
    (ha : 2^w+a ≤ 2^W) (hi : i<len) :
    get W (byBlock (w*stride) W (2^k) len
      (fun z => resize (w*stride) W k (2^k) (z &&& gapMask w (w*stride) k))
      (x >>> (w*first)) + DickmanNat.rep W len * a) i = get w x (first+stride*i) + a := by
  have hn := (Nat.zero_le i).trans_lt hi
  have hf (z : ℕ) : z % 2^w + a < 2^W :=
    lt_of_lt_of_le (Nat.add_lt_add_right (Nat.mod_lt _ (Nat.two_pow_pos w)) _) ha
  rw [byBlock_eq (g:=fun x => x % 2^w) hn (Nat.two_pow_pos _) (Nat.zero_mod _)
      (rowMask (Nat.mul_pos hw hs) hwW hW),DickmanNat.rep_eq_pack (hw.trans_le hwW),
    DickmanNat.pack_eq_packedNat,pack_additive,get_pack hi _ (fun _ _ => hf _),
    get_eq_div_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (hwW.trans hW)),
    ← pow_mul,Nat.mul_assoc,pow_mul,← get_eq_div_mod,get_shiftRight]

theorem sampled_digit {first len x i : ℕ} (hi : i<len) :
    get 640 (rebias len (sampled first len x)) i =
      get 512 x (first+16*i) + allowance :=
  sample_add (w:=512) (W:=640) (stride:=16) (first:=first) (x:=x) (a:=allowance) (k:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) hi

def priceNumer (w b n p q : ℕ) :=
  let k := integerKernel4Value (2^w)
  pricePackedMul w (n+1200) b (widen 200 w (n.log2+1) n p)
    (widen 200 w (n.log2+1) n q) k.toNat (-k).toNat

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1800000 in
theorem priceDigit {n w b p q j : ℕ} (hn : 0<n) (hw : 200≤w)
    (hl : 2^505 ≤ b) (hu : b+2^505 < 2^w) (hj : j<n+1200) :
    (get w (priceNumer w b n p q) j:ℤ) = b+
      (finiteColumn n (fun i => (get 200 p i:ℤ)-get 200 q i) * kernelNumerPoly4).coeff j := by
  let a := finiteColumn n (fun i => (get 200 p i:ℤ)-get 200 q i)
  have hw' : 0<w := by omega
  have hlen : n≤2^(n.log2+1) := Nat.lt_log2_self.le
  have ha : a.eval (2^w) = (widen 200 w (n.log2+1) n p:ℤ)-widen 200 w (n.log2+1) n q := by
    rw [show a = finiteColumn n _ from rfl,finiteColumn_signed_eval,widen_eq hw hw' hlen,
      widen_eq hw hw' hlen]
  have hk : kernelNumerPoly4.eval (2^w) =
      ((integerKernel4Value (2^w)).toNat:ℤ)-(-integerKernel4Value (2^w)).toNat := by
    rw [Int.toNat_sub_toNat_neg,integerKernel4Value_eval]
  have hdegree : ∀ i≥n+1200,(a*kernelNumerPoly4).coeff i=0 := by
    have hA : a.natDegree≤n-1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro i h
      rw [finiteColumn_coeff,ite_eq_right (by omega : ¬i<n)]
    have h := natDegree_mul_le.trans (Nat.add_le_add hA kernelNumerPoly4_degree)
    exact fun _ _ => coeff_eq_zero_of_natDegree_lt (by omega)
  have hcap (i : ℕ) : ((a*kernelNumerPoly4).coeff i).natAbs ≤ 2^505 := by
    have ha' (t : ℕ) : (a.coeff t).natAbs ≤ 2^201 := by
      rw [finiteColumn_coeff]
      split
      · have hp := get_lt 200 p t
        have hq := get_lt 200 q t
        omega
      · exact Nat.zero_le _
    exact (coeffMulBound a kernelNumerPoly4 ha' i).trans <|
      (Nat.mul_le_mul_left _ kernel4Mass).trans (by rw [←pow_add])
  have hb (i : ℕ) : 0≤(b:ℤ)+(a*kernelNumerPoly4).coeff i := by
    have h := hcap i
    omega
  have hf (i : ℕ) : (b:ℤ)+(a*kernelNumerPoly4).coeff i < (2:ℤ)^w := by
    have h := hcap i
    have hh : (↑(b+2^505:ℕ):ℤ) < 2^w := by exact_mod_cast hu
    omega
  exact pricePackedMul_get hw' a kernelNumerPoly4 _ _ _ _ ha hk hdegree
    (fun i _ => hb i) (fun i _ => hf i) hj

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1800000 in
theorem restorePrice {n p q j : ℕ} (hn : 0<n) (hj : j<n+1200) :
    get 512 (priceNumer 512 (1 <<< 511) n p q) j + allowance =
      get 640 (priceNumer 640 (2^339*2^300) n p q) j := by
  have lo := priceDigit (p:=p) (q:=q) hn (by decide : 200≤512)
    (by decide +kernel : 2^505 ≤ (1 <<< 511)) (by decide +kernel) hj
  have hi := priceDigit (p:=p) (q:=q) hn (by decide : 200≤640)
    (by decide +kernel : 2^505 ≤ 2^339*2^300) (by decide +kernel) hj
  have he : (1 <<< 511 : ℕ)+allowance = 2^339*2^300 := by decide +kernel
  omega

def project (n first len p q : ℕ) :=
  let t := integerKernel4Value (2^512)
  divideDigits 640 300 len (rebias len (sampled first len
    (pricePackedMul 512 (n+1200) (1 <<< 511) (widenShort 13 n p) q t.toNat (-t).toNat)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1800000 in
theorem project_get {n first len p q r i : ℕ} (hn : 0<n)
    (hq : q = widen 200 512 (n.log2+1) n r) (hi : i<len) (hj : first+16*i<n+1200) :
    get 640 (project n first len p q) i = get 640 (project16 200 n first len p r) i := by
  simp only [project,hq,widenShort_eq 13 hn,project16,projectPrice,divideDigits,
    get_rounded (by decide : 0 < 640) (by decide : 300 ≤ 640) hi,
    sampled_digit hi,pickStride_get (by decide : 0 < 640) (by decide : 0 < 16) hi]
  exact congrArg (fun x : ℕ => x / 2^300) (restorePrice (p:=p) (q:=r) hn hj)

end

def amount (n p : ℕ) (z : Factor) : SignedWeight :=
  ⟨p,z.neg,digitSum 512 (widenShort 13 n p),digitSum 512 z.expanded,2^200⟩

theorem amount_eq {n : ℕ} (hn : 0<n) (p : ℕ) (z : Factor) :
    amount n p z = weights n p z := by
  simp only [amount,widenShort_eq 13 hn,weights]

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

open Finset Coarse

theorem strip_pack {p n w : ℕ} {f g : ℕ → ℕ} (hp : p ≤ n)
    (hz : ∀ i<p, f i = 0) (hs : ∀ i<n-p, g i=f (p+i)) :
    pack (2^w) (n-p) g <<< (w*p) = pack (2^w) n f := by
  have e := pack_append (2^w) p (n-p) f
  rw [Nat.add_sub_of_le hp] at e
  have hl : pack (2^w) p f = 0 := by
    unfold pack
    apply sum_eq_zero
    intro i hi
    rw [hz i (mem_range.mp hi),zero_mul]
  rw [Nat.shiftLeft_eq,e,hl,zero_add,pow_mul,mul_comm]
  apply congrArg ((2^w)^p * ·)
  unfold pack
  exact sum_congr rfl (fun i hi => by rw [hs i (mem_range.mp hi)])

theorem prefix0 {w x p : ℕ} (hx : lowField w p x = 0) (i : ℕ) (hi : i<p) :
    get w x i = 0 := by
  rw [← get_lowField _ _ hi,hx, PackedNat.get,Nat.zero_shiftRight,Nat.zero_and]

theorem line_pack {n u : ℕ} {d : Line} {y : ℕ} (hu : u ≤ 197) (hd : d.bits ≤ u+1)
    (hx : ∀ i<n, get 200 d.coeffs i < 2^d.bits) (hy : ∀ i<n, get 200 y i < 2^(u+1)) :
    applyLine n u d y =
      pack (2^200) n (fun i => (get 200 d.coeffs i + d.offset) * get 200 y i) := by
  have ha (i : ℕ) (hi : i<n) : get 200 (lowField 200 n d.coeffs) i < 2^d.bits := by
    rw [get_lowField _ _ hi]
    exact hx i hi
  rw [applyLine,mixedHadamard_eq (by omega) hd ha hy,lowField_pack 200 n y,
    pack_scalar,pack_additive]
  unfold pack
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [get_lowField _ _ (mem_range.mp hi)]
  ring

def cutLine (n u p : ℕ) (d : Line) (y : ℕ) :=
  if 0<p ∧ p<n ∧ lowField 200 p y=0 then
    applyLine (n-p) u {d with coeffs := span 200 p d.coeffs} (span 200 p y) <<< (200*p)
  else applyLine n u d y

theorem cutLine_eq {n u p : ℕ} {d : Line} {y : ℕ} (hu : u ≤ 197) (hd : d.bits ≤ u+1)
    (hx : ∀ i<n, get 200 d.coeffs i < 2^d.bits) (hy : ∀ i<n, get 200 y i < 2^(u+1)) :
    cutLine n u p d y = applyLine n u d y := by
  rw [cutLine]
  split
  · rename_i h
    have ha (i : ℕ) (hi : i<n-p) :
        get 200 ({d with coeffs := span 200 p d.coeffs} : Line).coeffs i < 2^d.bits := by
      rw [get_span]
      exact hx _ (by omega)
    have hb (i : ℕ) (hi : i<n-p) : get 200 (span 200 p y) i < 2^(u+1) := by
      rw [get_span]
      exact hy _ (by omega)
    rw [line_pack (d:={d with coeffs := span 200 p d.coeffs}) hu hd ha hb,line_pack hu hd hx hy]
    apply strip_pack h.2.1.le
    · intro i hi
      rw [prefix0 h.2.2 i hi,mul_zero]
    · intro i _
      simp only [get_span]
  · rfl

def projected (u p : ℕ) (ls : ℕ → ℕ → Line) (y first n : ℕ) (z : Factor) :=
  cutLine n u p (ls (first+n) (y/4)) z.pos

theorem projected_eq {t : FaceTable} (ht : ∀ s u v, t s u v = fullSigns s u v)
    {b : Fin 6} {y first n u p : ℕ} {z : Factor}
    (h : first+n≤N) (hu : u≤197) (hl : 99≤u)
    (hy : ∀ i<n, get 200 z.pos i < 2^(u+1)) :
    projected u p (linesOf t b u) y first n z = positive t b u y first n z := by
  have hh : 0+(first+n)≤N := by omega
  have e2 := encoded_spec (b:=b) (y:=4*(y/4)) ht hh hu
  have hg : GoodLine (first+n) u (encoded t b u (4*(y/4)) 0 (first+n))
      (linesOf t b u (first+n) (y/4)) := shorten_good hl (fun i hi => (e2 i hi).2)
  rw [projected,cutLine_eq hu hg.1 (fun i hi => hg.2.1 i (by omega)) hy]
  exact fromLine_eq ht h hu hl hy

def cutExpand (k n p x : ℕ) :=
  if 0<p ∧ p<n ∧ lowField 200 p x=0 then
    widenShort k (n-p) (span 200 p x) <<< (512*p)
  else widenShort k n x

theorem cutExpand_eq (k n p x : ℕ) : cutExpand k n p x = widenShort k n x := by
  rw [cutExpand]
  split
  · rename_i h
    rw [widenShort_eq k (by omega : 0<n-p),widenShort_eq k (by omega : 0<n),
      widen_eq (by decide) (by decide) Nat.lt_log2_self.le,
      widen_eq (by decide) (by decide) Nat.lt_log2_self.le]
    exact strip_pack h.2.1.le (prefix0 h.2.2) (fun i _ => get_span _ _ _ _)
  · rfl

end
end Outer186

/-
SPDX-License-Identifier: Apache-2.0
The coarse price estimate and rate interface are adapted from yiffyi,
GridCheck and GridRateCore, ea08ef071faebd2412afb4c9b7c6276974c8a92d,
and SourceReaders, d03234d8a7495217b2e3fccba57e0a33779c804a.
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat Coarse SourceCertificate
open SourceCertificate.Symbols Polynomial
noncomputable section


def cutMul (k len p q s t : ℕ) : ℕ :=
  let a := p >>> (512*k)
  let b := q >>> (512*k)
  if 0<k ∧ a <<< (512*k) = p ∧ b <<< (512*k) = q then
    (((((a:ℤ)-b)*((s:ℤ)-t)) <<< (512*k : ℕ)) +
      ((1 <<< 511:ℕ):ℤ) * DickmanNat.rep 512 len).toNat
  else pricePackedMul 512 len (1 <<< 511) p q s t

private theorem priceShift {k len a b p q s t : ℕ}
    (hp : a <<< (512*k) = p) (hq : b <<< (512*k) = q) :
    (((((a:ℤ)-b)*((s:ℤ)-t)) <<< (512*k : ℕ)) +
      ((1 <<< 511:ℕ):ℤ) * DickmanNat.rep 512 len).toNat =
        pricePackedMul 512 len (1 <<< 511) p q s t := by
  rw [← hp,← hq,pricePackedMul,Int.shiftLeft_eq,Nat.shiftLeft_eq a,Nat.shiftLeft_eq b]
  push_cast
  congr 1
  ring

theorem cutMul_eq (k len p q s t : ℕ) :
    cutMul k len p q s t = pricePackedMul 512 len (1 <<< 511) p q s t := by
  dsimp only [cutMul]
  split
  · next h => exact priceShift h.2.1 h.2.2
  · rfl

/- Masks for repeated 200 to 512 bit expansion and stride sixteen sampling.
The two small steps are identified with the general PackedNat operations. -/
namespace Window

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collecting : {v : ℕ // v = gapMask 512 8192 9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def kernelVal : {v : ℤ // v = integerKernel4Value (↑(1 <<< 512:ℕ))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

theorem lane_eq : ((1 <<< 512 : ℕ):ℤ) = (2:ℤ)^512 := by decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter12Mask : {v : ℕ // v = gapMask 819200 2097152 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter12 : Scatter.Expand 1 819200 2097152 :=
  Scatter.Expand.next 0 819200 2097152 scatter12Mask (by decide +kernel) (Scatter.Expand.stop 1638400 4194304)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter11Mask : {v : ℕ // v = gapMask 409600 1048576 2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter11 : Scatter.Expand 2 409600 1048576 :=
  Scatter.Expand.next 1 409600 1048576 scatter11Mask (by decide +kernel) scatter12

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter10Mask : {v : ℕ // v = gapMask 204800 524288 3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter10 : Scatter.Expand 3 204800 524288 :=
  Scatter.Expand.next 2 204800 524288 scatter10Mask (by decide +kernel) scatter11

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter9Mask : {v : ℕ // v = gapMask 102400 262144 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter9 : Scatter.Expand 4 102400 262144 :=
  Scatter.Expand.next 3 102400 262144 scatter9Mask (by decide +kernel) scatter10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter8Mask : {v : ℕ // v = gapMask 51200 131072 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter8 : Scatter.Expand 5 51200 131072 :=
  Scatter.Expand.next 4 51200 131072 scatter8Mask (by decide +kernel) scatter9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter7Mask : {v : ℕ // v = gapMask 25600 65536 6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter7 : Scatter.Expand 6 25600 65536 :=
  Scatter.Expand.next 5 25600 65536 scatter7Mask (by decide +kernel) scatter8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter6Mask : {v : ℕ // v = gapMask 12800 32768 7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter6 : Scatter.Expand 7 12800 32768 :=
  Scatter.Expand.next 6 12800 32768 scatter6Mask (by decide +kernel) scatter7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter5Mask : {v : ℕ // v = gapMask 6400 16384 8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter5 : Scatter.Expand 8 6400 16384 :=
  Scatter.Expand.next 7 6400 16384 scatter5Mask (by decide +kernel) scatter6

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter4Mask : {v : ℕ // v = gapMask 3200 8192 9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter4 : Scatter.Expand 9 3200 8192 :=
  Scatter.Expand.next 8 3200 8192 scatter4Mask (by decide +kernel) scatter5

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter3Mask : {v : ℕ // v = gapMask 1600 4096 10} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter3 : Scatter.Expand 10 1600 4096 :=
  Scatter.Expand.next 9 1600 4096 scatter3Mask (by decide +kernel) scatter4

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter2Mask : {v : ℕ // v = gapMask 800 2048 11} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter2 : Scatter.Expand 11 800 2048 :=
  Scatter.Expand.next 10 800 2048 scatter2Mask (by decide +kernel) scatter3

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter1Mask : {v : ℕ // v = gapMask 400 1024 12} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter1 : Scatter.Expand 12 400 1024 :=
  Scatter.Expand.next 11 400 1024 scatter1Mask (by decide +kernel) scatter2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter0Mask : {v : ℕ // v = gapMask 200 512 13} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def scatter0 : Scatter.Expand 13 200 512 :=
  Scatter.Expand.next 12 200 512 scatter0Mask (by decide +kernel) scatter1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits8Mask : {v : ℕ // v = gapMask 327680 4194304 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits8 : Scatter.Collect 1 2097152 163840 :=
  Scatter.Collect.next 0 2097152 163840 sampleBits8Mask (by decide +kernel) (Scatter.Collect.stop 4194304 327680)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits7Mask : {v : ℕ // v = gapMask 163840 2097152 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits7 : Scatter.Collect 2 1048576 81920 :=
  Scatter.Collect.next 1 1048576 81920 sampleBits7Mask (by decide +kernel) sampleBits8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits6Mask : {v : ℕ // v = gapMask 81920 1048576 2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits6 : Scatter.Collect 3 524288 40960 :=
  Scatter.Collect.next 2 524288 40960 sampleBits6Mask (by decide +kernel) sampleBits7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits5Mask : {v : ℕ // v = gapMask 40960 524288 3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits5 : Scatter.Collect 4 262144 20480 :=
  Scatter.Collect.next 3 262144 20480 sampleBits5Mask (by decide +kernel) sampleBits6

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits4Mask : {v : ℕ // v = gapMask 20480 262144 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits4 : Scatter.Collect 5 131072 10240 :=
  Scatter.Collect.next 4 131072 10240 sampleBits4Mask (by decide +kernel) sampleBits5

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits3Mask : {v : ℕ // v = gapMask 10240 131072 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits3 : Scatter.Collect 6 65536 5120 :=
  Scatter.Collect.next 5 65536 5120 sampleBits3Mask (by decide +kernel) sampleBits4

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits2Mask : {v : ℕ // v = gapMask 5120 65536 6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits2 : Scatter.Collect 7 32768 2560 :=
  Scatter.Collect.next 6 32768 2560 sampleBits2Mask (by decide +kernel) sampleBits3

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits1Mask : {v : ℕ // v = gapMask 2560 32768 7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits1 : Scatter.Collect 8 16384 1280 :=
  Scatter.Collect.next 7 16384 1280 sampleBits1Mask (by decide +kernel) sampleBits2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits0Mask : {v : ℕ // v = gapMask 1280 16384 8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def sampleBits0 : Scatter.Collect 9 8192 640 :=
  Scatter.Collect.next 8 8192 640 sampleBits0Mask (by decide +kernel) sampleBits1

def expand (n x : ℕ) :=
  byBlock 200 512 (2^13) n (fun a => scatter0.run (lowField 200 (2^13) a)) x

theorem expand_eq (n x : ℕ) : expand n x = widenShort 13 n x := by
  simp only [expand,Scatter.Expand.write,widenShort]

def takeEvery (first len x : ℕ) :=
  byBlock 8192 640 (2^9) len (fun a => sampleBits0.run (lowField 8192 (2^9) (a &&& collecting.val)))
    (x >>> (512*first))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1800000 in
theorem takeEvery_eq (first len x : ℕ) : takeEvery first len x = sampled first len x := by
  have h : collecting.val &&& gapMask 640 8192 9 = collecting.val := by decide +kernel
  have hl (a : ℕ) : sampleBits0.run (lowField 8192 (2^9) (a &&& collecting.val)) =
      resize 8192 640 9 (2^9) (a &&& gapMask 512 8192 9) := by
    rw [sampleBits0.correct _ (by rw [lowField,Nat.and_right_comm,Nat.and_assoc a,h]),collecting.property]
    rfl
  simp only [takeEvery,hl,sampled]

def applyBlocks (w W : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => f x
  | k+1, n, x =>
    if n = 1 then f x else
    let l := n/2
    append W l (applyBlocks w W f k l (lowField w l x))
      (applyBlocks w W f k (n-l) (x >>> (w*l)))

def blocks (w W b n mask : ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  let m := (n+b-1)/b
  applyBlocks (w*b) (W*b) (fun z => f (z &&& mask)) (m.log2+1) m (lowField w n x)

theorem applyBlocks_eq (w W : ℕ) (f : ℕ → ℕ)
    (h : ∀ x, f (get w x 0) = f x) (k n j x : ℕ) :
    applyBlocks w W f k n x = mapFields w W (fun _ => f) k n j x := by
  induction k generalizing n j x with
  | zero => rw [applyBlocks,mapFields,h]
  | succ k ih =>
    rw [applyBlocks,mapFields]
    split
    · rw [h]
    · dsimp only
      rw [ih _ j, ih _ (j+n/2)]

theorem blocks_eq (w W b n mask : ℕ) (f : ℕ → ℕ) (x : ℕ)
    (hm : mask &&& ((1 <<< (w*b))-1) = mask) :
    blocks w W b n mask f x = byBlock w W b n
      (fun a => f (lowField w b (a &&& mask))) x := by
  have h1 (a : ℕ) : lowField w b (a &&& mask) = a &&& mask := by
    rw [lowField,Nat.and_assoc,hm]
  simp only [blocks,byBlock,h1]
  apply applyBlocks_eq
  intro a
  rw [get_eq_div_mod,pow_zero,Nat.div_one,← Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_right_comm,Nat.and_assoc,← show 1 <<< (w*b) = (2:ℕ)^(w*b) by rw [Nat.shiftLeft_eq,one_mul], hm]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def lowBits : {v : ℕ // v = (1 <<< (200*(2^13))) - 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def accelerated (n x : ℕ) :=
  blocks 200 512 (2^13) n lowBits.val scatter0.run x

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1800000 in
theorem accelerated_eq (n x : ℕ) : accelerated n x = expand n x := by
  rw [accelerated,blocks_eq _ _ _ _ _ _ _ (by decide +kernel),expand]
  simp only [lowBits.property,lowField,Nat.and_assoc,Nat.and_self]

def gather (first len x : ℕ) :=
  blocks 8192 640 (2^9) len collecting.val sampleBits0.run (x >>> (512*first))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1800000 in
theorem gather_eq (first len x : ℕ) : gather first len x = takeEvery first len x := by
  rw [gather,blocks_eq _ _ _ _ _ _ _ (by decide +kernel),takeEvery]

def compact (n p x : ℕ) :=
  if 0<p ∧ p<n ∧ lowField 200 p x=0 then
    accelerated (n-p) (span 200 p x) <<< (512*p)
  else accelerated n x

theorem compact_eq (n p x : ℕ) : compact n p x = widenShort 13 n x := by
  rw [← cutExpand_eq 13 n p x]
  simp only [compact,cutExpand,accelerated_eq,expand_eq]

namespace ContractDigits

def contract (w W k : ℕ) (d : {v : ℕ // v = runMask w k}) (x : ℕ) :=
  (x &&& d.val) + (((x >>> w) &&& d.val) <<< W)

theorem contract_eq (w W k : ℕ) (d : {v : ℕ // v = runMask w k}) (x : ℕ) :
    contract w W k d x = narrowPairs w W k x := by
  simp only [contract,d.property,narrowPairs]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_13_0 : {v : ℕ // v = runMask 640 12} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_13_1 : {v : ℕ // v = runMask 1280 11} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_13_2 : {v : ℕ // v = runMask 2560 10} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_13_3 : {v : ℕ // v = runMask 5120 9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_13_4 : {v : ℕ // v = runMask 10240 8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_13_5 : {v : ℕ // v = runMask 20480 7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_13_6 : {v : ℕ // v = runMask 40960 6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_13_7 : {v : ℕ // v = runMask 81920 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_13_8 : {v : ℕ // v = runMask 163840 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_13_9 : {v : ℕ // v = runMask 327680 3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_13_10 : {v : ℕ // v = runMask 655360 2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_13_11 : {v : ℕ // v = runMask 1310720 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_13_12 : {v : ℕ // v = runMask 2621440 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_12_0 : {v : ℕ // v = runMask 640 11} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_12_1 : {v : ℕ // v = runMask 1280 10} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_12_2 : {v : ℕ // v = runMask 2560 9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_12_3 : {v : ℕ // v = runMask 5120 8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_12_4 : {v : ℕ // v = runMask 10240 7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_12_5 : {v : ℕ // v = runMask 20480 6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_12_6 : {v : ℕ // v = runMask 40960 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_12_7 : {v : ℕ // v = runMask 81920 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_12_8 : {v : ℕ // v = runMask 163840 3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_12_9 : {v : ℕ // v = runMask 327680 2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_12_10 : {v : ℕ // v = runMask 655360 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_12_11 : {v : ℕ // v = runMask 1310720 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_11_0 : {v : ℕ // v = runMask 640 10} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_11_1 : {v : ℕ // v = runMask 1280 9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_11_2 : {v : ℕ // v = runMask 2560 8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_11_3 : {v : ℕ // v = runMask 5120 7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_11_4 : {v : ℕ // v = runMask 10240 6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_11_5 : {v : ℕ // v = runMask 20480 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_11_6 : {v : ℕ // v = runMask 40960 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_11_7 : {v : ℕ // v = runMask 81920 3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_11_8 : {v : ℕ // v = runMask 163840 2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_11_9 : {v : ℕ // v = runMask 327680 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m640_11_10 : {v : ℕ // v = runMask 655360 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def compress640_592_13 (x : ℕ) :=
    contract 2621440 2424832 0 m640_13_12 (
    contract 1310720 1212416 1 m640_13_11 (
    contract 655360 606208 2 m640_13_10 (
    contract 327680 303104 3 m640_13_9 (
    contract 163840 151552 4 m640_13_8 (
    contract 81920 75776 5 m640_13_7 (
    contract 40960 37888 6 m640_13_6 (
    contract 20480 18944 7 m640_13_5 (
    contract 10240 9472 8 m640_13_4 (
    contract 5120 4736 9 m640_13_3 (
    contract 2560 2368 10 m640_13_2 (
    contract 1280 1184 11 m640_13_1 (
    contract 640 592 12 m640_13_0 (
    x)))))))))))))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem compress640_592_13_eq (x : ℕ) : compress640_592_13 x = narrow 13 640 592 x := by
  simp only [compress640_592_13,contract_eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def compress640_592_12 (x : ℕ) :=
    contract 1310720 1212416 0 m640_12_11 (
    contract 655360 606208 1 m640_12_10 (
    contract 327680 303104 2 m640_12_9 (
    contract 163840 151552 3 m640_12_8 (
    contract 81920 75776 4 m640_12_7 (
    contract 40960 37888 5 m640_12_6 (
    contract 20480 18944 6 m640_12_5 (
    contract 10240 9472 7 m640_12_4 (
    contract 5120 4736 8 m640_12_3 (
    contract 2560 2368 9 m640_12_2 (
    contract 1280 1184 10 m640_12_1 (
    contract 640 592 11 m640_12_0 (
    x))))))))))))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem compress640_592_12_eq (x : ℕ) : compress640_592_12 x = narrow 12 640 592 x := by
  simp only [compress640_592_12,contract_eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def compress640_592_11 (x : ℕ) :=
    contract 655360 606208 0 m640_11_10 (
    contract 327680 303104 1 m640_11_9 (
    contract 163840 151552 2 m640_11_8 (
    contract 81920 75776 3 m640_11_7 (
    contract 40960 37888 4 m640_11_6 (
    contract 20480 18944 5 m640_11_5 (
    contract 10240 9472 6 m640_11_4 (
    contract 5120 4736 7 m640_11_3 (
    contract 2560 2368 8 m640_11_2 (
    contract 1280 1184 9 m640_11_1 (
    contract 640 592 10 m640_11_0 (
    x)))))))))))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem compress640_592_11_eq (x : ℕ) : compress640_592_11 x = narrow 11 640 592 x := by
  simp only [compress640_592_11,contract_eq]
  rfl

end ContractDigits
open ContractDigits

def registerDigits (len word : ℕ) :=
  if len.log2+1=13 then compress640_592_13 (lowField 640 len word)
  else if len.log2+1=12 then compress640_592_12 (lowField 640 len word)
  else if len.log2+1=11 then compress640_592_11 (lowField 640 len word)
  else resize 640 blockWidth (len.log2+1) len word

theorem registerDigits_eq (len word : ℕ) :
    registerDigits len word = resize 640 blockWidth (len.log2+1) len word := by
  unfold registerDigits
  split
  · next h =>
    rw [resize,h,compress640_592_13_eq]
    rfl
  split
  · next h =>
    rw [resize,h,compress640_592_12_eq]
    rfl
  split
  · next h =>
    rw [resize,h,compress640_592_11_eq]
    rfl
  · rfl

def register (m n orig word : ℕ) :=
  let len := coarsePriceLength n orig
  let shift := blockWidth * priceGap m n orig
  let pos := registerDigits len word <<< shift
  let bias := broadcast len (2^339) <<< shift
  (pos+regRange m-bias) &&& regMask m

def dot (n orig m word : ℕ) (x : Column) : ℤ :=
  let p := register m n orig word
  (get blockWidth (p*x.packed+broadcast m half) (m-1):ℤ)-half

theorem dot_eq (n orig m word : ℕ) (x : Column) :
    dot n orig m word x = readPriceDot n orig m word x := by
  simp only [dot,register,registerDigits_eq,readPriceDot,priceRegisterWord]

end Window

def cutProject (k n first len p q : ℕ) :=
  let t := Window.kernelVal.val
  divideDigits 640 300 len (rebias len (Window.gather first len
    (cutMul k (n+1200) (Window.compact n k p) q t.toNat (-t).toNat)))

theorem cutProject_eq (k n first len p q : ℕ) :
    cutProject k n first len p q = project n first len p q := by
  simp only [cutProject,Window.kernelVal.property,Window.lane_eq,Window.gather_eq,Window.takeEvery_eq,Window.compact_eq,cutMul_eq,project]

namespace Window

def stepDigit (w j x : ℕ) := lowField w j x + (x >>> (w*j))

theorem stepDigit_eq (w j x : ℕ) :
    digitSum w (stepDigit w j x) = digitSum w x := by
  let d : ℕ := 2^w-1
  have t : 2^w % d = 1 % d := by
    rw [show (2:ℕ)^w = 1+d by unfold d; have h:=Nat.two_pow_pos w;omega, Nat.add_mod_right]
  have m : (2:ℕ)^(w*j) % d = 1 % d := by
    rw [pow_mul,Nat.pow_mod,t,← Nat.pow_mod,one_pow]
  have h (a : ℕ) : (2^(w*j)*a) % d = a % d := by
    rw [Nat.mul_mod,m,← Nat.mul_mod,one_mul]
  simp only [digitSum,stepDigit,lowField,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  calc
    _ = (x % 2^(w*j) + 2^(w*j)*(x/2^(w*j))) % d := by
      rw [Nat.add_mod,Nat.add_mod _ (_*_) d,h]
    _ = x % d := by rw [Nat.mod_add_div]

def compactMass (x : ℕ) :=
  let x := stepDigit 512 49152 x
  let x := stepDigit 512 24576 x
  let x := stepDigit 512 12288 x
  let x := stepDigit 512 6144 x
  digitSum 512 x

theorem compactMass_eq (x : ℕ) : compactMass x = digitSum 512 x := by
  simp only [compactMass,stepDigit_eq]

end Window

def cutMass (k n p : ℕ) (z : Factor) : SignedWeight :=
  ⟨p,z.neg,Window.compactMass (Window.compact n k p),Window.compactMass z.expanded,2^200⟩

theorem cutMass_eq (k n p : ℕ) (z : Factor) : cutMass k n p z = amount n p z := by
  simp only [cutMass,amount,Window.compact_eq,Window.compactMass_eq]

def bill (m c p : ℕ) (z : Factor) (a : Cell) : Bool × ℤ :=
  let n := a.info.length
  let orig := startAt a.info
  let w := amount n p z
  let len := coarsePriceLength n orig
  let word := project n ((orig+n-1) % 16) len p z.expanded
  let L := readPriceMass len word
  let v := readPriceDot n orig m word a.data
  (a.ok && decide (a.info.degree = 39 ∧ 0<n ∧
    w.positiveMass+w.negativeMass≤2^334 ∧ coarsePriceLast n orig < m ∧ L*a.data.mass < half),
   upperPrice a.info a.data w L v * (2:ℤ)^(164-c))

set_option maxHeartbeats 800000 in
theorem bill_bound {m c p : ℕ} {a : Cell} {P : ℝ[X]} {z : Factor}
    {W : Fin a.info.length → ℝ} (ha : Valid m a P) (hc : c ≤ 164)
    (hz : WeightSound 200 c a.info.length W (weights a.info.length p z))
    (hq : z.expanded = widen 200 512 (a.info.length.log2+1) a.info.length z.neg)
    (ho : (bill m c p z a).1 = true) :
    (∑ i, W i * P.coeff i.val) ≤ ((bill m c p z a).2:ℝ)/2^(precision+164) := by
  simp only [bill,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨Q,F,hf,ht⟩ := ha ho.1
  obtain ⟨hd,hn,hM,hm,hL⟩ := ho.2
  let n := a.info.length
  let orig := startAt a.info
  let w := amount n p z
  let len := coarsePriceLength n orig
  let word := project n ((orig+n-1) % 16) len p z.expanded
  have hword (i : ℕ) (hi : i<len) :
      get 640 word i = get 640 (coarsePriceWord 200 n orig w) i := by
    apply project_get hn hq hi
    simp only [len,coarsePriceLength,coarsePriceLast,coarsePriceFirst] at hi
    omega
  have hmass := readPriceMass_bound (w:=200) (n:=n) (orig:=orig) (m:=m) w hword
  rw [← amount_eq hn] at hz
  have hs := hf.paid (Or.inl hd) (by decide) hn hz hM hm ht hmass
    (v:=readPriceDot n orig m word a.data)
    (fun _ h => (readPriceDot_eq hm h hword hmass hL).symm)
  apply hs.trans
  change (↑(upperPrice a.info a.data w (readPriceMass len word)
    (readPriceDot n orig m word a.data)):ℝ)/2^(precision+c) ≤
    (↑(upperPrice a.info a.data w (readPriceMass len word)
    (readPriceDot n orig m word a.data) * (2:ℤ)^(164-c)):ℝ)/2^(precision+164)
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    show precision+164 = precision+c+(164-c) by omega, pow_add _ (precision+c)]
  exact le_of_eq (mul_div_mul_right _ _ (by positivity : (2:ℝ)^(164-c)≠0)).symm

def cutBill (k m c p : ℕ) (z : Factor) (a : Cell) : Bool × ℤ :=
  let n := a.info.length
  let orig := startAt a.info
  let w := cutMass k n p z
  let len := coarsePriceLength n orig
  let word := cutProject k n ((orig+n-1) % 16) len p z.expanded
  let L := readPriceMass len word
  let v := Window.dot n orig m word a.data
  (a.ok && decide (a.info.degree = 39 ∧ 0<n ∧
    w.positiveMass+w.negativeMass≤2^334 ∧ coarsePriceLast n orig < m ∧ L*a.data.mass < half),
   upperPrice a.info a.data w L v * (2:ℤ)^(164-c))

theorem cutBill_eq (k m c p : ℕ) (z : Factor) (a : Cell) :
    cutBill k m c p z a = bill m c p z a := by
  simp only [bill,cutBill,cutMass_eq,cutProject_eq,Window.dot_eq]

abbrev Factors := ℕ → ℕ → ℕ → Factor

def costs (m c u : ℕ) (skip : ℕ → ℕ) (ls : ℕ → ℕ → Line) (fs : Factors) : Rate :=
  Rate.one (fun a y =>
    let z := fs (y % 4) a.info.first a.info.length
    let p := projected u (skip (y % 4)) ls y a.info.first a.info.length z
    let q := cutBill (skip (y % 4)) m c p z a
    (z.ok && q.1,q.2))

def fixed (w d u : ℕ) (corr : ℕ → ℕ) : Factors :=
  fun k first n => factor w first n d u (corr k)

abbrev CacheEntry (fs : Factors) := Σ k : ℕ × ℕ × ℕ,
  {x : Factor // x = fs k.1 k.2.1 k.2.2}

def saved (fs : Factors) : List (CacheEntry fs) → Factors
  | [], k, f, n => fs k f n
  | a::as, k, f, n =>
    if a.1.1=k ∧ a.1.2.1=f ∧ a.1.2.2=n then a.2.val else saved fs as k f n

theorem saved_eq (fs : Factors) (cs : List (CacheEntry fs)) : saved fs cs = fs := by
  funext k f n
  induction cs with
  | nil => rfl
  | cons a as ih =>
    rw [saved]
    split
    · rename_i h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact a.2.property
    · exact ih

set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
theorem costs_sound {skip : ℕ → ℕ} {m c w d u f : ℕ} {t : FaceTable} (ht : ∀ s u v,t s u v = fullSigns s u v)
    {b : Fin 6} {corr : ℕ → ℕ} {W : Radial}
    (hw : 200≤w) (hd : d<w) (hu : u≤197) (hl : 99≤u) (hc : c+u=108+f) (hcap : c≤164)
    (hx : ∀ y i, i<N → get w (corr (y % 4)) i < 2^(w-1))
    (he : ∀ y i, i<N → (get w (corr (y % 4)) i:ℝ)/2^(d+f) *
      (List.map (AngleSum.angle i) (AngleSum.keys b y)).sum = W y i) :
    (costs m c u skip (linesOf t b u) (fixed w d u corr)).Sound m 164 W := by
  apply Rate.one_sound
  intro a y P ha hn ho
  let first := a.info.first
  let n := a.info.length
  let x := corr (y % 4)
  let z := factor w first n d u x
  let p := projected u (skip (y % 4)) (linesOf t b u) y first n z
  change (z.ok && (cutBill (skip (y % 4)) m c p z a).1) = true at ho
  change _ ≤ ((cutBill (skip (y % 4)) m c p z a).2:ℝ)/2^(precision+164)
  rw [cutBill_eq] at ho ⊢
  have h := Bool.and_eq_true_iff.mp ho
  have hb : ∀ j<n, get w x (first+j) < 2^(w-1) := fun j hj =>
    hx y _ (by unfold n at hj; unfold first; omega)
  have hz := factor_spec hw hd hu hb h.1
  have hs := angular (b:=b) (y:=y) ht hn hu hl hc hz
  have hv : (fun i : Fin n => (atRev w first n x (n-1-i.val):ℝ)/2^(d+f) *
      (List.map (AngleSum.angle (first+i.val)) (AngleSum.keys b y)).sum) =
      (fun i : Fin n => W y (first+i.val)) := by
    funext i
    have hi := i.isLt
    rw [atRev,show n-1-(n-1-i.val) = i.val by omega]
    exact he y _ (by unfold first; unfold n at hi; omega)
  rw [hv,← projected_eq (p:=skip (y % 4)) ht hn hu hl hz.cap] at hs
  exact bill_bound (z:=z) (p:=p) (W:=fun i => W y (first+i.val)) ha hcap hs hz.expanded h.2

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

Bit permutations for the correlation and both signed price factors.
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets Finset
open SourceCertificate.Symbols Coarse
noncomputable section

namespace Transforms

def switch (w W k : ℕ) (d : {v : ℕ // v = runMask w k}) (x : ℕ) :=
  ((x &&& d.val) <<< W) + ((x >>> w) &&& d.val)

theorem switch_eq (w W k : ℕ) (d : {v : ℕ // v = runMask w k}) (x : ℕ) :
    switch w W k d x = swapPairs w W k x := by
  simp only [switch,d.property,swapPairs]

def contract (w W k : ℕ) (d : {v : ℕ // v = runMask w k}) (x : ℕ) :=
  (x &&& d.val) + (((x >>> w) &&& d.val) <<< W)

theorem contract_eq (w W k : ℕ) (d : {v : ℕ // v = runMask w k}) (x : ℕ) :
    contract w W k d x = narrowPairs w W k x := by
  simp only [contract,d.property,narrowPairs]

def stretch (w W k : ℕ) (d : {v : ℕ // v = gapMask w (2*W) k}) (x : ℕ) :=
  let l := x &&& d.val
  l + ((x-l) <<< (W-w))

theorem stretch_eq (w W k : ℕ) (d : {v : ℕ // v = gapMask w (2*W) k}) (x : ℕ) :
    stretch w W k d x = separate w W k x := by
  simp only [stretch,d.property,separate]

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_0 : {v : ℕ // v = runMask 480 16} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_1 : {v : ℕ // v = runMask 960 15} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_2 : {v : ℕ // v = runMask 1920 14} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_3 : {v : ℕ // v = runMask 3840 13} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_4 : {v : ℕ // v = runMask 7680 12} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_5 : {v : ℕ // v = runMask 15360 11} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_6 : {v : ℕ // v = runMask 30720 10} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_7 : {v : ℕ // v = runMask 61440 9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_8 : {v : ℕ // v = runMask 122880 8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_9 : {v : ℕ // v = runMask 245760 7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_10 : {v : ℕ // v = runMask 491520 6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_11 : {v : ℕ // v = runMask 983040 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_12 : {v : ℕ // v = runMask 1966080 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_13 : {v : ℕ // v = runMask 3932160 3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_14 : {v : ℕ // v = runMask 7864320 2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_15 : {v : ℕ // v = runMask 15728640 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_17_16 : {v : ℕ // v = runMask 31457280 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_0 : {v : ℕ // v = runMask 480 15} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_1 : {v : ℕ // v = runMask 960 14} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_2 : {v : ℕ // v = runMask 1920 13} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_3 : {v : ℕ // v = runMask 3840 12} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_4 : {v : ℕ // v = runMask 7680 11} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_5 : {v : ℕ // v = runMask 15360 10} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_6 : {v : ℕ // v = runMask 30720 9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_7 : {v : ℕ // v = runMask 61440 8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_8 : {v : ℕ // v = runMask 122880 7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_9 : {v : ℕ // v = runMask 245760 6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_10 : {v : ℕ // v = runMask 491520 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_11 : {v : ℕ // v = runMask 983040 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_12 : {v : ℕ // v = runMask 1966080 3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_13 : {v : ℕ // v = runMask 3932160 2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_14 : {v : ℕ // v = runMask 7864320 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m480_16_15 : {v : ℕ // v = runMask 15728640 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_0 : {v : ℕ // v = runMask 544 16} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_1 : {v : ℕ // v = runMask 1088 15} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_2 : {v : ℕ // v = runMask 2176 14} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_3 : {v : ℕ // v = runMask 4352 13} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_4 : {v : ℕ // v = runMask 8704 12} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_5 : {v : ℕ // v = runMask 17408 11} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_6 : {v : ℕ // v = runMask 34816 10} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_7 : {v : ℕ // v = runMask 69632 9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_8 : {v : ℕ // v = runMask 139264 8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_9 : {v : ℕ // v = runMask 278528 7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_10 : {v : ℕ // v = runMask 557056 6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_11 : {v : ℕ // v = runMask 1114112 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_12 : {v : ℕ // v = runMask 2228224 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_13 : {v : ℕ // v = runMask 4456448 3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_14 : {v : ℕ // v = runMask 8912896 2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_15 : {v : ℕ // v = runMask 17825792 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_17_16 : {v : ℕ // v = runMask 35651584 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_0 : {v : ℕ // v = runMask 544 15} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_1 : {v : ℕ // v = runMask 1088 14} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_2 : {v : ℕ // v = runMask 2176 13} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_3 : {v : ℕ // v = runMask 4352 12} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_4 : {v : ℕ // v = runMask 8704 11} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_5 : {v : ℕ // v = runMask 17408 10} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_6 : {v : ℕ // v = runMask 34816 9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_7 : {v : ℕ // v = runMask 69632 8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_8 : {v : ℕ // v = runMask 139264 7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_9 : {v : ℕ // v = runMask 278528 6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_10 : {v : ℕ // v = runMask 557056 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_11 : {v : ℕ // v = runMask 1114112 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_12 : {v : ℕ // v = runMask 2228224 3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_13 : {v : ℕ // v = runMask 4456448 2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_14 : {v : ℕ // v = runMask 8912896 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def m544_16_15 : {v : ℕ // v = runMask 17825792 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_16 : {v : ℕ // v = gapMask 31457280 71303168 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_15 : {v : ℕ // v = gapMask 15728640 35651584 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_14 : {v : ℕ // v = gapMask 7864320 17825792 2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_13 : {v : ℕ // v = gapMask 3932160 8912896 3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_12 : {v : ℕ // v = gapMask 1966080 4456448 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_11 : {v : ℕ // v = gapMask 983040 2228224 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_10 : {v : ℕ // v = gapMask 491520 1114112 6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_9 : {v : ℕ // v = gapMask 245760 557056 7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_8 : {v : ℕ // v = gapMask 122880 278528 8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_7 : {v : ℕ // v = gapMask 61440 139264 9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_6 : {v : ℕ // v = gapMask 30720 69632 10} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_5 : {v : ℕ // v = gapMask 15360 34816 11} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_4 : {v : ℕ // v = gapMask 7680 17408 12} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_3 : {v : ℕ // v = gapMask 3840 8704 13} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_2 : {v : ℕ // v = gapMask 1920 4352 14} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_1 : {v : ℕ // v = gapMask 960 2176 15} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def g480_544_17_0 : {v : ℕ // v = gapMask 480 1088 16} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def reverse480_480_17 (x : ℕ) :=
    switch 31457280 31457280 0 m480_17_16 (
    switch 15728640 15728640 1 m480_17_15 (
    switch 7864320 7864320 2 m480_17_14 (
    switch 3932160 3932160 3 m480_17_13 (
    switch 1966080 1966080 4 m480_17_12 (
    switch 983040 983040 5 m480_17_11 (
    switch 491520 491520 6 m480_17_10 (
    switch 245760 245760 7 m480_17_9 (
    switch 122880 122880 8 m480_17_8 (
    switch 61440 61440 9 m480_17_7 (
    switch 30720 30720 10 m480_17_6 (
    switch 15360 15360 11 m480_17_5 (
    switch 7680 7680 12 m480_17_4 (
    switch 3840 3840 13 m480_17_3 (
    switch 1920 1920 14 m480_17_2 (
    switch 960 960 15 m480_17_1 (
    switch 480 480 16 m480_17_0 (
    x)))))))))))))))))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem reverse480_480_17_eq (x : ℕ) : reverse480_480_17 x = swap 17 480 480 x := by
  simp only [reverse480_480_17,switch_eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def reverse480_200_17 (x : ℕ) :=
    switch 31457280 13107200 0 m480_17_16 (
    switch 15728640 6553600 1 m480_17_15 (
    switch 7864320 3276800 2 m480_17_14 (
    switch 3932160 1638400 3 m480_17_13 (
    switch 1966080 819200 4 m480_17_12 (
    switch 983040 409600 5 m480_17_11 (
    switch 491520 204800 6 m480_17_10 (
    switch 245760 102400 7 m480_17_9 (
    switch 122880 51200 8 m480_17_8 (
    switch 61440 25600 9 m480_17_7 (
    switch 30720 12800 10 m480_17_6 (
    switch 15360 6400 11 m480_17_5 (
    switch 7680 3200 12 m480_17_4 (
    switch 3840 1600 13 m480_17_3 (
    switch 1920 800 14 m480_17_2 (
    switch 960 400 15 m480_17_1 (
    switch 480 200 16 m480_17_0 (
    x)))))))))))))))))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem reverse480_200_17_eq (x : ℕ) : reverse480_200_17 x = swap 17 480 200 x := by
  simp only [reverse480_200_17,switch_eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def reverse480_200_16 (x : ℕ) :=
    switch 15728640 6553600 0 m480_16_15 (
    switch 7864320 3276800 1 m480_16_14 (
    switch 3932160 1638400 2 m480_16_13 (
    switch 1966080 819200 3 m480_16_12 (
    switch 983040 409600 4 m480_16_11 (
    switch 491520 204800 5 m480_16_10 (
    switch 245760 102400 6 m480_16_9 (
    switch 122880 51200 7 m480_16_8 (
    switch 61440 25600 8 m480_16_7 (
    switch 30720 12800 9 m480_16_6 (
    switch 15360 6400 10 m480_16_5 (
    switch 7680 3200 11 m480_16_4 (
    switch 3840 1600 12 m480_16_3 (
    switch 1920 800 13 m480_16_2 (
    switch 960 400 14 m480_16_1 (
    switch 480 200 15 m480_16_0 (
    x))))))))))))))))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem reverse480_200_16_eq (x : ℕ) : reverse480_200_16 x = swap 16 480 200 x := by
  simp only [reverse480_200_16,switch_eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def reverse544_544_17 (x : ℕ) :=
    switch 35651584 35651584 0 m544_17_16 (
    switch 17825792 17825792 1 m544_17_15 (
    switch 8912896 8912896 2 m544_17_14 (
    switch 4456448 4456448 3 m544_17_13 (
    switch 2228224 2228224 4 m544_17_12 (
    switch 1114112 1114112 5 m544_17_11 (
    switch 557056 557056 6 m544_17_10 (
    switch 278528 278528 7 m544_17_9 (
    switch 139264 139264 8 m544_17_8 (
    switch 69632 69632 9 m544_17_7 (
    switch 34816 34816 10 m544_17_6 (
    switch 17408 17408 11 m544_17_5 (
    switch 8704 8704 12 m544_17_4 (
    switch 4352 4352 13 m544_17_3 (
    switch 2176 2176 14 m544_17_2 (
    switch 1088 1088 15 m544_17_1 (
    switch 544 544 16 m544_17_0 (
    x)))))))))))))))))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem reverse544_544_17_eq (x : ℕ) : reverse544_544_17 x = swap 17 544 544 x := by
  simp only [reverse544_544_17,switch_eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def reverse544_200_17 (x : ℕ) :=
    switch 35651584 13107200 0 m544_17_16 (
    switch 17825792 6553600 1 m544_17_15 (
    switch 8912896 3276800 2 m544_17_14 (
    switch 4456448 1638400 3 m544_17_13 (
    switch 2228224 819200 4 m544_17_12 (
    switch 1114112 409600 5 m544_17_11 (
    switch 557056 204800 6 m544_17_10 (
    switch 278528 102400 7 m544_17_9 (
    switch 139264 51200 8 m544_17_8 (
    switch 69632 25600 9 m544_17_7 (
    switch 34816 12800 10 m544_17_6 (
    switch 17408 6400 11 m544_17_5 (
    switch 8704 3200 12 m544_17_4 (
    switch 4352 1600 13 m544_17_3 (
    switch 2176 800 14 m544_17_2 (
    switch 1088 400 15 m544_17_1 (
    switch 544 200 16 m544_17_0 (
    x)))))))))))))))))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem reverse544_200_17_eq (x : ℕ) : reverse544_200_17 x = swap 17 544 200 x := by
  simp only [reverse544_200_17,switch_eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def reverse544_200_16 (x : ℕ) :=
    switch 17825792 6553600 0 m544_16_15 (
    switch 8912896 3276800 1 m544_16_14 (
    switch 4456448 1638400 2 m544_16_13 (
    switch 2228224 819200 3 m544_16_12 (
    switch 1114112 409600 4 m544_16_11 (
    switch 557056 204800 5 m544_16_10 (
    switch 278528 102400 6 m544_16_9 (
    switch 139264 51200 7 m544_16_8 (
    switch 69632 25600 8 m544_16_7 (
    switch 34816 12800 9 m544_16_6 (
    switch 17408 6400 10 m544_16_5 (
    switch 8704 3200 11 m544_16_4 (
    switch 4352 1600 12 m544_16_3 (
    switch 2176 800 13 m544_16_2 (
    switch 1088 400 14 m544_16_1 (
    switch 544 200 15 m544_16_0 (
    x))))))))))))))))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem reverse544_200_16_eq (x : ℕ) : reverse544_200_16 x = swap 16 544 200 x := by
  simp only [reverse544_200_16,switch_eq]
  rfl

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def expand480_544_17 (x : ℕ) :=
    stretch 480 544 16 g480_544_17_0 (
    stretch 960 1088 15 g480_544_17_1 (
    stretch 1920 2176 14 g480_544_17_2 (
    stretch 3840 4352 13 g480_544_17_3 (
    stretch 7680 8704 12 g480_544_17_4 (
    stretch 15360 17408 11 g480_544_17_5 (
    stretch 30720 34816 10 g480_544_17_6 (
    stretch 61440 69632 9 g480_544_17_7 (
    stretch 122880 139264 8 g480_544_17_8 (
    stretch 245760 278528 7 g480_544_17_9 (
    stretch 491520 557056 6 g480_544_17_10 (
    stretch 983040 1114112 5 g480_544_17_11 (
    stretch 1966080 2228224 4 g480_544_17_12 (
    stretch 3932160 4456448 3 g480_544_17_13 (
    stretch 7864320 8912896 2 g480_544_17_14 (
    stretch 15728640 17825792 1 g480_544_17_15 (
    stretch 31457280 35651584 0 g480_544_17_16 (
    x)))))))))))))))))

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem expand480_544_17_eq (x : ℕ) : expand480_544_17 x = spread 17 480 544 x := by
  simp only [expand480_544_17,stretch_eq]
  rfl

end Transforms

def upshift (x : ℕ) := Transforms.expand480_544_17 (lowField lanes N x)

theorem upshift_eq (x : ℕ) : upshift x = lifted x := by
  rw [upshift,Transforms.expand480_544_17_eq]
  rfl

def reverseN (w W k n x : ℕ) :=
  if w = 480 ∧ W = 480 ∧ k = 17 then
    Transforms.reverse480_480_17 (lowField 480 n x) >>> (480*(2^17-n))
  else if w = 544 ∧ W = 544 ∧ k = 17 then
    Transforms.reverse544_544_17 (lowField 544 n x) >>> (544*(2^17-n))
  else if w = 480 ∧ W = 200 ∧ k = 17 then
    Transforms.reverse480_200_17 (lowField 480 n x) >>> (200*(2^17-n))
  else if w = 544 ∧ W = 200 ∧ k = 17 then
    Transforms.reverse544_200_17 (lowField 544 n x) >>> (200*(2^17-n))
  else if w = 480 ∧ W = 200 ∧ k = 16 then
    Transforms.reverse480_200_16 (lowField 480 n x) >>> (200*(2^16-n))
  else if w = 544 ∧ W = 200 ∧ k = 16 then
    Transforms.reverse544_200_16 (lowField 544 n x) >>> (200*(2^16-n))
  else revResize w W k n x

theorem reverseN_eq (w W k n x : ℕ) : reverseN w W k n x = revResize w W k n x := by
  unfold reverseN
  split_ifs with h h h h h h
  · rw [h.1,h.2.1,h.2.2,Transforms.reverse480_480_17_eq]; rfl
  · rw [h.1,h.2.1,h.2.2,Transforms.reverse544_544_17_eq]; rfl
  · rw [h.1,h.2.1,h.2.2,Transforms.reverse480_200_17_eq]; rfl
  · rw [h.1,h.2.1,h.2.2,Transforms.reverse544_200_17_eq]; rfl
  · rw [h.1,h.2.1,h.2.2,Transforms.reverse480_200_16_eq]; rfl
  · rw [h.1,h.2.1,h.2.2,Transforms.reverse544_200_16_eq]; rfl
  · rfl

def highTerm (w first n d x : ℕ) :=
  reverseN w 200 (n.log2+1) n (upperWord w n d (span w first x))

def lowTerm (w first n d u x : ℕ) :=
  reverseN w 200 (n.log2+1) n (lowerWord w n d (span w first x)) <<< (197-u)

def combineTerms (w first n d u x hi lo : ℕ) : Factor :=
  ⟨fitsWord w n (u+1) (upperWord w n d (span w first x)),hi,lo,Window.expand n lo⟩

theorem combineTerms_eq (w first n d u x : ℕ) (hn : 0<n) :
    combineTerms w first n d u x (highTerm w first n d x) (lowTerm w first n d u x) =
      factor w first n d u x := by
  simp only [combineTerms,highTerm,lowTerm,reverseN_eq,Window.expand_eq,widenShort_eq 13 hn]
  rfl

theorem correlate_eq (x y : ℕ) :
    priceCorr (correlate Wide N (upshift x) (reverseN Wide Wide 17 N (upshift y))) =
      priceCorr (pairCorr x y) := by
  simp only [upshift_eq,reverseN_eq]
  rfl


end
end Outer186
