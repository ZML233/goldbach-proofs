import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile

/-
SPDX-License-Identifier: Apache-2.0
Shared profile from jinyouzhi, 905bc3171de7cfa416e31e300a91433b11ac05dd.
The arithmetic interface is from Physical186 by yiffyi.
5317bfccf4075c14ed128254de25344daefed9b4
febd98c09fd93f4ecaf817ccebae23cc2c7b8d8f
c4660c14445e965d4c92c365c41b98148fcaaa55
Copyright OpenAI and contributors. PrimeGaps186
61340d0b74163003b32756bb16e91d9209a5e330

For a signed weight p - q use a common bias M at least as large as q.
Round p + M - q upward before multiplying. The correction M times the
lower factor is shared by all angular weights of a channel.
-/

namespace Outer186
open Finset Physical186 Physical186.PackedNat

def ceilBits (x d : ℕ) := (x+(2^d-1))/2^d

theorem round_up (x d : ℕ) : x ≤ ceilBits x d * 2^d := by
  have h := (Nat.div_le_iff_le_mul (x:=x+(2^d-1)) (y:=ceilBits x d)
    (Nat.two_pow_pos d)).mp le_rfl
  have := Nat.two_pow_pos d
  omega

theorem round_up_le {x d m : ℕ} (h : x ≤ m * 2^d) : ceilBits x d ≤ m := by
  unfold ceilBits
  rw [Nat.div_le_iff_le_mul (Nat.two_pow_pos d)]
  have := Nat.two_pow_pos d
  omega

theorem round_down (x d : ℕ) : x / 2^d * 2^d ≤ x :=
  Nat.div_mul_le_self _ _

def code (u p q : ℕ) := ceilBits (p + 2^197 - q) u

theorem code_bound {u p q : ℕ} (hu : u ≤ 197) (hp : p ≤ 2^197) :
    code u p q < 2^(199-u) := by
  have h : code u p q ≤ 2^(198-u) := by
    unfold code
    apply round_up_le
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    omega
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

set_option maxHeartbeats 800000 in
theorem weighted_upper {v : ℝ} {p q x d f u c : ℕ}
    (hu : u ≤ 197) (hc : c + u = 108 + f)
    (hv : v ≤ ((p:ℝ)-q)/2^108) :
    (x:ℝ)/2^(d+f) * v ≤
      (((code u p q * ceilBits x d : ℕ):ℝ) -
        ((x / 2^d * 2^(197-u) : ℕ):ℝ))/2^c := by
  have he : (p:ℝ) - q + 2^197 ≤ (code u p q:ℝ) * 2^u := by
    rw [sub_add_eq_add_sub, sub_le_iff_le_add]
    exact_mod_cast (show p + 2^197 ≤ code u p q * 2^u + q by
      have h := round_up (p + 2^197 - q) u
      unfold code
      omega)
  have hx : (x:ℝ) ≤ (ceilBits x d:ℝ)*2^d := by exact_mod_cast round_up x d
  have hl : (↑(x / 2^d : ℕ):ℝ)*2^d ≤ x := by exact_mod_cast round_down x d
  have hb : 2^(197-u) * (2:ℝ)^u = 2^197 := by
    rw [← pow_add,Nat.sub_add_cancel hu]
  have hs : (2:ℝ)^c * 2^u = 2^108 * 2^f := by rw [← pow_add,hc,pow_add]
  have h :
      (x:ℝ) * ((p:ℝ)-q) ≤
       ((code u p q:ℝ)*ceilBits x d - ↑(x/2^d : ℕ)*2^(197-u)) * 2^u * 2^d := by
    calc
      _ = (x:ℝ)*((p:ℝ)-q+2^197) - x*2^197 := by ring
      _ ≤ (ceilBits x d:ℝ)*2^d*((code u p q:ℝ)*2^u) -
            (↑(x/2^d : ℕ):ℝ)*2^d*2^197 := by
          apply sub_le_sub
          · exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
              (mul_le_mul_of_nonneg_right hx (by positivity))
          · exact mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by rw [← hb]; ring
  apply le_trans (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (x:ℝ)/2^(d+f)))
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  apply (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^c)).trans
  rw [pow_add (2:ℝ) d f]
  apply le_of_eq
  generalize (code u p q:ℝ)*ceilBits x d - ↑(x/2^d : ℕ)*2^(197-u) = z
  linear_combination z * 2^d * hs

theorem pack_additive (w n : ℕ) (a b : ℕ → ℕ) :
    pack w n a + pack w n b = pack w n (fun i => a i + b i) := by
  simp only [pack,add_mul,sum_add_distrib]

theorem pack_scalar (w n m : ℕ) (a : ℕ → ℕ) :
    pack w n a * m = pack w n (fun i => a i * m) := by
  unfold pack
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem pack_subtract (w n : ℕ) (a b : ℕ → ℕ) (h : ∀ i<n, b i ≤ a i) :
    pack w n a - pack w n b = pack w n (fun i => a i - b i) := by
  have e : pack w n (fun i => a i - b i) + pack w n b = pack w n a := by
    rw [pack_additive]
    unfold pack
    exact Finset.sum_congr rfl (fun i hi => by dsimp only; rw [Nat.sub_add_cancel (h i (mem_range.mp hi))])
  omega

theorem rep_const {w : ℕ} (hw : 0<w) (n a : ℕ) :
    DickmanNat.rep w n * a = pack (2^w) n (fun _ => a) := by
  rw [DickmanNat.rep_eq_pack hw,DickmanNat.pack_eq_packedNat]

def upWord (w n u x : ℕ) :=
  floorPacked u (x + DickmanNat.rep w n * ((1 <<< u)-1)) (highMask w u n)

theorem upWord_digit {w n u i : ℕ} (hi : i<n) (hu : u<w) (a : ℕ → ℕ)
    (ha : ∀ j<n, a j < 2^(w-1)) :
    get w (upWord w n u (pack (2^w) n a)) i = ceilBits (a i) u := by
  have hw : 0<w := by omega
  have hc : ∀ j<n, a j + (2^u-1) < 2^w := by
    intro j hj
    have := ha j hj
    have h₁ : 2^u ≤ (2:ℕ)^(w-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h₂ : (2:ℕ)^(w-1)*2 = 2^w := by
      rw [← pow_succ, Nat.sub_add_cancel hw]
    omega
  rw [upWord,Nat.shiftLeft_eq,one_mul,rep_const hw,pack_additive,
    get_rounded hw hu.le hi,get_pack hi _ hc]
  rfl

def fitsWord (w n b x : ℕ) := decide (floorPacked b x (highMask w b n) = 0)

theorem fitsWord_lt {w n b x : ℕ} (hw : 0<w) (hb : b ≤ w)
    (h : fitsWord w n b x = true) (i : ℕ) (hi : i<n) : get w x i < 2^b := by
  apply (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos b)).mp
  rw [← get_rounded hw hb hi,of_decide_eq_true h]
  simp [PackedNat.get]

end Outer186

/-
SPDX-License-Identifier: Apache-2.0
Adapted grouped-digit, padding and mask identities from Physical186,
SourceReaders, GridCore, StepRows and CapFiber by yiffyi.
d03234d8a7495217b2e3fccba57e0a33779c804a
c4660c14445e965d4c92c365c41b98148fcaaa55
5317bfccf4075c14ed128254de25344daefed9b4
-/

namespace Outer186
open Finset Physical186 PackedNat Coarse SourceCertificate

private theorem grouped_get (w p x j i : ℕ) (hi : i<p) :
    get w (get (w*p) x j) i = get w x (p*j+i) := by
  have h : get (w*p) x j = lowField w p (x >>> (w*(p*j))) := by
    simp only [PackedNat.get,lowField,mul_assoc]
  rw [h,get_lowField _ _ hi,get_shiftRight]

private theorem blocks (w k m : ℕ) (f : ℕ → ℕ) :
    pack (2^(w*k)) m (fun i => pack (2^w) k (fun j => f (k*i+j))) =
      pack (2^w) (k*m) f := by
  induction m with
  | zero => simp [pack]
  | succ n ih =>
    rw [Nat.mul_succ,pack_append (2^w) (k*n) k f,pack,sum_range_succ,← pack,ih,pow_mul,pow_mul _ k n]
    exact congrArg (_ + ·) (mul_comm ..)

private theorem get_pad {i n : ℕ} (w x : ℕ) :
    get w (lowField w n x) i = if i<n then get w x i else 0 := by
  split
  · next h => exact get_lowField _ _ h
  · next h =>
    have hu : lowField w n x < (2^w)^i := by
      rw [lowField_pack]
      exact (pack_lt _ (fun _ _ => get_lt ..)).trans_le (Nat.pow_le_pow_right (by positivity) (by omega))
    rw [get_eq_div_mod,Nat.div_eq_of_lt hu,Nat.zero_mod]

def byBlock (w W b n : ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  let m := (n+b-1)/b
  mapFields (w*b) (W*b) (fun _ => f) (m.log2+1) m 0 (lowField w n x)

theorem byBlock_eq {w W b n : ℕ} {f g : ℕ → ℕ} (hn : 0<n) (hb : 0<b)
    (hz : g 0 = 0) (hs : ∀ x, f x = pack (2^W) b (fun i => g (get w x i))) (x : ℕ) :
    byBlock w W b n f x = pack (2^W) n (fun i => g (get w x i)) := by
  let m := (n+b-1)/b
  have hm : n≤b*m := by
    have := Nat.mod_lt (n+b-1) hb
    have := Nat.mod_add_div (n+b-1) b
    unfold m
    omega
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro h;rw [h,mul_zero] at hm;omega)
  let a (i : ℕ) := if i<n then g (get w x i) else 0
  have ha (i : ℕ) :
      f (get (w*b) (lowField w n x) i) = pack (2^W) b (fun j => a (b*i+j)) := by
    rw [hs,pack,pack]
    refine sum_congr rfl fun j hj => ?_
    dsimp only [a]
    rw [grouped_get w b _ i j (mem_range.mp hj),get_pad]
    split <;> simp only [hz]
  unfold byBlock
  rw [mapFields_eq hm' Nat.lt_log2_self.le]
  simp only [ha,blocks]
  rw [pack,pack]
  trans ∑ i ∈ range n, a i * (2^W)^i
  · symm
    apply sum_subset (range_mono hm)
    intro i _ hi
    simp [a,mt mem_range.mpr hi]
  · exact sum_congr rfl fun i hi => by dsimp only [a]; rw [ite_eq_left (mem_range.mp hi)]

def expandWord (k n x : ℕ) :=
  byBlock 200 640 (2^k) n (widen 200 640 k (2^k)) x

theorem expandWord_eq (k : ℕ) {n : ℕ} (hn : 0<n) (x : ℕ) :
    expandWord k n x = widen 200 640 (n.log2+1) n x := by
  rw [expandWord,widen_eq (by decide) (by decide) Nat.lt_log2_self.le]
  exact byBlock_eq (g:=id) hn (Nat.two_pow_pos _) rfl
    (fun _ => widen_eq (by decide) (by decide) le_rfl) x

private theorem mask_digit {w stride k i : ℕ} (hw : 0<w) (hs : 0<stride) (hi : i<2^k) :
    get (w*stride) (gapMask w (w*stride) k) i = 2^w-1 := by
  have hws : 0<w*stride := Nat.mul_pos hw hs
  rw [gapMask_eq _ hws,DickmanNat.rep_eq_pack hws,DickmanNat.pack_eq_packedNat,Nat.shiftLeft_eq,one_mul]
  exact get_pack hi _ (fun _ _ => (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hs)))

private theorem collect_eq {w stride k : ℕ} (hw : 0<w) (hs : 0<stride) (x : ℕ) :
    resize (w*stride) w k (2^k) (x &&& gapMask w (w*stride) k) =
      pack (2^w) (2^k) (fun i => get (w*stride) x i % 2^w) := by
  have h (i : ℕ) (hi : i<2^k) :
      get (w*stride) (x &&& gapMask w (w*stride) k) i = get (w*stride) x i % 2^w := by
    rw [get_land,mask_digit hw hs hi,Nat.and_two_pow_sub_one_eq_mod]
  rw [resize_eq (Nat.le_mul_of_pos_right _ hs) le_rfl
    (fun i hi => (h i hi).trans_lt (Nat.mod_lt _ (Nat.two_pow_pos w))),pack,pack]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

def sample (k w stride first len x : ℕ) :=
  byBlock (w*stride) w (2^k) len
    (fun a => resize (w*stride) w k (2^k) (a &&& gapMask w (w*stride) k))
    (x >>> (w*first))

theorem sample_get {k w stride first len x i : ℕ} (hw : 0<w) (hs : 0<stride) (hi : i<len) :
    get w (sample k w stride first len x) i = get w (pickStride w stride first len x) i := by
  rw [sample, byBlock_eq (g:=fun a => a % 2^w) (Nat.zero_le i |>.trans_lt hi)
    (Nat.two_pow_pos _) (Nat.zero_mod _) (collect_eq hw hs),
    get_pack hi _ (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos w)),pickStride_get hw hs hi]
  rw [get_eq_div_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_mul_of_pos_right w hs)),
    ← pow_mul, Nat.mul_assoc, pow_mul, ← get_eq_div_mod, get_shiftRight]

end Outer186

/-
SPDX-License-Identifier: Apache-2.0
Seed computation adapted from Physical186. Sources by yiffyi
d03234d8a7495217b2e3fccba57e0a33779c804a
ea08ef071faebd2412afb4c9b7c6276974c8a92d
1863941bce5870af51bad59cdd9cef7590358eb3
and 5317bfccf4075c14ed128254de25344daefed9b4.
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat Coarse SourceCertificate

def totalDigits (w x : ℕ) := x % ((1 <<< w)-1)

def dMass (w n x y : ℕ) :=
  totalDigits w (clipDiff (w-1) n x y) + totalDigits w (clipDiff (w-1) n y x)

def origin : ℕ := 1 <<< 327

/- The thirteen sampling masks are fixed at this grid size. The equalities below
identify the stored values with the general resize formula. -/
def moveMul (f p : ℕ) (x : ℤ) :=
  let a := p >>> f
  if 3000000≤f ∧ a <<< f = p then (((a:ℤ)*x) <<< f) else (p:ℤ)*x

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def evenMask : {v : ℕ // v = gapMask 480 960 17} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def inputMask : {v : ℕ // v = gapMask 592 7680 13} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def ka : {v : ℤ // v = integerKernel4Value (↑(1 <<< 480 : ℕ))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def kb : {v : ℤ // v = integerKernel4Value (-(↑(1 <<< 480 : ℕ)))} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

namespace Scatter

theorem disjoint {a b : ℕ} (h : a &&& b = 0) : a ||| b = a+b := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    obtain rfl | hb := Nat.eq_zero_or_pos b
    · simp
    · have hd : a / 2 &&& b / 2 = 0 := by rw [← Nat.and_div_two,h]
      have hm : a % 2 &&& b % 2 = 0 := by
        have ht := @Nat.and_mod_two_pow a b 1
        simpa [h] using ht.symm
      have hh := ih hb hd
      have hw : a % 2 ||| b % 2 = a % 2 + b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with x|x <;>
          rcases Nat.mod_two_eq_zero_or_one b with y|y <;> simp [x,y] at hm ⊢
      have hx := Nat.mod_add_div (a ||| b) 2
      rw [Nat.or_mod_two,Nat.or_div_two,hw,hh] at hx
      omega

theorem sandwich {a b : ℕ} (h : a &&& b = 0) (x y : ℕ) :
    x &&& a ||| y &&& b = (x &&& a) + (y &&& b) := by
  apply disjoint
  rw [Nat.and_assoc,Nat.and_left_comm a, h, Nat.and_zero, Nat.and_zero]

theorem slide {w W : ℕ} (h : W ≤ w) (x f : ℕ) :
    (x >>> (w-W)) &&& (f <<< W) = ((x >>> w &&& f) <<< W) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : W ≤ i
  · simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
      ge_iff_le, hi,decide_true,Bool.true_and]
    rw [show w-W+i = w+(i-W) by omega]
  · simp [Nat.testBit_shiftLeft,hi]

def goodIn (w W a b r : ℕ) : Bool :=
  decide (W ≤ w ∧ a &&& b = a &&& r ∧
    a >>> (w-W) &&& b = ((a >>> w &&& r) <<< W) ∧
    (a &&& r) &&& ((a >>> w &&& r) <<< W) = 0)

theorem inward {w W a b r : ℕ} (h : goodIn w W a b r = true) (x : ℕ)
    (hx : x &&& a = x) :
    (x ||| (x >>> (w-W))) &&& b = (x &&& r) + (((x >>> w) &&& r) <<< W) := by
  obtain ⟨hw,ha,hb,hc⟩ := of_decide_eq_true h
  rw [← hx,Nat.and_or_distrib_right,Nat.shiftRight_and_distrib,
    Nat.and_assoc,Nat.and_assoc,ha,hb,sandwich hc,slide hw,Nat.and_assoc,Nat.shiftRight_and_distrib,Nat.and_assoc]

def goodOut (w W a b r : ℕ) : Bool :=
  let d := a-(a &&& r)
  decide (a &&& b = a &&& r ∧ a <<< (W-w) &&& b = d <<< (W-w) ∧
    (a &&& r) &&& (d <<< (W-w)) = 0 ∧
    (a &&& r) ||| d = a ∧ (a &&& r) &&& d = 0)

theorem outward {w W a b r : ℕ} (h : goodOut w W a b r = true) (x : ℕ)
    (hx : x &&& a = x) :
    (x ||| (x <<< (W-w))) &&& b = (x &&& r) + ((x-(x &&& r)) <<< (W-w)) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := of_decide_eq_true h
  have ht : (x &&& a) - (x &&& (a &&& r)) = x &&& (a-(a &&& r)) := by
    have hz := congrArg (x &&& ·) hd
    rw [Nat.and_or_distrib_left,sandwich he] at hz
    omega
  rw [← hx,Nat.and_or_distrib_right,Nat.shiftLeft_and_distrib,
    Nat.and_assoc,Nat.and_assoc,ha,hb,sandwich hc,Nat.and_assoc,ht,Nat.shiftLeft_and_distrib]

structure Collect (k w W : ℕ) where
  run : ℕ → ℕ
  correct : ∀ x, x &&& gapMask W w k = x → run x = narrow k w W x

def Collect.stop (w W : ℕ) : Collect 0 w W :=
  ⟨id,fun _ _ => rfl⟩

def Collect.next (k w W : ℕ) (m : {v : ℕ // v = gapMask (2*W) (2*w) k})
    (h : goodIn w W (gapMask W w (k+1)) m.val (runMask w k) = true)
    (t : Collect k (2*w) (2*W)) : Collect (k+1) w W := by
  refine ⟨fun x => t.run ((x ||| (x >>> (w-W))) &&& m.val), ?_⟩
  intro x hx
  rw [t.correct, inward h x hx]
  · rfl
  · rw [m.property,Nat.and_assoc,Nat.and_self]

theorem Collect.read {k w W : ℕ} (t : Collect k w W)
    (m : {v : ℕ // v = gapMask W w k}) (n x : ℕ) :
    t.run (lowField w n (x &&& m.val)) = resize w W k n (x &&& gapMask W w k) := by
  rw [m.property,t.correct]
  · rfl
  · rw [lowField,Nat.and_right_comm,Nat.and_assoc x,Nat.and_self]

structure Expand (k w W : ℕ) where
  run : ℕ → ℕ
  correct : ∀ x, x &&& ((1 <<< (w*2^k))-1) = x →
    run x = spread k w W x ∧ run x &&& gapMask w W k = run x

def Expand.stop (w W : ℕ) : Expand 0 w W := by
  refine ⟨id,?_⟩
  intro x hx
  exact ⟨rfl,by simpa [gapMask] using hx⟩

def Expand.next (k w W : ℕ) (m : {v : ℕ // v = gapMask w W (k+1)})
    (h : goodOut w W (gapMask (2*w) (2*W) k) m.val (gapMask w (2*W) k) = true)
    (t : Expand k (2*w) (2*W)) : Expand (k+1) w W := by
  refine ⟨fun x => (t.run x ||| (t.run x <<< (W-w))) &&& m.val,?_⟩
  intro x hx
  rw [show w*2^(k+1) = 2*w*2^k by rw [pow_succ]; ring] at hx
  have ht := t.correct x hx
  constructor
  · rw [outward h _ ht.2,ht.1]
    rfl
  · rw [m.property,Nat.and_assoc,Nat.and_self]

theorem Expand.write {k w W : ℕ} (t : Expand k w W) (x : ℕ) :
    t.run (lowField w (2^k) x) = widen w W k (2^k) x := by
  exact (t.correct _ (by rw [lowField,Nat.and_assoc,Nat.and_self])).1

end Scatter
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed12Mask : {v : ℕ // v = gapMask 4849664 62914560 0} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed12 : Scatter.Collect 1 31457280 2424832 :=
  Scatter.Collect.next 0 31457280 2424832 collectSeed12Mask (by decide +kernel) (Scatter.Collect.stop 62914560 4849664)

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed11Mask : {v : ℕ // v = gapMask 2424832 31457280 1} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed11 : Scatter.Collect 2 15728640 1212416 :=
  Scatter.Collect.next 1 15728640 1212416 collectSeed11Mask (by decide +kernel) collectSeed12

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed10Mask : {v : ℕ // v = gapMask 1212416 15728640 2} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed10 : Scatter.Collect 3 7864320 606208 :=
  Scatter.Collect.next 2 7864320 606208 collectSeed10Mask (by decide +kernel) collectSeed11

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed9Mask : {v : ℕ // v = gapMask 606208 7864320 3} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed9 : Scatter.Collect 4 3932160 303104 :=
  Scatter.Collect.next 3 3932160 303104 collectSeed9Mask (by decide +kernel) collectSeed10

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed8Mask : {v : ℕ // v = gapMask 303104 3932160 4} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed8 : Scatter.Collect 5 1966080 151552 :=
  Scatter.Collect.next 4 1966080 151552 collectSeed8Mask (by decide +kernel) collectSeed9

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed7Mask : {v : ℕ // v = gapMask 151552 1966080 5} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed7 : Scatter.Collect 6 983040 75776 :=
  Scatter.Collect.next 5 983040 75776 collectSeed7Mask (by decide +kernel) collectSeed8

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed6Mask : {v : ℕ // v = gapMask 75776 983040 6} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed6 : Scatter.Collect 7 491520 37888 :=
  Scatter.Collect.next 6 491520 37888 collectSeed6Mask (by decide +kernel) collectSeed7

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed5Mask : {v : ℕ // v = gapMask 37888 491520 7} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed5 : Scatter.Collect 8 245760 18944 :=
  Scatter.Collect.next 7 245760 18944 collectSeed5Mask (by decide +kernel) collectSeed6

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed4Mask : {v : ℕ // v = gapMask 18944 245760 8} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed4 : Scatter.Collect 9 122880 9472 :=
  Scatter.Collect.next 8 122880 9472 collectSeed4Mask (by decide +kernel) collectSeed5

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed3Mask : {v : ℕ // v = gapMask 9472 122880 9} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed3 : Scatter.Collect 10 61440 4736 :=
  Scatter.Collect.next 9 61440 4736 collectSeed3Mask (by decide +kernel) collectSeed4

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed2Mask : {v : ℕ // v = gapMask 4736 61440 10} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed2 : Scatter.Collect 11 30720 2368 :=
  Scatter.Collect.next 10 30720 2368 collectSeed2Mask (by decide +kernel) collectSeed3

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed1Mask : {v : ℕ // v = gapMask 2368 30720 11} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed1 : Scatter.Collect 12 15360 1184 :=
  Scatter.Collect.next 11 15360 1184 collectSeed1Mask (by decide +kernel) collectSeed2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed0Mask : {v : ℕ // v = gapMask 1184 15360 12} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def collectSeed0 : Scatter.Collect 13 7680 592 :=
  Scatter.Collect.next 12 7680 592 collectSeed0Mask (by decide +kernel) collectSeed1

theorem moveMul_eq (f p : ℕ) (x : ℤ) : moveMul f p x = (p:ℤ)*x := by
  dsimp only [moveMul]
  split
  · next h =>
      conv => rhs; rw [← h.2]
      rw [Int.shiftLeft_eq,Nat.shiftLeft_eq]
      push_cast
      ring
  · rfl

theorem useEven_eq (k : ℕ) :
    (if k=17 then evenMask.val else gapMask 480 960 k) = gapMask 480 960 k := by
  split
  · next h => rw [h,evenMask.property]
  · rfl

def fromEven (first len x : ℕ) : ℕ :=
  let all := first + len + 1240
  let y := lowField 480 len x <<< (480*(first+40))
  let e := y &&& (if all.log2+1=17 then evenMask.val else gapMask 480 960 (all.log2+1))
  let a := ka.val
  let b := kb.val
  let v := moveMul (480*first) e ((a+b)/2) + moveMul (480*first) (y-e) ((a-b)/2)
  (v + ((1 <<< 591:ℕ):ℤ)*DickmanNat.rep 960 ((all+1)/2)).toNat

def mapped (first len x : ℕ) :=
  let n := atomLength first len
  let k := n.log2+1
  let v := fromEven first len x
  let out := if k=13 then collectSeed0.run (lowField 7680 n (v &&& inputMask.val))
    else resize (960*8) blockWidth k n (v &&& gapMask blockWidth (960*8) k)
  divideDigits blockWidth atomDrop n out

def getSeed (m offset : ℕ) (a : Stored) : Cell :=
  let x := a.row.packed
  let u := if a.row.massBound < (1 <<< 480)-1 then
    {a.row with massBound := totalDigits lanes x} else a.row
  let len := a.length
  let k := atomLength offset len
  let z := mapped offset len x &&& regMask k
  let v := dMass lanes (len+1) x (x <<< lanes)
  ⟨Shape.input offset v ⟨len,u⟩,
    ⟨unbias m k z origin,dMass blockWidth k z (broadcast k origin),k⟩,
    decide (u.massBound ≤ 1 <<< 286 ∧ k ≤ m ∧ m ≤ 2^17)⟩

def start (m : ℕ) (as : List RankAtom) (atom : ℕ → Stored) (i : ℕ) :=
  getSeed m (as[i]?.getD ⟨0,0,0,0⟩).offset (atom i)

theorem digits_eq (w x : ℕ) : totalDigits w x = digitSum w x := by
  rw [totalDigits,Nat.shiftLeft_eq,one_mul,digitSum]

theorem dMass_eq (w n x y : ℕ) : dMass w n x y = diffMass w n x y := by
  rw [dMass,digits_eq,digits_eq,diffMass]

theorem fromEven_eq (first len x : ℕ) :
    fromEven first len x = evenProduct first len x := by
  have hp : ((1 <<< 480:ℕ):ℤ) = (2:ℤ)^480 := by decide +kernel
  have hq : (1 <<< 591:ℕ) = atomBias*2^atomDrop := by decide +kernel
  simp only [fromEven,moveMul_eq,useEven_eq,ka.property,kb.property,evenProduct,evenK,oddK,hp,hq]

theorem mapped_eq (first len x : ℕ) : mapped first len x = evenProject first len x := by
  simp only [mapped,evenProject,fromEven_eq]
  split
  · next h =>
      rw [h,collectSeed0.read inputMask]
      rfl
  · rfl

theorem start_eq (m : ℕ) (as : List RankAtom) (atom : ℕ → Stored) :
    start m as atom = starting m as atom := by
  have hp : (1 <<< 480:ℕ) = 2^lanes := by decide +kernel
  have hq : (1 <<< 286:ℕ) = 2^286 := by decide +kernel
  have ht : origin = atomBias := by decide +kernel
  funext i
  simp only [start,getSeed,starting,seed,exactMass,evenInput,varFast,hp,hq,ht,
    digits_eq,mapped_eq,dMass_eq]
  rfl

def divBase (n x : ℕ) :=
  let y := floorPacked 334 (x * ((1 <<< 334)/zBase)) (highMask lanes 334 n)
  let m := highMask lanes 479 n
  y + floorPacked 479 (m+x-(DickmanNat.rep lanes n+y)*zBase) m

def profile (n bits shift x q : ℕ) : Row :=
  let g2 := Swift.mulN n 138 69 69 q q
  let u := Swift.mulN n (138+bits) 138 bits g2 x <<< shift
  let v := divBase n (floorPacked 104 u (highMask lanes 104 n)) <<< 104
  let a := v + divBase n (u-v*zBase)
  ⟨a,totalDigits lanes a,n⟩

theorem divBase_eq (n x : ℕ) : divBase n x = Swift.divZ n x := by
  have h : (1 <<< 334:ℕ) = 2^334 := by decide +kernel
  simp only [divBase,Swift.divZ,h]

theorem profile_eq (n bits shift x q : ℕ) :
    profile n bits shift x q =
      let a := Swift.profileFast n bits shift x q
      (⟨a,digitSum lanes a,n⟩ : Row) := by
  simp only [profile,Swift.profileFast,Swift.fullQuotient,divBase_eq,digits_eq]

end Outer186

/-
SPDX-License-Identifier: Apache-2.0
Cell and page operations from GridCheck and GridRateCore by yiffyi,
ea08ef071faebd2412afb4c9b7c6276974c8a92d and GridCore,
d03234d8a7495217b2e3fccba57e0a33779c804a.

The bit masks specify which intermediate cells to retain. A lookup
outside a mask returns the original cell. Correctness is independent
of the choice of masks.
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat Coarse SourceCertificate SourceCertificate.Symbols
noncomputable section

def rh : ℕ := 1 <<< 591


def partialMul (w n a b x y : ℕ) : ℕ :=
  let p := x >>> (w*a)
  let q := y >>> (w*b)
  let len := n-(a+b)
  if 320 ≤ a+b ∧ a+b ≤ n ∧ p <<< (w*a) = x ∧ q <<< (w*b) = y then
    (lowField w len p * lowField w len q) <<< (w*(a+b))
  else x*y

private theorem lo_mod (w n x : ℕ) : lowField w n x = x % ((2^w)^n) := by
  rw [lowField,← pow_mul,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]

private theorem partial_product {w n a b p q x y : ℕ} (hs : a+b≤n)
    (hp : p <<< (w*a) = x) (hq : q <<< (w*b) = y) :
    lowField w n ((lowField w (n-(a+b)) p * lowField w (n-(a+b)) q) <<< (w*(a+b))) =
      lowField w n (x*y) := by
  have hxy : x*y = p*q * (2^w)^(a+b) := by
    rw [← hp,← hq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_mul,pow_mul,pow_add]
    ring
  have e : (2^w)^n = (2^w)^(n-(a+b)) * (2^w)^(a+b) := by
    rw [← pow_add,Nat.sub_add_cancel hs]
  rw [hxy,lo_mod,lo_mod,lo_mod,lo_mod,Nat.shiftLeft_eq,pow_mul,e,Nat.mul_mod_mul_right,
    Nat.mul_mod_mul_right,Nat.mod_mul_mod,Nat.mul_mod_mod]

theorem partialMul_low (w n a b x y : ℕ) :
    lowField w n (partialMul w n a b x y) = lowField w n (x*y) := by
  dsimp only [partialMul]
  split
  · next h => exact partial_product h.2.1 h.2.2.1 h.2.2.2
  · rfl

private theorem and_floor {w n : ℕ} (hw : 0<w) (p x : ℕ) :
    floorPacked p (lowField w n x) (highMask w p n) =
      floorPacked p x (highMask w p n) := by
  have h : lowField w n (highMask w p n) = highMask w p n := by
    apply low_of_lt
    rw [highMask_eq_pack hw]
    exact pack_lt _ (fun _ _ => Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  unfold floorPacked lowField
  rw [Nat.and_assoc,Nat.and_comm _ (highMask w p n)]
  rw [show highMask w p n &&& ((1 <<< (w*n))-1) = highMask w p n from h]

theorem partial_floor {w n : ℕ} (hw : 0<w) (p a b x y z : ℕ) :
    floorPacked p (partialMul w n a b x y + z) (highMask w p n) =
      floorPacked p (x*y + z) (highMask w p n) := by
  have h : lowField w n (partialMul w n a b x y + z) = lowField w n (x*y+z) := by
    have t := partialMul_low w n a b x y
    rw [lo_mod,lo_mod] at t
    rw [lo_mod,lo_mod,← Nat.mod_add_mod,t,Nat.mod_add_mod]
  rw [← and_floor hw p (partialMul w n a b x y+z),h,and_floor hw]

def ret (n a b x y : ℕ) :=
  let t := floorPacked frac (partialMul blockWidth n a b x y+broadcast n rh) (highMask blockWidth frac n)
  centered n (rh >>> frac) t

def ctimes (n u v : ℕ) (a b : Column) : Column :=
  ⟨ret n u v a.packed b.packed,upperDivide (a.mass*b.mass)+n,
    upperDivide (a.loss*(b.mass+b.loss)+a.mass*b.loss)+n⟩

def comb (a b : Cell) (m n : ℕ) : Cell :=
  ⟨a.info.mul b.info n precision, ctimes m (a.info.first/16) (b.info.first/16) a.data b.data, a.ok && b.ok && decide
    (n ≤ a.info.length ∧ n ≤ b.info.length ∧ a.data.mass*b.data.mass<rh)⟩

def dispatch (m : ℕ) (load : ℕ → Cell) (s : Bank) : Gate → Cell
  | .input i => load i
  | .add n i j => Cell.merge (read s i) (read s j) m n
  | .mul n i j => comb (read s i) (read s j) m n
  | .scale c i => Cell.multiple (read s i) m c
  | .shift l i => Cell.move (read s i) l

def page (m : ℕ) (load : ℕ → Cell) (s : Bank) (ch : Chunk) :=
  (foldChunk (fun prev g => dispatch m load (prev::s) g :: prev) ch []) :: s

def stack (m : ℕ) (load : ℕ → Cell) (chunks : List Chunk) (s : Bank) :=
  chunks.foldl (page m load) s

theorem page_eq (m : ℕ) (load : ℕ → Cell) :
    page m load = advancePage m load := by
  have he (s : Bank) (g : Gate) : dispatch m load s g = applyGate m load s g := by
    have h : rh = half := by decide +kernel
    cases g <;> simp only [dispatch,applyGate,comb,Cell.prod,ctimes,Coarse.times,ret,roundedProduct,partial_floor (by decide : 0<blockWidth),h]
  funext s ch
  simp only [page,advancePage,he]
  rfl

theorem stack_eq (m : ℕ) (load : ℕ → Cell) (chunks : List Chunk) (s : Bank) :
    stack m load chunks s = pageBank m load chunks s := by
  rw [stack,page_eq,pageBank]

theorem stack_append (m : ℕ) (load : ℕ → Cell) (a b : List Chunk) (s : Bank) :
    stack m load b (stack m load a s) = stack m load (a++b) s := by
  simp only [stack,List.foldl_append]

theorem stack_join (m : ℕ) (load : ℕ → Cell) (xs : List Chunk) (s : Bank) (a b : ℕ) :
    stack m load (xs.drop (a+b)) (stack m load ((xs.drop a).take b) s) =
      stack m load (xs.drop a) s := by
  rw [stack_append,← List.drop_drop,List.take_append_drop]

def keep : ℕ → List Cell → List Cell
  | _, [] => []
  | mask, x::xs =>
    (if mask % 2 = 1 then x else Cell.missing) :: keep (mask >>> 1) xs

def fill : ℕ → List Cell → List Cell → List Cell
  | mask, x::xs, y::ys => (if mask % 2 = 1 then y else x) :: fill (mask >>> 1) xs ys
  | _, xs, _ => xs

theorem fill_keep (m : ℕ) (xs : List Cell) : fill m xs (keep m xs) = xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [keep,fill,ih]
    split <;> rfl

def select : List ℕ → Bank → Bank
  | k::ks, x::xs => keep k x :: select ks xs
  | _, _ => []

def restore : List ℕ → Bank → Bank → Bank
  | k::ks, x::xs, y::ys => fill k x y :: restore ks xs ys
  | _, xs, _ => xs

theorem restore_select (ks : List ℕ) (s : Bank) :
    restore ks s (select ks s) = s := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    cases s with
    | nil => rfl
    | cons x xs => rw [select,restore,fill_keep,ih]

def resume {ks : List ℕ} {s : Bank} (z : {v : Bank // v = select ks s}) :=
  restore ks s z.val

theorem resume_eq {ks : List ℕ} {s : Bank} (z : {v : Bank // v = select ks s}) :
    resume z = s := by rw [resume,z.property,restore_select]

namespace Cursor

structure Small where
  bits : ℕ
  cell : Cell

def substitute (x : Cell) (v : ℕ) : Cell :=
  ⟨x.info, ⟨v,x.data.mass,x.data.loss⟩,x.ok⟩

def encode (x : Cell) : Small :=
  let k := blockWidth * (x.info.first / 16)
  let v := x.data.packed >>> k
  if v <<< k = x.data.packed then ⟨k,substitute x v⟩ else ⟨0,x⟩

def decode (y : Small) : Cell :=
  substitute y.cell (y.cell.data.packed <<< y.bits)

theorem decode_encode (x : Cell) : decode (encode x) = x := by
  unfold encode
  dsimp only
  split
  · next h =>
    simp only [decode,substitute,h]
  · rfl

abbrev Reader := ℕ → Cell

def gate (m : ℕ) (load past : Reader) : Gate → Cell
  | .input i => load i
  | .add n i j => Cell.merge (past i) (past j) m n
  | .mul n i j => comb (past i) (past j) m n
  | .scale c i => Cell.multiple (past i) m c
  | .shift l i => Cell.move (past i) l

def inside (s : ℕ × List Cell) (past : Reader) (i : ℕ) :=
  if i < s.1 then s.2.getD i Cell.missing else past (i - s.1)

def next (m : ℕ) (load past : Reader) (s : ℕ × List Cell) (g : Gate) :=
  (s.1+1, gate m load (inside s past) g :: s.2)

def run (m : ℕ) (load past : Reader) (c : Chunk) :=
  (foldChunk (next m load past) c (0,[])).2

def keep : ℕ → List Cell → List Small
  | _, [] => []
  | k, x::xs => (if k % 2 = 1 then encode x else ⟨0,Cell.missing⟩) :: keep (k >>> 1) xs

def nil : Reader := fun _ => Cell.missing

def readFast (old : Reader) (k : ℕ) (data : List Small) (src : List Cell) (i : ℕ) :=
  if i<128 then
    if (k >>> i) % 2 = 1 then decode (data.getD i ⟨0,Cell.missing⟩) else src.getD i Cell.missing
  else old (i-128)

def outputs (past : Reader) (us : List Use) :=
  us.map (fun u => past u.idx)

theorem inside_eq (s : Bank) (x : List Cell) :
    inside (x.length,x) (Coarse.read s) = Coarse.read (x::s) := by
  funext i
  conv_rhs => rw [Coarse.read,Pages.load]
  rfl

theorem gate_eq (m : ℕ) (load : Reader) (s : Bank) (g : Gate) :
    gate m load (Coarse.read s) g = dispatch m load s g := by
  cases g <;> rfl

theorem inner_loop (m : ℕ) (load : Reader) (s : Bank) (gs : List Gate) (x : List Cell) :
    gs.foldl (next m load (Coarse.read s)) (x.length,x) =
    (x.length+gs.length,
      gs.foldl (fun prev g => dispatch m load (prev::s) g :: prev) x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons a gs ih =>
    rw [List.foldl_cons,List.foldl_cons,next,inside_eq,gate_eq,List.length_cons]
    have h := ih (dispatch m load (x::s) a :: x)
    rw [List.length_cons] at h
    rw [h]
    congr 1
    omega

theorem page_eq (m : ℕ) (load : Reader) (s : Bank) (c : Chunk) :
    run m load (Coarse.read s) c :: s = page m load s c := by
  unfold run page
  rw [foldChunk_eq,foldChunk_eq]
  exact congrArg (fun z => z.2 :: s) (inner_loop m load s (unpack c) [])

theorem fixedSize (a b n z : ℕ) : (fixedDecode a b n z).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [fixedDecode,List.length_cons,ih]

theorem run_size (m : ℕ) (load : Reader) (prev : Reader) (c : Chunk) :
    (run m load prev c).length = c.count := by
  have ht (gs : List Gate) (p : ℕ × List Cell) :
      (gs.foldl (next m load prev) p).2.length = p.2.length+gs.length := by
    induction gs generalizing p with
    | nil => rfl
    | cons a gs ih =>
      rw [List.foldl_cons,ih,List.length_cons]
      simp only [next,List.length_cons]
      omega
  rw [run,foldChunk_eq,ht,unpack,fixedSize]
  exact Nat.zero_add _

theorem kept (k i : ℕ) (xs : List Cell) :
    (if (k >>> i) % 2 = 1 then decode ((keep k xs).getD i ⟨0,Cell.missing⟩) else xs.getD i Cell.missing) =
      xs.getD i Cell.missing := by
  induction xs generalizing k i with
  | nil => simp only [keep]; split <;> rfl
  | cons x xs ih =>
    rw [keep]
    cases i with
    | zero =>
      simp only [Nat.shiftRight_zero,List.getD_cons_zero]
      split <;> simp [*,decode_encode]
    | succ i =>
      rw [List.getD_cons_succ,List.getD_cons_succ,Nat.add_comm i,Nat.shiftRight_add]
      apply ih

theorem readFast_eq (s : Bank) (xs : List Cell) (kx : ℕ) (hx : xs.length = 128) :
    readFast (Coarse.read s) kx (keep kx xs) xs = Coarse.read (xs::s) := by
  rw [← inside_eq]
  funext i
  simp only [readFast,kept,inside,hx]

abbrev Point (m : ℕ) (load : Reader) (t : List Chunk) (j : ℕ) :=
  {v : Reader // v = Coarse.read (stack m load (t.take j) [])}

def beginAt (m : ℕ) (load : Reader) (t : List Chunk) : Point m load t 0 :=
  ⟨nil, by funext i; rfl⟩

def chunkAt (t : List Chunk) (j : ℕ) := t.getD j ⟨0,0,0,0⟩

variable {m : ℕ} {load : Reader} {t : List Chunk} {j : ℕ}

theorem advance (v : Point m load t j) (h : j < t.length) :
    stack m load (t.take (j+1)) [] =
      run m load v.val (chunkAt t j) :: stack m load (t.take j) [] := by
  rw [List.take_succ_eq_append_getElem h,← stack_append,v.property,chunkAt,List.getD_eq_getElem _ _ h,
    page_eq]
  rfl

def node (v : Point m load t j) (k : ℕ)
    (w : {xs : List Small // xs = keep k (run m load v.val (chunkAt t j))})
    (h : j < t.length ∧ (chunkAt t j).count = 128) : Point m load t (j+1) :=
  ⟨readFast v.val k w.val (run m load v.val (chunkAt t j)),by
    rw [advance v h.1,w.property,v.property,readFast_eq _ _ _ ((run_size ..).trans h.2)]⟩

def doneAt (v : Point m load t j) (k : ℕ)
    (w : {xs : List Small // xs = keep k (run m load v.val (chunkAt t j))})
    (h : j+1 = t.length) : {r : Reader // r = Coarse.read (stack m load t [])} :=
  ⟨fun i =>
    let n := (chunkAt t j).count
    if i<n then
      if (k >>> i) % 2 = 1 then decode (w.val.getD i ⟨0,Cell.missing⟩)
      else (run m load v.val (chunkAt t j)).getD i Cell.missing
    else v.val (i-n),by
    have hh := advance v (show j < t.length by omega)
    rw [h,List.take_length] at hh
    rw [hh,← inside_eq]
    funext i
    simp only [inside,w.property,kept,run_size,v.property]⟩

def terminalCache (b : Block) (outs : List Use)
    (reader : {r : Reader // r = Coarse.read (stack m load b.code [])}) :
    Cache m (evaluateBank m load b.gates) outs := by
  refine ⟨fun i => reader.val (outs.getD i ⟨0,[]⟩).idx, ?_⟩
  intro i hi
  rw [reader.property,List.getD_eq_getElem _ _ hi,stack_eq,page_read]

end Cursor

def capture {m : ℕ} {init : ℕ → Cell} {s : Bank} {outs : List Use} (b : Block)
    (hs : s = stack m init b.code []) (z : {v : List Cell // v = Store.listOf s outs}) :
    Cache m (evaluateBank m init b.gates) outs := by
  refine ⟨fun i => z.val.getD i Cell.missing,?_⟩
  intro i hi
  rw [z.property,Store.listOf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem
    (by simpa only [List.length_map] using hi),Option.getD_some,List.getElem_map,
    hs,stack_eq,page_read]

end
end Outer186

/-
SPDX-License-Identifier: Apache-2.0
Adapted the channel calculation of jinyouzhi, FastProfile,
67b164ca6823006b855d81be24f36d746509e7ca.
Physical186 definitions from yiffyi, SourceArithmeticCore, JetMarks
and SourceReaders, d03234d8a7495217b2e3fccba57e0a33779c804a,
and GridRateCore, ea08ef071faebd2412afb4c9b7c6276974c8a92d.
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat Coarse SourceCertificate
open SourceCertificate.Jets SourceCertificate.Symbols
noncomputable section

def jetProfile (f : Family) (k first len : ℕ) : Row :=
  profile len 226 72 (Swift.between first len (f.raw k)) (Swift.between first len FiberTable.directGUp)

theorem jet_orders {f : Family} (hf : f.Bounded) {k first stop : ℕ} (e : ℕ)
    (h : k≤f.channels ∧ first<stop ∧ stop≤N) :
    Swift.shortPowers first stop e (jetProfile f k first (stop-first)) =
      f.powersFor k first stop e := by
  rw [jetProfile,profile_eq]
  change Swift.shortPowers first stop e (Trim186.prof f k first (stop-first)) = _
  rw [Trim186.prof_eq hf h.1 (by omega) (by omega),Swift.shortPowers_eq h.2.1.le h.2.2,
    ← leanPowers_eq,← leanOrders_eq]
  rfl

def loadAtoms (as : List RankAtom) (x₀ x₁ x₂ x₃ : List Row) (i : ℕ) :=
  (as.map fun a =>
    let x := if a.channel=0 then x₀ else if a.channel=1 then x₁ else if a.channel=2 then x₂ else x₃
    restrict a.offset a.length (x.getD a.power zero)).getD i Stored.empty

def allJet (f : Family) (as : List RankAtom) (k : ℕ) :=
  let (l,r,e) := layout k as
  f.powersFor k l r e

theorem allJet_eq (f : Family) (as : List RankAtom) :
    loadAtoms as (allJet f as 0) (allJet f as 1) (allJet f as 2) (allJet f as 3) =
      f.storage as := by rfl

def usePart (other : ℕ → Cell) : List ℕ → List Cell → ℕ → Cell
  | j::js, v::vs, i => if j = i then v else usePart other js vs i
  | _, _, i => other i

theorem usePart_eq (f : ℕ → Cell) (ids : List ℕ) : usePart f ids (ids.map f) = f := by
  funext i
  induction ids with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,usePart,ih]
    split
    · next h => rw [h]
    · rfl

abbrev Portion (f : ℕ → Cell) := Σ ids : List ℕ, {v : List Cell // v=ids.map f}

def buffered (f : ℕ → Cell) : List (Portion f) → ℕ → Cell
  | [] => f
  | a::as => usePart (buffered f as) a.1 a.2.val

theorem buffered_eq (f : ℕ → Cell) (parts : List (Portion f)) : buffered f parts = f := by
  induction parts with
  | nil => rfl
  | cons a as ih => rw [buffered,ih,a.2.property,usePart_eq]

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

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim00_0 : {v : ℕ // v = widen 1 36 12 2083 0x7fc707fc03ff800fffffe0007ffffff00007ffffffffffc00003fffffffffffff1ffffff83ffc1f06000ffffdff8fc6000000007fffffffffffe3ffffff07fc1c00000007ffbf18007ee400000000001ffff3f02000000fff9f880000000000007fff87e001ffff0e0000003f9801f20000007e803d0000000001ff80000f801c000000000002080400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim00_1 : {v : ℕ // v = widen 1 36 12 2083 0x38f803fc007ff000001fff8000000ffff800000000003ffffc0000000000000e0000007c003e0f9fff00002007039ffffffff8000000000001c000000f803e3fffffff80040e7ff811bffffffffffe0000c0fdffffff0006077ffffffffffff8000781ffe0000f1ffffffc067fe0dffffff817fc2fffffffffe007ffff07fe3fffffffffffdf7fbf9e0fe01ff8001fff00000ffff00000000ffffe00000000300000f001e0f3ffc0000801c0e7fffffffe0000000003800003e01f1fffffffc002073ffc08dfffffffffff0000607effffff800303bffffffffffffc000f07ff80003c7ffffff019ff837fffffe05ff0bfffffffff803ffff83ff1fffffffffffefbfdf} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim00_2 : {v : ℕ // v = widen 1 36 12 2083 0x61f01fe007ffe000fffff0000ffffffff00001ffffffffcfffff0ffe1f0c003ffff7fe3f1800000001fffffffffc7ffffc1fe0e00000003ffdf8c003f7200000000000ffff9f810000007ffcfc40000000000003fff0f8007fffc38000000fe6007c8000001fa00f40000000007fc00007c00e00000000000104020} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def stamp00 (x0 x1 x2 : ℕ) : ℕ :=
  dim00_0.val * x0 +
  dim00_1.val * x1 +
  dim00_2.val * x2 + 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim10_0 : {v : ℕ // v = widen 1 36 14 9133 0x1ff00380c0003f80000000007ff0007800000000000ffffe0000000000000000000007ffffff000006000000000000000000000007ffffffffff000000000000000000000000000000000000007ffffffffffffe03ffffff01ffe03e03000000000000000000000000000000000000000000000000000000000000000000ffffc7fe3f180000000000000000000000000000000000000000000000000000000000000000000001ffffffffffff83ffffff07fc1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff1f8c000000000000000000000000003f390000000000000000000000000000000000000000000000000000000000000000000001ffff03f02000000000000000000000000000000000000000000000000000000007ffc3f100000000000000000000000000000000000000000000000000000000000000000000000000000000ffff03f0000000000000000000000000007fffc038000000000000000000000000000000000000000000000000000000000fe060000000000000000000000f82000000000000000000000000000000000000000fc200000000000000003c400000000000000000000000000000000000000000000001ff8000000000000000000000003e00000000000001c0000000000000000000000000000000000000000000000000008000040000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim10_1 : {v : ℕ // v = widen 1 36 14 9133 0x800100000000400000000000020000000000000000000010000000000000000000000000000200000000000000000000000000000000000000008000000000000000000000000000000000000000000000000400000002000040040200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300c300080c30c0000180030c30c00000003800006186186000000000001e00000018618618600000000000000007c0000000018618618618000000000000000000000000fc0000000000061861861861861800000000000000000000000000000000000000000ff80000000000000000030984c2613000000000000000000000000ff80000000000000000030c30c30c30c0000000000000003f80000000000006184c30986130c0000000000000000000000000000000000000000003ff80000000000000000000000184c261300000000007f0000000000000c2613098000000000000001fc00000000000030c30c00000000fe0000000000001861861860000000001f0000000030c26184c3000000000000000ff0000000000000006130984c26180000000000000000000000ffe000000000000000000000184c26000000f80000000184984c20000000000001fe000000000000000c26130000003e0000000061860001f0000000030c30c00000e000030c261800000007c00000000c30930c2000000000000000fe000000000000184c249860000000000000000007ff0000000000000000000000c26130c00000003f80000000000030984c26000000000007f0000000000006130c3000000003f8000000000003098001c0000613080003e0000000061260000003f80000000000030980000fe000000000000c260007000018600700001860040618006000c308001c000030c240000003c00000030c003e000000006130800000f800000001860003e0000000061801c0000613000380000c300380000c080c2030006070000181c000060406100c00180e0000302030806000} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim10_2 : {v : ℕ // v = widen 1 36 14 9133 0x4000800000002000000000000100000000000000000000080000000000000000000000000001000000000000000000000000000000000000000040000000000000000000000000000000000000000000000002000000010000200201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c030c004030c3000006000c30c3000000007000018618618000000000001e00000061861861800000000000000003e00000000618618618600000000000000000000000003f000000000018618618618618600000000000000000000000000000000000000000007fc0000000000000000c46231188c00000000000000000000000007fc0000000000000000c30c30c30c3000000000000000007f00000000000186230c46188c30000000000000000000000000000000000000000000007ff0000000000000000000006231188c00000000000fe0000000000031188c4600000000000000003f800000000000c30c30000000001fc000000000006186186180000000000f80000000c31186230c0000000000000000ff0000000000000188c462311860000000000000000000000001ffc00000000000000000006231180000007c00000006246231000000000000001fe000000000000031188c0000001f0000000186180000f80000000c30c3000001c0000c31186000000003e000000030c48c3100000000000000001fc0000000000062312461800000000000000000000ffe000000000000000000031188c30000000007f00000000000c4623118000000000000fe0000000000188c30c0000000007f00000000000c4600038000188c400001f00000001891800000007f00000000000c46000001fc00000000003118000e000061800e000061802018600180030c4000380000c31200000003c000000c30001f0000000188c40000007c00000006180001f00000001860038000188c0007000030c007000030403100c00180e00006038000182018803000601c0000c100c401800} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim10_3 : {v : ℕ // v = widen 1 36 14 9133 0x3806700000079c0000000000fce000000000000000001fe70000000000000000000000000ffce000000000000000000000000000000000000fff38000000000000000000000000000000000000000000000019c000000ce0019c19cce000000000000000000000000000000000000000000000000000000000000000000003801c0e7c000000000000000000000000000000000000003fffc000000000000000000000000000000000000007c000000f803e3c00000000000000000000000000000000000000000000000000000000000000001ffc00000000000000000000000e073e000000000000000000000000000c6f0000000000000000001ffe0000000000000000fffc0000000000000000000000000000000fc0fde00000000000000000000000000000000000000001fe0000000000000003c0ee00000000000000000000000003fc0000000000007e0000000000ff000000003fe000000000000000000fc0f8000000000000000000000000000003fc78000000000000000000000000000000000000ffc0000000000000000001f9f00000000000000000000007de000000000000000001f0000003f0000000000003d800000000000000003b000000000000007c000000f000003c003c00007c0000000007e000000000000780000000001f80000000000003c0000000003c00000f8000001e00000601c00030000300003007000030000180380000300c300000c30c0000000030c30c00000000000006186186000000000000000000018618618600000000000000000000000000186186186180000000000000000000000000000000000000618618618618618000000000000000000000000000000000000000000000000000000000000032190c86430000000000000000000000000000000000000000000030c30c30c30c0000000000000000000000000000006190c32186430c00000000000000000000000000000000000000000000000000000000000000000000190c86430000000000000000000000000c86432180000000000000000000000000000030c30c0000000000000000000000186186186000000000000000000030c86190c3000000000000000000000000000000006432190c86180000000000000000000000000000000000000000000000190c86000000000000000192190c8000000000000000000000000000000c864300000000000000006186000000000000030c30c000000000030c861800000000000000000c32430c800000000000000000000000000000190c921860000000000000000000000000000000000000000000c86430c00000000000000000000032190c8600000000000000000000000006430c300000000000000000000003218000000006432000000000000006486000000000000000000003218000000000000000000c860000000018600000001860000618000000c3200000000030c900000000000000030c000000000000643200000000000000018600000000000006180000000643000000000c300000000c000c800000600000018000000600064000001800000030003200000} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim10_4 : {v : ℕ // v = widen 1 36 14 9133 0x7c000fffc00001ffffff800000001ffffffffff000000000003ffffffffffffff80000000000000007fffffffffffffffffff800000000000000000000007fffffffffffffffffffffffff8000000000000000000000000000000000000000003e00001f001f07cfffffffffffffffffffffffffffffffffffffffff00000000000000000e007039fffffffffffffffffffffffffffc0003fffffffffffffffffffffffffe0000000000000000000000000000000000007c00001f00f8fffffffffffffffffffffffffffffffffffffffffffe003ffffffffffffffffffff00000000001c0e7ffffffffffffffffffc0000031bffffffffffffffe001ffffffffffffffff0003ffffffffffffffffffffffffffe00000000000000fc0fdfffffffffffffffffffffffffffffffe01ffffffffffff80000000000f03bffffffffffffffffffc03ffffffffffff81ffffffffff00ffffffffc01ffffffffffffff000000000001f83fffffffffffffffffff8000000000003fc7fffffffffffffffffffffffffffff003fffffffffffffffff0000001f9fffffffffffffffff00000fbffffffffffffffe0ffffffc0fffffffffff00001efffffffffffffc000effffffffffff83ffffff0fffffc3ffc3ffff83ffffffe000000ffffffffff87ffffffffc0003ffffffffffe007ffffffffc3fffff07fffffe1fffff9fe3fffcffffcffffcff07fff87fffe7f83fffc0f0003f3f000001ffe1ffc00000003ffffc0ffff800000000007ffffffe01fffffe00000000000001ffffffffff801fffffffe00000000000000000000ffffffffffffff000ffffffffff800000000000000000000000f00000f001e0f3ffffffffffffffffff00003fffffffffffffffc000000000000003801c0e7fffffffffff00003fffffffffffffffc000000000003ffffffffffffffc000fffffffffff8000000000000000000000007c00001f00f8ffffffffffffffffffffc00000ffffffffffffffffffffe00000000fffffffff8001fffffffffff000000000007039fffffffe0007ffffffffffc0000000c6ffff0003ffffffffffe000000001ffffffffe007ffffffc0000000000ffffffffffffff0000fffffffffffff80000000000000003f03f7ffffffffffff000003ffffffffffffffffffe000001fffff003ffffffe00000000003c0efffffe0001fffffffffffff000000fffffc00fffffff80001ffe007ffffffc000003ffff03fffc0000007ffffff801fffffff000000000001f83ffffffff0003ffffffffffe0000000000000ff1ffffffffff800001fffffffffffffffffff00000003ffffffc000ffffffffffc0000000003f3ffffff8001ffffffffff800000007dffffc000ffffffffffc0007fe07fff80001fffc00fffffff8000007bffc000ffffffffffc000077f0003ffffffffff0001ff81fffe001f81fffe001f9f8007f87ff0001ffe07fffc0000007fffc03fffffc003fc00fffffff800000ffff003ffffffe0003fc00fffffff8007e07fff8000ffc0ffff000fc0ffff033f007c3ff8181fffe0607fff819f801f0ffe0303fffc0cfc00f87ff} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim10_5 : {v : ℕ // v = widen 1 36 14 9133 0x300000003e00000000000187e000000000000000000fffc0000000000000000000000001f9fff800000000000000000000000000000000007fffffff800000000000000000000000000000000000000000000000000000000001ffffffffc1ffffe0ffe0f83000000000000000000000000000000000000000000000000000003ffff1ff8fc60000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffff83ffffe0ff07000000000000000000000000000000000000000000000000000000000000000000000000001ffe3f1800000000000000000000000fce4000000000000000000000000000000000000000000000000000000000000000000000000001ffff03f02000000000000000000000000000000000000000000000000000001fff0fc4000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe07c0000000000000000000000000007fffc038000000000000000000000000000000000000000000000000000000fe06000000000000000000001f04000000000000000000000000000000000000007e10000000000000000f10000000000000000000000000000000000000000000000001ff000000000000000000000007c0000000000003800000000000000000000000000000000000000000000000000800008000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim10_6 : {v : ℕ // v = widen 1 36 14 9133 0xc00000003e0000000000003fc000000000000000001fff8000000000000000000000001ffffe00000000000000000000000000000007fffffffff0000000000000000000000000000000000000000007ffffffff0fffff0ffe1f0c0000000000000000000000000000000000000000000000000ffffc7fe3f180000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffff83ffffe0ff070000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff8fc600000000000000000000000000003f3900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffc0fc08000000000000000000000000000000000000000000000000000000000000000007ffc3f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe07c00000000000000000000000000000001ffff00e000000000000000000000000000000000000000000000000000000000000000000000001fc0c000000000000000000000000000f8200000000000000000000000000000000000000000000000000001f8400000000000000000000788000000000000000000000000000000000000000000000000000000000000000000000ff80000000000000000000000000000001f00000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000000002000000400000000000100000} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def stamp10 (x0 x1 x2 x3 x4 x5 x6 : ℕ) : ℕ :=
  dim10_0.val * x0 +
  dim10_1.val * x1 +
  dim10_2.val * x2 +
  dim10_3.val * x3 +
  dim10_4.val * x4 +
  dim10_5.val * x5 +
  dim10_6.val * x6 + 1

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim16_0 : {v : ℕ // v = widen 1 36 13 4806 0x2200200000000000001001000100100010010001001002000008010000020020002000000200400000800010000020000000200400000800001000002000004000008008000800800080000000080100000200000400008000010000020000040000080000100000200000000002004400000880000110000022000004000008000800001000002000200000400000800080000100000000000000000200000400000800001000002000004000000004000008000010000020002000004004000008000010000020002000004000000000000000000000000000040000080001000002000004000000000000000000000000200000000200000400000000000000000000000000400000080000000000008000880008000e00800080008000f800080008000800080008000ff80000008000800080008000800080008000fff8000000000800080008000800080008000800080008000800080080008000fffff8000000000000000800080008000800080008000800080008000800080008000fffffe00000000000000000ffffc00000000000008000800080008000800080008000fff8000000000800080008000800080008000800080008000fffffffc0000000000000000000000ffc0000000fff000000000fc00008000800080008000fe0000080008000800080008000ffff000000000000ffff8000000000000fc0000fff8000000000fc0000e0080008000e0080008000fc000080008000fff000000000ffff8000000000000fc0000ff000000f8000c0f8000fc0000f000c08800088000c08000f0008000ff000000e00f8000e008c08888888} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim16_1 : {v : ℕ // v = widen 1 36 13 4806 0x1180180000000000000c00e000c00e000c00e00080080180000400e00001801c001c0000010038000060000e00001c000000100380000700000e00001c000038000060070006007000700000000400e00001c000030000700000e00001c0000380000700000e00001c000000000100238000047000008e000011c00003800007000700000e00001c001c00003800007000700000e00000000000000001c0000380000700000e00001c0000380000000380000700000e00001c001c0000300380000700000e00001c001c00003800000000000000000000000000038000060000e00001c000038000000000000000000000001c00000001c00003800000000000000000000000003800000700000000000070004700070001c070007000700007c0070007000700070007000007fc000070007000700070007000700070000007ffc000000700070007000700070007000700070007000700060070007000000007ffffc0000000000700070007000700070007000700070007000700070007000000001fffffc0000000000000003ffff00000000070007000700070007000700070000007ffc00000070007000700070007000700070007000700000000003fffffff000000000000000003ff00000000fff00000003f000700070007000700001fc000700070007000700070000000ffff0000000000007fffc0000000003f0000007ffc00000003f0001c0700070001c07000700003f00070007000000fff00000000007fffc0000000003f00000ff000007c003007c0003f0000f003047000470003070000f00700000ff00001c007c001c04304444444} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim16_2 : {v : ℕ // v = widen 1 36 13 4806 0x8780780000000000003c01f003c01f003c01f00400400780002001f00007803e003e000008007c0001e0001f00003e0000008007c0000f80001f00003e00007c0001e00f801e00f800f80000002001f00003e0000f0000f80001f00003e00007c0000f80001f00003e00000000080107c00020f800041f000083e00007c0000f800f80001f00003e003e00007c0000f800f80001f00000000000000003e00007c0000f80001f00003e00007c00000007c0000f80001f00003e003e0000f007c0000f80001f00003e003e00007c0000000000000000000000000007c0001e0001f00003e00007c000000000000000000000003e00000003e00007c00000000000000000000000007c00000f800000000000f8020f800f800380f800f800f80003e00f800f800f800f800f8000003fe000f800f800f800f800f800f800f800000003ffe0000f800f800f800f800f800f800f800f800f800f801e00f800f8000000000003ffffe000000f800f800f800f800f800f800f800f800f800f800f800f80000000000003fffff800000000000000ffffc00000f800f800f800f800f800f800f800000003ffe0000f800f800f800f800f800f800f800f800f80000000000000000fffffffc000000000000ffc00000000fff000000fc00f800f800f800f800003f800f800f800f800f800f8000000000ffff0000000000003fffe0000000fc00000003ffe000000fc00380f800f800380f800f80000fc00f800f80000000fff000000000003fffe0000000fc00000ff00003e00c003e0000fc000f00c20f8020f800c0f8000f00f800000ff00038003e003820c2222222} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim16_3 : {v : ℕ // v = widen 1 36 13 4806 0x407c07c01fc07c07fe03e00fe03e00fe03e00fe3fe3fc07fff1fe00fffc07c01fc01ffffc7f803fff01ffe00fffc01fffffc7f803fff007ffe00fffc01fff803fff01f007f01f007f007ffffff1fe00fffc01fff80fff007ffe00fffc01fff803fff007ffe00fffc01ffffffffc7f8803fff1007ffe200fffc401fff803fff007f007ffe00fffc01fc01fff803fff007f007ffe00fffffffffffffffc01fff803fff007ffe00fffc01fff803ffffff803fff007ffe00fffc01fc01fff80f803fff007ffe00fffc01fc01fff803ffffffffffffffffffffffffff803fff01ffe00fffc01fff803ffffffffffffffffffffffc01ffffffc01fff803ffffffffffffffffffffffff803ffff007ffffffffff007f1007f007f007007f007f007f0001f007f007f007f007f007f0000001ff007f007f007f007f007f007f007f0000000001fff007f007f007f007f007f007f007f007f007f007f01f007f007f0000000000000001fffff007f007f007f007f007f007f007f007f007f007f007f007f000000000000000007fffff00000000000003ffff007f007f007f007f007f007f007f0000000001fff007f007f007f007f007f007f007f007f007f00000000000000000000003fffffff00000003ff000000000fff00003f007f007f007f007f000007f007f007f007f007f007f000000000000ffff0000000000001ffff00003f0000000001fff00003f007007f007f007007f007f00003f007f007f000000000fff0000000000001ffff00003f000000ff0001f030001f00003f000f031007f1007f03007f000f007f000000ff0070001f0071031111111} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim16_4 : {v : ℕ // v = widen 1 36 13 4806 0x2000200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim16_5 : {v : ℕ // v = widen 1 36 13 4806 0x1c00180180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def dim16_6 : {v : ℕ // v = widen 1 36 13 4806 0x3e0078078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

def stamp16 (x0 x1 x2 x3 x4 x5 x6 : ℕ) : ℕ :=
  dim16_0.val * x0 +
  dim16_1.val * x1 +
  dim16_2.val * x2 +
  dim16_3.val * x3 +
  dim16_4.val * x4 +
  dim16_5.val * x5 +
  dim16_6.val * x6 + 1

end
end Outer186

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets Finset
open SourceCertificate.Symbols Coarse
noncomputable section

theorem direct_add (w n b x y a c : ℕ) :
    directProduct w n b x y (a+c) = directProduct w n b x y a +
      (directProduct w n b (x >>> a) y c <<< a) := by
  induction c with
  | zero => simp [directProduct]
  | succ c ih =>
    rw [Nat.add_succ,directProduct,ih,directProduct]
    simp only [directMask,Nat.shiftRight_add, Nat.shiftLeft_eq,add_mul,pow_add]
    ac_rfl

def capResult (j t : ℕ) :=
  let v := DickmanNat.rep 480 j
  (v * RhoFast.scale - clipDiff 479 j (v*RhoFast.scale) (t + v*RhoFast.margin)) * 2^128

theorem cap_eq (a j : ℕ) : capResult j (RhoFast.raw a j) = rhoRow a j := rfl

theorem link {a j d m n l r t : ℕ} (h : 1<n) (hl : l = n/2)
    (hr : r = n-l) (ht : t = m+l) :
    RhoFast.assemble a j (d+1) m n =
      append 480 (RhoFast.lo a j t - RhoFast.lo a j m)
        (RhoFast.assemble a j d m l) (RhoFast.assemble a j d t r) := by
  subst t r l
  rw [RhoFast.assemble,ite_eq_right (by omega : ¬ n ≤ 1)]


end
end Outer186

namespace Outer186.Cursor
open PrimeGap186 Physical186 PackedNat Coarse SourceCertificate
noncomputable section

structure SlotRef where
  core : Small
  mul : ℕ
  src : ℕ

def scaleWord (m c i k : ℕ) (tail : List SlotRef) : ℕ :=
  let v := (tail.getD i ⟨⟨0,Cell.missing⟩,0,0⟩).core.cell.data.packed
  (c*v) &&& ((1 <<< (blockWidth*m-k))-1)

def setWord (a : Small) (v : ℕ) : Small :=
  ⟨a.bits,substitute a.cell v⟩

def refer (m : ℕ) (a : Small) (tail : List SlotRef) : Gate → SlotRef
  | .scale c i =>
    if c ≠ 0 ∧ scaleWord m c i a.bits tail = a.cell.data.packed then
      ⟨setWord a 0,c,i⟩
    else ⟨a,0,0⟩
  | _ => ⟨a,0,0⟩

def valueAt (m : ℕ) (tail : List SlotRef) (a : SlotRef) : Small :=
  if a.mul=0 then a.core else setWord a.core (scaleWord m a.mul a.src a.core.bits tail)

theorem refer_eq (m : ℕ) (x : Small) (tail : List SlotRef) (g : Gate) :
    valueAt m tail (refer m x tail g) = x := by
  cases g <;> try rfl
  simp only [refer]
  split
  · next h => simp only [valueAt,h.1,ite_false,setWord,substitute,h.2]
  · rfl

def link (m : ℕ) (c : Chunk) : ℕ → ℕ → List Small → List SlotRef
  | _, _, [] => []
  | k, h, x::xs =>
    let tail := link m c (k-1) (h >>> 1) xs
    let g := readFixedGate c.constants c.parameters (c.packed >>> (40*(k-1)))
    (if h % 2 = 1 then refer m x tail g else ⟨x,0,0⟩) :: tail

def inflate (m : ℕ) : List SlotRef → List Small
  | [] => []
  | a::tail => valueAt m tail a :: inflate m tail

theorem inflate_link (m : ℕ) (c : Chunk) (k h : ℕ) (xs : List Small) :
    inflate m (link m c k h xs) = xs := by
  induction xs generalizing k h with
  | nil => rfl
  | cons a l ih =>
    rw [link,inflate,ih]
    split
    · rw [refer_eq]
    · rfl

def expandLink {m k h : ℕ} {c : Chunk} {xs : List Small}
    (w : {v : List SlotRef // v = link m c k h xs}) : {v : List Small // v = xs} :=
  ⟨inflate m w.val, by rw [w.property,inflate_link]⟩

end
end Outer186.Cursor

