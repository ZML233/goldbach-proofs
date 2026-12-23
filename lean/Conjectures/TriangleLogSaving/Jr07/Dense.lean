import Conjectures.TriangleLogSaving.Jr07.Inverse

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je01,
goldbach-proofs, SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
This file changes the recovery proof from the public goldbach-proofs module
Conjectures.TriangleLogSaving.Je07.Dense, SHA256
b9476014e6f55596ab40d81d3dc70e753700c4e6bfee37a14bdf99cab2937155.
We repartition the children of the 29-parent incidence design from Je07.Rows
(SHA256 9e28aacab3db077b6ab75749ebd8821b255aa8150def0ba5301fc3526da5338f),
permute its points, and recompute the incidence, pair and integral dual certificates.
The recovery argument is reused with attribution under the repository license.
We prove the size and parent constraints and put the odd cut in the large group. -/

namespace TLSR07
open Finset
open Puncture (I V steps heads bias pos width high high_eq upper_bit bil small normal vol)

-- A base 2^128 digit for each possible erasure. Each of the four
-- integer sums is encoded once and shared across all triples.
def lanes (l : Fin 4) : ℤ :=
  (List.range 175).foldr (fun r t => vec r l + 2^128*t) 0

def upper (r : ℕ) (l : Fin 4) : ℤ := (lanes l + high r)/(2*high r)
def tailD (r : ℕ) (l : Fin 4) : ℤ :=
  lanes l - 2*high r * upper r l - width r * vec r l

def digitOK (r : ℕ) : Prop :=
  heads.testBit (pos r) = true ∧
  high r + width r ≤ bias % (2*high r) ∧
  bias % (2*high r) ≤ high r + 2*width r ∧
  ∀ l : Fin 4, |tailD r l| * 2^90 ≤ width r
instance (r : ℕ) : Decidable (digitOK r) := by unfold digitOK;infer_instance

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma digit_valid : ∀ r : Fin 175, digitOK r := by decide +kernel

def both (a : V) : ℕ :=
  (bias + 2*bil a lanes).toNat &&& (bias - 2*bil a lanes).toNat &&& heads
def signedOK (a : V) : Prop :=
  small a ∧ 0 ≤ bias + 2*bil a lanes ∧ 0 ≤ bias - 2*bil a lanes
instance (a : V) : Decidable (signedOK a) := by unfold signedOK;infer_instance

lemma no_carry {r : ℕ} (h : digitOK r) {a : V} (ha : small a) :
    |2*bil a (tailD r)| ≤ width r := by
  have he (i) : |a i * tailD r i| * 8 ≤ width r := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_right (ha i) (abs_nonneg (tailD r i))
    linarith [h.2.2.2 i,abs_nonneg (tailD r i)]
  have hb (i) := abs_le.mp (show |a i*tailD r i| ≤ width r / 8 from
    (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<8)).mpr (he i))
  unfold bil
  rw [abs_le]
  constructor <;> linarith [hb 0,hb 1,hb 2,hb 3,Int.emod_nonneg (width r) (by decide : (8:ℤ) ≠ 0),
    Int.emod_add_mul_ediv (width r) 8]


-- The two packed integers use the same positive bias. If the dot
-- product in lane r vanishes, the signed lower digits can move the
-- residue by at most one unit of that lane, so both high bits are set.
-- Only this implication is required for a certificate of independence.
lemma zero_bit {r : ℕ} (hr : r ∈ I) {a : V} (ha : signedOK a)
    (hz : bil a (vec r) = 0) : (both a).testBit (pos r) = true := by
  have h : digitOK r := digit_valid ⟨_,mem_range.mp hr⟩
  have eq : bil a lanes = bil a (tailD r) + 2*high r*bil a (upper r) := by
    calc
      _ = bil a (tailD r) + 2*high r*bil a (upper r) + width r*bil a (vec r) := by
        unfold bil tailD; ring
      _ = _ := by rw [hz,mul_zero,add_zero]
  have hq := Int.emod_add_mul_ediv bias (2*high r)
  have hd := abs_le.mp (no_carry h ha.1)
  have hh : 3*width r < high r := by
    rw [high_eq]
    exact mul_lt_mul_of_pos_right (by decide) (by unfold width; positivity)
  have hp : high r = 2^(pos r) := rfl
  have L : (bias + 2*bil a lanes).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) + 2*bil a (tailD r))
      (h:=bias/(2*high r)+2*bil a (upper r)) ha.2.1
    · rw [← hp,eq];linear_combination -hq
    · rw [← hp];linarith [h.2.1]
    · rw [← hp];linarith [h.2.2.1]
  have M : (bias - 2*bil a lanes).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) - 2*bil a (tailD r))
      (h:=bias/(2*high r)-2*bil a (upper r)) ha.2.2
    · rw [← hp,eq];linear_combination -hq
    · rw [← hp];linarith [h.2.1]
    · rw [← hp];linarith [h.2.2.1]
  rw [both,Nat.testBit_and,Nat.testBit_and,L,M,h.1]
  rfl


-- Four-dimensional alternating form. The three groups of rows give
-- three vectors. Test their normal on every possible omitted row.
def bundle (i : ℕ) (u : Bool) : Finset ℕ := if u then {i,i % 29} else {i}
def bv (i : ℕ) (u : Bool) : V := if u then vec i + vec (i % 29) else vec i
def token (i : ℕ) (u : Bool) : ℕ := if u then 2^pos i ||| 2^pos (i % 29) else 2^pos i
def lineOK (a : V) (z : ℕ) := decide (signedOK a) && ((both a ||| z) == z)
def choices (i : ℕ) := if i < 29 then [false] else [false,true]
def tcheck (i j k : ℕ) :=
  (choices i).all fun u => (choices j).all fun v => (choices k).all fun w =>
    lineOK (normal (bv i u) (bv j v) (bv k w))
      (token i u ||| token j v ||| token k w)
def later (i j : ℕ) : Bool := decide (i % 29 < j % 29) && ((rb i &&& rb j) != 0)
def rootTest (i : ℕ) : Bool :=
  let a := (List.range 175).filter (later i)
  a.all fun j => a.all fun k => !(later j k) || tcheck i j k

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma rootPass0 : ∀ z : Fin 5, rootTest (0 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma rootPass1 : ∀ z : Fin 6, rootTest (5 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma rootPass2 : ∀ z : Fin 9, rootTest (11 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma rootPass3 : ∀ z : Fin 38, rootTest (20 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma rootPass4 : ∀ z : Fin 27, rootTest (58 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma rootPass5 : ∀ z : Fin 19, rootTest (85 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma rootPass6 : ∀ z : Fin 15, rootTest (104 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma rootPass7 : ∀ z : Fin 17, rootTest (119 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma rootPass8 : ∀ z : Fin 14, rootTest (136 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma rootPass9 : ∀ z : Fin 25, rootTest (150 + z.val) = true := by decide +kernel

lemma rootPass {i : ℕ} (hi : i < 175) : rootTest i = true := by
  by_cases h0 : i < 5
  · have h : rootTest (0 + (i - 0)) = true := rootPass0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 11
  · have h : rootTest (5 + (i - 5)) = true := rootPass1 ⟨i - 5, by omega⟩
    rwa [show 5 + (i - 5) = i by omega] at h
  by_cases h2 : i < 20
  · have h : rootTest (11 + (i - 11)) = true := rootPass2 ⟨i - 11, by omega⟩
    rwa [show 11 + (i - 11) = i by omega] at h
  by_cases h3 : i < 58
  · have h : rootTest (20 + (i - 20)) = true := rootPass3 ⟨i - 20, by omega⟩
    rwa [show 20 + (i - 20) = i by omega] at h
  by_cases h4 : i < 85
  · have h : rootTest (58 + (i - 58)) = true := rootPass4 ⟨i - 58, by omega⟩
    rwa [show 58 + (i - 58) = i by omega] at h
  by_cases h5 : i < 104
  · have h : rootTest (85 + (i - 85)) = true := rootPass5 ⟨i - 85, by omega⟩
    rwa [show 85 + (i - 85) = i by omega] at h
  by_cases h6 : i < 119
  · have h : rootTest (104 + (i - 104)) = true := rootPass6 ⟨i - 104, by omega⟩
    rwa [show 104 + (i - 104) = i by omega] at h
  by_cases h7 : i < 136
  · have h : rootTest (119 + (i - 119)) = true := rootPass7 ⟨i - 119, by omega⟩
    rwa [show 119 + (i - 119) = i by omega] at h
  by_cases h8 : i < 150
  · have h : rootTest (136 + (i - 136)) = true := rootPass8 ⟨i - 136, by omega⟩
    rwa [show 136 + (i - 136) = i by omega] at h
  have h : rootTest (150 + (i - 150)) = true := rootPass9 ⟨i - 150, by omega⟩
  rwa [show 150 + (i - 150) = i by omega] at h

lemma token_ok {i r : ℕ} {u : Bool} :
    (token i u).testBit (pos r) = true ↔ r ∈ bundle i u := by
  have inj : Function.Injective pos := by intro x y h; unfold pos at h;omega
  cases u <;> simp only [token,bundle,Nat.testBit_two_pow,Nat.testBit_or,inj.eq_iff,
    Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,Bool.or_eq_true,mem_insert,mem_singleton] <;> omega

lemma later_ok {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (hs : i % 29 < j % 29) (hm : ¬ Disjoint (R i) (R j)) : later i j = true := by
  obtain ⟨x,hi',hj'⟩ := not_disjoint_iff.mp hm
  have he : (rb i &&& rb j).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj]
    exact ⟨hi',hj'⟩
  have hn : rb i &&& rb j ≠ 0 := by intro h; simp [h] at he
  simp [later,hs,hn]

lemma choice {i : ℕ} {u : Bool} (hu : u = true → 29 ≤ i) : u ∈ choices i := by
  unfold choices
  split <;> cases u <;> simp_all
  omega

lemma nonsing {i j k r : ℕ} {u v w : Bool} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : i % 29 < j % 29) (jk : j % 29 < k % 29)
    (p : ¬ Disjoint (R i) (R j)) (q : ¬ Disjoint (R i) (R k)) (s : ¬ Disjoint (R j) (R k))
    (hu : u = true → 29 ≤ i) (hv : v = true → 29 ≤ j) (hw : w = true → 29 ≤ k)
    (hr : r ∈ I) (ho : r ∉ bundle i u ∪ bundle j v ∪ bundle k w) :
    vol (bv i u) (bv j v) (bv k w) (vec r) ≠ 0 := by
  have p1 := later_ok hi hj ij p
  have p2 := later_ok hi hk (ij.trans jk) q
  have p3 := later_ok hj hk jk s
  have h : tcheck i j k = true := by
    have ha := rootPass (mem_range.mp hi)
    unfold rootTest at ha
    have e := List.all_eq_true.mp (List.all_eq_true.mp ha j
      (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj),p1⟩)) k
      (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hk),p2⟩)
    simpa [p3] using e
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h u (choice hu)) v
    (choice hv)) w (choice hw)
  simp only [lineOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  intro he
  have h0 := zero_bit hr e.1 he
  have t := congrArg (fun z : ℕ => z.testBit (pos r) = true) e.2
  simp only [Nat.testBit_or,Bool.or_eq_true,h0,token_ok,true_or] at t
  exact ho (by simpa only [mem_union] using (Iff.of_eq t).mp trivial)

end TLSR07
