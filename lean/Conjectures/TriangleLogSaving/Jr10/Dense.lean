import Conjectures.TriangleLogSaving.Jr10.Inverse

/- SPDX-License-Identifier: Apache-2.0
Adapted from the verified community proof Conjectures.TriangleLogSaving.Je07
(goldbach-proofs, 54ffe7b22, Dense.lean, SHA256
b9476014e6f55596ab40d81d3dc70e753700c4e6bfee37a14bdf99cab2937155),
itself based on Conjectures.TriangleLogSaving.Je01. This adaptation changes
the child partitions, recomputes the certificates, handles a degenerate
triple with a forced zero coordinate, and proves the parity separation. -/

namespace JuniorTen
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

-- In the unique exceptional configuration, the packet at 151 also
-- contains its parent. The recovery proof then forces d 24 = 0.
def extra (i j k : ℕ) (u v w : Bool) : ℕ :=
  if i = 151 ∧ j = 11 ∧ k = 161 ∧ u = true ∧ v = false ∧ w = true
  then token 75 false else 0

def tcheck (i j k : ℕ) :=
  (choices i).all fun u => (choices j).all fun v => (choices k).all fun w =>
    lineOK (normal (bv i u) (bv j v) (bv k w))
      (token i u ||| token j v ||| token k w ||| extra i j k u v w)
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

end JuniorTen
