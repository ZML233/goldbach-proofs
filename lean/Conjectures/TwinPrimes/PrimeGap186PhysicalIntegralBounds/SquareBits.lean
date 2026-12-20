import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.Coefficients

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

Precomputed masks for the square of the packed upper vector.
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets Finset
open SourceCertificate.Symbols Coarse
noncomputable section

namespace Selected

def scan (y : ℕ) : List ℕ → ℕ
  | [] => 0
  | h::t => (y &&& h) + (scan y t <<< 1)

theorem scan_append (y : ℕ) (xs ys : List ℕ) :
    scan y (xs++ys) = scan y xs + (scan y ys <<< xs.length) := by
  induction xs with
  | nil => simp [scan]
  | cons a xs ih =>
    rw [List.cons_append,scan,ih,scan,List.length_cons]
    simp only [Nat.shiftLeft_eq,add_mul,pow_succ,pow_zero,one_mul,mul_assoc,add_assoc]

theorem scan_mask (w n b x y k : ℕ) :
    scan y ((List.range k).map (directMask w n b x)) = directProduct w n b x y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.map_append,scan_append,List.length_map,List.length_range,ih,directProduct]
    simp [scan]

def packMasks (a cnt : ℕ) :=
  (List.range' a cnt).map (directMask lanes N 226 squaresG.val)

theorem pack_append (a b c : ℕ) : packMasks a b ++ packMasks (a+b) c = packMasks a (b+c) := by
  rw [packMasks,packMasks,packMasks,← List.map_append,List.range'_append_1]

theorem pack_length (a b : ℕ) : (packMasks a b).length = b := by
  simp [packMasks]

def tailRow (first n shift x : ℕ) : Row :=
  let u := Swift.between first n x <<< shift
  let z := divBase n (floorPacked 104 u (highMask lanes 104 n)) <<< 104
  let a := z + divBase n (u-z*zBase)
  ⟨a,totalDigits lanes a,n⟩

def lay (first n x : ℕ) := lowField lanes n x <<< (lanes*first)

theorem sqBound (i : ℕ) (hi : i < N) : get lanes squaresG.val i < 2^138 := by
  have hb (j : ℕ) (hj : j<N) : get lanes FiberTable.directGUp j < 2^69 := by
    rw [show lanes=480 by decide,FiberTable.directGUp_get hj]
    exact (Nat.add_le_add_right (FiberTable.G_le hj) 1).trans_lt (by decide)
  have ht (j : ℕ) (hj : j<N) :
      get lanes FiberTable.directGUp j * get lanes FiberTable.directGUp j < 2^138 :=
    (Nat.mul_lt_mul_of_lt_of_lt (hb j hj) (hb j hj)).trans_le (by decide +kernel)
  rw [squaresG.property,Swift.mulN_eq (by decide) (by decide) le_rfl hb hb,get_pack hi _
    (fun j hj => (ht j hj).trans_le (by decide +kernel))]
  exact ht i hi

theorem layBound {first n bits x : ℕ} (hb : bits ≤ 226)
    (hy : ∀ i<n, get lanes x i < 2^bits) (i : ℕ) :
    get lanes (lay first n x) i < 2^226 := by
  rw [lay,SourceCertificate.get_shifted]
  split
  · by_cases h : i-first<n
    · rw [get_lowField _ _ h]
      exact (hy _ h).trans_le (Nat.pow_le_pow_right (by decide) hb)
    · have hl : lowField lanes n x < (2^lanes)^(i-first) := by
        rw [lowField_pack]
        exact (pack_lt _ (fun _ _ => get_lt ..)).trans_le
          (Nat.pow_le_pow_right (by positivity) (by omega))
      rw [get_eq_div_mod,Nat.div_eq_of_lt hl,Nat.zero_mod]
      exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _

theorem scan_mul {first n bits x : ℕ} (h : first+n≤N)
    (hb : bits ≤ 226) (hg : 138≤bits) (hf : fitsWord lanes n bits x = true) :
    Swift.between first n (scan (lay first n x) (packMasks 0 138)) =
      Swift.mulN n (138+bits) 138 bits (Swift.between first n squaresG.val) x := by
  have hy := fitsWord_lt (by decide : 0 < lanes) (by change bits ≤ 480; omega) hf
  have hx (i : ℕ) (hi : i<n) :
      get lanes (Swift.between first n squaresG.val) i < 2^138 := by
    rw [Swift.between_get first n _ hi]
    exact sqBound _ (by omega)
  have hr (i : ℕ) (_ : i<N) := layBound (first:=first) hb hy i
  have ht (i : ℕ) (hi : i<N) :=
    (Nat.mul_lt_mul_of_lt_of_lt (sqBound i hi) (hr i hi)).trans_le
      (by decide +kernel : 2^138*2^226 ≤ 2^lanes)
  have he : scan (lay first n x) (packMasks 0 138) =
      mixedHadamard lanes N 138 226 squaresG.val (lay first n x) := by
    rw [packMasks,← List.range_eq_range',scan_mask,mixedHadamard]
  rw [he,mixedHadamard_eq (by decide) (by decide) sqBound hr,
    Swift.mulN_eq (by change 138+bits≤480; omega) le_rfl hg hx hy]
  conv_lhs => rw [Swift.between,lowField_pack,pack]
  conv_rhs => rw [pack]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [get_shiftRight,get_pack (by omega : first+i<N) _ ht,Swift.between_get first n _ hi',
    lay,SourceCertificate.get_shifted,ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left,
    get_lowField _ _ hi']

theorem scan_eq {first n bits x : ℕ} (h : first+n≤N)
    (hb : bits ≤ 226) (hg : 138≤bits) (hf : fitsWord lanes n bits x = true) (shift : ℕ) :
    tailRow first n shift (scan (lay first n x) (packMasks 0 138)) =
    fromSquare n bits shift x (Swift.between first n squaresG.val) := by
  unfold tailRow
  rw [scan_mul h hb hg hf]
  rfl
set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pack0 : {v : List ℕ // v = packMasks 0 23} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pack23 : {v : List ℕ // v = packMasks 23 23} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pack46 : {v : List ℕ // v = packMasks 46 23} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

end Selected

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

Common masks for the high bits and a proof of their concatenation.
-/

namespace Outer186
open PrimeGap186 Physical186 PackedNat SourceCertificate SourceCertificate.Jets Finset
open SourceCertificate.Symbols Coarse
noncomputable section

namespace Selected

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pack69 : {v : List ℕ // v = packMasks 69 23} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pack92 : {v : List ℕ // v = packMasks 92 23} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
def pack115 : {v : List ℕ // v = packMasks 115 23} := by
  refine ⟨?x, ?_⟩
  swap
  conv =>
    rhs
    reduce

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem together (y : ℕ) : (scan y pack0.val +
      (scan y pack23.val <<< 23) +
      (scan y pack46.val <<< 46) +
      (scan y pack69.val <<< 69) +
      (scan y pack92.val <<< 92) +
      (scan y pack115.val <<< 115)) = scan y (packMasks 0 138) := by
  rw [pack0.property,pack23.property,pack46.property,pack69.property,pack92.property,pack115.property,← pack_append 0 115 23,← pack_append 0 92 23,← pack_append 0 69 23,← pack_append 0 46 23,← pack_append 0 23 23]
  simp only [scan_append,List.length_append,pack_length]

end Selected

end
end Outer186
