import Conjectures.TriangleLogSaving.Je02

/- SPDX-License-Identifier: Apache-2.0
The packed sign calculation (lanes through zero_bit) adapts the public JE01
proof, goldbach-proofs, Conjectures.TriangleLogSaving.Je01, SHA256
2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
Modified for JZ11, 2026-12-22. The new certificate projects all 175 dual
points from a single auxiliary direction. It checks all pairs of them,
with no incidence restrictions. -/

namespace Switch29
open Finset
open Puncture (I V steps heads bias pos width high high_eq upper_bit bil small normal vol)

def data : V := ![
  0x405cede8c3ea2ae477badf8da803be3ee0873fdd4f3864718afc7c3b220f280c95f30863c82090b6a3de06f667bca030e7d3f1fb168443e3cd083401d5107c44a2eff75b5e64f5873cdf5058f33dd4ea8dbca10ec84c45fd19633f604e084ba1e71e81395b11573455cef28a401b11c80425e31477bf206cd89afe0ede76469c72085be196ef774722ae993465f2c88fb9ddeea73ba5cf0b7bbcd9d047441a22fc93451b52ea7c1649089948e270ca4c7a4b1696446671f894a20d4a8fc7a4f0d9643e0d25,
  0x4adf5167ecc1eb067cc65d911893e2271281bba0d0e733fdcd0b84485cef46bb5e330d84b7674e38ebd9eec876c2dd8fe80465c4ef7fb0dbeef7fc25ece17fb51bf2984c29e9487341dfd06793ea34f97bc2212ff7cbb594ff773de2d096fc6198ea914523ae39eb321af387bbe030e6f4521aff7c42216c88f396051379b11cac0704aa16f582c9e00f086b45e500a4409e71b78405dae26c3cde4fd79bb5aef25ec4a41078a461a52f81c7a41268d412231687c02471c88d42311d8ec1a234289cee66e5,
  0x3fa10e77ec9647095a3edf71c6d385871a6fc1dbb527d452130c9b4b5cee38546dcd007939a2ef98825e24d879ba9bcbd95b65fcf9b442226f9814ca17117f3aa150a84361cf30893e96d07813d1e4be6dccdf7046f611bf2c92c16511b8a376031385ccdfac291bd63e9f8e3618ed455b8a510a6cc42e8c37cc5a212990cf5b30b8340a16c8754e202c764be5ccf1852f99d0f77429c16878cde43259fd29f1077845e0ef38ec51bcf37c569d5098945a6b426a4060d1b4cc69c2ee77b09c2fb84415e0fc,
  0x49dfce38d421656d7540dc32b68bd9e4bc803a1df2987b02010d8f3be33117244664f2813ce0a9faa3cdc2f792b2d4d0573b79c8ff904d562db87489f13679b7e193a7eb6a08f86d5ae2cc183c61b6cf7635dced36350a2aa67cc55f8db9a37dc70e9bca97f087daa2f30972b3e04fa73b6dd2d35e3523cc848ba9cb076ed95ceb87945a0ef98b351e7326c361ed14683123b1081321b9537f2e1eef3994ae7afe6c4a24f1b9c46e3b6164c6e7b3e83d26a32da0cd699507bc2ee33491c3264e795cd63103]

def vec (i : ℕ) : V := fun l => ((((data l).toNat >>> (9*i)) % 512 : ℕ) : ℤ) - 256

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

def extra : V := ![1123,2345,34561,542359]
def pair (i j : ℕ) : Bool :=
  let a := normal extra (vec i) (vec j)
  let m : ℕ := 2^pos i ||| 2^pos j
  decide (signedOK a) && ((both a ||| m) == m)
def sweep (j : ℕ) := (List.range j).all (fun i => pair i j)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma part0 : ∀ t : Fin 55, sweep (0 + t.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma part1 : ∀ t : Fin 23, sweep (55 + t.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma part2 : ∀ t : Fin 17, sweep (78 + t.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma part3 : ∀ t : Fin 15, sweep (95 + t.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma part4 : ∀ t : Fin 13, sweep (110 + t.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma part5 : ∀ t : Fin 12, sweep (123 + t.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma part6 : ∀ t : Fin 11, sweep (135 + t.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma part7 : ∀ t : Fin 10, sweep (146 + t.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma part8 : ∀ t : Fin 10, sweep (156 + t.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma part9 : ∀ t : Fin 9, sweep (166 + t.val) = true := by decide +kernel

lemma sweep_ok {k : ℕ} (hk : k < 175) : sweep k = true := by
  by_cases h0 : k < 55
  · have t : sweep (0 + (k - 0)) = true := part0 ⟨_,by omega⟩
    rwa [show 0 + (k - 0) = k by omega] at t
  by_cases h1 : k < 78
  · have t : sweep (55 + (k - 55)) = true := part1 ⟨_,by omega⟩
    rwa [show 55 + (k - 55) = k by omega] at t
  by_cases h2 : k < 95
  · have t : sweep (78 + (k - 78)) = true := part2 ⟨_,by omega⟩
    rwa [show 78 + (k - 78) = k by omega] at t
  by_cases h3 : k < 110
  · have t : sweep (95 + (k - 95)) = true := part3 ⟨_,by omega⟩
    rwa [show 95 + (k - 95) = k by omega] at t
  by_cases h4 : k < 123
  · have t : sweep (110 + (k - 110)) = true := part4 ⟨_,by omega⟩
    rwa [show 110 + (k - 110) = k by omega] at t
  by_cases h5 : k < 135
  · have t : sweep (123 + (k - 123)) = true := part5 ⟨_,by omega⟩
    rwa [show 123 + (k - 123) = k by omega] at t
  by_cases h6 : k < 146
  · have t : sweep (135 + (k - 135)) = true := part6 ⟨_,by omega⟩
    rwa [show 135 + (k - 135) = k by omega] at t
  by_cases h7 : k < 156
  · have t : sweep (146 + (k - 146)) = true := part7 ⟨_,by omega⟩
    rwa [show 146 + (k - 146) = k by omega] at t
  by_cases h8 : k < 166
  · have t : sweep (156 + (k - 156)) = true := part8 ⟨_,by omega⟩
    rwa [show 156 + (k - 156) = k by omega] at t
  by_cases h9 : k < 175
  · have t : sweep (166 + (k - 166)) = true := part9 ⟨_,by omega⟩
    rwa [show 166 + (k - 166) = k by omega] at t
  omega

lemma volume {i j k : ℕ} (hj : j ∈ I) (hk : k ∈ I)
    (ij : i < j) (ik : k ≠ i) (jk : k ≠ j) :
    vol extra (vec i) (vec j) (vec k) ≠ 0 := by
  intro hz
  have p : pair i j = true :=
    List.all_eq_true.mp (sweep_ok (mem_range.mp hj)) i (List.mem_range.mpr ij)
  simp only [pair,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at p
  have h := zero_bit hk p.1 hz
  have f := congrArg (fun x : ℕ => x.testBit (pos k) = true) p.2
  have inj : Function.Injective pos := by intro x y e;unfold pos at e;omega
  simp [Nat.testBit_or,Nat.testBit_two_pow,h,inj.eq_iff,ik,jk,Ne.symm ik,Ne.symm jk] at f

end Switch29
