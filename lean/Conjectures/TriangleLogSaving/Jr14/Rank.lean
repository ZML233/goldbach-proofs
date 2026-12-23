import Conjectures.TriangleLogSaving.Jr14.Base
import Conjectures.TriangleLogSaving.Jr14.Keys

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS14
open Finset

/- A pair of bit sets encodes a vector over the field with three elements.
The two bits at one location are interpreted by subtraction. -/
def minusBits (a b : ℕ) := a ^^^ (a &&& b)

def plus3 (s t : ℕ × ℕ) : ℕ × ℕ :=
  let x := minusBits s.1 s.2
  let y := minusBits s.2 s.1
  let a := minusBits t.1 t.2
  let b := minusBits t.2 t.1
  (minusBits x (a ||| b) ||| minusBits a (x ||| y) ||| (y &&& b),
   minusBits y (a ||| b) ||| minusBits b (x ||| y) ||| (x &&& a))

def entry3 (v : ℕ × ℕ) (j : ℕ) : ℤ :=
  (if v.1.testBit j then 1 else 0) - (if v.2.testBit j then 1 else 0)

lemma plus3_ok (s t : ℕ × ℕ) (j : ℕ) :
    (entry3 (plus3 s t) j : ZMod 3) =
    (entry3 s j : ZMod 3) + (entry3 t j : ZMod 3) := by
  simp only [entry3,plus3,minusBits,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  generalize s.1.testBit j = a
  generalize s.2.testBit j = b
  generalize t.1.testBit j = c
  generalize t.2.testBit j = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def weight (j i : ℕ) := entry3 (key i) j

def combine3 : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | r :: s => plus3 (key r) (combine3 s)

lemma combine3_ok (s : List ℕ) (j : ℕ) (h : s.Nodup) :
    (entry3 (combine3 s) j : ZMod 3) = ↑(∑ i ∈ s.toFinset, weight j i) := by
  induction s with
  | nil => simp [combine3,entry3]
  | cons r s ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp h
    rw [combine3,plus3_ok,ih hs,List.toFinset_cons,
        sum_insert (by simpa using hn),Int.cast_add]
    rfl

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma key_cert0 : ∀ z : Fin 190, (cols (0 + z.val)).Nodup ∧ combine3 (cols (0 + z.val)) = (2^(0 + z.val),0) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma key_cert1 : ∀ z : Fin 190, (cols (190 + z.val)).Nodup ∧ combine3 (cols (190 + z.val)) = (2^(190 + z.val),0) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma key_cert2 : ∀ z : Fin 190, (cols (380 + z.val)).Nodup ∧ combine3 (cols (380 + z.val)) = (2^(380 + z.val),0) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma key_cert3 : ∀ z : Fin 190, (cols (570 + z.val)).Nodup ∧ combine3 (cols (570 + z.val)) = (2^(570 + z.val),0) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma key_cert4 : ∀ z : Fin 190, (cols (760 + z.val)).Nodup ∧ combine3 (cols (760 + z.val)) = (2^(760 + z.val),0) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma key_cert5 : ∀ z : Fin 179, (cols (950 + z.val)).Nodup ∧ combine3 (cols (950 + z.val)) = (2^(950 + z.val),0) := by decide +kernel

lemma key_cert {i : ℕ} (hi : i < 1129) : (cols i).Nodup ∧ combine3 (cols i) = (2^i,0) := by
  by_cases h0 : i < 190
  · have h : (cols (0 + (i - 0))).Nodup ∧ combine3 (cols (0 + (i - 0))) = (2^(0 + (i - 0)),0) := key_cert0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 380
  · have h : (cols (190 + (i - 190))).Nodup ∧ combine3 (cols (190 + (i - 190))) = (2^(190 + (i - 190)),0) := key_cert1 ⟨i - 190, by omega⟩
    rwa [show 190 + (i - 190) = i by omega] at h
  by_cases h2 : i < 570
  · have h : (cols (380 + (i - 380))).Nodup ∧ combine3 (cols (380 + (i - 380))) = (2^(380 + (i - 380)),0) := key_cert2 ⟨i - 380, by omega⟩
    rwa [show 380 + (i - 380) = i by omega] at h
  by_cases h3 : i < 760
  · have h : (cols (570 + (i - 570))).Nodup ∧ combine3 (cols (570 + (i - 570))) = (2^(570 + (i - 570)),0) := key_cert3 ⟨i - 570, by omega⟩
    rwa [show 570 + (i - 570) = i by omega] at h
  by_cases h4 : i < 950
  · have h : (cols (760 + (i - 760))).Nodup ∧ combine3 (cols (760 + (i - 760))) = (2^(760 + (i - 760)),0) := key_cert4 ⟨i - 760, by omega⟩
    rwa [show 760 + (i - 760) = i by omega] at h
  have h : (cols (950 + (i - 950))).Nodup ∧ combine3 (cols (950 + (i - 950))) = (2^(950 + (i - 950)),0) := key_cert5 ⟨i - 950, by omega⟩
  rwa [show 950 + (i - 950) = i by omega] at h

lemma dual_card {x : ℕ} (hx : x ∈ D) (j : ℕ) :
    ((∑ i ∈ C x, weight j i : ℤ) : ZMod 3) = if x = j then 1 else 0 := by
  obtain ⟨hn,hc⟩ := key_cert (mem_range.mp hx)
  rw [C,← combine3_ok _ _ hn,hc]
  simp [entry3,Nat.testBit_two_pow]

lemma weight_small {i : ℕ} (hi : i < 4) (j : ℕ) : weight j i = 0 := by
  have h : key i = (0,0) := (show ∀ k : Fin 4, key k = (0,0) by decide +kernel) ⟨i,hi⟩
  simp [weight,h,entry3]

lemma row_filter {r : ℕ} (hr : r ∈ I) : D.filter (fun x => r ∈ C x) = R r := by
  ext x
  rw [mem_filter]
  exact ⟨fun h => (col_row h.1 h.2).2, row_col hr⟩

lemma col_filter {x : ℕ} (hx : x ∈ D) : I.filter (fun r => r ∈ C x) = C x := by
  ext r
  rw [mem_filter]
  exact ⟨And.right,fun h => ⟨col_subset hx h,h⟩⟩

lemma rank_lift {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (h : A.map (fun z => (z : ZMod 3)) = 1) {v : n → ℝ}
    (he : (A.map (fun z => (z : ℝ))).mulVec v = 0) : v = 0 := by
  have hm : (A.det : ZMod 3) = 1 := by rw [Int.cast_det,h,Matrix.det_one]
  have hz : A.det ≠ 0 := fun ha => by simp [ha] at hm
  have hu : (A.map (fun z => (z : ℝ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hz
  apply Matrix.mulVec_injective_of_det_ne_zero hu
  rwa [Matrix.mulVec_zero]

lemma local_rank (d : ℕ → ℝ)
    (h : ∀ i ∈ I, 4 ≤ i → (∑ x ∈ R i, d x) = 0) :
    ∀ x ∈ D, d x = 0 := by
  let A : Matrix (Fin 1129) (Fin 1129) ℤ :=
    Matrix.of fun j x => ∑ i ∈ C x.val, weight j.val i
  have hm : A.map (fun z => (z : ZMod 3)) = 1 := by
    ext j x
    rw [Matrix.map_apply,Matrix.one_apply]
    change ((∑ i ∈ C x.val, weight j.val i : ℤ) : ZMod 3) = _
    rw [dual_card (mem_range.mpr x.isLt)]
    simp [Fin.ext_iff,eq_comm]
  let v : Fin 1129 → ℝ := fun x => d x.val
  have he : (A.map (fun z => (z : ℝ))).mulVec v = 0 := by
    funext j
    change (∑ x : Fin 1129, ((∑ i ∈ C x.val, weight j.val i : ℤ) : ℝ) * d x.val) = 0
    rw [Fin.sum_univ_eq_sum_range (fun x => ((∑ i ∈ C x, weight j.val i : ℤ) : ℝ) * d x)]
    have eq (x) (hx : x ∈ D) :
        ((∑ i ∈ C x, weight j.val i : ℤ) : ℝ) * d x =
          ∑ i ∈ I, if i ∈ C x then (weight j.val i : ℝ) * d x else 0 := by
      rw [← sum_filter,col_filter hx,← sum_mul,Int.cast_sum]
    change (∑ x ∈ D, ((∑ i ∈ C x, weight j.val i : ℤ) : ℝ) * d x) = 0
    rw [sum_congr rfl eq,sum_comm]
    apply sum_eq_zero
    intro i hi
    rw [← sum_filter,row_filter hi,← mul_sum]
    rcases lt_or_ge i 4 with h'|h'
    · simp [weight_small h']
    · simp [h i hi h']
  have hv := rank_lift A hm he
  intro x hx
  exact congrFun hv ⟨x,mem_range.mp hx⟩

end TLS14
