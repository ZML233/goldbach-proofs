import Conjectures.TriangleLogSaving.Je09.Rank
import Conjectures.TriangleLogSaving.Jr16.KeysB
import Conjectures.TriangleLogSaving.Jr16.Chain

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

/- Local rank of a B tile: the rows that are not inputs of the tile
determine every point of the tile. The A tile uses Je09's keys. -/
def weightB (j i : ℕ) := entry3 (keyB i) j

def combineB : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | r :: s => plus3 (keyB r) (combineB s)

lemma combineB_ok (s : List ℕ) (j : ℕ) (h : s.Nodup) :
    (entry3 (combineB s) j : ZMod 3) = ↑(∑ i ∈ s.toFinset, weightB j i) := by
  induction s with
  | nil => simp [combineB,entry3]
  | cons r s ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp h
    rw [combineB,plus3_ok,ih hs,List.toFinset_cons,
        sum_insert (by simpa using hn),Int.cast_add]
    rfl

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma keyB_cert0 : ∀ z : Fin 190, (cols (0 + z.val)).Nodup ∧ combineB (cols (0 + z.val)) = (2^(0 + z.val),0) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma keyB_cert1 : ∀ z : Fin 190, (cols (190 + z.val)).Nodup ∧ combineB (cols (190 + z.val)) = (2^(190 + z.val),0) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma keyB_cert2 : ∀ z : Fin 190, (cols (380 + z.val)).Nodup ∧ combineB (cols (380 + z.val)) = (2^(380 + z.val),0) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma keyB_cert3 : ∀ z : Fin 190, (cols (570 + z.val)).Nodup ∧ combineB (cols (570 + z.val)) = (2^(570 + z.val),0) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma keyB_cert4 : ∀ z : Fin 190, (cols (760 + z.val)).Nodup ∧ combineB (cols (760 + z.val)) = (2^(760 + z.val),0) := by decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma keyB_cert5 : ∀ z : Fin 177, (cols (950 + z.val)).Nodup ∧ combineB (cols (950 + z.val)) = (2^(950 + z.val),0) := by decide +kernel

lemma keyB_cert {i : ℕ} (hi : i < 1127) : (cols i).Nodup ∧ combineB (cols i) = (2^i,0) := by
  by_cases h0 : i < 190
  · have h : (cols (0 + (i - 0))).Nodup ∧ combineB (cols (0 + (i - 0))) = (2^(0 + (i - 0)),0) := keyB_cert0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 380
  · have h : (cols (190 + (i - 190))).Nodup ∧ combineB (cols (190 + (i - 190))) = (2^(190 + (i - 190)),0) := keyB_cert1 ⟨i - 190, by omega⟩
    rwa [show 190 + (i - 190) = i by omega] at h
  by_cases h2 : i < 570
  · have h : (cols (380 + (i - 380))).Nodup ∧ combineB (cols (380 + (i - 380))) = (2^(380 + (i - 380)),0) := keyB_cert2 ⟨i - 380, by omega⟩
    rwa [show 380 + (i - 380) = i by omega] at h
  by_cases h3 : i < 760
  · have h : (cols (570 + (i - 570))).Nodup ∧ combineB (cols (570 + (i - 570))) = (2^(570 + (i - 570)),0) := keyB_cert3 ⟨i - 570, by omega⟩
    rwa [show 570 + (i - 570) = i by omega] at h
  by_cases h4 : i < 950
  · have h : (cols (760 + (i - 760))).Nodup ∧ combineB (cols (760 + (i - 760))) = (2^(760 + (i - 760)),0) := keyB_cert4 ⟨i - 760, by omega⟩
    rwa [show 760 + (i - 760) = i by omega] at h
  have h : (cols (950 + (i - 950))).Nodup ∧ combineB (cols (950 + (i - 950))) = (2^(950 + (i - 950)),0) := keyB_cert5 ⟨i - 950, by omega⟩
  rwa [show 950 + (i - 950) = i by omega] at h

lemma dual_cardB {x : ℕ} (hx : x ∈ D) (j : ℕ) :
    ((∑ i ∈ C x, weightB j i : ℤ) : ZMod 3) = if x = j then 1 else 0 := by
  obtain ⟨hn,hc⟩ := keyB_cert (mem_range.mp hx)
  rw [C,← combineB_ok _ _ hn,hc]
  simp [entry3,Nat.testBit_two_pow]

lemma weightB_port {i : ℕ} (hi : i = 3 ∨ i = 70 ∨ i = 84 ∨ i = 98) (j : ℕ) :
    weightB j i = 0 := by
  have h : keyB i = (0,0) := by
    rcases hi with rfl|rfl|rfl|rfl <;> decide +kernel
  simp [weightB,h,entry3]

lemma local_rankB (d : ℕ → ℝ)
    (h : ∀ i ∈ I, ¬ (i = 3 ∨ i = 70 ∨ i = 84 ∨ i = 98) → (∑ x ∈ R i, d x) = 0) :
    ∀ x ∈ D, d x = 0 := by
  let A : Matrix (Fin 1127) (Fin 1127) ℤ :=
    Matrix.of fun j x => ∑ i ∈ C x.val, weightB j.val i
  have hm : A.map (fun z => (z : ZMod 3)) = 1 := by
    ext j x
    rw [Matrix.map_apply,Matrix.one_apply]
    change ((∑ i ∈ C x.val, weightB j.val i : ℤ) : ZMod 3) = _
    rw [dual_cardB (mem_range.mpr x.isLt)]
    simp [Fin.ext_iff,eq_comm]
  let v : Fin 1127 → ℝ := fun x => d x.val
  have he : (A.map (fun z => (z : ℝ))).mulVec v = 0 := by
    funext j
    change (∑ x : Fin 1127, ((∑ i ∈ C x.val, weightB j.val i : ℤ) : ℝ) * d x.val) = 0
    rw [Fin.sum_univ_eq_sum_range (fun x => ((∑ i ∈ C x, weightB j.val i : ℤ) : ℝ) * d x)]
    have eq (x) (hx : x ∈ D) :
        ((∑ i ∈ C x, weightB j.val i : ℤ) : ℝ) * d x =
          ∑ i ∈ I, if i ∈ C x then (weightB j.val i : ℝ) * d x else 0 := by
      rw [← sum_filter,col_filter hx,← sum_mul,Int.cast_sum]
    change (∑ x ∈ D, ((∑ i ∈ C x, weightB j.val i : ℤ) : ℝ) * d x) = 0
    rw [sum_congr rfl eq,sum_comm]
    apply sum_eq_zero
    intro i hi
    rw [← sum_filter,row_filter hi,← mul_sum]
    by_cases hp : i = 3 ∨ i = 70 ∨ i = 84 ∨ i = 98
    · simp [weightB_port hp]
    · simp [h i hi hp]
  have hv := rank_lift A hm he
  intro x hx
  exact congrFun hv ⟨x,mem_range.mp hx⟩

/- Rows of block k that are not inputs of block k determine the block. -/
lemma local_rank_at (k : ℕ) (d : ℕ → ℝ)
    (h : ∀ r ∈ I, ¬ inPort k r → (∑ x ∈ R r, d x) = 0) :
    ∀ x ∈ D, d x = 0 := by
  rcases Nat.mod_two_eq_zero_or_one k with hk|hk
  · exact local_rank d (fun i hi h4 => h i hi (by unfold inPort; omega))
  · exact local_rankB d (fun i hi hn => h i hi (by unfold inPort; omega))

end TLS09.J16
