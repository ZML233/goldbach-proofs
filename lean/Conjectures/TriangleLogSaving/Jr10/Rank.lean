import Conjectures.TriangleLogSaving.Jr10.Dense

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

lemma token_ok {i r : ℕ} {u : Bool} :
    (token i u).testBit (pos r) = true ↔ r ∈ bundle i u := by
  have inj : Function.Injective pos := by intro x y h; unfold pos at h;omega
  cases u <;> simp only [token,bundle,Nat.testBit_two_pow,Nat.testBit_or,inj.eq_iff,
    Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,Bool.or_eq_true,mem_insert,mem_singleton] <;> omega

lemma extra_ok {i j k r : ℕ} {u v w : Bool} :
    (extra i j k u v w).testBit (pos r) = true ↔
    (i = 151 ∧ j = 11 ∧ k = 161 ∧ u = true ∧ v = false ∧ w = true) ∧ r = 75 := by
  unfold extra
  split <;> rename_i h
  · simp [h,token_ok,bundle]
  · simp [h]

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
    vol (bv i u) (bv j v) (bv k w) (vec r) ≠ 0 ∨
    (i = 151 ∧ j = 11 ∧ k = 161 ∧ u = true ∧ v = false ∧ w = true) ∧ r = 75 := by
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
  apply or_iff_not_imp_left.mpr
  intro hn
  have he := not_not.mp hn
  have h0 := zero_bit hr e.1 he
  have t := congrArg (fun z : ℕ => z.testBit (pos r) = true) e.2
  simp only [Nat.testBit_or,Bool.or_eq_true,h0,token_ok,extra_ok,true_or] at t
  have hh := (Iff.of_eq t).mp trivial
  exact hh.resolve_left (by simpa only [mem_union] using ho)

end JuniorTen
