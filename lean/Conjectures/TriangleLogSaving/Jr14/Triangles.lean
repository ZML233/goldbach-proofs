import Conjectures.TriangleLogSaving.Jr14.Packed

/- SPDX-License-Identifier: Apache-2.0 -/

namespace TLS14
open Finset
open Puncture (V bil normal)

def stopBit (i : ℕ) := 2 ^ loc i
def firstMark (i : ℕ) := if i < 3 then stopBit i else if i = 4 then stopBit 3 else 0
def firstSet (i j k : ℕ) := stopBit 4 ||| firstMark i ||| firstMark j ||| firstMark k
def secondSet := stopBit 4 ||| stopBit 0 ||| stopBit 1 ||| stopBit 2
def entireSet (i j k : ℕ) := stopBit 4 ||| stopBit i ||| stopBit j ||| stopBit k

def removeLast (v : V) : V := ![v 0,v 1,v 2,0]
def onlyLast (v : V) : V := ![0,0,0,v 3]

def allWords (i j k : ℕ) (v : V) : Bool :=
  fitsWord (removeLast v) (firstSet i j k) &&
  fitsWord (onlyLast v) secondSet && fitsWord v (entireSet i j k)

def bv (i : ℕ) (u : Bool) : V := if u then vec i + vec (par i) else vec i
def choices (i : ℕ) := if i < 140 then [false] else [false,true]

def tcheck (i j k : ℕ) :=
  (choices i).all fun u => (choices j).all fun v => (choices k).all fun w =>
    allWords i j k (normal (bv i u) (bv j v) (bv k w))

def ahead (i : ℕ) :=
  (((rows i).flatMap cols).filter (fun j => decide (par i < par j))).dedup

def rootTest (i : ℕ) :=
  (ahead i).all fun j => (ahead j).all fun k =>
    (rb i &&& rb k == 0) || tcheck i j k

lemma next_row {i j : ℕ} (_hi : i ∈ I) (hj : j ∈ I)
    (h : ¬ Disjoint (R i) (R j)) (lt : par i < par j) : j ∈ ahead i := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  apply List.mem_dedup.mpr
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨x,List.mem_toFinset.mp hx,List.mem_toFinset.mp (row_col hj hy).2⟩,decide_eq_true lt⟩

lemma tested {i j k : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (p : par i < par j) (q : par j < par k)
    (a : ¬ Disjoint (R i) (R j)) (b : ¬ Disjoint (R j) (R k))
    (c : ¬ Disjoint (R i) (R k)) (h : rootTest i = true) : tcheck i j k = true := by
  have h1 := List.all_eq_true.mp h j (next_row hi hj a p)
  have h2 := List.all_eq_true.mp h1 k (next_row hj hk b q)
  refine (Bool.or_eq_true_iff.mp h2).resolve_left ?_
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp c
  intro h0
  have he : (rb i &&& rb k).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit,bit]
    exact ⟨hx,hy⟩
  rw [beq_iff_eq.mp h0] at he
  simp at he

lemma choice {i : ℕ} {u : Bool} (h : u = true → 140 ≤ i) : u ∈ choices i := by
  cases u <;> simp [choices] at *
  · split <;> simp
  · simp [h.not_gt]

lemma checked_words {i j k : ℕ} (h : tcheck i j k = true) {u v w : Bool}
    (hu : u = true → 140 ≤ i) (hv : v = true → 140 ≤ j) (hw : w = true → 140 ≤ k) :
    allWords i j k (normal (bv i u) (bv j v) (bv k w)) = true := by
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h u
    (choice hu)) v (choice hv)) w (choice hw)

lemma stop_at {i r : ℕ} : (stopBit i).testBit (loc r) = true ↔ i = r := by
  rw [stopBit,Nat.testBit_two_pow,decide_eq_true_eq]
  unfold loc
  omega

lemma mark_at {i r : ℕ} (h : (firstMark i).testBit (loc r) = true) :
    (r < 3 ∧ r = i) ∨ (r = 3 ∧ i = 4) := by
  unfold firstMark at h
  split at h
  · have := stop_at.mp h
    omega
  split at h
  · have := stop_at.mp h
    omega
  simp at h

def X (n v : V) : ℤ := bil (removeLast n) v
def Y (n v : V) : ℤ := bil (onlyLast n) v

lemma add_xy (n v : V) : X n v + Y n v = bil n v := by
  simp [X,Y,bil,removeLast,onlyLast]

lemma last_xy (n v : V) : Y n v = n 3 * v 3 := by
  simp [Y,bil,onlyLast]

lemma first_xy (n v : V) : X n v = n 0 * v 0 + n 1 * v 1 + n 2 * v 2 := by
  simp [X,bil,removeLast]

def Avoid (i j k r : ℕ) := r ≠ i ∧ r ≠ j ∧ r ≠ k

lemma residues {i j k r : ℕ} {n : V} (ha : allWords i j k n = true)
    (hr : r ∈ I) (hout : r ≠ 4) :
    ((r < 3 → Avoid i j k r) → (r = 3 → Avoid i j k 4) → ¬ modulus ∣ X n (vec r)) ∧
    (3 ≤ r → ¬ modulus ∣ Y n (vec r)) ∧
    (Avoid i j k r → ¬ modulus ∣ X n (vec r) + Y n (vec r)) := by
  simp only [allWords,Bool.and_eq_true] at ha
  refine ⟨?_,?_,?_⟩
  · intro h₁ h₂
    apply cert_word hr ha.1.1
    intro hAll
    simp only [firstSet,Nat.testBit_or,Bool.or_eq_true,stop_at] at hAll
    rcases hAll with ((h|h)|h)|h
    · exact hout h.symm
    all_goals
      rcases mark_at h with ⟨h',h''⟩|⟨h',h''⟩
      · have hu := h₁ h'
        unfold Avoid at hu
        omega
      · have hu := h₂ h'
        unfold Avoid at hu
        omega
  · intro hh
    apply cert_word hr ha.1.2
    intro hh'
    simp only [secondSet,Nat.testBit_or,Bool.or_eq_true,stop_at] at hh'
    omega
  · intro hn
    rw [add_xy]
    apply cert_word hr ha.2
    intro hh'
    simp only [entireSet,Nat.testBit_or,Bool.or_eq_true,stop_at] at hh'
    unfold Avoid at hn
    omega

end TLS14
