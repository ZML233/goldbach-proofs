import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Ring

namespace J12

def len (r : ℕ) : ℕ := if r < 5 then 7 else 9

structure Indexing (S : Finset ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  mem : ∀ r < 10, ∀ j < len r, f r j ∈ S
  inj : ∀ r < 10, ∀ j < len r, ∀ s < 10, ∀ k < len s, f r j = f s k → r = s ∧ j = k
  onto : ∀ x ∈ S, ∃ r < 10, ∃ j < len r, f r j = x

open Finset

theorem exists_indexing (S : Finset ℕ) (hc : S.card = 80) :
    ∃ f, Indexing S f := by
  classical
  let T : Finset (Σ _ : ℕ, ℕ) := (range 10).sigma (fun r => range (len r))
  have ht (r j : ℕ) : (⟨r,j⟩ : Σ _ : ℕ, ℕ) ∈ T ↔ r < 10 ∧ j < len r := by
    simp [T]
  have hcard : T.card = 80 := by unfold T; decide +kernel
  let e : ↥T ≃ ↥S := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcard.trans hc.symm)
  let f (r j : ℕ) := if h : (⟨r,j⟩ : Σ _ : ℕ, ℕ) ∈ T then (e ⟨⟨r,j⟩,h⟩).val else 0
  have atIdx (r j : ℕ) (h : (⟨r,j⟩ : Σ _ : ℕ, ℕ) ∈ T) :
      f r j = (e ⟨⟨r,j⟩,h⟩).val := by simp [f,h]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro r hr j hj
    rw [atIdx r j ((ht r j).mpr ⟨hr,hj⟩)]
    exact Subtype.property _
  · intro r hr j hj s hs k hk h
    rw [atIdx r j ((ht r j).mpr ⟨hr,hj⟩), atIdx s k ((ht s k).mpr ⟨hs,hk⟩)] at h
    have h' : (⟨r,j⟩ : Σ _ : ℕ, ℕ) = ⟨s,k⟩ :=
      congrArg Subtype.val (e.injective (Subtype.ext h))
    exact ⟨congrArg Sigma.fst h',congrArg (fun t : Σ _ : ℕ, ℕ => t.2) h'⟩
  · intro x hx
    obtain ⟨⟨⟨r,j⟩,h⟩,he⟩ := e.surjective ⟨x,hx⟩
    obtain ⟨hr,hj⟩ := (ht r j).mp h
    exact ⟨r,hr,j,hj,(atIdx r j h).trans (congrArg Subtype.val he)⟩

theorem Indexing.sum {S : Finset ℕ} {f : ℕ → ℕ → ℕ} (h : Indexing S f) (w : ℕ → ℝ) :
    (∑ x ∈ S, w x) = ∑ r ∈ Finset.range 10, ∑ j ∈ Finset.range (len r), w (f r j) := by
  symm
  rw [Finset.sum_sigma' (σ := fun _ : ℕ => ℕ)]
  refine Finset.sum_bij (fun t _ => f t.1 t.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨r,j⟩ ht
    simp only [mem_sigma,mem_range] at ht
    exact h.mem r ht.1 j ht.2
  · rintro ⟨r,j⟩ hr ⟨s,k⟩ hs he
    simp only [mem_sigma,mem_range] at hr hs
    obtain ⟨rfl,rfl⟩ := h.inj r hr.1 j hr.2 s hs.1 k hs.2 he
    rfl
  · intro x hx
    obtain ⟨r,hr,j,hj,he⟩ := h.onto x hx
    exact ⟨⟨r,j⟩,by simp [hr,hj],he⟩

end J12

namespace J12

def ea (f : ℕ → ℝ) (n j : ℕ) := f j + f ((j+1) % n)
def ep (f : ℕ → ℝ) := f 0 + f 1 + f 2
def eqt (f : ℕ → ℝ) := f 3 + f 4 + f 5

def CycConclusion (n i : ℕ) (f : ℕ → ℝ) : Prop :=
  (∑ j ∈ Finset.range n, f j) = f i ∧
  (i < 3 → ep f = f i) ∧
  (3 ≤ i → i < 6 → eqt f = f i) ∧
  (6 ≤ i → ep f + eqt f = 0) ∧
  (ep f = 0 → eqt f = 0 → f i = 0 → ∀ j < n, f j = 0) ∧
  ((∀ j < n, j ≠ i → ea f n j = 0) →
    (ep f = f i ∨ ep f = -f i) ∧ (eqt f = f i ∨ eqt f = -f i))

set_option maxHeartbeats 4000000 in
private lemma cyc7_0 (f : ℕ → ℝ)
    (h : ∀ j < 7, j ≠ 0 → (j+1) % 7 ≠ 0 → ea f 7 j = 0) :
    CycConclusion 7 0 f := by
  have e1 : f 1 + f 2 = 0 := h 1 (by decide) (by decide) (by decide)
  have e2 : f 2 + f 3 = 0 := h 2 (by decide) (by decide) (by decide)
  have e3 : f 3 + f 4 = 0 := h 3 (by decide) (by decide) (by decide)
  have e4 : f 4 + f 5 = 0 := h 4 (by decide) (by decide) (by decide)
  have e5 : f 5 + f 6 = 0 := h 5 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; linarith
  · intro hx hy; omega
  · intro hx; omega
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 6 + f 0 = 0 := hs 6 (by decide) (by decide)
    constructor
    · left; linarith
    · left; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc7_1 (f : ℕ → ℝ)
    (h : ∀ j < 7, j ≠ 1 → (j+1) % 7 ≠ 1 → ea f 7 j = 0) :
    CycConclusion 7 1 f := by
  have e2 : f 2 + f 3 = 0 := h 2 (by decide) (by decide) (by decide)
  have e3 : f 3 + f 4 = 0 := h 3 (by decide) (by decide) (by decide)
  have e4 : f 4 + f 5 = 0 := h 4 (by decide) (by decide) (by decide)
  have e5 : f 5 + f 6 = 0 := h 5 (by decide) (by decide) (by decide)
  have e6 : f 6 + f 0 = 0 := h 6 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; linarith
  · intro hx hy; omega
  · intro hx; omega
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 0 + f 1 = 0 := hs 0 (by decide) (by decide)
    constructor
    · left; linarith
    · right; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc7_2 (f : ℕ → ℝ)
    (h : ∀ j < 7, j ≠ 2 → (j+1) % 7 ≠ 2 → ea f 7 j = 0) :
    CycConclusion 7 2 f := by
  have e3 : f 3 + f 4 = 0 := h 3 (by decide) (by decide) (by decide)
  have e4 : f 4 + f 5 = 0 := h 4 (by decide) (by decide) (by decide)
  have e5 : f 5 + f 6 = 0 := h 5 (by decide) (by decide) (by decide)
  have e6 : f 6 + f 0 = 0 := h 6 (by decide) (by decide) (by decide)
  have e0 : f 0 + f 1 = 0 := h 0 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; linarith
  · intro hx hy; omega
  · intro hx; omega
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 1 + f 2 = 0 := hs 1 (by decide) (by decide)
    constructor
    · left; linarith
    · left; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc7_3 (f : ℕ → ℝ)
    (h : ∀ j < 7, j ≠ 3 → (j+1) % 7 ≠ 3 → ea f 7 j = 0) :
    CycConclusion 7 3 f := by
  have e4 : f 4 + f 5 = 0 := h 4 (by decide) (by decide) (by decide)
  have e5 : f 5 + f 6 = 0 := h 5 (by decide) (by decide) (by decide)
  have e6 : f 6 + f 0 = 0 := h 6 (by decide) (by decide) (by decide)
  have e0 : f 0 + f 1 = 0 := h 0 (by decide) (by decide) (by decide)
  have e1 : f 1 + f 2 = 0 := h 1 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; omega
  · intro hx hy; linarith
  · intro hx; omega
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 2 + f 3 = 0 := hs 2 (by decide) (by decide)
    constructor
    · right; linarith
    · left; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc7_4 (f : ℕ → ℝ)
    (h : ∀ j < 7, j ≠ 4 → (j+1) % 7 ≠ 4 → ea f 7 j = 0) :
    CycConclusion 7 4 f := by
  have e5 : f 5 + f 6 = 0 := h 5 (by decide) (by decide) (by decide)
  have e6 : f 6 + f 0 = 0 := h 6 (by decide) (by decide) (by decide)
  have e0 : f 0 + f 1 = 0 := h 0 (by decide) (by decide) (by decide)
  have e1 : f 1 + f 2 = 0 := h 1 (by decide) (by decide) (by decide)
  have e2 : f 2 + f 3 = 0 := h 2 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; omega
  · intro hx hy; linarith
  · intro hx; omega
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 3 + f 4 = 0 := hs 3 (by decide) (by decide)
    constructor
    · left; linarith
    · left; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc7_5 (f : ℕ → ℝ)
    (h : ∀ j < 7, j ≠ 5 → (j+1) % 7 ≠ 5 → ea f 7 j = 0) :
    CycConclusion 7 5 f := by
  have e6 : f 6 + f 0 = 0 := h 6 (by decide) (by decide) (by decide)
  have e0 : f 0 + f 1 = 0 := h 0 (by decide) (by decide) (by decide)
  have e1 : f 1 + f 2 = 0 := h 1 (by decide) (by decide) (by decide)
  have e2 : f 2 + f 3 = 0 := h 2 (by decide) (by decide) (by decide)
  have e3 : f 3 + f 4 = 0 := h 3 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; omega
  · intro hx hy; linarith
  · intro hx; omega
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 4 + f 5 = 0 := hs 4 (by decide) (by decide)
    constructor
    · right; linarith
    · left; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc7_6 (f : ℕ → ℝ)
    (h : ∀ j < 7, j ≠ 6 → (j+1) % 7 ≠ 6 → ea f 7 j = 0) :
    CycConclusion 7 6 f := by
  have e0 : f 0 + f 1 = 0 := h 0 (by decide) (by decide) (by decide)
  have e1 : f 1 + f 2 = 0 := h 1 (by decide) (by decide) (by decide)
  have e2 : f 2 + f 3 = 0 := h 2 (by decide) (by decide) (by decide)
  have e3 : f 3 + f 4 = 0 := h 3 (by decide) (by decide) (by decide)
  have e4 : f 4 + f 5 = 0 := h 4 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; omega
  · intro hx hy; omega
  · intro hx; linarith
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 5 + f 6 = 0 := hs 5 (by decide) (by decide)
    constructor
    · left; linarith
    · right; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc9_0 (f : ℕ → ℝ)
    (h : ∀ j < 9, j ≠ 0 → (j+1) % 9 ≠ 0 → ea f 9 j = 0) :
    CycConclusion 9 0 f := by
  have e1 : f 1 + f 2 = 0 := h 1 (by decide) (by decide) (by decide)
  have e2 : f 2 + f 3 = 0 := h 2 (by decide) (by decide) (by decide)
  have e3 : f 3 + f 4 = 0 := h 3 (by decide) (by decide) (by decide)
  have e4 : f 4 + f 5 = 0 := h 4 (by decide) (by decide) (by decide)
  have e5 : f 5 + f 6 = 0 := h 5 (by decide) (by decide) (by decide)
  have e6 : f 6 + f 7 = 0 := h 6 (by decide) (by decide) (by decide)
  have e7 : f 7 + f 8 = 0 := h 7 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; linarith
  · intro hx hy; omega
  · intro hx; omega
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 8 + f 0 = 0 := hs 8 (by decide) (by decide)
    constructor
    · left; linarith
    · left; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc9_1 (f : ℕ → ℝ)
    (h : ∀ j < 9, j ≠ 1 → (j+1) % 9 ≠ 1 → ea f 9 j = 0) :
    CycConclusion 9 1 f := by
  have e2 : f 2 + f 3 = 0 := h 2 (by decide) (by decide) (by decide)
  have e3 : f 3 + f 4 = 0 := h 3 (by decide) (by decide) (by decide)
  have e4 : f 4 + f 5 = 0 := h 4 (by decide) (by decide) (by decide)
  have e5 : f 5 + f 6 = 0 := h 5 (by decide) (by decide) (by decide)
  have e6 : f 6 + f 7 = 0 := h 6 (by decide) (by decide) (by decide)
  have e7 : f 7 + f 8 = 0 := h 7 (by decide) (by decide) (by decide)
  have e8 : f 8 + f 0 = 0 := h 8 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; linarith
  · intro hx hy; omega
  · intro hx; omega
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 0 + f 1 = 0 := hs 0 (by decide) (by decide)
    constructor
    · left; linarith
    · right; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc9_2 (f : ℕ → ℝ)
    (h : ∀ j < 9, j ≠ 2 → (j+1) % 9 ≠ 2 → ea f 9 j = 0) :
    CycConclusion 9 2 f := by
  have e3 : f 3 + f 4 = 0 := h 3 (by decide) (by decide) (by decide)
  have e4 : f 4 + f 5 = 0 := h 4 (by decide) (by decide) (by decide)
  have e5 : f 5 + f 6 = 0 := h 5 (by decide) (by decide) (by decide)
  have e6 : f 6 + f 7 = 0 := h 6 (by decide) (by decide) (by decide)
  have e7 : f 7 + f 8 = 0 := h 7 (by decide) (by decide) (by decide)
  have e8 : f 8 + f 0 = 0 := h 8 (by decide) (by decide) (by decide)
  have e0 : f 0 + f 1 = 0 := h 0 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; linarith
  · intro hx hy; omega
  · intro hx; omega
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 1 + f 2 = 0 := hs 1 (by decide) (by decide)
    constructor
    · left; linarith
    · left; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc9_3 (f : ℕ → ℝ)
    (h : ∀ j < 9, j ≠ 3 → (j+1) % 9 ≠ 3 → ea f 9 j = 0) :
    CycConclusion 9 3 f := by
  have e4 : f 4 + f 5 = 0 := h 4 (by decide) (by decide) (by decide)
  have e5 : f 5 + f 6 = 0 := h 5 (by decide) (by decide) (by decide)
  have e6 : f 6 + f 7 = 0 := h 6 (by decide) (by decide) (by decide)
  have e7 : f 7 + f 8 = 0 := h 7 (by decide) (by decide) (by decide)
  have e8 : f 8 + f 0 = 0 := h 8 (by decide) (by decide) (by decide)
  have e0 : f 0 + f 1 = 0 := h 0 (by decide) (by decide) (by decide)
  have e1 : f 1 + f 2 = 0 := h 1 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; omega
  · intro hx hy; linarith
  · intro hx; omega
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 2 + f 3 = 0 := hs 2 (by decide) (by decide)
    constructor
    · right; linarith
    · left; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc9_4 (f : ℕ → ℝ)
    (h : ∀ j < 9, j ≠ 4 → (j+1) % 9 ≠ 4 → ea f 9 j = 0) :
    CycConclusion 9 4 f := by
  have e5 : f 5 + f 6 = 0 := h 5 (by decide) (by decide) (by decide)
  have e6 : f 6 + f 7 = 0 := h 6 (by decide) (by decide) (by decide)
  have e7 : f 7 + f 8 = 0 := h 7 (by decide) (by decide) (by decide)
  have e8 : f 8 + f 0 = 0 := h 8 (by decide) (by decide) (by decide)
  have e0 : f 0 + f 1 = 0 := h 0 (by decide) (by decide) (by decide)
  have e1 : f 1 + f 2 = 0 := h 1 (by decide) (by decide) (by decide)
  have e2 : f 2 + f 3 = 0 := h 2 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; omega
  · intro hx hy; linarith
  · intro hx; omega
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 3 + f 4 = 0 := hs 3 (by decide) (by decide)
    constructor
    · left; linarith
    · left; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc9_5 (f : ℕ → ℝ)
    (h : ∀ j < 9, j ≠ 5 → (j+1) % 9 ≠ 5 → ea f 9 j = 0) :
    CycConclusion 9 5 f := by
  have e6 : f 6 + f 7 = 0 := h 6 (by decide) (by decide) (by decide)
  have e7 : f 7 + f 8 = 0 := h 7 (by decide) (by decide) (by decide)
  have e8 : f 8 + f 0 = 0 := h 8 (by decide) (by decide) (by decide)
  have e0 : f 0 + f 1 = 0 := h 0 (by decide) (by decide) (by decide)
  have e1 : f 1 + f 2 = 0 := h 1 (by decide) (by decide) (by decide)
  have e2 : f 2 + f 3 = 0 := h 2 (by decide) (by decide) (by decide)
  have e3 : f 3 + f 4 = 0 := h 3 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; omega
  · intro hx hy; linarith
  · intro hx; omega
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 4 + f 5 = 0 := hs 4 (by decide) (by decide)
    constructor
    · right; linarith
    · left; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc9_6 (f : ℕ → ℝ)
    (h : ∀ j < 9, j ≠ 6 → (j+1) % 9 ≠ 6 → ea f 9 j = 0) :
    CycConclusion 9 6 f := by
  have e7 : f 7 + f 8 = 0 := h 7 (by decide) (by decide) (by decide)
  have e8 : f 8 + f 0 = 0 := h 8 (by decide) (by decide) (by decide)
  have e0 : f 0 + f 1 = 0 := h 0 (by decide) (by decide) (by decide)
  have e1 : f 1 + f 2 = 0 := h 1 (by decide) (by decide) (by decide)
  have e2 : f 2 + f 3 = 0 := h 2 (by decide) (by decide) (by decide)
  have e3 : f 3 + f 4 = 0 := h 3 (by decide) (by decide) (by decide)
  have e4 : f 4 + f 5 = 0 := h 4 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; omega
  · intro hx hy; omega
  · intro hx; linarith
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 5 + f 6 = 0 := hs 5 (by decide) (by decide)
    constructor
    · left; linarith
    · right; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc9_7 (f : ℕ → ℝ)
    (h : ∀ j < 9, j ≠ 7 → (j+1) % 9 ≠ 7 → ea f 9 j = 0) :
    CycConclusion 9 7 f := by
  have e8 : f 8 + f 0 = 0 := h 8 (by decide) (by decide) (by decide)
  have e0 : f 0 + f 1 = 0 := h 0 (by decide) (by decide) (by decide)
  have e1 : f 1 + f 2 = 0 := h 1 (by decide) (by decide) (by decide)
  have e2 : f 2 + f 3 = 0 := h 2 (by decide) (by decide) (by decide)
  have e3 : f 3 + f 4 = 0 := h 3 (by decide) (by decide) (by decide)
  have e4 : f 4 + f 5 = 0 := h 4 (by decide) (by decide) (by decide)
  have e5 : f 5 + f 6 = 0 := h 5 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; omega
  · intro hx hy; omega
  · intro hx; linarith
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 6 + f 7 = 0 := hs 6 (by decide) (by decide)
    constructor
    · right; linarith
    · left; linarith

set_option maxHeartbeats 4000000 in
private lemma cyc9_8 (f : ℕ → ℝ)
    (h : ∀ j < 9, j ≠ 8 → (j+1) % 9 ≠ 8 → ea f 9 j = 0) :
    CycConclusion 9 8 f := by
  have e0 : f 0 + f 1 = 0 := h 0 (by decide) (by decide) (by decide)
  have e1 : f 1 + f 2 = 0 := h 1 (by decide) (by decide) (by decide)
  have e2 : f 2 + f 3 = 0 := h 2 (by decide) (by decide) (by decide)
  have e3 : f 3 + f 4 = 0 := h 3 (by decide) (by decide) (by decide)
  have e4 : f 4 + f 5 = 0 := h 4 (by decide) (by decide) (by decide)
  have e5 : f 5 + f 6 = 0 := h 5 (by decide) (by decide) (by decide)
  have e6 : f 6 + f 7 = 0 := h 6 (by decide) (by decide) (by decide)
  unfold CycConclusion ep eqt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
    linarith
  · intro hx; omega
  · intro hx hy; omega
  · intro hx; linarith
  · intro hp hq hz j hj
    interval_cases j <;> linarith
  · intro hs
    have e : f 7 + f 8 = 0 := hs 7 (by decide) (by decide)
    constructor
    · left; linarith
    · right; linarith

set_option maxHeartbeats 4000000 in
private lemma cycZero7 (f : ℕ → ℝ) (h : ∀ j < 7, ea f 7 j = 0) :
    ∀ j < 7, f j = 0 := by
  have e0 : f 0 + f 1 = 0 := h 0 (by decide)
  have e1 : f 1 + f 2 = 0 := h 1 (by decide)
  have e2 : f 2 + f 3 = 0 := h 2 (by decide)
  have e3 : f 3 + f 4 = 0 := h 3 (by decide)
  have e4 : f 4 + f 5 = 0 := h 4 (by decide)
  have e5 : f 5 + f 6 = 0 := h 5 (by decide)
  have e6 : f 6 + f 0 = 0 := h 6 (by decide)
  intro j hj
  interval_cases j <;> linarith

set_option maxHeartbeats 4000000 in
private lemma cycZero9 (f : ℕ → ℝ) (h : ∀ j < 9, ea f 9 j = 0) :
    ∀ j < 9, f j = 0 := by
  have e0 : f 0 + f 1 = 0 := h 0 (by decide)
  have e1 : f 1 + f 2 = 0 := h 1 (by decide)
  have e2 : f 2 + f 3 = 0 := h 2 (by decide)
  have e3 : f 3 + f 4 = 0 := h 3 (by decide)
  have e4 : f 4 + f 5 = 0 := h 4 (by decide)
  have e5 : f 5 + f 6 = 0 := h 5 (by decide)
  have e6 : f 6 + f 7 = 0 := h 6 (by decide)
  have e7 : f 7 + f 8 = 0 := h 7 (by decide)
  have e8 : f 8 + f 0 = 0 := h 8 (by decide)
  intro j hj
  interval_cases j <;> linarith

theorem cyc (n i : ℕ) (f : ℕ → ℝ)
    (hn : n = 7 ∨ n = 9) (hi : i < n)
    (h : ∀ j < n, j ≠ i → (j+1) % n ≠ i → ea f n j = 0) :
    (∑ j ∈ Finset.range n, f j) = f i ∧
    (i < 3 → ep f = f i) ∧
    (3 ≤ i → i < 6 → eqt f = f i) ∧
    (6 ≤ i → ep f + eqt f = 0) ∧
    (ep f = 0 → eqt f = 0 → f i = 0 → ∀ j < n, f j = 0) ∧
    ((∀ j < n, j ≠ i → ea f n j = 0) →
      (ep f = f i ∨ ep f = -f i) ∧ (eqt f = f i ∨ eqt f = -f i)) := by
  rcases hn with rfl | rfl
  · interval_cases i
    · exact cyc7_0 f h
    · exact cyc7_1 f h
    · exact cyc7_2 f h
    · exact cyc7_3 f h
    · exact cyc7_4 f h
    · exact cyc7_5 f h
    · exact cyc7_6 f h
  · interval_cases i
    · exact cyc9_0 f h
    · exact cyc9_1 f h
    · exact cyc9_2 f h
    · exact cyc9_3 f h
    · exact cyc9_4 f h
    · exact cyc9_5 f h
    · exact cyc9_6 f h
    · exact cyc9_7 f h
    · exact cyc9_8 f h

theorem cyc_zero (n : ℕ) (f : ℕ → ℝ) (hn : n = 7 ∨ n = 9)
    (h : ∀ j < n, ea f n j = 0) : ∀ j < n, f j = 0 := by
  rcases hn with rfl | rfl
  · exact cycZero7 f h
  · exact cycZero9 f h

end J12

namespace J12

noncomputable def valSum (U : Finset ℕ) (w : ℕ → ℝ) := ∑ x ∈ U, w x

def bad (D U : Finset ℕ) (w v : ℕ → ℝ) : Prop :=
  2 * (valSum U w + valSum U v) = valSum D w + valSum D v

def good (D : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 170 ≤ (D.filter fun x => 0 < w x).card

noncomputable def readSq (D U : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2

section Basic

variable {D U V : Finset ℕ} {w v : ℕ → ℝ}

private theorem valSum_lt (hD : D.card = 171) (hw : good D w)
    (hUV : U ⊆ V) (hV : V ⊆ D) (h : U.card + 2 ≤ V.card) :
    valSum U w < valSum V w := by
  have ex : ∃ i ∈ V \ U, 0 < w i := by
    by_contra hn
    let P := D.filter fun i => 0 < w i
    have hs : V \ U ⊆ D \ P := by
      intro i hi
      refine Finset.mem_sdiff.mpr ⟨hV (Finset.mem_sdiff.mp hi).1, ?_⟩
      intro hp
      exact hn ⟨i, hi, (Finset.mem_filter.mp hp).2⟩
    have hp : 170 ≤ P.card := hw.2
    have hc := Finset.card_sdiff_add_card_eq_card (show P ⊆ D from Finset.filter_subset _ _)
    have hu := Finset.card_sdiff_add_card_eq_card hUV
    have hs' := Finset.card_le_card hs
    omega
  obtain ⟨i, hi, hpos⟩ := ex
  obtain ⟨hit, his⟩ := Finset.mem_sdiff.mp hi
  exact Finset.sum_lt_sum_of_subset hUV hit his hpos (fun j hj _ => hw.1 j (hV hj))

theorem bad_meet (hD : D.card = 171) (hw : good D w) (hv : good D v)
    (hU : U ⊆ D) (hV : V ⊆ D) (cu : U.card ≤ 30) (cv : V.card ≤ 30)
    (bu : bad D U w v) (bv : bad D V w v) : ¬ Disjoint U V := by
  intro dis
  have hs := Finset.union_subset hU hV
  have hc : (U ∪ V).card + 2 ≤ D.card := by
    have := Finset.card_union_le U V
    omega
  have lw := valSum_lt hD hw hs (Finset.Subset.refl D) hc
  have lv := valSum_lt hD hv hs (Finset.Subset.refl D) hc
  unfold bad at bu bv
  unfold valSum at bu bv lw lv
  rw [Finset.sum_union dis] at lw lv
  linarith

theorem bad_not_subset (hD : D.card = 171) (hw : good D w) (hv : good D v)
    (_hU : U ⊆ D) (hV : V ⊆ D) (bu : bad D U w v) (bv : bad D V w v)
    (h : U.card + 2 ≤ V.card) : ¬ U ⊆ V := by
  intro hs
  have lw := valSum_lt hD hw hs hV h
  have lv := valSum_lt hD hv hs hV h
  unfold bad at bu bv
  linarith

private theorem readSq_eq (hU : U ⊆ D) (w : ℕ → ℝ) :
    readSq D U w = (valSum D w - 2 * valSum U w)^2 := by
  unfold readSq valSum
  rw [← Finset.sum_sdiff hU, ← Finset.sum_sdiff (f := w) hU]
  have h₁ : (∑ x ∈ D \ U, if x ∈ U then -w x else w x) = ∑ x ∈ D \ U, w x :=
    Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.mem_sdiff.mp hx).2
  have h₂ : (∑ x ∈ U, if x ∈ U then -w x else w x) = - ∑ x ∈ U, w x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => ite_eq_left hx
  rw [h₁, h₂]
  ring

theorem normal_diff (hU : U ⊆ D) (hr : readSq D U w = readSq D U v)
    (hn : ¬ bad D U w v) :
    2 * (valSum U w - valSum U v) = valSum D w - valSum D v := by
  rw [readSq_eq hU, readSq_eq hU] at hr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with he | he
  · linarith
  · exact (hn (by unfold bad; linarith)).elim

end Basic

private theorem point_of_bad {D U : Finset ℕ} {w v : ℕ → ℝ} {x : ℕ}
    (hD : D.card = 171) (hw : good D w) (hv : good D v)
    (hu : U ⊆ D) (cu : U.card ≤ 30) (bu : bad D U w v)
    (hx : x ∈ D) (hn : x ∉ U) (hr : readSq D {x} w = readSq D {x} v) :
    2 * (w x - v x) = valSum D w - valSum D v := by
  have hsub : ({x} : Finset ℕ) ⊆ D := Finset.singleton_subset_iff.mpr hx
  have hnb : ¬ bad D {x} w v := by
    intro bx
    exact bad_meet hD hw hv hsub hu (by simp) cu bx bu (Finset.disjoint_singleton_left.mpr hn)
  simpa only [valSum, Finset.sum_singleton] using normal_diff hsub hr hnb

theorem out_of_bad {D S U : Finset ℕ} {w v : ℕ → ℝ}
    (hD : D.card = 171) (hw : good D w) (hv : good D v)
    (out : ∀ x ∈ D \ S, readSq D {x} w = readSq D {x} v)
    (hsub : S ⊆ D) (hu : U ⊆ S) (cu : U.card ≤ 30) (bu : bad D U w v) :
    ∀ x ∈ D \ S, 2 * (w x - v x) = valSum D w - valSum D v := by
  intro x hx
  obtain ⟨hd, hn⟩ := Finset.mem_sdiff.mp hx
  exact point_of_bad hD hw hv (hu.trans hsub) cu bu hd (fun h => hn (hu h)) (out x hx)

theorem out_zero {D S : Finset ℕ} {w v : ℕ → ℝ}
    (hD : D.card = 171) (hw : good D w) (hv : good D v)
    (out : ∀ x ∈ D \ S, readSq D {x} w = readSq D {x} v)
    (ht : valSum D w = valSum D v) (hs : valSum S w = valSum S v)
    (hsub : S ⊆ D) : ∀ x ∈ D \ S, w x = v x := by
  intro x hx
  have hsing : ({x} : Finset ℕ) ⊆ D :=
    Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hx).1
  by_cases hb : bad D {x} w v
  · have he : ∑ y ∈ (D \ S).erase x, w y = ∑ y ∈ (D \ S).erase x, v y := by
      apply Finset.sum_congr rfl
      intro y hy
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy
      have heq := point_of_bad hD hw hv hsing (by simp) hb (Finset.mem_sdiff.mp hmem).1
        (by simpa only [Finset.mem_singleton] using hne) (out y hmem)
      linarith
    unfold valSum at ht hs
    rw [← Finset.sum_sdiff (f := w) hsub, ← Finset.sum_sdiff (f := v) hsub,
      ← Finset.sum_erase_add _ w hx, ← Finset.sum_erase_add _ v hx] at ht
    linarith
  · have he := normal_diff hsing (out x hx) hb
    simp only [valSum, Finset.sum_singleton] at he ht
    linarith

end J12

namespace J12
open Finset

theorem total_id {D S : Finset ℕ} {w v : ℕ → ℝ} {c : ℝ}
    (hD : D.card = 171) (hS : S.card = 80) (hsub : S ⊆ D)
    (hc : c = (∑ x ∈ D, w x) - ∑ x ∈ D, v x)
    (ho : ∀ x ∈ D \ S, 2 * (w x - v x) = c) :
    (∑ x ∈ S, (4 * (w x - v x) - c)) = -258 * c := by
  have he : (D \ S).card = 91 := by rw [card_sdiff_of_subset hsub,hD,hS]
  have hs : (∑ x ∈ D \ S, 2 * (w x - v x)) = ∑ _x ∈ D \ S, c :=
    sum_congr rfl ho
  rw [← mul_sum,sum_const,he,nsmul_eq_mul] at hs
  rw [← sum_sub_distrib, ← sum_sdiff hsub] at hc
  rw [sum_sub_distrib,← mul_sum,sum_const,hS,nsmul_eq_mul]
  norm_num at hc hs ⊢
  linarith

theorem block_id {U : Finset ℕ} {w v : ℕ → ℝ} {c : ℝ}
    (hu : U.card = 30)
    (h : 2 * ((∑ x ∈ U, w x) - ∑ x ∈ U, v x) = c) :
    (∑ x ∈ U, (4 * (w x - v x) - c)) = -28 * c := by
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,hu,nsmul_eq_mul]
  norm_num
  linarith

end J12

namespace J12

def edge (f : ℕ → ℕ → ℕ) (r j : ℕ) : Finset ℕ :=
  {f r j, f r ((j+1) % len r)}

private theorem star_next_lt (r j : ℕ) : (j+1) % len r < len r := by
  apply Nat.mod_lt
  unfold len
  split <;> decide

theorem intersect_indices {S : Finset ℕ} {f : ℕ → ℕ → ℕ} (hf : Indexing S f)
    {r i s j : ℕ} (hr : r < 10) (hi : i < len r) (hs : s < 10) (hj : j < len s)
    (h : ¬ Disjoint (edge f r i) (edge f s j)) :
    r = s ∧ (i = j ∨ (i+1) % len r = j ∨ (j+1) % len r = i) := by
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp h
  simp only [edge,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨a,b⟩ := hf.inj r hr i hi s hs j hj (hx.symm.trans hy)
    exact ⟨a,.inl b⟩
  · obtain ⟨rfl,b⟩ := hf.inj r hr i hi s hs _ (star_next_lt s j) (hx.symm.trans hy)
    exact ⟨rfl,.inr (.inr b.symm)⟩
  · obtain ⟨rfl,b⟩ := hf.inj r hr _ (star_next_lt r i) s hs j hj (hx.symm.trans hy)
    exact ⟨rfl,.inr (.inl b)⟩
  · obtain ⟨rfl,b⟩ := hf.inj r hr _ (star_next_lt r i) s hs _ (star_next_lt s j) (hx.symm.trans hy)
    refine ⟨rfl,.inl ?_⟩
    have hl : len r = 7 ∨ len r = 9 := by unfold len; split <;> simp
    rcases hl with hl | hl <;> rw [hl] at hi hj b <;> omega

private theorem star_no_triangle {r i j k : ℕ}
    (hi : i < len r) (hj : j < len r) (hk : k < len r)
    (hne : i ≠ j)
    (ha : i = j ∨ (i+1) % len r = j ∨ (j+1) % len r = i)
    (hb : i = k ∨ (i+1) % len r = k ∨ (k+1) % len r = i)
    (hc : j = k ∨ (j+1) % len r = k ∨ (k+1) % len r = j) :
    k = i ∨ k = j := by
  have hl : len r = 7 ∨ len r = 9 := by unfold len; split <;> simp
  rcases hl with hl | hl <;> rw [hl] at hi hj hk ha hb hc <;> omega

lemma edge_sub {S f} (hf : Indexing S f) {r j : ℕ} (hr : r < 10) (hj : j < len r) :
    edge f r j ⊆ S := by
  intro x hx
  simp only [edge,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with h | h
  · rw [h]; exact hf.mem r hr j hj
  · rw [h]; exact hf.mem r hr _ (star_next_lt r j)

lemma edge_ne {S f} (hf : Indexing S f) {r j : ℕ} (hr : r < 10) (hj : j < len r) :
    f r j ≠ f r ((j+1) % len r) := by
  intro h
  have he := (hf.inj r hr j hj r hr _ (star_next_lt r j) h).2
  have hl : len r = 7 ∨ len r = 9 := by unfold len; split <;> simp
  rcases hl with hl | hl <;> rw [hl] at hj he <;> omega

theorem star {S f} (hf : Indexing S f) (B : ℕ → ℕ → Prop)
    (hb : ∃ r < 10, ∃ j < len r, B r j)
    (meet : ∀ r < 10, ∀ j < len r, ∀ s < 10, ∀ k < len s, B r j → B s k →
      ¬ Disjoint (edge f r j) (edge f s k)) :
    ∃ r < 10, ∃ i < len r, B r i ∧
      (∀ s < 10, ∀ k < len s, B s k → s = r ∧ (k = i ∨ (k+1) % len r = i)) := by
  obtain ⟨r,hr,i,hi,bi⟩ := hb
  refine ⟨r,hr,?_⟩
  by_cases hnext : B r ((i+1) % len r)
  · let j := (i+1) % len r
    have hj : j < len r := star_next_lt r i
    have hne : i ≠ j := fun h => edge_ne hf hr hi (congrArg (f r) h)
    refine ⟨j,hj,hnext,?_⟩
    intro s hs k hk bk
    obtain ⟨rfl, hik⟩ := intersect_indices hf hr hi hs hk (meet r hr i hi s hs k hk bi bk)
    have hjk := (intersect_indices hf hr hj hr hk (meet r hr j hj r hr k hk hnext bk)).2
    have hij : i = j ∨ (i+1) % len r = j ∨ (j+1) % len r = i := .inr (.inl rfl)
    refine ⟨rfl,?_⟩
    rcases star_no_triangle hi hj hk hne hij hik hjk with h | h
    · exact Or.inr (h ▸ rfl)
    · exact Or.inl h
  · refine ⟨i,hi,bi,?_⟩
    intro s hs k hk bk
    obtain ⟨rfl,hik⟩ := intersect_indices hf hr hi hs hk (meet r hr i hi s hs k hk bi bk)
    refine ⟨rfl,?_⟩
    rcases hik with h | h | h
    · exact Or.inl h.symm
    · exact (hnext (h.symm ▸ bk)).elim
    · exact Or.inr h

end J12

namespace J12

open Finset

def block (f : ℕ → ℕ → ℕ) (b : ℕ) : Finset ℕ :=
  (range 10).biUnion fun r => ({f r b, f r (b+1), f r (b+2)} : Finset ℕ)

def masks (D S : Finset ℕ) (f : ℕ → ℕ → ℕ) : Finset (Finset ℕ) :=
  ((range 10).biUnion fun r => (range (len r)).image (edge f r)) ∪
    ((D \ S).image fun x => ({x} : Finset ℕ)) ∪ {block f 0, block f 3}

variable {D S : Finset ℕ} {f : ℕ → ℕ → ℕ}

private theorem mask_len (r : ℕ) : 7 ≤ len r := by unfold len; split <;> decide

private theorem mask_index {r b x : ℕ}
    (hx : x ∈ ({f r b, f r (b+1), f r (b+2)} : Finset ℕ)) :
    ∃ i, b ≤ i ∧ i ≤ b+2 ∧ x = f r i := by
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with hx | hx | hx
  · exact ⟨b, le_rfl, by omega, hx⟩
  · exact ⟨b+1, by omega, by omega, hx⟩
  · exact ⟨b+2, by omega, le_rfl, hx⟩

theorem block_sub (hf : Indexing S f) {b : ℕ} (hb : b ≤ 3) : block f b ⊆ S := by
  intro x hx
  obtain ⟨r, hr, hx⟩ := mem_biUnion.mp hx
  obtain ⟨i, _, hi, rfl⟩ := mask_index hx
  have := mask_len r
  exact hf.mem r (mem_range.mp hr) i (by omega)

theorem blocks_disjoint (hf : Indexing S f) : Disjoint (block f 0) (block f 3) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨r, hr, hx⟩ := mem_biUnion.mp hx
  obtain ⟨s, hs, hy⟩ := mem_biUnion.mp hy
  obtain ⟨i, _, hi, hei⟩ := mask_index hx
  obtain ⟨j, hj, hj', hej⟩ := mask_index hy
  have lr := mask_len r
  have ls := mask_len s
  have he := (hf.inj r (mem_range.mp hr) i (by omega) s (mem_range.mp hs) j
    (by omega) (hei.symm.trans hej)).2
  omega

private theorem mask_disjoint (hf : Indexing S f) {b : ℕ} (hb : b ≤ 3) :
    Set.PairwiseDisjoint (↑(range 10) : Set ℕ)
      (fun r => ({f r b, f r (b+1), f r (b+2)} : Finset ℕ)) := by
  intro r hr s hs hne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, _, hi, hei⟩ := mask_index hx
  obtain ⟨j, _, hj, hej⟩ := mask_index hy
  have lr := mask_len r
  have ls := mask_len s
  exact hne (hf.inj r (mem_range.mp hr) i (by omega) s (mem_range.mp hs) j
    (by omega) (hei.symm.trans hej)).1

private theorem mask_distinct (hf : Indexing S f) {b r : ℕ} (hb : b ≤ 3) (hr : r < 10) :
    f r b ∉ ({f r (b+1), f r (b+2)} : Finset ℕ) ∧ f r (b+1) ≠ f r (b+2) := by
  have h := mask_len r
  have neq (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) (hne : i ≠ j) : f r i ≠ f r j :=
    fun he => hne (hf.inj r hr i (by omega) r hr j (by omega) he).2
  simp only [mem_insert, mem_singleton, not_or]
  exact ⟨⟨neq _ _ (by omega) (by omega) (by omega),
    neq _ _ (by omega) (by omega) (by omega)⟩, neq _ _ (by omega) (by omega) (by omega)⟩

theorem block_card (hf : Indexing S f) {b : ℕ} (hb : b ≤ 3) : (block f b).card = 30 := by
  unfold block
  rw [card_biUnion (mask_disjoint hf hb)]
  calc
    _ = ∑ _r ∈ range 10, (3 : ℕ) := by
      refine sum_congr rfl (fun r hr => ?_)
      obtain ⟨h1,h2⟩ := mask_distinct hf hb (mem_range.mp hr)
      rw [card_insert_of_notMem h1, card_pair h2]
    _ = 30 := by simp

theorem block_sum (hf : Indexing S f) {b : ℕ} (hb : b ≤ 3) (w : ℕ → ℝ) :
    (∑ x ∈ block f b, w x) = ∑ r ∈ range 10, (w (f r b) + w (f r (b+1)) + w (f r (b+2))) := by
  unfold block
  rw [sum_biUnion (mask_disjoint hf hb)]
  refine sum_congr rfl (fun r hr => ?_)
  obtain ⟨h1,h2⟩ := mask_distinct hf hb (mem_range.mp hr)
  rw [sum_insert h1, sum_insert (by simpa using h2), sum_singleton, add_assoc]

theorem edge_mem (D S : Finset ℕ) (f : ℕ → ℕ → ℕ) {r j : ℕ}
    (hr : r < 10) (hj : j < len r) : edge f r j ∈ masks D S f := by
  apply mem_union_left
  apply mem_union_left
  exact mem_biUnion.mpr ⟨r, mem_range.mpr hr, mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩⟩

theorem single_mem (f : ℕ → ℕ → ℕ) {x : ℕ} (hx : x ∈ D \ S) :
    ({x} : Finset ℕ) ∈ masks D S f := by
  apply mem_union_left
  apply mem_union_right
  exact mem_image.mpr ⟨x, hx, rfl⟩

theorem block_mem (D S : Finset ℕ) (f : ℕ → ℕ → ℕ) {b : ℕ} (hb : b = 0 ∨ b = 3) :
    block f b ∈ masks D S f := by
  apply mem_union_right
  rcases hb with rfl | rfl <;> simp

theorem masks_card (f : ℕ → ℕ → ℕ) (hD : D.card = 171) (hS : S.card = 80)
    (hsub : S ⊆ D) : (masks D S f).card ≤ 173 := by
  have hE : ((range 10).biUnion fun r => (range (len r)).image (edge f r)).card ≤ 80 := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ r ∈ range 10, len r := by
        refine Finset.sum_le_sum fun r _ => ?_
        exact card_image_le.trans (le_of_eq (card_range _))
      _ = 80 := by decide +kernel
  have hP : ((D \ S).image fun x => ({x} : Finset ℕ)).card ≤ 91 := by
    refine card_image_le.trans ?_
    rw [card_sdiff_of_subset hsub, hD, hS]
  have hB : ({block f 0, block f 3} : Finset (Finset ℕ)).card ≤ 2 := by
    rcases card_pair_eq_one_or_two (a := block f 0) (b := block f 3) with h | h <;> omega
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add hE hP)) hB)

theorem masks_valid (hsub : S ⊆ D) (hf : Indexing S f) {U : Finset ℕ}
    (hU : U ∈ masks D S f) : U ⊆ D ∧ Even (U ∩ S).card := by
  have good (V : Finset ℕ) (h : V ⊆ S) (he : Even V.card) : V ⊆ D ∧ Even (V ∩ S).card :=
    ⟨h.trans hsub, by rw [inter_eq_left.mpr h]; exact he⟩
  rcases mem_union.mp hU with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨r, hr, h⟩ := mem_biUnion.mp h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      have hr' := mem_range.mp hr
      have hj' := mem_range.mp hj
      have hl := mask_len r
      have hnext := Nat.mod_lt (j+1) (show 0 < len r by omega)
      apply good
      · intro x hx
        simp only [edge, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hf.mem _ hr' _ hj'
        · exact hf.mem _ hr' _ hnext
      · have hn : f r j ≠ f r ((j+1) % len r) := by
          intro he
          have hjj := (hf.inj r hr' j hj' r hr' _ hnext he).2
          have hc : len r = 7 ∨ len r = 9 := by unfold len; split <;> simp
          rcases hc with hc | hc <;> rw [hc] at hj' hjj <;> omega
        rw [edge, card_pair hn]
        exact ⟨1, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      obtain ⟨hxD,hxS⟩ := mem_sdiff.mp hx
      have hi : ({x} : Finset ℕ) ∩ S = ∅ := by
        ext y
        simp only [mem_inter, mem_singleton, notMem_empty, iff_false]
        rintro ⟨rfl,hy⟩
        exact hxS hy
      rw [hi, card_empty]
      exact ⟨singleton_subset_iff.mpr hxD, ⟨0, rfl⟩⟩
  · have hb (b : ℕ) (hle : b ≤ 3) : block f b ⊆ D ∧ Even (block f b ∩ S).card := by
      apply good _ (block_sub hf hle)
      rw [block_card hf hle]
      exact ⟨15, rfl⟩
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact hb 0 (by decide)
    · exact hb 3 (by decide)

end J12

namespace J12

open Finset

private theorem safe_membership {S f} (hf : Indexing S f) {r i b : ℕ}
    (hr : r < 10) (hi : i < len r) (hb : b ≤ 3) :
    f r i ∈ block f b ↔ b ≤ i ∧ i ≤ b+2 := by
  constructor
  · intro h
    obtain ⟨s,hs,hx⟩ := mem_biUnion.mp h
    have hs' := mem_range.mp hs
    have hlen : 7 ≤ len s := by unfold len; split <;> decide
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with h | h | h
    · have := (hf.inj r hr i hi s hs' b (by omega) h).2
      omega
    · have := (hf.inj r hr i hi s hs' (b+1) (by omega) h).2
      omega
    · have := (hf.inj r hr i hi s hs' (b+2) (by omega) h).2
      omega
  · intro h
    refine mem_biUnion.mpr ⟨r,mem_range.mpr hr,?_⟩
    simp only [mem_insert,mem_singleton]
    rcases (show i=b ∨ i=b+1 ∨ i=b+2 by omega) with h | h | h
    · exact .inl (congrArg _ h)
    · exact .inr (.inl (congrArg _ h))
    · exact .inr (.inr (congrArg _ h))

lemma block_safe {S f} (hf : Indexing S f) {r j i b : ℕ}
    (hr : r < 10) (hj : j < len r) (he : (j+1) % len r = i)
    (hi : i < len r) (hb : b = 0 ∨ b = 3) :
    (edge f r i ⊆ block f b ∨ Disjoint (edge f r i) (block f b)) ∨
    (edge f r j ⊆ block f b ∨ Disjoint (edge f r j) (block f b)) := by
  have hbs : b ≤ 3 := by omega
  have aux (t : ℕ) (ht : t < len r)
      (h : (b ≤ t ∧ t ≤ b+2) ↔
        (b ≤ (t+1) % len r ∧ (t+1) % len r ≤ b+2)) :
      edge f r t ⊆ block f b ∨ Disjoint (edge f r t) (block f b) := by
    have ht' := Nat.mod_lt (t+1) (show 0 < len r by omega)
    have heq := (safe_membership hf hr ht hbs).trans
      (h.trans (safe_membership hf hr ht' hbs).symm)
    by_cases hx : f r t ∈ block f b
    · left
      intro y hy
      simp only [edge,mem_insert,mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hx
      · exact heq.mp hx
    · right
      apply Finset.disjoint_left.mpr
      intro y hy
      simp only [edge,mem_insert,mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hx
      · exact fun h => hx (heq.mpr h)
  have hc : ((b ≤ i ∧ i ≤ b+2) ↔
      (b ≤ (i+1) % len r ∧ (i+1) % len r ≤ b+2)) ∨
      ((b ≤ j ∧ j ≤ b+2) ↔ (b ≤ i ∧ i ≤ b+2)) := by
    have hl : len r = 7 ∨ len r = 9 := by unfold len; split <;> simp
    rcases hl with hl | hl <;> rw [hl] at hj hi he ⊢ <;> omega
  rcases hc with h | h
  · exact Or.inl (aux i hi h)
  · exact Or.inr (aux j hj (by rw [he]; exact h))

end J12
