import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Forall2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Tauto

/- Ordered tuples of distinct primes. The windows need not be disjoint.
   The multiplicities of repeated windows are removed only at the end. -/
namespace L2c07
open Finset

def tuples : List (Finset ℕ) → Finset (List ℕ)
  | [] => {[]}
  | s::L => (tuples L).biUnion fun v => (s \ v.toFinset).image fun p => p :: v

theorem tuples_cons {p : ℕ} {v : List ℕ} {s : Finset ℕ} {L : List (Finset ℕ)} :
    p::v ∈ tuples (s::L) ↔ p ∈ s ∧ p ∉ v ∧ v ∈ tuples L := by
  simp [tuples, and_assoc, and_left_comm, and_comm]

theorem tuples_iff {v : List ℕ} {L : List (Finset ℕ)} :
    v ∈ tuples L ↔ v.Nodup ∧ List.Forall₂ (· ∈ ·) v L := by
  induction L generalizing v with
  | nil => cases v <;> simp [tuples]
  | cons s L ih =>
    cases v with
    | nil => simp [tuples]
    | cons p v => simp [tuples_cons, ih, and_assoc, and_left_comm, and_comm]

theorem tuples_sum {R : Type*} [AddCommMonoid R] (s : Finset ℕ) (L : List (Finset ℕ))
    (f : List ℕ → R) :
    ∑ v ∈ tuples (s::L), f v = ∑ v ∈ tuples L, ∑ p ∈ s \ v.toFinset, f (p :: v) := by
  rw [tuples,sum_biUnion]
  · refine sum_congr rfl fun v _ => sum_image ?_
    intro p _ q _ h
    exact (List.cons.inj h).1
  · intro v _ w _ h
    apply disjoint_left.mpr
    intro l hv hw
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    obtain ⟨q,_,he⟩ := mem_image.mp hw
    exact h (List.cons.inj he).2.symm

theorem tuples_split (pre post : List (Finset ℕ)) (s t : Finset ℕ) (h : Disjoint s t) :
    tuples (pre ++ [s ∪ t] ++ post) =
      tuples (pre ++ [s] ++ post) ∪ tuples (pre ++ [t] ++ post) ∧
    Disjoint (tuples (pre ++ [s] ++ post)) (tuples (pre ++ [t] ++ post)) := by
  induction pre with
  | nil =>
    simp only [List.nil_append,List.singleton_append]
    constructor
    · ext v
      cases v with
      | nil => simp [tuples]
      | cons p v => simp only [tuples_cons,mem_union]; tauto
    · apply disjoint_left.mpr
      rintro (_|⟨p,v⟩) hv hw
      · simp [tuples] at hv
      exact disjoint_left.mp h (tuples_cons.mp hv).1 (tuples_cons.mp hw).1
  | cons x pre ih =>
    simp only [List.cons_append]
    constructor
    · ext v
      cases v with
      | nil => simp [tuples]
      | cons p v => simp only [tuples_cons,ih.1,mem_union]; tauto
    · apply disjoint_left.mpr
      rintro (_|⟨p,v⟩) hv hw
      · simp [tuples] at hv
      exact disjoint_left.mp ih.2 (tuples_cons.mp hv).2.2 (tuples_cons.mp hw).2.2

variable {ι : Type*} [DecidableEq ι] {F : ι → Finset ℕ}

private theorem cross_size (h : Pairwise (fun i j => Disjoint (F i) (F j)))
    (i : ι) (l : List ι) {v : List ℕ} (hv : v ∈ tuples (l.map F)) :
    (F i ∩ v.toFinset).card = l.count i := by
  induction l generalizing v with
  | nil =>
    have : v = [] := by simpa [tuples] using hv
    simp [this]
  | cons j l ih =>
    rw [List.map_cons] at hv
    cases v with
    | nil => simp [tuples] at hv
    | cons p v =>
      obtain ⟨hp,hp',hv'⟩ := tuples_cons.mp hv
      rw [List.toFinset_cons,List.count_cons]
      by_cases he : j = i
      · subst j
        have he : F i ∩ insert p v.toFinset = insert p (F i ∩ v.toFinset) := by
          ext q
          by_cases hq : q = p <;> simp [hq,hp]
        simp [he,hp',ih hv']
      have hn := disjoint_left.mp (h he) hp
      have hx : F i ∩ insert p v.toFinset = F i ∩ v.toFinset := by
        ext q
        by_cases hq : q = p <;> simp [hq,hn]
      simp [hx,ih hv',he]

theorem tuples_card (h : Pairwise (fun i j => Disjoint (F i) (F j))) (i : ι) (l : List ι) :
    (tuples ((i::l).map F)).card =
      (tuples (l.map F)).card * ((F i).card - l.count i) := by
  simp only [List.map_cons]
  have hr := tuples_sum (F i) (l.map F) (fun _ => (1:ℕ))
  simp at hr
  rw [hr]
  calc
    _ = ∑ _v ∈ tuples (l.map F), ((F i).card - l.count i) := by
      refine sum_congr rfl fun v hv => ?_
      rw [← cross_size h i l hv]
      have hsum := card_sdiff_add_card_inter (F i) v.toFinset
      omega
    _ = _ := by simp

end L2c07
