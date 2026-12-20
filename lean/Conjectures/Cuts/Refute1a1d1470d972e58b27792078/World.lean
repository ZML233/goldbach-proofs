import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Rows
import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Windows

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

def K : ℕ := 1000000000000000000000000
-- Naming the order by choice avoids enumerating the underlying finite type
-- when a membership hypothesis is reduced to weak head normal form.
theorem orderWitness : ∃ n : ℕ, n = 364798189600000000000000000000000000 := ⟨_,rfl⟩
def N : ℕ := Classical.choose orderWitness
theorem N_eq : N = 364798189600000000000000000000000000 := Classical.choose_spec orderWitness
abbrev Pt := Fin (2*N)
abbrev Bl := Finset Pt
abbrev Fa := Finset Bl
abbrev Tag := Tv × Fin K

def mkCoord {T : Type} [Fintype T] {k n d : ℕ} (ht : Fintype.card T = d) (hn : n = d*k) :
    Fin (2*n) ≃ Bool × T × Fin k :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_prod,
      Fintype.card_fin, ht, hn])

def coords : Pt ≃ Bool × Tag := mkCoord order_Tv (by rw [N_eq]; decide)

def label (a : Pt) : Tv := (coords a).2.1
def cls (a : Pt) : Cls := (label a).1
def color (a b : Pt) : Bool := red (label a) (label b)
theorem color_sym (a b : Pt) : color a b = color b a := red_sym _ _
theorem color_valid (a b : Pt) : color a b ∈ colors (cls a) (cls b) := red_valid _ _

def side (s : Bool) : Bl := univ.filter fun a => (coords a).1 = s
def idx (a : Pt) : Fin K := (coords a).2.2
def marks : Finset (Fin K) := univ.filter fun i => i.val < K / 100
def mark (s : Bool) : Bl := (side s).filter fun a => idx a ∈ marks
def unmarked (a : Pt) : Prop := idx a ∉ marks

theorem side_mem {s : Bool} {a : Pt} : a ∈ side s ↔ (coords a).1 = s := by
  simp [side]

theorem side_disj (s : Bool) : Disjoint (side s) (side (!s)) := by
  apply disjoint_left.mpr
  intro x hx hy
  have h := (side_mem.mp hx).symm.trans (side_mem.mp hy)
  cases s <;> exact Bool.noConfusion h

set_option maxRecDepth 4000 in
theorem side_full (s : Bool) : side s ∪ side (!s) = univ := by
  ext x
  simp only [mem_union, side_mem, mem_univ, iff_true]
  cases (coords x).1 <;> cases s <;> decide

theorem side_cases (s : Bool) (x : Pt) : x ∈ side s ∨ x ∈ side (!s) :=
  mem_union.mp (show x ∈ side s ∪ side (!s) by rw [side_full]; exact mem_univ _)

theorem mark_sub (s : Bool) : mark s ⊆ side s := filter_subset _ _

theorem marks_card : marks.card = K / 100 := by
  let f : Fin (K / 100) → Fin K := fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.div_le_self _ _)⟩
  suffices h : (univ : Finset (Fin (K / 100))).card = marks.card by simpa using h.symm
  apply card_bij (fun i _ => f i)
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _, i.isLt⟩
  · intro i _ j _ h
    exact Fin.ext (congrArg (Fin.val (n := K)) h)
  · intro j hj
    exact ⟨⟨j.val,(mem_filter.mp hj).2⟩,mem_univ _,Fin.ext rfl⟩

theorem count_coords {T U : Type} [Fintype T] [Fintype U] {k : ℕ} (e : U ≃ Bool × T × Fin k)
    (s : Bool) (I : Finset (Fin k)) (P : T → Prop) [DecidablePred P] :
    ((univ.filter fun x => (e x).1 = s).filter fun x => (e x).2.2 ∈ I ∧ P (e x).2.1).card =
      (univ.filter P).card * I.card := by
  rw [← card_product]
  apply card_bij (fun a _ => (e a).2)
  · intro a ha
    obtain ⟨_,hI,hP⟩ := mem_filter.mp ha
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hP⟩,hI⟩
  · intro a ha b hb he
    exact e.injective (Prod.ext ((mem_filter.mp (mem_filter.mp ha).1).2.trans
      (mem_filter.mp (mem_filter.mp hb).1).2.symm) he)
  · rintro ⟨v,i⟩ h
    obtain ⟨hv,hi⟩ := mem_product.mp h
    have hP : P v := (mem_filter.mp hv).2
    exact ⟨e.symm (s,v,i),by simp only [mem_filter, mem_univ, Equiv.apply_symm_apply, true_and]; exact ⟨hi, hP⟩,by simp⟩

theorem count_where (s : Bool) (I : Finset (Fin K)) (P : Tv → Prop) [DecidablePred P] :
    ((side s).filter fun x => idx x ∈ I ∧ P (label x)).card =
      (univ.filter P).card * I.card := count_coords coords s I P

theorem count_side (s : Bool) (P : Tv → Prop) [DecidablePred P] :
    ((side s).filter fun a => P (label a)).card = (univ.filter P).card * K := by
  simpa using count_where s univ P

theorem count_mark (s : Bool) (P : Tv → Prop) [DecidablePred P] :
    ((mark s).filter fun a => P (label a)).card = (univ.filter P).card * (K / 100) := by
  simpa only [mark, filter_filter, marks_card] using count_where s marks P

theorem side_card (s : Bool) : (side s).card = N := by
  have h := count_side s (fun _ => True)
  simp only [filter_true, card_univ, order_Tv] at h
  rw [N_eq]
  exact h

theorem mark_card (s : Bool) : (mark s).card = N / 100 := by
  have h := count_mark s (fun _ => True)
  simp only [filter_true, card_univ, order_Tv] at h
  rw [N_eq]
  exact h

theorem class_card (s : Bool) (i : Cls) :
    ((side s).filter fun a => cls a = i).card = size i * K := by
  have h := count_side s (fun v => v.1 = i)
  rw [class_Tv] at h
  exact h

theorem red_filter (v : Tv) :
    (univ.filter fun u => red v u = true) = rawNbr v := by
  ext u
  simp [rawNbr, red]

theorem red_card (s : Bool) (a : Pt) :
    ((side s).filter fun b => color a b = true).card =
      (if flaw (label a) then halfOrder - 1 else halfOrder) * K := by
  have h := count_side s (fun u => red (label a) u = true)
  rw [red_filter, raw_degree] at h
  exact h

theorem mark_red_card (s : Bool) (a : Pt) :
    ((mark s).filter fun b => color a b = true).card =
      (if flaw (label a) then halfOrder - 1 else halfOrder) * (K / 100) := by
  have h := count_mark s (fun u => red (label a) u = true)
  rw [red_filter, raw_degree] at h
  exact h

theorem loss_count (s : Bool) :
    ((side s).filter fun a => flaw (label a)).card = shortfall * K := by
  rw [count_side s flaw, flaw_count]

theorem fresh (s : Bool) (v : Tv) (D : Bl) (hD : D.card ≤ 10) :
    ∃ x ∈ side s, label x = v ∧ unmarked x ∧ x ∉ D := by
  let E := (side s).filter fun x => idx x ∈ (univ \ marks) ∧ label x = v
  have ec : E.card = K - K / 100 := by
    rw [show E = _ from rfl, count_where s (univ \ marks) (fun u => u = v)]
    rw [show (univ.filter fun u => u = v) = ({v} : Finset Tv) by ext u; simp]
    simp [card_sdiff_of_subset (subset_univ marks), marks_card]
  have ne : ¬ E ⊆ D := by
    intro sub
    have le := (card_le_card sub).trans hD
    rw [ec] at le
    exact (by decide : ¬ K - K / 100 ≤ 10) le
  obtain ⟨x, hx, hn⟩ := not_subset.mp ne
  obtain ⟨hxS, hxI, hv⟩ := mem_filter.mp hx
  exact ⟨x,hxS,hv,(mem_sdiff.mp hxI).2,hn⟩

end
end ScarLift
