import Conjectures.TriangleLogSaving.Jr14.Sums
import Conjectures.TriangleLogSaving.Jr14.Geometry

/- SPDX-License-Identifier: Apache-2.0 -/

namespace TLS14
open Finset

variable {L : Layout} {a b x : Pos} {i r t : ℕ}

lemma region_nonempty (ha : a ∈ readers L) : (region L a).Nonempty := by
  obtain ⟨i,r,hi,hr,hv,rfl⟩ := reader_rep ha
  obtain ⟨x,hx,hb⟩ := (row_info hr).2.1
  have hd := (row_col hr hx).1
  have h9 : x < 1129 := mem_range.mp hd
  have hm : (i,x) ∈ pts L := by
    refine point_iff.mpr ⟨hi,hd,?_⟩
    unfold includes at hv
    unfold accepts
    omega
  exact ⟨(i,x),(here hm hr).mpr hx⟩

lemma region_inj (L : Layout) : Set.InjOn (region L) (readers L : Set Pos) := by
  intro a ha b hb he
  obtain ⟨⟨i,x⟩,hx⟩ := region_nonempty ha
  have hy : (i,x) ∈ region L b := he ▸ hx
  obtain ⟨ea,hr⟩ := locate hx
  obtain ⟨eb,ht⟩ := locate hy
  have hd := region_sub L a hx
  have eq : atRow i a = atRow i b := by
    apply distinguish (pt_mem hd) hr ht
    intro y h
    have hm : (i,y) ∈ pts L := by
      rcases h with h|⟨h1,h2⟩
      · exact main_pt (pt_block hd) h
      have hv : accepts L i x := pt_ok hd
      refine point_iff.mpr ⟨pt_block hd,mem_range.mpr h2,?_⟩
      unfold accepts at hv ⊢
      omega
    have h1 := here hm (at_valid ha i)
    have h2 := here hm (at_valid hb i)
    rw [← ea,he] at h1
    rw [← eb] at h2
    exact h1.symm.trans h2
  exact ea.trans ((congrArg (link i) eq).trans eb.symm)

/- The three classes. A main point of copy i lies in class i mod 3 or (i+1) mod 3 according to
its bit in the class mask; the nine gadget points form three triples, one in each class. -/
def kind (z : Pos) : ℕ :=
  if z.2 < 1120 then (if xcls.testBit z.2 = true then z.1 % 3 else (z.1 + 1) % 3)
  else (z.2 - 1120) / 3

def cls (L : Layout) (c : ℕ) := (pts L).filter (fun z => kind z = c)

def local_part (L : Layout) (i r c : ℕ) :=
  ((R r).filter (fun x => accepts L i x ∧ kind (i,x) = c)).card

lemma local_main (hr : r ∈ I) (i c : ℕ) :
    ((R r).filter (fun x => x < 1120 ∧ kind (i,x) = c)).card % 2 = 0 := by
  have h1 := (row_info hr).2.2.2.1
  have h2 := (row_info hr).2.2.2.2.1
  by_cases p1 : i % 3 = c <;> by_cases p2 : (i + 1) % 3 = c
  · omega
  · rw [← h1]
    congr 2
    apply filter_congr
    intro x _
    by_cases hb : xcls.testBit x = true <;> by_cases hx : x < 1120 <;> simp [kind,hb,hx,p1,p2]
  · rw [← h2]
    congr 2
    apply filter_congr
    intro x _
    by_cases hb : xcls.testBit x = true <;> by_cases hx : x < 1120 <;> simp [kind,hb,hx,p1,p2]
  · have e : (R r).filter (fun x => x < 1120 ∧ kind (i,x) = c) = ∅ := by
      apply filter_false_of_mem
      intro x _
      by_cases hb : xcls.testBit x = true <;> by_cases hx : x < 1120 <;> simp [kind,hb,hx,p1,p2]
    rw [e]
    rfl

lemma local_gadget (hr : r ∈ I) (i : ℕ) {c : ℕ} (hc : c < 3) :
    ((R r).filter (fun x => 1120 ≤ x ∧ kind (i,x) = c)).card % 2 =
    ((R r).filter (fun x => 1120 ≤ x ∧ kind (i,x) = 0)).card % 2 := by
  have h3 := (row_info hr).2.2.2.2.2.1
  have h4 := (row_info hr).2.2.2.2.2.2
  have bound (x) (hx : x ∈ R r) : x < 1129 := ((row_info hr).1 x hx).1
  have e (c : ℕ) : (R r).filter (fun x => 1120 ≤ x ∧ kind (i,x) = c) =
      (R r).filter (fun x => 1120 + 3*c ≤ x ∧ x < 1123 + 3*c) := by
    apply filter_congr
    intro x hx
    have := bound x hx
    by_cases hl : x < 1120
    · simp only [kind,hl,ite_true]
      constructor
      · intro h; omega
      · intro h; omega
    · simp only [kind,hl,ite_false]
      constructor
      · intro h; omega
      · intro h; exact ⟨by omega,by omega⟩
  rw [e c,e 0]
  interval_cases c
  · rfl
  · exact h3.symm
  · exact (h3.trans h4).symm

lemma local_parity (L : Layout) (hr : r ∈ I) (i : ℕ) {c : ℕ} (hc : c < 3) :
    local_part L i r c % 2 = local_part L i r 0 % 2 := by
  have split (c : ℕ) : local_part L i r c =
      ((R r).filter (fun x => x < 1120 ∧ kind (i,x) = c)).card +
      (if i < L.v then ((R r).filter (fun x => 1120 ≤ x ∧ kind (i,x) = c)).card else 0) := by
    have bound (x) (hx : x ∈ R r) : x < 1129 := ((row_info hr).1 x hx).1
    rw [local_part,← card_filter_add_card_filter_not (fun x => x < 1120),
      filter_filter,filter_filter]
    congr 1
    · congr 1
      apply filter_congr
      intro x _
      unfold accepts
      constructor
      · rintro ⟨⟨_,h⟩,hx⟩; exact ⟨hx,h⟩
      · rintro ⟨hx,h⟩; exact ⟨⟨.inl hx,h⟩,hx⟩
    · split
      next hv =>
        congr 1
        apply filter_congr
        intro x hx
        have := bound x hx
        unfold accepts
        constructor
        · rintro ⟨⟨_,h⟩,hx'⟩; exact ⟨by omega,h⟩
        · rintro ⟨hx',h⟩; exact ⟨⟨.inr ⟨hv,by omega⟩,h⟩,by omega⟩
      next hv =>
        apply card_eq_zero.mpr
        apply filter_false_of_mem
        intro x _
        unfold accepts
        rintro ⟨⟨h,_⟩,hx'⟩
        omega
  rw [split c,split 0]
  have m1 := local_main hr i c
  have m0 := local_main hr i 0
  split
  · have g := local_gadget hr i hc
    omega
  · omega

lemma tile_count (L : Layout) (ha : a ∈ readers L) {i : ℕ} (hi : i < L.K) (c : ℕ) :
    ((fiber L i).filter (fun x => (i,x) ∈ region L a ∧ kind (i,x) = c)).card =
    if a = link i (atRow i a) then local_part L i (atRow i a) c else 0 := by
  split
  next h =>
    have hr := at_valid ha i
    rw [local_part]
    apply congrArg card
    ext x
    simp only [mem_filter,fiber]
    constructor
    · rintro ⟨⟨hd,hv⟩,hx,hk⟩
      have hm : (i,x) ∈ pts L := point_iff.mpr ⟨hi,hd,hv⟩
      rw [h] at hx
      exact ⟨(here hm hr).mp hx,hv,hk⟩
    · rintro ⟨hx,hv,hk⟩
      have hd := (row_col hr hx).1
      have hm : (i,x) ∈ pts L := point_iff.mpr ⟨hi,hd,hv⟩
      refine ⟨⟨hd,hv⟩,?_,hk⟩
      rw [h]
      exact (here hm hr).mpr hx
  next h =>
    apply card_eq_zero.mpr
    apply filter_false_of_mem
    intro x _
    rintro ⟨hx,_⟩
    exact h (locate hx).1

lemma class_count (L : Layout) (a : Pos) (c : ℕ) :
    (region L a ∩ cls L c).card =
    ∑ i ∈ range L.K, ((fiber L i).filter (fun x => (i,x) ∈ region L a ∧ kind (i,x) = c)).card := by
  have h : region L a ∩ cls L c = (pts L).filter (fun z => z ∈ region L a ∧ kind z = c) := by
    ext z
    simp only [mem_inter,cls,mem_filter]
    constructor
    · rintro ⟨h1,h2,h3⟩; exact ⟨h2,h1,h3⟩
    · rintro ⟨h1,h2,h3⟩; exact ⟨h2,h1,h3⟩
  rw [h,card_filter,sum_pts]
  apply sum_congr rfl
  intro i _
  rw [card_filter]

lemma class_parity (ha : a ∈ readers L) {c : ℕ} (hc : c < 3) :
    (region L a ∩ cls L c).card % 2 = (region L a ∩ cls L 0).card % 2 := by
  rw [class_count,class_count]
  have key : ∀ i ∈ range L.K,
      ((fiber L i).filter (fun x => (i,x) ∈ region L a ∧ kind (i,x) = c)).card % 2 =
      ((fiber L i).filter (fun x => (i,x) ∈ region L a ∧ kind (i,x) = 0)).card % 2 := by
    intro i hi
    rw [tile_count L ha (mem_range.mp hi),tile_count L ha (mem_range.mp hi)]
    split
    · exact local_parity L (at_valid ha i) i hc
    · rfl
  rw [sum_nat_mod,sum_congr rfl key,← sum_nat_mod]

end TLS14
