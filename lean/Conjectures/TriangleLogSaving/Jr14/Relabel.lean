import Conjectures.TriangleLogSaving.Jr14.Parity

/- SPDX-License-Identifier: Apache-2.0
The relabelling scheme is adapted from the community proof
Conjectures.TriangleLogSaving.Je09, goldbach-proofs; the three classes are new. -/

namespace TLS14
open Finset

def threshold (N : ℕ) := 1120*(N+1120)+3360

/- Every sufficiently large m is 1120 k + 3 v with fewer than 1120 gadget copies. -/
lemma lengths {N m : ℕ} (h : threshold N ≤ m) :
    ∃ L : Layout, N ≤ L.K ∧ L.v < 1120 ∧ ∃ k, L.K = 3*k ∧ 1120*k + 3*L.v = m := by
  let v := (747*m) % 1120
  let q := (747*m) / 1120
  have h1 : v + 1120*q = 747*m := Nat.mod_add_div ..
  have hv : v < 1120 := Nat.mod_lt _ (by decide)
  unfold threshold at h
  let k := 3*q - 2*m
  have hk : 1120*k + 3*v = m := by unfold k; omega
  let L : Layout := ⟨3*k,v,by omega,by omega⟩
  exact ⟨L,by change N ≤ 3*k; omega,hv,k,rfl,hk⟩

lemma onto_of_size (A : Finset Pos) (B : Finset ℕ) (he : A.card = B.card) :
    ∃ f : Pos → ℕ, A.image f = B := by
  let e := Finset.equivOfCardEq he
  let f (z : Pos) := if h : z ∈ A then (e ⟨z,h⟩).val else 0
  have hf (z : Pos) (hz : z ∈ A) : f z = (e ⟨z,hz⟩).val := dite_eq_left hz
  refine ⟨f,Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [hf x hx]
    exact (e ⟨x,hx⟩).property
  · intro y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    exact mem_image.mpr ⟨x.val,x.property,(hf _ x.property).trans (congrArg Subtype.val hx)⟩

lemma sum_mod3 (h : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ range (3*k), h (i % 3)) = k * (h 0 + h 1 + h 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3*(k+1) = 3*k+1+1+1 by ring,sum_range_succ,sum_range_succ,sum_range_succ,ih,
      show (3*k) % 3 = 0 by omega,show (3*k+1) % 3 = 1 by omega,show (3*k+1+1) % 3 = 2 by omega]
    ring

set_option maxRecDepth 16384 in
lemma first_size : ((range 1120).filter (fun x => xcls.testBit x = true)).card = 514 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma second_size : ((range 1120).filter (fun x => xcls.testBit x = false)).card = 606 := by
  decide +kernel

lemma main_count (i c : ℕ) :
    ((range 1120).filter (fun x => kind (i,x) = c)).card =
    (if i % 3 = c then 514 else 0) + (if (i + 1) % 3 = c then 606 else 0) := by
  by_cases p1 : i % 3 = c <;> by_cases p2 : (i + 1) % 3 = c
  · omega
  · have e : (range 1120).filter (fun x => kind (i,x) = c) =
        (range 1120).filter (fun x => xcls.testBit x = true) := by
      apply filter_congr
      intro x hx
      have hl := mem_range.mp hx
      by_cases hb : xcls.testBit x = true <;> simp [kind,hb,hl,p1,p2]
    rw [e,first_size,if_pos p1,if_neg p2]
  · have e : (range 1120).filter (fun x => kind (i,x) = c) =
        (range 1120).filter (fun x => xcls.testBit x = false) := by
      apply filter_congr
      intro x hx
      have hl := mem_range.mp hx
      by_cases hb : xcls.testBit x = true <;> simp [kind,hb,hl,p1,p2]
    rw [e,second_size,if_neg p1,if_pos p2]
  · have e : (range 1120).filter (fun x => kind (i,x) = c) = ∅ := by
      apply filter_false_of_mem
      intro x hx
      have hl := mem_range.mp hx
      by_cases hb : xcls.testBit x = true <;> simp [kind,hb,hl,p1,p2]
    rw [e,if_neg p1,if_neg p2,card_empty]

lemma gadget_count (i : ℕ) {c : ℕ} (hc : c < 3) :
    ((Ico 1120 1129).filter (fun x => kind (i,x) = c)).card = 3 := by
  have e : (Ico 1120 1129).filter (fun x => kind (i,x) = c) = Ico (1120 + 3*c) (1123 + 3*c) := by
    ext x
    simp only [mem_filter,mem_Ico]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      simp only [kind,show ¬ x < 1120 by omega,ite_false] at h3
      omega
    · rintro ⟨h1,h2⟩
      refine ⟨⟨by omega,by omega⟩,?_⟩
      simp only [kind,show ¬ x < 1120 by omega,ite_false]
      omega
  rw [e,Nat.card_Ico]
  omega

def share (c j : ℕ) : ℕ := (if j = c then 514 else 0) + (if (j + 1) % 3 = c then 606 else 0)

lemma card_cls (L : Layout) {k c : ℕ} (hK : L.K = 3*k) (hc : c < 3) :
    (cls L c).card = 1120*k + 3*L.v := by
  rw [cls,card_filter,pts_split]
  have e1 (i : ℕ) : (∑ x ∈ range 1120, if kind (i,x) = c then 1 else 0) = share c (i % 3) := by
    rw [← card_filter,main_count,share,Nat.mod_add_mod]
  have e2 (i : ℕ) : (∑ x ∈ Ico 1120 1129, if kind (i,x) = c then 1 else 0) = 3 := by
    rw [← card_filter,gadget_count i hc]
  rw [sum_congr rfl (fun i _ => e1 i),sum_congr rfl (fun i _ => e2 i),hK,sum_mod3 (share c) k]
  simp only [sum_const,card_range,smul_eq_mul]
  have hs : share c 0 + share c 1 + share c 2 = 1120 := by
    interval_cases c <;> simp [share]
  rw [hs]
  ring

lemma kind_lt {L : Layout} {z : Pos} (hz : z ∈ pts L) : kind z < 3 := by
  have h : z.2 < 1129 := mem_range.mp (pt_mem hz)
  unfold kind
  split
  · split <;> omega
  · omega

/- A bijection of the points onto range (3m) carrying the three classes onto the three blocks. -/
lemma relabel (L : Layout) {m : ℕ} (h : ∀ c < 3, (cls L c).card = m) :
    ∃ f : Pos → ℕ, Set.InjOn f (pts L : Set Pos) ∧ (pts L).image f = range (3*m) ∧
      (cls L 0).image f = range m ∧ (cls L 1).image f = Ico m (2*m) ∧
      (cls L 2).image f = Ico (2*m) (3*m) := by
  obtain ⟨g0,h0⟩ := onto_of_size (cls L 0) (range m) (by rw [h 0 (by omega),card_range])
  obtain ⟨g1,h1⟩ := onto_of_size (cls L 1) (Ico m (2*m)) (by rw [h 1 (by omega),Nat.card_Ico]; omega)
  obtain ⟨g2,h2⟩ := onto_of_size (cls L 2) (Ico (2*m) (3*m))
    (by rw [h 2 (by omega),Nat.card_Ico]; omega)
  let f := fun z => if kind z = 0 then g0 z else if kind z = 1 then g1 z else g2 z
  have k0 : (cls L 0).image f = range m :=
    (image_congr (fun z hz => by simp [f,(mem_filter.mp hz).2])).trans h0
  have k1 : (cls L 1).image f = Ico m (2*m) :=
    (image_congr (fun z hz => by simp [f,(mem_filter.mp hz).2])).trans h1
  have k2 : (cls L 2).image f = Ico (2*m) (3*m) :=
    (image_congr (fun z hz => by simp [f,(mem_filter.mp hz).2])).trans h2
  have cover : pts L = cls L 0 ∪ cls L 1 ∪ cls L 2 := by
    ext z
    simp only [cls,mem_union,mem_filter]
    constructor
    · intro hz
      have := kind_lt hz
      have : kind z = 0 ∨ kind z = 1 ∨ kind z = 2 := by omega
      tauto
    · tauto
  have eq : (pts L).image f = range (3*m) := by
    rw [cover,image_union,image_union,k0,k1,k2]
    ext x
    simp only [mem_union,mem_range,mem_Ico]
    omega
  have cp : (pts L).card = 3*m := by
    rw [cover,card_union_of_disjoint,card_union_of_disjoint,h 0 (by omega),h 1 (by omega),
      h 2 (by omega)]
    · ring
    · exact disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    · rw [disjoint_union_left]
      exact ⟨disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
        disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
  exact ⟨f,injOn_of_card_image_eq (by rw [eq,cp,card_range]),eq,k0,k1,k2⟩

def code (L : Layout) (f : Pos → ℕ) (a : Pos) := (region L a).image f

variable {L : Layout} {f : Pos → ℕ} {D S : Finset ℕ}

lemma mapped {z : Pos} (hf : Set.InjOn f (pts L : Set Pos)) (hz : z ∈ pts L) (a : Pos) :
    f z ∈ code L f a ↔ z ∈ region L a := by
  refine ⟨?_,mem_image_of_mem _⟩
  intro hh
  obtain ⟨x,hx,he⟩ := mem_image.mp hh
  exact hf (region_sub _ _ hx) hz he ▸ hx

lemma code_inj (hf : Set.InjOn f (pts L : Set Pos)) :
    Set.InjOn (code L f) (readers L : Set Pos) := by
  intro a ha b hb he
  apply region_inj L ha hb
  ext z
  by_cases hz : z ∈ pts L
  · rw [← mapped hf hz a,← mapped hf hz b,he]
  · exact iff_of_false (fun h => hz (region_sub _ _ h)) (fun h => hz (region_sub _ _ h))

lemma code_inside (hD : (pts L).image f = D) (a : Pos) : code L f a ∈ D.powerset := by
  rw [mem_powerset,← hD]
  exact image_subset_image (region_sub L a)

lemma code_class (hf : Set.InjOn f (pts L : Set Pos)) (a : Pos) (c : ℕ) :
    (code L f a ∩ (cls L c).image f).card = (region L a ∩ cls L c).card := by
  have sub : cls L c ⊆ pts L := filter_subset _ _
  have hinj : Set.InjOn f ((region L a : Set Pos) ∪ (cls L c : Set Pos)) :=
    hf.mono (fun _ hz => hz.elim (fun h => region_sub L a h) (fun h => sub h))
  rw [code,← image_inter_of_injOn _ _ hinj,
    card_image_of_injOn (hf.mono (show ((region L a ∩ cls L c : Finset Pos) : Set Pos) ⊆
      pts L from fun _ hx => region_sub L a (mem_inter.mp hx).1))]

lemma code_parity (hf : Set.InjOn f (pts L : Set Pos)) {A B : Finset ℕ} {c e : ℕ}
    (hc : c < 3) (he : e < 3) (hA : (cls L c).image f = A) (hB : (cls L e).image f = B)
    (hd : Disjoint A B) {a : Pos} (ha : a ∈ readers L) :
    Even (code L f a ∩ (A ∪ B)).card := by
  have h1 := code_class (L := L) hf a c
  have h2 := code_class (L := L) hf a e
  rw [hA] at h1
  rw [hB] at h2
  have p1 := class_parity ha hc
  have p2 := class_parity ha he
  rw [inter_union_distrib_left,card_union_of_disjoint
    (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hd)),
    h1,h2,Nat.even_iff]
  omega

end TLS14
