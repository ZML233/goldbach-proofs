import Conjectures.TriangleLogSaving.J05.Row

namespace JFive
open Finset

def both (x y : ℕ) := (col x).toFinset ∩ (col y).toFinset
def part (x y : ℕ) := (kids x).toFinset ∩ (col y).toFinset

lemma both_mem {x y i} : i ∈ both x y ↔ i ∈ col x ∧ i ∈ col y := by simp [both]
lemma part_mem {x y i} : i ∈ part x y ↔ i ∈ kids x ∧ i ∈ col y := by simp [part]
lemma inter_size {x y} : (both x y).card ≤ (smallX x y).length := by
  have he : both x y = (smallX x y).toFinset := by
    ext i
    simp [both_mem,smallX]
  rw [he]
  exact List.toFinset_card_le (smallX x y)

lemma part_size {x y} (h : x ≠ y) : (part x y).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  obtain ⟨u,w⟩ := part_mem.mp hi
  obtain ⟨v,z⟩ := part_mem.mp hj
  have t := sameKidContact h u w (mk_kid v) z
  have := par_lt i
  have := (kid_bound v).1
  omega

lemma size_of_kid {x y} (h : x ≠ y) (hp : (part x y).Nonempty) : (both x y).card ≤ 2 := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨u,w⟩ := part_mem.mp hi
  have sub : both x y ⊆ ({i,par i} : Finset ℕ) := by
    intro j hj
    obtain ⟨a,b⟩ := both_mem.mp hj
    simpa only [mem_insert,mem_singleton] using sameKidContact h u w a b
  have := par_lt i
  have := (kid_bound u).1
  exact (card_le_card sub).trans (by simp [show i ≠ par i by omega])

lemma special_contact {x y} (hx : x < 179) (h : x ≠ y)
    (h₁ : y ≠ x+179) (h₂ : y ≠ x+358) : (both x y).card ≤ 1 := by
  have aux (z) (hz : z < 951) (e : x ≠ z) (e₁ : z ≠ x+179) (e₂ : z ≠ x+358) :
      (both x z).card ≤ 1 := by
    by_cases ht : (both x z).Nonempty
    · obtain ⟨i,hi⟩ := ht
      obtain ⟨u,v⟩ := both_mem.mp hi
      have q := checked special_check.1 hx
      simp only [exceptionalB,List.all_eq_true] at q
      have q' := q _ (top_of_hit u) _ (covers hz (mk_top (top_of_hit v)))
      simp [e,e₁,e₂] at q'
      exact inter_size.trans q'
    · simp only [not_nonempty_iff_eq_empty] at ht
      simp [ht]
  by_cases hy : y < 951
  · exact aux y hy h h₁ h₂
  obtain ⟨v,d,hv,hv',rfl⟩ := reduce_at (by omega : 896 ≤ y)
  have sub : both x (v+20*d) ⊆ both x v := by
    intro i hi
    obtain ⟨xt,yt⟩ := both_mem.mp hi
    have ilt : i < 895 := bounded (by decide : 891 ≤ 891) (by omega) xt
    rw [col_shift v d hv,List.mem_map] at yt
    obtain ⟨k,hk,e⟩ := yt
    have ke : k=i := by unfold advance at e; split at e <;> omega
    exact both_mem.mpr ⟨xt,ke ▸ hk⟩
  exact (card_le_card sub).trans (aux v (by omega) (by omega) (by omega) (by omega))

lemma special_size {x y} (hx : x < 179) (h : x ≠ y) : (both x y).card ≤ 2 := by
  have hm := checked special_check.2 hx
  simp only [matesB,Bool.and_eq_true,decide_eq_true_eq] at hm
  by_cases h₁ : y = x+179
  · subst y; exact inter_size.trans hm.1.1
  by_cases h₂ : y = x+358
  · subst y; exact inter_size.trans hm.1.2
  exact (special_contact hx h h₁ h₂).trans (by decide)

lemma have_room {S A B : Finset ℕ} (e : ℕ) (h : A.card+B.card+1 < S.card) :
    ∃ i ∈ S, i ≠ e ∧ i ∉ A ∧ i ∉ B := by
  have ns : ¬S ⊆ insert e (A ∪ B) := by
    intro sub
    have le := (card_le_card sub).trans (card_insert_le _ _)
    have := card_union_le A B
    omega
  obtain ⟨i,hi,hout⟩ := not_subset.mp ns
  simp only [mem_insert,mem_union,not_or] at hout
  exact ⟨i,hi,hout⟩

theorem sep_all {n : ℕ} (hn : 951 ≤ n) : sepTest n := by
  intro x hx y hy z hz xy xz yz e
  have one (h : (both x y).card+(both x z).card+1 < (col x).toFinset.card) :
      ∃ i < n+4, i ≠ e ∧
        ((i ∈ col x ∧ i ∉ col y ∧ i ∉ col z) ∨ (i ∉ col x ∧ i ∈ col y ∧ i ∈ col z)) := by
    obtain ⟨i,hi,ie,hiy,hiz⟩ := have_room e h
    have xi := List.mem_toFinset.mp hi
    exact ⟨i,bounded (by omega) hx xi,ie,Or.inl
      ⟨xi,fun a => hiy (both_mem.mpr ⟨xi,a⟩),fun a => hiz (both_mem.mpr ⟨xi,a⟩)⟩⟩
  have cc : (col x).toFinset.card = (if x < 179 then 5 else 6) := by
    rw [List.toFinset_card_of_nodup (col_nd x)]
    unfold col kids tops
    split <;> rfl
  by_cases xs : x < 179
  · rw [ite_eq_left xs] at cc
    have sy := special_size xs xy
    have sz := special_size xs xz
    by_cases enough : (both x y).card+(both x z).card < 4
    · exact one (by omega)
    have ey : y=x+179 ∨ y=x+358 := by
      by_contra! h
      have := special_contact xs xy h.1 h.2
      omega
    have ez : z=x+179 ∨ z=x+358 := by
      by_contra! h
      have := special_contact xs xz h.1 h.2
      omega
    have t := checked special_check.2 xs
    simp only [matesB,Bool.and_eq_true,List.any_eq_true,List.contains_iff_mem] at t
    obtain ⟨i,hi,hi',out⟩ := t.2
    have nxi : i ∉ col x := by simpa using out
    have h2 := bounded (by omega : 891 ≤ n) (by omega : x+179 < n) hi
    by_cases eq : i = e
    · subst i
      have hne : e ∉ (col x).toFinset := by simpa using nxi
      have ns : ¬(col x).toFinset ⊆ (both x y ∪ both x z) := by
        intro hs
        have := (card_le_card hs).trans (card_union_le _ _)
        omega
      obtain ⟨k,hk,hno⟩ := not_subset.mp ns
      have kx := List.mem_toFinset.mp hk
      have ke : k ≠ e := fun he => hne (he ▸ hk)
      simp only [mem_union,both_mem,kx,true_and,not_or] at hno
      exact ⟨k,bounded (by omega) hx kx,ke,Or.inl ⟨kx,hno⟩⟩
    · refine ⟨i,h2,eq,Or.inr ⟨nxi,?_⟩⟩
      rcases ey with rfl|rfl <;> rcases ez with rfl|rfl <;> simp_all only [ne_eq,not_true_eq_false,
        and_self]
  · rw [ite_eq_right xs] at cc
    by_cases kids2 : (part x y).Nonempty ∧ (part x z).Nonempty
    · have := size_of_kid xy kids2.1
      have := size_of_kid xz kids2.2
      exact one (by omega)
    have kc : (kids x).toFinset.card = 3 := by
      rw [List.toFinset_card_of_nodup (knodup x)]
      simp [kids,xs]
    have l : (part x y).card+(part x z).card+1 < (kids x).toFinset.card := by
      have := part_size xy
      have := part_size xz
      rw [←card_pos,←card_pos] at kids2
      omega
    obtain ⟨i,hi,ie,hiy,hiz⟩ := have_room e l
    have xi := List.mem_toFinset.mp hi
    exact ⟨i,bounded (by omega) hx (mk_kid xi),ie,Or.inl
      ⟨mk_kid xi,fun a => hiy (part_mem.mpr ⟨xi,a⟩),fun a => hiz (part_mem.mpr ⟨xi,a⟩)⟩⟩
end JFive
