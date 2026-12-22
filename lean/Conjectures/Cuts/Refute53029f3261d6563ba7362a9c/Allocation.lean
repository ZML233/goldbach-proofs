import Conjectures.Cuts.Refute53029f3261d6563ba7362a9c.Colors
import Conjectures.Cuts.Refute53029f3261d6563ba7362a9c.Exclusion
import Conjectures.Cuts.Refute53029f3261d6563ba7362a9c.Capacity

open Finset
namespace TriadBound

-- Each late point is counted twice. Ordinarily we record a pair at
-- each end with color 5 or 6 and record the middle once if needed.
-- When both ends have their fixed colors, reserve a pair ending in 5.
def Word.assigned (x : Word) : Mark := (x.r, if x.k = 3 then 5 else x.k)

lemma Word.assigned_eq {x : Word} (h : x.k ≠ 3) : x.assigned = x.R := by
  simp [assigned,R,h]

namespace Arrangement
variable (s : Arrangement)

def leftSet := latePoints.filter fun x => (s.v x).i ≠ 4
def rightSet := latePoints.filter fun x => (s.v x).k ≠ 3 ∨ (s.v x).i = 4
def middleSet := latePoints.filter fun x => (s.v x).i = 4 ∨ (s.v x).k = 3

def leftKey (x : ℕ) : Pair := ((s.v x).L,(s.v x).M)
def rightKey (x : ℕ) : Pair := ((s.v x).M,(s.v x).assigned)

lemma total : s.leftSet.card + s.rightSet.card + s.middleSet.card = 174 := by
  have h : (∑ _x ∈ latePoints, 2 : ℕ) = 174 := by simp [latePoints]
  refine Eq.trans ?_ h
  unfold leftSet rightSet middleSet
  rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases a : (s.v x).i = 4 <;> by_cases b : (s.v x).k = 3 <;> simp [a,b]

lemma midFree {x : ℕ} (hx : x ∈ latePoints) : (s.v x).M ∈ freeMarks := by
  obtain ⟨l,u⟩ := mem_Ico.mp hx
  obtain ⟨f,_,c,_⟩ := s.tail x l u
  obtain ⟨_,a,b,_⟩ := s.colors l u
  exact free_of_color f.2.1 c a b

lemma left_ok {x : ℕ} (h : x ∈ s.leftSet) : s.leftKey x ∈ s.pairs := by
  obtain ⟨hx,i⟩ := mem_filter.mp h
  obtain ⟨l,u⟩ := mem_Ico.mp hx
  obtain ⟨f,c,_⟩ := s.tail x l u
  exact s.pair_mem (a := (s.v x).L) (free_of_color f.1 c (s.colors l u).1 i)
    (s.midFree hx) (s.edges (by omega) u).1

lemma right_ok {x : ℕ} (h : x ∈ s.rightSet) : s.rightKey x ∈ s.pairs := by
  have hx := (mem_filter.mp h).1
  obtain ⟨l,u⟩ := mem_Ico.mp hx
  obtain ⟨f,_,_,c⟩ := s.tail x l u
  refine s.pair_mem (b := (s.v x).assigned) (s.midFree hx) ?_ (s.edges (by omega) u).2
  by_cases hk : (s.v x).k = 3
  · simp [Word.assigned,hk,free_iff,f.2.2.1]
  · rw [Word.assigned_eq hk]
    exact free_of_color f.2.2.1 c hk (s.colors l u).2.2.2

lemma left_inj : Set.InjOn s.leftKey ↑s.leftSet := by
  intro x hx y hy eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  by_contra ne
  have hl : (s.v y).sees (s.v x).L := by rw [a]; exact Word.seeL _
  exact s.noLM (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne
    (by rw [b]; exact Word.seeM _) (Word.proj hl) (Or.inl hl)

-- If the pair was reserved, sharing its second parent suffices for exclusion.
lemma right_conflict {x y : ℕ} (hx : x ∈ s.rightSet) (hy : y ∈ latePoints) (ne : x ≠ y)
    (hm : (s.v y).sees (s.v x).M) (hr : (s.v y).sees (s.v x).assigned) : False := by
  obtain ⟨h,h'⟩ := mem_filter.mp hx
  apply s.noMR h hy ne hm (Word.proj hr)
  rcases h' with k|i
  · rw [Word.assigned_eq k] at hr
    exact Or.inl hr
  · exact Or.inr i

lemma right_inj : Set.InjOn s.rightKey ↑s.rightSet := by
  intro x hx y hy eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  by_contra ne
  have hm : (s.v y).sees (s.v x).M := by rw [a]; exact Word.seeM _
  have h := mem_filter.mp hx
  have k := mem_filter.mp hy
  by_cases hk : (s.v y).k = 3
  · have em : (s.v x).sees (s.v y).M := by rw [← a]; exact Word.seeM _
    have er : (s.v x).r = (s.v y).r := congrArg Prod.fst b
    exact s.noMR k.1 h.1 (Ne.symm ne) em (Or.inr (Or.inr er.symm))
      (Or.inr (k.2.resolve_left (not_not.mpr hk)))
  · apply s.right_conflict hx k.1 ne hm
    rw [b,Word.assigned_eq hk]
    exact Word.seeR _

lemma key_disjoint : Disjoint (s.leftSet.image s.leftKey) (s.rightSet.image s.rightKey) := by
  apply disjoint_left.mpr
  intro p hp hp'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,eq⟩ := mem_image.mp hp'
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  have hx' := (mem_filter.mp hx).1
  have ne : y ≠ x := by
    intro e
    subst y
    have t : (s.v x).m = (s.v x).l := congrArg Prod.fst a
    have z := (s.fits (mem_Ico.mp hx').2).2.2.2.1
    unfold step at z
    omega
  apply s.right_conflict hy hx' ne
  · rw [a]; exact Word.seeL _
  · rw [b]; exact Word.seeM _

lemma ends_card : s.leftSet.card + s.rightSet.card ≤ 98 := by
  rw [← card_image_of_injOn s.left_inj,← card_image_of_injOn s.right_inj,
    ← card_union_of_disjoint s.key_disjoint]
  apply le_trans _ s.pairs_card
  apply card_le_card
  intro p h
  rcases mem_union.mp h with h|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact s.left_ok hx
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact s.right_ok hx

end Arrangement
end TriadBound
