import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

open Finset
namespace Erased

lemma count (S : Finset ℤ) (x y : ℤ → List (Fin 18))
    (hi : Set.InjOn (fun i => (x i,y i)) S)
    (he : ∀ i ∈ S, (x i).length = (y i).length+1)
    (B : ℕ) :
    S.card + 2 * (∑ a ∈ range B,
      (S.card - ∑ j ∈ range (a+1), 18^(2*j+1))) ≤
      ∑ i ∈ S, ((x i).length + (y i).length) := by
  let f (i : ℤ) := (y i).length
  have level (j : ℕ) : (S.filter (fun i => f i = j)).card ≤ 18^(2*j+1) := by
    let F := S.filter (fun i => f i = j)
    let save (l : List (Fin 18)) (k : ℕ) := l.getD k 0
    let enc (i : ↥F) : (Fin (j+1) → Fin 18) × (Fin j → Fin 18) :=
      (fun k => save (x i) k.val, fun k => save (y i) k.val)
    have inj : Function.Injective enc := by
      intro i l h
      obtain ⟨hi',hei⟩ := mem_filter.mp i.property
      obtain ⟨hl',hel⟩ := mem_filter.mp l.property
      change (y i).length = j at hei
      change (y l).length = j at hel
      have hxi := he i hi'
      have hxl := he l hl'
      apply Subtype.ext
      apply hi hi' hl'
      refine Prod.ext ?_ ?_
      · change x i = x l
        apply List.ext_getElem (by omega)
        intro k h1 h2
        have hu : save (x i) k = save (x l) k :=
          congrFun (congrArg Prod.fst h) ⟨k,by omega⟩
        simpa only [save,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2,Option.getD_some] using hu
      · change y i = y l
        apply List.ext_getElem (by omega)
        intro k h1 h2
        have hu : save (y i) k = save (y l) k :=
          congrFun (congrArg Prod.snd h) ⟨k,by omega⟩
        simpa only [save,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2,Option.getD_some] using hu
    have h := Fintype.card_le_of_injective enc inj
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      ← pow_add,show j+1+j=2*j+1 by omega] using h
  have low (a : ℕ) : (S.filter (fun i => f i ≤ a)).card ≤ ∑ j ∈ range (a+1), 18^(2*j+1) := by
    rw [card_eq_sum_card_fiberwise (t:=range (a+1)) (f:=f)
      (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2))]
    refine sum_le_sum (fun j _ => le_trans (card_le_card ?_) (level j))
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have hsum : (∑ a ∈ range B,
      (S.card - ∑ j ∈ range (a+1), 18^(2*j+1))) ≤ ∑ i ∈ S, f i := by
    calc
      _ ≤ ∑ a ∈ range B, ∑ i ∈ S, if a < f i then 1 else 0 := by
        apply sum_le_sum
        intro a _
        rw [← card_filter]
        have h := card_filter_add_card_filter_not (s:=S) (fun i => f i ≤ a)
        simp only [not_le] at h
        have := low a
        omega
      _ = ∑ i ∈ S, ∑ a ∈ range B, if a < f i then 1 else 0 := sum_comm
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        rw [← card_filter]
        exact (card_le_card (show (range B).filter (fun a => a < f i) ⊆ range (f i) from
          fun a ha => mem_range.mpr (mem_filter.mp ha).2)).trans (by simp)
  refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsum) S.card) ?_
  rw [mul_sum]
  have hc : S.card = ∑ _ ∈ S, (1:ℕ) := by simp
  rw [hc,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [he i hi]
  unfold f
  omega
end Erased
