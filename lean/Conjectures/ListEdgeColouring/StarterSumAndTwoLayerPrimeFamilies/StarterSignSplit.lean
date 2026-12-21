import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterSigns

open scoped Classical BigOperators
open Finset

namespace StarterResearch

theorem signs_join_bridge {V E : Type} [DecidableEq E] {n : ℕ}
    (g : E → Sym2 V) (o : Fin n ↪ V) (B C : Finset E) (a : E)
    (hd : Disjoint B C) (haB : a∉B) (haC : a∉C)
    (hSep : ∀ e∈B, ∀ f∈C, ¬ LecCross.Cross g o {e,f}) :
    LecCross.MS g o (insert a (B∪C)) =
      LecCross.MS g o (insert a B) * LecCross.MS g o (insert a C) := by
  let P₁ := ((insert a B).powersetCard 2).filter (LecCross.Cross g o)
  let P₂ := ((insert a C).powersetCard 2).filter (LecCross.Cross g o)
  let P₀ := ((insert a (B∪C)).powersetCard 2).filter (LecCross.Cross g o)
  have hD : Disjoint P₁ P₂ := by
    refine disjoint_left.mpr fun T hT₁ hT₂ => ?_
    have h₁ := (mem_powersetCard.mp (mem_filter.mp hT₁).1).1
    obtain ⟨h₂,hc⟩ := mem_powersetCard.mp (mem_filter.mp hT₂).1
    have hS : T ⊆ {a} := by
      intro x hx
      rcases mem_insert.mp (h₁ hx) with h | hb
      · exact mem_singleton.mpr h
      · rcases mem_insert.mp (h₂ hx) with h | hc
        · exact mem_singleton.mpr h
        · exact (disjoint_left.mp hd hb hc).elim
    have hle := Finset.card_le_card hS
    simp [hc] at hle
  have hUnion : P₀ = P₁∪P₂ := by
    ext T
    constructor
    · intro hT
      obtain ⟨he,hCross⟩ := mem_filter.mp hT
      obtain ⟨hSub,hC⟩ := mem_powersetCard.mp he
      obtain ⟨i,j,k,l,hij,hjk,hkl,e,he,f,hf,hE,hF⟩ := hCross
      have hNe : e≠f := by
        intro h
        subst f
        have h := LecCross.ord_inj (hij.trans hjk) (hjk.trans hkl) (hE.symm.trans hF)
        exact hij.ne h.1
      have hPair : ({e,f}:Finset E)⊆T := by
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact he
        · exact hf
      have hEq : T = {e,f} :=
        (Finset.eq_of_subset_of_card_le hPair (by rw [hC,Finset.card_pair hNe])).symm
      have hX : LecCross.Cross g o T := ⟨i,j,k,l,hij,hjk,hkl,e,he,f,hf,hE,hF⟩
      have hmkB (hb : e∈insert a B) (hb' : f∈insert a B) : T∈P₁ := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,hC⟩,hX⟩
        rw [hEq,insert_subset_iff,singleton_subset_iff]
        exact ⟨hb,hb'⟩
      have hmkC (hb : e∈insert a C) (hb' : f∈insert a C) : T∈P₂ := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,hC⟩,hX⟩
        rw [hEq,insert_subset_iff,singleton_subset_iff]
        exact ⟨hb,hb'⟩
      have ee := mem_insert.mp (hSub he)
      have ff := mem_insert.mp (hSub hf)
      rw [mem_union]
      rcases ee with era|ebc <;> rcases ff with fra|fbc
      · exact .inl (hmkB (mem_insert.mpr (.inl era)) (mem_insert.mpr (.inl fra)))
      · rcases mem_union.mp fbc with fb|fc
        · exact .inl (hmkB (mem_insert.mpr (.inl era)) (mem_insert.mpr (.inr fb)))
        · exact .inr (hmkC (mem_insert.mpr (.inl era)) (mem_insert.mpr (.inr fc)))
      · rcases mem_union.mp ebc with eb|ec
        · exact .inl (hmkB (mem_insert.mpr (.inr eb)) (mem_insert.mpr (.inl fra)))
        · exact .inr (hmkC (mem_insert.mpr (.inr ec)) (mem_insert.mpr (.inl fra)))
      · rcases mem_union.mp ebc with eb|ec <;> rcases mem_union.mp fbc with fb|fc
        · exact .inl (hmkB (mem_insert.mpr (.inr eb)) (mem_insert.mpr (.inr fb)))
        · exact (hSep e eb f fc (hEq ▸ hX)).elim
        · exact (hSep f fb e ec (by rw [Finset.pair_comm]; exact hEq ▸ hX)).elim
        · exact .inr (hmkC (mem_insert.mpr (.inr ec)) (mem_insert.mpr (.inr fc)))
    · intro hT
      rw [mem_union] at hT
      rcases hT with h | h
      · obtain ⟨hP,hX⟩ := mem_filter.mp h
        obtain ⟨hS,hC⟩ := mem_powersetCard.mp hP
        exact mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨hS.trans (insert_subset_insert _ subset_union_left),hC⟩, hX⟩
      · obtain ⟨hP,hX⟩ := mem_filter.mp h
        obtain ⟨hS,hC⟩ := mem_powersetCard.mp hP
        exact mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨hS.trans (insert_subset_insert _ subset_union_right),hC⟩, hX⟩
  change (-1 : ℤ)^P₀.card = (-1)^P₁.card * (-1)^P₂.card
  rw [hUnion,card_union_of_disjoint hD,pow_add]


end StarterResearch
