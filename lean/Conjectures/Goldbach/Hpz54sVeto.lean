import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz54sVeto : (by
  classical
  exact
    ∀ (A B : Finset ℕ) (z d : ℕ), Disjoint A B → z ∉ A → z ∉ B → 0 < z → z ≤ d →
      let C := insert z (A ∪ B)
      (A.filter (fun x => x+d ∈ A)).card *
        (B.powerset.filter (fun U => (∑ u ∈ U, u) = d-z)).card ≤
        ((A ×ˢ C.powerset).filter (fun p => p.1 ∉ p.2 ∧ (∑ u ∈ p.2, u) = p.1)).card) := by
  classical
  intro A B z d hd hza hzb hz hzd C
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => (p.1+d, insert p.1 (insert z p.2))) ?_ ?_
  · rintro ⟨x,U⟩ hp
    obtain ⟨hx,hu⟩ := mem_product.mp hp
    obtain ⟨ha,ha'⟩ := mem_filter.mp hx
    obtain ⟨hub,hs⟩ := mem_filter.mp hu
    have sub := mem_powerset.mp hub
    have hout (y : ℕ) (hy : y ∈ A) : y ∉ U :=
      fun h => disjoint_left.mp hd hy (sub h)
    have xz : x ≠ z := fun e => hza (e ▸ ha)
    have yz : x+d ≠ z := fun e => hza (e ▸ ha')
    have zu : z ∉ U := fun h => hzb (sub h)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ha', mem_powerset.mpr ?_⟩, ?_, ?_⟩
    · apply insert_subset (show x ∈ C by simp [C,ha])
      exact insert_subset (mem_insert_self _ _) (sub.trans (subset_union_right.trans (subset_insert _ _)))
    · simp only [mem_insert, not_or]
      exact ⟨by omega, yz, hout _ ha'⟩
    · dsimp only
      rw [sum_insert (by simp [xz,hout x ha]), sum_insert zu, hs]
      omega
  · rintro ⟨x,U⟩ hp ⟨y,V⟩ hq he
    simp only [Prod.mk.injEq, add_left_inj] at he
    obtain ⟨rfl,hi⟩ := he
    have hx := (mem_filter.mp (mem_product.mp hp).1).1
    have hu := mem_powerset.mp (mem_filter.mp (mem_product.mp hp).2).1
    have hv := mem_powerset.mp (mem_filter.mp (mem_product.mp hq).2).1
    congr 1
    ext i
    have e := Finset.ext_iff.mp hi i
    simp only [mem_insert] at e
    have hn (h : i ∈ B) : i ≠ x ∧ i ≠ z :=
      ⟨fun eq => disjoint_left.mp hd hx (eq ▸ h), fun eq => hzb (eq ▸ h)⟩
    exact ⟨fun h => ((e.mp (.inr (.inr h))).resolve_left (hn (hu h)).1).resolve_left (hn (hu h)).2,
      fun h => ((e.mpr (.inr (.inr h))).resolve_left (hn (hv h)).1).resolve_left (hn (hv h)).2⟩
