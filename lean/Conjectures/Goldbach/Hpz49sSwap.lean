import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Hpz49sSwap : (by
  classical
  exact
    ∀ (F P Q : Finset (Finset ℕ)), P ⊆ F → Q ⊆ F →
      (∀ a ∈ F, a.Nonempty) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint x y) →
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Disjoint x y) →
      (∀ S ⊆ P, S.card ≤ 2 → ∀ R ⊆ F, P \ S ⊆ R →
        (∀ x ∈ R, ∀ y ∈ R, x ≠ y → Disjoint x y) → R.card ≤ P.card) →
      ∀ S ⊆ P, S.card ≤ 2 →
        (Q.filter (fun q => ∀ p ∈ P, ¬ Disjoint q p → p ∈ S)).card ≤ S.card) := by
  classical
  intro F P Q hP hQ hn hp hq hmax S hs hc
  let T := Q.filter (fun q => ∀ p ∈ P, ¬ Disjoint q p → p ∈ S)
  have cross : ∀ x ∈ P \ S, ∀ y ∈ T, Disjoint x y := by
    intro x hx y hy
    obtain ⟨hx, hxs⟩ := Finset.mem_sdiff.mp hx
    exact Disjoint.symm (Classical.byContradiction fun h => hxs ((Finset.mem_filter.mp hy).2 x hx h))
  have hd : Disjoint (P \ S) T := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    obtain ⟨z,hz⟩ := hn x (hP (Finset.mem_sdiff.mp hx).1)
    exact Finset.disjoint_left.mp (cross x hx x ht) hz hz
  have u := hmax S hs hc ((P \ S) ∪ T)
    (Finset.union_subset (fun _ hx => hP (Finset.mem_sdiff.mp hx).1)
      (fun _ hy => hQ (Finset.mem_filter.mp hy).1)) Finset.subset_union_left
  have v : ((P \ S) ∪ T).card ≤ P.card := by
    apply u
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with a|a <;> rcases Finset.mem_union.mp hy with b|b
    · exact hp x (Finset.mem_sdiff.mp a).1 y (Finset.mem_sdiff.mp b).1 hxy
    · exact cross x a y b
    · exact (cross y b x a).symm
    · exact hq x (Finset.mem_filter.mp a).1 y (Finset.mem_filter.mp b).1 hxy
  rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hs] at v
  change T.card ≤ S.card
  omega
