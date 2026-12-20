import Mathlib

theorem Conjectures.Goldbach.Hpz31vSwapLoss : (by
  classical
  exact
    ∀ (A B P : Finset ℕ),
      let sums := fun U V : Finset ℕ => (U ×ˢ V).image (fun z => z.1 + z.2)
      ∀ (t q r k : ℕ),
      let miss := fun V : Finset ℕ =>
        if t ∈ sums A V then 0 else Nat.choose (P.filter (fun p => ∀ y ∈ V, p + y ≠ t)).card k
      (((P.powersetCard k).filter (fun X =>
        t ∈ sums (A ∪ X) (insert q B) ∧ t ∉ sums (A ∪ X) (insert r B))).card) +
        miss (insert q (insert r B)) = miss (insert r B)) := by
  classical
  intro A B P sums t q r k miss
  have hit (U V : Finset ℕ) : t ∈ sums U V ↔ ∃ x ∈ U, ∃ y ∈ V, x + y = t := by
    simp [sums, Finset.mem_product, and_assoc]
  have cnt (V : Finset ℕ) :
      miss V = ((P.powersetCard k).filter (fun X => t ∉ sums (A ∪ X) V)).card := by
    unfold miss
    split
    · rename_i h
      have he : ((P.powersetCard k).filter (fun X => t ∉ sums (A ∪ X) V)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro X hx
        obtain ⟨x,hx',y,hy,e⟩ := (hit A V).mp h
        exact (Finset.mem_filter.mp hx).2 ((hit _ _).mpr
          ⟨x,Finset.mem_union_left _ hx',y,hy,e⟩)
      rw [he, Finset.card_empty]
    · rename_i h
      rw [← Finset.card_powersetCard]
      congr 1
      ext X
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff,
        hit, Finset.mem_union] at h ⊢
      grind
  rw [cnt, cnt]
  let S := (P.powersetCard k).filter (fun X => t ∉ sums (A ∪ X) (insert r B))
  have both (X : Finset ℕ) : t ∉ sums (A ∪ X) (insert q (insert r B)) ↔
      t ∉ sums (A ∪ X) (insert r B) ∧ t ∉ sums (A ∪ X) (insert q B) := by
    simp only [hit, Finset.mem_insert]
    grind
  have e := Finset.card_filter_add_card_filter_not
    (s := S) (fun X => t ∈ sums (A ∪ X) (insert q B))
  refine Eq.trans ?_ e
  congr 2 <;> ext X <;> simp only [S, Finset.mem_filter, both] <;> tauto
