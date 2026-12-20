import Mathlib

theorem Conjectures.Goldbach.Hpz29vPatchOverlap : (by
  classical
  exact
    ∀ (A B P Q M : Finset ℕ),
      let sums := fun U V : Finset ℕ => (U ×ˢ V).image (fun z => z.1 + z.2)
      Disjoint M (sums A B) →
      let L := M ∩ sums P B
      let R := M ∩ sums A Q
      let Z := M \ (L ∪ R)
      let W := (P ×ˢ Q).filter (fun z => z.1 + z.2 ∈ Z)
      (M ∩ sums (A ∪ P) (B ∪ Q)).card + (L ∩ R).card +
        (∑ t ∈ Z, ((W.filter (fun z => z.1 + z.2 = t)).card - 1)) =
        L.card + R.card + W.card) := by
  classical
  intro A B P Q M sums hd L R Z W
  let f : ℕ × ℕ → ℕ := fun z => z.1 + z.2
  let D := W.image f
  have hdZ : D = Z ∩ sums P Q := by
    ext t
    simp only [D,W,sums,f,Finset.mem_image,Finset.mem_filter,Finset.mem_inter]
    constructor
    · rintro ⟨z,⟨hz,ht⟩,rfl⟩
      exact ⟨ht,z,hz,rfl⟩
    · rintro ⟨ht,z,hz,rfl⟩
      exact ⟨z,⟨hz,ht⟩,rfl⟩
  have hsplit : sums (A ∪ P) (B ∪ Q) =
      (sums A B ∪ sums A Q) ∪ (sums P B ∪ sums P Q) := by
    simp only [sums, Finset.union_product, Finset.product_union, Finset.image_union]
    <;> ext <;> simp only [Finset.mem_union] <;> tauto
  have hall : M ∩ sums (A ∪ P) (B ∪ Q) = (L ∪ R) ∪ D := by
    rw [hsplit, hdZ]
    ext t
    have hn : t ∈ M → t ∉ sums A B := fun ht => Finset.disjoint_left.mp hd ht
    simp only [Z,L,R,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union]
    tauto
  have hdis : Disjoint (L ∪ R) D := by
    rw [hdZ]
    exact Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').1).2 h
  have hsum : (∑ t ∈ Z, (W.filter (fun z => f z = t)).card) = W.card := by
    calc
      _ = ∑ t ∈ Z, ∑ z ∈ W, if f z = t then (1 : ℕ) else 0 := by
        simp [← Finset.sum_filter]
      _ = ∑ z ∈ W, ∑ t ∈ Z, if f z = t then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ _z ∈ W, (1 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro z hz
        have h : f z ∈ Z := (Finset.mem_filter.mp hz).2
        simp [h]
      _ = _ := by simp
  have hD : (∑ t ∈ Z, if t ∈ D then (1 : ℕ) else 0) = D.card := by
    rw [← Finset.sum_filter]
    have he : Z.filter (fun t => t ∈ D) = D := by
      ext t
      rw [Finset.mem_filter,hdZ,Finset.mem_inter]
      tauto
    simp [he]
  have hc : (∑ t ∈ Z, ((W.filter (fun z => f z = t)).card - 1)) + D.card = W.card := by
    rw [← hD, ← Finset.sum_add_distrib, ← hsum]
    refine Finset.sum_congr rfl ?_
    intro t _
    by_cases ht : t ∈ D
    · rw [if_pos ht]
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp ht
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,he⟩⟩)
    · rw [if_neg ht]
      have he : W.filter (fun z => f z = t) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact ht (Finset.mem_image.mpr ⟨z,(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩)
      simp [he]
  rw [hall, Finset.card_union_of_disjoint hdis]
  have hu := Finset.card_union_add_card_inter L R
  dsimp only [f] at hc
  omega
