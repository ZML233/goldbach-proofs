import Mathlib
import ResearchSupport.Defs

private theorem audit_erase_union (X Y : Finset ℕ) (q : ℕ)
    (h : X ∩ Y ⊆ {q}) :
    (X.erase q).card + Y.card ≤ (X ∪ Y).card ∧
      (q ∉ X ∨ q ∈ Y → (X.erase q).card + Y.card = (X ∪ Y).card) := by
  classical
  have hd : Disjoint (X.erase q) Y := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨hn,hx⟩ := Finset.mem_erase.mp hx
    exact hn (Finset.mem_singleton.mp (h (Finset.mem_inter.mpr ⟨hx,hy⟩)))
  have hsub : X.erase q ∪ Y ⊆ X ∪ Y := Finset.union_subset_union (Finset.erase_subset _ _) (fun _ hx => hx)
  rw [← Finset.card_union_of_disjoint hd]
  refine ⟨Finset.card_le_card hsub, ?_⟩
  intro hq
  congr 1
  apply Finset.Subset.antisymm hsub
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hy
  · by_cases he : x = q
    · subst x
      rcases hq with hq | hq
      · exact False.elim (hq hx)
      · exact Finset.mem_union_right _ hq
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he,hx⟩)
  · exact Finset.mem_union_right _ hy



private theorem dotEraseMinDichotomy {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (q : α) (hF : F.Nonempty) :
    (∃ X ∈ F, q ∉ X ∧ ∀ Y ∈ F, (X.erase q).card ≤ (Y.erase q).card) ∨
      (∃ X ∈ F, q ∈ X ∧ ∀ Y ∈ F, X.card ≤ Y.card) := by
  classical
  let M := F.image (fun X => (X.erase q).card)
  have hM : M.Nonempty := hF.image _
  let m := M.min' hM
  have hm : m ∈ M := M.min'_mem hM
  obtain ⟨X, hXF, hXm⟩ := Finset.mem_image.mp hm
  have hmin (Y : Finset α) (hY : Y ∈ F) : (X.erase q).card ≤ (Y.erase q).card := by
    rw [hXm]
    exact M.min'_le _ (Finset.mem_image.mpr ⟨Y, hY, rfl⟩)
  by_cases h : ∃ Z ∈ F, q ∉ Z ∧ ∀ Y ∈ F, (Z.erase q).card ≤ (Y.erase q).card
  · exact Or.inl h
  · right
    have hq : q ∈ X := by
      by_contra hn
      exact h ⟨X, hXF, hn, hmin⟩
    refine ⟨X, hXF, hq, ?_⟩
    intro Y hY
    have hx := Finset.card_erase_of_mem hq
    have hxpos : 0 < X.card := Finset.card_pos.mpr ⟨q, hq⟩
    by_cases hy : q ∈ Y
    · have hye := Finset.card_erase_of_mem hy
      have hypos : 0 < Y.card := Finset.card_pos.mpr ⟨q, hy⟩
      have hle := hmin Y hY
      omega
    · have hs : (X.erase q).card < (Y.erase q).card := by
        refine lt_of_le_of_ne (hmin Y hY) ?_
        intro heq
        apply h
        refine ⟨Y, hY, hy, ?_⟩
        intro Z hZ
        rw [← heq]
        exact hmin Z hZ
      rw [Finset.erase_eq_self.mpr hy] at hs
      omega



theorem Conjectures.Goldbach.Hpz34aSingle : by
  classical
  exact
    ∀ (F G : Finset (Finset ℕ)) (q : ℕ), F.Nonempty → G.Nonempty →
      (∀ X ∈ F, ∀ Y ∈ G, X ∩ Y ⊆ {q}) →
      ∃ D ⊆ ({q} : Finset ℕ), ∃ X ∈ F, ∃ Y ∈ G,
        let f := fun Z : Finset ℕ => (Z \ D).card
        let g := fun Z : Finset ℕ => (Z \ (({q} : Finset ℕ) \ D)).card
        (∀ S ∈ F, f X ≤ f S) ∧ (∀ T ∈ G, g Y ≤ g T) ∧
        f X + g Y = (X ∪ Y).card ∧
        ∀ S ∈ F, ∀ T ∈ G, (X ∪ Y).card ≤ (S ∪ T).card := by
  classical
  intro F G q hF hG hI
  rcases dotEraseMinDichotomy F q hF with ⟨X,hX,hn,hmin⟩ | ⟨X,hX,hq,hmin⟩
  · obtain ⟨Y,hY,hminY⟩ := Finset.exists_min_image G Finset.card hG
    refine ⟨{q}, Finset.Subset.refl _, X,hX,Y,hY, ?_⟩
    simp only [Finset.sdiff_self, Finset.sdiff_empty, Finset.sdiff_singleton_eq_erase, Finset.erase_singleton]
    have heq := (audit_erase_union X Y q (hI X hX Y hY)).2 (Or.inl hn)
    refine ⟨hmin,hminY,heq, ?_⟩
    intro S hS T hT
    calc
      (X ∪ Y).card = (X.erase q).card + Y.card := heq.symm
      _ ≤ (S.erase q).card + T.card := Nat.add_le_add (hmin S hS) (hminY T hT)
      _ ≤ (S ∪ T).card := (audit_erase_union S T q (hI S hS T hT)).1
  · obtain ⟨Y,hY,hminY⟩ := Finset.exists_min_image G (fun Z => (Z.erase q).card) hG
    refine ⟨∅,Finset.empty_subset _,X,hX,Y,hY, ?_⟩
    simp only [Finset.sdiff_empty, Finset.sdiff_singleton_eq_erase]
    have hI' (S : Finset ℕ) (hS : S ∈ F) (T : Finset ℕ) (hT : T ∈ G) :
        T ∩ S ⊆ {q} := by rw [Finset.inter_comm]; exact hI S hS T hT
    have heq := (audit_erase_union Y X q (hI' X hX Y hY)).2 (Or.inr hq)
    rw [Nat.add_comm, Finset.union_comm] at heq
    refine ⟨hmin,hminY,heq, ?_⟩
    intro S hS T hT
    calc
      (X ∪ Y).card = X.card + (Y.erase q).card := heq.symm
      _ ≤ S.card + (T.erase q).card := Nat.add_le_add (hmin S hS) (hminY T hT)
      _ ≤ (S ∪ T).card := by
        simpa only [Nat.add_comm, Finset.union_comm] using
          (audit_erase_union T S q (hI' S hS T hT)).1
