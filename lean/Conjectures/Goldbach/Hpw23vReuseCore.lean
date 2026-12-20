import Mathlib

theorem Conjectures.Goldbach.Hpw23vReuseCore : (by
  classical
  exact
    ∀ (Q : Finset ℕ) (D : Finset (Finset ℕ)), (∀ A ∈ D, A ⊆ Q) →

      ∀ B ⊆ Q,
      let U := D.filter (fun A => Disjoint A B)
      let C := U.filter (fun A => ∀ E ∈ U, E ⊆ A → E = A)
      let hit := fun (S : Finset ℕ) (F : Finset (Finset ℕ)) => ∀ A ∈ F, ∃ i ∈ A, i ∈ S
      let good := fun F => ∀ S ⊆ Q, (hit S F ↔ hit (S ∪ B) D)
      good C ∧ ∀ F ⊆ D, good F → C ⊆ F) := by
  classical
  intro Q D hD B _hB
  let U := D.filter (fun A => Disjoint A B)
  let C := U.filter (fun A => ∀ E ∈ U, E ⊆ A → E = A)
  have minimal : ∀ A ∈ U, ∃ E ∈ C, E ⊆ A := by
    intro A hA
    let V := U.filter (fun E => E ⊆ A)
    have hv : A ∈ V := Finset.mem_filter.mpr ⟨hA, Finset.Subset.refl _⟩
    obtain ⟨E,hE,hmin⟩ := Finset.exists_min_image V Finset.card ⟨A,hv⟩
    obtain ⟨hu,hea⟩ := Finset.mem_filter.mp hE
    refine ⟨E, Finset.mem_filter.mpr ⟨hu, ?_⟩, hea⟩
    intro T ht hte
    exact Finset.eq_of_subset_of_card_le hte
      (hmin T (Finset.mem_filter.mpr ⟨ht, hte.trans hea⟩))
  constructor
  · intro S _hS
    constructor
    · intro hc A ha
      by_cases hd : Disjoint A B
      · obtain ⟨E,he,hea⟩ := minimal A (Finset.mem_filter.mpr ⟨ha,hd⟩)
        obtain ⟨i,hi,hs⟩ := hc E he
        exact ⟨i,hea hi,Finset.mem_union_left _ hs⟩
      · obtain ⟨i,hi,hb⟩ := Finset.not_disjoint_iff.mp hd
        exact ⟨i,hi,Finset.mem_union_right _ hb⟩
    · intro hh A ha
      obtain ⟨hu,_⟩ := Finset.mem_filter.mp ha
      obtain ⟨hd,hdis⟩ := Finset.mem_filter.mp hu
      obtain ⟨i,hi,hmem⟩ := hh A hd
      exact ⟨i,hi,(Finset.mem_union.mp hmem).resolve_right (Finset.disjoint_left.mp hdis hi)⟩
  · intro F hf hgood A ha
    obtain ⟨hu,hmin⟩ := Finset.mem_filter.mp ha
    obtain ⟨hd,hdis⟩ := Finset.mem_filter.mp hu
    by_contra hnot
    have hitF : ∀ E ∈ F, ∃ i ∈ E, i ∈ Q \ A := by
      intro E he
      have hns : ¬ E ⊆ A := by
        intro hsub
        have heu : E ∈ U := Finset.mem_filter.mpr ⟨hf he, Disjoint.mono_left hsub hdis⟩
        exact hnot ((hmin E heu hsub) ▸ he)
      obtain ⟨i,hi,hia⟩ := Finset.not_subset.mp hns
      exact ⟨i,hi,Finset.mem_sdiff.mpr ⟨hD E (hf he) hi,hia⟩⟩
    obtain ⟨i,hi,hmem⟩ := (hgood (Q \ A) Finset.sdiff_subset).mp hitF A hd
    rcases Finset.mem_union.mp hmem with hs|hb
    · exact (Finset.mem_sdiff.mp hs).2 hi
    · exact Finset.disjoint_left.mp hdis hi hb
