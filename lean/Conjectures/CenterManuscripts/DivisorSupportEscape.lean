import Mathlib

theorem Conjectures.CenterManuscripts.DivisorSupportEscape : (by
  classical
  exact ∀ (C : Type) (B A : Set C), A.Finite → B ⊆ A → (Set.Finite (Set.univ : Set C) → B = Set.univ) → ((Aᶜ.Nonempty ↔ Infinite C) ∧ (Aᶜ.Nonempty → Aᶜ.Infinite))) := by
  intro C B A hA hBA hfin
  have hinf : Aᶜ.Nonempty → Aᶜ.Infinite := by
    rintro ⟨c, hc⟩ hAcFin
    have huniv : (Set.univ : Set C).Finite := by
      rw [← Set.union_compl_self A]
      exact hA.union hAcFin
    have hB : B = Set.univ := hfin huniv
    have hcB : c ∈ B := by
      rw [hB]
      trivial
    exact hc (hBA hcB)
  refine ⟨⟨?_, ?_⟩, hinf⟩
  · intro hne
    have hAcInf : Aᶜ.Infinite := hinf hne
    exact Set.infinite_univ_iff.mp (hAcInf.mono (Set.subset_univ _))
  · intro hC
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hAu : A = Set.univ := by
      ext c
      simp only [Set.mem_univ, iff_true]
      by_contra hc
      have : c ∈ Aᶜ := hc
      rw [hne] at this
      exact this
    have hunivFin : (Set.univ : Set C).Finite := by
      rw [← hAu]
      exact hA
    exact Set.infinite_univ_iff.mpr hC hunivFin
