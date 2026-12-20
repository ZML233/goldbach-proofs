import Mathlib


theorem Conjectures.Goldbach.Hpz32mRecover : (by
  classical
  exact
    ∀ (T : Finset ℕ) (F : Finset (Finset ℕ)),
      (∀ P ∈ F, P ⊆ T) →
      let low := fun A : Finset (Finset ℕ) =>
        A.filter (fun X : Finset ℕ => ∀ Y ∈ A, Y ⊆ X → X = Y)
      let b := fun A : Finset (Finset ℕ) =>
        low (T.powerset.filter (fun X : Finset ℕ => ∀ P ∈ A, (X ∩ P).Nonempty))
      b (b F) = low F) := by
  classical
  intro T F hF low b
  let H (A : Finset (Finset ℕ)) := T.powerset.filter (fun X : Finset ℕ =>
    ∀ P ∈ A, (X ∩ P).Nonempty)
  have hh (A : Finset (Finset ℕ)) (X : Finset ℕ) :
      X ∈ H A ↔ X ⊆ T ∧ ∀ P ∈ A, (X ∩ P).Nonempty := by
    simp only [H, Finset.mem_filter, Finset.mem_powerset]
  have hb (A : Finset (Finset ℕ)) (X : Finset ℕ) :
      X ∈ b A ↔ X ∈ H A ∧ ∀ Y ∈ H A, Y ⊆ X → X = Y := Finset.mem_filter
  have hchar (X : Finset ℕ) : X ∈ H (b F) ↔ X ⊆ T ∧ ∃ P ∈ F, P ⊆ X := by
    constructor
    · intro hX
      obtain ⟨hXT, hhit⟩ := (hh _ _).mp hX
      refine ⟨hXT, ?_⟩
      by_contra hn
      let C := T \ X
      have hC : C ∈ H F := by
        apply (hh _ _).mpr
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro P hP
        by_contra hp
        apply hn
        refine ⟨P, hP, ?_⟩
        intro p hpP
        by_contra hpX
        exact hp ⟨p, Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hF P hP hpP, hpX⟩, hpP⟩⟩
      let G := C.powerset.filter (fun Y => Y ∈ H F)
      have hG : G.Nonempty :=
        ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hC⟩⟩
      obtain ⟨Y, hY, hmin⟩ := G.exists_min_image Finset.card hG
      obtain ⟨hYC, hYF⟩ := Finset.mem_filter.mp hY
      have hsub := Finset.mem_powerset.mp hYC
      have hy : Y ∈ b F := by
        refine (hb _ _).mpr ⟨hYF, ?_⟩
        intro Z hZ hZY
        by_contra hne
        have hZG : Z ∈ G :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hZY.trans hsub), hZ⟩
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hZY, (fun h => hne h.symm)⟩)
        exact hlt.not_ge (hmin Z hZG)
      obtain ⟨p, hp⟩ := hhit Y hy
      obtain ⟨hpX, hpY⟩ := Finset.mem_inter.mp hp
      exact (Finset.mem_sdiff.mp (hsub hpY)).2 hpX
    · rintro ⟨hXT,P,hP,hPX⟩
      refine (hh _ _).mpr ⟨hXT, ?_⟩
      intro Y hY
      have hYF := (hb _ _).mp hY
      obtain ⟨p, hp⟩ := ((hh _ _).mp hYF.1).2 P hP
      obtain ⟨hpY, hpP⟩ := Finset.mem_inter.mp hp
      exact ⟨p, Finset.mem_inter.mpr ⟨hPX hpP, hpY⟩⟩
  ext X
  constructor
  · intro hX
    obtain ⟨hHX, hmin⟩ := (hb _ _).mp hX
    obtain ⟨_, P, hP, hPX⟩ := (hchar X).mp hHX
    have hP' : P ∈ H (b F) := (hchar P).mpr ⟨hF P hP, P, hP, Finset.Subset.refl _⟩
    have hXP := hmin P hP' hPX
    subst P
    refine Finset.mem_filter.mpr ⟨hP, ?_⟩
    intro Y hY hYX
    exact hmin Y ((hchar Y).mpr ⟨hF Y hY, Y, hY, Finset.Subset.refl _⟩) hYX
  · intro hX
    obtain ⟨hXF,hmin⟩ := Finset.mem_filter.mp hX
    refine (hb _ _).mpr ⟨(hchar X).mpr ⟨hF X hXF, X, hXF, Finset.Subset.refl _⟩, ?_⟩
    intro Y hY hYX
    obtain ⟨_, P, hP, hPY⟩ := (hchar Y).mp hY
    have hXP := hmin P hP (hPY.trans hYX)
    exact Finset.Subset.antisymm (hXP.symm ▸ hPY) hYX

