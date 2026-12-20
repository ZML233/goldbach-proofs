import Mathlib

theorem Conjectures.Goldbach.Hpw22vFrontShift : (by
  classical
  exact
    ∀ (X : Finset ℕ) (F : Finset (Finset ℕ)), (∀ e ∈ F, e ⊆ X) →
      let ok := fun (G : Finset (Finset ℕ)) (S : Finset ℕ) => ∀ e ∈ G, ¬ e ⊆ S
      let top := fun (G : Finset (Finset ℕ)) => X.powerset.filter (fun M => ok G M ∧
        ∀ T ∈ X.powerset, ok G T → M ⊆ T → M = T)

      ∀ E ⊆ X, ∀ S : Finset ℕ, (S ∈ top (insert E F) ↔
        (S ∈ top F ∧ ¬ E ⊆ S) ∨
        (∃ M ∈ top F, E ⊆ M ∧ ∃ x ∈ E, S = M.erase x ∧
          ∀ y ∈ X \ M, ¬ ok F (insert y S)))) := by
  classical
  intro X F hF ok top E hEX S
  have hmem : ∀ (G : Finset (Finset ℕ)) (M : Finset ℕ),
      M ∈ top G ↔ M ⊆ X ∧ ok G M ∧ ∀ T : Finset ℕ, T ⊆ X → ok G T → M ⊆ T → M = T := by
    intro G M
    simp only [top, Finset.mem_filter, Finset.mem_powerset]
  have hok_mono : ∀ {G : Finset (Finset ℕ)} {A B : Finset ℕ}, A ⊆ B → ok G B → ok G A := by
    intro G A B hAB hB e he heA
    exact hB e he (Finset.Subset.trans heA hAB)
  have hok_insert : ∀ {A : Finset ℕ}, ok (insert E F) A ↔ ¬ E ⊆ A ∧ ok F A := by
    intro A
    constructor
    · intro h
      exact ⟨h E (Finset.mem_insert_self E F), fun e he => h e (Finset.mem_insert_of_mem he)⟩
    · rintro ⟨hE, hF'⟩ e he
      rcases Finset.mem_insert.mp he with rfl | heF
      · exact hE
      · exact hF' e heF
  constructor
  · intro hS
    obtain ⟨hSX, hokEF_S, hmaxEF_S⟩ := (hmem (insert E F) S).mp hS
    obtain ⟨hnES, hokF_S⟩ := hok_insert.mp hokEF_S
    have hext : ∃ M : Finset ℕ, M ∈ top F ∧ S ⊆ M := by
      let C : Finset (Finset ℕ) := X.powerset.filter (fun T => ok F T ∧ S ⊆ T)
      have hSC : S ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hSX, hokF_S, Finset.Subset.rfl⟩
      obtain ⟨M, hMC, hMmax⟩ := Finset.exists_max_image C Finset.card ⟨S, hSC⟩
      have hMC' : M ⊆ X ∧ ok F M ∧ S ⊆ M := by
        simpa only [C, Finset.mem_filter, Finset.mem_powerset] using hMC
      refine ⟨M, (hmem F M).mpr ⟨hMC'.1, hMC'.2.1, ?_⟩, hMC'.2.2⟩
      intro T hTX hokT hMT
      have hTC : T ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hTX, hokT, Finset.Subset.trans hMC'.2.2 hMT⟩
      exact Finset.eq_of_subset_of_card_le hMT (hMmax T hTC)
    obtain ⟨M, hMtop, hSM⟩ := hext
    obtain ⟨hMX, hokF_M, _⟩ := (hmem F M).mp hMtop
    by_cases hEM : E ⊆ M
    · right
      have hex : ∃ x ∈ E, x ∉ S := by
        by_contra hall
        apply hnES
        intro x hxE
        by_contra hxS
        exact hall ⟨x, hxE, hxS⟩
      obtain ⟨x, hxE, hxS⟩ := hex
      have hSsub : S ⊆ M.erase x := by
        intro a haS
        refine Finset.mem_erase.mpr ⟨?_, hSM haS⟩
        intro hax
        rw [hax] at haS
        exact hxS haS
      have hokEF_er : ok (insert E F) (M.erase x) := by
        apply hok_insert.mpr
        refine ⟨?_, hok_mono (Finset.erase_subset x M) hokF_M⟩
        intro hEer
        exact (Finset.mem_erase.mp (hEer hxE)).1 rfl
      have hSeq : S = M.erase x :=
        hmaxEF_S (M.erase x) (Finset.Subset.trans (Finset.erase_subset x M) hMX) hokEF_er hSsub
      refine ⟨M, hMtop, hEM, x, hxE, hSeq, ?_⟩
      intro y hyXM hokFy
      have hyX : y ∈ X := (Finset.mem_sdiff.mp hyXM).1
      have hyM : y ∉ M := (Finset.mem_sdiff.mp hyXM).2
      have hokEF_y : ok (insert E F) (insert y S) := by
        apply hok_insert.mpr
        refine ⟨?_, hokFy⟩
        intro hEy
        rcases Finset.mem_insert.mp (hEy hxE) with hxy | hxS'
        · rw [hxy] at hxE
          exact hyM (hEM hxE)
        · exact hxS hxS'
      have hySsub : insert y S ⊆ X := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haS
        · exact hyX
        · exact hSX haS
      have hSy : S = insert y S :=
        hmaxEF_S (insert y S) hySsub hokEF_y (Finset.subset_insert y S)
      have hyS : y ∈ S := by
        rw [hSy]
        exact Finset.mem_insert_self y S
      exact hyM (hSM hyS)
    · left
      have hokEF_M : ok (insert E F) M := hok_insert.mpr ⟨hEM, hokF_M⟩
      have hSM_eq : S = M := hmaxEF_S M hMX hokEF_M hSM
      rw [hSM_eq]
      exact ⟨hMtop, hEM⟩
  · rintro (⟨hStop, hnES⟩ | ⟨M, hMtop, hEM, x, hxE, rfl, hnoext⟩)
    · obtain ⟨hSX, hokF_S, hmaxF_S⟩ := (hmem F S).mp hStop
      apply (hmem (insert E F) S).mpr
      refine ⟨hSX, hok_insert.mpr ⟨hnES, hokF_S⟩, ?_⟩
      intro T hTX hokEF_T hST
      exact hmaxF_S T hTX (hok_insert.mp hokEF_T).2 hST
    · obtain ⟨hMX, hokF_M, _⟩ := (hmem F M).mp hMtop
      have hSX : M.erase x ⊆ X := Finset.Subset.trans (Finset.erase_subset x M) hMX
      have hokEF_S : ok (insert E F) (M.erase x) := by
        apply hok_insert.mpr
        refine ⟨?_, hok_mono (Finset.erase_subset x M) hokF_M⟩
        intro hES
        exact (Finset.mem_erase.mp (hES hxE)).1 rfl
      apply (hmem (insert E F) (M.erase x)).mpr
      refine ⟨hSX, hokEF_S, ?_⟩
      intro T hTX hokEF_T hST
      obtain ⟨hnET, hokF_T⟩ := hok_insert.mp hokEF_T
      by_contra hne
      have hex : ∃ z ∈ T, z ∉ M.erase x := by
        by_contra hall
        apply hne
        apply Finset.Subset.antisymm hST
        intro z hzT
        by_contra hzS
        exact hall ⟨z, hzT, hzS⟩
      obtain ⟨z, hzT, hzS⟩ := hex
      by_cases hzM : z ∈ M
      · have hzx : z = x := by
          by_contra hne_zx
          exact hzS (Finset.mem_erase.mpr ⟨hne_zx, hzM⟩)
        apply hnET
        intro a haE
        have haM : a ∈ M := hEM haE
        by_cases hax : a = x
        · rw [hax, ← hzx]
          exact hzT
        · exact hST (Finset.mem_erase.mpr ⟨hax, haM⟩)
      · have hzXM : z ∈ X \ M := Finset.mem_sdiff.mpr ⟨hTX hzT, hzM⟩
        apply hnoext z hzXM
        have hsub : insert z (M.erase x) ⊆ T := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | haS
          · exact hzT
          · exact hST haS
        exact hok_mono hsub hokF_T
