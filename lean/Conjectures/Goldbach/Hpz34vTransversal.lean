import Mathlib

theorem Conjectures.Goldbach.Hpz34vTransversal : (by
  classical
  exact
    ∀ (M T : Finset ℕ) (A : ℕ → Finset ℕ),
      (∀ i ∈ M, A i ⊆ T) →
      (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (A i) (A j)) →
      ((T.powersetCard M.card).filter (fun S : Finset ℕ =>
        ∀ i ∈ M, (S ∩ A i).Nonempty)).card = ∏ i ∈ M, (A i).card) := by
  classical
  intro M T A hAT hDisj
  set s : Finset (M → ℕ) := Fintype.piFinset (fun x : M => A x.val) with hs
  set t : Finset (Finset ℕ) := (T.powersetCard M.card).filter (fun S : Finset ℕ =>
    ∀ i ∈ M, (S ∩ A i).Nonempty) with ht
  set phi : (M → ℕ) → Finset ℕ := fun g => M.attach.image g with hphi
  set psi : Finset ℕ → (M → ℕ) := fun S x =>
    if h : ∃ y, y ∈ S ∩ A x.val then h.choose else 0 with hpsi
  have hmem_s : ∀ g : M → ℕ, g ∈ s ↔ ∀ x : M, g x ∈ A x.val := by
    intro g
    rw [hs]
    exact Fintype.mem_piFinset
  have hcard_s : s.card = ∏ i ∈ M, (A i).card := by
    rw [hs, Fintype.card_piFinset]
    have h1 : (∏ x : M, (A x.val).card) = ∏ x ∈ M.attach, (A x.val).card := by
      simp
    rw [h1, Finset.prod_attach M (fun i => (A i).card)]
  have hEq : s.card = t.card := by
    refine Finset.card_nbij' phi psi ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_coe] at hg ⊢
      rw [hmem_s] at hg
      rw [ht, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · constructor
        · intro y hy
          simp only [hphi] at hy
          rw [Finset.mem_image] at hy
          obtain ⟨x, _, rfl⟩ := hy
          exact hAT x.val x.2 (hg x)
        · have hinj : Set.InjOn g (↑M.attach : Set M) := by
            intro x _ y _ hxy
            by_contra hne
            have hdx := hDisj x.val x.2 y.val y.2 (fun h => hne (Subtype.ext h))
            exact Finset.disjoint_left.mp hdx (hg x) (hxy ▸ hg y)
          simp only [hphi]
          rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
      · intro i hi
        exact ⟨g ⟨i, hi⟩, by
          rw [Finset.mem_inter]
          exact ⟨by simp only [hphi]; exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩,
            hg ⟨i, hi⟩⟩⟩
    · intro S hS
      simp only [Finset.mem_coe] at hS ⊢
      rw [ht, Finset.mem_filter] at hS
      obtain ⟨_, hShit⟩ := hS
      rw [hmem_s]
      intro x
      have hex : ∃ y, y ∈ S ∩ A x.val := hShit x.val x.2
      have hcs := hex.choose_spec
      rw [Finset.mem_inter] at hcs
      simp only [hpsi, hex, ↓reduceDIte]
      exact hcs.2
    · intro g hg
      simp only [Finset.mem_coe] at hg
      rw [hmem_s] at hg
      funext x
      have hne : ∃ y, y ∈ phi g ∩ A x.val := by
        refine ⟨g x, ?_⟩
        rw [Finset.mem_inter]
        exact ⟨by simp only [hphi]; exact Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩, hg x⟩
      have hcs := hne.choose_spec
      rw [Finset.mem_inter] at hcs
      obtain ⟨h1, h2⟩ := hcs
      simp only [hpsi, hne, ↓reduceDIte]
      simp only [hphi] at h1
      rw [Finset.mem_image] at h1
      obtain ⟨y, _, hy⟩ := h1
      have hyx : y = x := by
        by_contra hne'
        have hd := hDisj y.val y.2 x.val x.2 (fun h => hne' (Subtype.ext h))
        rw [← hy] at h2
        exact Finset.disjoint_left.mp hd (hg y) h2
      rw [← hy, hyx]
    · intro S hS
      simp only [Finset.mem_coe] at hS
      rw [ht, Finset.mem_filter] at hS
      obtain ⟨hSp, hShit⟩ := hS
      rw [Finset.mem_powersetCard] at hSp
      obtain ⟨hST, hScard⟩ := hSp
      have hmem_psi : ∀ x : M, psi S x ∈ S ∩ A x.val := by
        intro x
        have hex : ∃ y, y ∈ S ∩ A x.val := hShit x.val x.2
        simp only [hpsi, hex, ↓reduceDIte]
        exact hex.choose_spec
      have hinj : Set.InjOn (psi S) (↑M.attach : Set M) := by
        intro x _ y _ hxy
        by_contra hne'
        have h1 := hmem_psi x
        have h2 := hmem_psi y
        rw [Finset.mem_inter] at h1 h2
        have hd := hDisj x.val x.2 y.val y.2 (fun h => hne' (Subtype.ext h))
        exact Finset.disjoint_left.mp hd h1.2 (hxy ▸ h2.2)
      have hsub : phi (psi S) ⊆ S := by
        intro y hy
        simp only [hphi] at hy
        rw [Finset.mem_image] at hy
        obtain ⟨x, _, rfl⟩ := hy
        exact (Finset.mem_inter.mp (hmem_psi x)).1
      have hcard : (M.attach.image (psi S)).card = S.card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_attach, hScard]
      simp only [hphi]
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
  rw [← hEq]
  exact hcard_s
