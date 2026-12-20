import Mathlib

private lemma finset_involution (T : Finset ℕ) :
    ∃ τ : ℕ → ℕ, (∀ x, τ (τ x) = x) ∧ (∀ x ∉ T, τ x = x) ∧
      (T.filter (fun x => τ x = x)).card ≤ 1 := by
  suffices ∀ n (T : Finset ℕ), T.card = n →
      ∃ τ : ℕ → ℕ, (∀ x, τ (τ x) = x) ∧ (∀ x ∉ T, τ x = x) ∧
        (T.filter (fun x => τ x = x)).card ≤ 1 from
    this T.card T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hcard
    by_cases hle : T.card ≤ 1
    · refine ⟨id, fun _ => rfl, fun _ _ => rfl, ?_⟩
      exact (Finset.card_filter_le _ _).trans hle
    · have hgt : 1 < T.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
      let T' := (T.erase a).erase b
      have hT'sub : T' ⊆ T := (Finset.erase_subset b _).trans (Finset.erase_subset a T)
      have hcard' : T'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hT'sub, fun h => by
            have : a ∈ T' := h.symm ▸ ha
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1 rfl⟩)
      obtain ⟨τ', hτ'inv, hτ'out, hτ'fix⟩ := ih T'.card hcard' T' rfl
      have hτ'a : τ' a = a :=
        hτ'out a (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl)
      have hτ'b : τ' b = b :=
        hτ'out b (fun h => (Finset.mem_erase.mp h).1 rfl)
      refine ⟨fun x => if x = a then b else if x = b then a else τ' x, ?_, ?_, ?_⟩
      · intro x
        by_cases hxa : x = a
        · subst hxa; simp [hab, hab.symm]
        · by_cases hxb : x = b
          · subst hxb; simp [hab, hab.symm]
          · have h1 : τ' x ≠ a := fun h => hxa (by rw [← hτ'inv x, h, hτ'a])
            have h2 : τ' x ≠ b := fun h => hxb (by rw [← hτ'inv x, h, hτ'b])
            simp [hxa, hxb, h1, h2, hτ'inv x]
      · intro x hx
        have hxa : x ≠ a := fun h => hx (h ▸ ha)
        have hxb : x ≠ b := fun h => hx (h ▸ hb)
        have hx' : x ∉ T' := fun h => hx (hT'sub h)
        simp [hxa, hxb, hτ'out x hx']
      · refine le_trans (Finset.card_le_card ?_) hτ'fix
        intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        obtain ⟨hxT, hfix⟩ := hx
        have hxa : x ≠ a := by
          intro h; subst h; simp at hfix; exact hab hfix.symm
        have hxb : x ≠ b := by
          intro h; subst h; simp [hab.symm] at hfix; exact hab hfix
        simp [hxa, hxb] at hfix
        exact ⟨Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxT⟩⟩, hfix⟩

private lemma laminar_involution (S : Finset ℕ) (G : Finset (Finset ℕ))
    (hsub : ∀ A ∈ G, A ⊆ S)
    (hlam : ∀ A ∈ G, ∀ B ∈ G, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) :
    ∃ σ : ℕ → ℕ, (∀ x, σ (σ x) = x) ∧ (∀ x ∉ S, σ x = x) ∧
      (S.filter (fun x => σ x = x)).card ≤ 1 ∧
      ∀ A ∈ G, (A.filter (fun x => σ x ∉ A ∨ σ x = x)).card ≤ 1 := by
  suffices ∀ n (S : Finset ℕ) (G : Finset (Finset ℕ)), S.card = n →
      (∀ A ∈ G, A ⊆ S) →
      (∀ A ∈ G, ∀ B ∈ G, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) →
      ∃ σ : ℕ → ℕ, (∀ x, σ (σ x) = x) ∧ (∀ x ∉ S, σ x = x) ∧
        (S.filter (fun x => σ x = x)).card ≤ 1 ∧
        ∀ A ∈ G, (A.filter (fun x => σ x ∉ A ∨ σ x = x)).card ≤ 1 from
    this S.card S G rfl hsub hlam
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S G hcard hsub hlam
    classical
    by_cases hle : S.card ≤ 1
    · refine ⟨id, fun _ => rfl, fun _ _ => rfl, (Finset.card_filter_le _ _).trans hle, ?_⟩
      intro A hA
      exact (Finset.card_filter_le _ _).trans ((Finset.card_le_card (hsub A hA)).trans hle)
    · let G' := G.filter (fun A => A ⊂ S)
      let M := G'.filter (fun A => ∀ B ∈ G', A ⊆ B → A = B)
      have hM_sub_G : ∀ A ∈ M, A ∈ G :=
        fun A hA => (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
      have hM_ssub : ∀ A ∈ M, A ⊂ S :=
        fun A hA => (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
      have hM_sub : ∀ A ∈ M, A ⊆ S :=
        fun A hA => (Finset.ssubset_iff_subset_ne.mp (hM_ssub A hA)).1
      have hM_max : ∀ A ∈ M, ∀ B ∈ G', A ⊆ B → A = B :=
        fun A hA => (Finset.mem_filter.mp hA).2
      have hM_disj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := by
        intro A hA B hB hne
        rcases hlam A (hM_sub_G A hA) B (hM_sub_G B hB) with hd | hAB | hBA
        · exact hd
        · exact (hne (hM_max A hA B (Finset.mem_filter.mp hB).1 hAB)).elim
        · exact (hne (hM_max B hB A (Finset.mem_filter.mp hA).1 hBA).symm).elim
      have hG'_cov : ∀ B ∈ G', ∃ A ∈ M, B ⊆ A := by
        intro B hB
        let C := G'.filter (fun A => B ⊆ A)
        have hCne : C.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨hB, Finset.Subset.refl B⟩⟩
        obtain ⟨A, hAC, hAmax⟩ := Finset.exists_max_image C Finset.card hCne
        have hAG' : A ∈ G' := (Finset.mem_filter.mp hAC).1
        have hBA : B ⊆ A := (Finset.mem_filter.mp hAC).2
        refine ⟨A, Finset.mem_filter.mpr ⟨hAG', ?_⟩, hBA⟩
        intro D hDG' hAD
        have hDC : D ∈ C := Finset.mem_filter.mpr ⟨hDG', hBA.trans hAD⟩
        exact Finset.eq_of_subset_of_card_le hAD (hAmax D hDC)
      have hσA_ex : ∀ A ∈ M, ∃ σA : ℕ → ℕ,
          (∀ x, σA (σA x) = x) ∧ (∀ x ∉ A, σA x = x) ∧
          (A.filter (fun x => σA x = x)).card ≤ 1 ∧
          ∀ B ∈ G.filter (· ⊆ A), (B.filter (fun x => σA x ∉ B ∨ σA x = x)).card ≤ 1 := by
        intro A hA
        have hAcard : A.card < n := hcard ▸ Finset.card_lt_card (hM_ssub A hA)
        refine ih A.card hAcard A (G.filter (· ⊆ A)) rfl ?_ ?_
        · intro B hB; exact (Finset.mem_filter.mp hB).2
        · intro B hB C hC
          exact hlam B (Finset.mem_filter.mp hB).1 C (Finset.mem_filter.mp hC).1
      let σA : Finset ℕ → ℕ → ℕ := fun A =>
        if hA : A ∈ M then (hσA_ex A hA).choose else id
      have hσA_spec : ∀ A (hA : A ∈ M),
          (∀ x, σA A (σA A x) = x) ∧ (∀ x ∉ A, σA A x = x) ∧
          (A.filter (fun x => σA A x = x)).card ≤ 1 ∧
          ∀ B ∈ G.filter (· ⊆ A), (B.filter (fun x => σA A x ∉ B ∨ σA A x = x)).card ≤ 1 := by
        intro A hA
        simpa only [σA, dif_pos hA] using (hσA_ex A hA).choose_spec
      have hσA_mem : ∀ A ∈ M, ∀ x ∈ A, σA A x ∈ A := by
        intro A hA x hx
        by_contra hnot
        have hfix := (hσA_spec A hA).2.1 (σA A x) hnot
        rw [(hσA_spec A hA).1 x] at hfix
        exact hnot (hfix ▸ hx)
      let Rem : Finset ℕ :=
        (S \ M.biUnion id) ∪ M.biUnion (fun A => A.filter (fun x => σA A x = x))
      have hRem_sub : Rem ⊆ S := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact (Finset.mem_sdiff.mp h1).1
        · rcases Finset.mem_biUnion.mp h2 with ⟨A, hAM, hxA⟩
          exact hM_sub A hAM (Finset.mem_filter.mp hxA).1
      obtain ⟨τ, hτ_inv, hτ_out, hτ_fix⟩ := finset_involution Rem
      have hτ_mem : ∀ x ∈ Rem, τ x ∈ Rem := by
        intro x hx
        by_contra hnot
        have hfix := hτ_out (τ x) hnot
        rw [hτ_inv x] at hfix
        exact hnot (hfix ▸ hx)
      have hmem_Rem_of_M : ∀ A ∈ M, ∀ x ∈ A, x ∈ Rem ↔ σA A x = x := by
        intro A hAM x hxA
        constructor
        · intro hxRem
          rcases Finset.mem_union.mp hxRem with h1 | h2
          · exfalso
            exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_biUnion.mpr ⟨A, hAM, hxA⟩)
          · rcases Finset.mem_biUnion.mp h2 with ⟨B, hBM, hxB⟩
            have hxB' : x ∈ B := (Finset.mem_filter.mp hxB).1
            have hAB : A = B := by
              by_contra hne
              exact Finset.disjoint_left.mp (hM_disj A hAM B hBM hne) hxA hxB'
            subst hAB
            exact (Finset.mem_filter.mp hxB).2
        · intro hfix
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨A, hAM, Finset.mem_filter.mpr ⟨hxA, hfix⟩⟩)
      let σ : ℕ → ℕ := fun x =>
        if x ∈ Rem then τ x
        else if h : ∃ A ∈ M, x ∈ A then σA h.choose x
        else x
      have hσ_on_M : ∀ A ∈ M, ∀ x ∈ A, x ∉ Rem → σ x = σA A x := by
        intro A hAM x hxA hxRem
        have hex : ∃ B ∈ M, x ∈ B := ⟨A, hAM, hxA⟩
        have hEq : hex.choose = A := by
          by_contra hne
          exact Finset.disjoint_left.mp (hM_disj hex.choose hex.choose_spec.1 A hAM hne)
            hex.choose_spec.2 hxA
        simp only [σ, hxRem, ↓reduceIte, dif_pos hex, hEq]
      have hσA_not_Rem : ∀ A ∈ M, ∀ x ∈ A, x ∉ Rem → σA A x ∉ Rem := by
        intro A hAM x hxA hxRem hyRem
        have hyA : σA A x ∈ A := hσA_mem A hAM x hxA
        have hfix : σA A (σA A x) = σA A x := (hmem_Rem_of_M A hAM (σA A x) hyA).mp hyRem
        rw [(hσA_spec A hAM).1 x] at hfix
        exact hxRem ((hmem_Rem_of_M A hAM x hxA).mpr hfix.symm)
      have hσ_inv : ∀ x, σ (σ x) = x := by
        intro x
        by_cases hxRem : x ∈ Rem
        · have hτxRem : τ x ∈ Rem := hτ_mem x hxRem
          simp only [σ, hxRem, ↓reduceIte, hτxRem, ↓reduceIte, hτ_inv x]
        · by_cases hex : ∃ A ∈ M, x ∈ A
          · obtain ⟨A, hAM, hxA⟩ := hex
            have h1 : σ x = σA A x := hσ_on_M A hAM x hxA hxRem
            have hyA : σA A x ∈ A := hσA_mem A hAM x hxA
            have hyRem : σA A x ∉ Rem := hσA_not_Rem A hAM x hxA hxRem
            rw [h1, hσ_on_M A hAM (σA A x) hyA hyRem, (hσA_spec A hAM).1 x]
          · have h1 : σ x = x := by simp only [σ, hxRem, ↓reduceIte, dif_neg hex]
            rw [h1, h1]
      have hσ_out : ∀ x ∉ S, σ x = x := by
        intro x hxS
        have hxRem : x ∉ Rem := fun h => hxS (hRem_sub h)
        have hex : ¬ ∃ A ∈ M, x ∈ A := by
          rintro ⟨A, hAM, hxA⟩
          exact hxS (hM_sub A hAM hxA)
        simp only [σ, hxRem, ↓reduceIte, dif_neg hex]
      have hσ_fix : (S.filter (fun x => σ x = x)).card ≤ 1 := by
        refine le_trans (Finset.card_le_card ?_) hτ_fix
        intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        obtain ⟨hxS, hfix⟩ := hx
        by_cases hxRem : x ∈ Rem
        · exact ⟨hxRem, by simpa only [σ, hxRem, ↓reduceIte] using hfix⟩
        · exfalso
          have hex : ∃ A ∈ M, x ∈ A := by
            by_contra hno
            have hnotU : x ∉ M.biUnion id := by
              intro hU
              rcases Finset.mem_biUnion.mp hU with ⟨A, hAM, hxA⟩
              exact hno ⟨A, hAM, hxA⟩
            exact hxRem (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxS, hnotU⟩))
          obtain ⟨A, hAM, hxA⟩ := hex
          rw [hσ_on_M A hAM x hxA hxRem] at hfix
          exact hxRem ((hmem_Rem_of_M A hAM x hxA).mpr hfix)
      have hσ_G : ∀ B ∈ G, (B.filter (fun x => σ x ∉ B ∨ σ x = x)).card ≤ 1 := by
        intro B hBG
        by_cases hBS : B = S
        · subst hBS
          refine le_trans (Finset.card_le_card ?_) hσ_fix
          intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          refine ⟨hx.1, ?_⟩
          rcases hx.2 with hnot | hfix
          · exfalso
            have hfix' : σ (σ x) = σ x := hσ_out (σ x) hnot
            rw [hσ_inv x] at hfix'
            exact hnot (hfix' ▸ hx.1)
          · exact hfix
        · have hBssub : B ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub B hBG, hBS⟩
          obtain ⟨A, hAM, hBA⟩ := hG'_cov B (Finset.mem_filter.mpr ⟨hBG, hBssub⟩)
          have hB_in : B ∈ G.filter (· ⊆ A) := Finset.mem_filter.mpr ⟨hBG, hBA⟩
          refine le_trans (Finset.card_le_card ?_) ((hσA_spec A hAM).2.2.2 B hB_in)
          intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          refine ⟨hx.1, ?_⟩
          by_contra hgood
          have h1 : σA A x ∈ B := by_contra fun h => hgood (Or.inl h)
          have h2 : σA A x ≠ x := fun h => hgood (Or.inr h)
          have hxRem : x ∉ Rem := mt (hmem_Rem_of_M A hAM x (hBA hx.1)).mp h2
          have hσx : σ x = σA A x := hσ_on_M A hAM x (hBA hx.1) hxRem
          rw [hσx] at hx
          exact hx.2.elim (fun h => h h1) h2
      exact ⟨σ, hσ_inv, hσ_out, hσ_fix, hσ_G⟩

private lemma two_involution_coloring (S : Finset ℕ) (σ₁ σ₂ : ℕ → ℕ)
    (h1_inv : ∀ x, σ₁ (σ₁ x) = x) (h1_out : ∀ x ∉ S, σ₁ x = x)
    (h2_inv : ∀ x, σ₂ (σ₂ x) = x) (h2_out : ∀ x ∉ S, σ₂ x = x) :
    ∃ c : ℕ → ℤ, (∀ x ∈ S, c x = 1 ∨ c x = -1) ∧
      (∀ x ∈ S, σ₁ x ≠ x → c (σ₁ x) = -c x) ∧
      (∀ x ∈ S, σ₂ x ≠ x → c (σ₂ x) = -c x) := by
  suffices ∀ n (S : Finset ℕ) (σ₁ σ₂ : ℕ → ℕ), S.card = n →
      (∀ x, σ₁ (σ₁ x) = x) → (∀ x ∉ S, σ₁ x = x) →
      (∀ x, σ₂ (σ₂ x) = x) → (∀ x ∉ S, σ₂ x = x) →
      ∃ c : ℕ → ℤ, (∀ x ∈ S, c x = 1 ∨ c x = -1) ∧
        (∀ x ∈ S, σ₁ x ≠ x → c (σ₁ x) = -c x) ∧
        (∀ x ∈ S, σ₂ x ≠ x → c (σ₂ x) = -c x) from
    this S.card S σ₁ σ₂ rfl h1_inv h1_out h2_inv h2_out
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S σ₁ σ₂ hcard h1_inv h1_out h2_inv h2_out
    classical
    by_cases hSempty : S = ∅
    · subst hSempty
      exact ⟨fun _ => 1, by simp, by simp, by simp⟩
    have h1_mem : ∀ x ∈ S, σ₁ x ∈ S := by
      intro x hx; by_contra hnot
      have h := h1_out (σ₁ x) hnot; rw [h1_inv x] at h; exact hnot (h ▸ hx)
    have h2_mem : ∀ x ∈ S, σ₂ x ∈ S := by
      intro x hx; by_contra hnot
      have h := h2_out (σ₂ x) hnot; rw [h2_inv x] at h; exact hnot (h ▸ hx)
    have step_fix : ∀ (τ₁ τ₂ : ℕ → ℕ),
        (∀ x, τ₁ (τ₁ x) = x) → (∀ x ∉ S, τ₁ x = x) →
        (∀ x, τ₂ (τ₂ x) = x) → (∀ x ∉ S, τ₂ x = x) →
        (∃ x₀ ∈ S, τ₁ x₀ = x₀) →
        ∃ c : ℕ → ℤ, (∀ x ∈ S, c x = 1 ∨ c x = -1) ∧
          (∀ x ∈ S, τ₁ x ≠ x → c (τ₁ x) = -c x) ∧
          (∀ x ∈ S, τ₂ x ≠ x → c (τ₂ x) = -c x) := by
      intro τ₁ τ₂ hτ1_inv hτ1_out hτ2_inv hτ2_out ⟨x₀, hx₀S, hτ1_fix⟩
      let S' := S.erase x₀
      have hcard' : S'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.erase_ssubset hx₀S)
      let τ₂' : ℕ → ℕ := fun x => if x = x₀ ∨ x = τ₂ x₀ then x else τ₂ x
      have hτ1_out' : ∀ x ∉ S', τ₁ x = x := by
        intro x hx
        by_cases hxx₀ : x = x₀
        · subst hxx₀; exact hτ1_fix
        · exact hτ1_out x (fun h => hx (Finset.mem_erase.mpr ⟨hxx₀, h⟩))
      have hτ2'_inv : ∀ x, τ₂' (τ₂' x) = x := by
        intro x
        by_cases hx : x = x₀ ∨ x = τ₂ x₀
        · simp only [τ₂', hx, ↓reduceIte]
        · have hnot : ¬(τ₂ x = x₀ ∨ τ₂ x = τ₂ x₀) := by
            rintro (h | h)
            · exact hx (Or.inr (by rw [← h, hτ2_inv x]))
            · exact hx (Or.inl (by rw [← hτ2_inv x, h, hτ2_inv x₀]))
          simp only [τ₂', hx, ↓reduceIte, hnot, ↓reduceIte, hτ2_inv x]
      have hτ2'_out' : ∀ x ∉ S', τ₂' x = x := by
        intro x hx
        by_cases hxx₀ : x = x₀
        · simp [τ₂', hxx₀]
        · by_cases hxx1 : x = τ₂ x₀
          · simp [τ₂', hxx1]
          · have hxS : x ∉ S := fun h => hx (Finset.mem_erase.mpr ⟨hxx₀, h⟩)
            simp [τ₂', hxx₀, hxx1, hτ2_out x hxS]
      obtain ⟨c', hc'_val, hc'_1, hc'_2⟩ :=
        ih S'.card hcard' S' τ₁ τ₂' rfl hτ1_inv hτ1_out' hτ2'_inv hτ2'_out'
      let c : ℕ → ℤ := fun x =>
        if x = x₀ then (if τ₂ x₀ = x₀ then 1 else -c' (τ₂ x₀)) else c' x
      have hτ2x₀S : τ₂ x₀ ∈ S := by
        by_contra hnot
        have h := hτ2_out (τ₂ x₀) hnot; rw [hτ2_inv x₀] at h; exact hnot (h ▸ hx₀S)
      refine ⟨c, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxx₀ : x = x₀
        · subst hxx₀
          simp only [c, ↓reduceIte]
          by_cases hf : τ₂ x = x
          · simp [hf]
          · simp only [hf, ↓reduceIte]
            rcases hc'_val (τ₂ x) (Finset.mem_erase.mpr ⟨hf, hτ2x₀S⟩) with h1 | h1 <;> simp [h1]
        · simp only [c, hxx₀, ↓reduceIte]
          exact hc'_val x (Finset.mem_erase.mpr ⟨hxx₀, hx⟩)
      · intro x hx hne
        have hxx₀ : x ≠ x₀ := fun h => hne (h ▸ hτ1_fix)
        have hτ1x₀ : τ₁ x ≠ x₀ := fun h => hxx₀ (by rw [← hτ1_inv x, h, hτ1_fix])
        simp only [c, hxx₀, ↓reduceIte, hτ1x₀, ↓reduceIte]
        exact hc'_1 x (Finset.mem_erase.mpr ⟨hxx₀, hx⟩) hne
      · intro x hx hne
        by_cases hxx₀ : x = x₀
        · subst hxx₀
          simp only [c, ↓reduceIte, hne]
          omega
        · by_cases hxx1 : x = τ₂ x₀
          · have hτ2x : τ₂ x = x₀ := by rw [hxx1, hτ2_inv x₀]
            have hne0 : τ₂ x₀ ≠ x₀ := by rw [← hxx1]; exact hxx₀
            rw [hτ2x]
            simp only [c, ↓reduceIte, hne0, hxx₀]
            rw [hxx1]
          · have hτ2x_ne : τ₂ x ≠ x₀ := fun h => hxx1 (by rw [← h, hτ2_inv x])
            have hτ2'_eq : τ₂' x = τ₂ x := by simp [τ₂', hxx₀, hxx1]
            simp only [c, hxx₀, ↓reduceIte, hτ2x_ne, ↓reduceIte]
            rw [← hτ2'_eq]
            exact hc'_2 x (Finset.mem_erase.mpr ⟨hxx₀, hx⟩) (hτ2'_eq.symm ▸ hne)
    by_cases hfix1 : ∃ x₀ ∈ S, σ₁ x₀ = x₀
    · exact step_fix σ₁ σ₂ h1_inv h1_out h2_inv h2_out hfix1
    by_cases hfix2 : ∃ x₀ ∈ S, σ₂ x₀ = x₀
    · obtain ⟨c, hc1, hc2, hc3⟩ := step_fix σ₂ σ₁ h2_inv h2_out h1_inv h1_out hfix2
      exact ⟨c, hc1, hc3, hc2⟩
    have h1_nofix : ∀ x ∈ S, σ₁ x ≠ x := fun x hx h => hfix1 ⟨x, hx, h⟩
    have h2_nofix : ∀ x ∈ S, σ₂ x ≠ x := fun x hx h => hfix2 ⟨x, hx, h⟩
    obtain ⟨x₀, hx₀S⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
    let f : ℕ → ℕ := fun x => σ₂ (σ₁ x)
    let g : ℕ → ℕ := fun x => σ₁ (σ₂ x)
    have hfg : ∀ x, f (g x) = x := fun x => by simp only [f, g, h1_inv, h2_inv]
    have hgf : ∀ x, g (f x) = x := fun x => by simp only [f, g, h1_inv, h2_inv]
    have hf_mem : ∀ x ∈ S, f x ∈ S := fun x hx => h2_mem _ (h1_mem x hx)
    have hf_iter_mem : ∀ k x, x ∈ S → f^[k] x ∈ S := by
      intro k
      induction k with
      | zero => intro x hx; exact hx
      | succ k ihk =>
        intro x hx
        rw [Function.iterate_succ_apply' f]
        exact hf_mem _ (ihk x hx)
    have hgf_iter : ∀ k x, g^[k] (f^[k] x) = x := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ihk =>
        intro x
        rw [Function.iterate_succ_apply' f, Function.iterate_succ_apply g, hgf, ihk]
    have hfg_iter : ∀ k x, f^[k] (g^[k] x) = x := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ihk =>
        intro x
        rw [Function.iterate_succ_apply' g, Function.iterate_succ_apply f, hfg, ihk]
    have hσ1_f_iter : ∀ k x, σ₁ (f^[k] x) = g^[k] (σ₁ x) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ihk =>
        intro x
        rw [Function.iterate_succ_apply' f, Function.iterate_succ_apply' g]
        have hstep : ∀ y, σ₁ (f y) = g (σ₁ y) := fun _ => rfl
        rw [hstep, ihk]
    let O_even : Finset ℕ := (Finset.range (S.card + 1)).image (fun k => f^[k] x₀)
    let O_odd : Finset ℕ := O_even.image σ₁
    have hO_even_sub : O_even ⊆ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      exact hf_iter_mem k x₀ hx₀S
    have hnot_inj : ¬ Set.InjOn (fun k => f^[k] x₀) (Finset.range (S.card + 1) : Set ℕ) := by
      intro hinj
      have h1 : O_even.card = S.card + 1 := by
        dsimp only [O_even]
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have h2 : O_even.card ≤ S.card := Finset.card_le_card hO_even_sub
      omega
    have hex_pair : ∃ i < S.card + 1, ∃ j < S.card + 1, i < j ∧ f^[i] x₀ = f^[j] x₀ := by
      by_contra hno
      apply hnot_inj
      intro i hi j hj heq
      have hi' : i < S.card + 1 := Finset.mem_range.mp hi
      have hj' : j < S.card + 1 := Finset.mem_range.mp hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hno ⟨i, hi', j, hj', hlt, heq⟩
      · exact hno ⟨j, hj', i, hi', hgt, heq.symm⟩
    obtain ⟨i₀, hi₀, j₀, hj₀, hij₀, heq₀⟩ := hex_pair
    let p := j₀ - i₀
    have hp_pos : 0 < p := by omega
    have hp_le : p ≤ S.card := by omega
    have hf_per : f^[p] x₀ = x₀ := by
      have h1 : f^[i₀] (f^[p] x₀) = f^[i₀] x₀ := by
        rw [← Function.iterate_add_apply, show i₀ + p = j₀ by omega, heq₀.symm]
      have h2 := congrArg (g^[i₀]) h1
      simpa only [hgf_iter] using h2
    have hf_mod : ∀ k, f^[k] x₀ = f^[k % p] x₀ := by
      intro k
      have hdiv : ∀ q, f^[p * q] x₀ = x₀ := by
        intro q
        induction q with
        | zero => rfl
        | succ q ihq =>
          rw [show p * (q + 1) = p + p * q by ring, Function.iterate_add_apply, ihq, hf_per]
      have hkd : k = k % p + p * (k / p) := (Nat.mod_add_div k p).symm
      conv_lhs => rw [hkd, Function.iterate_add_apply, hdiv (k / p)]
    have hO_even_eq : ∀ y, y ∈ O_even ↔ ∃ k, f^[k] x₀ = y := by
      intro y
      constructor
      · intro hy
        rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
        exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        rw [hf_mod k]
        exact Finset.mem_image.mpr ⟨k % p, Finset.mem_range.mpr (lt_of_lt_of_le (Nat.mod_lt k hp_pos) (by omega)), rfl⟩
    have hf_O_even : ∀ y ∈ O_even, f y ∈ O_even := by
      intro y hy
      rcases (hO_even_eq y).mp hy with ⟨k, rfl⟩
      exact (hO_even_eq _).mpr ⟨k + 1, by rw [Function.iterate_succ_apply']⟩
    have hg_O_even : ∀ y ∈ O_even, g y ∈ O_even := by
      intro y hy
      rcases (hO_even_eq y).mp hy with ⟨k, rfl⟩
      rw [hf_mod k]
      cases hkm : k % p with
      | zero =>
        refine (hO_even_eq _).mpr ⟨p - 1, ?_⟩
        have hp1 : f (f^[p - 1] x₀) = x₀ := by
          rw [← Function.iterate_succ_apply' f, show (p - 1).succ = p by omega, hf_per]
        simpa [hgf] using congrArg g hp1
      | succ m =>
        refine (hO_even_eq _).mpr ⟨m, ?_⟩
        rw [Function.iterate_succ_apply', hgf]
    have hO_disj : Disjoint O_even O_odd := by
      rw [Finset.disjoint_left]
      intro y hyE hyO
      rcases (hO_even_eq y).mp hyE with ⟨a, ha⟩
      rcases Finset.mem_image.mp hyO with ⟨z, hzE, hz⟩
      rcases (hO_even_eq z).mp hzE with ⟨b, rfl⟩
      have h1 : f^[a] x₀ = g^[b] (σ₁ x₀) := by rw [ha, ← hz, hσ1_f_iter]
      have h2 : f^[a + b] x₀ = σ₁ x₀ := by
        have := congrArg (f^[b]) h1
        rw [← Function.iterate_add_apply, add_comm b a, hfg_iter] at this
        exact this
      let m := a + b
      have hm : f^[m] x₀ = σ₁ x₀ := h2
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [hr, Function.iterate_add_apply] at hm
        have h3 := congrArg (g^[r]) hm
        rw [hgf_iter, ← hσ1_f_iter] at h3
        exact h1_nofix (f^[r] x₀) (hf_iter_mem r x₀ hx₀S) h3.symm
      · rw [hr, show 2 * r + 1 = r + (r + 1) by omega, Function.iterate_add_apply] at hm
        have h3 := congrArg (g^[r]) hm
        rw [hgf_iter, ← hσ1_f_iter] at h3
        rw [Function.iterate_succ_apply'] at h3
        have hmem : σ₁ (f^[r] x₀) ∈ S := h1_mem _ (hf_iter_mem r x₀ hx₀S)
        exact h2_nofix (σ₁ (f^[r] x₀)) hmem h3
    have hσ1_even : ∀ y ∈ O_even, σ₁ y ∈ O_odd := fun y hy => Finset.mem_image_of_mem σ₁ hy
    have hσ1_odd : ∀ y ∈ O_odd, σ₁ y ∈ O_even := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      rwa [h1_inv z]
    have hσ2_odd : ∀ y ∈ O_odd, σ₂ y ∈ O_even := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      exact hf_O_even z hz
    have hσ2_even : ∀ y ∈ O_even, σ₂ y ∈ O_odd := by
      intro y hy
      have hgy : g y ∈ O_even := hg_O_even y hy
      have hEq : σ₂ y = σ₁ (g y) := by simp only [g, h1_inv]
      rw [hEq]
      exact hσ1_even (g y) hgy
    let U := O_even ∪ O_odd
    let S' := S \ U
    have hx₀U : x₀ ∈ U :=
      Finset.mem_union_left _ ((hO_even_eq x₀).mpr ⟨0, rfl⟩)
    have hcard' : S'.card < n := by
      rw [← hcard]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h.symm ▸ hx₀S)).2 hx₀U⟩)
    have hσ1_U : ∀ y ∈ U, σ₁ y ∈ U := by
      intro y hy
      rcases Finset.mem_union.mp hy with h | h
      · exact Finset.mem_union_right _ (hσ1_even y h)
      · exact Finset.mem_union_left _ (hσ1_odd y h)
    have hσ2_U : ∀ y ∈ U, σ₂ y ∈ U := by
      intro y hy
      rcases Finset.mem_union.mp hy with h | h
      · exact Finset.mem_union_right _ (hσ2_even y h)
      · exact Finset.mem_union_left _ (hσ2_odd y h)
    let σ₁' : ℕ → ℕ := fun x => if x ∈ S' then σ₁ x else x
    let σ₂' : ℕ → ℕ := fun x => if x ∈ S' then σ₂ x else x
    have hσ1_S' : ∀ x ∈ S', σ₁ x ∈ S' := by
      intro x hx
      have ⟨hxS, hxU⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨h1_mem x hxS, fun h => hxU ?_⟩
      simpa only [h1_inv x] using hσ1_U (σ₁ x) h
    have hσ2_S' : ∀ x ∈ S', σ₂ x ∈ S' := by
      intro x hx
      have ⟨hxS, hxU⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨h2_mem x hxS, fun h => hxU ?_⟩
      simpa only [h2_inv x] using hσ2_U (σ₂ x) h
    have h1'_inv : ∀ x, σ₁' (σ₁' x) = x := by
      intro x
      by_cases hx : x ∈ S'
      · have h2 := hσ1_S' x hx; simp only [σ₁', hx, h2, ↓reduceIte, h1_inv x]
      · simp only [σ₁', hx, ↓reduceIte]
    have h2'_inv : ∀ x, σ₂' (σ₂' x) = x := by
      intro x
      by_cases hx : x ∈ S'
      · have h2 := hσ2_S' x hx; simp only [σ₂', hx, h2, ↓reduceIte, h2_inv x]
      · simp only [σ₂', hx, ↓reduceIte]
    obtain ⟨c', hc'_val, hc'_1, hc'_2⟩ :=
      ih S'.card hcard' S' σ₁' σ₂' rfl h1'_inv (fun x hx => by simp [σ₁', hx])
        h2'_inv (fun x hx => by simp [σ₂', hx])
    let c : ℕ → ℤ := fun x => if x ∈ O_even then 1 else if x ∈ O_odd then -1 else c' x
    have hnot_even_of_odd : ∀ y ∈ O_odd, y ∉ O_even :=
      fun y hyO hyE => Finset.disjoint_left.mp hO_disj hyE hyO
    refine ⟨c, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxE : x ∈ O_even
      · simp [c, hxE]
      · by_cases hxO : x ∈ O_odd
        · simp [c, hxE, hxO]
        · have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hx, fun h => (Finset.mem_union.mp h).elim hxE hxO⟩
          simpa [c, hxE, hxO] using hc'_val x hxS'
    · intro x hx hne
      by_cases hxE : x ∈ O_even
      · have h1 := hσ1_even x hxE
        have h2 := hnot_even_of_odd (σ₁ x) h1
        simp [c, hxE, h1, h2]
      · by_cases hxO : x ∈ O_odd
        · have h1 := hσ1_odd x hxO
          simp [c, hxE, hxO, h1]
        · have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hx, fun h => (Finset.mem_union.mp h).elim hxE hxO⟩
          have hyS' : σ₁ x ∈ S' := hσ1_S' x hxS'
          have hyU : σ₁ x ∉ U := (Finset.mem_sdiff.mp hyS').2
          have hyE : σ₁ x ∉ O_even := fun h => hyU (Finset.mem_union_left _ h)
          have hyO : σ₁ x ∉ O_odd := fun h => hyU (Finset.mem_union_right _ h)
          have hσ1'_eq : σ₁' x = σ₁ x := by simp [σ₁', hxS']
          simp only [c, hxE, ↓reduceIte, hxO, ↓reduceIte, hyE, ↓reduceIte, hyO, ↓reduceIte]
          rw [← hσ1'_eq]
          exact hc'_1 x hxS' (hσ1'_eq.symm ▸ hne)
    · intro x hx hne
      by_cases hxE : x ∈ O_even
      · have h1 := hσ2_even x hxE
        have h2 := hnot_even_of_odd (σ₂ x) h1
        simp [c, hxE, h1, h2]
      · by_cases hxO : x ∈ O_odd
        · have h1 := hσ2_odd x hxO
          simp [c, hxE, hxO, h1]
        · have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hx, fun h => (Finset.mem_union.mp h).elim hxE hxO⟩
          have hyS' : σ₂ x ∈ S' := hσ2_S' x hxS'
          have hyU : σ₂ x ∉ U := (Finset.mem_sdiff.mp hyS').2
          have hyE : σ₂ x ∉ O_even := fun h => hyU (Finset.mem_union_left _ h)
          have hyO : σ₂ x ∉ O_odd := fun h => hyU (Finset.mem_union_right _ h)
          have hσ2'_eq : σ₂' x = σ₂ x := by simp [σ₂', hxS']
          simp only [c, hxE, ↓reduceIte, hxO, ↓reduceIte, hyE, ↓reduceIte, hyO, ↓reduceIte]
          rw [← hσ2'_eq]
          exact hc'_2 x hxS' (hσ2'_eq.symm ▸ hne)

private lemma involution_sum_abs_le_one (A : Finset ℕ) (σ : ℕ → ℕ) (c : ℕ → ℤ)
    (hinv : ∀ x, σ (σ x) = x)
    (hc_val : ∀ x ∈ A, |c x| = 1)
    (hc_neg : ∀ x ∈ A, σ x ≠ x → c (σ x) = -c x)
    (hbad : (A.filter (fun x => σ x ∉ A ∨ σ x = x)).card ≤ 1) :
    |∑ x ∈ A, c x| ≤ 1 := by
  classical
  let Bad := A.filter (fun x => σ x ∉ A ∨ σ x = x)
  let Good := A.filter (fun x => ¬(σ x ∉ A ∨ σ x = x))
  have hsplit : ∑ x ∈ A, c x = ∑ x ∈ Bad, c x + ∑ x ∈ Good, c x :=
    (Finset.sum_filter_add_sum_filter_not A (fun x => σ x ∉ A ∨ σ x = x) c).symm
  have hGood_sum : ∑ x ∈ Good, c x = 0 := by
    have hbij : ∑ x ∈ Good, c (σ x) = ∑ x ∈ Good, c x := by
      refine Finset.sum_bij (fun x _ => σ x) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxA, hnot⟩ := Finset.mem_filter.mp hx
        have hσxA : σ x ∈ A := by_contra fun h => hnot (Or.inl h)
        have hσxne : σ x ≠ x := fun h => hnot (Or.inr h)
        refine Finset.mem_filter.mpr ⟨hσxA, ?_⟩
        rintro (h1 | h2)
        · rw [hinv x] at h1; exact h1 hxA
        · rw [hinv x] at h2; exact hσxne h2.symm
      · intro x₁ _ x₂ _ h
        have := congrArg σ h
        simpa only [hinv] using this
      · intro y hy
        obtain ⟨hyA, hnot⟩ := Finset.mem_filter.mp hy
        have hσyA : σ y ∈ A := by_contra fun h => hnot (Or.inl h)
        have hσyne : σ y ≠ y := fun h => hnot (Or.inr h)
        refine ⟨σ y, Finset.mem_filter.mpr ⟨hσyA, ?_⟩, hinv y⟩
        rintro (h1 | h2)
        · rw [hinv y] at h1; exact h1 hyA
        · rw [hinv y] at h2; exact hσyne h2.symm
      · intro x _; rfl
    have hneg : ∑ x ∈ Good, c (σ x) = -(∑ x ∈ Good, c x) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hxA, hnot⟩ := Finset.mem_filter.mp hx
      exact hc_neg x hxA (fun h => hnot (Or.inr h))
    linarith
  rw [hsplit, hGood_sum, add_zero]
  calc |∑ x ∈ Bad, c x|
      ≤ ∑ x ∈ Bad, |c x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _x ∈ Bad, (1 : ℤ) :=
        Finset.sum_congr rfl (fun x hx => hc_val x (Finset.mem_filter.mp hx).1)
    _ = (Bad.card : ℤ) := by simp
    _ ≤ 1 := by exact_mod_cast hbad

theorem Conjectures.Goldbach.Hpu18aNestedSign : (by
  classical
  exact
    ∀ (E : Finset ℕ) (L R : Finset (Finset ℕ)),
      (∀ G ∈ ({L, R} : Finset (Finset (Finset ℕ))), (∀ A ∈ G, A ⊆ E) ∧
        ∀ A ∈ G, ∀ B ∈ G, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) →
      let F := L ∪ R
      ∀ S ⊆ E, ∃ c : ℕ → ℤ, (∀ i ∈ S, |c i| = 1) ∧
        ∀ A ∈ F, |∑ i ∈ A ∩ S, c i| ≤ 1) := by
  classical
  intro E L R hLR F S hSE
  have hL : (∀ A ∈ L, A ⊆ E) ∧ ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A :=
    hLR L (by simp)
  have hR : (∀ A ∈ R, A ⊆ E) ∧ ∀ A ∈ R, ∀ B ∈ R, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A :=
    hLR R (by simp)
  let L' := L.image (· ∩ S)
  let R' := R.image (· ∩ S)
  have hlam_restrict : ∀ G : Finset (Finset ℕ),
      (∀ A ∈ G, ∀ B ∈ G, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) →
      (∀ A ∈ G.image (· ∩ S), A ⊆ S) ∧
      (∀ A ∈ G.image (· ∩ S), ∀ B ∈ G.image (· ∩ S), Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) := by
    intro G hG
    refine ⟨?_, ?_⟩
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨A₀, _, rfl⟩
      exact Finset.inter_subset_right
    · intro A hA B hB
      rcases Finset.mem_image.mp hA with ⟨A₀, hA₀, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
      rcases hG A₀ hA₀ B₀ hB₀ with hd | hsub | hsub
      · left
        exact hd.mono Finset.inter_subset_left Finset.inter_subset_left
      · right; left
        exact Finset.inter_subset_inter_right hsub
      · right; right
        exact Finset.inter_subset_inter_right hsub
  obtain ⟨hL'_sub, hL'_lam⟩ := hlam_restrict L hL.2
  obtain ⟨hR'_sub, hR'_lam⟩ := hlam_restrict R hR.2
  obtain ⟨σ₁, h1_inv, h1_out, _, h1_G⟩ := laminar_involution S L' hL'_sub hL'_lam
  obtain ⟨σ₂, h2_inv, h2_out, _, h2_G⟩ := laminar_involution S R' hR'_sub hR'_lam
  obtain ⟨c, hc_val, hc_1, hc_2⟩ :=
    two_involution_coloring S σ₁ σ₂ h1_inv h1_out h2_inv h2_out
  have hc_abs : ∀ i ∈ S, |c i| = 1 := by
    intro i hi
    rcases hc_val i hi with h | h <;> simp [h]
  refine ⟨c, hc_abs, ?_⟩
  intro A hAF
  rcases Finset.mem_union.mp hAF with hAL | hAR
  · exact involution_sum_abs_le_one (A ∩ S) σ₁ c h1_inv
      (fun x hx => hc_abs x (Finset.mem_inter.mp hx).2)
      (fun x hx hne => hc_1 x (Finset.mem_inter.mp hx).2 hne)
      (h1_G (A ∩ S) (Finset.mem_image_of_mem _ hAL))
  · exact involution_sum_abs_le_one (A ∩ S) σ₂ c h2_inv
      (fun x hx => hc_abs x (Finset.mem_inter.mp hx).2)
      (fun x hx hne => hc_2 x (Finset.mem_inter.mp hx).2 hne)
      (h2_G (A ∩ S) (Finset.mem_image_of_mem _ hAR))
