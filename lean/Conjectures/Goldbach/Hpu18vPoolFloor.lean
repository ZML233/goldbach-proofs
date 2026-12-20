import Mathlib

theorem Conjectures.Goldbach.Hpu18vPoolFloor : (by
  classical
  exact
    ∀ (X : Finset ℕ) (r s b m : ℕ) (Q : Fin m → Finset ℕ),
      0 < r → 0 < s → (∀ i, Q i ⊆ X) →
      let ok := fun F : Finset (Finset ℕ) => F.card ≤ s ∧
        (∀ e ∈ F, e ⊆ X ∧ e.Nonempty ∧ e.card ≤ r) ∧
        (∀ e ∈ F, ∀ f ∈ F, e ⊆ f → e = f)
      let hit := fun (F : Finset (Finset ℕ)) (i : Fin m) => ∃ e ∈ F, e ⊆ Q i
      (∀ F G, ok F → ok G → F ≠ G →
        2 * b < (Finset.univ.filter (fun i => ¬ (hit F i ↔ hit G i))).card) →
      (2 * b + 1) * Nat.choose X.card r * Nat.choose (X.card - r) (s - 1) ≤
        ∑ i, Nat.choose (Q i).card r * Nat.choose (X.card - (Q i).card) (s - 1)) := by
  classical
  intro X r s b m Q hr hs hQX ok hit hsep
  let Pairs : Finset (Finset ℕ × Finset ℕ) :=
    (X.powersetCard r).biUnion (fun e => ((X \ e).powersetCard (s - 1)).image (fun T => (e, T)))
  have hPairs_card : Pairs.card = Nat.choose X.card r * Nat.choose (X.card - r) (s - 1) := by
    have hdisj : Set.PairwiseDisjoint (X.powersetCard r : Set (Finset ℕ))
        (fun e => ((X \ e).powersetCard (s - 1)).image (fun T => (e, T))) := by
      intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨T₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨T₂, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ e ∈ X.powersetCard r,
        (((X \ e).powersetCard (s - 1)).image (fun T => (e, T))).card =
          Nat.choose (X.card - r) (s - 1) := by
      intro e he
      have he' := Finset.mem_powersetCard.mp he
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
        Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr he'.1, he'.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  have hpair_lb : ∀ p ∈ Pairs,
      2 * b + 1 ≤ (Finset.univ.filter (fun i : Fin m => p.1 ⊆ Q i ∧ p.2 ⊆ X \ Q i)).card := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨e, he, hp'⟩
    rcases Finset.mem_image.mp hp' with ⟨T, hT, rfl⟩
    have he' := Finset.mem_powersetCard.mp he
    have hT' := Finset.mem_powersetCard.mp hT
    have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
    let G : Finset (Finset ℕ) := T.image (fun x => ({x} : Finset ℕ))
    let F : Finset (Finset ℕ) := insert e G
    have hG_card : G.card = s - 1 := by
      rw [Finset.card_image_of_injective _ Finset.singleton_injective, hT'.2]
    have he_notG : e ∉ G := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hxT, hxe⟩
      have hxX : x ∈ X \ e := hT'.1 hxT
      have hxe' : x ∈ e := by rw [← hxe]; exact Finset.mem_singleton_self x
      exact (Finset.mem_sdiff.mp hxX).2 hxe'
    have hokG : ok G := by
      refine ⟨by omega, ?_, ?_⟩
      · intro f hf
        rcases Finset.mem_image.mp hf with ⟨x, hxT, rfl⟩
        have hxX : x ∈ X := (Finset.mem_sdiff.mp (hT'.1 hxT)).1
        exact ⟨Finset.singleton_subset_iff.mpr hxX, Finset.singleton_nonempty x, by simp; omega⟩
      · intro f₁ hf₁ f₂ hf₂ hsub
        rcases Finset.mem_image.mp hf₁ with ⟨x₁, _, rfl⟩
        rcases Finset.mem_image.mp hf₂ with ⟨x₂, _, rfl⟩
        have hx : x₁ = x₂ := Finset.mem_singleton.mp (hsub (Finset.mem_singleton_self x₁))
        rw [hx]
    have hokF : ok F := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem he_notG, hG_card]; omega
      · intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hfG
        · exact ⟨he'.1, he_ne, le_of_eq he'.2⟩
        · exact hokG.2.1 f hfG
      · intro f₁ hf₁ f₂ hf₂ hsub
        rcases Finset.mem_insert.mp hf₁ with rfl | hf₁G <;>
          rcases Finset.mem_insert.mp hf₂ with rfl | hf₂G
        · rfl
        · exfalso
          rcases Finset.mem_image.mp hf₂G with ⟨x, hxT, rfl⟩
          rcases he_ne with ⟨y, hye⟩
          have hyx : y = x := Finset.mem_singleton.mp (hsub hye)
          exact (Finset.mem_sdiff.mp (hT'.1 hxT)).2 (hyx ▸ hye)
        · exfalso
          rcases Finset.mem_image.mp hf₁G with ⟨x, hxT, rfl⟩
          exact (Finset.mem_sdiff.mp (hT'.1 hxT)).2 (hsub (Finset.mem_singleton_self x))
        · exact hokG.2.2 f₁ hf₁G f₂ hf₂G hsub
    have hFG_ne : F ≠ G := fun h => he_notG (h ▸ Finset.mem_insert_self e G)
    have hlt := hsep F G hokF hokG hFG_ne
    have hsub_filt :
        Finset.univ.filter (fun i : Fin m => ¬ (hit F i ↔ hit G i)) ⊆
        Finset.univ.filter (fun i : Fin m => e ⊆ Q i ∧ T ⊆ X \ Q i) := by
      intro i hi
      have hdiff : ¬ (hit F i ↔ hit G i) := (Finset.mem_filter.mp hi).2
      have hG_imp_F : hit G i → hit F i := by
        rintro ⟨f, hfG, hfQ⟩
        exact ⟨f, Finset.mem_insert_of_mem hfG, hfQ⟩
      have hnotG : ¬ hit G i := fun hG => hdiff ⟨fun _ => hG, hG_imp_F⟩
      have hF : hit F i := by
        by_contra hnotF
        exact hdiff ⟨fun h => absurd h hnotF, fun h => absurd h hnotG⟩
      rcases hF with ⟨f, hfF, hfQ⟩
      have hfe : f = e := by
        rcases Finset.mem_insert.mp hfF with rfl | hfG
        · rfl
        · exact absurd ⟨f, hfG, hfQ⟩ hnotG
      subst hfe
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfQ, ?_⟩
      intro x hxT
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hT'.1 hxT)).1, ?_⟩
      intro hxQ
      exact hnotG ⟨{x}, Finset.mem_image_of_mem _ hxT, Finset.singleton_subset_iff.mpr hxQ⟩
    have hle := Finset.card_le_card hsub_filt
    dsimp only
    omega
  have h1 : (2 * b + 1) * Nat.choose X.card r * Nat.choose (X.card - r) (s - 1) ≤
      ∑ p ∈ Pairs, (Finset.univ.filter (fun i : Fin m => p.1 ⊆ Q i ∧ p.2 ⊆ X \ Q i)).card := by
    calc (2 * b + 1) * Nat.choose X.card r * Nat.choose (X.card - r) (s - 1)
        = (2 * b + 1) * Pairs.card := by rw [hPairs_card, mul_assoc]
      _ = ∑ _p ∈ Pairs, (2 * b + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ Pairs, (Finset.univ.filter (fun i : Fin m => p.1 ⊆ Q i ∧ p.2 ⊆ X \ Q i)).card :=
          Finset.sum_le_sum hpair_lb
  have h2 :
      ∑ p ∈ Pairs, (Finset.univ.filter (fun i : Fin m => p.1 ⊆ Q i ∧ p.2 ⊆ X \ Q i)).card =
      ∑ i : Fin m, (Pairs.filter (fun p => p.1 ⊆ Q i ∧ p.2 ⊆ X \ Q i)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 :
      ∑ i : Fin m, (Pairs.filter (fun p => p.1 ⊆ Q i ∧ p.2 ⊆ X \ Q i)).card ≤
      ∑ i : Fin m, Nat.choose (Q i).card r * Nat.choose (X.card - (Q i).card) (s - 1) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hsub : Pairs.filter (fun p => p.1 ⊆ Q i ∧ p.2 ⊆ X \ Q i) ⊆
        (Q i).powersetCard r ×ˢ (X \ Q i).powersetCard (s - 1) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hp1, hp2⟩
      rcases Finset.mem_biUnion.mp hpP with ⟨e, he, hp'⟩
      rcases Finset.mem_image.mp hp' with ⟨T, hT, rfl⟩
      have he' := Finset.mem_powersetCard.mp he
      have hT' := Finset.mem_powersetCard.mp hT
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hp1, he'.2⟩, Finset.mem_powersetCard.mpr ⟨hp2, hT'.2⟩⟩
    calc (Pairs.filter (fun p => p.1 ⊆ Q i ∧ p.2 ⊆ X \ Q i)).card
        ≤ ((Q i).powersetCard r ×ˢ (X \ Q i).powersetCard (s - 1)).card := Finset.card_le_card hsub
      _ = Nat.choose (Q i).card r * Nat.choose (X.card - (Q i).card) (s - 1) := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
            Finset.card_sdiff, Finset.inter_eq_left.mpr (hQX i)]
  omega
