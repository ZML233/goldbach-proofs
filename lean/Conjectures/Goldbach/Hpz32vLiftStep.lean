import Mathlib

theorem Conjectures.Goldbach.Hpz32vLiftStep : (by
  classical
  exact
    ∀ (Q Z : Finset ℕ) (f : ℕ → ℕ) (r k : ℕ), r ∈ Z →
      let N := fun (V T : Finset ℕ) (n : ℕ) =>
        ((V.powersetCard n).filter (fun Y => Y.image f = T)).card
      let D := Q.filter (fun q => f q = r)
      N Q Z k = ∑ j ∈ Finset.Icc 1 k, D.card.choose j * N (Q \ D) (Z.erase r) (k-j)) := by
  classical
  intro Q Z f r k hrZ N D
  have hDQ : D ⊆ Q := Finset.filter_subset _ _
  let Rset := (Finset.Icc 1 k).sigma (fun j =>
    (D.powersetCard j) ×ˢ (((Q \ D).powersetCard (k - j)).filter (fun V => V.image f = Z.erase r)))
  have hrhs : ∑ j ∈ Finset.Icc 1 k, D.card.choose j * N (Q \ D) (Z.erase r) (k - j) = Rset.card := by
    dsimp only [Rset, N]
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.card_product, Finset.card_powersetCard]
  rw [hrhs]
  dsimp only [N]
  refine Finset.card_bij (fun Y _ => ⟨(Y ∩ D).card, (Y ∩ D, Y \ D)⟩) ?_ ?_ ?_
  · intro Y hY
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hY
    obtain ⟨⟨hYQ, hYk⟩, hYim⟩ := hY
    have hunion : (Y ∩ D) ∪ (Y \ D) = Y := by
      ext a
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨haY, _⟩ | ⟨haY, _⟩) <;> exact haY
      · intro haY
        by_cases haD : a ∈ D
        · exact Or.inl ⟨haY, haD⟩
        · exact Or.inr ⟨haY, haD⟩
    have hdisj : Disjoint (Y ∩ D) (Y \ D) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact (Finset.mem_sdiff.mp ha2).2 (Finset.mem_inter.mp ha1).2
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, hYk] at hadd
    have hpos : 1 ≤ (Y ∩ D).card := by
      rw [← hYim] at hrZ
      obtain ⟨q, hqY, hfq⟩ := Finset.mem_image.mp hrZ
      have hqD : q ∈ D := Finset.mem_filter.mpr ⟨hYQ hqY, hfq⟩
      exact Finset.card_pos.mpr ⟨q, Finset.mem_inter.mpr ⟨hqY, hqD⟩⟩
    have hsub_diff : Y \ D ⊆ Q \ D := by
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨hYQ (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩
    have him_diff : (Y \ D).image f = Z.erase r := by
      ext y
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨q, ⟨hqY, hqD⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro hfq
          exact hqD (Finset.mem_filter.mpr ⟨hYQ hqY, hfq⟩)
        · rw [← hYim]
          exact Finset.mem_image.mpr ⟨q, hqY, rfl⟩
      · rintro ⟨hne, hyZ⟩
        rw [← hYim] at hyZ
        obtain ⟨q, hqY, hfq⟩ := Finset.mem_image.mp hyZ
        refine ⟨q, ⟨hqY, ?_⟩, hfq⟩
        intro hqD
        exact hne (hfq.symm.trans (Finset.mem_filter.mp hqD).2)
    simp only [Rset, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_filter]
    exact ⟨⟨hpos, by omega⟩, ⟨Finset.inter_subset_right, trivial⟩, ⟨⟨hsub_diff, by omega⟩, him_diff⟩⟩
  · intro Y1 _ Y2 _ heq
    have hp : (Y1 ∩ D, Y1 \ D) = (Y2 ∩ D, Y2 \ D) := congrArg Sigma.snd heq
    have h1 : Y1 ∩ D = Y2 ∩ D := congrArg Prod.fst hp
    have h2 : Y1 \ D = Y2 \ D := congrArg Prod.snd hp
    ext a
    by_cases haD : a ∈ D
    · have := Finset.ext_iff.mp h1 a
      simpa only [Finset.mem_inter, haD, and_true] using this
    · have := Finset.ext_iff.mp h2 a
      simpa only [Finset.mem_sdiff, haD, not_false_eq_true, and_true] using this
  · rintro ⟨j, ⟨U, V⟩⟩ hs
    simp only [Rset, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_filter] at hs
    obtain ⟨⟨hj1, hjk⟩, ⟨hUD, hUj⟩, ⟨⟨hVQD, hVkj⟩, hVim⟩⟩ := hs
    have hdisj : Disjoint U V := by
      rw [Finset.disjoint_left]
      intro a haU haV
      exact (Finset.mem_sdiff.mp (hVQD haV)).2 (hUD haU)
    have hUV_Q : U ∪ V ⊆ Q := by
      intro a ha
      rcases Finset.mem_union.mp ha with haU | haV
      · exact hDQ (hUD haU)
      · exact (Finset.mem_sdiff.mp (hVQD haV)).1
    have hUV_card : (U ∪ V).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hUj, hVkj]
      omega
    have hUV_im : (U ∪ V).image f = Z := by
      ext y
      simp only [Finset.mem_image, Finset.mem_union]
      constructor
      · rintro ⟨x, hxU | hxV, rfl⟩
        · rw [(Finset.mem_filter.mp (hUD hxU)).2]
          exact hrZ
        · have hy : f x ∈ V.image f := Finset.mem_image.mpr ⟨x, hxV, rfl⟩
          rw [hVim] at hy
          exact (Finset.mem_erase.mp hy).2
      · intro hyZ
        by_cases hyr : y = r
        · obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
          refine ⟨u0, Or.inl hu0, ?_⟩
          rw [hyr]
          exact (Finset.mem_filter.mp (hUD hu0)).2
        · have hyV : y ∈ V.image f := by
            rw [hVim]
            exact Finset.mem_erase.mpr ⟨hyr, hyZ⟩
          obtain ⟨v, hvV, hfv⟩ := Finset.mem_image.mp hyV
          exact ⟨v, Or.inr hvV, hfv⟩
    have hUV_inter : (U ∪ V) ∩ D = U := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨haU | haV, haD⟩
        · exact haU
        · exact False.elim ((Finset.mem_sdiff.mp (hVQD haV)).2 haD)
      · intro haU
        exact ⟨Or.inl haU, hUD haU⟩
    have hUV_sdiff : (U ∪ V) \ D = V := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨haU | haV, haD⟩
        · exact False.elim (haD (hUD haU))
        · exact haV
      · intro haV
        exact ⟨Or.inr haV, (Finset.mem_sdiff.mp (hVQD haV)).2⟩
    refine ⟨U ∪ V, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hUV_Q, hUV_card⟩, hUV_im⟩, ?_⟩
    apply Sigma.ext
    · simp only [hUV_inter, hUj]
    · simp only [hUV_inter, hUV_sdiff, heq_eq_eq]
