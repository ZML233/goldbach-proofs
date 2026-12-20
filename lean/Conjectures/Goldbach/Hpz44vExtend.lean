import Mathlib

theorem Conjectures.Goldbach.Hpz44vExtend : (by
  classical
  exact
    ∀ (I : Finset ℕ) (A : ℕ → Finset (Finset ℕ)) (k : ℕ → ℕ),
      let ok := fun (S : Finset ℕ) (f : ℕ → Finset ℕ) =>
        (∀ i ∈ S, f i ∈ A i) ∧ (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (f i) (f j))
      (∀ i ∈ I, 0 < k i) →
      (∀ S : Finset ℕ, S ⊆ I → S.Nonempty → ∃ i ∈ S, ∀ f, ok (S.erase i) f →
        k i ≤ ((A i).filter (fun e => Disjoint e ((S.erase i).biUnion f))).card) →
      ∃ F : Finset (ℕ → Finset ℕ), (∏ i ∈ I, k i) ≤ F.card ∧
        (∀ f ∈ F, ok I f) ∧
        (∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∃ i ∈ I, f i ≠ g i)) := by

  classical
  intro I A k ok _ h
  suffices aux : ∀ S : Finset ℕ, S ⊆ I →
      ∃ F : Finset (ℕ → Finset ℕ), (∏ j ∈ S, k j) ≤ F.card ∧
        (∀ f ∈ F, ok S f) ∧
        (∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∃ j ∈ S, f j ≠ g j) from aux I (Finset.Subset.refl _)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    by_cases hn : S.Nonempty
    · obtain ⟨i, hi, he⟩ := h S hS hn
      obtain ⟨F, hc, hf, hsep⟩ := ih (S.erase i) (Finset.erase_ssubset hi)
        (Finset.Subset.trans (Finset.erase_subset _ _) hS)
      let D := fun f : ℕ → Finset ℕ => (A i).filter fun e => Disjoint e ((S.erase i).biUnion f)
      let T := F.sigma D
      let u := fun z : (Σ _ : ℕ → Finset ℕ, Finset ℕ) => Function.update z.1 i z.2
      have sep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ j ∈ S, u x j ≠ u y j := by
        rintro ⟨f,e⟩ hx ⟨g,d⟩ hy hne
        by_cases eq : f = g
        · subst g
          exact ⟨i, hi, by simpa [u] using (show e ≠ d from fun h' => hne (by rw [h']))⟩
        · obtain ⟨j,hj,hfg⟩ := hsep f (Finset.mem_sigma.mp hx).1 g (Finset.mem_sigma.mp hy).1 eq
          obtain ⟨hne',hjs⟩ := Finset.mem_erase.mp hj
          exact ⟨j,hjs,by simpa [u,hne'] using hfg⟩
      refine ⟨T.image u, ?_, ?_, ?_⟩
      · have inj : Set.InjOn u (T : Set (Σ _ : ℕ → Finset ℕ, Finset ℕ)) := by
          intro x hx y hy hxy
          by_contra hn'
          obtain ⟨j,_,hj⟩ := sep x hx y hy hn'
          exact hj (congrFun hxy j)
        rw [Finset.card_image_of_injOn inj, ← Finset.prod_erase_mul _ k hi]
        calc
          _ ≤ F.card * k i := Nat.mul_le_mul_right _ hc
          _ = ∑ _f ∈ F, k i := by simp
          _ ≤ ∑ f ∈ F, (D f).card := Finset.sum_le_sum fun f hff => he f (hf f hff)
          _ = T.card := by simp [T, Finset.card_sigma]
      · intro v hv
        obtain ⟨⟨f,e⟩,hz,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hff,hed⟩ := Finset.mem_sigma.mp hz
        obtain ⟨hea,hd⟩ := Finset.mem_filter.mp hed
        have hdj : ∀ j ∈ S.erase i, Disjoint e (f j) := by
          intro j hj
          exact hd.mono_right (Finset.subset_biUnion_of_mem f hj)
        obtain ⟨ha,hb⟩ := hf f hff
        constructor
        · intro j hj
          by_cases hji : j = i
          · simpa [u,hji] using hea
          · simpa [u,hji] using ha j (Finset.mem_erase.mpr ⟨hji,hj⟩)
        · intro j hj l hl hjl
          by_cases hji : j = i
          · subst j
            simpa [u,Ne.symm hjl] using hdj l (Finset.mem_erase.mpr ⟨Ne.symm hjl,hl⟩)
          have hj' := Finset.mem_erase.mpr ⟨hji,hj⟩
          by_cases hli : l = i
          · subst l
            simpa [u,hji] using (hdj j hj').symm
          · simpa [u,hji,hli] using hb j hj' l (Finset.mem_erase.mpr ⟨hli,hl⟩) hjl
      · intro f hff g hgg hne
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hff
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hgg
        exact sep x hx y hy (fun e => hne (congrArg u e))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨{fun _ => ∅}, by simp, by simp [ok], by simp⟩
