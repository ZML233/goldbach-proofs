import Mathlib

private lemma fiber_peeling_aux (I : Finset ℕ) (f : ℕ → ℕ → ℕ) (G : ℕ → Finset ℕ → Prop) :
    ∀ n : ℕ, ∀ S : Finset ℕ, S.card ≤ n →
      let F := fun (U : Finset ℕ) i x => U.filter (fun y => f i y = f i x)
      ∃ (D : Finset ℕ) (A : ℕ → Finset ℕ), D ⊆ S ∧
        I.biUnion A = S \ D ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i ∈ I, ∀ x ∈ D, G i (F D i x)) ∧
        ∀ i ∈ I, ∀ x ∈ A i, ¬ G i (F (A i) i x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS
    dsimp only
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hS0
    refine ⟨∅, fun _ => ∅, Finset.Subset.rfl, by ext x; simp, by simp, by simp, by simp⟩
  | succ n ih =>
    intro S hS
    dsimp only
    let F : Finset ℕ → ℕ → ℕ → Finset ℕ := fun U i x => U.filter (fun y => f i y = f i x)
    by_cases hgood : ∀ i ∈ I, ∀ x ∈ S, G i (F S i x)
    · refine ⟨S, fun _ => ∅, Finset.Subset.rfl, by ext x; simp, by simp, hgood, by simp⟩
    · push Not at hgood
      rcases hgood with ⟨i₀, hi₀I, x₀, hx₀S, hbad⟩
      let B : Finset ℕ := F S i₀ x₀
      have hx₀B : x₀ ∈ B := Finset.mem_filter.mpr ⟨hx₀S, rfl⟩
      have hBS : B ⊆ S := Finset.filter_subset _ _
      let S' : Finset ℕ := S \ B
      have hS'lt : S'.card < S.card := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        exact ⟨x₀, hx₀S, fun h => (Finset.mem_sdiff.mp h).2 hx₀B⟩
      have hS'le : S'.card ≤ n := by omega
      obtain ⟨D, A', hDS', hbiU', hdisj', hDgood, hAbad'⟩ := ih S' hS'le
      let A : ℕ → Finset ℕ := fun i => if i = i₀ then A' i₀ ∪ B else A' i
      have hA'sub : ∀ i ∈ I, A' i ⊆ S' := by
        intro i hi x hx
        have hxU : x ∈ I.biUnion A' := Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
        rw [hbiU'] at hxU
        exact (Finset.mem_sdiff.mp hxU).1
      have hBdisjD : Disjoint B D := by
        rw [Finset.disjoint_left]
        intro y hyB hyD
        exact (Finset.mem_sdiff.mp (hDS' hyD)).2 hyB
      have hBdisjA' : ∀ i ∈ I, Disjoint B (A' i) := by
        intro i hi
        rw [Finset.disjoint_left]
        intro y hyB hyA'
        exact (Finset.mem_sdiff.mp (hA'sub i hi hyA')).2 hyB
      refine ⟨D, A, hDS'.trans Finset.sdiff_subset, ?_, ?_, hDgood, ?_⟩
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_sdiff]
        constructor
        · rintro ⟨i, hiI, hxA⟩
          by_cases heq : i = i₀
          · subst heq
            simp only [A, ite_true, Finset.mem_union] at hxA
            rcases hxA with hxA' | hxB
            · have hxU : x ∈ I.biUnion A' := Finset.mem_biUnion.mpr ⟨i, hiI, hxA'⟩
              rw [hbiU', Finset.mem_sdiff] at hxU
              exact ⟨(Finset.mem_sdiff.mp hxU.1).1, hxU.2⟩
            · exact ⟨hBS hxB, fun hxD => Finset.disjoint_left.mp hBdisjD hxB hxD⟩
          · simp only [A, heq, ite_false] at hxA
            have hxU : x ∈ I.biUnion A' := Finset.mem_biUnion.mpr ⟨i, hiI, hxA⟩
            rw [hbiU', Finset.mem_sdiff] at hxU
            exact ⟨(Finset.mem_sdiff.mp hxU.1).1, hxU.2⟩
        · rintro ⟨hxS, hxD⟩
          by_cases hxB : x ∈ B
          · refine ⟨i₀, hi₀I, ?_⟩
            simp [A, hxB]
          · have hxS'D : x ∈ S' \ D :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, hxB⟩, hxD⟩
            rw [← hbiU', Finset.mem_biUnion] at hxS'D
            rcases hxS'D with ⟨i, hiI, hxA'⟩
            refine ⟨i, hiI, ?_⟩
            by_cases heq : i = i₀
            · subst heq
              simp [A, hxA']
            · simp [A, heq, hxA']
      · intro i hi j hj hne
        by_cases hi0 : i = i₀
        · subst hi0
          have hj0 : j ≠ i := hne.symm
          simp only [A, ite_true, hj0, ite_false, Finset.disjoint_union_left]
          exact ⟨hdisj' i hi j hj hne, hBdisjA' j hj⟩
        · by_cases hj0 : j = i₀
          · subst hj0
            simp only [A, hi0, ite_false, ite_true, Finset.disjoint_union_right]
            exact ⟨hdisj' i hi j hj hne, (hBdisjA' i hi).symm⟩
          · simp only [A, hi0, hj0, ite_false]
            exact hdisj' i hi j hj hne
      · intro i hi x hxA
        by_cases hi0 : i = i₀
        · subst hi0
          simp only [A, ite_true, Finset.mem_union] at hxA
          have hA'ne : ∀ y ∈ A' i, f i y ≠ f i x₀ := by
            intro y hyA' heqf
            have hyS' := hA'sub i hi hyA'
            have hyS : y ∈ S := (Finset.mem_sdiff.mp hyS').1
            have hynB : y ∉ B := (Finset.mem_sdiff.mp hyS').2
            exact hynB (Finset.mem_filter.mpr ⟨hyS, heqf⟩)
          rcases hxA with hxA' | hxB
          · have hF_eq : F (A i) i x = F (A' i) i x := by
              ext y
              simp only [F, A, ite_true, Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨hyA' | hyB, hyf⟩
                · exact ⟨hyA', hyf⟩
                · have h1 : f i y = f i x₀ := (Finset.mem_filter.mp hyB).2
                  exact absurd (hyf.symm.trans h1) (hA'ne x hxA')
              · rintro ⟨hyA', hyf⟩
                exact ⟨Or.inl hyA', hyf⟩
            change ¬ G i (F (A i) i x)
            rw [hF_eq]
            exact hAbad' i hi x hxA'
          · have hfx : f i x = f i x₀ := (Finset.mem_filter.mp hxB).2
            have hF_eq : F (A i) i x = B := by
              ext y
              simp only [F, A, ite_true, Finset.mem_filter, Finset.mem_union, hfx]
              constructor
              · rintro ⟨hyA' | hyB, hyf⟩
                · exact absurd hyf (hA'ne y hyA')
                · exact hyB
              · intro hyB
                exact ⟨Or.inr hyB, (Finset.mem_filter.mp hyB).2⟩
            change ¬ G i (F (A i) i x)
            rw [hF_eq]
            exact hbad
        · simp only [A, hi0, ite_false] at hxA ⊢
          exact hAbad' i hi x hxA

theorem Conjectures.Goldbach.Hpz49vOwners : (by
  classical
  exact
    ∀ (S I : Finset ℕ) (f : ℕ → ℕ → ℕ) (G : ℕ → Finset ℕ → Prop),
      let F := fun (U : Finset ℕ) i x => U.filter (fun y => f i y = f i x)
      ∃ (D : Finset ℕ) (A : ℕ → Finset ℕ), D ⊆ S ∧
        I.biUnion A = S \ D ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i ∈ I, ∀ x ∈ D, G i (F D i x)) ∧
        ∀ i ∈ I, ∀ x ∈ A i, ¬ G i (F (A i) i x)) := by
  classical
  intro S I f G
  exact fiber_peeling_aux I f G S.card S le_rfl
