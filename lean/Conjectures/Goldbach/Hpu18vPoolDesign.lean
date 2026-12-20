import Mathlib

theorem Conjectures.Goldbach.Hpu18vPoolDesign : (by
  classical
  exact
    ∀ (X : Finset ℕ) (r s k m : ℕ),
      0 < r → 0 < s → r ≤ k → k + s ≤ X.card →
      let n := X.card
      let N := Nat.choose n k
      let D := Nat.choose (n - r - s) (k - r)
      let P := Nat.choose n r * Nat.choose (n - r) s
      P * (N - D)^m < N^m →
      ∃ Q : Fin m → Finset ℕ, (∀ i, Q i ∈ X.powersetCard k) ∧
        ∀ A ⊆ X, ∀ B ⊆ X, A.card ≤ r → B.card ≤ s → Disjoint A B →
          ∃ i, A ⊆ Q i ∧ Disjoint B (Q i)) := by
  classical
  intro X r s k m _hr _hs hrk hks n N D P hlt
  have hcard_sdiff : ∀ {α : Type} [DecidableEq α] {a b : Finset α},
      b ⊆ a → (a \ b).card = a.card - b.card := by
    intro α _ a b h
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]
  suffices h_exact :
      ∃ Q : Fin m → Finset ℕ, (∀ i, Q i ∈ X.powersetCard k) ∧
        ∀ A ⊆ X, ∀ B ⊆ X, A.card = r → B.card = s → Disjoint A B →
          ∃ i, A ⊆ Q i ∧ Disjoint B (Q i) by
    rcases h_exact with ⟨Q, hQ, hcov⟩
    refine ⟨Q, hQ, ?_⟩
    intro A hAX B hBX hAr hBs hAB
    have hABX : A ∪ B ⊆ X := Finset.union_subset hAX hBX
    have hle1 : r - A.card ≤ (X \ (A ∪ B)).card := by
      rw [hcard_sdiff hABX, Finset.card_union_of_disjoint hAB]
      omega
    obtain ⟨A₁, hA₁sub, hA₁card⟩ := Finset.exists_subset_card_eq hle1
    let A' : Finset ℕ := A ∪ A₁
    have hAA' : A ⊆ A' := Finset.subset_union_left
    have hA'X : A' ⊆ X := Finset.union_subset hAX (hA₁sub.trans Finset.sdiff_subset)
    have hAA₁ : Disjoint A A₁ :=
      Finset.disjoint_left.mpr fun x hxA hxA₁ =>
        (Finset.mem_sdiff.mp (hA₁sub hxA₁)).2 (Finset.mem_union_left B hxA)
    have hA'card : A'.card = r := by
      rw [Finset.card_union_of_disjoint hAA₁, hA₁card]
      omega
    have hA'B : Disjoint A' B :=
      Finset.disjoint_union_left.mpr
        ⟨hAB, Finset.disjoint_left.mpr fun x hxA₁ hxB =>
          (Finset.mem_sdiff.mp (hA₁sub hxA₁)).2 (Finset.mem_union_right A hxB)⟩
    have hA'BX : A' ∪ B ⊆ X := Finset.union_subset hA'X hBX
    have hle2 : s - B.card ≤ (X \ (A' ∪ B)).card := by
      rw [hcard_sdiff hA'BX, Finset.card_union_of_disjoint hA'B, hA'card]
      omega
    obtain ⟨B₁, hB₁sub, hB₁card⟩ := Finset.exists_subset_card_eq hle2
    let B' : Finset ℕ := B ∪ B₁
    have hBB' : B ⊆ B' := Finset.subset_union_left
    have hB'X : B' ⊆ X := Finset.union_subset hBX (hB₁sub.trans Finset.sdiff_subset)
    have hBB₁ : Disjoint B B₁ :=
      Finset.disjoint_left.mpr fun x hxB hxB₁ =>
        (Finset.mem_sdiff.mp (hB₁sub hxB₁)).2 (Finset.mem_union_right A' hxB)
    have hB'card : B'.card = s := by
      rw [Finset.card_union_of_disjoint hBB₁, hB₁card]
      omega
    have hA'B' : Disjoint A' B' :=
      Finset.disjoint_union_right.mpr
        ⟨hA'B, Finset.disjoint_left.mpr fun x hxA' hxB₁ =>
          (Finset.mem_sdiff.mp (hB₁sub hxB₁)).2 (Finset.mem_union_left B hxA')⟩
    obtain ⟨i, hA'Q, hB'Q⟩ := hcov A' hA'X B' hB'X hA'card hB'card hA'B'
    exact ⟨i, hAA'.trans hA'Q, hB'Q.mono_left hBB'⟩
  let Ω : Finset (Finset ℕ) := X.powersetCard k
  have hΩcard : Ω.card = N := Finset.card_powersetCard k X
  let F := Fin m → ↥Ω
  have hFcard : Fintype.card F = N ^ m := by
    dsimp only [F]
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hΩcard]
  let Pairs : Finset (Finset ℕ × Finset ℕ) :=
    (X.powersetCard r).biUnion (fun A => ((X \ A).powersetCard s).image (fun B => (A, B)))
  have hPairs_disj :
      ((X.powersetCard r : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint
        (fun A => ((X \ A).powersetCard s).image (fun B => (A, B))) := by
    intro A₁ _ A₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨B₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨B₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm
  have hPairs_card : Pairs.card = P := by
    dsimp only [Pairs, P, n]
    rw [Finset.card_biUnion hPairs_disj]
    have hfiber : ∀ A ∈ X.powersetCard r,
        (((X \ A).powersetCard s).image (fun B => (A, B))).card = Nat.choose (X.card - r) s := by
      intro A hA
      rcases Finset.mem_powersetCard.mp hA with ⟨hAX, hAcard⟩
      rw [Finset.card_image_of_injective _ (fun B₁ B₂ h => (Prod.mk.inj h).2),
          Finset.card_powersetCard, hcard_sdiff hAX, hAcard]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  let GoodSet : Finset ℕ × Finset ℕ → Finset (Finset ℕ) :=
    fun p => Ω.filter (fun Q => p.1 ⊆ Q ∧ Disjoint p.2 Q)
  have hGood_card : ∀ p ∈ Pairs, (GoodSet p).card = D := by
    rintro ⟨A, B⟩ hp
    rcases Finset.mem_biUnion.mp hp with ⟨A', hA', hp'⟩
    rcases Finset.mem_image.mp hp' with ⟨B', hB', hEq⟩
    rcases Prod.mk.inj hEq.symm with ⟨rfl, rfl⟩
    rcases Finset.mem_powersetCard.mp hA' with ⟨hAX, hAcard⟩
    rcases Finset.mem_powersetCard.mp hB' with ⟨hBsub, hBcard⟩
    have hAB : Disjoint A B :=
      Finset.disjoint_left.mpr fun x hxA hxB =>
        (Finset.mem_sdiff.mp (hBsub hxB)).2 hxA
    have hGood_eq : GoodSet (A, B) = (((X \ A) \ B).powersetCard (k - r)).image (fun T => A ∪ T) := by
      ext Q
      simp only [GoodSet, Ω, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨⟨hQX, hQcard⟩, hAQ, hBQ⟩
        refine ⟨Q \ A, ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hAQ⟩
        · intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxQ, hxA⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hQX hxQ, hxA⟩,
            Finset.disjoint_right.mp hBQ hxQ⟩
        · rw [hcard_sdiff hAQ, hQcard, hAcard]
      · rintro ⟨T, ⟨hTsub, hTcard⟩, rfl⟩
        have hAT : Disjoint A T :=
          Finset.disjoint_left.mpr fun x hxA hxT =>
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hTsub hxT)).1).2 hxA
        have hBT : Disjoint B T :=
          Finset.disjoint_left.mpr fun x hxB hxT =>
            (Finset.mem_sdiff.mp (hTsub hxT)).2 hxB
        refine ⟨⟨Finset.union_subset hAX (hTsub.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)), ?_⟩,
          Finset.subset_union_left, Finset.disjoint_union_right.mpr ⟨hAB.symm, hBT⟩⟩
        rw [Finset.card_union_of_disjoint hAT, hAcard, hTcard]
        omega
    have hInj : Set.InjOn (fun T => A ∪ T) (((X \ A) \ B).powersetCard (k - r)) := by
      intro T₁ hT₁ T₂ hT₂ hEqT
      have hT₁sub : T₁ ⊆ (X \ A) \ B := (Finset.mem_powersetCard.mp hT₁).1
      have hT₂sub : T₂ ⊆ (X \ A) \ B := (Finset.mem_powersetCard.mp hT₂).1
      ext x
      have hx := Finset.ext_iff.mp hEqT x
      simp only [Finset.mem_union] at hx
      constructor
      · intro hx₁
        have hxA : x ∉ A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hT₁sub hx₁)).1).2
        exact (hx.mp (Or.inr hx₁)).resolve_left hxA
      · intro hx₂
        have hxA : x ∉ A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hT₂sub hx₂)).1).2
        exact (hx.mpr (Or.inr hx₂)).resolve_left hxA
    dsimp only [D, n]
    rw [hGood_eq, Finset.card_image_of_injOn hInj, Finset.card_powersetCard,
        hcard_sdiff hBsub, hcard_sdiff hAX, hAcard, hBcard]
  let Bad : Finset ℕ × Finset ℕ → Finset F :=
    fun p => Finset.univ.filter (fun Q => ∀ i : Fin m, (Q i).1 ∉ GoodSet p)
  have hBad_card : ∀ p ∈ Pairs, (Bad p).card = (N - D) ^ m := by
    intro p hp
    have hGood_sub : GoodSet p ⊆ Ω := Finset.filter_subset _ Ω
    have hΩsdiff : (Ω \ GoodSet p).card = N - D := by
      rw [hcard_sdiff hGood_sub, hΩcard, hGood_card p hp]
    let φ : (Fin m → ↥(Ω \ GoodSet p)) → F :=
      fun f i => ⟨(f i).1, (Finset.mem_sdiff.mp (f i).2).1⟩
    have hφ_inj : Function.Injective φ := by
      intro f₁ f₂ hEq
      funext i
      exact Subtype.ext (congrArg (fun g => (g i).1) hEq)
    have hBad_eq : Bad p = Finset.univ.image φ := by
      ext Q
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hQ
        refine ⟨fun i => ⟨(Q i).1, Finset.mem_sdiff.mpr ⟨(Q i).2, hQ i⟩⟩, ?_⟩
        funext i
        exact Subtype.ext rfl
      · rintro ⟨f, rfl⟩ i
        exact (Finset.mem_sdiff.mp (f i).2).2
    rw [hBad_eq, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ,
        Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hΩsdiff]
  have hle : (Pairs.biUnion Bad).card ≤ ∑ p ∈ Pairs, (Bad p).card := Finset.card_biUnion_le
  have hsum : ∑ p ∈ Pairs, (Bad p).card = P * (N - D) ^ m := by
    calc ∑ p ∈ Pairs, (Bad p).card
        = ∑ _p ∈ Pairs, (N - D) ^ m := Finset.sum_congr rfl (fun p hp => hBad_card p hp)
      _ = Pairs.card * (N - D) ^ m := by rw [Finset.sum_const, smul_eq_mul]
      _ = P * (N - D) ^ m := by rw [hPairs_card]
  have hlt_univ : (Pairs.biUnion Bad).card < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ, hFcard]
    exact lt_of_le_of_lt (hle.trans_eq hsum) hlt
  have hex : ∃ Q : F, Q ∉ Pairs.biUnion Bad := by
    by_contra h
    have hall : ∀ Q : F, Q ∈ Pairs.biUnion Bad := fun Q =>
      by_contra fun hQ => h ⟨Q, hQ⟩
    have huniv : Pairs.biUnion Bad = Finset.univ := by
      ext Q
      simp [hall Q]
    rw [huniv] at hlt_univ
    exact lt_irrefl _ hlt_univ
  rcases hex with ⟨Q, hQ_good⟩
  refine ⟨fun i => (Q i).1, fun i => (Q i).2, ?_⟩
  intro A hAX B hBX hAcard hBcard hAB
  have hBsub : B ⊆ X \ A := by
    intro x hxB
    exact Finset.mem_sdiff.mpr ⟨hBX hxB, Finset.disjoint_right.mp hAB hxB⟩
  have hp_mem : (A, B) ∈ Pairs :=
    Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨hAX, hAcard⟩,
      Finset.mem_image.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩, rfl⟩⟩
  have hQ_not_bad : Q ∉ Bad (A, B) := fun hbad =>
    hQ_good (Finset.mem_biUnion.mpr ⟨(A, B), hp_mem, hbad⟩)
  by_contra hno
  apply hQ_not_bad
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ Q, fun i hmem => ?_⟩
  exact hno ⟨i, (Finset.mem_filter.mp hmem).2⟩
