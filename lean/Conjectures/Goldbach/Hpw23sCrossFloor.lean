import Mathlib

theorem Conjectures.Goldbach.Hpw23sCrossFloor : (by
  classical
  exact
    ∀ (I : Finset ℕ) (B : ℕ → Finset ℕ),
      let u := fun J : Finset ℕ => J.biUnion B
      let D := I.powerset.image u
      let priv := fun J : Finset ℕ => ∀ i ∈ J, ∃ y ∈ B i, y ∉ u (J.erase i)
      ∀ (U V J : Finset ℕ) (A : ℕ → Finset ℕ) (c : ℕ → ℕ),
      (∀ i ∈ I, A i ⊆ U ∧ B i ⊆ V) →
      J ⊆ I → priv J →
      (∀ K ⊆ J, ∃ x ∈ U, I.filter (fun i => x ∈ A i) = K) →
      (∀ x ∈ U, ∀ z ∈ U, c x = c z → ∀ y ∈ V,
        ((∀ i ∈ I, x ∈ A i → y ∉ B i) ↔ (∀ i ∈ I, z ∈ A i → y ∉ B i))) →
      2 ^ J.card ≤ (U.image c).card) := by
  classical
  intro I B
  change ∀ (U V J : Finset ℕ) (A : ℕ → Finset ℕ) (c : ℕ → ℕ),
    (∀ i ∈ I, A i ⊆ U ∧ B i ⊆ V) →
    J ⊆ I →
    (∀ i ∈ J, ∃ y ∈ B i, y ∉ (J.erase i).biUnion B) →
    (∀ K ⊆ J, ∃ x ∈ U, I.filter (fun i => x ∈ A i) = K) →
    (∀ x ∈ U, ∀ z ∈ U, c x = c z → ∀ y ∈ V,
      ((∀ i ∈ I, x ∈ A i → y ∉ B i) ↔ (∀ i ∈ I, z ∈ A i → y ∉ B i))) →
    2 ^ J.card ≤ (U.image c).card
  intro U V J A c hAB hJI hpriv hreal hcode
  let xK : Finset ℕ → ℕ := fun K =>
    if hK : K ⊆ J then Classical.choose (hreal K hK) else 0
  have hxK_val : ∀ K (hK : K ⊆ J),
      xK K = Classical.choose (hreal K hK) := by
    intro K hK
    dsimp only [xK]
    rw [dif_pos hK]
  have hxK_mem : ∀ K (hK : K ⊆ J), xK K ∈ U := by
    intro K hK
    rw [hxK_val K hK]
    exact (Classical.choose_spec (hreal K hK)).1
  have hxK_trigger : ∀ K (hK : K ⊆ J),
      I.filter (fun i => xK K ∈ A i) = K := by
    intro K hK
    apply Finset.ext
    intro i
    constructor
    · intro hi
      rw [Finset.mem_filter] at hi
      obtain ⟨hiI, hxiA⟩ := hi
      rw [hxK_val K hK] at hxiA
      have hmem : i ∈ I.filter (fun j => Classical.choose (hreal K hK) ∈ A j) :=
        Finset.mem_filter.mpr ⟨hiI, hxiA⟩
      have htrig := (Classical.choose_spec (hreal K hK)).2
      rwa [htrig] at hmem
    · intro hiK
      have htrig := (Classical.choose_spec (hreal K hK)).2
      have hmem : i ∈ I.filter (fun j => Classical.choose (hreal K hK) ∈ A j) := by
        rwa [htrig]
      rw [Finset.mem_filter] at hmem
      obtain ⟨hiI, hxiA⟩ := hmem
      rw [Finset.mem_filter]
      refine ⟨hiI, ?_⟩
      rw [hxK_val K hK]
      exact hxiA
  let f : Finset ℕ → ℕ := fun K => c (xK K)
  have hdist : ∀ (P Q : Finset ℕ) (hP : P ⊆ J) (hQ : Q ⊆ J) (i : ℕ),
      i ∈ P → i ∉ Q → f P ≠ f Q := by
    intro P Q hP hQ i hiP hiQ hfeq
    have hiJ : i ∈ J := hP hiP
    have hiI : i ∈ I := hJI hiJ
    obtain ⟨y, hyB, hyNot⟩ := hpriv i hiJ
    have hyV : y ∈ V := (hAB i hiI).2 hyB
    let x := xK P
    let z := xK Q
    have hxU : x ∈ U := hxK_mem P hP
    have hzU : z ∈ U := hxK_mem Q hQ
    have htP : I.filter (fun j => x ∈ A j) = P := hxK_trigger P hP
    have htQ : I.filter (fun j => z ∈ A j) = Q := hxK_trigger Q hQ
    have hcxz : c x = c z := by
      simpa only [f, x, z] using hfeq
    have hiff := hcode x hxU z hzU hcxz y hyV
    have hxAi : x ∈ A i := by
      have hmem : i ∈ I.filter (fun j => x ∈ A j) := by
        rw [htP]
        exact hiP
      exact (Finset.mem_filter.mp hmem).2
    have hLfalse : ¬ (∀ j ∈ I, x ∈ A j → y ∉ B j) := by
      intro h
      exact (h i hiI hxAi) hyB
    have hRtrue : ∀ j ∈ I, z ∈ A j → y ∉ B j := by
      intro j hjI hzAj
      have hjmem : j ∈ I.filter (fun j => z ∈ A j) := Finset.mem_filter.mpr ⟨hjI, hzAj⟩
      have hjQ : j ∈ Q := by
        rw [← htQ]
        exact hjmem
      have hjJ : j ∈ J := hQ hjQ
      have hjne : j ≠ i := by
        intro hji
        subst j
        exact hiQ hjQ
      intro hyBj
      apply hyNot
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_erase.mpr ⟨hjne, hjJ⟩, hyBj⟩
    exact hLfalse (hiff.mpr hRtrue)
  have hmaps : Set.MapsTo f (J.powerset : Set (Finset ℕ)) ((U.image c : Finset ℕ) : Set ℕ) := by
    intro K hK
    have hK' : K ∈ J.powerset := by simpa using hK
    have hKsub : K ⊆ J := Finset.mem_powerset.mp hK'
    dsimp only [f]
    have hmem : c (xK K) ∈ U.image c := by
      rw [Finset.mem_image]
      exact ⟨xK K, hxK_mem K hKsub, rfl⟩
    simpa using hmem
  have hinj : Set.InjOn f (J.powerset : Set (Finset ℕ)) := by
    intro K hK K' hK' hfeq
    have hKmem : K ∈ J.powerset := by simpa using hK
    have hK'mem : K' ∈ J.powerset := by simpa using hK'
    have hKsub : K ⊆ J := Finset.mem_powerset.mp hKmem
    have hK'sub : K' ⊆ J := Finset.mem_powerset.mp hK'mem
    by_contra hne
    have hex : (∃ i, i ∈ K ∧ i ∉ K') ∨ (∃ i, i ∈ K' ∧ i ∉ K) := by
      by_contra h
      apply hne
      ext i
      constructor
      · intro hiK
        by_contra hiK'
        exact h (Or.inl ⟨i, hiK, hiK'⟩)
      · intro hiK'
        by_contra hiK
        exact h (Or.inr ⟨i, hiK', hiK⟩)
    rcases hex with ⟨i, hiK, hiK'⟩ | ⟨i, hiK', hiK⟩
    · exact hdist K K' hKsub hK'sub i hiK hiK' hfeq
    · exact hdist K' K hK'sub hKsub i hiK' hiK hfeq.symm
  have hcard_le : J.powerset.card ≤ (U.image c).card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_powerset] at hcard_le
  exact hcard_le

