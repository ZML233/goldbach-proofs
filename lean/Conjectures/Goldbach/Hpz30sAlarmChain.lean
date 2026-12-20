import Mathlib

theorem Conjectures.Goldbach.Hpz30sAlarmChain : (by
  classical
  exact
    ∀ (U J : Finset ℕ) (B : ℕ → Finset ℕ) (f d : ℕ → ℕ),
      (∀ i ∈ J, B i ⊆ U) → Set.InjOn f (↑J : Set ℕ) →
      (∀ i ∈ J, d i ≤ (B i ∩ (J.filter (fun j => f j < f i)).biUnion B).card) →
      U.card + (∑ i ∈ J, d i) ≤ (U \ J.biUnion B).card + ∑ i ∈ J, (B i).card
) := by
  classical
  intro U J B f d hBU hinj hd
  let P : ℕ → Finset ℕ := fun i => (J.filter (fun j => f j < f i)).biUnion B
  let D : Finset ℕ := J.biUnion B
  change U.card + (∑ i ∈ J, d i) ≤ (U \ D).card + ∑ i ∈ J, (B i).card
  have hDU : D ⊆ U := by
    intro x hx
    dsimp only [D] at hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    exact hBU i hi hxi
  have hdisj : (↑J : Set ℕ).PairwiseDisjoint (fun i => B i \ P i) := by
    rw [Finset.pairwiseDisjoint_iff]
    intro i hi j hj hne
    obtain ⟨x, hx⟩ := hne
    rw [Finset.mem_inter] at hx
    obtain ⟨hxi, hxj⟩ := hx
    rw [Finset.mem_sdiff] at hxi hxj
    by_contra hij
    have hfine : f i ≠ f j := fun h => hij (hinj hi hj h)
    rcases lt_or_gt_of_ne hfine with hlt | hgt
    · apply hxj.2
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩, hxi.1⟩
    · apply hxi.2
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hgt⟩, hxj.1⟩
  have hunion : J.biUnion (fun i => B i \ P i) = D := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨i, hi, hxi⟩ := hx
      rw [Finset.mem_sdiff] at hxi
      dsimp only [D]
      rw [Finset.mem_biUnion]
      exact ⟨i, hi, hxi.1⟩
    · intro hx
      dsimp only [D] at hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨i, hi, hxi⟩ := hx
      let K : Finset ℕ := J.filter (fun j => x ∈ B j)
      have hKne : K.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
      obtain ⟨j0, hj0K, hmin⟩ := Finset.exists_min_image K f hKne
      rw [Finset.mem_filter] at hj0K
      obtain ⟨hj0J, hxj0⟩ := hj0K
      have hxj0P : x ∉ P j0 := by
        intro hxP
        dsimp only [P] at hxP
        rw [Finset.mem_biUnion] at hxP
        obtain ⟨k, hkf, hxk⟩ := hxP
        rw [Finset.mem_filter] at hkf
        obtain ⟨hkJ, hklt⟩ := hkf
        have hkK : k ∈ K := Finset.mem_filter.mpr ⟨hkJ, hxk⟩
        have hle : f j0 ≤ f k := hmin k hkK
        omega
      rw [Finset.mem_biUnion]
      exact ⟨j0, hj0J, Finset.mem_sdiff.mpr ⟨hxj0, hxj0P⟩⟩
  have hDcard : D.card = ∑ i ∈ J, (B i \ P i).card := by
    rw [← hunion]
    exact Finset.card_biUnion hdisj
  have hH : ∀ i ∈ J, d i + (B i \ P i).card ≤ (B i).card := by
    intro i hi
    have h1 : d i ≤ (B i ∩ P i).card := hd i hi
    have h2 := Finset.card_inter_add_card_sdiff (B i) (P i)
    omega
  have hsum : ∑ i ∈ J, d i + ∑ i ∈ J, (B i \ P i).card ≤ ∑ i ∈ J, (B i).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hH
  have hUcard : U.card = (U \ D).card + D.card := by
    have h := Finset.card_sdiff_add_card_eq_card hDU
    omega
  rw [hUcard, hDcard]
  omega
