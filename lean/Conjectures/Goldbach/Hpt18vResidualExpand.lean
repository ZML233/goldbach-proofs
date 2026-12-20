import Mathlib

namespace Hpt18vResidualExpandAux

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (K : Finset α) :
    (∑ G ∈ K.powerset, (-1 : ℤ) ^ G.card) = if K = ∅ then 1 else 0 := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert e K' he _ =>
    have hne : insert e K' ≠ ∅ := Finset.insert_ne_empty e K'
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert]
    have hdisj : Disjoint K'.powerset (K'.powerset.image (insert e)) := by
      rw [Finset.disjoint_left]
      intro G hG1 hG2
      rcases Finset.mem_image.mp hG2 with ⟨H, _, rfl⟩
      exact he (Finset.mem_powerset.mp hG1 (Finset.mem_insert_self e H))
    have hinj : Set.InjOn (insert e) (K'.powerset : Set (Finset α)) := by
      intro G₁ hG₁ G₂ hG₂ h
      have he1 : e ∉ G₁ := fun h' => he (Finset.mem_powerset.mp hG₁ h')
      have he2 : e ∉ G₂ := fun h' => he (Finset.mem_powerset.mp hG₂ h')
      ext x
      have hx := Finset.ext_iff.mp h x
      simp only [Finset.mem_insert] at hx
      by_cases hxe : x = e
      · subst hxe
        simp [he1, he2]
      · simpa [hxe] using hx
    rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    have hneg : (∑ G ∈ K'.powerset, (-1 : ℤ) ^ (insert e G).card) =
        -(∑ G ∈ K'.powerset, (-1 : ℤ) ^ G.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun G hG => ?_
      have heG : e ∉ G := fun h' => he (Finset.mem_powerset.mp hG h')
      rw [Finset.card_insert_of_notMem heG, pow_succ]
      ring
    rw [hneg, add_neg_cancel]

private lemma card_powersetCard_superset {U B : Finset ℕ} {d : ℕ}
    (hBU : B ⊆ U) (hBd : B.card ≤ d) :
    ((U.powersetCard d).filter (fun A => B ⊆ A)).card =
      Nat.choose (U.card - B.card) (d - B.card) := by
  classical
  rw [← Finset.card_sdiff_of_subset hBU, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun A _ => A \ B) ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hA.1.1 hx.1, hx.2⟩
    · rw [Finset.card_sdiff_of_subset hA.2, hA.1.2]
  · intro A₁ hA₁ A₂ hA₂ heq
    simp only [Finset.mem_filter] at hA₁ hA₂
    rw [← Finset.union_sdiff_of_subset hA₁.2, ← Finset.union_sdiff_of_subset hA₂.2, heq]
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨B ∪ S, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      have hdisj : Disjoint B S := by
        rw [Finset.disjoint_right]
        intro x hxS
        exact (Finset.mem_sdiff.mp (hS.1 hxS)).2
      refine ⟨⟨Finset.union_subset hBU (fun x hx => (Finset.mem_sdiff.mp (hS.1 hx)).1), ?_⟩,
        Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hS.2]
      omega
    · have hdisj : Disjoint B S := by
        rw [Finset.disjoint_right]
        intro x hxS
        exact (Finset.mem_sdiff.mp (hS.1 hxS)).2
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxB | hxS, hnxB⟩
        · exact absurd hxB hnxB
        · exact hxS
      · intro hxS
        exact ⟨Or.inr hxS, fun hxB => Finset.disjoint_left.mp hdisj hxB hxS⟩

end Hpt18vResidualExpandAux

theorem Conjectures.Goldbach.Hpt18vResidualExpand : (by
  classical
  exact
    ∀ (X : Finset ℕ) (F : Finset (Finset ℕ)) (d q : ℕ),
      (∀ e ∈ F, e ⊆ X) → d ≤ q → q ≤ X.card →
      let c := fun A : Finset ℕ =>
        ∑ G ∈ F.powerset.filter (fun G => G.biUnion id = A), (-1 : ℤ)^G.card
      (∀ A ∈ X.powerset, d < A.card → A.card ≤ q → c A = 0) →
      ∃ w : Finset ℕ → ℚ, ∀ U ∈ X.powersetCard q,
        (∑ A ∈ U.powersetCard d, w A) = if (∀ e ∈ F, ¬ e ⊆ U) then 1 else 0) := by
  classical
  intro X F d q _ hdq _
  dsimp only
  intro hc0
  let c := fun A : Finset ℕ =>
    ∑ G ∈ F.powerset.filter (fun G => G.biUnion id = A), (-1 : ℤ) ^ G.card
  let w : Finset ℕ → ℚ := fun A =>
    ∑ B ∈ A.powerset, (c B : ℚ) / (Nat.choose (q - B.card) (d - B.card) : ℚ)
  refine ⟨w, ?_⟩
  intro U hU
  rw [Finset.mem_powersetCard] at hU
  rcases hU with ⟨hUX, hUq⟩
  have hsum_w :
      (∑ A ∈ U.powersetCard d, w A) = ∑ B ∈ U.powerset, (c B : ℚ) := by
    have hinner : ∀ A ∈ U.powersetCard d,
        w A = ∑ B ∈ U.powerset,
          if B ⊆ A then (c B : ℚ) / (Nat.choose (q - B.card) (d - B.card) : ℚ) else 0 := by
      intro A hA
      have hAU : A ⊆ U := (Finset.mem_powersetCard.mp hA).1
      dsimp [w]
      rw [← Finset.sum_filter]
      congr 1
      ext B
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hBA => ⟨hBA.trans hAU, hBA⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hBU : B ⊆ U := Finset.mem_powerset.mp hB
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hBd : B.card ≤ d
    · rw [Hpt18vResidualExpandAux.card_powersetCard_superset hBU hBd, hUq]
      have hch_pos : 0 < Nat.choose (q - B.card) (d - B.card) :=
        Nat.choose_pos (by omega)
      have hch_ne : (Nat.choose (q - B.card) (d - B.card) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt hch_pos)
      exact mul_div_cancel₀ _ hch_ne
    · have hBX : B ∈ X.powerset := Finset.mem_powerset.mpr (hBU.trans hUX)
      have hBq : B.card ≤ q := hUq ▸ Finset.card_le_card hBU
      have hcb0 : c B = 0 := hc0 B hBX (by omega) hBq
      simp [hcb0]
  rw [hsum_w]
  have hint_sum : (∑ B ∈ U.powerset, c B) = if (∀ e ∈ F, ¬ e ⊆ U) then 1 else 0 := by
    dsimp [c]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    have hG_inner : ∀ G ∈ F.powerset,
        (∑ B ∈ U.powerset, if G.biUnion id = B then (-1 : ℤ) ^ G.card else 0) =
          if G.biUnion id ⊆ U then (-1 : ℤ) ^ G.card else 0 := by
      intro G _
      simp only [Finset.sum_ite_eq, Finset.mem_powerset]
    rw [Finset.sum_congr rfl hG_inner, ← Finset.sum_filter]
    have hfilt_eq : F.powerset.filter (fun G => G.biUnion id ⊆ U) =
        (F.filter (fun e => e ⊆ U)).powerset := by
      ext G
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.biUnion_subset, id_eq]
      constructor
      · rintro ⟨hGF, hGU⟩ e heG
        exact Finset.mem_filter.mpr ⟨hGF heG, hGU e heG⟩
      · intro hG
        exact ⟨fun e heG => (Finset.mem_filter.mp (hG heG)).1,
               fun e heG => (Finset.mem_filter.mp (hG heG)).2⟩
    rw [hfilt_eq, Hpt18vResidualExpandAux.sum_powerset_neg_one_pow]
    have hempty_iff : F.filter (fun e => e ⊆ U) = ∅ ↔ ∀ e ∈ F, ¬ e ⊆ U :=
      Finset.filter_eq_empty_iff
    simp only [hempty_iff]
  have hcast : (∑ B ∈ U.powerset, (c B : ℚ)) = ((∑ B ∈ U.powerset, c B : ℤ) : ℚ) := by
    rw [Int.cast_sum]
  rw [hcast, hint_sum]
  split_ifs <;> simp
