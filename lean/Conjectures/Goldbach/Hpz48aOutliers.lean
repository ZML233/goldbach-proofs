import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz48aOutliers : (by
  classical
  exact
    ∀ (n k m : ℕ) (a b r s : Fin n → ℚ),
      (∀ i, 0 ≤ r i ∧ 0 ≤ s i) →
      ((∃ x : Fin n → ℚ,
        (Finset.univ.filter (fun i => r i < |x i - a i|)).card ≤ k ∧
        (Finset.univ.filter (fun i => s i < |x i - b i|)).card ≤ m) ↔
       (Finset.univ.filter (fun i => r i + s i < |a i - b i|)).card ≤ k + m)) := by
  classical
  intro n k m a b r s hrs
  set C := Finset.univ.filter (fun i : Fin n => r i + s i < |a i - b i|)
  constructor
  · rintro ⟨x, hA, hB⟩
    set A := Finset.univ.filter (fun i : Fin n => r i < |x i - a i|)
    set B := Finset.univ.filter (fun i : Fin n => s i < |x i - b i|)
    have hsub : C ⊆ A ∪ B := by
      intro i hiC
      rw [Finset.mem_union]
      by_contra hnot
      have hnotA : i ∉ A := fun h => hnot (Or.inl h)
      have hnotB : i ∉ B := fun h => hnot (Or.inr h)
      have h1 : |x i - a i| ≤ r i := by
        by_contra hgt
        exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hgt⟩)
      have h2 : |x i - b i| ≤ s i := by
        by_contra hgt
        exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hgt⟩)
      have h1b := abs_le.mp h1
      have h2b := abs_le.mp h2
      have hab : |a i - b i| ≤ r i + s i := abs_le.mpr ⟨by linarith, by linarith⟩
      have hlt : r i + s i < |a i - b i| := (Finset.mem_filter.mp hiC).2
      linarith
    have hle1 : C.card ≤ (A ∪ B).card := Finset.card_le_card hsub
    have hle2 : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
    omega
  · intro hC
    obtain ⟨C₁, hC₁sub, hC₁card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right k C.card)
    have hpart : (C \ C₁).card + C₁.card = C.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hC₁sub]
    let x : Fin n → ℚ := fun i =>
      if i ∈ C₁ then b i
      else if i ∈ C then a i
      else max (a i - r i) (b i - s i)
    refine ⟨x, ?_, ?_⟩
    · have hAsub : Finset.univ.filter (fun i : Fin n => r i < |x i - a i|) ⊆ C₁ := by
        intro i hi
        have hlt : r i < |x i - a i| := (Finset.mem_filter.mp hi).2
        by_contra hnot1
        by_cases hiC : i ∈ C
        · have hx : x i = a i := by simp only [x, hnot1, hiC, ↓reduceIte]
          rw [hx, sub_self, abs_zero] at hlt
          have := (hrs i).1
          linarith
        · have hx : x i = max (a i - r i) (b i - s i) := by simp only [x, hnot1, hiC, ↓reduceIte]
          have hab : |a i - b i| ≤ r i + s i := by
            by_contra hgt
            exact hiC (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hgt⟩)
          have hab_b := abs_le.mp hab
          have hri := (hrs i).1
          have hlo : a i - r i ≤ x i := hx ▸ le_max_left _ _
          have hhi : x i ≤ a i + r i := hx ▸ max_le (by linarith) (by linarith)
          have hle : |x i - a i| ≤ r i := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
      have hle := Finset.card_le_card hAsub
      omega
    · have hBsub : Finset.univ.filter (fun i : Fin n => s i < |x i - b i|) ⊆ C \ C₁ := by
        intro i hi
        have hlt : s i < |x i - b i| := (Finset.mem_filter.mp hi).2
        by_cases h1 : i ∈ C₁
        · exfalso
          have hx : x i = b i := by simp only [x, h1, ↓reduceIte]
          rw [hx, sub_self, abs_zero] at hlt
          have := (hrs i).2
          linarith
        · by_cases hiC : i ∈ C
          · exact Finset.mem_sdiff.mpr ⟨hiC, h1⟩
          · exfalso
            have hx : x i = max (a i - r i) (b i - s i) := by simp only [x, h1, hiC, ↓reduceIte]
            have hab : |a i - b i| ≤ r i + s i := by
              by_contra hgt
              exact hiC (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hgt⟩)
            have hab_b := abs_le.mp hab
            have hsi := (hrs i).2
            have hlo : b i - s i ≤ x i := hx ▸ le_max_right _ _
            have hhi : x i ≤ b i + s i := hx ▸ max_le (by linarith) (by linarith)
            have hle : |x i - b i| ≤ s i := abs_le.mpr ⟨by linarith, by linarith⟩
            linarith
      have hle := Finset.card_le_card hBsub
      omega
