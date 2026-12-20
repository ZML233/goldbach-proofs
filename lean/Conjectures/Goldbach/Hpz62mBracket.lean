import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz62mBracket : ((by
  classical
  exact
    ∀ (m n : ℕ) (x p : Fin m → ℚ) (y : Fin n → ℚ) (a b : Fin m → Fin n),
      Function.Injective a → Function.Injective b →
      (∀ i, y (a i) ≤ x i ∧ x i ≤ y (b i)) →
      (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      ∃ q : Fin n → ℚ, (∀ j, 0 ≤ q j) ∧ (∑ j, q j) = 1 ∧
        (∑ j, q j * y j) = (∑ i, p i * x i) ∧
        ∀ t : ℚ, 0 ≤ t → (∑ j, max 0 (q j - t)) ≤ ∑ i, max 0 (p i - t))) := by
  intro m n x p y a b ha hb hbound hp hpsum
  let qA : Fin n → ℚ := fun j => ∑ i, if a i = j then p i else 0
  let qB : Fin n → ℚ := fun j => ∑ i, if b i = j then p i else 0
  have hqA_nonneg : ∀ j, 0 ≤ qA j := by
    intro j
    dsimp only [qA]
    apply Finset.sum_nonneg
    intro i _
    split_ifs with h
    · exact hp i
    · exact le_refl 0
  have hqA_sum : ∑ j, qA j = 1 := by
    calc
      ∑ j, qA j = ∑ j, ∑ i, (if a i = j then p i else 0) := rfl
      _ = ∑ i, ∑ j, (if a i = j then p i else 0) := Finset.sum_comm
      _ = ∑ i, p i := by
        apply Finset.sum_congr rfl
        intro i _
        simp
      _ = 1 := hpsum
  have hqA_at : ∀ i, qA (a i) = p i := by
    intro i
    dsimp only [qA]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      have hne : a i' ≠ a i := fun h => hi' (ha h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hqA_zero : ∀ j, j ∉ Finset.univ.image a → qA j = 0 := by
    intro j hj
    dsimp only [qA]
    apply Finset.sum_eq_zero
    intro i _
    have hne : a i ≠ j := by
      intro h
      exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
    simp [hne]
  have hqA_excess : ∀ t : ℚ, 0 ≤ t → ∑ j, max 0 (qA j - t) = ∑ i, max 0 (p i - t) := by
    intro t ht
    have h1 : ∑ j, max 0 (qA j - t) = ∑ j ∈ Finset.univ.image a, max 0 (qA j - t) := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro j _ hj
      rw [hqA_zero j hj]
      have h0 : (0 : ℚ) - t ≤ 0 := by linarith
      rw [max_eq_left h0]
    rw [h1]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i _
      rw [hqA_at i]
    · intro i _ i' _ h
      exact ha h
  have hqA_mean : ∑ j, qA j * y j = ∑ i, p i * y (a i) := by
    calc
      ∑ j, qA j * y j = ∑ j, ∑ i, (if a i = j then p i else 0) * y j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, (if a i = j then p i else 0) * y j := Finset.sum_comm
      _ = ∑ i, p i * y (a i) := by
        apply Finset.sum_congr rfl
        intro i _
        have h2 : ∀ j, (if a i = j then p i else 0) * y j = (if a i = j then p i * y j else 0) := by
          intro j
          split_ifs <;> simp
        simp only [h2]
        simp
  have hqB_nonneg : ∀ j, 0 ≤ qB j := by
    intro j
    dsimp only [qB]
    apply Finset.sum_nonneg
    intro i _
    split_ifs with h
    · exact hp i
    · exact le_refl 0
  have hqB_sum : ∑ j, qB j = 1 := by
    calc
      ∑ j, qB j = ∑ j, ∑ i, (if b i = j then p i else 0) := rfl
      _ = ∑ i, ∑ j, (if b i = j then p i else 0) := Finset.sum_comm
      _ = ∑ i, p i := by
        apply Finset.sum_congr rfl
        intro i _
        simp
      _ = 1 := hpsum
  have hqB_at : ∀ i, qB (b i) = p i := by
    intro i
    dsimp only [qB]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      have hne : b i' ≠ b i := fun h => hi' (hb h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hqB_zero : ∀ j, j ∉ Finset.univ.image b → qB j = 0 := by
    intro j hj
    dsimp only [qB]
    apply Finset.sum_eq_zero
    intro i _
    have hne : b i ≠ j := by
      intro h
      exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
    simp [hne]
  have hqB_excess : ∀ t : ℚ, 0 ≤ t → ∑ j, max 0 (qB j - t) = ∑ i, max 0 (p i - t) := by
    intro t ht
    have h1 : ∑ j, max 0 (qB j - t) = ∑ j ∈ Finset.univ.image b, max 0 (qB j - t) := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro j _ hj
      rw [hqB_zero j hj]
      have h0 : (0 : ℚ) - t ≤ 0 := by linarith
      rw [max_eq_left h0]
    rw [h1]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i _
      rw [hqB_at i]
    · intro i _ i' _ h
      exact hb h
  have hqB_mean : ∑ j, qB j * y j = ∑ i, p i * y (b i) := by
    calc
      ∑ j, qB j * y j = ∑ j, ∑ i, (if b i = j then p i else 0) * y j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, (if b i = j then p i else 0) * y j := Finset.sum_comm
      _ = ∑ i, p i * y (b i) := by
        apply Finset.sum_congr rfl
        intro i _
        have h2 : ∀ j, (if b i = j then p i else 0) * y j = (if b i = j then p i * y j else 0) := by
          intro j
          split_ifs <;> simp
        simp only [h2]
        simp
  have hA_le_M : (∑ i, p i * y (a i)) ≤ ∑ i, p i * x i := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hbound i).1 (hp i)
  have hM_le_B : (∑ i, p i * x i) ≤ ∑ i, p i * y (b i) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hbound i).2 (hp i)
  have hex : ∃ θ : ℚ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (1 - θ) * (∑ i, p i * y (a i)) + θ * (∑ i, p i * y (b i)) = ∑ i, p i * x i := by
    by_cases hAB : (∑ i, p i * y (b i)) = ∑ i, p i * y (a i)
    · refine ⟨0, by norm_num, by norm_num, ?_⟩
      have hM : (∑ i, p i * x i) = ∑ i, p i * y (a i) := le_antisymm (hAB ▸ hM_le_B) hA_le_M
      rw [hM]
      ring
    · have hBA : 0 < (∑ i, p i * y (b i)) - (∑ i, p i * y (a i)) := by
        have hABle : (∑ i, p i * y (a i)) ≤ ∑ i, p i * y (b i) := le_trans hA_le_M hM_le_B
        have hlt : (∑ i, p i * y (a i)) < ∑ i, p i * y (b i) :=
          lt_of_le_of_ne hABle (fun h => hAB h.symm)
        linarith
      refine ⟨((∑ i, p i * x i) - ∑ i, p i * y (a i)) / ((∑ i, p i * y (b i)) - ∑ i, p i * y (a i)), ?_, ?_, ?_⟩
      · apply div_nonneg _ (le_of_lt hBA)
        linarith
      · rw [div_le_one hBA]
        linarith
      · have hne : ((∑ i, p i * y (b i)) - (∑ i, p i * y (a i))) ≠ 0 := ne_of_gt hBA
        field_simp [hne]
        ring
  obtain ⟨θ, hθ0, hθ1, hθeq⟩ := hex
  let q : Fin n → ℚ := fun j => (1 - θ) * qA j + θ * qB j
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [q]
    have h1 : 0 ≤ (1 - θ) * qA j := mul_nonneg (by linarith) (hqA_nonneg j)
    have h2 : 0 ≤ θ * qB j := mul_nonneg hθ0 (hqB_nonneg j)
    linarith
  · dsimp only [q]
    calc
      ∑ j, ((1 - θ) * qA j + θ * qB j) = (1 - θ) * ∑ j, qA j + θ * ∑ j, qB j := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 1 := by
        rw [hqA_sum, hqB_sum]
        ring
  · dsimp only [q]
    have hpt : ∀ j, ((1 - θ) * qA j + θ * qB j) * y j = (1 - θ) * (qA j * y j) + θ * (qB j * y j) := by
      intro j
      ring
    rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hqA_mean, hqB_mean]
    exact hθeq
  · intro t ht
    dsimp only [q]
    have hpt : ∀ j, max 0 (((1 - θ) * qA j + θ * qB j) - t) ≤
        (1 - θ) * max 0 (qA j - t) + θ * max 0 (qB j - t) := by
      intro j
      have hrew : ((1 - θ) * qA j + θ * qB j) - t = (1 - θ) * (qA j - t) + θ * (qB j - t) := by
        ring
      rw [hrew]
      apply max_le
      · have ha1 : 0 ≤ (1 - θ) * max 0 (qA j - t) :=
          mul_nonneg (by linarith) (le_max_left (0 : ℚ) (qA j - t))
        have ha2 : 0 ≤ θ * max 0 (qB j - t) :=
          mul_nonneg hθ0 (le_max_left (0 : ℚ) (qB j - t))
        linarith
      · have hle1 : (1 - θ) * (qA j - t) ≤ (1 - θ) * max 0 (qA j - t) :=
          mul_le_mul_of_nonneg_left (le_max_right (0 : ℚ) (qA j - t)) (by linarith)
        have hle2 : θ * (qB j - t) ≤ θ * max 0 (qB j - t) :=
          mul_le_mul_of_nonneg_left (le_max_right (0 : ℚ) (qB j - t)) hθ0
        linarith
    calc
      ∑ j, max 0 (((1 - θ) * qA j + θ * qB j) - t)
          ≤ ∑ j, ((1 - θ) * max 0 (qA j - t) + θ * max 0 (qB j - t)) :=
        Finset.sum_le_sum (fun j _ => hpt j)
      _ = (1 - θ) * ∑ j, max 0 (qA j - t) + θ * ∑ j, max 0 (qB j - t) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = (1 - θ) * (∑ i, max 0 (p i - t)) + θ * (∑ i, max 0 (p i - t)) := by
        rw [hqA_excess t ht, hqB_excess t ht]
      _ = ∑ i, max 0 (p i - t) := by
        ring
