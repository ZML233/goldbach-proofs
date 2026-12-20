import Mathlib

private lemma rank_le_card_cover
    (p q r s : ℕ) (a : Fin p → Fin r) (b : Fin q → Fin s)
    (U : Fin p → Fin s → ℚ) (V : Fin r → Fin q → ℚ)
    (K : Matrix (Fin p) (Fin q) ℚ) (D : Finset (Fin r × Fin s))
    (hK : ∀ i j, K i j = U i (b j) * V (a i) j)
    (hD : ∀ i j, K i j ≠ 0 → (a i, b j) ∈ D) :
    K.rank ≤ D.card := by
  classical
  let M₁ : Matrix (Fin p) {z // z ∈ D} ℚ :=
    Matrix.of fun i z => if a i = z.1.1 then U i z.1.2 else 0
  let M₂ : Matrix {z // z ∈ D} (Fin q) ℚ :=
    Matrix.of fun z j => if b j = z.1.2 then V z.1.1 j else 0
  have hmul : M₁ * M₂ = K := by
    ext i j
    simp only [M₁, M₂, Matrix.mul_apply, Matrix.of_apply]
    by_cases hmem : (a i, b j) ∈ D
    · rw [Fintype.sum_eq_single (⟨(a i, b j), hmem⟩ : {z // z ∈ D})]
      · simp [hK i j]
      · intro z hz
        have hne : (a i, b j) ≠ z.1 := fun h => hz (Subtype.ext h.symm)
        by_cases h1 : a i = z.1.1
        · have h2 : b j ≠ z.1.2 := by
            intro h2
            apply hne
            exact Prod.ext h1 h2
          simp [h1, h2]
        · simp [h1]
    · rw [Finset.sum_eq_zero]
      · by_contra hKne
        exact hmem (hD i j (Ne.symm hKne))
      · intro z _
        have hne : (a i, b j) ≠ z.1 := fun h => hmem (h ▸ z.2)
        by_cases h1 : a i = z.1.1
        · have h2 : b j ≠ z.1.2 := by
            intro h2
            apply hne
            exact Prod.ext h1 h2
          simp [h1, h2]
        · simp [h1]
  calc
    K.rank = (M₁ * M₂).rank := by rw [hmul]
    _ ≤ M₁.rank := Matrix.rank_mul_le_left M₁ M₂
    _ ≤ Fintype.card {z // z ∈ D} := Matrix.rank_le_card_width M₁
    _ = D.card := Fintype.card_coe D

theorem Conjectures.Goldbach.Hpy25sOrderCover : (by
  classical
  exact
    ∀ (p q r s : ℕ) (a : Fin p → Fin r) (b : Fin q → Fin s)
        (U : Fin p → Fin s → ℚ) (V : Fin r → Fin q → ℚ)
        (K : Matrix (Fin p) (Fin q) ℚ) (D : Finset (Fin r × Fin s)),
      (∀ i j, K i j = U i (b j) * V (a i) j) →
      (∀ i j, K i j ≠ 0 → (a i, b j) ∈ D) →
      K.rank ≤ D.card) := by
  classical
  intro p q r s a b U V K D hK hD
  exact rank_le_card_cover p q r s a b U V K D hK hD
