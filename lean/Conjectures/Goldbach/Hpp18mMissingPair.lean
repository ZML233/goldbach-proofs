import Mathlib

open Matrix

theorem Conjectures.Goldbach.Hpp18mMissingPair : (by
  classical
  exact
    ∀ (m : ℕ) (R : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) (D b : ℤ) (U : Set ℤ),
      let P := R i i * R j j
      (R.map (fun z : ℤ => (z : ℚ))).PosSemidef → i ≠ j → 0 < D →
      (∃ z ∈ U, R i j = D*z-b) →
      (∃ z ∈ U, (D*z-b)^2 ≤ P) ∧
      ((∀ z ∈ U, (D*z-b)^2 ≠ P) → 2 ≤ (R.map (fun z : ℤ => (z : ℚ))).rank) ∧
      (4*P < D^2 → ∃! z : ℤ, z ∈ U ∧ (D*z-b)^2 ≤ P)) := by

  classical
  intro m R i j D b U P hs _ hd he
  obtain ⟨z,hz,h⟩ := he
  let A := R.map (fun z : ℤ => (z : ℚ))
  let V := A.submatrix ![i,j] ![i,j]
  change A.PosSemidef at hs
  have hv : V.PosSemidef := hs.submatrix _
  have sym : V 1 0 = V 0 1 := by simpa using hv.isHermitian.apply 0 1
  have test (x y : ℚ) :
      0 ≤ x*(V 0 0*x + V 0 1*y) + y*(V 0 1*x + V 1 1*y) := by
    have aux := hv.dotProduct_mulVec_nonneg ![x,y]
    simpa [dotProduct, mulVec, Fin.sum_univ_two,sym] using aux
  have non : (V 0 1)^2 ≤ V 0 0 * V 1 1 := by
    have a : 0 ≤ V 0 0 := by simpa using test 1 0
    have c : 0 ≤ V 1 1 := by simpa using test 0 1
    rcases a.eq_or_lt with h₁|h₁
    · rcases c.eq_or_lt with h₂|h₂
      · have e := test 1 (- V 0 1)
        rw [← h₁,← h₂] at e ⊢
        nlinarith
      · apply le_of_mul_le_mul_left _ h₂
        nlinarith [test (V 1 1) (-V 0 1)]
    · apply le_of_mul_le_mul_left _ h₁
      nlinarith [test (-V 0 1) (V 0 0)]
  have good : (D*z-b)^2 ≤ P := by
    rw [← h]
    change ((R i j : ℚ))^2 ≤ (R i i : ℚ) * (R j j : ℚ) at non
    unfold P
    exact_mod_cast non
  refine ⟨⟨z,hz,good⟩,?_,?_⟩
  · intro hn
    have det : V.det ≠ 0 := by
      rw [det_fin_two,sym]
      intro ze
      have ze' := (sub_eq_zero.mp ze).symm
      change (R i j : ℚ) * (R i j : ℚ) = (R i i : ℚ) * (R j j : ℚ) at ze'
      apply hn z hz
      rw [← h, pow_two]
      unfold P
      exact_mod_cast ze'
    have unit := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr det)
    have up : V.rank ≤ A.rank := A.rank_submatrix_le _ _
    rw [V.rank_of_isUnit unit,Fintype.card_fin] at up
    exact up
  · intro width
    refine ⟨z,⟨hz,good⟩,?_⟩
    rintro t ⟨_,ht⟩
    have small : (D*t-D*z)^2 < D^2 := by
      nlinarith [sq_nonneg ((D*t-b)+(D*z-b))]
    rcases lt_trichotomy t z with hlt|heq|hgt
    · have := mul_le_mul_of_nonneg_left (show t+1 ≤ z by omega) hd.le
      nlinarith
    · exact heq
    · have := mul_le_mul_of_nonneg_left (show z+1 ≤ t by omega) hd.le
      nlinarith
