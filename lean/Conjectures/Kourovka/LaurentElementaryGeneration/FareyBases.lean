import Conjectures.Kourovka.LaurentElementaryGeneration.FareyBase
import Conjectures.Kourovka.LaurentElementaryGeneration.FareyIntegers

noncomputable section
namespace LaurentSteps.Farey
open Matrix

theorem int_mul_unit {A B : I₂} (h : IsUnit A.det) (k : IsUnit B.det) :
    IsUnit (A * B).det := by
  rw [det_mul]
  exact h.mul k

theorem int_inv_unit {A : I₂} (h : IsUnit A.det) : IsUnit A⁻¹.det :=
  Matrix.isUnit_nonsing_inv_det A h

theorem int_inv_mul {A B : I₂} (h : IsUnit A.det) (k : IsUnit B.det) :
    (A*B)⁻¹ = B⁻¹ * A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← mul_assoc, mul_assoc A, Matrix.mul_nonsing_inv B k, mul_one,
    Matrix.mul_nonsing_inv A h]

theorem int_upper {A : I₂} (ha : IsUnit A.det) (h : A 0 1 = 0) :
    IsUnit (A 0 0) ∧ IsUnit (A 1 1) := by
  rw [Matrix.det_fin_two, h, zero_mul, sub_zero] at ha
  exact (Commute.all _ _).isUnit_mul_iff.mp ha

theorem int_lower_form {A : I₂} (ha : IsUnit A.det) (h : A 0 1 = 0) :
    A = d₁ (A 0 0) * W * d₁ (A 1 1) * W * L (A 1 1 * A 1 0) := by
  have hd : A 1 1 * A 1 1 = 1 := by
    rcases Int.isUnit_iff.mp (int_upper ha h).2 with h₁|h₁ <;> simp [h₁]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d₁, W, L, h, ← mul_assoc, hd]

theorem U_zero : U 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [U]
theorem L_zero : L 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [L]

theorem basis_induction (P : I₂ → Prop)
    (h₀ : P 1)
    (hW : ∀ A : I₂, IsUnit A.det → P A → P (A * W))
    (hN : ∀ A : I₂, IsUnit A.det → P A → P (A * d₁ (-1)))
    (hU : ∀ A : I₂, IsUnit A.det → P A → P (A * U 1))
    (A : I₂) (hA : IsUnit A.det) : P A := by
  have hN₀ : IsUnit (d₁ (-1)).det := by simp [d₁, Matrix.det_fin_two]
  have hu : ∀ (q : ℤ) (B : I₂), IsUnit B.det → P B → P (B * U q) := by
    have hneg : d₁ (-1) * U 1 * d₁ (-1) = U (-1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [d₁, U]
    intro q B hB pB
    induction q using Int.induction_on with
    | zero => simpa [U_zero]
    | succ k ih =>
      rw [← U_mul, ← mul_assoc]
      exact hU _ (int_mul_unit hB (U_unit _)) ih
    | pred k ih =>
      rw [sub_eq_add_neg, ← U_mul, ← hneg, ← mul_assoc]
      simp only [← mul_assoc]
      have p := hN _ (int_mul_unit hB (U_unit _)) ih
      have un := int_mul_unit (int_mul_unit hB (U_unit (-k))) hN₀
      exact hN _ (int_mul_unit un (U_unit _)) (hU _ un p)
  have hl : ∀ (q : ℤ) (B : I₂), IsUnit B.det → P B → P (B * L q) := by
    intro q B hB pB
    have e : W * U q * W = L q := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W, U, L]
    rw [← e, ← mul_assoc, ← mul_assoc]
    have un := int_mul_unit hB W_unit
    exact hW _ (int_mul_unit un (U_unit _)) (hu q _ un (hW _ hB pB))
  have hd : ∀ (d : ℤ), IsUnit d → ∀ B : I₂, IsUnit B.det → P B →
      IsUnit (B * d₁ d).det ∧ P (B * d₁ d) := by
    intro d h B hB pB
    rcases Int.isUnit_iff.mp h with rfl | rfl
    · simpa [one_d₁] using And.intro hB pB
    · exact ⟨int_mul_unit hB hN₀, hN _ hB pB⟩
  suffices step : ∀ n : ℕ, ∀ B : I₂, (B 0 1).natAbs = n → IsUnit B.det → P B from
    step _ A rfl hA
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B he hB
    by_cases hb : B 0 1 = 0
    · obtain ⟨h₁, h₂⟩ := int_upper hB hb
      obtain ⟨h₃,p₃⟩ := hd _ h₁ 1 (by simp) h₀
      obtain ⟨h₄,p₄⟩ := hd _ h₂ _ (int_mul_unit h₃ W_unit) (hW _ h₃ p₃)
      have z := hl (B 1 1 * B 1 0) _ (int_mul_unit h₄ W_unit) (hW _ h₄ p₄)
      rw [one_mul, ← int_lower_form hB hb] at z
      exact z
    obtain ⟨q,hq⟩ := mod_reduce hb (B 0 0)
    have h₁ := int_mul_unit hB (L_unit q)
    have h₂ := int_mul_unit h₁ W_unit
    have l : ((B * L q * W) 0 1).natAbs < n := by
      rw [← he]
      simpa [L, W, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using hq
    have w := hW _ h₂ (ih _ l _ rfl h₂)
    rw [mul_assoc, W_sq, mul_one] at w
    have z := hl (-q) _ h₁ w
    rw [mul_assoc, L_mul, add_neg_cancel, L_zero, mul_one] at z
    exact z

end LaurentSteps.Farey
