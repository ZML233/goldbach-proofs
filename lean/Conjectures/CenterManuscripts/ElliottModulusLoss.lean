import Mathlib

theorem Conjectures.CenterManuscripts.ElliottModulusLoss : (
by
  classical
  exact ∀ A B σ r : ℝ, 1 ≤ A → 1 ≤ B → 0 ≤ σ → σ ≤ r → (min A B)^σ*(A^(-r)+B^(-r)) ≤ A^(-(r-σ))+B^(-(r-σ))) := by
  classical
  intro A B σ r hA hB hσ hσr
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hmin0 : 0 < min A B := lt_min (by linarith) (by linarith)
  have hleA : min A B ≤ A := min_le_left A B
  have hleB : min A B ≤ B := min_le_right A B
  have hpowA : (min A B)^σ ≤ A^σ := Real.rpow_le_rpow hmin0.le hleA hσ
  have hpowB : (min A B)^σ ≤ B^σ := Real.rpow_le_rpow hmin0.le hleB hσ
  have hAr : 0 ≤ A ^ (-r) := Real.rpow_nonneg hA0.le _
  have hBr : 0 ≤ B ^ (-r) := Real.rpow_nonneg hB0.le _
  have htermA : (min A B)^σ * A^(-r) ≤ A^(-(r-σ)) := by
    calc (min A B)^σ * A^(-r) ≤ A^σ * A^(-r) := mul_le_mul_of_nonneg_right hpowA hAr
      _ = A^(-(r-σ)) := by rw [← Real.rpow_add hA0]; ring_nf
  have htermB : (min A B)^σ * B^(-r) ≤ B^(-(r-σ)) := by
    calc (min A B)^σ * B^(-r) ≤ B^σ * B^(-r) := mul_le_mul_of_nonneg_right hpowB hBr
      _ = B^(-(r-σ)) := by rw [← Real.rpow_add hB0]; ring_nf
  calc (min A B)^σ * (A^(-r) + B^(-r)) = (min A B)^σ * A^(-r) + (min A B)^σ * B^(-r) := by ring
    _ ≤ A^(-(r-σ)) + B^(-(r-σ)) := add_le_add htermA htermB
