import Conjectures.Goldbach.RoughAsymmetricMaximalSiftedCovariance.Scale

noncomputable section
open Finset
open scoped Classical
namespace QCov

variable {N U V R : ℕ} {η C P : ℝ}

theorem gainBound (h : B N η) (hs : 0 < S N) (hp : 1 / S N ≤ P) :
    0 ≤ gain N ∧ gain N ≤ P * A N^2 / N := by
  have hn := nr h
  have hl := lp h
  have hl' : L N ≤ A N := by unfold A; linarith
  unfold gain
  refine ⟨by positivity,?_⟩
  rw [show L N^2 / (S N * (N:ℝ)) = 1 / S N * L N^2 / N by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul hp (pow_le_pow_left₀ hl.le hl' _)
    (sq_nonneg _) (le_trans (by positivity) hp)) hn.le

theorem scale_pair (h : B N η) (ha : adm N η U V) (hc : 1 ≤ C)
    (hs : 0 < S N) (hp : 1 / S N ≤ P) :
    ((D N η U).card:ℝ) * (((D N η V).card:ℝ) * (gain N * rem₂ N η C)) ≤
      P * (1+2*C) * A N^10 * E N η := by
  have hn := nr h
  have hx : 0 < X N η := zero_lt_one.trans_le (x1 h)
  have ht := ap h
  have hc0 := zero_lt_one.trans_le hc
  have hp0 : 0 < P := lt_of_lt_of_le (by positivity) hp
  have hg := gainBound h hs hp
  have hh : X N η^2 + 2*X N η*(C*A N*X N η) ≤ (1+2*C)*A N*X N η^2 := by
    linarith only [mul_le_mul_of_nonneg_right (a1 h) (sq_nonneg (X N η))]
  have hr : rem₂ N η C ≤ (N.divisors.card:ℝ)*((1+2*C)*A N*X N η^2) :=
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  have hr0 : 0 ≤ rem₂ N η C := by unfold rem₂; positivity
  calc
    _ ≤ (U:ℝ) * (V * (P*A N^2/N * ((N.divisors.card:ℝ)*((1+2*C)*A N*X N η^2)))) := by
      have hv0 := mul_nonneg hg.1 hr0
      exact mul_le_mul (dcard _ _ _) (mul_le_mul (dcard _ _ _)
        (mul_le_mul hg.2 hr hr0 (by positivity)) hv0 (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) hv0) (Nat.cast_nonneg _)
    _ = P * (1+2*C) * A N^3 * ((U:ℝ)*V * ((N.divisors.card:ℝ)*X N η^2)) / N := by ring
    _ ≤ P * (1+2*C) * A N^10 * (E N η*N) / N := by
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (a1 h) (by decide : 3 ≤ 10))
          (by positivity)) (level h ha) (by positivity) (by positivity)) hn.le
    _ = _ := by field_simp

theorem err1Bounds (h : B N η) :
    0 ≤ err₁ N η ∧ δ η / η^2 ≤ err₁ N η ∧
    A N^3 * E N η ≤ err₁ N η ∧ A N^3 / z N η ≤ err₁ N η := by
  have ha := ap h
  have hd := dp η
  have he := ep N η
  have hz := zp h
  have h1 : 0 ≤ δ η / η^2 := by positivity
  have h2 : 0 ≤ A N^3 * E N η := by positivity
  have h3 : 0 ≤ A N^3 / z N η := by positivity
  unfold err₁
  rw [mul_add, ← mul_div_assoc, mul_one]
  exact ⟨by positivity,by linarith,by linarith,by linarith⟩

theorem err2Bounds (h : B N η) :
    0 ≤ err₂ N η ∧ δ η / η^4 ≤ err₂ N η ∧
    A N^10 * E N η ≤ err₂ N η ∧
    A N^10 / Real.sqrt (z N η) ≤ err₂ N η ∧ A N^4 / z N η ≤ err₂ N η := by
  have ha := ap h
  have hd := dp η
  have he := ep N η
  have hz := zp h
  have h1 : 0 ≤ δ η / η^4 := by positivity
  have h2 : 0 ≤ A N^10 * E N η := by positivity
  have h3 : 0 ≤ A N^10 / Real.sqrt (z N η) := by positivity
  have h4 : A N^4 / z N η ≤ A N^10 / Real.sqrt (z N η) := by
    have hv : Real.sqrt (z N η) ≤ z N η := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨hz.le,by nlinarith [z1 h]⟩
    exact div_le_div₀ (by positivity) (pow_le_pow_right₀ (a1 h) (by decide : 4 ≤ 10))
      (by positivity) hv
  unfold err₂
  rw [mul_add, ← mul_div_assoc, mul_one]
  exact ⟨by positivity,by linarith,by linarith,by linarith,by linarith⟩

end QCov
