import Mathlib

theorem Conjectures.Bsd.ClosureBsdFanApFOff : (by classical exact ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v eps D T : ℝ) (hv : 0 < v) (heps : 0 < eps) (hvle : v ≤ 1/100) (hepsle : eps ≤ 1/4) (hD : 0 < D) (h : v * D = T) (z r q : E), q ∉ {q : E | (-(eps * v / (1 - eps))) * inner ℝ r q < inner ℝ z q ∧ inner ℝ z q < (1 + eps) * v * inner ℝ r q} → (1 - eps) * (D * inner ℝ z q) + eps * (T * inner ℝ r q) ≤ ((1 - eps ^ 2 / 2) * (D * inner ℝ z q))⁺) := by
  classical
  intro E _ _ v eps D T hv heps hvle hepsle hD h z r q hq
  let X : ℝ := inner ℝ z q
  let Y : ℝ := inner ℝ r q
  have hden : 0 < 1 - eps := by linarith
  have hq' : ¬ ((-(eps * v / (1 - eps))) * Y < X ∧ X < (1 + eps) * v * Y) := by
    exact hq
  rcases not_and_or.mp hq' with hlow | hupp
  · have hlow' : X ≤ (-(eps * v) * Y) / (1 - eps) := by
      apply le_of_not_gt
      intro hh
      apply hlow
      calc
        (-(eps * v / (1 - eps))) * Y = (-(eps * v) * Y) / (1 - eps) := by field_simp
        _ < X := hh
    have hmul0 : X * (1 - eps) ≤ -(eps * v) * Y := (le_div_iff₀ hden).mp hlow'
    have hmul : (1 - eps) * X ≤ -(eps * v) * Y := by simpa [mul_comm] using hmul0
    have hsum : (1 - eps) * X + eps * v * Y ≤ 0 := by linarith
    have hL : D * ((1 - eps) * X + eps * v * Y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hD.le hsum
    calc
      (1 - eps) * (D * inner ℝ z q) + eps * (T * inner ℝ r q) =
          D * ((1 - eps) * X + eps * v * Y) := by dsimp [X, Y]; rw [← h]; ring
      _ ≤ 0 := hL
      _ ≤ ((1 - eps ^ 2 / 2) * (D * inner ℝ z q))⁺ := by positivity
  · by_cases hX : 0 ≤ X
    · have hcoef : 0 ≤ (1 - eps ^ 2 / 2) * (D * X) := by
        have he : 0 ≤ 1 - eps ^ 2 / 2 := by nlinarith
        positivity
      have hpospart : ((1 - eps ^ 2 / 2) * (D * inner ℝ z q))⁺ =
          (1 - eps ^ 2 / 2) * (D * X) := by
        change max ((1 - eps ^ 2 / 2) * (D * X)) 0 = _
        rw [max_eq_left hcoef]
      rw [hpospart]
      have hcoef2 : v * Y ≤ (1 - eps / 2) * X := by
        by_cases hy : 0 ≤ v * Y
        · have hupp' : (1 + eps) * v * Y ≤ X := le_of_not_gt hupp
          have hm := mul_le_mul_of_nonneg_left hupp' (by linarith : 0 ≤ 1 - eps / 2)
          have hp : 0 ≤ eps * (1 - eps) * (v * Y) := by positivity
          nlinarith [hp]
        · have : v * Y < 0 := lt_of_not_ge hy
          nlinarith
      have hmul : D * ((1 - eps) * X + eps * v * Y) ≤ D * ((1 - eps ^ 2 / 2) * X) := by
        have hm := mul_le_mul_of_nonneg_left hcoef2 (by positivity : 0 ≤ eps * D)
        nlinarith
      calc
        (1 - eps) * (D * inner ℝ z q) + eps * (T * inner ℝ r q) =
            D * ((1 - eps) * X + eps * v * Y) := by dsimp [X, Y]; rw [← h]; ring
        _ ≤ D * ((1 - eps ^ 2 / 2) * X) := hmul
        _ = (1 - eps ^ 2 / 2) * (D * inner ℝ z q) := by dsimp [X]; ring
    · have hX' : X < 0 := lt_of_not_ge hX
      have hvy : v * Y ≤ 0 := by
        nlinarith [hupp]
      have hsum : (1 - eps) * X + eps * v * Y ≤ 0 := by
        nlinarith
      have hL : D * ((1 - eps) * X + eps * v * Y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD.le hsum
      have hcoef : (1 - eps ^ 2 / 2) * (D * X) ≤ 0 := by
        have he : 0 ≤ 1 - eps ^ 2 / 2 := by nlinarith
        have hDX : D * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD.le (le_of_lt hX')
        exact mul_nonpos_of_nonneg_of_nonpos he hDX
      have hpospart : ((1 - eps ^ 2 / 2) * (D * inner ℝ z q))⁺ = 0 := by
        change max ((1 - eps ^ 2 / 2) * (D * X)) 0 = 0
        rw [max_eq_right hcoef]
      rw [hpospart]
      calc
        (1 - eps) * (D * inner ℝ z q) + eps * (T * inner ℝ r q) =
            D * ((1 - eps) * X + eps * v * Y) := by dsimp [X, Y]; rw [← h]; ring
        _ ≤ 0 := hL
