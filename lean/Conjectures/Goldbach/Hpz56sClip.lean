import Mathlib

theorem Conjectures.Goldbach.Hpz56sClip : (by
  classical
  exact
    ∀ a b t x y : ℝ, 0 < a → 0 < b → 0 < t → 0 ≤ x → 0 ≤ y → x + y ≤ 1 →
      let u := max 0 (min 1 ((a*(1+t)-b*t)/(a+b)))
      a^2/(t+u) + b^2/(t+1-u) + (a^2*(x-u)^2 + b^2*(y-(1-u))^2)/(1+t)^3 ≤
        a^2/(t+x) + b^2/(t+y)) := by
  intro a b t x y ha hb ht hx hy hxy
  dsimp only
  set m := (a * (1 + t) - b * t) / (a + b) with hm
  set u := max 0 (min 1 m) with hu
  have hab : 0 < a + b := by linarith
  have hu0 : 0 ≤ u := by rw [hu]; exact le_max_left _ _
  have hu1 : u ≤ 1 := by
    rw [hu]
    exact max_le (by norm_num) (min_le_left _ _)
  have htx : 0 < t + x := by linarith
  have hty : 0 < t + y := by linarith
  have ht1 : 0 < 1 + t := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hy1 : y ≤ 1 := by linarith
  have key1g : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → (t + x) * (t + v) ^ 2 ≤ (1 + t) ^ 3 := by
    intro v hv0 hv1
    have h1 : t + x ≤ 1 + t := by linarith
    have h2 : (t + v) ^ 2 ≤ (1 + t) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc (t + x) * (t + v) ^ 2 ≤ (1 + t) * (1 + t) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by linarith)
      _ = (1 + t) ^ 3 := by ring
  have key2g : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → (t + y) * (t + 1 - v) ^ 2 ≤ (1 + t) ^ 3 := by
    intro v hv0 hv1
    have h1 : t + y ≤ 1 + t := by linarith
    have h2 : (t + 1 - v) ^ 2 ≤ (1 + t) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc (t + y) * (t + 1 - v) ^ 2 ≤ (1 + t) * (1 + t) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by linarith)
      _ = (1 + t) ^ 3 := by ring
  have hbr1g : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      0 ≤ a ^ 2 * (x - v) ^ 2 * (1 / ((t + x) * (t + v) ^ 2) - 1 / (1 + t) ^ 3) := by
    intro v hv0 hv1
    have htv : 0 < t + v := by linarith
    have hinv : 1 / (1 + t) ^ 3 ≤ 1 / ((t + x) * (t + v) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      simpa using key1g v hv0 hv1
    exact mul_nonneg (by positivity) (by linarith only [hinv])
  have hbr2g : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      0 ≤ b ^ 2 * (y - (1 - v)) ^ 2 * (1 / ((t + y) * (t + 1 - v) ^ 2) - 1 / (1 + t) ^ 3) := by
    intro v hv0 hv1
    have htv : 0 < t + 1 - v := by linarith
    have hinv : 1 / (1 + t) ^ 3 ≤ 1 / ((t + y) * (t + 1 - v) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      simpa using key2g v hv0 hv1
    exact mul_nonneg (by positivity) (by linarith only [hinv])
  have hsplitg : ∀ v : ℝ,
      a ^ 2 * (x - v) ^ 2 * (1 / ((t + x) * (t + v) ^ 2) - 1 / (1 + t) ^ 3)
        + b ^ 2 * (y - (1 - v)) ^ 2 * (1 / ((t + y) * (t + 1 - v) ^ 2) - 1 / (1 + t) ^ 3)
        = a ^ 2 * (x - v) ^ 2 / ((t + x) * (t + v) ^ 2)
          + b ^ 2 * (y - (1 - v)) ^ 2 / ((t + y) * (t + 1 - v) ^ 2)
          - (a ^ 2 * (x - v) ^ 2 + b ^ 2 * (y - (1 - v)) ^ 2) / (1 + t) ^ 3 := by
    intro v
    field_simp
    ring
  have hDgen : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      a ^ 2 / (t + x) + b ^ 2 / (t + y)
          - (a ^ 2 / (t + v) + b ^ 2 / (t + 1 - v)
            + (a ^ 2 * (x - v) ^ 2 + b ^ 2 * (y - (1 - v)) ^ 2) / (1 + t) ^ 3)
        = -(a ^ 2 * (x - v)) / (t + v) ^ 2 - (b ^ 2 * (y - (1 - v))) / (t + 1 - v) ^ 2
          + (a ^ 2 * (x - v) ^ 2 / ((t + x) * (t + v) ^ 2)
            + b ^ 2 * (y - (1 - v)) ^ 2 / ((t + y) * (t + 1 - v) ^ 2)
            - (a ^ 2 * (x - v) ^ 2 + b ^ 2 * (y - (1 - v)) ^ 2) / (1 + t) ^ 3) := by
    intro v hv0 hv1
    have htv : 0 < t + v := by linarith
    have htv' : 0 < t + 1 - v := by linarith
    field_simp
    ring
  by_cases hm0 : m ≤ 0
  · have hum : u = 0 := by
      rw [hu]
      have hmin : min 1 m = m := min_eq_right (by linarith)
      rw [hmin]
      exact max_eq_left (by linarith)
    rw [hum]
    have hnum : a * (1 + t) - b * t ≤ 0 := by
      have hle : m ≤ 0 := hm0
      rw [hm] at hle
      have hstep := mul_le_mul_of_nonneg_right hle (le_of_lt hab)
      rw [div_mul_cancel₀ _ (by linarith : (a + b) ≠ 0)] at hstep
      simpa using hstep
    have hlam0 : a ^ 2 / t ^ 2 ≤ b ^ 2 / (t + 1) ^ 2 := by
      have h1 : a / t ≤ b / (t + 1) := by
        rw [div_le_div_iff₀ ht (by linarith)]
        linarith only [hnum]
      have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ a / t) h1 2
      rw [div_pow, div_pow] at h2
      simpa using h2
    set lam := a ^ 2 / t ^ 2 with hlamdef
    set mu := b ^ 2 / (t + 1) ^ 2 with hmudef
    have hlamu : lam ≤ mu := by rw [hlamdef, hmudef]; exact hlam0
    have hL : 0 ≤ -(a ^ 2 * (x - 0)) / (t + 0) ^ 2 - (b ^ 2 * (y - (1 - 0))) / (t + 1 - 0) ^ 2 := by
      have h1 : -(a ^ 2 * (x - 0)) / (t + 0) ^ 2 - (b ^ 2 * (y - (1 - 0))) / (t + 1 - 0) ^ 2
          = -lam * x + mu * (1 - y) := by
        rw [hlamdef, hmudef]
        ring
      rw [h1]
      have hprod : lam * (1 - y) ≤ mu * (1 - y) :=
        mul_le_mul_of_nonneg_right hlamu (by linarith)
      have hpos : 0 ≤ lam * (1 - x - y) :=
        mul_nonneg (by rw [hlamdef]; positivity) (by linarith)
      linarith only [hprod, hpos]
    have hbr : 0 ≤ a ^ 2 * (x - 0) ^ 2 / ((t + x) * (t + 0) ^ 2)
        + b ^ 2 * (y - (1 - 0)) ^ 2 / ((t + y) * (t + 1 - 0) ^ 2)
        - (a ^ 2 * (x - 0) ^ 2 + b ^ 2 * (y - (1 - 0)) ^ 2) / (1 + t) ^ 3 := by
      rw [← hsplitg 0]
      have := hbr1g 0 (le_refl 0) (by norm_num)
      have := hbr2g 0 (le_refl 0) (by norm_num)
      exact add_nonneg ‹_› ‹_›
    have hgoal0 : 0 ≤ (a ^ 2 / (t + x) + b ^ 2 / (t + y))
        - (a ^ 2 / (t + 0) + b ^ 2 / (t + 1 - 0)
          + (a ^ 2 * (x - 0) ^ 2 + b ^ 2 * (y - (1 - 0)) ^ 2) / (1 + t) ^ 3) := by
      rw [hDgen 0 (le_refl 0) (by norm_num)]
      linarith only [hL, hbr]
    linarith only [hgoal0]
  · have hm0pos : 0 < m := lt_of_not_ge hm0
    by_cases hm1 : m < 1
    · have hum : u = m := by
        rw [hu]
        have hmin : min 1 m = m := min_eq_right (le_of_lt hm1)
        rw [hmin]
        exact max_eq_right (le_of_lt hm0pos)
      rw [hum]
      have hmul : m * (a + b) = a * (1 + t) - b * t := by
        rw [hm]
        field_simp
      have hau : a * (t + 1 - m) = b * (t + m) := by nlinarith only [hmul]
      have htm : 0 < t + m := by linarith
      have htvm : 0 < t + 1 - m := by linarith
      have hlam : a ^ 2 / (t + m) ^ 2 = b ^ 2 / (t + 1 - m) ^ 2 := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        rw [← mul_pow, ← mul_pow, hau]
      have hL : 0 ≤ -(a ^ 2 * (x - m)) / (t + m) ^ 2 - (b ^ 2 * (y - (1 - m))) / (t + 1 - m) ^ 2 := by
        have h1 : (b ^ 2 * (y - (1 - m))) / (t + 1 - m) ^ 2
            = (b ^ 2 / (t + 1 - m) ^ 2) * (y - (1 - m)) := by ring
        have h2 : (b ^ 2 / (t + 1 - m) ^ 2) = a ^ 2 / (t + m) ^ 2 := hlam.symm
        rw [h1, h2]
        have h3 : -(a ^ 2 * (x - m)) / (t + m) ^ 2
            = -(a ^ 2 / (t + m) ^ 2) * (x - m) := by ring
        rw [h3]
        have h4 : -(a ^ 2 / (t + m) ^ 2) * (x - m) - (a ^ 2 / (t + m) ^ 2) * (y - (1 - m))
            = (a ^ 2 / (t + m) ^ 2) * (1 - x - y) := by ring
        rw [h4]
        exact mul_nonneg (by positivity) (by linarith)
      have hbr : 0 ≤ a ^ 2 * (x - m) ^ 2 / ((t + x) * (t + m) ^ 2)
          + b ^ 2 * (y - (1 - m)) ^ 2 / ((t + y) * (t + 1 - m) ^ 2)
          - (a ^ 2 * (x - m) ^ 2 + b ^ 2 * (y - (1 - m)) ^ 2) / (1 + t) ^ 3 := by
        rw [← hsplitg m]
        have := hbr1g m (le_of_lt hm0pos) (le_of_lt hm1)
        have := hbr2g m (le_of_lt hm0pos) (le_of_lt hm1)
        exact add_nonneg ‹_› ‹_›
      have hgoal0 : 0 ≤ (a ^ 2 / (t + x) + b ^ 2 / (t + y))
          - (a ^ 2 / (t + m) + b ^ 2 / (t + 1 - m)
            + (a ^ 2 * (x - m) ^ 2 + b ^ 2 * (y - (1 - m)) ^ 2) / (1 + t) ^ 3) := by
        rw [hDgen m (le_of_lt hm0pos) (le_of_lt hm1)]
        linarith only [hL, hbr]
      linarith only [hgoal0]
    · have hm1ge : 1 ≤ m := le_of_not_gt hm1
      have hum : u = 1 := by
        rw [hu]
        have hmin : min 1 m = 1 := min_eq_left hm1ge
        rw [hmin]
        exact max_eq_right (by norm_num)
      rw [hum]
      have hnum : a + b ≤ a * (1 + t) - b * t := by
        have hle : 1 ≤ m := hm1ge
        rw [hm] at hle
        have hstep := mul_le_mul_of_nonneg_right hle (le_of_lt hab)
        rw [div_mul_cancel₀ _ (by linarith : (a + b) ≠ 0)] at hstep
        simpa using hstep
      have hlam0 : b ^ 2 / t ^ 2 ≤ a ^ 2 / (t + 1) ^ 2 := by
        have h1 : b / t ≤ a / (t + 1) := by
          rw [div_le_div_iff₀ ht (by linarith)]
          linarith only [hnum]
        have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ b / t) h1 2
        rw [div_pow, div_pow] at h2
        simpa using h2
      set lam := a ^ 2 / (t + 1) ^ 2 with hlamdef
      set mu := b ^ 2 / t ^ 2 with hmudef
      have hlamu : mu ≤ lam := by rw [hlamdef, hmudef]; exact hlam0
      have hL : 0 ≤ -(a ^ 2 * (x - 1)) / (t + 1) ^ 2 - (b ^ 2 * (y - (1 - 1))) / (t + 1 - 1) ^ 2 := by
        have h1 : -(a ^ 2 * (x - 1)) / (t + 1) ^ 2 - (b ^ 2 * (y - (1 - 1))) / (t + 1 - 1) ^ 2
            = lam * (1 - x) - mu * y := by
          rw [hlamdef, hmudef]
          ring
        rw [h1]
        have hprod : mu * y ≤ lam * y := mul_le_mul_of_nonneg_right hlamu hy
        have hpos : 0 ≤ lam * (1 - x - y) :=
          mul_nonneg (by rw [hlamdef]; positivity) (by linarith)
        linarith only [hprod, hpos]
      have hbr : 0 ≤ a ^ 2 * (x - 1) ^ 2 / ((t + x) * (t + 1) ^ 2)
          + b ^ 2 * (y - (1 - 1)) ^ 2 / ((t + y) * (t + 1 - 1) ^ 2)
          - (a ^ 2 * (x - 1) ^ 2 + b ^ 2 * (y - (1 - 1)) ^ 2) / (1 + t) ^ 3 := by
        rw [← hsplitg 1]
        have := hbr1g 1 (by norm_num) (le_refl 1)
        have := hbr2g 1 (by norm_num) (le_refl 1)
        exact add_nonneg ‹_› ‹_›
      have hgoal0 : 0 ≤ (a ^ 2 / (t + x) + b ^ 2 / (t + y))
          - (a ^ 2 / (t + 1) + b ^ 2 / (t + 1 - 1)
            + (a ^ 2 * (x - 1) ^ 2 + b ^ 2 * (y - (1 - 1)) ^ 2) / (1 + t) ^ 3) := by
        rw [hDgen 1 (by norm_num) (le_refl 1)]
        linarith only [hL, hbr]
      linarith only [hgoal0]
