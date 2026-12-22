import Mathlib

theorem Conjectures.Bsd.ClosureSharpGateTokenCenters : (by classical exact ∀ {t : ℝ} {k : ℕ}, 32 ≤ t → 1 ≤ k → ∃ s : Finset ℝ, s.card ≤ Real.exp (20 * (t + Real.log k)) ∧ (∀ a ∈ s, |a - Real.log k| ≤ (2 : ℝ) + 10^5 / (k : ℝ)) ∧ ∀ a, |a - Real.log k| ≤ (2 : ℝ) + 10^5 / (k : ℝ) → ∃ a' ∈ s, |a' - a| ≤ 0.001 * (Real.exp (-5 * t) / (k : ℝ))) := by
  classical
  intro t k ht hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_ge1
  let h : ℝ := (2 : ℝ) + 10 ^ 5 / (k : ℝ)
  let d : ℝ := (0.001 : ℝ) * (Real.exp (-5 * t) / (k : ℝ))
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  let M : ℕ := Nat.floor (2 * h / d)
  let b : ℕ → ℝ := fun i => Real.log k - h + (i : ℝ) * d
  let s : Finset ℝ := (Finset.range (M + 1)).image b
  refine ⟨s, ?_, ?_, ?_⟩
  · -- Cardinality bound: s.card ≤ M + 1 ≤ 2*h/d + 1 ≤ exp(20*(t + log k))
    have hcard_le : (s.card : ℝ) ≤ 2 * h / d + 1 := by
      have h1 : s.card ≤ M + 1 := by
        calc s.card ≤ (Finset.range (M + 1)).card := Finset.card_image_le
          _ = M + 1 := Finset.card_range (M + 1)
      have h2 : (M : ℝ) ≤ 2 * h / d := Nat.floor_le (by positivity)
      have h1R : (s.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hh_le : h ≤ 10 ^ 6 := by
      dsimp only [h]
      have hdiv : (10 ^ 5 : ℝ) / (k : ℝ) ≤ 10 ^ 5 := by
        rw [div_le_iff₀ hk_pos]; nlinarith
      linarith
    have h2hd : 2 * h / d = 2000 * h * (k : ℝ) * Real.exp (5 * t) := by
      dsimp only [d]
      rw [show (-5 : ℝ) * t = -(5 * t) by ring, Real.exp_neg]
      have hexp_ne : Real.exp (5 * t) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hk_pos.ne', hexp_ne]
      norm_num
    have hexp_15t : (2 * 10 ^ 9 + 1 : ℝ) ≤ Real.exp (15 * t) := by
      have h80 : (81 : ℝ) ≤ Real.exp 80 := by linarith [Real.add_one_le_exp (80 : ℝ)]
      have hpow : (81 : ℝ) ^ 6 ≤ (Real.exp 80) ^ 6 := pow_le_pow_left₀ (by norm_num) h80 6
      have h480 : (Real.exp 80) ^ 6 = Real.exp 480 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hmono : Real.exp 480 ≤ Real.exp (15 * t) := Real.exp_le_exp.mpr (by linarith)
      linarith [show (2 * 10 ^ 9 + 1 : ℝ) ≤ (81 : ℝ) ^ 6 by norm_num]
    have hexp_split : Real.exp (20 * (t + Real.log k)) =
        Real.exp (15 * t) * Real.exp (5 * t) * (k : ℝ) ^ 20 := by
      have h1 : 20 * (t + Real.log k) = 15 * t + 5 * t + (20 : ℕ) * Real.log k := by
        push_cast; ring
      rw [h1, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hk_pos]
    have hk_pow : (k : ℝ) ≤ (k : ℝ) ^ 20 := le_self_pow₀ hk_ge1 (by norm_num)
    have h5t_ge1 : (1 : ℝ) ≤ Real.exp (5 * t) := Real.one_le_exp (by linarith)
    have h1_le_k5t : (1 : ℝ) ≤ (k : ℝ) * Real.exp (5 * t) := by nlinarith
    have h2hd_bound : 2 * h / d ≤ (2 * 10 ^ 9 : ℝ) * ((k : ℝ) * Real.exp (5 * t)) := by
      rw [h2hd]
      have hfac : 2000 * h ≤ (2 * 10 ^ 9 : ℝ) := by linarith
      have hnn : 0 ≤ (k : ℝ) * Real.exp (5 * t) := by positivity
      calc 2000 * h * (k : ℝ) * Real.exp (5 * t)
          = (2000 * h) * ((k : ℝ) * Real.exp (5 * t)) := by ring
        _ ≤ (2 * 10 ^ 9 : ℝ) * ((k : ℝ) * Real.exp (5 * t)) :=
            mul_le_mul_of_nonneg_right hfac hnn
    calc (s.card : ℝ) ≤ 2 * h / d + 1 := hcard_le
      _ ≤ (2 * 10 ^ 9 + 1 : ℝ) * ((k : ℝ) * Real.exp (5 * t)) := by linarith
      _ ≤ Real.exp (15 * t) * ((k : ℝ) * Real.exp (5 * t)) :=
          mul_le_mul_of_nonneg_right hexp_15t (by positivity)
      _ ≤ Real.exp (15 * t) * ((k : ℝ) ^ 20 * Real.exp (5 * t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_pow (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp (20 * (t + Real.log k)) := by rw [hexp_split]; ring
  · -- Every a ∈ s lies in the allowed region |a - log k| ≤ h
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hiR : (i : ℝ) ≤ 2 * h / d := (Nat.cast_le.mpr hiM).trans (Nat.floor_le (by positivity))
    have hid_le : (i : ℝ) * d ≤ 2 * h := (le_div_iff₀ hd_pos).mp hiR
    have hid_nn : 0 ≤ (i : ℝ) * d := mul_nonneg (Nat.cast_nonneg i) hd_pos.le
    change |b i - Real.log k| ≤ h
    rw [abs_le]
    dsimp only [b]
    constructor <;> linarith
  · -- Covering: for any a in the allowed region, pick i = ⌊(a - log k + h) / d⌋₊
    intro a ha
    change |a - Real.log k| ≤ h at ha
    have habs := abs_le.mp ha
    have hshift_nn : 0 ≤ a - Real.log k + h := by linarith
    have hshift_le : a - Real.log k + h ≤ 2 * h := by linarith
    let i : ℕ := Nat.floor ((a - Real.log k + h) / d)
    have hiM : i ≤ M := Nat.floor_mono (div_le_div_of_nonneg_right hshift_le hd_pos.le)
    refine ⟨b i, Finset.mem_image_of_mem b (Finset.mem_range.mpr (Nat.lt_succ_of_le hiM)), ?_⟩
    have hfl1 : (i : ℝ) ≤ (a - Real.log k + h) / d := Nat.floor_le (div_nonneg hshift_nn hd_pos.le)
    have hfl2 : (a - Real.log k + h) / d < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle1 : (i : ℝ) * d ≤ a - Real.log k + h := (le_div_iff₀ hd_pos).mp hfl1
    have hlt2 : a - Real.log k + h < ((i : ℝ) + 1) * d := (div_lt_iff₀ hd_pos).mp hfl2
    change |b i - a| ≤ d
    rw [abs_le]
    dsimp only [b]
    constructor <;> linarith
