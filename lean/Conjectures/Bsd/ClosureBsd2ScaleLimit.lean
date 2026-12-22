import Mathlib

theorem Conjectures.Bsd.ClosureBsd2ScaleLimit : (by
  classical
  exact
    ∀ {t u A B L : ℝ} (ht : 0 < t) (hu : 0 < u)
        {m c e : ℕ → ℝ}
        (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
        (hm0 : Filter.Tendsto m Filter.atTop (nhds 0))
        (hcm : Filter.Tendsto (fun i => c i / m i) Filter.atTop (nhds 1))
        (he : Filter.Tendsto e Filter.atTop (nhds 0))
        (hfin : ∀ i, (((⌈t / m i⌉₊ : ℝ) + (⌈u / c i⌉₊ : ℝ) - 1) /
            ((⌈t / m i⌉₊ : ℝ) * (⌈u / c i⌉₊ : ℝ))) * A ≤ m i * (B + e i * L)),
      (t + u) * A ≤ t * u * B) := by
  intro t u A B L ht hu m c e hm hc hm0 hcm he hfin
  have hc0 : Filter.Tendsto c Filter.atTop (nhds 0) := by
    simpa only [div_mul_cancel₀ _ (hm _).ne', mul_zero] using hcm.mul hm0
  have approx (x : ℝ) (hx : 0 < x) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
      (ha0 : Filter.Tendsto a Filter.atTop (nhds 0)) :
      Filter.Tendsto (fun i => a i * (⌈x / a i⌉₊ : ℝ)) Filter.atTop (nhds x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun i => a i * (⌈x / a i⌉₊ : ℝ)) tendsto_const_nhds
      (show Filter.Tendsto (fun i => x + a i) _ (nhds x) by
        simpa only [add_zero] using ha0.const_add x) ?_ ?_
    · intro i
      change x ≤ a i * (⌈x / a i⌉₊ : ℝ)
      rw [mul_comm]
      exact (div_le_iff₀ (ha i)).mp (Nat.le_ceil _)
    · intro i
      have h := mul_le_mul_of_nonneg_left
        (Nat.ceil_lt_add_one (div_pos hx (ha i)).le).le (ha i).le
      rwa [mul_add, mul_div_cancel₀ _ (ha i).ne', mul_one] at h
  have X := approx t ht m hm hm0
  have Y := approx u hu c hc hc0
  have A₁ := (((hcm.mul X).add Y).sub hc0).mul_const A
  have A₂ := (X.mul Y).mul ((he.mul_const L).const_add B)
  simp only [one_mul, sub_zero, zero_mul, add_zero] at A₁ A₂
  refine le_of_tendsto_of_tendsto' A₁ A₂ ?_
  intro i
  have hp : 0 < (⌈t / m i⌉₊ : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (div_pos ht (hm i))
  have hq : 0 < (⌈u / c i⌉₊ : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (div_pos hu (hc i))
  have h := hfin i
  rw [div_mul_eq_mul_div] at h
  have h' := mul_le_mul_of_nonneg_left ((div_le_iff₀ (mul_pos hp hq)).mp h) (hc i).le
  rw [← mul_assoc (c i / m i), div_mul_cancel₀ _ (hm i).ne']
  linarith only [h']
