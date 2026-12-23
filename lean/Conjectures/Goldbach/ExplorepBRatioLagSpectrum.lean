import Mathlib

theorem Conjectures.Goldbach.ExplorepBRatioLagSpectrum : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let S := ((Finset.range N) ×ˢ (Finset.range N)).filter (fun a => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N - a.1 * a.2).Prime)
    let G : ℝ := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card : ℝ)
    let x : ℕ × ℕ → ℝ := fun a => Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))
    let K : ℕ → ℝ → ℝ := fun h t => (∑ j ∈ Finset.range h, Real.cos ((j : ℝ)*t))^2 + (∑ j ∈ Finset.range h, Real.sin ((j : ℝ)*t))^2
    let C : ℕ → ℝ := fun j => G + ∑ a ∈ S, Real.cos ((j : ℝ)*x a)
    ∀ h : ℕ, (h : ℝ)^2 * G + (∑ a ∈ S, K h (x a)) = (h : ℝ)*C 0 + 2 * ∑ j ∈ Finset.range h, ((h : ℝ) - ((j : ℝ)+1))*C (j+1)) := by
  classical
  intro N _ _ S G x K C h
  have hK : ∀ (n : ℕ) (t : ℝ),
      K n t = (n : ℝ) + 2 * ∑ j ∈ Finset.range n, ((n : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j + 1 : ℕ) : ℝ) * t) := by
    intro n t
    induction n with
    | zero =>
      simp [K]
    | succ n ih =>
      have hstep : K (n + 1) t = K n t + 1 + 2 * ∑ j ∈ Finset.range n, Real.cos ((((n - 1 - j) + 1 : ℕ) : ℝ) * t) := by
        simp only [K, Finset.sum_range_succ]
        have hcos_sin := Real.cos_sq_add_sin_sq ((n : ℝ) * t)
        have hdot : (∑ j ∈ Finset.range n, Real.cos ((j : ℝ) * t)) * Real.cos ((n : ℝ) * t) +
            (∑ j ∈ Finset.range n, Real.sin ((j : ℝ) * t)) * Real.sin ((n : ℝ) * t) =
            ∑ j ∈ Finset.range n, Real.cos ((((n - 1 - j) + 1 : ℕ) : ℝ) * t) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j < n := Finset.mem_range.mp hj
          rw [mul_comm (Real.cos ((j : ℝ) * t)), mul_comm (Real.sin ((j : ℝ) * t)), ← Real.cos_sub]
          congr 1
          have hsub : ((n - 1 - j + 1 : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
            have : n - 1 - j + 1 = n - j := by omega
            rw [this, Nat.cast_sub (le_of_lt hjn)]
          rw [hsub]
          ring
        linarith
      have hrev : ∑ j ∈ Finset.range n, Real.cos ((((n - 1 - j) + 1 : ℕ) : ℝ) * t) =
          ∑ j ∈ Finset.range n, Real.cos (((j + 1 : ℕ) : ℝ) * t) := by
        refine Finset.sum_bij (fun j _ => n - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj
          have := Finset.mem_range.mp hj
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          have := Finset.mem_range.mp hj₁
          have := Finset.mem_range.mp hj₂
          omega
        · intro j hj
          have hjn := Finset.mem_range.mp hj
          exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rfl
      rw [hstep, ih, hrev, Finset.sum_range_succ]
      push_cast
      have hlast : ((n : ℝ) + 1 - ((n : ℝ) + 1)) * Real.cos (((n : ℝ) + 1) * t) = 0 := by ring
      rw [hlast, add_zero]
      have hsum_split :
          ∑ j ∈ Finset.range n, ((n : ℝ) + 1 - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * t) =
          (∑ j ∈ Finset.range n, ((n : ℝ) - ((j : ℝ) + 1)) * Real.cos (((j : ℝ) + 1) * t)) +
          ∑ j ∈ Finset.range n, Real.cos (((j : ℝ) + 1) * t) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_split]
      ring
  have hK0 : (h : ℝ) ^ 2 = (h : ℝ) + 2 * ∑ j ∈ Finset.range h, ((h : ℝ) - ((j : ℝ) + 1)) := by
    have := hK h 0
    simp only [K, mul_zero, Real.cos_zero, Real.sin_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, zero_pow (by norm_num : 2 ≠ 0), add_zero] at this
    exact this
  have hS : ∑ a ∈ S, K h (x a) =
      (h : ℝ) * (∑ a ∈ S, (1 : ℝ)) +
      2 * ∑ j ∈ Finset.range h, ((h : ℝ) - ((j : ℝ) + 1)) * ∑ a ∈ S, Real.cos (((j + 1 : ℕ) : ℝ) * x a) := by
    simp_rw [hK h, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
  have hC0 : C 0 = G + ∑ a ∈ S, (1 : ℝ) := by
    simp [C]
  have hCs : ∑ j ∈ Finset.range h, ((h : ℝ) - ((j : ℝ) + 1)) * C (j + 1) =
      (∑ j ∈ Finset.range h, ((h : ℝ) - ((j : ℝ) + 1))) * G +
      ∑ j ∈ Finset.range h, ((h : ℝ) - ((j : ℝ) + 1)) * ∑ a ∈ S, Real.cos (((j + 1 : ℕ) : ℝ) * x a) := by
    simp only [C, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hK0, hS, hC0, hCs]
  ring
