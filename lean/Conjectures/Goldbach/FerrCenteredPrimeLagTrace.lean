import Mathlib

theorem Conjectures.Goldbach.FerrCenteredPrimeLagTrace : (by
  classical
  exact ∀ n : ℕ, 4 ≤ n → Even n →
    let m := 4*n+1
    let J := Finset.range m
    let P := (Finset.range n).filter Nat.Prime
    let w := fun p : ℕ => if p.Prime then Real.log (p : ℝ) else (0 : ℝ)
    let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let x := fun p : ℕ => (2 * (p : ℝ) - (n : ℝ)) / (m : ℝ)
    let Z := fun k : ℕ => ∑ p ∈ P, (w p : ℂ) * e (x p * (k : ℝ))
    ∀ h : ℕ, (∑ k ∈ J, Z k * Z (k+h)) =
      (m : ℂ) * ∑ p ∈ P, ((w p * w (n-p) : ℝ) : ℂ) * e (x p * (h : ℝ))) := by
  intro n hn _ m J P w e x Z h
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    dsimp only [m]
    positivity
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have he_add : ∀ a b : ℝ, e (a + b) = e a * e b := fun a b => by
    dsimp only [e]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he_mul_nat : ∀ (t : ℝ) (k : ℕ), e (t * (k : ℝ)) = (e t) ^ k := fun t k => by
    dsimp only [e]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have he_int : ∀ z : ℤ, e (z : ℝ) = 1 := fun z => by
    dsimp only [e]
    have hz : (((2 * Real.pi * (z : ℝ) : ℝ) : ℂ) * Complex.I) =
        (z : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hz, Complex.exp_int_mul_two_pi_mul_I]
  have horth : ∀ p ∈ P, ∀ q ∈ P,
      (∑ k ∈ J, e ((x q + x p) * (k : ℝ))) = if q + p = n then (m : ℂ) else 0 := by
    intro p hp q hq
    have hp_lt : p < n := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hq_lt : q < n := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
    have hsum_x : x q + x p = ((2 * ((q : ℤ) + (p : ℤ) - (n : ℤ)) : ℤ) : ℝ) / (m : ℝ) := by
      dsimp only [x]
      push_cast
      ring
    by_cases hqp : q + p = n
    · rw [if_pos hqp]
      have hx0 : x q + x p = 0 := by
        rw [hsum_x]
        have : (q : ℤ) + (p : ℤ) - (n : ℤ) = 0 := by omega
        rw [this]
        simp
      simp only [hx0, zero_mul]
      have he0 : e 0 = 1 := by
        dsimp only [e]
        simp
      simp only [he0, Finset.sum_const, J, Finset.card_range, nsmul_eq_mul, mul_one]
    · rw [if_neg hqp]
      set r := e (x q + x p)
      have hgeom : (∑ k ∈ J, e ((x q + x p) * (k : ℝ))) = ∑ k ∈ Finset.range m, r ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        exact he_mul_nat (x q + x p) k
      rw [hgeom]
      have hr_pow : r ^ m = 1 := by
        rw [← he_mul_nat]
        have hmul : (x q + x p) * (m : ℝ) = ((2 * ((q : ℤ) + (p : ℤ) - (n : ℤ)) : ℤ) : ℝ) := by
          rw [hsum_x, div_mul_cancel₀ _ hm_ne]
        rw [hmul, he_int]
      have hr_ne : r ≠ 1 := by
        intro hr1
        dsimp only [r, e] at hr1
        rw [Complex.exp_eq_one_iff] at hr1
        rcases hr1 with ⟨k, hk⟩
        have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          exact mul_ne_zero (mul_ne_zero two_ne_zero this) Complex.I_ne_zero
        have hk' : ((x q + x p : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          calc ((x q + x p : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
              = (((2 * Real.pi * (x q + x p) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        have hxeq : (x q + x p : ℝ) = (k : ℝ) := by
          have := mul_right_cancel₀ hpi_ne hk'
          exact Complex.ofReal_injective (by simpa using this)
        have hmul_eq : (2 * ((q : ℤ) + (p : ℤ) - (n : ℤ)) : ℤ) = k * (m : ℤ) := by
          have hreal : ((2 * ((q : ℤ) + (p : ℤ) - (n : ℤ)) : ℤ) : ℝ) = ((k * (m : ℤ) : ℤ) : ℝ) := by
            have := congrArg (· * (m : ℝ)) hxeq
            rw [hsum_x, div_mul_cancel₀ _ hm_ne] at this
            simpa [Int.cast_mul] using this
          exact Int.cast_injective hreal
        have hm_z : (m : ℤ) = 4 * (n : ℤ) + 1 := by dsimp only [m]; omega
        rw [hm_z] at hmul_eq
        rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
        · nlinarith
        · omega
        · nlinarith
      rw [geom_sum_eq hr_ne, hr_pow, sub_self, zero_div]
  calc ∑ k ∈ J, Z k * Z (k + h)
      = ∑ k ∈ J, ∑ p ∈ P, ∑ q ∈ P,
          ((w p : ℂ) * (w q : ℂ) * e (x p * (h : ℝ))) * e ((x q + x p) * (k : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [Z]
        rw [Finset.sum_mul]
        have hinner : (∑ q ∈ P, (w q : ℂ) * e (x q * (k : ℝ)) *
              ∑ p ∈ P, (w p : ℂ) * e (x p * ((k + h : ℕ) : ℝ))) =
            ∑ q ∈ P, ∑ p ∈ P,
              ((w p : ℂ) * (w q : ℂ) * e (x p * (h : ℝ))) * e ((x q + x p) * (k : ℝ)) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hph : e (x q * (k : ℝ)) * e (x p * ((k + h : ℕ) : ℝ)) =
              e (x p * (h : ℝ)) * e ((x q + x p) * (k : ℝ)) := by
            rw [← he_add, ← he_add]
            congr 1
            push_cast
            ring
          calc (w q : ℂ) * e (x q * (k : ℝ)) * ((w p : ℂ) * e (x p * ((k + h : ℕ) : ℝ)))
              = (w p : ℂ) * (w q : ℂ) * (e (x q * (k : ℝ)) * e (x p * ((k + h : ℕ) : ℝ))) := by ring
            _ = (w p : ℂ) * (w q : ℂ) * (e (x p * (h : ℝ)) * e ((x q + x p) * (k : ℝ))) := by rw [hph]
            _ = (w p : ℂ) * (w q : ℂ) * e (x p * (h : ℝ)) * e ((x q + x p) * (k : ℝ)) := by ring
        rw [hinner, Finset.sum_comm]
    _ = ∑ p ∈ P, ∑ q ∈ P,
          ((w p : ℂ) * (w q : ℂ) * e (x p * (h : ℝ))) * ∑ k ∈ J, e ((x q + x p) * (k : ℝ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.mul_sum]
    _ = ∑ p ∈ P, (m : ℂ) * (((w p * w (n - p) : ℝ) : ℂ) * e (x p * (h : ℝ))) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_lt : p < n := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
        have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
        have hstep : ∑ q ∈ P, ((w p : ℂ) * (w q : ℂ) * e (x p * (h : ℝ))) *
              ∑ k ∈ J, e ((x q + x p) * (k : ℝ)) =
            ∑ q ∈ P, if q + p = n then
              (m : ℂ) * (((w p * w q : ℝ) : ℂ) * e (x p * (h : ℝ))) else 0 := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [horth p hp q hq]
          split_ifs <;> push_cast <;> ring
        rw [hstep]
        by_cases hnp : (n - p).Prime
        · have hnp_mem : n - p ∈ P := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hnp⟩
            have := hp_pr.two_le
            omega
          rw [Finset.sum_eq_single (n - p)]
          · rw [if_pos (by omega)]
          · intro q _ hq_ne
            rw [if_neg (by omega)]
          · intro h_abs
            exact absurd hnp_mem h_abs
        · have hzero : ∀ q ∈ P, ¬ (q + p = n) := by
            intro q hq hqp
            have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
            have : q = n - p := by omega
            exact hnp (this ▸ hq_pr)
          have hsum0 : (∑ q ∈ P, if q + p = n then
              (m : ℂ) * (((w p * w q : ℝ) : ℂ) * e (x p * (h : ℝ))) else 0) = 0 := by
            refine Finset.sum_eq_zero fun q hq => ?_
            rw [if_neg (hzero q hq)]
          rw [hsum0]
          have hw0 : w (n - p) = 0 := by dsimp only [w]; rw [if_neg hnp]
          simp [hw0]
    _ = (m : ℂ) * ∑ p ∈ P, ((w p * w (n - p) : ℝ) : ℂ) * e (x p * (h : ℝ)) := by
        rw [Finset.mul_sum]
