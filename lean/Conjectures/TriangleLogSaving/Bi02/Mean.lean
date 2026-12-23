import Conjectures.TriangleLogSaving.Bi02.Shift

noncomputable section
namespace VariationBI
open scoped Classical
open MeasureTheory Set

/-! Test the shifted integral against a short Dirichlet polynomial. The proof
below uses a quadratic inequality before integrating, avoiding any appeal
to an infinite mean-value formula. -/

def probe (b : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * wave n t

lemma continuous_probe (b : ℕ → ℝ) (N : ℕ) : Continuous (probe b N) := by
  unfold probe wave
  fun_prop

lemma pair_moments (a : ℕ → ℝ) (N : ℕ) (D : ℂ → ℂ) (σ T : ℝ)
    (hc : Continuous (fun t => D (vert σ t))) :
    (∫ t in (0 : ℝ)..T, (D (vert σ t) *
        probe (fun n => a n * (n:ℝ)^σ) N t).re) =
      ∑ n ∈ Finset.Icc 1 N, a n * (moment D σ n T).re := by
  let b := fun n : ℕ => a n * (n:ℝ)^σ
  have hi : IntervalIntegrable (fun t => D (vert σ t) * probe b N t) volume 0 T :=
    (hc.mul (continuous_probe b N)).intervalIntegrable _ _
  have h : (∫ t in (0 : ℝ)..T, D (vert σ t) * probe b N t) =
      ∑ n ∈ Finset.Icc 1 N, (a n : ℂ) * moment D σ n T := by
    simp only [probe, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum (f := fun n t =>
      D (vert σ t) * ((b n : ℂ) * wave n t)) (by
        intro n _
        apply Continuous.intervalIntegrable
        exact hc.mul (continuous_const.mul (by unfold wave; fun_prop)))]
    apply Finset.sum_congr rfl
    intro n hn
    rw [moment, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [cpow_vert_at n (Finset.mem_Icc.mp hn).1, b, Complex.ofReal_mul]
    ring
  calc
    _ = (∫ t in (0 : ℝ)..T, D (vert σ t) * probe b N t).re :=
      intervalIntegral.intervalIntegral_re hi
    _ = _ := by rw [h, Complex.re_sum]; simp

lemma test_upper (a : ℕ → ℝ) (N : ℕ) (D : ℂ → ℂ) (σ T M : ℝ)
    (hN : 1 ≤ N) (hs : 0 < σ) (ht : 0 < T)
    (hc : Continuous (fun t => D (vert σ t)))
    (hb : ∀ t ∈ Set.Icc (0:ℝ) T, ‖D (vert σ t)‖ ≤ M)
    (hg : ∀ b : ℕ → ℝ, (∫ t in (0:ℝ)..T, ‖probe b N t‖^2) ≤
      2 * T * ∑ n ∈ Finset.Icc 1 N, (b n)^2) :
    (∑ n ∈ Finset.Icc 1 N, a n * (moment D σ n T).re) ≤
      2 * T * ((N:ℝ)^σ)^2 * M^2 + (T/4) * ∑ n ∈ Finset.Icc 1 N, (a n)^2 := by
  let b := fun n : ℕ => a n * (n:ℝ)^σ
  let X := ((N:ℝ)^σ)^2
  have hx : 0 < X := by unfold X; positivity
  have hsum : (∑ n ∈ Finset.Icc 1 N, (b n)^2) ≤
      X * ∑ n ∈ Finset.Icc 1 N, (a n)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n hn => ?_)
    unfold b X
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
        hs.le) 2) (sq_nonneg _)
  have henergy := (hg b).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have h1 : Continuous (fun t : ℝ => (D (vert σ t) * probe b N t).re) :=
    Complex.continuous_re.comp (hc.mul (continuous_probe b N))
  have h2 : Continuous (fun t : ℝ => ‖probe b N t‖^2) := (continuous_probe b N).norm.pow 2
  have hu : (∫ t in (0:ℝ)..T, (8 * X) * (D (vert σ t) * probe b N t).re) ≤
      ∫ t in (0:ℝ)..T, 16*X^2*M^2 + ‖probe b N t‖^2 := by
    refine intervalIntegral.integral_mono_on ht.le
      ((continuous_const.mul h1).intervalIntegrable _ _)
      ((continuous_const.add h2).intervalIntegrable _ _) ?_
    intro t h
    have hz : (D (vert σ t) * probe b N t).re ≤ M * ‖probe b N t‖ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb t h) (norm_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hz hx.le, sq_nonneg (4 * X * M - ‖probe b N t‖)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const (h2.intervalIntegrable _ _), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul] at hu
  rw [← pair_moments a N D σ T hc]
  change (∫ t in (0:ℝ)..T, (D (vert σ t) * probe b N t).re) ≤
    2*T*X*M^2 + (T/4) * ∑ n ∈ Finset.Icc 1 N, (a n)^2
  apply le_of_mul_le_mul_left _ (show 0 < 8 * X by positivity)
  linarith only [hu, henergy]

/-- The error in each recovered coefficient is squared before summation.
The choice T = N^6 pays for all N errors, each of size M N^5. -/
lemma test_lower (a : ℕ → ℝ) (N : ℕ) (D : ℂ → ℂ) (σ T M : ℝ)
    (hN : 1 ≤ N) (ht : T = (N:ℝ)^6)
    (herr : ∀ n ∈ Finset.Icc 1 N,
      ‖moment D σ n T - (T:ℂ) * (a n:ℂ)‖ ≤ M * (N:ℝ)^5) :
    (3 * T^2 / 4) * (∑ n ∈ Finset.Icc 1 N, (a n)^2) ≤
      T * (∑ n ∈ Finset.Icc 1 N, a n * (moment D σ n T).re) + T^2 * M^2 := by
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      (3 * T^2 / 4) * (a n)^2 ≤
        T * (a n * (moment D σ n T).re) + (M * (N:ℝ)^5)^2 := by
    have hab := (Complex.abs_re_le_norm _).trans (herr n hn)
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hab
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs] at hsq
    linarith only [hsq, sq_nonneg ((moment D σ n T).re - T * a n / 2)]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hsum
  refine hsum.trans (add_le_add_right ?_ _)
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  rw [ht]
  calc
    _ = (N:ℝ)^11 * M^2 := by ring
    _ ≤ (N:ℝ)^12 * M^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by decide)) (sq_nonneg _)
    _ = _ := by ring

theorem meanBI (a : ℕ → ℝ) (N : ℕ) (D : ℂ → ℂ) (σ T M : ℝ)
    (hN : 1 ≤ N) (hs : 0 < σ) (ht : T = (N:ℝ)^6)
    (hc : Continuous (fun t => D (vert σ t)))
    (hb : ∀ t ∈ Set.Icc (0:ℝ) T, ‖D (vert σ t)‖ ≤ M)
    (hg : ∀ b : ℕ → ℝ, (∫ t in (0:ℝ)..T, ‖probe b N t‖^2) ≤
      2 * T * ∑ n ∈ Finset.Icc 1 N, (b n)^2)
    (herr : ∀ n ∈ Finset.Icc 1 N,
      ‖moment D σ n T - (T:ℂ) * (a n:ℂ)‖ ≤ M * (N:ℝ)^5) :
    (∑ n ∈ Finset.Icc 1 N, (a n)^2) ≤ 6 * ((N:ℝ)^σ)^2 * M^2 := by
  have pt : 0 < T := by rw [ht]; positivity
  have hi := test_upper a N D σ T M hN hs pt hc hb hg
  have lo := test_lower a N D σ T M hN ht herr
  have hx : 1 ≤ ((N:ℝ)^σ)^2 :=
    one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast hN) hs.le)
  have he : T^2*M^2 ≤ T^2*M^2*((N:ℝ)^σ)^2 :=
    le_mul_of_one_le_right (by positivity) hx
  apply le_of_mul_le_mul_left _ (show 0 < T^2 by positivity)
  linarith only [lo, mul_le_mul_of_nonneg_left hi pt.le, he]

end VariationBI
end
