import Mathlib

namespace RoughOddCotangentTailAux

open Real MeasureTheory Set

private noncomputable def P (k : ℕ) (z : ℝ) : ℝ :=
  z ^ k * (Real.cos (z / 2) / Real.sin (z / 2)) ^ 2

private noncomputable def C (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((k - 2) / 2) / (Real.pi * k.factorial) *
    (∫ z in Set.Icc 0 Real.pi, P k z)

private noncomputable def A (j : ℕ) : ℝ :=
  (∫ z in Set.Icc 0 Real.pi, P (2 * j + 6) z) / (Real.pi * (2 * j + 6).factorial)

private lemma P_nonneg (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc 0 Real.pi) : 0 ≤ P k z := by
  unfold P
  exact mul_nonneg (pow_nonneg hz.1 k) (sq_nonneg _)

private lemma integral_P_nonneg (k : ℕ) : 0 ≤ ∫ z in Set.Icc 0 Real.pi, P k z :=
  setIntegral_nonneg measurableSet_Icc (fun _ hz => P_nonneg k hz)

private lemma A_nonneg (j : ℕ) : 0 ≤ A j := by
  unfold A
  exact div_nonneg (integral_P_nonneg _) (by positivity)

private lemma C_eq_sign_mul_A (j : ℕ) : C (2 * j + 6) = (-1 : ℝ) ^ j * A j := by
  unfold C A
  have h1 : (2 * j + 6 - 2) / 2 = j + 2 := by omega
  rw [h1, pow_add]
  norm_num
  ring

private lemma abs_C_eq_A (j : ℕ) : |C (2 * j + 6)| = A j := by
  rw [C_eq_sign_mul_A, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (A_nonneg j)]

private lemma A_succ_le (hInt : ∀ k : ℕ, 6 ≤ k → Even k → IntegrableOn (P k) (Set.Icc 0 Real.pi))
    (j : ℕ) : A (j + 1) ≤ (Real.pi ^ 2 / 56) * A j := by
  have hk_ge : 6 ≤ 2 * j + 6 := by omega
  have hk_even : Even (2 * j + 6) := ⟨j + 3, by omega⟩
  have hk2_ge : 6 ≤ 2 * (j + 1) + 6 := by omega
  have hk2_even : Even (2 * (j + 1) + 6) := ⟨j + 4, by omega⟩
  have h_pt : ∀ z ∈ Set.Icc 0 Real.pi,
      P (2 * (j + 1) + 6) z ≤ Real.pi ^ 2 * P (2 * j + 6) z := by
    intro z hz
    unfold P
    have heq : 2 * (j + 1) + 6 = 2 * j + 6 + 2 := by omega
    rw [heq, pow_add]
    have hsq : z ^ 2 ≤ Real.pi ^ 2 := by nlinarith [hz.1, hz.2]
    have h1 : z ^ (2 * j + 6) * z ^ 2 ≤ Real.pi ^ 2 * z ^ (2 * j + 6) := by
      have := mul_le_mul_of_nonneg_left hsq (pow_nonneg hz.1 (2 * j + 6))
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.cos (z / 2) / Real.sin (z / 2)))
    linarith
  have h_int : ∫ z in Set.Icc 0 Real.pi, P (2 * (j + 1) + 6) z ≤
      Real.pi ^ 2 * ∫ z in Set.Icc 0 Real.pi, P (2 * j + 6) z := by
    calc ∫ z in Set.Icc 0 Real.pi, P (2 * (j + 1) + 6) z
        ≤ ∫ z in Set.Icc 0 Real.pi, Real.pi ^ 2 * P (2 * j + 6) z :=
          setIntegral_mono_on (hInt _ hk2_ge hk2_even)
            ((hInt _ hk_ge hk_even).const_mul (Real.pi ^ 2)) measurableSet_Icc h_pt
      _ = Real.pi ^ 2 * ∫ z in Set.Icc 0 Real.pi, P (2 * j + 6) z :=
          integral_const_mul _ _
  have hfac : ((2 * (j + 1) + 6).factorial : ℝ) ≥ 56 * ((2 * j + 6).factorial : ℝ) := by
    have heq : 2 * (j + 1) + 6 = (2 * j + 6) + 2 := by omega
    rw [heq, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hfac_pos : (0 : ℝ) < (2 * j + 6).factorial := by positivity
    have hmul : (2 * j + 6 + 2 : ℝ) * (2 * j + 6 + 1 : ℝ) ≥ 56 := by
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    nlinarith
  unfold A
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf1 : (0 : ℝ) < (2 * j + 6).factorial := by positivity
  have hf2 : (0 : ℝ) < (2 * (j + 1) + 6).factorial := by positivity
  have hI : 0 ≤ ∫ z in Set.Icc 0 Real.pi, P (2 * j + 6) z := integral_P_nonneg _
  have h1 : (∫ z in Set.Icc 0 Real.pi, P (2 * (j + 1) + 6) z) /
      (Real.pi * (2 * (j + 1) + 6).factorial) ≤
      (Real.pi ^ 2 * ∫ z in Set.Icc 0 Real.pi, P (2 * j + 6) z) /
      (Real.pi * (2 * (j + 1) + 6).factorial) :=
    div_le_div_of_nonneg_right h_int (by positivity)
  have h2 : (Real.pi ^ 2 * ∫ z in Set.Icc 0 Real.pi, P (2 * j + 6) z) /
      (Real.pi * (2 * (j + 1) + 6).factorial) ≤
      (Real.pi ^ 2 * ∫ z in Set.Icc 0 Real.pi, P (2 * j + 6) z) /
      (Real.pi * (56 * (2 * j + 6).factorial)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  calc (∫ z in Set.Icc 0 Real.pi, P (2 * (j + 1) + 6) z) /
          (Real.pi * (2 * (j + 1) + 6).factorial)
      ≤ (Real.pi ^ 2 * ∫ z in Set.Icc 0 Real.pi, P (2 * j + 6) z) /
          (Real.pi * (56 * (2 * j + 6).factorial)) := le_trans h1 h2
    _ = (Real.pi ^ 2 / 56) *
          ((∫ z in Set.Icc 0 Real.pi, P (2 * j + 6) z) /
          (Real.pi * (2 * j + 6).factorial)) := by field_simp

private lemma ratio_lt_one : Real.pi ^ 2 / 56 < 1 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  nlinarith

private lemma A_antitone (hInt : ∀ k : ℕ, 6 ≤ k → Even k → IntegrableOn (P k) (Set.Icc 0 Real.pi))
    (j : ℕ) : A (j + 1) ≤ A j := by
  have h := A_succ_le hInt j
  have hlt : Real.pi ^ 2 / 56 ≤ 1 := ratio_lt_one.le
  nlinarith [A_nonneg j]

private lemma A_le_geom (hInt : ∀ k : ℕ, 6 ≤ k → Even k → IntegrableOn (P k) (Set.Icc 0 Real.pi))
    (j : ℕ) : A j ≤ (Real.pi ^ 2 / 56) ^ j * A 0 := by
  induction j with
  | zero => simp
  | succ n ih =>
    have hstep := A_succ_le hInt n
    have hr : 0 ≤ Real.pi ^ 2 / 56 := by positivity
    calc A (n + 1) ≤ (Real.pi ^ 2 / 56) * A n := hstep
      _ ≤ (Real.pi ^ 2 / 56) * ((Real.pi ^ 2 / 56) ^ n * A 0) :=
          mul_le_mul_of_nonneg_left ih hr
      _ = (Real.pi ^ 2 / 56) ^ (n + 1) * A 0 := by ring

private lemma summable_A (hInt : ∀ k : ℕ, 6 ≤ k → Even k → IntegrableOn (P k) (Set.Icc 0 Real.pi)) :
    Summable A :=
  Summable.of_nonneg_of_le A_nonneg (A_le_geom hInt)
    ((summable_geometric_of_lt_one (by positivity) ratio_lt_one).mul_right (A 0))

private lemma tsum_C_le_three
    (hInt : ∀ k : ℕ, 6 ≤ k → Even k → IntegrableOn (P k) (Set.Icc 0 Real.pi)) :
    (∑' j : ℕ, C (2 * j + 6)) ≤ C 6 + C 8 + C 10 := by
  have hsumA : Summable A := summable_A hInt
  have hsumC : Summable (fun j : ℕ => C (2 * j + 6)) :=
    Summable.of_abs (by simpa [abs_C_eq_A] using hsumA)
  have hsplit := hsumC.sum_add_tsum_nat_add 3
  have hsum3 : (∑ i ∈ Finset.range 3, C (2 * i + 6)) = C 6 + C 8 + C 10 := by
    simp [Finset.sum_range_succ]
  rw [← hsplit, hsum3]
  have htail_nonpos : (∑' i : ℕ, C (2 * (i + 3) + 6)) ≤ 0 := by
    have hEq : (fun i : ℕ => C (2 * (i + 3) + 6)) = (fun i : ℕ => (-1 : ℝ) ^ (i + 3) * A (i + 3)) := by
      ext i
      exact C_eq_sign_mul_A (i + 3)
    rw [hEq]
    have hSumE : Summable (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 3) * A (2 * k + 3)) := by
      have h : Summable (fun k : ℕ => A (2 * k + 3)) :=
        hsumA.comp_injective (fun a b hab => by omega)
      convert h.neg using 1
      ext k
      have : (2 * k + 3 : ℕ) = 2 * (k + 1) + 1 := by omega
      rw [this, pow_add, pow_mul]
      norm_num
    have hSumO : Summable (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1 + 3) * A (2 * k + 1 + 3)) := by
      have h : Summable (fun k : ℕ => A (2 * k + 4)) :=
        hsumA.comp_injective (fun a b hab => by omega)
      convert h using 1
      ext k
      have h1 : 2 * k + 1 + 3 = 2 * (k + 2) := by omega
      rw [h1, pow_mul]
      norm_num
    have hsplit_eo : (∑' i : ℕ, (-1 : ℝ) ^ (i + 3) * A (i + 3)) =
        (∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 3) * A (2 * k + 3)) +
        (∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1 + 3) * A (2 * k + 1 + 3)) :=
      (tsum_even_add_odd (f := fun i : ℕ => (-1 : ℝ) ^ (i + 3) * A (i + 3)) hSumE hSumO).symm
    rw [hsplit_eo]
    have hpair : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 3) * A (2 * k + 3)) +
        (∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1 + 3) * A (2 * k + 1 + 3)) =
        ∑' k : ℕ, ((-1 : ℝ) ^ (2 * k + 3) * A (2 * k + 3) +
          (-1 : ℝ) ^ (2 * k + 1 + 3) * A (2 * k + 1 + 3)) :=
      (hSumE.tsum_add hSumO).symm
    rw [hpair]
    refine tsum_nonpos (fun k => ?_)
    have h1 : 2 * k + 3 = 2 * (k + 1) + 1 := by omega
    have h2 : 2 * k + 1 + 3 = 2 * (k + 2) := by omega
    have hanti : A (2 * (k + 2)) ≤ A (2 * (k + 1) + 1) := by
      have heq : 2 * (k + 2) = (2 * (k + 1) + 1) + 1 := by omega
      rw [heq]
      exact A_antitone hInt _
    rw [h1, h2, pow_add, pow_mul, pow_mul]
    norm_num
    linarith
  linarith

-- Auxiliary functions for proving t * cot t <= 1 - t^2/3 - t^4/45 - 2*t^6/945 on [0, pi/2]

private noncomputable def q (t : ℝ) : ℝ :=
  1 - t ^ 2 / 3 - t ^ 4 / 45 - 2 * t ^ 6 / 945

private noncomputable def g4 (t : ℝ) : ℝ :=
  36 * t * Real.cos t + (153 - 2 * t ^ 2) * Real.sin t

private noncomputable def g3 (t : ℝ) : ℝ :=
  (30 * t ^ 2 + 93) * Real.sin t + (2 * t ^ 3 - 93 * t) * Real.cos t

private noncomputable def g2 (t : ℝ) : ℝ :=
  (2 * t ^ 4 - 27 * t ^ 2 + 147) * Real.sin t + (-22 * t ^ 3 - 147 * t) * Real.cos t

private noncomputable def g1 (t : ℝ) : ℝ :=
  (-12 * t ^ 4 - 84 * t ^ 2 + 315) * Real.sin t +
    (-2 * t ^ 5 - 21 * t ^ 3 - 315 * t) * Real.cos t

private noncomputable def g0 (t : ℝ) : ℝ :=
  (-2 * t ^ 6 - 21 * t ^ 4 - 315 * t ^ 2 + 945) * Real.sin t - 945 * t * Real.cos t

private lemma hasDerivAt_g3 (t : ℝ) : HasDerivAt g3 (t * g4 t) t := by
  unfold g3 g4
  have h1 : HasDerivAt (fun x : ℝ => (30 * x ^ 2 + 93) * Real.sin x)
      ((60 * t) * Real.sin t + (30 * t ^ 2 + 93) * Real.cos t) t := by
    have ha : HasDerivAt (fun x : ℝ => 30 * x ^ 2 + 93) (60 * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul 30).add_const 93
      convert this using 1; ring
    exact ha.mul (Real.hasDerivAt_sin t)
  have h2 : HasDerivAt (fun x : ℝ => (2 * x ^ 3 - 93 * x) * Real.cos x)
      ((6 * t ^ 2 - 93) * Real.cos t + (2 * t ^ 3 - 93 * t) * (-Real.sin t)) t := by
    have ha : HasDerivAt (fun x : ℝ => 2 * x ^ 3 - 93 * x) (6 * t ^ 2 - 93) t := by
      have hsub := ((hasDerivAt_pow 3 t).const_mul 2).sub ((hasDerivAt_id t).const_mul 93)
      convert hsub using 1
      · funext x; simp [id]
      · norm_num; ring
    exact ha.mul (Real.hasDerivAt_cos t)
  convert h1.add h2 using 1
  ring

private lemma hasDerivAt_g2 (t : ℝ) : HasDerivAt g2 (t * g3 t) t := by
  unfold g2 g3
  have h1 : HasDerivAt (fun x : ℝ => (2 * x ^ 4 - 27 * x ^ 2 + 147) * Real.sin x)
      ((8 * t ^ 3 - 54 * t) * Real.sin t + (2 * t ^ 4 - 27 * t ^ 2 + 147) * Real.cos t) t := by
    have ha : HasDerivAt (fun x : ℝ => 2 * x ^ 4 - 27 * x ^ 2 + 147) (8 * t ^ 3 - 54 * t) t := by
      have := (((hasDerivAt_pow 4 t).const_mul 2).sub ((hasDerivAt_pow 2 t).const_mul 27)).add_const 147
      convert this using 1; ring
    exact ha.mul (Real.hasDerivAt_sin t)
  have h2 : HasDerivAt (fun x : ℝ => (-22 * x ^ 3 - 147 * x) * Real.cos x)
      ((-66 * t ^ 2 - 147) * Real.cos t + (-22 * t ^ 3 - 147 * t) * (-Real.sin t)) t := by
    have ha : HasDerivAt (fun x : ℝ => -22 * x ^ 3 - 147 * x) (-66 * t ^ 2 - 147) t := by
      have hsub := ((hasDerivAt_pow 3 t).const_mul (-22)).sub ((hasDerivAt_id t).const_mul 147)
      convert hsub using 1
      · funext x; simp [id]
      · norm_num; ring
    exact ha.mul (Real.hasDerivAt_cos t)
  convert h1.add h2 using 1
  ring

private lemma hasDerivAt_g1 (t : ℝ) : HasDerivAt g1 (t * g2 t) t := by
  unfold g1 g2
  have h1 : HasDerivAt (fun x : ℝ => (-12 * x ^ 4 - 84 * x ^ 2 + 315) * Real.sin x)
      ((-48 * t ^ 3 - 168 * t) * Real.sin t + (-12 * t ^ 4 - 84 * t ^ 2 + 315) * Real.cos t) t := by
    have ha : HasDerivAt (fun x : ℝ => -12 * x ^ 4 - 84 * x ^ 2 + 315) (-48 * t ^ 3 - 168 * t) t := by
      have := (((hasDerivAt_pow 4 t).const_mul (-12)).sub ((hasDerivAt_pow 2 t).const_mul 84)).add_const 315
      convert this using 1; ring
    exact ha.mul (Real.hasDerivAt_sin t)
  have h2 : HasDerivAt (fun x : ℝ => (-2 * x ^ 5 - 21 * x ^ 3 - 315 * x) * Real.cos x)
      ((-10 * t ^ 4 - 63 * t ^ 2 - 315) * Real.cos t +
        (-2 * t ^ 5 - 21 * t ^ 3 - 315 * t) * (-Real.sin t)) t := by
    have ha : HasDerivAt (fun x : ℝ => -2 * x ^ 5 - 21 * x ^ 3 - 315 * x)
        (-10 * t ^ 4 - 63 * t ^ 2 - 315) t := by
      have hsub := (((hasDerivAt_pow 5 t).const_mul (-2)).sub ((hasDerivAt_pow 3 t).const_mul 21)).sub
        ((hasDerivAt_id t).const_mul 315)
      convert hsub using 1
      · funext x; simp [id]
      · norm_num; ring
    exact ha.mul (Real.hasDerivAt_cos t)
  convert h1.add h2 using 1
  ring

private lemma hasDerivAt_g0 (t : ℝ) : HasDerivAt g0 (t * g1 t) t := by
  unfold g0 g1
  have h1 : HasDerivAt (fun x : ℝ => (-2 * x ^ 6 - 21 * x ^ 4 - 315 * x ^ 2 + 945) * Real.sin x)
      ((-12 * t ^ 5 - 84 * t ^ 3 - 630 * t) * Real.sin t +
        (-2 * t ^ 6 - 21 * t ^ 4 - 315 * t ^ 2 + 945) * Real.cos t) t := by
    have ha : HasDerivAt (fun x : ℝ => -2 * x ^ 6 - 21 * x ^ 4 - 315 * x ^ 2 + 945)
        (-12 * t ^ 5 - 84 * t ^ 3 - 630 * t) t := by
      have := ((((hasDerivAt_pow 6 t).const_mul (-2)).sub ((hasDerivAt_pow 4 t).const_mul 21)).sub
        ((hasDerivAt_pow 2 t).const_mul 315)).add_const 945
      convert this using 1; ring
    exact ha.mul (Real.hasDerivAt_sin t)
  have h2 : HasDerivAt (fun x : ℝ => 945 * x * Real.cos x)
      (945 * Real.cos t + 945 * t * (-Real.sin t)) t := by
    have ha : HasDerivAt (fun x : ℝ => 945 * x) 945 t := by
      simpa using (hasDerivAt_id t).const_mul 945
    exact ha.mul (Real.hasDerivAt_cos t)
  convert h1.sub h2 using 1
  ring

private lemma nonneg_of_deriv_nonneg {f g : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hderiv : ∀ t, HasDerivAt f (t * g t) t)
    (hg : ∀ t ∈ Set.Icc 0 (Real.pi / 2), 0 ≤ g t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) : 0 ≤ f t := by
  have hdiff : ∀ x, DifferentiableAt ℝ f x := fun x => (hderiv x).differentiableAt
  have hmono : MonotoneOn f (Set.Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
    · exact (continuous_iff_continuousAt.mpr fun x => (hdiff x).continuousAt).continuousOn
    · exact fun x _ => (hdiff x).differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc 0 (Real.pi / 2) := interior_subset hx
      rw [(hderiv x).deriv]
      exact mul_nonneg hx'.1 (hg x hx')
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  simpa [hf0] using hmono h0 ht ht.1

private lemma g4_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) : 0 ≤ g4 t := by
  unfold g4
  have hsin : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hcos : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hcoef : 0 ≤ 153 - 2 * t ^ 2 := by nlinarith [ht.1, ht.2]
  nlinarith [ht.1]

private lemma g0_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) : 0 ≤ g0 t := by
  have hg3 : ∀ x ∈ Set.Icc 0 (Real.pi / 2), 0 ≤ g3 x :=
    fun _ hx => nonneg_of_deriv_nonneg (by simp [g3]) hasDerivAt_g3 (fun _ hy => g4_nonneg hy) hx
  have hg2 : ∀ x ∈ Set.Icc 0 (Real.pi / 2), 0 ≤ g2 x :=
    fun _ hx => nonneg_of_deriv_nonneg (by simp [g2]) hasDerivAt_g2 hg3 hx
  have hg1 : ∀ x ∈ Set.Icc 0 (Real.pi / 2), 0 ≤ g1 x :=
    fun _ hx => nonneg_of_deriv_nonneg (by simp [g1]) hasDerivAt_g1 hg2 hx
  exact nonneg_of_deriv_nonneg (by simp [g0]) hasDerivAt_g0 hg1 ht

private lemma t_mul_cot_le_q {t : ℝ} (ht : t ∈ Set.Ioc 0 (Real.pi / 2)) :
    t * (Real.cos t / Real.sin t) ≤ q t := by
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hg : 0 ≤ g0 t := g0_nonneg ⟨ht.1.le, ht.2⟩
  unfold g0 at hg
  unfold q
  have hmul : t * Real.cos t ≤ Real.sin t * (1 - t ^ 2 / 3 - t ^ 4 / 45 - 2 * t ^ 6 / 945) := by
    linarith
  have hdiv : (t * Real.cos t) / Real.sin t ≤ 1 - t ^ 2 / 3 - t ^ 4 / 45 - 2 * t ^ 6 / 945 := by
    rw [div_le_iff₀ hsin]
    linarith
  linarith [mul_div_assoc t (Real.cos t) (Real.sin t)]

private noncomputable def upperPoly (z : ℝ) : ℝ :=
  4 * (z ^ 4 / (Nat.factorial 6 : ℝ) - z ^ 6 / (Nat.factorial 8 : ℝ) +
    z ^ 8 / (Nat.factorial 10 : ℝ)) * (q (z / 2)) ^ 2

private lemma upperPoly_eq (z : ℝ) :
    upperPoly z =
      z ^ 4 / 180 - 31 / 30240 * z ^ 6 + 37 / 907200 * z ^ 8 + 1 / 3110400 * z ^ 10 +
      1 / 33868800 * z ^ 12 - 1 / 21946982400 * z ^ 14 + 17 / 3292047360000 * z ^ 16 -
      1 / 138265989120000 * z ^ 18 + 1 / 829595934720000 * z ^ 20 := by
  unfold upperPoly q
  norm_num [Nat.factorial]
  ring

private noncomputable def upperAnti (z : ℝ) : ℝ :=
  z ^ 5 / 900 - 31 / 211680 * z ^ 7 + 37 / 8164800 * z ^ 9 + 1 / 34214400 * z ^ 11 +
  1 / 440294400 * z ^ 13 - 1 / 329204736000 * z ^ 15 + 1 / 3292047360000 * z ^ 17 -
  1 / 2627053793280000 * z ^ 19 + 1 / 17421514629120000 * z ^ 21

private lemma hasDerivAt_upperAnti (z : ℝ) : HasDerivAt upperAnti (upperPoly z) z := by
  rw [upperPoly_eq]
  unfold upperAnti
  have h5 := (hasDerivAt_pow 5 z).div_const (900 : ℝ)
  have h7 := (hasDerivAt_pow 7 z).const_mul ((31 : ℝ) / 211680)
  have h9 := (hasDerivAt_pow 9 z).const_mul ((37 : ℝ) / 8164800)
  have h11 := (hasDerivAt_pow 11 z).const_mul ((1 : ℝ) / 34214400)
  have h13 := (hasDerivAt_pow 13 z).const_mul ((1 : ℝ) / 440294400)
  have h15 := (hasDerivAt_pow 15 z).const_mul ((1 : ℝ) / 329204736000)
  have h17 := (hasDerivAt_pow 17 z).const_mul ((1 : ℝ) / 3292047360000)
  have h19 := (hasDerivAt_pow 19 z).const_mul ((1 : ℝ) / 2627053793280000)
  have h21 := (hasDerivAt_pow 21 z).const_mul ((1 : ℝ) / 17421514629120000)
  convert (((((((h5.sub h7).add h9).add h11).add h13).sub h15).add h17).sub h19).add h21 using 1
  ring

private lemma three_term_integrand_le {z : ℝ} (hz : z ∈ Set.Icc 0 Real.pi) :
    (1 / (Real.pi * (Nat.factorial 6 : ℝ)) * P 6 z -
      1 / (Real.pi * (Nat.factorial 8 : ℝ)) * P 8 z +
      1 / (Real.pi * (Nat.factorial 10 : ℝ)) * P 10 z) ≤
      (1 / Real.pi) * upperPoly z := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfactor :
      1 / (Real.pi * (Nat.factorial 6 : ℝ)) * P 6 z -
        1 / (Real.pi * (Nat.factorial 8 : ℝ)) * P 8 z +
        1 / (Real.pi * (Nat.factorial 10 : ℝ)) * P 10 z =
      (1 / Real.pi) * ((z ^ 6 / (Nat.factorial 6 : ℝ) - z ^ 8 / (Nat.factorial 8 : ℝ) +
        z ^ 10 / (Nat.factorial 10 : ℝ)) * (Real.cos (z / 2) / Real.sin (z / 2)) ^ 2) := by
    unfold P
    ring
  rw [hfactor]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold upperPoly
  rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
  · simp
  · have ht : z / 2 ∈ Set.Ioc 0 (Real.pi / 2) := ⟨by linarith, by linarith [hz.2]⟩
    have hcot_nonneg : 0 ≤ (z / 2) * (Real.cos (z / 2) / Real.sin (z / 2)) := by
      have hsin : 0 < Real.sin (z / 2) :=
        Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
      have hcos : 0 ≤ Real.cos (z / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      exact mul_nonneg ht.1.le (div_nonneg hcos hsin.le)
    have hcot_le : (z / 2) * (Real.cos (z / 2) / Real.sin (z / 2)) ≤ q (z / 2) :=
      t_mul_cot_le_q ht
    have hsq : ((z / 2) * (Real.cos (z / 2) / Real.sin (z / 2))) ^ 2 ≤ (q (z / 2)) ^ 2 := by
      nlinarith
    have hpoly_nonneg : 0 ≤ z ^ 4 / (Nat.factorial 6 : ℝ) - z ^ 6 / (Nat.factorial 8 : ℝ) +
        z ^ 8 / (Nat.factorial 10 : ℝ) := by
      have hz2 : z ^ 2 ≤ 16 := by nlinarith [hz.1, hz.2, Real.pi_lt_four]
      have hz4 : 0 ≤ z ^ 4 := by positivity
      have hz8 : 0 ≤ z ^ 8 := by positivity
      norm_num [Nat.factorial]
      nlinarith
    have hmul : 4 * (z ^ 4 / (Nat.factorial 6 : ℝ) - z ^ 6 / (Nat.factorial 8 : ℝ) +
        z ^ 8 / (Nat.factorial 10 : ℝ)) *
        ((z / 2) * (Real.cos (z / 2) / Real.sin (z / 2))) ^ 2 ≤
      4 * (z ^ 4 / (Nat.factorial 6 : ℝ) - z ^ 6 / (Nat.factorial 8 : ℝ) +
        z ^ 8 / (Nat.factorial 10 : ℝ)) * (q (z / 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by linarith)
    have hlhs : (z ^ 6 / (Nat.factorial 6 : ℝ) - z ^ 8 / (Nat.factorial 8 : ℝ) +
        z ^ 10 / (Nat.factorial 10 : ℝ)) * (Real.cos (z / 2) / Real.sin (z / 2)) ^ 2 =
      4 * (z ^ 4 / (Nat.factorial 6 : ℝ) - z ^ 6 / (Nat.factorial 8 : ℝ) +
        z ^ 8 / (Nat.factorial 10 : ℝ)) *
        ((z / 2) * (Real.cos (z / 2) / Real.sin (z / 2))) ^ 2 := by ring
    linarith

private lemma integral_upperPoly_div_pi_le :
    (1 / Real.pi) * (∫ z in Set.Icc 0 Real.pi, upperPoly z) ≤ 0.0153 := by
  have hcont : Continuous upperPoly := by
    have : upperPoly = fun z =>
        z ^ 4 / 180 - 31 / 30240 * z ^ 6 + 37 / 907200 * z ^ 8 + 1 / 3110400 * z ^ 10 +
        1 / 33868800 * z ^ 12 - 1 / 21946982400 * z ^ 14 + 17 / 3292047360000 * z ^ 16 -
        1 / 138265989120000 * z ^ 18 + 1 / 829595934720000 * z ^ 20 := funext upperPoly_eq
    rw [this]
    fun_prop
  have heval : ∫ z in Set.Icc 0 Real.pi, upperPoly z = upperAnti Real.pi := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_upperAnti x) (hcont.intervalIntegrable 0 Real.pi)
    have h0 : upperAnti 0 = 0 := by unfold upperAnti; norm_num
    rw [h, h0, sub_zero]
  rw [heval]
  have hpi_gt : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_lt : Real.pi < (3.1416 : ℝ) := by linarith [Real.pi_lt_d6]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpow_lo : ∀ n : ℕ, (3.14159 : ℝ) ^ n ≤ Real.pi ^ n :=
    fun n => pow_le_pow_left₀ (by norm_num) hpi_gt.le n
  have hpow_hi : ∀ n : ℕ, Real.pi ^ n ≤ (3.1416 : ℝ) ^ n :=
    fun n => pow_le_pow_left₀ hpi_pos.le hpi_lt.le n
  have h_div_eq : (1 / Real.pi) * upperAnti Real.pi =
      Real.pi ^ 4 / 900 - 31 / 211680 * Real.pi ^ 6 + 37 / 8164800 * Real.pi ^ 8 +
      1 / 34214400 * Real.pi ^ 10 + 1 / 440294400 * Real.pi ^ 12 -
      1 / 329204736000 * Real.pi ^ 14 + 1 / 3292047360000 * Real.pi ^ 16 -
      1 / 2627053793280000 * Real.pi ^ 18 + 1 / 17421514629120000 * Real.pi ^ 20 := by
    unfold upperAnti
    field_simp
  rw [h_div_eq]
  have h4 := hpow_hi 4
  have h6 := hpow_lo 6
  have h8 := hpow_hi 8
  have h10 := hpow_hi 10
  have h12 := hpow_hi 12
  have h14 := hpow_lo 14
  have h16 := hpow_hi 16
  have h18 := hpow_lo 18
  have h20 := hpow_hi 20
  have hbound :
      (3.1416 : ℝ) ^ 4 / 900 - 31 / 211680 * (3.14159 : ℝ) ^ 6 + 37 / 8164800 * (3.1416 : ℝ) ^ 8 +
      1 / 34214400 * (3.1416 : ℝ) ^ 10 + 1 / 440294400 * (3.1416 : ℝ) ^ 12 -
      1 / 329204736000 * (3.14159 : ℝ) ^ 14 + 1 / 3292047360000 * (3.1416 : ℝ) ^ 16 -
      1 / 2627053793280000 * (3.14159 : ℝ) ^ 18 + 1 / 17421514629120000 * (3.1416 : ℝ) ^ 20 ≤
      0.0153 := by norm_num
  linarith

private lemma three_term_sum_le
    (hInt : ∀ k : ℕ, 6 ≤ k → Even k → IntegrableOn (P k) (Set.Icc 0 Real.pi)) :
    C 6 + C 8 + C 10 ≤ 0.0153 := by
  have hC6 : C 6 = 1 / (Real.pi * (Nat.factorial 6 : ℝ)) * ∫ z in Set.Icc 0 Real.pi, P 6 z := by
    unfold C; norm_num
  have hC8 : C 8 = -(1 / (Real.pi * (Nat.factorial 8 : ℝ)) * ∫ z in Set.Icc 0 Real.pi, P 8 z) := by
    unfold C; norm_num; ring
  have hC10 : C 10 = 1 / (Real.pi * (Nat.factorial 10 : ℝ)) * ∫ z in Set.Icc 0 Real.pi, P 10 z := by
    unfold C; norm_num
  have hI6 : IntegrableOn (P 6) (Set.Icc 0 Real.pi) := hInt 6 (by omega) ⟨3, by omega⟩
  have hI8 : IntegrableOn (P 8) (Set.Icc 0 Real.pi) := hInt 8 (by omega) ⟨4, by omega⟩
  have hI10 : IntegrableOn (P 10) (Set.Icc 0 Real.pi) := hInt 10 (by omega) ⟨5, by omega⟩
  have hcomb : C 6 + C 8 + C 10 = ∫ z in Set.Icc 0 Real.pi,
      (1 / (Real.pi * (Nat.factorial 6 : ℝ)) * P 6 z -
        1 / (Real.pi * (Nat.factorial 8 : ℝ)) * P 8 z +
        1 / (Real.pi * (Nat.factorial 10 : ℝ)) * P 10 z) := by
    rw [hC6, hC8, hC10]
    have hsubI : IntegrableOn (fun x =>
        1 / (Real.pi * (Nat.factorial 6 : ℝ)) * P 6 x -
          1 / (Real.pi * (Nat.factorial 8 : ℝ)) * P 8 x) (Set.Icc 0 Real.pi) :=
      (hI6.const_mul _).sub (hI8.const_mul _)
    have h1 := integral_sub (hI6.const_mul (1 / (Real.pi * (Nat.factorial 6 : ℝ))))
      (hI8.const_mul (1 / (Real.pi * (Nat.factorial 8 : ℝ))))
    have h2 := integral_add hsubI (hI10.const_mul (1 / (Real.pi * (Nat.factorial 10 : ℝ))))
    have hadd_eq : (∫ z in Set.Icc 0 Real.pi,
        (1 / (Real.pi * (Nat.factorial 6 : ℝ)) * P 6 z -
          1 / (Real.pi * (Nat.factorial 8 : ℝ)) * P 8 z +
          1 / (Real.pi * (Nat.factorial 10 : ℝ)) * P 10 z)) =
        (∫ z in Set.Icc 0 Real.pi,
          (1 / (Real.pi * (Nat.factorial 6 : ℝ)) * P 6 z -
            1 / (Real.pi * (Nat.factorial 8 : ℝ)) * P 8 z)) +
        ∫ z in Set.Icc 0 Real.pi, 1 / (Real.pi * (Nat.factorial 10 : ℝ)) * P 10 z := h2
    rw [hadd_eq, h1, integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hI_lhs : IntegrableOn (fun z =>
      1 / (Real.pi * (Nat.factorial 6 : ℝ)) * P 6 z -
        1 / (Real.pi * (Nat.factorial 8 : ℝ)) * P 8 z +
        1 / (Real.pi * (Nat.factorial 10 : ℝ)) * P 10 z) (Set.Icc 0 Real.pi) :=
    ((hI6.const_mul _).sub (hI8.const_mul _)).add (hI10.const_mul _)
  have hI_rhs : IntegrableOn (fun z => (1 / Real.pi) * upperPoly z) (Set.Icc 0 Real.pi) := by
    have hcont : Continuous (fun z => (1 / Real.pi) * upperPoly z) := by
      have : upperPoly = fun z =>
          z ^ 4 / 180 - 31 / 30240 * z ^ 6 + 37 / 907200 * z ^ 8 + 1 / 3110400 * z ^ 10 +
          1 / 33868800 * z ^ 12 - 1 / 21946982400 * z ^ 14 + 17 / 3292047360000 * z ^ 16 -
          1 / 138265989120000 * z ^ 18 + 1 / 829595934720000 * z ^ 20 := funext upperPoly_eq
      rw [this]
      fun_prop
    exact hcont.continuousOn.integrableOn_Icc
  calc C 6 + C 8 + C 10
      = ∫ z in Set.Icc 0 Real.pi,
          (1 / (Real.pi * (Nat.factorial 6 : ℝ)) * P 6 z -
            1 / (Real.pi * (Nat.factorial 8 : ℝ)) * P 8 z +
            1 / (Real.pi * (Nat.factorial 10 : ℝ)) * P 10 z) := hcomb
    _ ≤ ∫ z in Set.Icc 0 Real.pi, (1 / Real.pi) * upperPoly z :=
        setIntegral_mono_on hI_lhs hI_rhs measurableSet_Icc (fun _ hz => three_term_integrand_le hz)
    _ = (1 / Real.pi) * ∫ z in Set.Icc 0 Real.pi, upperPoly z := integral_const_mul _ _
    _ ≤ 0.0153 := integral_upperPoly_div_pi_le

end RoughOddCotangentTailAux

theorem Conjectures.Goldbach.RoughOddCotangentTail : (by
  classical
  exact
    let P := fun (k : ℕ) (z : ℝ) => z^k * (Real.cos (z/2) / Real.sin (z/2))^2
    let C := fun k : ℕ => (-1:ℝ)^((k-2)/2) / (Real.pi*k.factorial) *
      (∫ z in Set.Icc 0 Real.pi, P k z)
    (∀ k : ℕ, 6 ≤ k → Even k → MeasureTheory.IntegrableOn (P k) (Set.Icc 0 Real.pi)) →
      Summable (fun j : ℕ => |C (2*j+6)|) ∧ (∑' j : ℕ, C (2*j+6)) ≤ 0.0153) := by
  dsimp only
  intro hInt
  constructor
  · exact (RoughOddCotangentTailAux.summable_A hInt).congr
      (fun j => (RoughOddCotangentTailAux.abs_C_eq_A j).symm)
  · exact le_trans
      (RoughOddCotangentTailAux.tsum_C_le_three hInt)
      (RoughOddCotangentTailAux.three_term_sum_le hInt)
