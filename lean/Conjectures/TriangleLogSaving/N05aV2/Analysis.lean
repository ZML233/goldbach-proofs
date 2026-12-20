import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger.Goldbach.TwistedMangoldtContour
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowSpectralAssembly
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowAdditiveTransfer

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.TwistedMangoldtContour (v0.2.0).
Adapted for Goldbach Proofs.
-/

-- Modified to retain the triangular kernel in the contour integral.
namespace NA5
noncomputable section
open scoped BigOperators Topology Interval
open Complex Real Set Filter MeasureTheory ArithmeticFunction DirichletCharacter
open GoldbachDensityProgression GoldbachDensity FrontierTwist
def K (x : ℝ) (s : ℂ) := (x:ℂ)^(s+1)/(s*(s+1))
private theorem norm_phase (t : ℝ) (n : ℕ) : ‖phase t n‖ = 1 := by unfold phase; exact Complex.norm_exp_ofReal_mul_I _
def shiftedTriangularTwist {d : ℕ}
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1),
    ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t n * ((N : ℂ) - n)

private theorem one_div_cpow_neg_mul {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) * ((1 / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ (s + 1) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h1x : ((1 / x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (one_div_pos.mpr hx).ne'
  have hlog : Complex.log ((1 / x : ℝ) : ℂ) = -Complex.log (x : ℂ) := by
    rw [← Complex.ofReal_log (one_div_pos.mpr hx).le, ← Complex.ofReal_log hx.le,
      one_div, Real.log_inv, Complex.ofReal_neg]
  have hpow : ((1 / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero h1x, Complex.cpow_def_of_ne_zero hx0, hlog]
    congr 1
    ring
  rw [hpow, Complex.cpow_add _ _ hx0, Complex.cpow_one, mul_comm]

private theorem inv_line_norm_bound (τ : ℝ) :
    1 + τ ^ 2 ≤ ‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖ := by
  let s : ℂ := (2 : ℂ) + (τ : ℂ) * Complex.I
  have h1 : ‖s‖ ^ 2 = 2 * 2 + τ * τ := by
    simpa [s, Complex.normSq_apply] using Complex.sq_norm s
  have h2 : ‖s + 1‖ ^ 2 = (2 + 1) * (2 + 1) + τ * τ := by
    simpa [s, Complex.normSq_apply] using Complex.sq_norm (s + 1)
  have hn : ‖s‖ ≤ ‖s + 1‖ := by nlinarith [norm_nonneg (s + 1)]
  nlinarith [mul_le_mul_of_nonneg_left hn (norm_nonneg s)]

private theorem shifted_perron_term_integrable {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun τ : ℝ =>
      negLogL ψ (verticalPoint 2 (τ + t)) *
        ((x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
          (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)))) := by
  have hcont : Continuous (fun τ : ℝ =>
      negLogL ψ (verticalPoint 2 (τ + t)) *
        ((x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
          (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)))) := by
    have h1 : Continuous (fun τ : ℝ => negLogL ψ (verticalPoint 2 (τ + t))) :=
      (negLogL_continuous_right ψ).comp (continuous_id.add continuous_const)
    have h2 : Continuous (fun τ : ℝ => (x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hx.ne'))
    have h3 : Continuous (fun τ : ℝ =>
        ((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)) := by
      fun_prop
    have hne : ∀ τ : ℝ,
        ((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) ≠ 0 := by
      intro τ
      apply mul_ne_zero
      · intro h
        have := congrArg Complex.re h
        norm_num at this
      · intro h
        have := congrArg Complex.re h
        norm_num at this
    exact h1.mul (h2.div h3 hne)
  apply (integrable_inv_one_add_sq.const_mul (rightLineBound * x ^ (3 : ℝ))).mono'
    hcont.aestronglyMeasurable
  apply Eventually.of_forall
  intro τ
  have hre : (verticalPoint 2 (τ + t)).re = 2 := by simp [verticalPoint]
  have hL : ‖negLogL ψ (verticalPoint 2 (τ + t))‖ ≤ rightLineBound :=
    negLogL_bound_right ψ hre
  have hpow : ‖(x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)‖ = x ^ (3 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    norm_num
  have hden : 1 + τ ^ 2 ≤ ‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖ :=
    inv_line_norm_bound τ
  rw [norm_mul, norm_div, norm_mul, hpow]
  have hinv :
      x ^ (3 : ℝ) / (‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖) ≤
        x ^ (3 : ℝ) * (1 + τ ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by positivity)
  calc
    ‖negLogL ψ (verticalPoint 2 (τ + t))‖ *
        (x ^ (3 : ℝ) / (‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖))
        ≤ rightLineBound * (x ^ (3 : ℝ) * (1 + τ ^ 2)⁻¹) :=
      mul_le_mul hL hinv (by positivity) rightLineBound_nonneg
    _ = rightLineBound * x ^ (3 : ℝ) * (1 + τ ^ 2)⁻¹ := by ring

private theorem shiftedTriangularTwist_eq_integral {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) (hN : 0 < N) :
    shiftedTriangularTwist ψ t N =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ τ : ℝ,
          negLogL ψ (verticalPoint 2 (τ + t)) *
            (((N : ℝ) : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
              (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) := by
  let a (n : ℕ) : ℂ := ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t n
  have ha₀ : a 0 = 0 := by simp [a]
  have ha : LSeriesSummable a 2 := by
    have hbase := (LSeriesSummable_twist_vonMangoldt ψ (s := 2) (by norm_num)).norm
    apply Summable.of_norm
    refine hbase.congr fun n => ?_
    simp only [LSeries.norm_term_eq, Pi.mul_apply, a, norm_mul, norm_phase, mul_one]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLs (τ : ℝ) :
      LSeries a ((2 : ℂ) + (τ : ℂ) * Complex.I) =
        negLogL ψ (verticalPoint 2 (τ + t)) := by
    have hterm (n : ℕ) :
        LSeries.term a ((2 : ℂ) + (τ : ℂ) * Complex.I) n =
          LSeries.term ((fun k : ℕ => ψ (k : ZMod d)) * (fun k : ℕ => (vonMangoldt k : ℂ)))
            (verticalPoint 2 (τ + t)) n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0]
        dsimp only [a, Pi.mul_apply, verticalPoint]
        rw [phase_eq_cpow t hn1]
        have hexp : ((2 : ℝ) : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I =
            ((2 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I := by
          push_cast
          ring
        have hpow : (n : ℂ) ^ (((2 : ℝ) : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) =
            (n : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * Complex.I) * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
          rw [hexp, Complex.cpow_add _ _ hnc]
        rw [hpow,
          show -(t : ℂ) * Complex.I = -((t : ℂ) * Complex.I) by ring,
          Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
    have hsum :
        LSeries a ((2 : ℂ) + (τ : ℂ) * Complex.I) =
          LSeries ((fun k : ℕ => ψ (k : ZMod d)) * (fun k : ℕ => (vonMangoldt k : ℂ)))
            (verticalPoint 2 (τ + t)) := by
      unfold LSeries
      exact tsum_congr hterm
    have hre : 1 < (verticalPoint 2 (τ + t)).re := by
      simp [verticalPoint]
    rw [hsum, LSeries_twist_vonMangoldt_eq ψ hre,
      ← deriv_LFunction_eq_deriv_LSeries ψ hre, ← LFunction_eq_LSeries ψ hre]
    rfl
  have hperron := smoothed_lseries_perron a ha₀ ha (one_div_pos.mpr hNpos)
  have htsum :
      (∑' n : ℕ, a n * perronWeight ((n : ℝ) * (1 / (N : ℝ)))) =
        ∑ n ∈ Finset.Icc 1 N, a n * (1 - (n : ℂ) / (N : ℂ)) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn => ?_)]
    · apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hnp, hnf⟩ := Finset.mem_Icc.mp hn
      have hnℝ : 0 < (n : ℝ) := Nat.cast_pos.mpr hnp
      have hnx : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnf
      have hm : (n : ℝ) * (1 / (N : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 := by
        rw [mul_one_div]
        exact ⟨div_pos hnℝ hNpos, (div_le_one hNpos).mpr hnx⟩
      rw [perronWeight, Set.indicator_of_mem hm]
      simp only [mul_one_div, Complex.ofReal_div, Complex.ofReal_natCast]
    · by_cases hz : n = 0
      · simp [hz, ha₀]
      · have hn' : N < n := by
          by_contra! h
          exact hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hz, h⟩)
        have hx : (N : ℝ) < (n : ℝ) := by exact_mod_cast hn'
        have hm : (n : ℝ) * (1 / (N : ℝ)) ∉ Set.Ioc (0 : ℝ) 1 := by
          intro h
          rw [mul_one_div] at h
          exact (not_le.mpr hx) ((div_le_one hNpos).mp h.2)
        rw [perronWeight, Set.indicator_of_notMem hm, mul_zero]
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have htri : shiftedTriangularTwist ψ t N =
      (N : ℂ) * mellinInv 2 (fun s => LSeries a s * (1 / (s * (s + 1)))) (1 / (N : ℝ)) := by
    rw [hperron, htsum, Finset.mul_sum]
    calc
      shiftedTriangularTwist ψ t N = ∑ n ∈ Finset.Icc 1 N, a n * ((N : ℂ) - n) := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega)]
        simp [shiftedTriangularTwist, a]
      _ = ∑ n ∈ Finset.Icc 1 N, (N : ℂ) * (a n * (1 - (n : ℂ) / (N : ℂ))) := by
        apply Finset.sum_congr rfl
        intro n _
        field_simp [hNne]
  rw [htri]
  unfold mellinInv
  rw [mul_smul_comm]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro τ
  simp only [Complex.ofReal_ofNat, smul_eq_mul, hLs τ]
  have hcp := one_div_cpow_neg_mul hNpos ((2 : ℂ) + (τ : ℂ) * Complex.I)
  rw [Complex.ofReal_natCast]
  calc
    (N : ℂ) *
        (((1 / (N : ℝ) : ℝ) : ℂ) ^ (-((2 : ℂ) + (τ : ℂ) * Complex.I)) *
          (negLogL ψ (verticalPoint 2 (τ + t)) *
            (1 / (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)))))
        = negLogL ψ (verticalPoint 2 (τ + t)) *
            (((N : ℂ) * ((1 / (N : ℝ) : ℝ) : ℂ) ^ (-((2 : ℂ) + (τ : ℂ) * Complex.I))) /
              (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) := by
      ring
    _ = negLogL ψ (verticalPoint 2 (τ + t)) *
          ((N : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
            (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) := by
      rw [← Complex.ofReal_natCast, hcp, Complex.ofReal_natCast]

theorem triangle_right {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) (hN : 0 < N) :
    let F : ℂ → ℂ := fun s => -logDeriv ψ.LFunction s * K (N : ℝ) (s - (t : ℂ) * Complex.I)
    Integrable (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * Complex.I)) ∧
      shiftedTriangularTwist ψ t N =
        (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I) := by
  intro F
  have hi := shifted_perron_term_integrable ψ t (Nat.cast_pos.mpr hN)
  have he (τ : ℝ) : F (2 + ((τ+t:ℝ):ℂ)*I) =
      negLogL ψ (verticalPoint 2 (τ + t)) * K (N:ℝ) (2+(τ:ℂ)*I) := by
    have hneg : -logDeriv ψ.LFunction ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) =
        negLogL ψ (verticalPoint 2 (τ + t)) := by
      simp [logDeriv_apply, negLogL, verticalPoint, neg_div]
    dsimp only [F]
    rw [hneg]
    congr 2
    push_cast
    ring
  have hj : Integrable (fun τ : ℝ => F (2 + ((τ+t:ℝ):ℂ)*I)) :=
    hi.congr (Eventually.of_forall fun τ => (he τ).symm)
  refine ⟨(hj.comp_sub_right t).congr (Eventually.of_forall fun y => by simp), ?_⟩
  rw [shiftedTriangularTwist_eq_integral ψ t N hN,
    ← integral_add_right_eq_self (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * I)) t]
  exact congrArg _ (integral_congr_ae (Eventually.of_forall fun τ => (he τ).symm))
private theorem inv_sq_integral_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ z : ℝ in Set.Ioi a, ((z ^ 2)⁻¹ : ℝ)) = a⁻¹ := by
  have heq : ∀ z ∈ Set.Ioi a, ((z ^ 2)⁻¹ : ℝ) = z ^ (-2 : ℝ) := by
    intro z hz
    have hz0 : 0 < z := ha.trans hz
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hz0.le, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha]
  norm_num
  rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_one]

private theorem inv_sq_integrable_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) (Set.Ioi a) := by
  have heq : ∀ z ∈ Set.Ioi a, ((z ^ 2)⁻¹ : ℝ) = z ^ (-2 : ℝ) := by
    intro z hz
    have hz0 : 0 < z := ha.trans hz
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hz0.le, Real.rpow_natCast]
  exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).congr_fun
    (fun z hz => (heq z hz).symm) measurableSet_Ioi

theorem right_tail_bound {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) {N : ℕ} (hN : 1 ≤ N) {t u v T : ℝ}
    (hT : 2 ≤ T) (hu : u ≤ t - T / 2) (hv : t + T / 2 ≤ v)
    (hNT : ((N : ℝ) + 1) ^ 3 ≤ T)
    (hInt : Integrable (fun y : ℝ =>
      -logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I) *
        K (N : ℝ) (((2 : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ) * Complex.I))) :
    let F : ℂ → ℂ := fun s =>
      -logDeriv ψ.LFunction s * K (N : ℝ) (s - (t : ℂ) * Complex.I)
    ‖(∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ in u..v, F ((2 : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      8 * rightLineBound := by
  intro F
  let g (y : ℝ) : ℂ := F ((2 : ℂ) + (y : ℂ) * Complex.I)
  have huv : u ≤ v := by linarith
  have hsplit : (∫ y : ℝ, g y) - (∫ y : ℝ in u..v, g y) = ∫ y : ℝ in (Set.Ioc u v)ᶜ, g y := by
    rw [intervalIntegral.integral_of_le huv, ← integral_add_compl measurableSet_Ioc hInt]
    ring
  have hcompl : (Set.Ioc u v)ᶜ = Set.Iic u ∪ Set.Ioi v := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro h
      by_cases hy : y ≤ u
      · exact Or.inl hy
      · exact Or.inr (lt_of_not_ge (fun hv' => h ⟨lt_of_not_ge hy, hv'⟩))
    · rintro (hy | hy) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iic u) (Set.Ioi v) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    simp only [Set.mem_Iic, Set.mem_Ioi] at hy1 hy2
    linarith
  have hM : 0 ≤ rightLineBound * (2 * ((N : ℝ) + 1) ^ 3) := by
    have := rightLineBound_nonneg
    positivity
  have hpw (y : ℝ) (hy : y ≠ t) :
      ‖g y‖ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by
    have hre : ((2 : ℂ) + (y : ℂ) * Complex.I).re = 2 := by simp
    have hneg : -logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I) =
        negLogL ψ ((2 : ℂ) + (y : ℂ) * Complex.I) := by
      simp [logDeriv_apply, negLogL, neg_div]
    have hL : ‖-logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ rightLineBound := by
      rw [hneg]
      exact negLogL_bound_right ψ hre
    let s : ℂ := ((2 : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ) * Complex.I
    have hsre : s.re = 2 := by simp [s]
    have hsim : s.im = y - t := by simp [s]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hnum : ‖((N : ℝ) : ℂ) ^ (s + 1)‖ ≤ 2 * ((N : ℝ) + 1) ^ 3 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hNpos,show (s+1).re = ((3:ℕ):ℝ) by simp [hsre]; norm_num,Real.rpow_natCast]
      nlinarith [pow_le_pow_left₀ hNpos.le (by linarith : (N:ℝ) ≤ (N:ℝ)+1) 3]
    have hden : (y - t) ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
      have h1 : |y - t| ≤ ‖s‖ := by simpa [hsim] using Complex.abs_im_le_norm s
      have h2 : |y - t| ≤ ‖s + 1‖ := by
        have him1 : (s + 1).im = y - t := by simp [hsim]
        simpa [him1] using Complex.abs_im_le_norm (s + 1)
      have hsq : |y - t| * |y - t| = (y - t) ^ 2 := by rw [← sq, sq_abs]
      calc
        (y - t) ^ 2 = |y - t| * |y - t| := hsq.symm
        _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    have hyt : 0 < (y - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
    have hker : ‖K (N : ℝ) s‖ ≤ (2 * ((N : ℝ) + 1) ^ 3) * ((y - t) ^ 2)⁻¹ := by
      rw [K, norm_div, norm_mul, div_eq_mul_inv]
      exact mul_le_mul hnum (inv_anti₀ hyt hden) (by positivity) (by positivity)
    dsimp only [g, F]
    rw [norm_mul]
    calc
      ‖-logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I)‖ * ‖K (N : ℝ) s‖
          ≤ rightLineBound * ((2 * ((N : ℝ) + 1) ^ 3) * ((y - t) ^ 2)⁻¹) :=
        mul_le_mul hL hker (norm_nonneg _) rightLineBound_nonneg
      _ = (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by ring
  have hshift_Ioi :
      (∫ y : ℝ in Set.Ioi v, (((y - t) ^ 2)⁻¹ : ℝ)) = (v - t)⁻¹ := by
    have hvpos : 0 < v - t := by linarith
    rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ t]
    have hfun : (fun z : ℝ => (Set.Ioi v).indicator (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (z + t)) =
        (Set.Ioi (v - t)).indicator (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) := by
      funext z
      by_cases hz : z ∈ Set.Ioi (v - t)
      · have hz' : z + t ∈ Set.Ioi v := by simp only [Set.mem_Ioi] at hz ⊢; linarith
        simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
      · have hz' : z + t ∉ Set.Ioi v := by simp only [Set.mem_Ioi] at hz ⊢; linarith
        simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
    rw [hfun, integral_indicator measurableSet_Ioi, inv_sq_integral_Ioi hvpos]
  have hInt_Ioi : IntegrableOn (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (Set.Ioi v) := by
    have hvpos : 0 < v - t := by linarith
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have hbase := (integrable_indicator_iff measurableSet_Ioi).mpr (inv_sq_integrable_Ioi hvpos)
    have hcomp := hbase.comp_sub_right t
    refine hcomp.congr (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Set.Ioi v
    · have hy' : y - t ∈ Set.Ioi (v - t) := by simp only [Set.mem_Ioi] at hy ⊢; linarith
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : y - t ∉ Set.Ioi (v - t) := by simp only [Set.mem_Ioi] at hy ⊢; linarith
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  have hshift_Iic :
      (∫ y : ℝ in Set.Iic u, (((y - t) ^ 2)⁻¹ : ℝ)) = (t - u)⁻¹ := by
    have hupos : 0 < t - u := by linarith
    rw [← integral_indicator measurableSet_Iic, ← integral_add_right_eq_self _ t,
      ← integral_neg_eq_self]
    have hfun : (fun z : ℝ =>
        (Set.Iic u).indicator (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (-z + t)) =
        (Set.Ici (t - u)).indicator (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) := by
      funext z
      by_cases hz : z ∈ Set.Ici (t - u)
      · have hz' : -z + t ∈ Set.Iic u := by simp only [Set.mem_Ici, Set.mem_Iic] at hz ⊢; linarith
        simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
      · have hz' : -z + t ∉ Set.Iic u := by simp only [Set.mem_Ici, Set.mem_Iic] at hz ⊢; linarith
        simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
    rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      inv_sq_integral_Ioi hupos]
  have hInt_Iic : IntegrableOn (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (Set.Iic u) := by
    have hupos : 0 < t - u := by linarith
    rw [← integrable_indicator_iff measurableSet_Iic]
    have hbase0 : IntegrableOn (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) (Set.Ici (t - u)) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr (inv_sq_integrable_Ioi hupos)
    have hbase := (integrable_indicator_iff measurableSet_Ici).mpr hbase0
    have hcomp := (hbase.comp_neg).comp_sub_right t
    refine hcomp.congr (Eventually.of_forall fun y => ?_)
    have hneg : -(y - t) = t - y := by ring
    change (Set.Ici (t - u)).indicator (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) (-(y - t)) =
      (Set.Iic u).indicator (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) y
    rw [hneg]
    by_cases hy : y ∈ Set.Iic u
    · have hy' : t - y ∈ Set.Ici (t - u) := by simp only [Set.mem_Iic, Set.mem_Ici] at hy ⊢; linarith
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
      ring
    · have hy' : t - y ∉ Set.Ici (t - u) := by simp only [Set.mem_Iic, Set.mem_Ici] at hy ⊢; linarith
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  have hIoi_le :
      ‖∫ y : ℝ in Set.Ioi v, g y‖ ≤
        (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
    calc
      ‖∫ y : ℝ in Set.Ioi v, g y‖
          ≤ ∫ y : ℝ in Set.Ioi v, (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by
        apply norm_integral_le_of_norm_le (hInt_Ioi.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact hpw y (by simp only [Set.mem_Ioi] at hy; linarith)
      _ = (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (v - t)⁻¹ := by
        rw [integral_const_mul, hshift_Ioi]
      _ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
        apply mul_le_mul_of_nonneg_left _ hM
        rw [show (2 : ℝ) / T = (T / 2)⁻¹ by field_simp]
        exact inv_anti₀ (by linarith) (by linarith)
  have hIic_le :
      ‖∫ y : ℝ in Set.Iic u, g y‖ ≤
        (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
    calc
      ‖∫ y : ℝ in Set.Iic u, g y‖
          ≤ ∫ y : ℝ in Set.Iic u, (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by
        apply norm_integral_le_of_norm_le (hInt_Iic.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
        exact hpw y (by simp only [Set.mem_Iic] at hy; linarith)
      _ = (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (t - u)⁻¹ := by
        rw [integral_const_mul, hshift_Iic]
      _ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
        apply mul_le_mul_of_nonneg_left _ hM
        rw [show (2 : ℝ) / T = (T / 2)⁻¹ by field_simp]
        exact inv_anti₀ (by linarith) (by linarith)
  change ‖(∫ y : ℝ, g y) - (∫ y : ℝ in u..v, g y)‖ ≤ 8 * rightLineBound
  rw [hsplit, hcompl, setIntegral_union hdisj measurableSet_Ioi hInt.integrableOn hInt.integrableOn]
  have hratio : ((N : ℝ) + 1) ^ 3 / T ≤ 1 := (div_le_one (by linarith)).2 hNT
  calc
    ‖(∫ y : ℝ in Set.Iic u, g y) + (∫ y : ℝ in Set.Ioi v, g y)‖
        ≤ ‖∫ y : ℝ in Set.Iic u, g y‖ + ‖∫ y : ℝ in Set.Ioi v, g y‖ := norm_add_le _ _
    _ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) +
          (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := add_le_add hIic_le hIoi_le
    _ = 8 * rightLineBound * (((N : ℝ) + 1) ^ 3 / T) := by ring
    _ ≤ 8 * rightLineBound * 1 :=
      mul_le_mul_of_nonneg_left hratio (by linarith [rightLineBound_nonneg])
    _ = 8 * rightLineBound := by ring

end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

def bell (x : ℝ) := (1+x^2)⁻¹
lemma bell_pos (x : ℝ) : 0 < bell x := by unfold bell; positivity
lemma bell_int (t : ℝ) : Integrable (fun x => bell (x-t)) :=
  integrable_inv_one_add_sq.comp_sub_right t
lemma bell_mass (t : ℝ) : (∫ x : ℝ, bell (x-t)) = π := by
  rw [integral_sub_right_eq_self bell t]
  exact integral_univ_inv_one_add_sq

lemma local_sum {ι : Type} (G : Finset ι) (a m : ι → ℝ) (t D : ℝ)
    (hp : ∀ i ∈ G, 0 ≤ m i) (hd : 0 ≤ D)
    (hb : ∀ x : ℝ, (∑ i ∈ G.filter (fun i => x ∈ Set.Ioc (a i) (a i+1)), m i) ≤ D) :
    (∑ i ∈ G, m i * bell (a i-t)) ≤ 12 * D := by
  let w (i : ι) := Set.Ioc (a i) (a i+1)
  let f (i : ι) := (w i).indicator (fun _ : ℝ => m i * bell (a i-t))
  have hi (i : ι) : Integrable (f i) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  have he (i : ι) : (∫ x : ℝ, f i x) = m i * bell (a i-t) := by
    unfold f w
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,volume_real_Ioc]
    simp
  calc
    _ = ∫ x : ℝ, ∑ i ∈ G, f i x := by rw [integral_finsetSum _ (fun i _ => hi i)]; simp_rw [he]
    _ ≤ ∫ x : ℝ, (3*D) * bell (x-t) := by
      apply integral_mono (integrable_finsetSum _ fun i _ => hi i) ((bell_int t).const_mul _)
      intro x
      change ∑ i ∈ G, f i x ≤ _
      calc
        _ ≤ (∑ i ∈ G.filter (fun i => x ∈ Set.Ioc (a i) (a i+1)), m i)*(3*bell (x-t)) := by
          rw [Finset.sum_mul,sum_filter]
          refine sum_le_sum fun i h => ?_
          unfold f w
          split_ifs with hx
          · rw [Set.indicator_of_mem hx]
            apply mul_le_mul_of_nonneg_left _ (hp i h)
            rw [bell,bell,← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
            obtain ⟨hx1,hx2⟩ := hx
            nlinarith [sq_nonneg (2*a i-t-x)]
          · rw [Set.indicator_of_notMem hx]
        _ ≤ _ := by
          dsimp only
          rw [mul_comm 3 D,mul_assoc]
          exact mul_le_mul_of_nonneg_right (hb x) (mul_nonneg (by norm_num) (bell_pos _).le)
    _ ≤ _ := by rw [integral_const_mul,bell_mass]; nlinarith [pi_lt_four]
end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

open GoldbachDensityProgression GoldbachDensity FrontierTwist
open scoped ComplexConjugate
open Complex (I)

def densC := 10 / log (23/22)
lemma dens_pos : 0 < densC := div_pos (by norm_num) (log_pos (by norm_num))

lemma k_bound {x : ℝ} (hx : 0 < x) {s : ℂ} (hr : 1/4 ≤ s.re) :
    ‖K x s‖ ≤ 16*x^(s.re+1) * bell s.im := by
  have hh : ‖s‖ ≤ ‖s+1‖ := by
    have h := Complex.sq_norm s
    have h' := Complex.sq_norm (s+1)
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,add_zero] at h h'
    nlinarith [norm_nonneg (s+1)]
  have hd : 1+s.im^2 ≤ 16*(‖s‖ * ‖s+1‖) := by
    have hs := Complex.sq_norm s
    rw [Complex.normSq_apply] at hs
    nlinarith [mul_le_mul_of_nonneg_left hh (norm_nonneg s)]
  rw [K,norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.add_re,Complex.one_re,
    bell,← div_eq_mul_inv,div_le_div_iff₀ (by nlinarith [sq_nonneg s.im]) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hx.le (s.re+1))]

lemma k_half {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hr : 1/4 ≤ s.re) (hu : s.re ≤ 1/2) :
    ‖K x s‖ ≤ 16*(x*√x) * bell s.im := by
  refine (k_bound (by linarith : 0 < x) hr).trans ?_
  apply mul_le_mul_of_nonneg_right _ (bell_pos _).le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sqrt_eq_rpow,mul_comm x,← Real.rpow_add_one (by linarith : x ≠ 0)]
  apply Real.rpow_le_rpow_of_exponent_le hx
  linarith

lemma k_horiz {x T : ℝ} (hx : 1 ≤ x) (hT : x^3 ≤ T)
    {s : ℂ} (hr : 1/4 ≤ s.re) (hu : s.re ≤ 2) (ht : T/2 ≤ |s.im|) :
    ‖K x s‖ ≤ 64/T := by
  have hp : 0 < T := by have : 0 < x := (by linarith); exact lt_of_lt_of_le (by positivity) hT
  have hh : x^(s.re+1) ≤ T := by
    refine le_trans ?_ hT
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)
  refine (k_bound (by linarith : 0 < x) hr).trans ?_
  rw [bell,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hp]
  nlinarith [mul_le_mul_of_nonneg_right hh hp.le, sq_abs s.im]

abbrev chi := (1 : DirichletCharacter ℂ 1)
def contour (x t : ℝ) (s : ℂ) := -logDeriv chi.LFunction s * K x (s - (t:ℂ)*I)
def D₀ := contourLogDerivBound
lemma dp : 0 < D₀ := contourLogDerivBound_pos
lemma left_bd {x t Y u v : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ Y) (h : u ≤ v)
    (hl : ∀ s : ℂ, s.re = 1/4 → s.im ∈ Set.Icc u v → ‖logDeriv chi.LFunction s‖ ≤ D₀ * Y) :
    ‖∫ y : ℝ in u..v, contour x t (((1/4:ℝ):ℂ) + (y:ℂ)*I)‖ ≤
      64*D₀*Y*(x*√x) := by
  let M := D₀*Y*(16*(x*√x))
  have hM : 0 ≤ M := by unfold M; have := dp; have : 0 < x := (by linarith); positivity
  have hi := (bell_int t).const_mul M
  calc
    _ ≤ ∫ y : ℝ in u..v, M * bell (y-t) := by
      refine intervalIntegral.norm_integral_le_of_norm_le h (Eventually.of_forall fun y h' => ?_)
        hi.intervalIntegrable
      let s : ℂ := ((1/4:ℝ):ℂ) + (y:ℂ)*I
      have a := hl s (by simp [s]) (by simpa [s] using Set.Ioc_subset_Icc_self h')
      have b := k_half hx (s := s - (t:ℂ)*I) (by simp [s]) (by simp [s]; norm_num)
      rw [show (s-(t:ℂ)*I).im = y-t by simp [s]] at b
      rw [contour,norm_mul,norm_neg]
      exact (mul_le_mul a b (norm_nonneg _) (by have := dp; positivity)).trans_eq (by unfold M; ring)
    _ ≤ ∫ y : ℝ, M * bell (y-t) := by
      rw [intervalIntegral.integral_of_le h]
      exact setIntegral_le_integral hi (Eventually.of_forall fun y => mul_nonneg hM (bell_pos _).le)
    _ ≤ _ := by
      rw [integral_const_mul,bell_mass]
      exact (mul_le_mul_of_nonneg_left pi_lt_four.le hM).trans_eq (by unfold M;ring)

lemma horiz_bd {x t T Y y : ℝ} (hx : 1 ≤ x) (hT : x^3 ≤ T) (hy : 0 ≤ Y)
    (ht : 2 ≤ T) (hyt : T/2 ≤ |y-t|) (hyT : Y ≤ 3*T)
    (hh : ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 2 → s.im = y →
       ‖logDeriv chi.LFunction s‖ ≤ D₀*(1+3*(densC*Y+1))*Y) :
    ‖∫ σ : ℝ in (1/4:ℝ)..2, contour x t ((σ:ℂ) + (y:ℂ)*I)‖ ≤
      384*D₀*(1+3*(densC*Y+1)) := by
  have ht' : 0 < T := by linarith
  have hp := dp
  have hd := dens_pos
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := D₀*(1+3*(densC*Y+1))*Y*(64/T)) ?_).trans ?_
  · intro σ h
    rw [Set.uIoc_of_le (by norm_num : (1/4:ℝ) ≤ 2)] at h
    let s : ℂ := (σ:ℂ)+(y:ℂ)*I
    have a := hh s (by simpa [s] using h.1.le) (by simpa [s] using h.2) (by simp [s])
    have b := k_horiz hx hT (s := s-(t:ℂ)*I) (by simpa [s] using h.1.le)
      (by simpa [s] using h.2) (by simpa [s] using hyt)
    rw [contour,norm_mul,norm_neg]
    exact mul_le_mul a b (norm_nonneg _) (by positivity)
  rw [abs_of_pos (by norm_num : (0:ℝ)<2-1/4)]
  have eq : Y*(64/T) ≤ 192 := by rw [← mul_div_assoc,div_le_iff₀ ht']; linarith
  rw [mul_assoc (D₀*_)]
  nlinarith [mul_le_mul_of_nonneg_left eq (by positivity : 0 ≤ D₀*(1+3*(densC*Y+1))),
    show 0 ≤ D₀*(1+3*(densC*Y+1)) by positivity]

end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

open GoldbachDensityProgression GoldbachDensity FrontierTwist
open scoped ComplexConjugate
open Complex (I)


def Zeros : Prop := ∀ z : ℂ, 0 < z.re → z.re < 1 → chi.LFunction z = 0 → z.re = 1/2

lemma on_line (rh : RiemannHypothesis) : Zeros := by
  intro z hp h1 hz
  rw [DirichletCharacter.LFunction_modOne_eq] at hz
  refine rh z hz ?_ ?_
  · rintro ⟨n,rfl⟩
    simp at hp
    linarith [show (0:ℝ) ≤ n by positivity]
  · rintro rfl
    simp at h1

lemma residue_bd (hz : Zeros) {x t T : ℝ} (hx : 1 ≤ x) (ht : 2 ≤ T)
    (G : Finset ℂ) (hg : ∀ z ∈ G, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T+1 ∧ chi.LFunction z = 0) :
    ‖∑ z ∈ G, (analyticOrderNatAt chi.LFunction z:ℂ) * K x (z-(t:ℂ)*I)‖ ≤
      192*densC*log (T+4)*(x*√x) := by
  let m (z : ℂ) := (analyticOrderNatAt chi.LFunction z:ℝ)
  have hp : 0 ≤ log (T+4) := log_nonneg (by linarith)
  have hd := dens_pos
  have hsum : (∑ z ∈ G, m z * bell (z.im-t)) ≤ 12*(densC*log (T+4)) := by
    refine local_sum G Complex.im m t _ (fun _ _ => by unfold m; positivity) (by positivity) ?_
    intro a
    let S := G.filter fun z => a ∈ Set.Ioc z.im (z.im+1)
    change ∑ z ∈ S, m z ≤ _
    by_cases h : S.Nonempty
    · have h1 (z : ℂ) (h : z ∈ S) : 0 < z.re ∧ z.re < 1 ∧ chi.LFunction z = 0 ∧ |z.im-a| ≤ 1 := by
        obtain ⟨h',h₁,h₂⟩ := mem_filter.mp h
        obtain ⟨h₃,h₄,_,h₅⟩ := hg z h'
        exact ⟨h₃,h₄,h₅,abs_le.mpr ⟨by linarith,by linarith⟩⟩
      refine (primitive_character_window_count chi DirichletCharacter.isPrimitive_one_level_one
        a S hz h1).trans ?_
      obtain ⟨z,hz'⟩ := h
      have ha := (hg z (mem_filter.mp hz').1).2.2.1
      have hb := abs_le.mp (h1 z hz').2.2.2
      have h2 : |a| ≤ T+2 := abs_le.mpr ⟨by linarith [(abs_le.mp ha).1],by linarith [(abs_le.mp ha).2]⟩
      rw [Nat.cast_one,one_mul]
      exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) hd.le
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    positivity
  have hx0 : 0 < x := by linarith
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ 16*(x*√x)*(∑ z ∈ G, m z * bell (z.im-t)) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun z h => ?_
      obtain ⟨h1,h2,_,h3⟩ := hg z h
      have he := hz z h1 h2 h3
      have h4 := k_half hx (s := z-(t:ℂ)*I) (by simp [he]; norm_num) (by simp [he])
      rw [norm_mul,Complex.norm_natCast,mul_left_comm (16*_)]
      rw [show (z-(t:ℂ)*I).im = z.im-t by simp] at h4
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 16*(x*√x))).trans_eq (by ring)

def smoothC := 192*densC + 8*rightLineBound + 64*D₀ + 768*D₀*(4+3*densC) + 1

lemma sc_pos : 0 < smoothC := by
  have := dp
  have := dens_pos
  have := rightLineBound_nonneg
  unfold smoothC
  positivity

theorem tri_perron (rh : RiemannHypothesis) {n : ℕ} {t T : ℝ} (hn : 1 ≤ n)
    (ht : 2 ≤ T) (htt : 2*|t| ≤ T) (hnt : ((n:ℝ)+1)^3 ≤ T) :
    ‖shiftedTriangularTwist chi t n - K n (1-(t:ℂ)*I)‖ ≤ smoothC*((n:ℝ)*√n)*log (T+4) := by
  have hz := on_line rh
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  obtain ⟨u,hu,v,hv,hsafe,hhor,hleft⟩ :=
    primitive_good_contour chi DirichletCharacter.isPrimitive_one_level_one T ht hz
  have hu0 : u < 0 := by linarith [hu.2]
  have hv0 : 0 < v := by linarith [hv.1]
  have hut : u ≤ t-T/2 := by linarith [hu.2,neg_le_abs t]
  have hvt : t+T/2 ≤ v := by linarith [hv.1,le_abs_self t]
  let Y := log (T+3)
  let L := log (T+4)
  have hy : 0 ≤ Y := log_nonneg (by linarith)
  have hl : 1 ≤ L := by
    rw [← Real.exp_le_exp,Real.exp_log (by linarith)]
    linarith [exp_one_lt_d9]
  have hyl : Y ≤ L := log_le_log (by linarith) (by linarith)
  have hyT : Y ≤ 3*T := (log_le_self (by linarith : 0 ≤ T+3)).trans (by linarith)
  have hW : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ (fun s => K n (s-(t:ℂ)*I)) z := by
    intro z h
    have h₀ : z-(t:ℂ)*I ≠ 0 := fun he => by
      have hh := congrArg Complex.re he
      simp at hh
      linarith
    have h₁ : z-(t:ℂ)*I+1 ≠ 0 := fun he => by
      have hh := congrArg Complex.re he
      simp at hh
      linarith
    have h₂ : ((n:ℝ):ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    unfold K
    have ha : AnalyticAt ℂ (fun s : ℂ => ((n:ℝ):ℂ)^(s-(t:ℂ)*I+1)) z := by
      simp only [Complex.cpow_def_of_ne_zero h₂]
      fun_prop
    have hb : AnalyticAt ℂ (fun s : ℂ => (s-(t:ℂ)*I)*(s-(t:ℂ)*I+1)) z := by fun_prop
    exact ha.div hb (mul_ne_zero h₀ h₁)
  obtain ⟨G,hg,hrect⟩ := character_weighted_rectangle_of_GRH chi
    (fun z => K n (z-(t:ℂ)*I)) hW (a := 1/4) (b := 2) (by norm_num) (by norm_num)
      (by norm_num) hu0 hv0 hz hsafe
  let F := contour n t
  have hr : ‖rectangleBoundary (1/4) 2 u v F / (2*π*I) - K n (1-(t:ℂ)*I)‖ ≤
      192*densC*L*((n:ℝ)*√n) := by
    change rectangleBoundary (1/4) 2 u v F = _ at hrect
    rw [hrect,mul_div_cancel_left₀ _ (by exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero),ite_eq_left (show chi = 1 by rfl),
      sub_sub_cancel_left,norm_neg]
    apply residue_bd hz hx ht
    intro z h
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (hg z).mp h
    exact ⟨h₁,h₂,abs_le.mpr ⟨by linarith [hu.1],by linarith [hv.2]⟩,h₅⟩
  have hlog : log ((↑(1:ℕ):ℝ)*(2+(T+1))) = Y := by unfold Y; push_cast; congr 1; ring
  rw [hlog] at hleft hhor
  have hlb := left_bd (t := t) hx hy (hu0.le.trans hv0.le) hleft
  have hn3 : (n:ℝ)^3 ≤ T := le_trans (pow_le_pow_left₀ hp.le (by linarith) 3) hnt
  have hb := horiz_bd (t := t) (y := u) hx hn3 hy ht (by linarith [neg_le_abs (u-t)]) hyT
    (fun s a b h => hhor s a b (Or.inl h))
  have htop := horiz_bd (t := t) (y := v) hx hn3 hy ht (by linarith [le_abs_self (v-t)]) hyT
    (fun s a b h => hhor s a b (Or.inr h))
  obtain ⟨hi,hsharp⟩ := triangle_right chi t n hn
  have htail := right_tail_bound chi hn ht hut hvt hnt hi
  have hmain := shiftedSharp_error_of_rectangle F (m := K n (1-(t:ℂ)*I))
    (m₀ := K n (1-(t:ℂ)*I)) (a := 1/4) (b := 2) (u := u) (v := v)
    (by simpa only [Complex.ofReal_ofNat,F,contour] using hsharp) hr (by simp)
    (by simpa only [Complex.ofReal_ofNat,F,contour] using htail) hlb hb htop
  have hx1 : 1 ≤ (n:ℝ)*√n := one_le_mul_of_one_le_of_one_le hx (Real.one_le_sqrt.mpr hx)
  have hx2 := one_le_mul_of_one_le_of_one_le hx1 hl
  have hx3 : Y ≤ ((n:ℝ)*√n)*L := hyl.trans (le_mul_of_one_le_left (by linarith) hx1)
  have hdp := dp
  have hdc := dens_pos
  have hrl := rightLineBound_nonneg
  refine hmain.trans ?_
  change _ ≤ smoothC*((n:ℝ)*√n)*L
  unfold smoothC
  linarith only [hx2,mul_le_mul_of_nonneg_left hx2 hrl,mul_le_mul_of_nonneg_left hx2 hdp.le,
    mul_le_mul_of_nonneg_left hyl (by positivity : 0 ≤ D₀*((n:ℝ)*√n)),
    mul_le_mul_of_nonneg_left hx3 (by positivity : 0 ≤ D₀*densC)]
end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

-- Transfer from the multiplicative spectrum to additive windows, following SN9.
def nqPhase (t : ℝ) : ℂ := Complex.exp (((-2*Real.pi*t : ℝ) : ℂ)*Complex.I)

def nqSpec : Prop := ∀ (N : ℕ) (z : Fin N → ℝ) (a : Fin N → ℂ)
    (ρ : ℝ → ℂ) (b L A B M : ℝ) (hb : 0 ≤ b) (hL : 0 < L) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hρ : Integrable ρ)
    (hF : Continuous (fun t : ℝ => (∑ i, a i * nqPhase (t*z i)) -
       ∫ y : ℝ, ρ y*nqPhase (t*y)))
    (hbdd : ∀ t : ℝ, ‖(∑ i, a i*nqPhase (t*z i)) -
       ∫ y : ℝ, ρ y*nqPhase (t*y)‖ ≤ M)
    (hloc : ∀ t : ℝ, |t| ≤ L → ‖(∑ i, a i*nqPhase (t*z i)) -
       ∫ y : ℝ, ρ y*nqPhase (t*y)‖ ≤ A+B/(1+|t|)),
    let W := fun u : ℝ =>
      (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => z i ∈ Set.Ioc u (u+b)), a i) -
        ∫ y in Set.Ioc u (u+b), ρ y
    Integrable (fun u => ‖W u‖^2) ∧
      (∫ u : ℝ, ‖W u‖^2) ≤ 2*A^2*b + 4*B^2*b^2 + 2*M^2/L

def nqAdd : Prop := ∀ (f : ℝ → ℂ) (Y h K A B T : ℝ)
    (mf : Measurable f) (hY : 0 < Y) (hh : 0 < h) (hsmall : h ≤ Y)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hf : ∀ u, ‖f u‖ ≤ K)
    (hlog : ∀ b ∈ Set.Icc (0 : ℝ) (2*h/Y),
      Integrable (fun u => ‖f (u+b)-f u‖^2) ∧
        (∫ u : ℝ, ‖f (u+b)-f u‖^2) ≤ A*b+B*b^2+T),
    (∫ x in Set.Icc Y (2*Y), ‖f (Real.log (x+h))-f (Real.log x)‖^2) ≤
      30*Y*(A*(2*h/Y)+B*(2*h/Y)^2+T)


lemma spec_ok : nqSpec := StepWindowSpectralAssembly.logWindowSquaredBound
lemma add_ok : nqAdd := StepWindowAdditiveTransfer.log_to_additive

lemma nqIntDif (f : ℝ → ℂ) (h Y K : ℝ) (mf : Measurable f) (hf : ∀ u, ‖f u‖ ≤ K) :
    IntegrableOn (fun x : ℝ => ‖f (Real.log (x+h))-f (Real.log x)‖^2) (Set.Icc Y (2*Y)) := by
  refine (integrableOn_const (C:=(K+K)^2) (measure_Icc_lt_top.ne)).mono' ?_ ?_
  · exact (((mf.comp (Real.measurable_log.comp (measurable_id.add measurable_const))).sub
      (mf.comp Real.measurable_log)).norm.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hf _) (hf _))) 2

abbrev Sq := ℕ → ℂ
def nqPref (a b : ℕ) (w : Sq) (D : ℝ → ℂ) (u : ℝ) : ℂ :=
  (∑ n ∈ Icc a b, if Real.log (n:ℝ) ≤ u then w n else 0) -
    ∫ y in Set.Iic u, D y

lemma nqRegular (a b : ℕ) (w : Sq) (D : ℝ → ℂ) (hi : Integrable D) :
    Measurable (nqPref a b w D) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ u, ‖nqPref a b w D u‖ ≤ K := by
  have hcont : Continuous (fun u => ∫ y in Set.Iic u, D y) := by
    have h := intervalIntegral.continuous_primitive (fun x y => hi.intervalIntegrable (a:=x) (b:=y)) 0
    have hh := h.add (continuous_const (y:= ∫ y in Set.Iic 0, D y))
    exact hh.congr (fun u => by
      simp only [Pi.add_apply]
      rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,sub_add_cancel])
  constructor
  · exact Measurable.sub (Finset.measurable_sum _ (fun n _ =>
      Measurable.ite measurableSet_Ici measurable_const measurable_const)) hcont.measurable
  refine ⟨(∑ n ∈ Icc a b, ‖w n‖) + ∫ y, ‖D y‖, by positivity,fun u => ?_⟩
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (sum_le_sum ?_))
    ((norm_integral_le_integral_norm _).trans (setIntegral_le_integral hi.norm
      (Filter.Eventually.of_forall fun _ => norm_nonneg _))))
  intro n _
  split <;> simp

lemma nqDiff (a b : ℕ) (w : Sq) (D : ℝ → ℂ) (hi : Integrable D) (u d : ℝ) (hd : 0 ≤ d) :
    nqPref a b w D (u+d) - nqPref a b w D u =
    (∑ n ∈ (Icc a b).filter (fun n : ℕ => Real.log (n:ℝ) ∈ Set.Ioc u (u+d)), w n) -
    ∫ y in Set.Ioc u (u+d), D y := by
  unfold nqPref
  rw [sub_sub_sub_comm,intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
    intervalIntegral.integral_of_le (by linarith),← sum_sub_distrib,sum_filter]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  simp only [Set.mem_Ioc]
  split_ifs <;> first | rfl | simp_all only [sub_self,sub_zero,zero_sub] <;> grind

lemma nqFinite (a b : ℕ) (f : ℕ → ℂ) :
    (∑ i : Fin (Icc a b).card, f ((Icc a b).equivFin.symm i).val) = ∑ n ∈ Icc a b, f n := by
  rw [← sum_coe_sort (Icc a b) f]
  apply Fintype.sum_equiv (Icc a b).equivFin.symm; intro i; rfl


def J (N : ℕ) := Icc 1 (2*N)
def phase (v x : ℝ) := nqPhase (v*x)
def tf (N : ℕ) (w : Sq) (D : ℝ → ℂ) (v : ℝ) :=
  (∑ n ∈ J N, w n*phase v (log n)) - ∫ y : ℝ, D y*phase v y
def ps (N : ℕ) (f : Sq) (x : ℝ) :=
  ∑ n ∈ J N, if (n:ℝ) ≤ x then f n else 0
def win (N : ℕ) (f : Sq) (h x : ℝ) :=
  ‖∑ n ∈ (J N).filter (fun n : ℕ => x < (n:ℝ) ∧ (n:ℝ) ≤ x+h), f n‖ ^ 2
def Spectral (N : ℕ) (f : Sq) (C : ℝ) :=
  ∃ (w : Sq) (D : ℝ → ℂ), Integrable D ∧
    (∀ x : ℝ, 0 < x → ‖ps N f x - nqPref 1 (2*N) w D (log x)‖ ≤ 10) ∧
    (∀ v : ℝ, ‖tf N w D v‖ ≤ (N:ℝ)^4) ∧
    ∀ v : ℝ, |v| ≤ (N:ℝ)^8 → ‖tf N w D v‖ ≤ C*√N*log N

lemma phase_abs (v x : ℝ) : ‖phase v x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma tf_cont (N : ℕ) (w : Sq) (D : ℝ → ℂ) (hi : Integrable D) : Continuous (tf N w D) := by
  unfold tf
  apply Continuous.sub
  · unfold phase nqPhase
    fun_prop
  have hm : ∀ v : ℝ, AEStronglyMeasurable (fun y => D y * phase v y) volume :=
    fun v => hi.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by unfold phase nqPhase;fun_prop))
  apply continuous_of_dominated (bound := fun y => ‖D y‖) hm _ hi.norm
  · exact Eventually.of_forall fun y => by unfold phase nqPhase; fun_prop
  · exact fun v => Eventually.of_forall fun y => by rw [norm_mul,phase_abs,mul_one]

lemma log_bound {N : ℕ} {w : Sq} {D : ℝ → ℂ} {C : ℝ} (hn : 0 < (N:ℝ)) (hc : 0 < C)
    (hi : Integrable D)
    (hall : ∀ v : ℝ, ‖tf N w D v‖ ≤ (N:ℝ)^4)
    (hloc : ∀ v : ℝ, |v| ≤ (N:ℝ)^8 → ‖tf N w D v‖ ≤ C*√N*log N)
    (hl : 1 ≤ log N) (d : ℝ) (hd : 0 ≤ d) :
    let f := nqPref 1 (2*N) w D
    Integrable (fun u => ‖f (u+d)-f u‖^2) ∧
    (∫ u : ℝ, ‖f (u+d)-f u‖^2) ≤ 2*(C*√N*log N)^2*d+0*d^2+2 := by
  let m := fun i : Fin (J N).card => ((J N).equivFin.symm i).val
  let z := fun i => log (m i:ℝ)
  let W := fun i => w (m i)
  let F := fun v : ℝ => (∑ i, W i * nqPhase (v*z i)) - ∫ y : ℝ, D y*nqPhase (v*y)
  have hf : F = tf N w D := by
    funext v
    unfold F W z m J
    rw [nqFinite 1 (2*N) (fun n => w n*nqPhase (v*log n))]
    rfl
  have hF : Continuous F := by rw [hf]; exact tf_cont N w D hi
  have hB (v : ℝ) : ‖F v‖ ≤ (N:ℝ)^4 := by rw [hf];exact hall v
  have hL (v : ℝ) (hv : |v| ≤ (N:ℝ)^8) : ‖F v‖ ≤ C*√N*log N + 0/(1+|v|) := by
    rw [hf,zero_div,add_zero];exact hloc v hv
  have h := spec_ok _ z W D d ((N:ℝ)^8) (C*√N*log N) 0 ((N:ℝ)^4)
    hd (by positivity) (by positivity) le_rfl (by positivity) hi hF hB hL
  have hw (u : ℝ) : (∑ i ∈ univ.filter (fun i => z i ∈ Set.Ioc u (u+d)), W i) -
      (∫ y in Set.Ioc u (u+d), D y) = nqPref 1 (2*N) w D (u+d) - nqPref 1 (2*N) w D u := by
    rw [nqDiff 1 (2*N) w D hi u d hd,sum_filter,sum_filter]
    exact congrArg (fun r => r - ∫ y in Set.Ioc u (u+d), D y)
      (nqFinite 1 (2*N) (fun n => if log n ∈ Set.Ioc u (u+d) then w n else 0))
  dsimp only at h
  simp_rw [hw] at h
  exact ⟨h.1,h.2.trans_eq (by field_simp <;> ring)⟩

end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

open scoped ComplexConjugate
-- The discrete Fourier estimates follow SN10. The extra quadratic short-window
-- term below is summed directly, without a harmonic loss.
def nnI := Set.Icc (-(1/2:ℝ)) (1/2)
def nnE (n : ℕ) (x : ℝ) := Complex.exp (Complex.I * ((2*Real.pi*(n:ℝ)*x:ℝ):ℂ))
def nnZ (s : Finset ℕ) (f : ℕ → ℂ) (x : ℝ) := ∑ n ∈ s, f n * nnE n x
def nnK (h : ℕ) (x : ℝ) := ∑ j ∈ range h, nnE j x

lemma nnEc (n : ℕ) : Continuous (nnE n) := by unfold nnE; fun_prop
lemma nnZc (s : Finset ℕ) (f : ℕ → ℂ) : Continuous (nnZ s f) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (nnEc n)
lemma nnKc (h : ℕ) : Continuous (nnK h) :=
  continuous_finsetSum _ fun n _ => nnEc n
lemma nnEn (n : ℕ) (x : ℝ) : ‖nnE n x‖ = 1 := by simp [nnE,Complex.norm_exp]
lemma nnEa (i j : ℕ) (x : ℝ) : nnE (i+j) x = nnE i x * nnE j x := by
  unfold nnE
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma nnOrtho (n m : ℕ) :
    (∫ x in nnI, nnE n x * conj (nnE m x)) = if n = m then (1:ℂ) else 0 := by
  by_cases he : n = m
  · subst m
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,nnEn,nnI]
    norm_num
  rw [ite_eq_right he]
  let c := ((n:ℂ)-(m:ℂ)) * (2 * (Real.pi:ℂ) * Complex.I)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he))
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hc' : Complex.exp c = 1 := by
    simpa [c] using Complex.exp_int_mul_two_pi_mul_I ((n:ℤ)-m)
  have eq : (fun x => nnE n x * conj (nnE m x)) = fun x : ℝ => Complex.exp (c*x) := by
    funext x
    unfold nnE c
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    ring
  unfold nnI
  rw [eq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2),
    integral_exp_mul_complex hc]
  rw [show c * ((1/2:ℝ):ℂ) = c * ((-(1/2:ℝ)):ℂ) + c by push_cast; ring,Complex.exp_add,hc']
  simp

lemma nnIntSum {s : Finset ℕ} {F : ℕ → ℝ → ℂ} (h : ∀ n, Continuous (F n)) :
    (∫ x in nnI, ∑ n ∈ s, F n x) = ∑ n ∈ s, ∫ x in nnI, F n x :=
  integral_finsetSum s fun n _ => (h n).continuousOn.integrableOn_Icc

lemma nnCoeff (s : Finset ℕ) (f : ℕ → ℂ) (m : ℕ) :
    (∫ x in nnI, nnZ s f x * conj (nnE m x)) = if m ∈ s then f m else 0 := by
  have he (n : ℕ) : Continuous (fun x => f n * (nnE n x * conj (nnE m x))) :=
    continuous_const.mul ((nnEc n).mul (nnEc m).star)
  simp only [nnZ,sum_mul,mul_assoc]
  rw [nnIntSum he]
  simp only [integral_const_mul,nnOrtho,mul_ite,mul_one,mul_zero]
  simp

lemma nnParseval (s : Finset ℕ) (f : ℕ → ℂ) :
    (∫ x in nnI, ‖nnZ s f x‖^2) = ∑ n ∈ s, ‖f n‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  have he : (fun x => ((‖nnZ s f x‖^2:ℝ):ℂ)) =
      fun x => ∑ m ∈ s, conj (f m)*(nnZ s f x * conj (nnE m x)) := by
    funext x
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    unfold nnZ
    rw [map_sum,mul_sum]
    exact sum_congr rfl fun m _ => by rw [map_mul]; ring
  rw [he,nnIntSum (F := fun m x => conj (f m)*(nnZ s f x * conj (nnE m x)))
    (fun m => continuous_const.mul ((nnZc s f).mul (nnEc m).star))]
  refine sum_congr rfl fun m hm => ?_
  rw [integral_const_mul,nnCoeff,ite_eq_left hm,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma nnTriple (s : Finset ℕ) (f g : ℕ → ℂ) (B : ℕ) :
    (∫ x in nnI, nnZ s f x * nnZ s g x * conj (nnK (B+1) x)) =
    ∑ n ∈ s, ∑ m ∈ s with n+m ≤ B, f n * g m := by
  have hc (n m : ℕ) : Continuous (fun x => f n*g m*(nnE (n+m) x * conj (nnK (B+1) x))) :=
    continuous_const.mul ((nnEc _).mul (nnKc _).star)
  have he (j : ℕ) : (∫ x in nnI, nnE j x * conj (nnK (B+1) x)) =
      if j ≤ B then (1:ℂ) else 0 := by
    simp only [nnK,map_sum,mul_sum]
    rw [nnIntSum (F := fun m x => nnE j x * conj (nnE m x))
      (fun m => (nnEc _).mul (nnEc _).star)]
    simp [nnOrtho]
  have eq (x : ℝ) : nnZ s f x * nnZ s g x * conj (nnK (B+1) x) =
      ∑ n ∈ s, ∑ m ∈ s, f n*g m*(nnE (n+m) x * conj (nnK (B+1) x)) := by
    unfold nnZ
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun m _ => by rw [nnEa]; ring
  simp_rw [eq]
  rw [nnIntSum (F := fun n x => ∑ m ∈ s, f n*g m*(nnE (n+m) x * conj (nnK (B+1) x)))
    (fun n => continuous_finsetSum _ fun m _ => hc n m)]
  refine sum_congr rfl fun n _ => ?_
  rw [nnIntSum (hc n),sum_filter]
  simp only [integral_const_mul,he,mul_ite,mul_one,mul_zero]

def nnShort (s : Finset ℕ) (f : ℕ → ℂ) (h k : ℕ) :=
  ∑ n ∈ s with n ≤ k ∧ k < n+h, f n

lemma nnConv (s : Finset ℕ) (f : ℕ → ℂ) (h b : ℕ) (hb : ∀ n ∈ s, n ≤ b) (x : ℝ) :
    nnZ s f x * nnK h x = nnZ (range (b+h)) (nnShort s f h) x := by
  simp only [nnZ,nnK,nnShort,sum_filter,sum_mul]
  rw [sum_comm (s := range (b+h))]
  refine sum_congr rfl fun n hn => ?_
  rw [mul_sum]
  simp only [ite_mul,zero_mul,← sum_filter]
  refine sum_bij (fun j _ => n+j) ?_ ?_ ?_ ?_
  · intro j hj
    have h₁ := hb n hn
    rw [mem_range] at hj
    simp only [mem_filter,mem_range]
    omega
  · intro i _ j _ he
    omega
  · intro k hk
    simp only [mem_filter,mem_range] at hk
    exact ⟨k-n,mem_range.mpr (by omega),by omega⟩
  · intro j _
    rw [nnEa,mul_assoc]

lemma nnDiscrete (s : Finset ℕ) (f : ℕ → ℂ) (h b : ℕ)
    (hb : ∀ n ∈ s, n ≤ b) :
    (∫ y : ℝ, ‖∑ n ∈ s.filter (fun n : ℕ => y < (n:ℝ) ∧ (n:ℝ) ≤ y+(h:ℝ)), f n‖^2) =
      ∑ k ∈ range (b+h), ‖nnShort s f h k‖^2 := by
  let U (k : ℕ) := Set.Ico ((k:ℝ)-h) ((k:ℝ)-h+1)
  let F (k : ℕ) (y : ℝ) := (U k).indicator (fun _ => ‖nnShort s f h k‖^2) y
  have he (y : ℝ) :
      ‖∑ n ∈ s.filter (fun n : ℕ => y < (n:ℝ) ∧ (n:ℝ) ≤ y+(h:ℝ)), f n‖^2 =
        ∑ k ∈ range (b+h), F k y := by
    by_cases hy : 0 ≤ y+(h:ℝ) ∧ y+(h:ℝ) < (b:ℝ)+h
    · let k := ⌊y+(h:ℝ)⌋₊
      have hk : (k:ℝ) ≤ y+h := Nat.floor_le hy.1
      have hk' : y+h < (k:ℝ)+1 := Nat.lt_floor_add_one _
      have hk₀ : k ∈ range (b+h) := by
        apply mem_range.mpr
        exact_mod_cast (show (k:ℝ) < (b:ℝ)+h from hk.trans_lt hy.2)
      have hmem : y ∈ U k := ⟨by linarith,by linarith⟩
      rw [sum_eq_single_of_mem k hk₀]
      · unfold F nnShort
        rw [Set.indicator_of_mem hmem]
        have hset : s.filter (fun n : ℕ => y < (n:ℝ) ∧ (n:ℝ) ≤ y+h) =
            s.filter (fun n : ℕ => n ≤ k ∧ k < n+h) := by
          ext n
          simp only [mem_filter]
          constructor
          · rintro ⟨hn,h₁,h₂⟩
            exact ⟨hn,Nat.le_floor h₂,by exact_mod_cast (show (k:ℝ) < (n:ℝ)+h by linarith)⟩
          · rintro ⟨hn,h₁,h₂⟩
            have h₃ : (k:ℝ)+1 ≤ (n:ℝ)+h := by exact_mod_cast h₂
            exact ⟨hn,by linarith,(Nat.cast_le.mpr h₁).trans hk⟩
        rw [hset]
      · intro j _ hj
        apply Set.indicator_of_notMem
        intro hj'
        have e : ⌊y+(h:ℝ)⌋₊ = j := (Nat.floor_eq_iff hy.1).mpr
          ⟨by linarith [hj'.1],by linarith [hj'.2]⟩
        exact hj e.symm
    · have hz : s.filter (fun n : ℕ => y < (n:ℝ) ∧ (n:ℝ) ≤ y+h) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨hn,h₁,h₂⟩ := mem_filter.mp hn
        exact hy ⟨(Nat.cast_nonneg _).trans h₂, by linarith [show (n:ℝ) ≤ b by exact_mod_cast hb n hn]⟩
      rw [hz,sum_empty,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      symm
      apply sum_eq_zero
      intro j hj
      apply Set.indicator_of_notMem
      intro hj'
      have hle : (j:ℝ)+1 ≤ (b:ℝ)+h := by exact_mod_cast mem_range.mp hj
      exact hy ⟨by linarith [hj'.1,Nat.cast_nonneg (α := ℝ) j], by linarith [hj'.2]⟩
  simp_rw [he]
  rw [integral_finsetSum (f := F) _ (fun k _ =>
    (integrableOn_const (s := U k) (C := ‖nnShort s f h k‖^2) measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico)]
  refine sum_congr rfl fun k _ => ?_
  unfold F U
  rw [integral_indicator measurableSet_Ico,setIntegral_const,Real.volume_real_Ico_of_le (by linarith)]
  simp

lemma nnGeom (h : ℕ) (x : ℝ) :
    ‖nnK h x‖ * ‖nnE 1 x - 1‖ = ‖nnE h x - 1‖ := by
  have he (n : ℕ) : nnE n x = nnE 1 x ^ n := by
    induction n with
    | zero => simp [nnE]
    | succ n ih => rw [nnEa,ih,pow_succ]
  rw [← norm_mul]
  unfold nnK
  rw [show (∑ j ∈ range h, nnE j x) = ∑ j ∈ range h, nnE 1 x ^ j from sum_congr rfl (fun j _ => he j)]
  rw [geom_sum_mul,he h]

lemma nnChord (n : ℕ) (x : ℝ) (h : (n:ℝ)*|x| ≤ 1/2) :
    4*((n:ℝ)*|x|) ≤ ‖nnE n x - 1‖ := by
  rw [nnE,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have eq : |2*Real.pi*(n:ℝ)*x/2| = Real.pi*((n:ℝ)*|x|) := by
    rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(n:ℝ)),abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  have he := Real.mul_abs_le_abs_sin (x := 2*Real.pi*n*x/2)
    (by rw [eq]; nlinarith [Real.pi_pos])
  rw [eq,← mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at he
  linarith

lemma nnKLower (h : ℕ) (x : ℝ) (hx : (h:ℝ)*|x| ≤ 1/2) :
    (h:ℝ)/2 ≤ ‖nnK h x‖ := by
  by_cases h₀ : x = 0
  · subst x
    simp [nnK,nnE]
    <;> linarith
  have hu : ‖nnE 1 x - 1‖ ≤ 8*|x| := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(↑(1:ℕ):ℝ))]
    push_cast
    nlinarith [Real.pi_le_four,abs_nonneg x]
  have he := nnChord h x hx
  rw [← nnGeom] at he
  apply le_of_mul_le_mul_right _ (abs_pos.mpr h₀)
  nlinarith [mul_le_mul_of_nonneg_left hu (norm_nonneg (nnK h x))]

def nnWeight (X x : ℝ) := if x = 0 then X else min X (1/|x|)

lemma nnKUpper {X x : ℝ} (hx : x ∈ nnI) (hX : 4 ≤ X) :
    ‖nnK (⌊2*X⌋₊+1) x‖ ≤ 3*nnWeight X x := by
  let h := ⌊2*X⌋₊+1
  have hu : ‖nnK h x‖ ≤ 3*X := by
    refine (norm_sum_le _ _).trans ?_
    simp only [nnEn,sum_const,card_range,nsmul_eq_mul,mul_one,h,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2*X by linarith)]
  unfold nnWeight
  split_ifs with e
  · exact hu
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
  refine le_min hu ?_
  have hb := nnChord 1 x (by simpa using (abs_le.mpr hx : |x| ≤ 1/2))
  rw [Nat.cast_one,one_mul] at hb
  have hc := mul_le_mul_of_nonneg_left hb (norm_nonneg (nnK h x))
  rw [nnGeom] at hc
  have hd := (norm_sub_le (nnE h x) 1)
  rw [nnEn,norm_one] at hd
  rw [← mul_div_assoc,le_div_iff₀ (abs_pos.mpr e)]
  change ‖nnK h x‖ * |x| ≤ _
  nlinarith

lemma nnW0 {X : ℝ} (hx : 4 ≤ X) (x : ℝ) :
    0 ≤ nnWeight X x ∧ nnWeight X x ≤ X ∧ nnWeight X x * |x| ≤ 1 := by
  unfold nnWeight
  split_ifs with he
  · subst x; simp; linarith
  exact ⟨le_min (by linarith) (by positivity),min_le_left _ _,
    (le_div_iff₀ (abs_pos.mpr he)).mp (min_le_right _ _)⟩

lemma nnWdom {X x : ℝ} (hx : 4 ≤ X) (hy : x ∈ nnI) :
    nnWeight X x ≤ 16 * ∑ j ∈ range ⌊X⌋₊, ‖nnK (j+1) x‖^2 / ((j:ℝ)+1)^2 := by
  let W := nnWeight X x
  let k := max 1 ⌊W/2⌋₊
  have h := nnW0 hx x
  have hk : W ≤ 4*(k:ℝ) := by
    have h₁ : (1:ℝ) ≤ k := by exact_mod_cast (le_max_left 1 ⌊W/2⌋₊)
    have h₂ : (⌊W/2⌋₊:ℝ) ≤ k := by exact_mod_cast (le_max_right 1 ⌊W/2⌋₊)
    linarith [Nat.lt_floor_add_one (W/2)]
  have hk' : k ≤ ⌊X⌋₊ := max_le (Nat.le_floor (by push_cast; linarith))
    (Nat.floor_mono (show W/2 ≤ X by unfold W; linarith [h.2.1]))
  have hkh : (k:ℝ)*|x| ≤ 1/2 := by
    unfold k
    rw [Nat.cast_max,max_mul_of_nonneg _ _ (abs_nonneg x)]
    refine max_le (by simpa using (abs_le.mpr hy : |x| ≤ 1/2)) ?_
    have h₁ := Nat.floor_le (show 0 ≤ W/2 from div_nonneg h.1 (by norm_num))
    have h₂ : W*|x| ≤ 1 := h.2.2
    nlinarith [mul_le_mul_of_nonneg_right h₁ (abs_nonneg x)]
  let F := fun j : ℕ => ‖nnK (j+1) x‖^2 / ((j:ℝ)+1)^2
  have hle : (∑ _j ∈ range k, (1:ℝ)/4) ≤ ∑ j ∈ range ⌊X⌋₊, F j := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hk') (f := F)
      (fun _ _ _ => by unfold F; positivity))
    refine sum_le_sum fun j hj => ?_
    have ha : ((j+1:ℕ):ℝ) ≤ k := by exact_mod_cast mem_range.mp hj
    have hb := nnKLower (j+1) x ((mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans hkh)
    push_cast at hb
    unfold F
    rw [le_div_iff₀ (by positivity : 0 < ((j:ℝ)+1)^2)]
    nlinarith [norm_nonneg (nnK (j+1) x), Nat.cast_nonneg (α := ℝ) j]
  rw [sum_const,card_range,nsmul_eq_mul] at hle
  change W ≤ 16 * ∑ j ∈ range ⌊X⌋₊, F j
  linarith

lemma nnWint {X : ℝ} (hx : 4 ≤ X) (s : Finset ℕ) (f : ℕ → ℂ) :
    IntegrableOn (fun x => ‖nnZ s f x‖^2 * nnWeight X x) nnI := by
  have hm : Measurable (nnWeight X) := by
    unfold nnWeight
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const (by fun_prop)
  have hi : IntegrableOn (fun x => ‖nnZ s f x‖^2 * X) nnI :=
    (((nnZc s f).norm.pow 2).mul continuous_const).continuousOn.integrableOn_Icc
  apply Integrable.mono' hi ((((nnZc s f).norm.pow 2).measurable.mul hm).aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.mul_apply,Pi.pow_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (nnW0 hx x).1)]
  exact mul_le_mul_of_nonneg_left (nnW0 hx x).2.1 (sq_nonneg _)

lemma nnHarm {X : ℝ} (hx : 4 ≤ X) :
    ∑ j ∈ range ⌊X⌋₊, ((j:ℝ)+1)⁻¹ ≤ 3 * Real.log X := by
  have hp : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h := harmonic_le_one_add_log ⌊X⌋₊
  have hl := Real.log_le_log (show (0:ℝ) < ⌊X⌋₊ by exact_mod_cast hp)
    (Nat.floor_le (show 0 ≤ X by linarith))
  have ht := Real.log_le_log (show (0:ℝ) < 2 by norm_num) (show 2 ≤ X by linarith)
  have he := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,Nat.cast_add,Nat.cast_one] at h
  linarith

lemma nnEnergy {X B D : ℝ} (hd : 0 ≤ D) (hx : 4 ≤ X) (hp : 0 ≤ B)
    (s : Finset ℕ) (f : ℕ → ℂ) (b : ℕ) (hb : ∀ n ∈ s, n ≤ b)
    (hs : ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ X →
      ∑ k ∈ range (b+h), ‖nnShort s f h k‖^2 ≤ (h:ℝ)*B + D*(h:ℝ)^2) :
    (∫ x in nnI, ‖nnZ s f x‖^2 * nnWeight X x) ≤ 48*B*Real.log X + 16*D*X := by
  let F (j : ℕ) (x : ℝ) := ‖nnZ s f x * nnK (j+1) x‖^2 / ((j:ℝ)+1)^2
  have hi (j : ℕ) : IntegrableOn (F j) nnI :=
    ((((nnZc s f).mul (nnKc _)).norm.pow 2).div_const _).continuousOn.integrableOn_Icc
  have hj : IntegrableOn (fun x => ∑ j ∈ range ⌊X⌋₊, F j x) nnI :=
    integrable_finsetSum _ (fun j _ => hi j)
  refine le_trans (integral_mono_ae (nnWint hx s f) (hj.const_mul 16) ?_) ?_
  · filter_upwards [ae_restrict_mem (s := nnI) measurableSet_Icc] with x hxi
    refine (mul_le_mul_of_nonneg_left (nnWdom hx hxi) (sq_nonneg _)).trans_eq ?_
    simp only [F,norm_mul,mul_pow,mul_left_comm (‖nnZ s f x‖^2) (16:ℝ),mul_sum,mul_div_assoc]
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]
  calc
    _ ≤ 16 * ∑ j ∈ range ⌊X⌋₊, (B*((j:ℝ)+1)⁻¹ + D) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj' => ?_) (by norm_num)
      have hle := (Nat.le_floor_iff (show 0 ≤ X by linarith)).mp (mem_range.mp hj' : j+1 ≤ ⌊X⌋₊)
      have h := hs (j+1) (by omega) hle
      unfold F
      simp_rw [nnConv s f _ b hb]
      rw [integral_div,nnParseval,div_le_iff₀ (by positivity)]
      push_cast at h
      exact h.trans_eq (by field_simp <;> ring)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (nnHarm hx) hp,
        mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ X by linarith)) hd]


-- Weighted product bound adapted from SN13.Part2.
lemma pair_energy {N : ℕ} {X E₁ E₂ : ℝ} (hXp : 4 ≤ X) (hN : (N:ℝ) = 16*X)
    (I : Finset ℕ) (g₁ g₂ : ℕ → ℂ) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hf₁ : (∫ r in nnI, ‖nnZ I g₁ r‖ ^ 2 * nnWeight X r) ≤ E₁^2)
    (hf₂ : (∫ r in nnI, ‖nnZ I g₂ r‖ ^ 2 * nnWeight X r) ≤ E₂^2) :
    ‖∑ n ∈ I, ∑ m ∈ I.filter (fun m => n+m ≤ N), g₁ n*g₂ m‖ ≤ 24*E₁*E₂ := by
  rw [← nnTriple I g₁ g₂ N]
  have hfloor : ⌊2*(8*X)⌋₊ + 1 = N + 1 := by
    rw [show 2*(8*X) = (N:ℝ) by linarith, Nat.floor_natCast]
  let T : ℝ → ℂ := fun r => nnZ I g₁ r * nnZ I g₂ r * conj (nnK (N + 1) r)
  have hiT : IntegrableOn T nnI :=
    (((nnZc I g₁).mul (nnZc I g₂)).mul (nnKc (N + 1)).star).continuousOn.integrableOn_Icc
  have hi1 : IntegrableOn (fun r => (24 / 2 : ℝ) * (E₂ / E₁) * (‖nnZ I g₁ r‖ ^ 2 * nnWeight X r)) nnI :=
    (nnWint hXp I g₁).const_mul _
  have hi2 : IntegrableOn (fun r => (24 / 2 : ℝ) * (E₁ / E₂) * (‖nnZ I g₂ r‖ ^ 2 * nnWeight X r)) nnI :=
    (nnWint hXp I g₂).const_mul _
  refine (norm_integral_le_integral_norm T).trans ?_
  refine (integral_mono_ae hiT.norm (hi1.add hi2) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (s := nnI) measurableSet_Icc] with r hr
    have hK : ‖conj (nnK (N + 1) r)‖ ≤ 24 * nnWeight X r := by
      rw [RCLike.norm_conj, ← hfloor]
      refine (nnKUpper hr (by linarith : 4 ≤ 8*X)).trans ?_
      unfold nnWeight
      split
      · linarith
      rw [min_def X]
      split
      · linarith [min_le_left (8*X) (1/|r|)]
      · have : 0 ≤ 1/|r| := by positivity
        linarith [min_le_right (8*X) (1/|r|)]
    have ham : ‖nnZ I g₁ r‖ * ‖nnZ I g₂ r‖ ≤
        (1 / 2 : ℝ) * (E₂ / E₁) * ‖nnZ I g₁ r‖ ^ 2 + (1 / 2 : ℝ) * (E₁ / E₂) * ‖nnZ I g₂ r‖ ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (E₂ / E₁) * ‖nnZ I g₁ r‖ - Real.sqrt (E₁ / E₂) * ‖nnZ I g₂ r‖) ^ 2 :=
        sq_nonneg _
      have h1 : Real.sqrt (E₂ / E₁) ^ 2 = E₂ / E₁ := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (E₁ / E₂) ^ 2 = E₁ / E₂ := Real.sq_sqrt (by positivity)
      have h3 : Real.sqrt (E₂ / E₁) * Real.sqrt (E₁ / E₂) = 1 := by
        rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hE₁.ne', div_self hE₂.ne', Real.sqrt_one]
      have hsq' :
          Real.sqrt (E₂ / E₁) ^ 2 * ‖nnZ I g₁ r‖ ^ 2 -
            2 * (Real.sqrt (E₂ / E₁) * Real.sqrt (E₁ / E₂)) * (‖nnZ I g₁ r‖ * ‖nnZ I g₂ r‖) +
            Real.sqrt (E₁ / E₂) ^ 2 * ‖nnZ I g₂ r‖ ^ 2 ≥ 0 := by
        nlinarith [hsq]
      rw [h1, h2, h3] at hsq'
      linarith
    have hprod : ‖T r‖ ≤ (‖nnZ I g₁ r‖ * ‖nnZ I g₂ r‖) * (24 * nnWeight X r) := by
      unfold T
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left hK (by positivity)
    refine hprod.trans ((mul_le_mul_of_nonneg_right ham (mul_nonneg (by norm_num) (nnW0 hXp r).1)).trans_eq ?_)
    simp only [Pi.add_apply]
    ring
  simp only [Pi.add_apply]
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hf₁ (by positivity))
    (mul_le_mul_of_nonneg_left hf₂ (by positivity))).trans_eq ?_
  field_simp [hE₁.ne', hE₂.ne']
  ring

end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

variable {N : ℕ} {f : Sq} {C h Y : ℝ}

def blockC (C : ℝ) := 240*C^2+3000
lemma block_pos (C : ℝ) : 0 < blockC C := by unfold blockC; positivity
lemma wn (N : ℕ) (f : Sq) (h x : ℝ) : 0 ≤ win N f h x := sq_nonneg _

lemma win_int (N : ℕ) (f : Sq) (h l r : ℝ) :
    IntegrableOn (win N f h) (Set.Icc l r) := by
  have hm : Measurable (win N f h) := by
    unfold win
    simp_rw [sum_filter]
    apply Measurable.pow_const
    apply Measurable.norm
    refine Finset.measurable_sum _ fun n _ => Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add measurable_const))
  refine (integrableOn_const (C:=(∑ n ∈ J N, ‖f n‖)^2) (measure_Icc_lt_top.ne)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,win,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => norm_nonneg _))) 2

lemma win_diff (N : ℕ) (f : Sq) (h x : ℝ) (hh : 0 ≤ h) :
    win N f h x = ‖ps N f (x+h)-ps N f x‖^2 := by
  unfold ps win
  rw [← sum_sub_distrib,sum_filter]
  congr 2
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> first | simp_all only [sub_self,sub_zero] <;> grind

lemma win_cover {l r : ℝ} (hr : 2*N ≤ r) (hz : ∀ x, x < l → win N f h x = 0) :
    (∫ x : ℝ, win N f h x) = ∫ x in Set.Icc l r, win N f h x := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Set.Icc l r
  · rw [Set.indicator_of_mem hx]
  rw [Set.indicator_of_notMem hx]
  by_cases he : x < l
  · exact hz x he
  have hxr : r < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt he,h⟩
  have ht : (J N).filter (fun n : ℕ => x < (n:ℝ) ∧ (n:ℝ) ≤ x+h) = ∅ := by
    refine filter_eq_empty_iff.mpr fun n hn h => ?_
    have hu : (n:ℝ) ≤ 2*N := by exact_mod_cast (mem_Icc.mp hn).2
    linarith [h.1]
  simp [win,ht]

lemma block (hn : 0 < (N:ℝ)) (hl : 1 ≤ log N) (hc : 0 < C)
    (hs : Spectral N f C) (hh : 1 ≤ h) (hy : h ≤ Y) (hyN : Y ≤ 2*N) :
    (∫ x in Set.Icc Y (2*Y), win N f h x) ≤ blockC C*h*N*log N^2 := by
  obtain ⟨w,D,hi,hp,ha,hb⟩ := hs
  obtain ⟨mf,K,hK,hf⟩ := nqRegular 1 (2*N) w D hi
  let q := nqPref 1 (2*N) w D
  let g := fun x : ℝ => ‖q (log (x+h))-q (log x)‖^2
  have hy' : 0 < Y := by linarith
  have hgi : IntegrableOn g (Set.Icc Y (2*Y)) := nqIntDif q h Y K mf hf
  have he := add_ok q Y h K (2*(C*√N*log N)^2) 0 2 mf hy' (by linarith)
    hy hK (by positivity) le_rfl (by norm_num) hf
    (fun d hd => log_bound hn hc hi ha hb hl d hd.1)
  have hu : IntegrableOn (fun _ : ℝ => (800:ℝ)) (Set.Icc Y (2*Y)) := integrableOn_const measure_Icc_lt_top.ne
  refine (setIntegral_mono_on (win_int _ _ _ _ _) ((hgi.const_mul 2).add hu)
    measurableSet_Icc ?_).trans ?_
  · intro x hx
    have h1 : 0 < x := hy'.trans_le hx.1
    have h2 : 0 < x+h := by linarith
    have h3 := (norm_sub_le (ps N f (x+h)-q (log (x+h))) (ps N f x-q (log x))).trans
      (add_le_add (hp _ h2) (hp _ h1))
    rw [sub_sub_sub_comm] at h3
    let z := q (log (x+h))-q (log x)
    have hs' : ‖ps N f (x+h)-ps N f x‖ ≤ 20 + ‖z‖ := by
      linarith [norm_sub_norm_le (ps N f (x+h)-ps N f x) z]
    rw [win_diff _ _ _ _ (by linarith)]
    change _ ≤ 2*‖z‖^2 + 800
    nlinarith [sq_nonneg (‖z‖-20),norm_nonneg (ps N f (x+h)-ps N f x)]
  simp only [Pi.add_apply]
  rw [integral_add (hgi.const_mul 2) hu,integral_const_mul,setIntegral_const,
    volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans ?_
  have eq : 30*Y*(2*(C*√N*log N)^2*(2*h/Y)+0*(2*h/Y)^2+2) =
      120*C^2*h*N*log N^2 + 60*Y := by
    rw [mul_pow,mul_pow,sq_sqrt hn.le]
    field_simp <;> ring
  rw [eq,blockC]
  have ht : (N:ℝ) ≤ h*N*log N^2 :=
    (le_mul_of_one_le_left hn.le hh).trans (le_mul_of_one_le_right
      (mul_nonneg (by linarith) hn.le) (one_le_pow₀ hl))
  linarith

lemma chain (hn : 0 < (N:ℝ)) (hl : 1 ≤ log N) (hc : 0 < C)
    (hs : Spectral N f C) (hh : 1 ≤ h) (hy : h ≤ Y) (k : ℕ) :
    (∫ x in Set.Icc Y (min (2*(N:ℝ)) (Y*2^k)), win N f h x) ≤
      k * (blockC C*h*N*log N^2) := by
  have hp : 0 ≤ blockC C*h*N*log N^2 := by have := block_pos C; have hh' : 0 < h := (by linarith); positivity
  induction k with
  | zero =>
    by_cases hu : Y ≤ 2*N
    · simp [min_eq_right hu]
    have hq : min (2*(N:ℝ)) (Y*2^0) < Y := lt_of_le_of_lt (min_le_left _ _) (lt_of_not_ge hu)
    simp [Set.Icc_eq_empty_of_lt hq]
  | succ k ih =>
    let z := Y*2^k
    have hz : Y ≤ z := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
    rw [pow_succ,← mul_assoc,Nat.cast_succ,add_mul,one_mul]
    change (∫ x in Set.Icc Y (min (2*(N:ℝ)) (z*2)), win N f h x) ≤ _
    by_cases he : 2*N ≤ z
    · rw [min_eq_left (by linarith : 2*N ≤ z*2)]
      rw [min_eq_left he] at ih
      exact ih.trans (le_add_of_nonneg_right hp)
    have hz' := le_of_not_ge he
    rw [min_eq_right hz'] at ih
    have hs' := block hn hl hc hs hh (hy.trans hz) hz'
    have hu : min (2*(N:ℝ)) (z*2) ≤ 2*z := (min_le_right _ _).trans_eq (mul_comm z 2)
    refine (setIntegral_mono_set (s := Set.Icc Y (min (2*(N:ℝ)) (z*2))) (win_int N f h Y (2*z))
      (Eventually.of_forall fun x => wn _ _ _ x) (Eventually.of_forall fun x hx => ⟨hx.1,hx.2.trans hu⟩)).trans ?_
    have hi (a b : ℝ) : IntervalIntegrable (win N f h) volume a b :=
      intervalIntegrable_iff.mpr ((win_int _ _ _ _ _).mono_set Set.Ioc_subset_Icc_self)
    have hsub (a b : ℝ) (hab : a ≤ b) : (∫ x in Set.Icc a b, win N f h x) =
        ∫ x in a..b, win N f h x := by rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab]
    rw [hsub _ _ (by linarith),← intervalIntegral.integral_add_adjacent_intervals (hi Y z) (hi z (2*z)),
      ← hsub _ _ hz,← hsub z _ (by linarith)]
    exact add_le_add ih hs'
end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

variable {N : ℕ} {f : Sq} {C B D : ℝ}

def en (N : ℕ) (f : Sq) :=
  ∫ x in nnI, ‖nnZ (J N) f x‖^2 * nnWeight ((N:ℝ)/16) x

lemma base (hn : (64:ℝ) ≤ N) : 1 ≤ log N := by
  rw [← Real.exp_le_exp,Real.exp_log (by linarith)]
  linarith [exp_one_lt_d9]

lemma energy_aux (hn : (64:ℝ) ≤ N) (hp : 0 ≤ B) (hd : 0 ≤ D)
    (hs : ∀ h : ℝ, 1 ≤ h → h ≤ N/16 → (∫ x : ℝ, win N f h x) ≤ h*B + D*h^2) :
    en N f ≤ 48*B*log N + D*N := by
  refine (nnEnergy hd (show 4 ≤ (N:ℝ)/16 by linarith) hp (J N) f (2*N)
    (fun n hi => (mem_Icc.mp hi).2) ?_).trans ?_
  · intro h hh hu
    rw [← nnDiscrete (J N) f h (2*N) (fun n hi => (mem_Icc.mp hi).2)]
    exact hs h (by exact_mod_cast hh) hu
  have hl : log ((N:ℝ)/16) ≤ log N := log_le_log (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hl hp]

def leftC (C : ℝ) := 192 * blockC C
def rightC (C : ℝ) := 240 * blockC C + 8*C^2

lemma en_left (hn : (64:ℝ) ≤ N) (hc : 0 < C) (hs : Spectral N f C)
    (hz : ∀ n ∈ J N, (n:ℝ) < N/4 → f n = 0) :
    en N f ≤ leftC C * N * log N^3 := by
  have hpos : (0:ℝ) < N := by linarith
  have hl := base hn
  have hp := block_pos C
  refine (energy_aux (f := f) hn (by positivity : 0 ≤ 4*blockC C*N*log N^2)
    (le_refl (0:ℝ)) ?_).trans_eq (by unfold leftC;ring)
  intro h hh hu
  have he := chain hpos hl hc hs hh (Y := (N:ℝ)/8) (by linarith) 4
  rw [min_eq_left (by norm_num; linarith : 2*(N:ℝ) ≤ (N:ℝ)/8*2^4)] at he
  rw [win_cover (le_refl (2*(N:ℝ))) (l := (N:ℝ)/8) ?_]
  · exact he.trans_eq (by norm_num;ring)
  intro x hx
  unfold win
  rw [sum_eq_zero, norm_zero,zero_pow (by decide : 2 ≠ 0)]
  intro n hi
  obtain ⟨hj,_,hk⟩ := mem_filter.mp hi
  exact hz n hj (by linarith)

lemma blocks_needed (hn : (64:ℝ) ≤ N) : ∃ k : ℕ, (k:ℝ) ≤ 5*log N ∧ 2*(N:ℝ) ≤ (2:ℝ)^k := by
  have hl := base hn
  let k := ⌈4*log N⌉₊
  have hlo : 4*log N ≤ k := Nat.le_ceil _
  have hh : (k:ℝ) < 4*log N+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨k,by linarith,?_⟩
  have hb : 1/2 ≤ log 2 := by linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) (by linarith : (N:ℝ) ≠ 0)]
  nlinarith [show log 2 ≤ 1 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]]

lemma en_right (hn : (64:ℝ) ≤ N) (hc : 0 < C) (hs : Spectral N f C)
    (hp : ∀ h : ℝ, 1 ≤ h → h ≤ N/16 → ∀ x : ℝ, x ≤ 2*h → ‖ps N f x‖ ≤ C*√h*log N^2) :
    en N f ≤ rightC C * N * log N^4 := by
  have hpos : (0:ℝ) < N := by linarith
  have hl := base hn
  have hb := block_pos C
  refine (energy_aux (f := f) hn (by positivity : 0 ≤ 5*blockC C*N*log N^3)
    (by positivity : 0 ≤ 8*C^2*log N^4) ?_).trans_eq (by unfold rightC;ring)
  intro h hh hu
  have hh0 : 0 < h := by linarith
  obtain ⟨k,hk,h2⟩ := blocks_needed hn
  have ht := chain hpos hl hc hs hh le_rfl k
  rw [min_eq_left (h2.trans (le_mul_of_one_le_left (by positivity) hh))] at ht
  have he : (∫ x in Set.Icc h (2*N), win N f h x) ≤ h*(5*blockC C*N*log N^3) := by
    exact ht.trans ((mul_le_mul_of_nonneg_right hk (by positivity :
      0 ≤ blockC C*h*N*log N^2)).trans_eq (by ring))
  have h0 : (∫ x in Set.Icc (-h) h, win N f h x) ≤ 8*C^2*log N^4*h^2 := by
    refine (setIntegral_mono_on (win_int N f h (-h) h)
      (integrableOn_const (C := (2*(C*√h*log N^2))^2) measure_Icc_lt_top.ne) measurableSet_Icc ?_).trans_eq ?_
    · intro x hx
      rw [win_diff _ _ _ _ hh0.le]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        ((add_le_add (hp h hh hu (x+h) (by linarith [hx.2]))
          (hp h hh hu x (by linarith [hx.2]))).trans_eq (two_mul _).symm)) 2
    rw [setIntegral_const,volume_real_Icc,max_eq_left (by linarith),smul_eq_mul,
      mul_pow,mul_pow,mul_pow,sq_sqrt hh0.le]
    ring
  rw [win_cover (le_refl (2*(N:ℝ))) (l := -h) ?_]
  · have hi (a b : ℝ) : IntervalIntegrable (win N f h) volume a b :=
      intervalIntegrable_iff.mpr ((win_int _ _ _ _ _).mono_set Set.Ioc_subset_Icc_self)
    have hsub (a b : ℝ) (hab : a ≤ b) : (∫ x in Set.Icc a b, win N f h x) =
        ∫ x in a..b, win N f h x := by rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab]
    rw [hsub _ _ (by linarith),← intervalIntegral.integral_add_adjacent_intervals (hi _ h) (hi h _),
      ← hsub _ h (by linarith),← hsub h _ (by linarith),add_comm]
    exact add_le_add he h0
  intro x hx
  unfold win
  rw [sum_eq_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  intro n hi
  linarith [(mem_filter.mp hi).2.2,show (0:ℝ) ≤ n by positivity]
end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

open Complex (I)
variable {N m : ℕ} {t : ℝ}

def e (x : ℝ) := Complex.exp ((x:ℂ)*I)
def osc (t : ℝ) (n : ℕ) := e (-t*log n)
def lam (t : ℝ) (n : ℕ) := (vonMangoldt n:ℂ)*osc t n
def sharp (m : ℕ) (t : ℝ) := (m:ℂ)^(1-(t:ℂ)*I)/(1-(t:ℂ)*I)
def sm (m : ℕ) (t : ℝ) := K m (1-(t:ℂ)*I)
def raw (m : ℕ) (t : ℝ) := ∑ n ∈ range (m+1), lam t n
def tri (m : ℕ) (t : ℝ) := ∑ n ∈ range (m+1), lam t n*((m:ℂ)-n)
lemma e_norm (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma phase_eq (v : ℝ) (n : ℕ) : phase v (log n) = osc (2*π*v) n := by
  unfold phase nqPhase osc e
  congr 3
  ring
lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp [e,add_mul,Complex.exp_add]

lemma chione (n : ℕ) : chi (n : ZMod 1) = 1 :=
  MulChar.one_apply ((ZMod.isUnit_iff_coprime n 1).mpr (Nat.coprime_one_right _))

lemma freq_bd {v y : ℝ} (hn : (64:ℝ) ≤ N) (hv : |v| ≤ (N:ℝ)^8) (hy : |y| ≤ N) :
    |2*π*v+y| ≤ (N:ℝ)^9 := by
  have hn8 : (N:ℝ) ≤ (N:ℝ)^8 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ (N:ℝ)) (by decide : 1 ≤ 8)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π),pow_succ (N:ℝ) 8]
  nlinarith [mul_le_mul_of_nonneg_right (show 2*π ≤ 8 by linarith [pi_lt_four]) (abs_nonneg v)]

lemma log12 (hn : (64:ℝ) ≤ N) (hm : m ≤ 2*N) (ht : |t| ≤ (N:ℝ)^9) :
    4*(2*|t|+((m:ℝ)+2)^3+4) ≤ (N:ℝ)^12 := by
  have hm' : (m:ℝ) ≤ 2*N := by exact_mod_cast hm
  have hp := pow_le_pow_left₀ (by positivity) (by linarith : (m:ℝ)+2 ≤ 3*(N:ℝ)) 3
  have h3 := pow_le_pow_right₀ (by linarith : 1 ≤ (N:ℝ)) (by decide : 3 ≤ 9)
  have h9 := one_le_pow₀ (by linarith : 1 ≤ (N:ℝ)) (n := 9)
  have hs : (150:ℝ) ≤ (N:ℝ)^3 := by
    linarith [pow_le_pow_left₀ (by norm_num) hn 3]
  linarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (N:ℝ)^9)]

def rawC := 144*FrontierTwist.primTwistedConst
lemma rc_pos : 0 < rawC := by
  have := FrontierTwist.primTwistedConst_pos
  unfold rawC
  positivity

lemma raw_bd (rh : RiemannHypothesis) (hn : (64:ℝ) ≤ N) (hm : m ≤ 2*N)
    (hm1 : 1 ≤ m) (ht : |t| ≤ (N:ℝ)^9) :
    ‖raw m t-sharp m t‖ ≤ rawC*√((m:ℝ)+1)*log N^2 := by
  have he := FrontierTwist.primitive_twisted_vonMangoldt_bound chi
    DirichletCharacter.isPrimitive_one_level_one hm1 t (on_line rh)
  dsimp only at he
  simp only [chione,one_mul,show chi = 1 by rfl,ite_true,Nat.cast_one,mul_one,add_assoc,
    show (2:ℝ)+2=4 by norm_num] at he
  let U := 4*(2*|t|+((m:ℝ)+2)^3+4)
  have hu : 1 ≤ U := by unfold U; linarith [abs_nonneg t,show 0 ≤ ((m:ℝ)+2)^3 by positivity]
  have hl : log U ≤ 12*log N := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using log_le_log (by linarith : 0 < U) (log12 hn hm ht)
  have hp := FrontierTwist.primTwistedConst_pos
  have ht' : ‖raw m t-sharp m t‖ ≤ FrontierTwist.primTwistedConst*√((m:ℝ)+1)*log U^2 := by
    simpa only [U,raw,lam,osc,e,sharp,FrontierTwist.phase,chi,chione,one_mul,add_assoc] using he
  refine ht'.trans ?_
  unfold rawC
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg hu) hl 2)
    (by positivity : 0 ≤ FrontierTwist.primTwistedConst*√((m:ℝ)+1))).trans_eq (by ring)

lemma tri_bd (rh : RiemannHypothesis) (hn : (64:ℝ) ≤ N) (hm : m ≤ 2*N)
    (hm1 : 1 ≤ m) (ht : |t| ≤ (N:ℝ)^9) :
    ‖tri m t-sm m t‖ ≤ 13*smoothC*((m:ℝ)*√m)*log N := by
  have hu := log12 hn hm ht
  have hm' := pow_le_pow_left₀ (by positivity) (by linarith : (m:ℝ)+1 ≤ (m:ℝ)+2) 3
  have h1 : 0 ≤ ((m:ℝ)+1)^3 := by positivity
  have hp : 2 ≤ (N:ℝ)^12 := by linarith [abs_nonneg t]
  have he := tri_perron rh hm1 hp (by linarith [abs_nonneg t]) (by linarith [abs_nonneg t])
  have hh : tri m t = shiftedTriangularTwist chi t m := by
    unfold tri shiftedTriangularTwist
    exact sum_congr rfl fun n _ => by rw [chione,one_mul];rfl
  rw [hh,sm]
  refine he.trans ?_
  have hl : log ((N:ℝ)^12+4) ≤ 13*log N := by
    have h : (N:ℝ)^12+4 ≤ (N:ℝ)^13 := by rw [pow_succ (N:ℝ) 12]; nlinarith
    simpa only [Real.log_pow,Nat.cast_ofNat] using log_le_log (by positivity) h
  have := sc_pos
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ smoothC*((m:ℝ)*√m))).trans_eq (by ring)

lemma sm_bd (hm : 1 ≤ m) (t : ℝ) : ‖sm m t‖ ≤ 16*(m:ℝ)^2*bell t := by
  have hp : (0:ℝ) < m := by positivity
  have h := k_bound hp (s := 1-(t:ℂ)*I) (by simp; norm_num)
  rw [sm]
  convert h using 1
  rw [Complex.sub_re,Complex.one_re,show ((t:ℂ)*I).re = 0 by simp,
    show (1-(t:ℂ)*I).im = -t by simp,show (1:ℝ)-0+1 = ((2:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]
  simp [bell]

end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

open Complex (I)
variable {N m : ℕ}

def hat (m : ℕ) (n : ℕ) : ℝ := if n ≤ m then 1-(n:ℝ)/m else 0
def dens (m : ℕ) : ℝ → ℂ := (Set.Iic (log m)).indicator (fun u : ℝ =>
  (exp u:ℂ)*(1-(exp u:ℂ)/m))
def ref (m : ℕ) (x : ℝ) : ℝ :=
  min x m - (min x m)^2/(2*m)
def cent (m : ℕ) (n : ℕ) : ℝ := ref m n - ref m (n-1:ℕ)

lemma dens_int (m : ℕ) : Integrable (dens m) := by
  apply (integrable_indicator_iff measurableSet_Iic).mpr
  have hi := integrableOn_exp_mul_complex_Iic (by norm_num : 0 < (1:ℂ).re) (log m)
  have hj := integrableOn_exp_mul_complex_Iic (by norm_num : 0 < (2:ℂ).re) (log m)
  refine (hi.sub (hj.div_const (m:ℂ))).congr_fun ?_ measurableSet_Iic
  intro u _
  simp only [Pi.sub_apply,one_mul,two_mul,Complex.exp_add,Complex.ofReal_exp]
  ring

def densityPart (m : ℕ) (t u : ℝ) :=
  (exp u:ℂ)*(1-(exp u:ℂ)/m)*e (-t*u)

lemma dpart_int (m : ℕ) (t y : ℝ) :
    (∫ u in Set.Iic y, densityPart m t u) =
    Complex.exp ((1-(t:ℂ)*I)*y)/(1-(t:ℂ)*I) -
      Complex.exp ((2-(t:ℂ)*I)*y)/(2-(t:ℂ)*I)/(m:ℂ) := by
  let s : ℂ := 1-(t:ℂ)*I
  let r : ℂ := 2-(t:ℂ)*I
  have hs : 0 < s.re := by simp [s]
  have hr : 0 < r.re := by simp [r]
  have he (u : ℝ) : densityPart m t u = Complex.exp (s*u)-Complex.exp (r*u)/(m:ℂ) := by
    have h1 : s*u = u + ↑(-t*u)*I := by unfold s;push_cast;ring
    have h2 : r*u = u + u + ↑(-t*u)*I := by unfold r;push_cast;ring
    rw [h1,h2,Complex.exp_add, Complex.exp_add ((u:ℂ)+u),Complex.exp_add]
    unfold densityPart e
    rw [Complex.ofReal_exp]
    ring
  simp_rw [he]
  rw [integral_sub (integrableOn_exp_mul_complex_Iic hs y)
    ((integrableOn_exp_mul_complex_Iic hr y).div_const _),integral_div,
    integral_exp_mul_complex_Iic hs,integral_exp_mul_complex_Iic hr]

lemma dens_tf (hm : 1 ≤ m) (v : ℝ) :
    (∫ u : ℝ, dens m u*phase v u) = sm m (2*π*v)/(m:ℂ) := by
  let t := 2*π*v
  have hm' : (0:ℝ) < m := by positivity
  have he (u : ℝ) : dens m u*phase v u =
      (Set.Iic (log m)).indicator (densityPart m t) u := by
    have h : phase v u = e (-t*u) := by
      unfold phase nqPhase e t
      congr 3
      ring
    by_cases hu : u ∈ Set.Iic (log m)
    · rw [h,dens,Set.indicator_of_mem hu,Set.indicator_of_mem hu]; rfl
    rw [dens,Set.indicator_of_notMem hu,Set.indicator_of_notMem hu,zero_mul]
  simp_rw [he]
  rw [integral_indicator measurableSet_Iic,dpart_int]
  let s : ℂ := 1-(t:ℂ)*I
  have heq (z : ℂ) : Complex.exp (z*log m) = ((m:ℝ):ℂ)^z := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm'.ne'),Complex.ofReal_log hm'.le,mul_comm]
  rw [heq,heq,show 2-(t:ℂ)*I = s+1 by unfold s;ring]
  change ((m:ℝ):ℂ)^s/s-((m:ℝ):ℂ)^(s+1)/(s+1)/(m:ℂ) = K m s/(m:ℂ)
  have h1 : s ≠ 0 := fun h => by have hh := congrArg Complex.re h; simp [s] at hh
  have h2 : s+1 ≠ 0 := fun h => by have hh := congrArg Complex.re h; norm_num [s] at hh
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm'.ne'
  rw [K,Complex.ofReal_natCast,Complex.cpow_add _ _ hn,Complex.cpow_one]
  field_simp
  <;> ring

lemma dens_ref (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    (∫ u in Set.Iic (log x), dens m u) = (ref m x:ℂ) := by
  have h : 0 < min x (m:ℝ) := lt_min hx (by positivity)
  have hd : (fun u : ℝ => (exp u:ℂ)*(1-(exp u:ℂ)/m)) = densityPart m 0 := by
    funext u; simp [densityPart,e]
  have he : min (log x) (log m) = log (min x m) := by
    rcases le_total x (m:ℝ) with h'|h'
    · rw [min_eq_left h',min_eq_left (log_le_log hx h')]
    · rw [min_eq_right h',min_eq_right (log_le_log (by positivity) h')]
  unfold dens
  rw [hd,setIntegral_indicator measurableSet_Iic,Set.Iic_inter_Iic,
    he,dpart_int]
  simp [ref,← Complex.ofReal_exp,two_mul,Complex.exp_add,Real.exp_log h]
  <;> ring

lemma ref_inc (hm : 1 ≤ m) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    |ref m y-ref m x| ≤ y-x := by
  let a := min x (m:ℝ)
  let b := min y (m:ℝ)
  have ha : 0 ≤ a := le_min hx (by positivity)
  have h1 : a ≤ b := min_le_min hy le_rfl
  have h2 : b ≤ m := min_le_right _ _
  have h3 : b-a ≤ y-x := by unfold a b; simp only [min_def];split_ifs <;> linarith
  have ht : (0:ℝ) < m := by positivity
  have eq : ref m y-ref m x = b-a-(b^2-a^2)/(2*m) := by unfold ref a b;ring
  have hl : 0 ≤ (b^2-a^2)/(2*m) := div_nonneg (by nlinarith) (by positivity)
  have hu : (b^2-a^2)/(2*m) ≤ b-a := (div_le_iff₀ (by positivity : (0:ℝ)<2*m)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left (show a+b ≤ 2*m by linarith) (sub_nonneg.mpr h1)])
  rw [eq,abs_of_nonneg (by linarith)]
  linarith

lemma ref_ps (hm : 1 ≤ m) (hM : m ≤ 2*N) {x : ℝ} (hx : 0 < x) :
    ‖ps N (fun n => (cent m n:ℂ)) x - (ref m x:ℂ)‖ ≤ 1 := by
  let k := min ⌊x⌋₊ (2*N)
  have he : (J N).filter (fun n : ℕ => (n:ℝ) ≤ x) = Ico 1 (k+1) := by
    ext n
    simp only [J,mem_filter,mem_Icc,mem_Ico,← Nat.le_floor_iff hx.le,k]
    omega
  have hf : (∑ n ∈ Ico 1 (k+1), cent m n) = ref m k := by
    have hsum := sum_Ico_sub (fun n => ref m (n-1:ℕ)) (show 1 ≤ k+1 by omega)
    simpa [cent,show ref m 0 = 0 by simp [ref]] using hsum
  rw [ps,← sum_filter,he,← Complex.ofReal_sum,hf,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_sub_comm]
  by_cases hh : ⌊x⌋₊ ≤ 2*N
  · rw [show k = ⌊x⌋₊ from min_eq_left hh]
    exact (ref_inc hm (by positivity) (Nat.floor_le hx.le)).trans (by linarith [Nat.lt_floor_add_one x])
  have h1 : m ≤ k := le_min (by omega) hM
  have h2 : (k:ℝ) ≤ x := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hx.le)
  have h3 : (m:ℝ) ≤ k := by exact_mod_cast h1
  simp [ref,min_eq_right h3,min_eq_right (h3.trans h2)]
end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

variable {N m : ℕ}

lemma pref_log (N : ℕ) (w : Sq) (D : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    nqPref 1 (2*N) w D (log x) = ps N w x - ∫ y in Set.Iic (log x), D y := by
  unfold nqPref ps J
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have hn' : 0 < (n:ℝ) := by have := (mem_Icc.mp hn).1; positivity
  simp only [Real.log_le_log_iff hn' hx]

lemma ps_sub (N : ℕ) (a b : Sq) (x : ℝ) : ps N (a-b) x = ps N a x - ps N b x := by
  simp only [ps,← sum_filter, Pi.sub_apply,sum_sub_distrib]

lemma ps_add (N : ℕ) (a b : Sq) (x : ℝ) : ps N (a+b) x = ps N a x + ps N b x := by
  simp only [ps,← sum_filter,Pi.add_apply,sum_add_distrib]

lemma sum0 (m : ℕ) (w : Sq) (hw : w 0 = 0) :
    ∑ n ∈ Icc 1 m, w n = ∑ n ∈ range (m+1), w n := by
  rw [show Icc 1 m = Ico 1 (m+1) by ext n;simp only [mem_Icc,mem_Ico];omega,
    sum_Ico_eq_sub w (by omega),sum_range_one,hw,sub_zero]

def atom (m : ℕ) (n : ℕ) := (vonMangoldt n:ℂ)*(hat m n:ℂ)
def subtr (m : ℕ) : Sq := fun n => (cent m n:ℂ)
def wf (N : ℕ) := atom (2*N)+atom (2*N)-atom N
def df (N : ℕ) := dens (2*N)+dens (2*N)-dens N
def prime (N : ℕ) := wf N - (subtr (2*N)+subtr (2*N)-subtr N)

lemma proj (N : ℕ) (n : ℕ) (hn : n ≤ N) (hl : 1 ≤ n) :
    prime N n = ↑(vonMangoldt n - 1:ℝ) := by
  have hn0 : 0 < N := by omega
  have hp : (N:ℝ) ≠ 0 := by positivity
  have hn' : n ≤ 2*N := by omega
  have h1 : (n:ℝ) ≤ N := by exact_mod_cast hn
  have h2 : (n:ℝ) ≤ 2*N := by linarith
  have h3 : (n:ℝ)-1 ≤ N := by linarith
  have h4 : (n:ℝ)-1 ≤ 2*N := by linarith
  unfold prime wf
  simp only [Pi.sub_apply,Pi.add_apply,atom,hat,ite_eq_left hn,ite_eq_left hn',subtr,cent,ref,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hl,Nat.cast_one,min_eq_left h1,min_eq_left h2,
    min_eq_left h3,min_eq_left h4]
  push_cast
  have hc : (N:ℂ) ≠ 0 := by exact_mod_cast hp
  field_simp
  <;> ring

lemma atom_eq (hm : 1 ≤ m) (hu : m ≤ 2*N) (v : ℝ) :
    (∑ n ∈ J N, atom m n * phase v (log n)) = tri m (2*π*v)/(m:ℂ) := by
  have hp : (m:ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold tri
  rw [← sum0 m _ (by simp [lam]),Finset.sum_div]
  symm
  trans ∑ n ∈ Icc 1 m, atom m n * phase v (log n)
  · refine sum_congr rfl fun n hn => ?_
    rw [phase_eq,atom,hat,ite_eq_left (mem_Icc.mp hn).2,lam]
    push_cast
    field_simp
    <;> ring
  exact sum_subset (Icc_subset_Icc le_rfl hu) fun n hn h => by
    have hh : ¬ n ≤ m := fun h' => h (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,h'⟩)
    simp [atom,hat,hh]

lemma tf_atom (hm : 1 ≤ m) (hu : m ≤ 2*N) (v : ℝ) :
    tf N (atom m) (dens m) v = (tri m (2*π*v)-sm m (2*π*v))/(m:ℂ) := by
  rw [tf,atom_eq hm hu,dens_tf hm,sub_div]

lemma phase_int (D : ℝ → ℂ) (hi : Integrable D) (v : ℝ) :
    Integrable (fun y => D y*phase v y) := by
  refine Integrable.mono' hi.norm (hi.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable
    (by unfold phase nqPhase;fun_prop))) ?_
  exact Eventually.of_forall fun x => by rw [norm_mul,phase_abs,mul_one]

lemma tf_prime (N : ℕ) (v : ℝ) :
    tf N (wf N) (df N) v = tf N (atom (2*N)) (dens (2*N)) v +
      tf N (atom (2*N)) (dens (2*N)) v - tf N (atom N) (dens N) v := by
  have hi := phase_int _ (dens_int (2*N)) v
  have hj := phase_int _ (dens_int N) v
  simp only [tf,wf,df,Pi.sub_apply,Pi.add_apply,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  have h2 : Integrable (fun y => dens (2*N) y * phase v y + dens (2*N) y * phase v y) := hi.add hi
  rw [integral_sub h2 hj,integral_add hi hi]
  ring
end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

variable {N m : ℕ}
lemma simple_cap {n : ℕ} (hi : n ∈ J N) :
    vonMangoldt n ≤ 2*(N:ℝ) := by
  have h : (n:ℝ) ≤ 2*N := by exact_mod_cast (mem_Icc.mp hi).2
  exact vonMangoldt_le_log.trans ((log_le_self (by positivity)).trans h)

lemma tfh (hm : 1 ≤ m) (hu : m ≤ 2*N) (hn : (64:ℝ) ≤ N) (v : ℝ) :
    ‖tf N (atom m) (dens m) v‖ ≤ 6*(N:ℝ)^2 := by
  have h1 : 0 < (m:ℝ) := by positivity
  have h2 : (m:ℝ) ≤ 2*N := by exact_mod_cast hu
  have ha (n : ℕ) (hi : n ∈ J N) : ‖atom m n*phase v (log n)‖ ≤ 2*N := by
    rw [norm_mul,phase_abs,mul_one,atom,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_right vonMangoldt_nonneg ?_).trans (simple_cap hi)
    unfold hat
    split
    · rename_i h
      have h3 : (n:ℝ)/m ≤ 1 := (div_le_one h1).mpr (by exact_mod_cast h)
      rw [abs_of_nonneg (by linarith)]
      exact sub_le_self _ (by positivity)
    norm_num
  have hu' : (J N).card = 2*N := by simp [J,Nat.card_Icc]
  rw [tf,dens_tf hm]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans
    (sum_le_card_nsmul _ _ _ ha)) (le_refl _)).trans ?_)
  rw [hu',nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,norm_div,Complex.norm_natCast]
  have h3 : ‖sm m (2*π*v)‖ / m ≤ 16*m := by
    rw [div_le_iff₀ h1]
    have hb : bell (2*π*v) ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (2*π*v)])
    exact (sm_bd hm _).trans ((mul_le_of_le_one_right (by positivity) hb).trans_eq (by ring))
  nlinarith

lemma tfl (rh : RiemannHypothesis) (hm : 1 ≤ m) (hu : m ≤ 2*N) (hn : (64:ℝ) ≤ N)
    (v : ℝ) (hv : |v| ≤ (N:ℝ)^8) :
    ‖tf N (atom m) (dens m) v‖ ≤ 26*smoothC*√N*log N := by
  have ht : |2*π*v| ≤ (N:ℝ)^9 := by simpa using freq_bd hn hv (y := 0) (by simp)
  have h1 : (0:ℝ) < m := by positivity
  have h2 : (m:ℝ) ≤ 2*N := by exact_mod_cast hu
  have h3 : √m ≤ 2*√N := sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,sq_sqrt (by positivity)];linarith⟩
  rw [tf_atom hm hu,norm_div,Complex.norm_natCast,div_le_iff₀ h1]
  refine (tri_bd rh hn hu hm ht).trans ?_
  have := sc_pos
  have hl := base hn
  linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 13*smoothC*m*log N)]

lemma prime_spec (rh : RiemannHypothesis) (hn : (64:ℝ) ≤ N) :
    Spectral N (prime N) (78*smoothC) := by
  have h1 : 1 ≤ N := by exact_mod_cast (show (1:ℝ) ≤ N by linarith)
  have h2 : 1 ≤ 2*N := by omega
  have h3 : N ≤ 2*N := by omega
  have h4 := dens_int N
  have h5 := dens_int (2*N)
  refine ⟨wf N,df N,(h5.add h5).sub h4,?_,?_,?_⟩
  · intro x hx
    rw [pref_log _ _ _ hx,prime,ps_sub,ps_sub,ps_add,df]
    simp only [Pi.sub_apply,Pi.add_apply]
    have hh : IntegrableOn (fun y => dens (2*N) y + dens (2*N) y) (Set.Iic (log x)) :=
      (h5.add h5).integrableOn
    rw [integral_sub hh h4.integrableOn,integral_add h5.integrableOn h5.integrableOn,dens_ref h1 hx,dens_ref h2 hx]
    let a := ps N (subtr (2*N)) x - (ref (2*N) x:ℂ)
    let b := ps N (subtr N) x - (ref N x:ℂ)
    have ha : ‖a‖ ≤ 1 := ref_ps h2 le_rfl hx
    have hb : ‖b‖ ≤ 1 := ref_ps h1 h3 hx
    have hh' : ‖b-(a+a)‖ ≤ 10 :=
      (norm_sub_le _ _).trans (by linarith [norm_add_le a a])
    convert hh' using 2
    unfold a b;ring
  · intro v
    rw [tf_prime]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (tfh h2 le_rfl hn v) (tfh h2 le_rfl hn v))) (tfh h1 h3 hn v)).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : 18 ≤ (N:ℝ)^2) (sq_nonneg (N:ℝ))]
  intro v hv
  rw [tf_prime]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (tfl rh h2 le_rfl hn v hv) (tfl rh h2 le_rfl hn v hv)))
      (tfl rh h1 h3 hn v hv)).trans_eq (by ring))

def E (k : ℕ) := ∑ n ∈ Icc 1 k, (vonMangoldt n-1)

lemma ps_eq_E (x : ℝ) (hu : x ≤ N) :
    ps N (prime N) x = (E ⌊x⌋₊:ℂ) := by
  have he : (J N).filter (fun n : ℕ => (n:ℝ) ≤ x) = Icc 1 ⌊x⌋₊ := by
    ext n
    simp only [J,mem_filter,mem_Icc]
    by_cases hx : 0 ≤ x
    · rw [← Nat.le_floor_iff hx]
      have hh : ⌊x⌋₊ ≤ N := Nat.floor_le_of_le hu
      omega
    rw [Nat.floor_of_nonpos (by linarith : x ≤ 0)]
    have h : ¬ (n:ℝ) ≤ x := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    simp [h] <;> omega
  rw [ps,← sum_filter,he,E,Complex.ofReal_sum]
  exact sum_congr rfl fun n hi => proj N n ((mem_Icc.mp hi).2.trans (Nat.floor_le_of_le hu)) (mem_Icc.mp hi).1

lemma E_bound (rh : RiemannHypothesis) (hn : (64:ℝ) ≤ N) (k : ℕ) (hk : k ≤ N) :
    |E k| ≤ rawC*√((k:ℝ)+1)*log N^2 := by
  by_cases he : k = 0
  · have := rc_pos; simp [he,E]; positivity
  have h0 : 1 ≤ k := by omega
  have hs := raw_bd rh hn (by omega : k ≤ 2*N) h0 (t := 0) (by simp)
  have eq : (E k:ℂ) = raw k 0 - sharp k 0 := by
    simp [E,raw,sharp,lam,osc,e,sum_sub_distrib,← sum0 k (fun n => (vonMangoldt n:ℂ)) (by simp),
      Nat.card_Icc]
  rw [← eq,Complex.norm_real,Real.norm_eq_abs] at hs
  exact hs
def costB := 78*smoothC + 2*rawC
lemma costB_pos : 0 < costB := by
  have := rc_pos
  have := sc_pos
  unfold costB; positivity
lemma energy_B (rh : RiemannHypothesis) (hn : (64:ℝ) ≤ N) :
    en N (prime N) ≤ rightC costB * N * log N^4 := by
  apply en_right hn costB_pos
  · obtain ⟨w,D,hi,hp,ha,hb⟩ := prime_spec rh hn
    refine ⟨w,D,hi,hp,ha,fun v hv => (hb v hv).trans ?_⟩
    have hl := base hn
    unfold costB
    have := rc_pos
    gcongr
    linarith
  intro h hh hu x hx
  have h0 : 0 < h := by linarith
  rw [ps_eq_E x (by linarith),Complex.norm_real,Real.norm_eq_abs]
  refine (E_bound rh hn _ (Nat.floor_le_of_le (by linarith))).trans ?_
  have hb : (⌊x⌋₊:ℝ) ≤ 2*h := (Nat.cast_le.mpr (Nat.floor_mono hx)).trans (Nat.floor_le (by positivity))
  have hs : √((⌊x⌋₊:ℝ)+1) ≤ 2*√h :=
    sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,sq_sqrt h0.le];linarith⟩
  have hr := rc_pos
  have hsc := sc_pos
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold costB
  nlinarith [mul_le_mul_of_nonneg_left hs hr.le,show 0 ≤ smoothC*√h by positivity]
end
end NA5
