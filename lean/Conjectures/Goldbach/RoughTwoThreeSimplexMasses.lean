import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory

private lemma measurable_add_pair : Measurable (fun p : ℝ × ℝ => p.1 + p.2) :=
  measurable_fst.add measurable_snd

private lemma log_neg_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ t * (-Real.log t) / (1 - t) ∧ t * (-Real.log t) / (1 - t) ≤ 1 := by
  have h1mt : 0 < 1 - t := by linarith
  have hlog_neg : 0 ≤ -Real.log t := by
    have := Real.log_nonpos (le_of_lt ht0) (le_of_lt ht1)
    linarith
  have hle : -Real.log t ≤ 1 / t - 1 := by
    have h1 : Real.log (t⁻¹) ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
    rw [Real.log_inv] at h1
    simpa [one_div] using h1
  have hmul : t * (-Real.log t) ≤ 1 - t := by
    have h := mul_le_mul_of_nonneg_left hle (le_of_lt ht0)
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have hrhs : t * (1 / t - 1) = 1 - t := by field_simp [ht_ne]
    linarith
  refine ⟨div_nonneg (mul_nonneg (le_of_lt ht0) hlog_neg) (le_of_lt h1mt), ?_⟩
  rw [div_le_one h1mt]
  exact hmul

private lemma integral_pow_neg_log (n : ℕ) :
    (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n + 1) * (-Real.log t)) = 1 / ((n + 2 : ℝ) ^ 2) := by
  let f : ℝ → ℝ := fun t => t ^ (n + 1) * (-Real.log t)
  have hf_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖f t‖ ≤ 1 := by
    intro t ht
    have hlog := log_neg_bound ht.1 ht.2
    have hf_nn : 0 ≤ f t := mul_nonneg (pow_nonneg (le_of_lt ht.1) _) (by
      have := Real.log_nonpos (le_of_lt ht.1) (le_of_lt ht.2); linarith)
    have hpow_le : t ^ (n + 1) ≤ t := by
      have : t ^ n ≤ 1 := pow_le_one₀ (le_of_lt ht.1) (le_of_lt ht.2)
      rw [pow_succ']
      nlinarith [ht.1]
    have h1 : f t ≤ t * (-Real.log t) := by
      have hlog_nn : 0 ≤ -Real.log t := by
        have := Real.log_nonpos (le_of_lt ht.1) (le_of_lt ht.2); linarith
      exact mul_le_mul_of_nonneg_right hpow_le hlog_nn
    have h2 : t * (-Real.log t) ≤ 1 - t := by
      have := (div_le_one (by linarith [ht.2] : 0 < 1 - t)).mp hlog.2
      exact this
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nn]
    linarith [ht.1]
  have hf_meas : Measurable f := (measurable_id.pow_const _).mul Real.measurable_log.neg
  have hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1) := by
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hconst.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hf_bound t ht
  let g : ℕ → ℝ → ℝ := fun m => Set.indicator (Set.Ioo (1 / ((m + 2 : ℕ) : ℝ)) 1) f
  have hlim_int : Filter.Tendsto (fun m : ℕ => ∫ t in Set.Ioo (0 : ℝ) 1, g m t)
      Filter.atTop (nhds (∫ t in Set.Ioo (0 : ℝ) 1, f t)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro m
      exact (hf_meas.indicator measurableSet_Ioo).aestronglyMeasurable
    · exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
    · intro m
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases hm : t ∈ Set.Ioo (1 / ((m + 2 : ℕ) : ℝ)) 1
      · dsimp only [g]
        rw [Set.indicator_of_mem hm]
        exact hf_bound t ht
      · dsimp only [g]
        rw [Set.indicator_of_notMem hm, norm_zero]
        norm_num
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hev : ∀ᶠ m : ℕ in Filter.atTop, g m t = f t := by
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / t)
        filter_upwards [Filter.eventually_ge_atTop M] with m hm
        have hlt : 1 / ((m + 2 : ℕ) : ℝ) < t := by
          rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
          have h1 : 1 / t < (M : ℝ) := hM
          have h2 : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have h3 : (1 / t) * t < ((m + 2 : ℕ) : ℝ) * t := by
            apply mul_lt_mul_of_pos_right _ ht.1
            push_cast; linarith
          rw [one_div_mul_cancel (ne_of_gt ht.1)] at h3
          linarith
        dsimp only [g]
        exact Set.indicator_of_mem (s := Set.Ioo (1 / ((m + 2 : ℕ) : ℝ)) 1) ⟨hlt, ht.2⟩ f
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hval_m : ∀ m : ℕ,
      (∫ t in Set.Ioo (0 : ℝ) 1, g m t) =
      1 / ((n + 2 : ℝ) ^ 2) +
        (1 / ((m + 2 : ℕ) : ℝ)) ^ (n + 2) * Real.log (1 / ((m + 2 : ℕ) : ℝ)) / (n + 2 : ℝ) -
        (1 / ((m + 2 : ℕ) : ℝ)) ^ (n + 2) / ((n + 2 : ℝ) ^ 2) := by
    intro m
    set ε : ℝ := 1 / ((m + 2 : ℕ) : ℝ)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      simp only [ε]; rw [div_lt_one (Nat.cast_pos.mpr (by omega))]; norm_cast; omega
    have hsub : Set.Ioo ε 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx => ⟨lt_trans hε0 hx.1, hx.2⟩
    have hstep1 : (∫ t in Set.Ioo (0 : ℝ) 1, g m t) = ∫ t in ε..1, f t := by
      simp only [g]
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
          MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (le_of_lt hε1)]
    rw [hstep1]
    let F : ℝ → ℝ := fun t => -(t ^ (n + 2) * Real.log t) / (n + 2 : ℝ) + t ^ (n + 2) / ((n + 2 : ℝ) ^ 2)
    have hderiv : ∀ x ∈ Set.uIcc ε 1, HasDerivAt F (f x) x := by
      intro x hx
      rw [Set.uIcc_of_le (le_of_lt hε1)] at hx
      have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hε0 hx.1)
      have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
      have h1 : HasDerivAt (fun t : ℝ => t ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * x ^ (n + 1)) x :=
        hasDerivAt_pow (n + 2) x
      have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
      have h3 : HasDerivAt (fun t : ℝ => t ^ (n + 2) * Real.log t)
          ((((n + 2 : ℕ) : ℝ) * x ^ (n + 1)) * Real.log x + x ^ (n + 2) * x⁻¹) x := h1.mul h2
      have h4 : HasDerivAt F
          (-((((n + 2 : ℕ) : ℝ) * x ^ (n + 1)) * Real.log x + x ^ (n + 2) * x⁻¹) / (n + 2 : ℝ) +
            (((n + 2 : ℕ) : ℝ) * x ^ (n + 1)) / ((n + 2 : ℝ) ^ 2)) x :=
        (h3.neg.div_const _).add (h1.div_const _)
      convert h4 using 1
      have hxpow : x ^ (n + 2) * x⁻¹ = x ^ (n + 1) := by
        rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
      rw [hxpow]
      push_cast
      field_simp [hn2]
      ring
    have hint_f : IntervalIntegrable f volume ε 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (le_of_lt hε1)]
      exact (continuousOn_pow (n + 1)).mul (ContinuousOn.neg (Real.continuousOn_log.mono
        (fun x hx => ne_of_gt (lt_of_lt_of_le hε0 hx.1))))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f]
    simp only [F, one_pow, Real.log_one, mul_zero, neg_zero, zero_div, zero_add]
    ring
  have hlim_rhs : Filter.Tendsto (fun m : ℕ =>
      1 / ((n + 2 : ℝ) ^ 2) +
        (1 / ((m + 2 : ℕ) : ℝ)) ^ (n + 2) * Real.log (1 / ((m + 2 : ℕ) : ℝ)) / (n + 2 : ℝ) -
        (1 / ((m + 2 : ℕ) : ℝ)) ^ (n + 2) / ((n + 2 : ℝ) ^ 2))
      Filter.atTop (nhds (1 / ((n + 2 : ℝ) ^ 2))) := by
    have hinv0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      convert h using 1
      ext m; simp only [Function.comp_apply]; push_cast; ring
    have hterm1 : Filter.Tendsto (fun m : ℕ =>
        (1 / ((m + 2 : ℕ) : ℝ)) ^ (n + 2) * Real.log (1 / ((m + 2 : ℕ) : ℝ)) / (n + 2 : ℝ))
        Filter.atTop (nhds 0) := by
      have hbound : ∀ m : ℕ,
          ‖(1 / ((m + 2 : ℕ) : ℝ)) ^ (n + 2) * Real.log (1 / ((m + 2 : ℕ) : ℝ)) / (n + 2 : ℝ)‖ ≤
          1 / ((m + 2 : ℕ) : ℝ) := by
        intro m
        set ε : ℝ := 1 / ((m + 2 : ℕ) : ℝ)
        have hε0 : 0 < ε := by positivity
        have hε1 : ε < 1 := by
          simp only [ε]; rw [div_lt_one (Nat.cast_pos.mpr (by omega))]; norm_cast; omega
        have hlog_neg : 0 ≤ -Real.log ε := by
          have := Real.log_nonpos (le_of_lt hε0) (le_of_lt hε1); linarith
        have h1 : ε * (-Real.log ε) ≤ 1 := by
          have h := log_neg_bound hε0 hε1
          have := (div_le_one (by linarith : 0 < 1 - ε)).mp h.2
          linarith
        have hpow : ε ^ (n + 2) ≤ ε ^ 2 := by
          have : ε ^ n ≤ 1 := pow_le_one₀ (le_of_lt hε0) (le_of_lt hε1)
          rw [pow_add]; nlinarith [sq_nonneg ε]
        have hnn : 0 ≤ ε ^ (n + 2) * (-Real.log ε) / (n + 2 : ℝ) := by positivity
        have habs : ‖ε ^ (n + 2) * Real.log ε / (n + 2 : ℝ)‖ = ε ^ (n + 2) * (-Real.log ε) / (n + 2 : ℝ) := by
          rw [Real.norm_eq_abs, show ε ^ (n + 2) * Real.log ε / (n + 2 : ℝ) =
            -(ε ^ (n + 2) * (-Real.log ε) / (n + 2 : ℝ)) by ring, abs_neg, abs_of_nonneg hnn]
        rw [habs]
        have hstep : ε ^ (n + 2) * (-Real.log ε) ≤ ε := by
          calc ε ^ (n + 2) * (-Real.log ε) ≤ ε ^ 2 * (-Real.log ε) :=
                mul_le_mul_of_nonneg_right hpow hlog_neg
            _ = ε * (ε * (-Real.log ε)) := by ring
            _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hε0)
            _ = ε := mul_one ε
        have hdiv : ε ^ (n + 2) * (-Real.log ε) / (n + 2 : ℝ) ≤ ε / 1 := by
          apply div_le_div₀ (le_of_lt hε0) hstep (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      exact squeeze_zero_norm hbound hinv0
    have hterm2 : Filter.Tendsto (fun m : ℕ => (1 / ((m + 2 : ℕ) : ℝ)) ^ (n + 2) / ((n + 2 : ℝ) ^ 2))
        Filter.atTop (nhds 0) := by
      have hp : Filter.Tendsto (fun m : ℕ => (1 / ((m + 2 : ℕ) : ℝ)) ^ (n + 2)) Filter.atTop (nhds (0 ^ (n + 2))) :=
        hinv0.pow (n + 2)
      rw [zero_pow (by omega)] at hp
      simpa using hp.div_const ((n + 2 : ℝ) ^ 2)
    have hcomb := ((tendsto_const_nhds (x := 1 / ((n + 2 : ℝ) ^ 2))).add hterm1).sub hterm2
    simpa using hcomb
  have hlim_lhs : Filter.Tendsto (fun m : ℕ =>
      1 / ((n + 2 : ℝ) ^ 2) +
        (1 / ((m + 2 : ℕ) : ℝ)) ^ (n + 2) * Real.log (1 / ((m + 2 : ℕ) : ℝ)) / (n + 2 : ℝ) -
        (1 / ((m + 2 : ℕ) : ℝ)) ^ (n + 2) / ((n + 2 : ℝ) ^ 2))
      Filter.atTop (nhds (∫ t in Set.Ioo (0 : ℝ) 1, f t)) := by
    simpa only [hval_m] using hlim_int
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma integral_t_log_div_one_sub :
    (∫ t in Set.Ioo (0 : ℝ) 1, t * (-Real.log t) / (1 - t)) = Real.pi ^ 2 / 6 - 1 := by
  let S : ℕ → ℝ → ℝ := fun N t => ∑ n ∈ Finset.range N, t ^ (n + 1) * (-Real.log t)
  have hS_closed : ∀ N : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      S N t = t * (1 - t ^ N) / (1 - t) * (-Real.log t) := by
    intro N t ht
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    simp only [S, ← Finset.sum_mul]
    congr 1
    have hgeom : (∑ n ∈ Finset.range N, t ^ (n + 1)) * (1 - t) = t * (1 - t ^ N) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
    exact eq_div_of_mul_eq h1mt hgeom
  have hlim_int : Filter.Tendsto (fun N : ℕ => ∫ t in Set.Ioo (0 : ℝ) 1, S N t)
      Filter.atTop (nhds (∫ t in Set.Ioo (0 : ℝ) 1, t * (-Real.log t) / (1 - t))) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro N
      have hm : Measurable (S N) := by
        apply Finset.measurable_sum
        intro n _
        exact (measurable_id.pow_const _).mul Real.measurable_log.neg
      exact hm.aestronglyMeasurable
    · exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
    · intro N
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [hS_closed N t ht]
      have hlog := log_neg_bound ht.1 ht.2
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hpow_le : t ^ N ≤ 1 := pow_le_one₀ (le_of_lt ht.1) (le_of_lt ht.2)
      have hpow_nn : 0 ≤ t ^ N := pow_nonneg (le_of_lt ht.1) N
      have hlog_nn : 0 ≤ -Real.log t := by
        have := Real.log_nonpos (le_of_lt ht.1) (le_of_lt ht.2); linarith
      have hnn : 0 ≤ t * (1 - t ^ N) / (1 - t) * (-Real.log t) := by
        apply mul_nonneg _ hlog_nn
        exact div_nonneg (mul_nonneg (le_of_lt ht.1) (by linarith)) (le_of_lt h1mt)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hle : t * (1 - t ^ N) / (1 - t) * (-Real.log t) ≤ t * (-Real.log t) / (1 - t) := by
        have : t * (1 - t ^ N) / (1 - t) * (-Real.log t) =
            (1 - t ^ N) * (t * (-Real.log t) / (1 - t)) := by ring
        rw [this]
        nlinarith [hlog.1]
      exact le_trans hle hlog.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hpow0 : Filter.Tendsto (fun N : ℕ => t ^ N) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt ht.1) ht.2
      have hlim : Filter.Tendsto (fun N : ℕ => t * (1 - t ^ N) / (1 - t) * (-Real.log t))
          Filter.atTop (nhds (t * (1 - 0) / (1 - t) * (-Real.log t))) :=
        (((tendsto_const_nhds.sub hpow0).const_mul t).div_const (1 - t)).mul_const (-Real.log t)
      have hsimp : t * (1 - 0) / (1 - t) * (-Real.log t) = t * (-Real.log t) / (1 - t) := by ring
      rw [hsimp] at hlim
      exact hlim.congr (fun N => (hS_closed N t ht).symm)
  have hS_int : ∀ N : ℕ, (∫ t in Set.Ioo (0 : ℝ) 1, S N t) =
      ∑ n ∈ Finset.range N, 1 / ((n + 2 : ℝ) ^ 2) := by
    have hterm_int : ∀ n : ℕ, IntegrableOn (fun t : ℝ => t ^ (n + 1) * (-Real.log t)) (Set.Ioo (0 : ℝ) 1) := by
      intro n
      have hm : Measurable (fun t : ℝ => t ^ (n + 1) * (-Real.log t)) :=
        (measurable_id.pow_const _).mul Real.measurable_log.neg
      have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      refine hconst.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hlog := log_neg_bound ht.1 ht.2
      have hlog_nn : 0 ≤ -Real.log t := by
        have := Real.log_nonpos (le_of_lt ht.1) (le_of_lt ht.2); linarith
      have hnn : 0 ≤ t ^ (n + 1) * (-Real.log t) := mul_nonneg (pow_nonneg (le_of_lt ht.1) _) hlog_nn
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hpow_le : t ^ (n + 1) ≤ t := by
        have : t ^ n ≤ 1 := pow_le_one₀ (le_of_lt ht.1) (le_of_lt ht.2)
        rw [pow_succ']; nlinarith [ht.1]
      have h1 : t ^ (n + 1) * (-Real.log t) ≤ t * (-Real.log t) :=
        mul_le_mul_of_nonneg_right hpow_le hlog_nn
      have h2 : t * (-Real.log t) ≤ 1 - t := (div_le_one (by linarith [ht.2] : 0 < 1 - t)).mp hlog.2
      linarith [ht.1]
    have hS_integrable : ∀ N : ℕ, IntegrableOn (S N) (Set.Ioo (0 : ℝ) 1) := by
      intro N
      induction N with
      | zero =>
        simp [S]
      | succ N ih =>
        have hstep : S (N + 1) = fun t => S N t + t ^ (N + 1) * (-Real.log t) := by
          ext t; dsimp only [S]; rw [Finset.sum_range_succ]
        rw [hstep]
        exact ih.add (hterm_int N)
    intro N
    induction N with
    | zero => simp [S]
    | succ N ih =>
      have hstep : S (N + 1) = fun t => S N t + t ^ (N + 1) * (-Real.log t) := by
        ext t; dsimp only [S]; rw [Finset.sum_range_succ]
      rw [hstep, MeasureTheory.integral_add (hS_integrable N) (hterm_int N), ih,
          integral_pow_neg_log N, Finset.sum_range_succ]
  have hzeta : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, 1 / ((n + 2 : ℝ) ^ 2))
      Filter.atTop (nhds (Real.pi ^ 2 / 6 - 1)) := by
    have hshift := hasSum_zeta_two.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 2)
    have hrel : ∀ N : ℕ, (∑ n ∈ Finset.range (N + 2), 1 / ((n : ℝ) ^ 2)) - 1 =
        ∑ n ∈ Finset.range N, 1 / ((n + 2 : ℝ) ^ 2) := by
      intro N
      have h2 : ∑ n ∈ Finset.range (N + 2), 1 / ((n : ℝ) ^ 2) =
          (∑ n ∈ Finset.range 2, 1 / ((n : ℝ) ^ 2)) +
          ∑ n ∈ Finset.range N, 1 / (((n + 2 : ℕ) : ℝ) ^ 2) := by
        rw [add_comm N 2, Finset.sum_range_add]
        congr 1
        apply Finset.sum_congr rfl
        intro n _
        rw [add_comm 2 n]
      rw [h2]
      have hhead : (∑ n ∈ Finset.range 2, 1 / ((n : ℝ) ^ 2)) = 1 := by
        simp [Finset.sum_range_succ]
      rw [hhead]
      push_cast
      ring
    exact (hshift.sub_const (1 : ℝ)).congr hrel
  have hlim_lhs : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, 1 / ((n + 2 : ℝ) ^ 2))
      Filter.atTop (nhds (∫ t in Set.Ioo (0 : ℝ) 1, t * (-Real.log t) / (1 - t))) := by
    simpa only [hS_int] using hlim_int
  exact tendsto_nhds_unique hlim_lhs hzeta

private lemma integrable_box_bounded {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ p : ℝ × ℝ, 0 ≤ f p ∧ f p ≤ M)
    (hsupp : ∀ p : ℝ × ℝ, p ∉ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 → f p = 0) :
    Integrable f := by
  let box : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hbox_fin : volume box ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  have hdom : Integrable (Set.indicator box (fun _ : ℝ × ℝ => M)) :=
    (integrableOn_const (hs := hbox_fin)).integrable_indicator hbox_meas
  refine hdom.mono' hf_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ box
  · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (hbound p).1]
    exact (hbound p).2
  · rw [Set.indicator_of_notMem hp, hsupp p hp, norm_zero]

private lemma integral_gB :
    (∫ p : ℝ × ℝ, if 1 / 2 ≤ p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 then 4 / (3 * p.1) else 0) =
    4 / 3 * (Real.log 2 - 1 / 2) := by
  let g : ℝ × ℝ → ℝ := fun p => if 1 / 2 ≤ p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 then 4 / (3 * p.1) else 0
  have hg_int : Integrable g := by
    apply integrable_box_bounded _ (8 / 3) (by norm_num)
    · intro p
      simp only [g]
      split_ifs with h
      · have hp1 : 0 < p.1 := by linarith [h.1]
        refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      · norm_num
    · intro p hp
      simp only [g]
      split_ifs with h
      · exfalso; apply hp; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rfl
    · refine Measurable.ite ?_ (measurable_const.div (measurable_const.mul measurable_fst)) measurable_const
      simp only [Set.setOf_and]
      exact (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_add_pair measurable_const))
  change ∫ p : ℝ × ℝ, g p = _
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod g (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ a : ℝ, (∫ b : ℝ, g (a, b)) =
      if a ∈ Set.Ico (1 / 2 : ℝ) 1 then 4 / 3 * (1 / a - 1) else 0 := by
    intro a
    by_cases ha : a ∈ Set.Ico (1 / 2 : ℝ) 1
    · rw [if_pos ha]
      have heq : (fun b : ℝ => g (a, b)) = Set.indicator (Set.Ioo (0 : ℝ) (1 - a)) (fun _ => 4 / (3 * a)) := by
        ext b; simp only [g, Set.indicator, Set.mem_Ioo]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 ⟨h1.2.1, by linarith [h1.2.2]⟩
        · exfalso; exact h1 ⟨ha.1, h2.1, by linarith [h2.2]⟩
        · rfl
      rw [heq, MeasureTheory.integral_indicator measurableSet_Ioo,
          MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith [ha.2])]
      have ha0 : a ≠ 0 := by linarith [ha.1]
      field_simp [ha0]
      ring
    · rw [if_neg ha]
      have h0 : ∀ b : ℝ, g (a, b) = 0 := by
        intro b; simp only [g]
        split_ifs with h
        · exfalso; exact ha ⟨h.1, by linarith⟩
        · rfl
      simp [h0]
  simp_rw [hinner]
  have hIco : (∫ a : ℝ, if a ∈ Set.Ico (1 / 2 : ℝ) 1 then 4 / 3 * (1 / a - 1) else 0) =
      ∫ a in (1 / 2 : ℝ)..1, 4 / 3 * (1 / a - 1) := by
    have heq : (fun a : ℝ => if a ∈ Set.Ico (1 / 2 : ℝ) 1 then 4 / 3 * (1 / a - 1) else 0) =
        Set.indicator (Set.Ico (1 / 2 : ℝ) 1) (fun a => 4 / 3 * (1 / a - 1)) := by
      ext a; simp [Set.indicator]
    rw [heq, MeasureTheory.integral_indicator measurableSet_Ico,
        MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [hIco]
  have hd : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
      HasDerivAt (fun t : ℝ => 4 / 3 * (Real.log t - t)) (4 / 3 * (1 / x - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have := ((Real.hasDerivAt_log hx0).sub (hasDerivAt_id' x)).const_mul (4 / 3 : ℝ)
    simpa [one_div] using this
  have hint : IntervalIntegrable (fun a : ℝ => 4 / 3 * (1 / a - 1)) volume (1 / 2) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    exact continuousOn_const.mul ((continuousOn_const.div continuousOn_id (fun x hx => by dsimp; linarith [hx.1])).sub continuousOn_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  rw [Real.log_one, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

private lemma integral_h2 :
    (∫ p : ℝ × ℝ,
      if 0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2 ∧ p.2 < 1 / 2 ∧ 1 / 2 < p.1 + p.2
      then (2 * p.1 + 2 * p.2 - 1) / (3 * p.1 * p.2) else 0) =
    2 / 3 - Real.pi ^ 2 / 18 := by
  let h : ℝ × ℝ → ℝ := fun p =>
    if 0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2 ∧ p.2 < 1 / 2 ∧ 1 / 2 < p.1 + p.2
    then (2 * p.1 + 2 * p.2 - 1) / (3 * p.1 * p.2) else 0
  have hh_int : Integrable h := by
    apply integrable_box_bounded _ (16 / 3) (by norm_num)
    · intro p
      simp only [h]
      split_ifs with hp
      · rcases hp with ⟨ha0, ha1, hb0, hb1, hab⟩
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        by_cases ha4 : p.1 ≤ 1 / 4
        · have hb4 : 1 / 4 < p.2 := by linarith
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        · by_cases hb4 : p.2 ≤ 1 / 4
          · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
      · norm_num
    · intro p hp
      simp only [h]
      split_ifs with h1
      · exfalso; apply hp; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rfl
    · refine Measurable.ite ?_
        (((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)).sub measurable_const |>.div
          ((measurable_const.mul measurable_fst).mul measurable_snd)) measurable_const
      simp only [Set.setOf_and]
      exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_const).inter
          ((measurableSet_lt measurable_const measurable_snd).inter
            ((measurableSet_lt measurable_snd measurable_const).inter
              (measurableSet_lt measurable_const measurable_add_pair))))
  change ∫ p : ℝ × ℝ, h p = _
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod h (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ a : ℝ, (∫ b : ℝ, h (a, b)) =
      if a ∈ Set.Ioo (0 : ℝ) (1 / 2) then 2 / 3 + (1 - 2 * a) / (3 * a) * Real.log (1 - 2 * a) else 0 := by
    intro a
    by_cases ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)
    · rw [if_pos ha]
      have heq : (fun b : ℝ => h (a, b)) =
          Set.indicator (Set.Ioo (1 / 2 - a) (1 / 2)) (fun b => (2 * a + 2 * b - 1) / (3 * a * b)) := by
        ext b; simp only [h, Set.indicator, Set.mem_Ioo]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 ⟨by linarith, h1.2.2.2.1⟩
        · exfalso; exact h1 ⟨ha.1, ha.2, by linarith [h2.1, ha.2], h2.2, by linarith [h2.1]⟩
        · rfl
      rw [heq, MeasureTheory.integral_indicator measurableSet_Ioo,
          MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (by linarith [ha.1])]
      have ha0 : a ≠ 0 := ne_of_gt ha.1
      have hd : ∀ b ∈ Set.uIcc (1 / 2 - a) (1 / 2 : ℝ),
          HasDerivAt (fun t : ℝ => (2 * t - (1 - 2 * a) * Real.log t) / (3 * a))
            ((2 * a + 2 * b - 1) / (3 * a * b)) b := by
        intro b hb
        rw [Set.uIcc_of_le (by linarith [ha.1])] at hb
        have hb0 : b ≠ 0 := by linarith [hb.1, ha.2]
        have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 b := by simpa using (hasDerivAt_id' b).const_mul 2
        have h2 : HasDerivAt (fun t : ℝ => (1 - 2 * a) * Real.log t) ((1 - 2 * a) * b⁻¹) b :=
          (Real.hasDerivAt_log hb0).const_mul _
        have h3 := (h1.sub h2).div_const (3 * a)
        convert h3 using 1
        field_simp [ha0, hb0]
        ring
      have hint : IntervalIntegrable (fun b : ℝ => (2 * a + 2 * b - 1) / (3 * a * b))
          volume (1 / 2 - a) (1 / 2) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (by linarith [ha.1])]
        refine ContinuousOn.div
          (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub continuousOn_const))
          (continuousOn_const.mul continuousOn_id) (fun b hb => ?_)
        have h3 : (0 : ℝ) < 3 := by norm_num
        have hb0 : 0 < b := by linarith [hb.1, ha.2]
        exact ne_of_gt (mul_pos (mul_pos h3 ha.1) hb0)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      have h1m2a_pos : 0 < 1 - 2 * a := by linarith [ha.2]
      have hlog_sub : Real.log (1 / 2 - a) - Real.log (1 / 2 : ℝ) = Real.log (1 - 2 * a) := by
        rw [← Real.log_div (by linarith [ha.2]) (by norm_num)]
        congr 1; ring
      have hdiff : (2 * (1 / 2 : ℝ) - (1 - 2 * a) * Real.log (1 / 2)) / (3 * a) -
          (2 * (1 / 2 - a) - (1 - 2 * a) * Real.log (1 / 2 - a)) / (3 * a) =
          2 / 3 + (1 - 2 * a) / (3 * a) * (Real.log (1 / 2 - a) - Real.log (1 / 2)) := by
        field_simp [ha0]
        ring
      rw [hdiff, hlog_sub]
    · rw [if_neg ha]
      have h0 : ∀ b : ℝ, h (a, b) = 0 := by
        intro b; simp only [h]
        split_ifs with h1
        · exfalso; exact ha ⟨h1.1, h1.2.1⟩
        · rfl
      simp [h0]
  simp_rw [hinner]
  have hIoo : (∫ a : ℝ, if a ∈ Set.Ioo (0 : ℝ) (1 / 2) then
        2 / 3 + (1 - 2 * a) / (3 * a) * Real.log (1 - 2 * a) else 0) =
      ∫ a in Set.Ioo (0 : ℝ) (1 / 2), (2 / 3 + (1 - 2 * a) / (3 * a) * Real.log (1 - 2 * a)) := by
    have heq : (fun a : ℝ => if a ∈ Set.Ioo (0 : ℝ) (1 / 2) then
        2 / 3 + (1 - 2 * a) / (3 * a) * Real.log (1 - 2 * a) else 0) =
        Set.indicator (Set.Ioo (0 : ℝ) (1 / 2))
          (fun a => 2 / 3 + (1 - 2 * a) / (3 * a) * Real.log (1 - 2 * a)) := by
      ext a; simp [Set.indicator]
    rw [heq, MeasureTheory.integral_indicator measurableSet_Ioo]
  rw [hIoo]
  -- Change of variable a = (1 - t) / 2, i.e. t = 1 - 2 * a, using intervalIntegral.integral_comp_sub_mul
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hcomp := intervalIntegral.integral_comp_sub_mul
    (f := fun t : ℝ => 2 / 3 - 2 / 3 * (t * (-Real.log t) / (1 - t)))
    (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := (2 : ℝ)) (d := (1 : ℝ)) (by norm_num)
  have hfun : (fun a : ℝ => 2 / 3 + (1 - 2 * a) / (3 * a) * Real.log (1 - 2 * a)) =
      fun a => 2 / 3 - 2 / 3 * ((1 - 2 * a) * (-Real.log (1 - 2 * a)) / (1 - (1 - 2 * a))) := by
    ext a
    by_cases ha0 : a = 0
    · subst ha0; norm_num
    · field_simp [ha0]
      ring
  rw [hfun]
  have hsub_eq : (∫ a in (0 : ℝ)..(1 / 2),
      (2 / 3 - 2 / 3 * ((1 - 2 * a) * (-Real.log (1 - 2 * a)) / (1 - (1 - 2 * a))))) =
      (2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (2 / 3 - 2 / 3 * (t * (-Real.log t) / (1 - t))) := by
    have hc : 1 - 2 * (1 / 2 : ℝ) = 0 := by norm_num
    have hd : 1 - 2 * (0 : ℝ) = 1 := by norm_num
    rw [hc, hd] at hcomp
    simpa [smul_eq_mul] using hcomp
  rw [hsub_eq, intervalIntegral.integral_of_le (by norm_num),
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  have hint_log : IntegrableOn (fun t : ℝ => t * (-Real.log t) / (1 - t)) (Set.Ioo (0 : ℝ) 1) := by
    have hm : Measurable (fun t : ℝ => t * (-Real.log t) / (1 - t)) :=
      (measurable_id.mul Real.measurable_log.neg).div (measurable_const.sub measurable_id)
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hb := log_neg_bound ht.1 ht.2
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  rw [MeasureTheory.integral_sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)) (hint_log.const_mul _),
      MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num),
      MeasureTheory.integral_const_mul, integral_t_log_div_one_sub]
  ring

private noncomputable def gA_fn : ℝ × ℝ → ℝ :=
  fun p => if 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ 1 / 2 then 4 / (3 * (1 - p.1 - p.2)) else 0

private noncomputable def gB_fn : ℝ × ℝ → ℝ :=
  fun p => if 1 / 2 ≤ p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 then 4 / (3 * p.1) else 0

private noncomputable def gC_fn : ℝ × ℝ → ℝ :=
  fun p => if 0 < p.1 ∧ 1 / 2 ≤ p.2 ∧ p.1 + p.2 < 1 then 4 / (3 * p.2) else 0

private noncomputable def h0_fn : ℝ × ℝ → ℝ :=
  fun p =>
    if 0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2 ∧ p.2 < 1 / 2 ∧ 1 / 2 < p.1 + p.2
    then (1 - 2 * p.1) / (3 * p.2 * (1 - p.1 - p.2)) else 0

private noncomputable def h1_fn : ℝ × ℝ → ℝ :=
  fun p =>
    if 0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2 ∧ p.2 < 1 / 2 ∧ 1 / 2 < p.1 + p.2
    then (1 - 2 * p.2) / (3 * p.1 * (1 - p.1 - p.2)) else 0

private noncomputable def h2_fn : ℝ × ℝ → ℝ :=
  fun p =>
    if 0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2 ∧ p.2 < 1 / 2 ∧ 1 / 2 < p.1 + p.2
    then (2 * p.1 + 2 * p.2 - 1) / (3 * p.1 * p.2) else 0

private noncomputable def g2_fn : ℝ × ℝ → ℝ :=
  fun p => gA_fn p + gB_fn p + gC_fn p + h0_fn p + h1_fn p + h2_fn p

private lemma g2_fn_int_and_integral :
    Integrable g2_fn ∧ (∫ p, g2_fn p) = 4 * Real.log 2 - Real.pi ^ 2 / 6 := by
  have hgB_int : Integrable gB_fn := by
    apply integrable_box_bounded _ (8 / 3) (by norm_num)
    · intro p; simp only [gB_fn]; split_ifs with h
      · have hp1 : 0 < p.1 := by linarith [h.1]
        refine ⟨by positivity, ?_⟩; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      · norm_num
    · intro p hp; simp only [gB_fn]; split_ifs with h
      · exfalso; exact hp ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rfl
    · refine Measurable.ite ?_ (measurable_const.div (measurable_const.mul measurable_fst)) measurable_const
      simp only [Set.setOf_and]
      exact (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_add_pair measurable_const))
  have hgC_int : Integrable gC_fn := by
    apply integrable_box_bounded _ (8 / 3) (by norm_num)
    · intro p; simp only [gC_fn]; split_ifs with h
      · have hp2 : 0 < p.2 := by linarith [h.2.1]
        refine ⟨by positivity, ?_⟩; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      · norm_num
    · intro p hp; simp only [gC_fn]; split_ifs with h
      · exfalso; exact hp ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rfl
    · refine Measurable.ite ?_ (measurable_const.div (measurable_const.mul measurable_snd)) measurable_const
      simp only [Set.setOf_and]
      exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_lt measurable_add_pair measurable_const))
  have hgA_int : Integrable gA_fn := by
    apply integrable_box_bounded _ (8 / 3) (by norm_num)
    · intro p; simp only [gA_fn]; split_ifs with h
      · have hpc : 0 < 1 - p.1 - p.2 := by linarith [h.2.2]
        refine ⟨by positivity, ?_⟩; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      · norm_num
    · intro p hp; simp only [gA_fn]; split_ifs with h
      · exfalso; exact hp ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rfl
    · refine Measurable.ite ?_
        (measurable_const.div (measurable_const.mul ((measurable_const.sub measurable_fst).sub measurable_snd)))
        measurable_const
      simp only [Set.setOf_and]
      exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_add_pair measurable_const))
  have hh2_int : Integrable h2_fn := by
    apply integrable_box_bounded _ (16 / 3) (by norm_num)
    · intro p; simp only [h2_fn]; split_ifs with hp
      · rcases hp with ⟨ha0, ha1, hb0, hb1, hab⟩
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        by_cases ha4 : p.1 ≤ 1 / 4
        · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        · by_cases hb4 : p.2 ≤ 1 / 4
          · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      · norm_num
    · intro p hp; simp only [h2_fn]; split_ifs with h1
      · exfalso; exact hp ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rfl
    · refine Measurable.ite ?_
        ((((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)).sub measurable_const).div
          ((measurable_const.mul measurable_fst).mul measurable_snd)) measurable_const
      simp only [Set.setOf_and]
      exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_const).inter
          ((measurableSet_lt measurable_const measurable_snd).inter
            ((measurableSet_lt measurable_snd measurable_const).inter
              (measurableSet_lt measurable_const measurable_add_pair))))
  have hh0_int : Integrable h0_fn := by
    apply integrable_box_bounded _ (16 / 3) (by norm_num)
    · intro p; simp only [h0_fn]; split_ifs with hp
      · rcases hp with ⟨ha0, ha1, hb0, hb1, hab⟩
        have hpc : 0 < 1 - p.1 - p.2 := by linarith
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        by_cases hb4 : p.2 ≤ 1 / 4
        · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        · by_cases hc4 : 1 - p.1 - p.2 ≤ 1 / 4
          · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      · norm_num
    · intro p hp; simp only [h0_fn]; split_ifs with h1
      · exfalso; exact hp ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rfl
    · refine Measurable.ite ?_
        ((measurable_const.sub (measurable_const.mul measurable_fst)).div
          ((measurable_const.mul measurable_snd).mul ((measurable_const.sub measurable_fst).sub measurable_snd)))
        measurable_const
      simp only [Set.setOf_and]
      exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_const).inter
          ((measurableSet_lt measurable_const measurable_snd).inter
            ((measurableSet_lt measurable_snd measurable_const).inter
              (measurableSet_lt measurable_const measurable_add_pair))))
  have hh1_int : Integrable h1_fn := by
    apply integrable_box_bounded _ (16 / 3) (by norm_num)
    · intro p; simp only [h1_fn]; split_ifs with hp
      · rcases hp with ⟨ha0, ha1, hb0, hb1, hab⟩
        have hpc : 0 < 1 - p.1 - p.2 := by linarith
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        by_cases ha4 : p.1 ≤ 1 / 4
        · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        · by_cases hc4 : 1 - p.1 - p.2 ≤ 1 / 4
          · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      · norm_num
    · intro p hp; simp only [h1_fn]; split_ifs with h1'
      · exfalso; exact hp ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rfl
    · refine Measurable.ite ?_
        ((measurable_const.sub (measurable_const.mul measurable_snd)).div
          ((measurable_const.mul measurable_fst).mul ((measurable_const.sub measurable_fst).sub measurable_snd)))
        measurable_const
      simp only [Set.setOf_and]
      exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_const).inter
          ((measurableSet_lt measurable_const measurable_snd).inter
            ((measurableSet_lt measurable_snd measurable_const).inter
              (measurableSet_lt measurable_const measurable_add_pair))))
  have hg2_int : Integrable g2_fn :=
    ((((hgA_int.add hgB_int).add hgC_int).add hh0_int).add hh1_int).add hh2_int
  have hint_gC : (∫ p, gC_fn p) = ∫ p, gB_fn p := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm gC_fn (by rwa [← Measure.volume_eq_prod])]
    rw [MeasureTheory.integral_prod gB_fn (by rwa [← Measure.volume_eq_prod])]
    apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    simp only [gC_fn, gB_fn]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 ⟨h1.2.1, h1.1, by linarith [h1.2.2]⟩
    · exfalso; exact h1 ⟨h2.2.1, h2.1, by linarith [h2.2.2]⟩
    · rfl
  have hint_gA : (∫ p, gA_fn p) = ∫ p, gB_fn p := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm gA_fn (by rwa [← Measure.volume_eq_prod]),
        MeasureTheory.integral_prod_symm gB_fn (by rwa [← Measure.volume_eq_prod])]
    apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    have hshift := MeasureTheory.integral_sub_left_eq_self (fun a => gA_fn (a, b)) volume (1 - b)
    rw [← hshift]
    apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [gA_fn, gB_fn]
    split_ifs with h1 h2 h2
    · congr 1; ring
    · exfalso; exact h2 ⟨by linarith [h1.2.2], h1.2.1, by linarith [h1.1]⟩
    · exfalso; exact h1 ⟨by linarith [h2.2.2], h2.2.1, by linarith [h2.1]⟩
    · rfl
  have hint_h0 : (∫ p, h0_fn p) = ∫ p, h2_fn p := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm h0_fn (by rwa [← Measure.volume_eq_prod]),
        MeasureTheory.integral_prod_symm h2_fn (by rwa [← Measure.volume_eq_prod])]
    apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    have hshift := MeasureTheory.integral_sub_left_eq_self (fun a => h0_fn (a, b)) volume (1 - b)
    rw [← hshift]
    apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [h0_fn, h2_fn]
    split_ifs with h1' h2' h2'
    · congr 1 <;> ring
    · exfalso; exact h2' ⟨by linarith, by linarith, h1'.2.2.1, h1'.2.2.2.1, by linarith⟩
    · exfalso; exact h1' ⟨by linarith, by linarith, h2'.2.2.1, h2'.2.2.2.1, by linarith⟩
    · rfl
  have hint_h1 : (∫ p, h1_fn p) = ∫ p, h2_fn p := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod h1_fn (by rwa [← Measure.volume_eq_prod]),
        MeasureTheory.integral_prod h2_fn (by rwa [← Measure.volume_eq_prod])]
    apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    have hshift := MeasureTheory.integral_sub_left_eq_self (fun b => h1_fn (a, b)) volume (1 - a)
    rw [← hshift]
    apply MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    simp only [h1_fn, h2_fn]
    split_ifs with h1' h2' h2'
    · congr 1 <;> ring
    · exfalso; exact h2' ⟨h1'.1, h1'.2.1, by linarith, by linarith, by linarith⟩
    · exfalso; exact h1' ⟨h2'.1, h2'.2.1, by linarith, by linarith, by linarith⟩
    · rfl
  refine ⟨hg2_int, ?_⟩
  simp only [g2_fn]
  erw [MeasureTheory.integral_add ((((hgA_int.add hgB_int).add hgC_int).add hh0_int).add hh1_int) hh2_int,
      MeasureTheory.integral_add (((hgA_int.add hgB_int).add hgC_int).add hh0_int) hh1_int,
      MeasureTheory.integral_add ((hgA_int.add hgB_int).add hgC_int) hh0_int,
      MeasureTheory.integral_add (hgA_int.add hgB_int) hgC_int,
      MeasureTheory.integral_add hgA_int hgB_int]
  rw [hint_gA, hint_gC, hint_h0, hint_h1]
  have hB : (∫ p, gB_fn p) = 4 / 3 * (Real.log 2 - 1 / 2) := integral_gB
  have hH : (∫ p, h2_fn p) = 2 / 3 - Real.pi ^ 2 / 18 := integral_h2
  rw [hB, hH]
  ring

theorem Conjectures.Goldbach.RoughTwoThreeSimplexMasses : (by
  classical
  exact
    let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
    let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
    let v := fun (k : ℕ) (x : Fin (k+1) → ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1:ℝ)^J.card * (max (1-2*(∑ i ∈ J, x i)) 0)^2
    let I := fun k => mass k 1 (fun x => max (v k x) 0)
    let V := fun k => ∫ y, I k y
    MeasureTheory.Integrable (I 1) ∧ MeasureTheory.Integrable (I 2) ∧
      V 1 = 2 ∧ V 2 = 4*Real.log 2-Real.pi^2/6 ∧
      3.12765 < V 1 + V 2 ∧ V 1 + V 2 < 3.1277) := by
  dsimp only
  let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k + 1)) =>
    if h : i.val < k then y ⟨i.val, h⟩ else u - ∑ j, y j
  let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k + 1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
    let x := lift k u y
    if ∀ i, 0 < x i then f x / (((k + 1).factorial : ℝ) * ∏ i, x i) else 0
  let v := fun (k : ℕ) (x : Fin (k + 1) → ℝ) =>
    ∑ J ∈ (Finset.univ : Finset (Fin (k + 1))).powerset,
      (-1 : ℝ) ^ J.card * (max (1 - 2 * (∑ i ∈ J, x i)) 0) ^ 2
  let I := fun k => mass k 1 (fun x => max (v k x) 0)
  -- Step 1: Simplify I 1
  have hI1_eq : I 1 = (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ => (2 : ℝ))) ∘
      (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
    ext y
    simp only [I, mass, lift, Function.comp_apply, MeasurableEquiv.funUnique_apply,
      Set.indicator, Set.mem_Ioo]
    set t := y 0
    have hdef : y default = t := rfl
    rw [hdef]
    have hall : (∀ i : Fin 2, 0 < if h : i.val < 1 then y ⟨i.val, h⟩ else 1 - ∑ j : Fin 1, y j) ↔
        0 < t ∧ t < 1 := by
      constructor
      · intro h
        have h0 := h 0
        have h1 := h 1
        simp [Fin.sum_univ_one, t] at h0 h1
        exact ⟨h0, by linarith⟩
      · rintro ⟨ht0, ht1⟩ i
        fin_cases i
        · simpa [t] using ht0
        · simp [Fin.sum_univ_one, t]; linarith
    by_cases ht : 0 < t ∧ t < 1
    · rw [if_pos (hall.mpr ht), if_pos ht]
      have hv1 : v 1 (fun i : Fin 2 => if h : i.val < 1 then y ⟨i.val, h⟩ else 1 - ∑ j : Fin 1, y j) =
          4 * t * (1 - t) := by
        simp only [v]
        have hpow : (Finset.univ : Finset (Fin 2)).powerset =
            {∅, {0}, {1}, {0, 1}} := by decide
        rw [hpow]
        have hne1 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
        have hne2 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), {0, 1}} : Finset (Finset (Fin 2))) := by decide
        have hne3 : ({1} : Finset (Fin 2)) ∉ ({({0, 1} : Finset (Fin 2))} : Finset (Finset (Fin 2))) := by decide
        rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_singleton]
        have h01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
        have h01sum : ∑ i ∈ ({0, 1} : Finset (Fin 2)),
            (if h : i.val < 1 then y ⟨i.val, h⟩ else 1 - ∑ j : Fin 1, y j) = 1 := by
          rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
          simp [Fin.sum_univ_one, t]
        simp only [Finset.card_empty, Finset.sum_empty, Finset.card_singleton, Finset.sum_singleton,
          h01, h01sum]
        have hx0 : (if h : (0 : Fin 2).val < 1 then y ⟨(0 : Fin 2).val, h⟩ else 1 - ∑ j : Fin 1, y j) = t := by
          simp [t]
        have hx1 : (if h : (1 : Fin 2).val < 1 then y ⟨(1 : Fin 2).val, h⟩ else 1 - ∑ j : Fin 1, y j) = 1 - t := by
          simp [Fin.sum_univ_one, t]
        rw [hx0, hx1]
        have h1m2 : 1 - 2 * (1 - t) = -(1 - 2 * t) := by ring
        rw [h1m2]
        have hmax1 : (max (1 - 2 * (0 : ℝ)) 0) ^ 2 = 1 := by norm_num
        have hmax2 : (max (1 - 2 * (1 : ℝ)) 0) ^ 2 = 0 := by norm_num
        rw [hmax1, hmax2]
        by_cases hhalf : 1 - 2 * t ≥ 0
        · rw [max_eq_left hhalf, max_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      rw [hv1, max_eq_left (by nlinarith [ht.1, ht.2])]
      have hprod2 : (∏ i : Fin 2, if h : i.val < 1 then y ⟨i.val, h⟩ else 1 - ∑ j : Fin 1, y j) = t * (1 - t) := by
        rw [Fin.prod_univ_two]
        have hx0 : (if h : (0 : Fin 2).val < 1 then y ⟨(0 : Fin 2).val, h⟩ else 1 - ∑ j : Fin 1, y j) = t := by
          simp [t]
        have hx1 : (if h : (1 : Fin 2).val < 1 then y ⟨(1 : Fin 2).val, h⟩ else 1 - ∑ j : Fin 1, y j) = 1 - t := by
          simp [Fin.sum_univ_one, t]
        rw [hx0, hx1]
      rw [hprod2]
      have ht0 : t ≠ 0 := ne_of_gt ht.1
      have h1t0 : 1 - t ≠ 0 := by linarith [ht.2]
      have hfac2 : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [hfac2]
      field_simp [ht0, h1t0]
      ring
    · rw [if_neg (fun h => ht (hall.mp h)), if_neg ht]
  have hI1_int : Integrable (I 1) := by
    rw [hI1_eq]
    have h1 : Integrable (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ => (2 : ℝ))) :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
    exact ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr h1
  have hV1 : (∫ y, I 1 y) = 2 := by
    rw [hI1_eq]
    change (∫ y, (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ => (2 : ℝ)))
      ((MeasurableEquiv.funUnique (Fin 1) ℝ) y)) = 2
    erw [(MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
      (g := Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ => (2 : ℝ)))]
    rw [MeasureTheory.integral_indicator measurableSet_Ioo, MeasureTheory.setIntegral_const,
        smul_eq_mul, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  -- Step 2: Decompose I 2 into 6 bounded measurable pieces on ℝ × ℝ
  have hI2_eq : I 2 = g2_fn ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)) := by
    ext y
    simp only [I, mass, lift, Function.comp_apply, MeasurableEquiv.finTwoArrow_apply]
    set a := y 0
    set b := y 1
    set c := 1 - a - b
    have hsum2 : ∑ j : Fin 2, y j = a + b := Fin.sum_univ_two y
    have hall : (∀ i : Fin 3, 0 < if h : i.val < 2 then y ⟨i.val, h⟩ else 1 - ∑ j : Fin 2, y j) ↔
        0 < a ∧ 0 < b ∧ a + b < 1 := by
      constructor
      · intro h
        have x0 := h 0; have x1 := h 1; have x2 := h 2
        simp [hsum2, a, b] at x0 x1 x2
        exact ⟨x0, x1, by linarith⟩
      · rintro ⟨ha, hb, hab⟩ i
        fin_cases i
        · simpa [a] using ha
        · simpa [b] using hb
        · simp [hsum2, a, b]; linarith
    by_cases htri : 0 < a ∧ 0 < b ∧ a + b < 1
    · rw [if_pos (hall.mpr htri)]
      have ha0 : 0 < a := htri.1
      have hb0 : 0 < b := htri.2.1
      have hc0 : 0 < c := by linarith [htri.2.2]
      have hv2 : v 2 (fun i : Fin 3 => if h : i.val < 2 then y ⟨i.val, h⟩ else 1 - ∑ j : Fin 2, y j) =
          1 - (max (1 - 2 * a) 0) ^ 2 - (max (1 - 2 * b) 0) ^ 2 - (max (1 - 2 * c) 0) ^ 2 +
          (max (2 * c - 1) 0) ^ 2 + (max (2 * a - 1) 0) ^ 2 + (max (2 * b - 1) 0) ^ 2 := by
        simp only [v]
        have hpow : (Finset.univ : Finset (Fin 3)).powerset =
            {∅, {0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}, {0, 1, 2}} := by decide
        rw [hpow]
        repeat rw [Finset.sum_insert (by decide)]
        rw [Finset.sum_singleton]
        have hvals :
            (∑ i ∈ ({0, 1} : Finset (Fin 3)), (if h : i.val < 2 then y ⟨i.val, h⟩ else 1 - ∑ j : Fin 2, y j)) = a + b ∧
            (∑ i ∈ ({1, 2} : Finset (Fin 3)), (if h : i.val < 2 then y ⟨i.val, h⟩ else 1 - ∑ j : Fin 2, y j)) = b + c ∧
            (∑ i ∈ ({0, 2} : Finset (Fin 3)), (if h : i.val < 2 then y ⟨i.val, h⟩ else 1 - ∑ j : Fin 2, y j)) = a + c ∧
            (∑ i ∈ ({0, 1, 2} : Finset (Fin 3)), (if h : i.val < 2 then y ⟨i.val, h⟩ else 1 - ∑ j : Fin 2, y j)) = 1 := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]; simp [a, b]
          · rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]; simp [hsum2, a, b, c]; ring
          · rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]; simp [hsum2, a, b, c]; ring
          · rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
            simp [hsum2, a, b]; ring
        have hcards :
            ({0, 1} : Finset (Fin 3)).card = 2 ∧ ({1, 2} : Finset (Fin 3)).card = 2 ∧
            ({0, 2} : Finset (Fin 3)).card = 2 ∧ ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
        simp only [Finset.card_empty, Finset.sum_empty, Finset.card_singleton, Finset.sum_singleton,
          hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2, hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2]
        have hx0 : (if h : (0 : Fin 3).val < 2 then y ⟨(0 : Fin 3).val, h⟩ else 1 - ∑ j : Fin 2, y j) = a := by simp [a]
        have hx1 : (if h : (1 : Fin 3).val < 2 then y ⟨(1 : Fin 3).val, h⟩ else 1 - ∑ j : Fin 2, y j) = b := by simp [b]
        have hx2 : (if h : (2 : Fin 3).val < 2 then y ⟨(2 : Fin 3).val, h⟩ else 1 - ∑ j : Fin 2, y j) = c := by
          simp [hsum2, a, b, c]; ring
        rw [hx0, hx1, hx2]
        have he1 : 1 - 2 * (a + b) = 2 * c - 1 := by simp [c]; ring
        have he2 : 1 - 2 * (b + c) = 2 * a - 1 := by simp [c]; ring
        have he3 : 1 - 2 * (a + c) = 2 * b - 1 := by simp [c]; ring
        rw [he1, he2, he3]
        have hm0 : (max (1 - 2 * (0 : ℝ)) 0) ^ 2 = 1 := by norm_num
        have hm1 : (max (1 - 2 * (1 : ℝ)) 0) ^ 2 = 0 := by norm_num
        rw [hm0, hm1]
        ring
      have hprod3 : (∏ i : Fin 3, if h : i.val < 2 then y ⟨i.val, h⟩ else 1 - ∑ j : Fin 2, y j) = a * b * c := by
        rw [Fin.prod_univ_three]
        have hx0 : (if h : (0 : Fin 3).val < 2 then y ⟨(0 : Fin 3).val, h⟩ else 1 - ∑ j : Fin 2, y j) = a := by simp [a]
        have hx1 : (if h : (1 : Fin 3).val < 2 then y ⟨(1 : Fin 3).val, h⟩ else 1 - ∑ j : Fin 2, y j) = b := by simp [b]
        have hx2 : (if h : (2 : Fin 3).val < 2 then y ⟨(2 : Fin 3).val, h⟩ else 1 - ∑ j : Fin 2, y j) = c := by
          simp [hsum2, a, b, c]; ring
        rw [hx0, hx1, hx2]
      rw [hv2, hprod3]
      have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hfac3]
      have hane : a ≠ 0 := ne_of_gt ha0
      have hbne : b ≠ 0 := ne_of_gt hb0
      have hcne : c ≠ 0 := ne_of_gt hc0
      have hcne' : 1 - a - b ≠ 0 := hcne
      by_cases hab_le : a + b ≤ 1 / 2
      · have hv_eq : 1 - (max (1 - 2 * a) 0) ^ 2 - (max (1 - 2 * b) 0) ^ 2 - (max (1 - 2 * c) 0) ^ 2 +
            (max (2 * c - 1) 0) ^ 2 + (max (2 * a - 1) 0) ^ 2 + (max (2 * b - 1) 0) ^ 2 = 8 * a * b := by
          rw [max_eq_left (by linarith : 0 ≤ 1 - 2 * a),
              max_eq_left (by linarith : 0 ≤ 1 - 2 * b),
              max_eq_right (by linarith : 1 - 2 * c ≤ 0),
              max_eq_left (by linarith : 0 ≤ 2 * c - 1),
              max_eq_right (by linarith : 2 * a - 1 ≤ 0),
              max_eq_right (by linarith : 2 * b - 1 ≤ 0)]
          simp only [c]; ring
        rw [hv_eq, max_eq_left (by nlinarith)]
        simp only [g2_fn, gA_fn, gB_fn, gC_fn, h0_fn, h1_fn, h2_fn]
        rw [if_pos ⟨ha0, hb0, hab_le⟩,
            if_neg (by intro h; linarith [h.1]),
            if_neg (by intro h; linarith [h.2.1]),
            if_neg (by intro h; linarith [h.2.2.2.2]),
            if_neg (by intro h; linarith [h.2.2.2.2]),
            if_neg (by intro h; linarith [h.2.2.2.2])]
        simp only [c]
        field_simp [hane, hbne, hcne']
        ring
      · by_cases ha_ge : 1 / 2 ≤ a
        · have hv_eq : 1 - (max (1 - 2 * a) 0) ^ 2 - (max (1 - 2 * b) 0) ^ 2 - (max (1 - 2 * c) 0) ^ 2 +
              (max (2 * c - 1) 0) ^ 2 + (max (2 * a - 1) 0) ^ 2 + (max (2 * b - 1) 0) ^ 2 = 8 * b * c := by
            rw [max_eq_right (by linarith : 1 - 2 * a ≤ 0),
                max_eq_left (by linarith : 0 ≤ 1 - 2 * b),
                max_eq_left (by linarith : 0 ≤ 1 - 2 * c),
                max_eq_right (by linarith : 2 * c - 1 ≤ 0),
                max_eq_left (by linarith : 0 ≤ 2 * a - 1),
                max_eq_right (by linarith : 2 * b - 1 ≤ 0)]
            simp only [c]; ring
          rw [hv_eq, max_eq_left (by nlinarith)]
          simp only [g2_fn, gA_fn, gB_fn, gC_fn, h0_fn, h1_fn, h2_fn]
          rw [if_neg (by intro h; linarith [h.2.2]),
              if_pos ⟨ha_ge, hb0, htri.2.2⟩,
              if_neg (by intro h; linarith [h.2.1, h.2.2]),
              if_neg (by intro h; linarith [h.2.1]),
              if_neg (by intro h; linarith [h.2.1]),
              if_neg (by intro h; linarith [h.2.1])]
          field_simp [hane, hbne, hcne]
          ring
        · by_cases hb_ge : 1 / 2 ≤ b
          · have hv_eq : 1 - (max (1 - 2 * a) 0) ^ 2 - (max (1 - 2 * b) 0) ^ 2 - (max (1 - 2 * c) 0) ^ 2 +
                (max (2 * c - 1) 0) ^ 2 + (max (2 * a - 1) 0) ^ 2 + (max (2 * b - 1) 0) ^ 2 = 8 * a * c := by
              rw [max_eq_left (by linarith : 0 ≤ 1 - 2 * a),
                  max_eq_right (by linarith : 1 - 2 * b ≤ 0),
                  max_eq_left (by linarith : 0 ≤ 1 - 2 * c),
                  max_eq_right (by linarith : 2 * c - 1 ≤ 0),
                  max_eq_right (by linarith : 2 * a - 1 ≤ 0),
                  max_eq_left (by linarith : 0 ≤ 2 * b - 1)]
              simp only [c]; ring
            rw [hv_eq, max_eq_left (by nlinarith)]
            simp only [g2_fn, gA_fn, gB_fn, gC_fn, h0_fn, h1_fn, h2_fn]
            rw [if_neg (by intro h; linarith [h.2.2]),
                if_neg (by intro h; linarith [h.1]),
                if_pos ⟨ha0, hb_ge, htri.2.2⟩,
                if_neg (by intro h; linarith [h.2.2.2.1]),
                if_neg (by intro h; linarith [h.2.2.2.1]),
                if_neg (by intro h; linarith [h.2.2.2.1])]
            field_simp [hane, hbne, hcne]
            ring
          · have ha_lt : a < 1 / 2 := lt_of_not_ge ha_ge
            have hb_lt : b < 1 / 2 := lt_of_not_ge hb_ge
            have hab_gt : 1 / 2 < a + b := lt_of_not_ge hab_le
            have hv_eq : 1 - (max (1 - 2 * a) 0) ^ 2 - (max (1 - 2 * b) 0) ^ 2 - (max (1 - 2 * c) 0) ^ 2 +
                (max (2 * c - 1) 0) ^ 2 + (max (2 * a - 1) 0) ^ 2 + (max (2 * b - 1) 0) ^ 2 =
                2 * a * (1 - 2 * a) + 2 * b * (1 - 2 * b) + 2 * c * (1 - 2 * c) := by
              rw [max_eq_left (by linarith : 0 ≤ 1 - 2 * a),
                  max_eq_left (by linarith : 0 ≤ 1 - 2 * b),
                  max_eq_left (by linarith : 0 ≤ 1 - 2 * c),
                  max_eq_right (by linarith : 2 * c - 1 ≤ 0),
                  max_eq_right (by linarith : 2 * a - 1 ≤ 0),
                  max_eq_right (by linarith : 2 * b - 1 ≤ 0)]
              simp only [c]; ring
            rw [hv_eq, max_eq_left (by nlinarith)]
            simp only [g2_fn, gA_fn, gB_fn, gC_fn, h0_fn, h1_fn, h2_fn]
            rw [if_neg (by intro h; linarith [h.2.2]),
                if_neg (by intro h; linarith [h.1]),
                if_neg (by intro h; linarith [h.2.1]),
                if_pos ⟨ha0, ha_lt, hb0, hb_lt, hab_gt⟩,
                if_pos ⟨ha0, ha_lt, hb0, hb_lt, hab_gt⟩,
                if_pos ⟨ha0, ha_lt, hb0, hb_lt, hab_gt⟩]
            simp only [c]
            field_simp [hane, hbne, hcne']
            ring
    · rw [if_neg (fun h => htri (hall.mp h))]
      simp only [g2_fn, gA_fn, gB_fn, gC_fn, h0_fn, h1_fn, h2_fn]
      rw [if_neg (by intro h; exact htri ⟨h.1, h.2.1, by linarith⟩),
          if_neg (by intro h; exact htri ⟨by linarith, h.2.1, h.2.2⟩),
          if_neg (by intro h; exact htri ⟨h.1, by linarith, h.2.2⟩),
          if_neg (by intro h; exact htri ⟨h.1, h.2.2.1, by linarith⟩),
          if_neg (by intro h; exact htri ⟨h.1, h.2.2.1, by linarith⟩),
          if_neg (by intro h; exact htri ⟨h.1, h.2.2.1, by linarith⟩)]
      ring
  have hI2_int : Integrable (I 2) := by
    rw [hI2_eq]
    exact ((MeasureTheory.volume_preserving_finTwoArrow ℝ).integrable_comp_emb
      (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding).mpr g2_fn_int_and_integral.1
  have hV2 : (∫ y, I 2 y) = 4 * Real.log 2 - Real.pi ^ 2 / 6 := by
    rw [hI2_eq]
    change (∫ y, g2_fn ((MeasurableEquiv.finTwoArrow (α := ℝ)) y)) = _
    erw [(MeasureTheory.volume_preserving_finTwoArrow ℝ).integral_comp' (g := g2_fn)]
    exact g2_fn_int_and_integral.2
  refine ⟨hI1_int, hI2_int, hV1, hV2, ?_, ?_⟩
  · rw [hV1, hV2]
    have hl := Real.log_two_gt_d9
    have hp := Real.pi_lt_d6
    nlinarith [Real.pi_pos]
  · rw [hV1, hV2]
    have hl := Real.log_two_lt_d9
    have hp := Real.pi_gt_d6
    nlinarith [Real.pi_pos]
