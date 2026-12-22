import Conjectures.TriangleLogSaving.Pv06.SmoothFourier
import Conjectures.TriangleLogSaving.Pv06.ExplicitKernel
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace Conjectures.TriangleLogSaving.Pv06

open Real MeasureTheory Set Filter Finset
open AnalyticNumberTheory.RiemannZeta Conjectures.TriangleLogSaving.Pv06.ExplicitKernel
open scoped Topology ContDiff ArithmeticFunction.vonMangoldt FourierTransform

noncomputable section

/-! ### Part 1: Self-convolution smooth bump `convBump` and its Fourier transform -/

/-- Self-convolution `g(v) = ∫ η(u + v) η(u) du` of the even smooth cutoff `η = psiExt ψ`. -/
def convBump (ψ : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ u : ℝ, psiExt ψ (u + v) * psiExt ψ u

/-- Nonnegative Fourier weight `W(y) = ‖psiHat ψ (-y / (2π))‖^2`. -/
def fourierWeight (ψ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ‖psiHat ψ (-y / (2 * Real.pi))‖ ^ 2

private lemma psiExt_nonneg {ψ : ℝ → ℝ}
    (hψ_bd : ∀ x : ℝ, 0 ≤ x → 0 ≤ ψ x ∧ ψ x ≤ 1) (t : ℝ) :
    0 ≤ psiExt ψ t := (hψ_bd |t| (abs_nonneg t)).1

private lemma psiExt_le_one {ψ : ℝ → ℝ}
    (hψ_bd : ∀ x : ℝ, 0 ≤ x → 0 ≤ ψ x ∧ ψ x ≤ 1) (t : ℝ) :
    psiExt ψ t ≤ 1 := (hψ_bd |t| (abs_nonneg t)).2

private lemma psiExt_zero_of_abs_ge {ψ : ℝ → ℝ}
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) {t : ℝ} (ht : 0.48 ≤ |t|) :
    psiExt ψ t = 0 := hψ0 |t| ht

private lemma psiExt_one_of_abs_le {ψ : ℝ → ℝ}
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1) {t : ℝ} (ht : |t| ≤ 0.47) :
    psiExt ψ t = 1 := hψ1 |t| (abs_nonneg t) ht

private lemma iteratedDeriv_psiExt_zero_of_abs_gt {ψ : ℝ → ℝ}
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) :
    ∀ k : ℕ, ∀ {t : ℝ}, 0.48 < |t| → iteratedDeriv k (psiExt ψ) t = 0 := by
  intro k
  induction k with
  | zero =>
    intro t ht
    rw [iteratedDeriv_zero]
    exact psiExt_zero_of_abs_ge hψ0 (le_of_lt ht)
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (psiExt ψ) =ᶠ[𝓝 t] fun _ : ℝ => (0 : ℝ) := by
      have hopen : IsOpen {s : ℝ | (0.48 : ℝ) < |s|} :=
        isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact ih hs
    rw [hev.deriv_eq, deriv_const']

private lemma convBump_nonneg {ψ : ℝ → ℝ}
    (hψ_bd : ∀ x : ℝ, 0 ≤ x → 0 ≤ ψ x ∧ ψ x ≤ 1) (v : ℝ) :
    0 ≤ convBump ψ v :=
  integral_nonneg fun _ => mul_nonneg (psiExt_nonneg hψ_bd _) (psiExt_nonneg hψ_bd _)

private lemma convBump_eq_interval {ψ : ℝ → ℝ}
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) (v : ℝ) :
    convBump ψ v = ∫ u in (-1 : ℝ)..1, psiExt ψ (u + v) * psiExt ψ u := by
  unfold convBump
  symm
  refine intervalIntegral.integral_eq_integral_of_support_subset ?_
  intro u hu
  by_contra hnot
  have habs : (0.48 : ℝ) ≤ |u| := by
    rw [Set.mem_Ioc, not_and_or] at hnot
    rcases hnot with h | h
    · exact (show (0.48 : ℝ) ≤ -u by linarith).trans (neg_le_abs _)
    · exact (show (0.48 : ℝ) ≤ u by linarith).trans (le_abs_self _)
  exact hu (by simp [psiExt_zero_of_abs_ge hψ0 habs])

private lemma convBump_zero_le {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ_bd : ∀ x : ℝ, 0 ≤ x → 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) :
    convBump ψ 0 ≤ 2 := by
  rw [convBump_eq_interval hψ0]
  have hc : Continuous (fun u : ℝ => psiExt ψ (u + 0) * psiExt ψ u) :=
    ((psiExt_contDiff_real hψ_smooth hψ1).continuous.comp (continuous_id.add continuous_const)).mul
      (psiExt_contDiff_real hψ_smooth hψ1).continuous
  calc
    ∫ u in (-1 : ℝ)..1, psiExt ψ (u + 0) * psiExt ψ u
      ≤ ∫ _u in (-1 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
          intervalIntegrable_const fun u _ => by
            have h1 := psiExt_le_one hψ_bd (u + 0)
            have h2 := psiExt_le_one hψ_bd u
            have h3 := psiExt_nonneg hψ_bd (u + 0)
            have h4 := psiExt_nonneg hψ_bd u
            nlinarith
    _ = 2 := by norm_num

private lemma convBump_zero_of_abs_ge {ψ : ℝ → ℝ}
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) {v : ℝ} (hv : 1 ≤ |v|) :
    convBump ψ v = 0 := by
  unfold convBump
  have h0 : ∀ u : ℝ, psiExt ψ (u + v) * psiExt ψ u = 0 := by
    intro u
    by_cases hu : (0.48 : ℝ) ≤ |u|
    · rw [psiExt_zero_of_abs_ge hψ0 hu, mul_zero]
    · push Not at hu
      have huv : (0.48 : ℝ) ≤ |u + v| := by
        have htri := abs_sub_abs_le_abs_sub v (-u)
        rw [sub_neg_eq_add, abs_neg, add_comm] at htri
        linarith
      rw [psiExt_zero_of_abs_ge hψ0 huv, zero_mul]
  simp [h0]

private lemma continuous_conv_interval {f η : ℝ → ℝ}
    (hf : Continuous f) (hη : Continuous η) :
    Continuous (fun x : ℝ => ∫ u in (-1 : ℝ)..1, f (u + x) * η u) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (x₀ - 1) (x₀ + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hcont2 : Continuous (fun p : ℝ × ℝ => f (p.1 + p.2) * η p.1) :=
    (hf.comp (continuous_fst.add continuous_snd)).mul (hη.comp continuous_fst)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont2.continuousOn
  have hM' : ∀ x ∈ Metric.ball x₀ 1, ∀ u ∈ Icc (-1 : ℝ) 1, ‖f (u + x) * η u‖ ≤ max M 0 := by
    intro x hx u hu
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hx' : x ∈ Icc (x₀ - 1) (x₀ + 1) := by
      have := abs_lt.mp hx
      exact ⟨by linarith, by linarith⟩
    exact (hM (u, x) ⟨hu, hx'⟩).trans (le_max_left _ _)
  have hmain : ContinuousAt (fun x : ℝ => ∫ u in Ioc (-1 : ℝ) 1, f (u + x) * η u) x₀ := by
    refine continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun x =>
        ((hf.comp (continuous_id.add continuous_const)).mul hη).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hM' x hx u (Ioc_subset_Icc_self hu)
    · exact integrableOn_const (by simp [Real.volume_Ioc])
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
      exact ((hf.comp (continuous_const.add continuous_id)).mul continuous_const).continuousAt
  have heq : (fun x : ℝ => ∫ u in (-1 : ℝ)..1, f (u + x) * η u) =
      fun x : ℝ => ∫ u in Ioc (-1 : ℝ) 1, f (u + x) * η u := by
    ext x; exact intervalIntegral.integral_of_le (by norm_num)
  rw [heq]
  exact hmain

private lemma hasDerivAt_conv_interval {f η : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hη : Continuous η) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ u in (-1 : ℝ)..1, f (u + x) * η u)
      (∫ u in (-1 : ℝ)..1, deriv f (u + x₀) * η u) x₀ := by
  have heq : (fun x : ℝ => ∫ u in (-1 : ℝ)..1, f (u + x) * η u) =
      fun x : ℝ => ∫ u in Ioc (-1 : ℝ) 1, f (u + x) * η u := by
    ext x; exact intervalIntegral.integral_of_le (by norm_num)
  rw [heq, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (x₀ - 1) (x₀ + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hcont2 : Continuous (fun p : ℝ × ℝ => deriv f (p.1 + p.2) * η p.1) :=
    (hdf_cont.comp (continuous_fst.add continuous_snd)).mul (hη.comp continuous_fst)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont2.continuousOn
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (-1 : ℝ) 1))
    (F := fun x u => f (u + x) * η u)
    (F' := fun x u => deriv f (u + x) * η u)
    (bound := fun _ => max M 0)
    (s := Metric.ball x₀ 1)
    (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Filter.Eventually.of_forall fun x =>
      ((hf.continuous.comp (continuous_id.add continuous_const)).mul hη).aestronglyMeasurable)
    (((hf.continuous.comp (continuous_id.add continuous_const)).mul hη).integrableOn_Ioc)
    (((hdf_cont.comp (continuous_id.add continuous_const)).mul hη).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu x hx
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have hx' : x ∈ Icc (x₀ - 1) (x₀ + 1) := by
        have := abs_lt.mp hx
        exact ⟨by linarith, by linarith⟩
      exact (hM (u, x) ⟨Ioc_subset_Icc_self hu, hx'⟩).trans (le_max_left _ _))
    (integrableOn_const (by simp [Real.volume_Ioc]))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _ x _
      have hd1 : HasDerivAt (fun t : ℝ => u + t) 1 x := by
        simpa using (hasDerivAt_id' x).const_add u
      have hd2 : HasDerivAt f (deriv f (u + x)) (u + x) :=
        (hf.differentiable one_ne_zero (u + x)).hasDerivAt
      simpa [mul_one] using (hd2.comp x hd1).mul_const (η u))
  exact hres.2

private lemma psiExt_iteratedDeriv_contDiff {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k (psiExt ψ)) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using psiExt_contDiff_real hψ_smooth hψ1
  | succ k ih =>
    rw [iteratedDeriv_succ]
    refine contDiff_infty.mpr fun n => ?_
    exact (contDiff_succ_iff_deriv.mp (ih.of_le (by simp) : ContDiff ℝ (n + 1 : ℕ) _)).2.2

private lemma convBump_iteratedDeriv_eq {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) :
    ∀ k : ℕ, ∀ v : ℝ,
      iteratedDeriv k (convBump ψ) v =
        ∫ u in (-1 : ℝ)..1, iteratedDeriv k (psiExt ψ) (u + v) * psiExt ψ u := by
  intro k
  induction k with
  | zero =>
    intro v
    simp only [iteratedDeriv_zero]
    exact convBump_eq_interval hψ0 v
  | succ k ih =>
    intro v
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (convBump ψ) =
        fun x => ∫ u in (-1 : ℝ)..1, iteratedDeriv k (psiExt ψ) (u + x) * psiExt ψ u :=
      funext ih
    rw [hfun]
    have hsmooth_k : ContDiff ℝ 1 (iteratedDeriv k (psiExt ψ)) :=
      (psiExt_iteratedDeriv_contDiff hψ_smooth hψ1 k).of_le (by simp)
    have hd := hasDerivAt_conv_interval hsmooth_k
      (psiExt_contDiff_real hψ_smooth hψ1).continuous v
    rw [hd.deriv]
    congr 1; ext u
    rw [iteratedDeriv_succ]

private lemma convBump_iteratedDeriv_hasDerivAt {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) (k : ℕ) (v : ℝ) :
    HasDerivAt (iteratedDeriv k (convBump ψ)) (iteratedDeriv (k + 1) (convBump ψ) v) v := by
  have hfun : iteratedDeriv k (convBump ψ) =
      fun x => ∫ u in (-1 : ℝ)..1, iteratedDeriv k (psiExt ψ) (u + x) * psiExt ψ u :=
    funext (convBump_iteratedDeriv_eq hψ_smooth hψ1 hψ0 k)
  have hsmooth_k : ContDiff ℝ 1 (iteratedDeriv k (psiExt ψ)) :=
    (psiExt_iteratedDeriv_contDiff hψ_smooth hψ1 k).of_le (by simp)
  rw [hfun, convBump_iteratedDeriv_eq hψ_smooth hψ1 hψ0 (k + 1)]
  have hd := hasDerivAt_conv_interval hsmooth_k
    (psiExt_contDiff_real hψ_smooth hψ1).continuous v
  convert hd using 1
  congr 1; ext u
  rw [iteratedDeriv_succ]

private lemma convBump_iteratedDeriv_continuous {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) (k : ℕ) :
    Continuous (iteratedDeriv k (convBump ψ)) := by
  have hfun : iteratedDeriv k (convBump ψ) =
      fun x => ∫ u in (-1 : ℝ)..1, iteratedDeriv k (psiExt ψ) (u + x) * psiExt ψ u :=
    funext (convBump_iteratedDeriv_eq hψ_smooth hψ1 hψ0 k)
  rw [hfun]
  exact continuous_conv_interval
    (psiExt_iteratedDeriv_contDiff hψ_smooth hψ1 k).continuous
    (psiExt_contDiff_real hψ_smooth hψ1).continuous

private lemma convBump_iteratedDeriv_zero_of_abs_ge {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) (k : ℕ) {v : ℝ} (hv : 1 ≤ |v|) :
    iteratedDeriv k (convBump ψ) v = 0 := by
  rw [convBump_iteratedDeriv_eq hψ_smooth hψ1 hψ0 k v]
  have h0 : ∀ u : ℝ, iteratedDeriv k (psiExt ψ) (u + v) * psiExt ψ u = 0 := by
    intro u
    by_cases hu : (0.48 : ℝ) ≤ |u|
    · rw [psiExt_zero_of_abs_ge hψ0 hu, mul_zero]
    · push Not at hu
      have huv : (0.48 : ℝ) < |u + v| := by
        have htri := abs_sub_abs_le_abs_sub v (-u)
        rw [sub_neg_eq_add, abs_neg, add_comm] at htri
        linarith
      rw [iteratedDeriv_psiExt_zero_of_abs_gt hψ0 k huv, zero_mul]
  simp [h0]

set_option maxHeartbeats 800000 in
private lemma convBump_lap_imag {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) (y : ℝ) :
    lap (convBump ψ) ((y : ℂ) * Complex.I) = (fourierWeight ψ y : ℂ) := by
  have hη_cont : Continuous (fun t : ℝ => (psiExt ψ t : ℂ)) :=
    (psiExt_contDiff_complex hψ_smooth hψ1).continuous
  have hη_cs : HasCompactSupport (fun t : ℝ => (psiExt ψ t : ℂ)) :=
    psiExt_hasCompactSupport hψ0
  have hhat : psiHat ψ (-y / (2 * Real.pi)) =
      ∫ t : ℝ, (psiExt ψ t : ℂ) * Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)) := by
    unfold psiHat
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    apply congrArg ((psiExt ψ t : ℂ) * ·)
    apply congrArg Complex.exp
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    push_cast
    field_simp [hpi]
  have hconj : starRingEnd ℂ (psiHat ψ (-y / (2 * Real.pi))) =
      ∫ s : ℝ, (psiExt ψ s : ℂ) * Complex.exp (-((y : ℂ) * Complex.I * (s : ℂ))) := by
    rw [hhat, ← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    rw [Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    apply congrArg ((psiExt ψ s : ℂ) * ·)
    apply congrArg Complex.exp
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hprod_int : Integrable (Function.uncurry fun v u : ℝ =>
      (psiExt ψ (u + v) : ℂ) * (psiExt ψ u : ℂ) *
        Complex.exp ((y : ℂ) * Complex.I * (v : ℂ))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hcont : Continuous (fun p : ℝ × ℝ =>
        (psiExt ψ (p.2 + p.1) : ℂ) * (psiExt ψ p.2 : ℂ) *
          Complex.exp ((y : ℂ) * Complex.I * (p.1 : ℂ))) := by
      have hc1 : Continuous (fun p : ℝ × ℝ => (psiExt ψ (p.2 + p.1) : ℂ)) :=
        hη_cont.comp (continuous_snd.add continuous_fst)
      have hc2 : Continuous (fun p : ℝ × ℝ => (psiExt ψ p.2 : ℂ)) :=
        hη_cont.comp continuous_snd
      have hc3 : Continuous (fun p : ℝ × ℝ => Complex.exp ((y : ℂ) * Complex.I * (p.1 : ℂ))) := by
        fun_prop
      exact (hc1.mul hc2).mul hc3
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (K := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (isCompact_Icc.prod isCompact_Icc) ?_
    intro p hp
    by_contra hnot
    have hzero : psiExt ψ (p.2 + p.1) * psiExt ψ p.2 = 0 := by
      by_cases h2 : (0.48 : ℝ) ≤ |p.2|
      · rw [psiExt_zero_of_abs_ge hψ0 h2, mul_zero]
      · push Not at h2
        have h1 : (1 : ℝ) < |p.1| := by
          by_contra hle
          push Not at hle
          apply hnot
          refine ⟨abs_le.mp hle, abs_le.mp (by linarith)⟩
        have h12 : (0.48 : ℝ) ≤ |p.2 + p.1| := by
          have htri := abs_sub_abs_le_abs_sub p.1 (-p.2)
          rw [sub_neg_eq_add, abs_neg, add_comm] at htri
          linarith
        rw [psiExt_zero_of_abs_ge hψ0 h12, zero_mul]
    apply hp
    change (psiExt ψ (p.2 + p.1) : ℂ) * (psiExt ψ p.2 : ℂ) * _ = 0
    rw [← Complex.ofReal_mul, hzero, Complex.ofReal_zero, zero_mul]
  have hW_eq : (fourierWeight ψ y : ℂ) =
      psiHat ψ (-y / (2 * Real.pi)) * starRingEnd ℂ (psiHat ψ (-y / (2 * Real.pi))) := by
    unfold fourierWeight
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hW_eq, hconj, hhat]
  symm
  unfold lap
  have hinner : ∀ v : ℝ,
      (convBump ψ v : ℂ) * Complex.exp ((y : ℂ) * Complex.I * (v : ℂ)) =
      ∫ u : ℝ, (psiExt ψ (u + v) : ℂ) * (psiExt ψ u : ℂ) *
        Complex.exp ((y : ℂ) * Complex.I * (v : ℂ)) := by
    intro v
    unfold convBump
    have hre : ((∫ u : ℝ, psiExt ψ (u + v) * psiExt ψ u : ℝ) : ℂ) =
        ∫ u : ℝ, ((psiExt ψ (u + v) * psiExt ψ u : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm
        (by
          have hc : Continuous (fun u : ℝ => psiExt ψ (u + v) * psiExt ψ u) :=
            ((psiExt_contDiff_real hψ_smooth hψ1).continuous.comp
              (continuous_id.add continuous_const)).mul
              (psiExt_contDiff_real hψ_smooth hψ1).continuous
          exact hc.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (K := Icc (-1 : ℝ) 1) isCompact_Icc fun u hu => by
              by_contra hnot
              have habs : (0.48 : ℝ) ≤ |u| := by
                rw [Set.mem_Icc, not_and_or] at hnot
                rcases hnot with h | h
                · exact (show (0.48 : ℝ) ≤ -u by linarith).trans (neg_le_abs _)
                · exact (show (0.48 : ℝ) ≤ u by linarith).trans (le_abs_self _)
              exact hu (by simp [psiExt_zero_of_abs_ge hψ0 habs])))).symm
    rw [hre, ← integral_mul_const]
    congr 1; ext u; push_cast; rfl
  simp_rw [hinner]
  rw [integral_integral_swap hprod_int]
  have hshift : ∀ u : ℝ,
      (∫ v : ℝ, (psiExt ψ (u + v) : ℂ) * (psiExt ψ u : ℂ) *
        Complex.exp ((y : ℂ) * Complex.I * (v : ℂ))) =
      ((psiExt ψ u : ℂ) * Complex.exp (-((y : ℂ) * Complex.I * (u : ℂ)))) *
        (∫ t : ℝ, (psiExt ψ t : ℂ) * Complex.exp ((y : ℂ) * Complex.I * (t : ℂ))) := by
    intro u
    rw [← integral_const_mul]
    have hsub := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun t : ℝ => ((psiExt ψ u : ℂ) * Complex.exp (-((y : ℂ) * Complex.I * (u : ℂ)))) *
        ((psiExt ψ t : ℂ) * Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)))) u
    rw [← hsub]
    congr 1; ext v
    have hexp : Complex.exp (-((y : ℂ) * Complex.I * (u : ℂ))) *
        Complex.exp ((y : ℂ) * Complex.I * ((u + v : ℝ) : ℂ)) =
        Complex.exp ((y : ℂ) * Complex.I * (v : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      (psiExt ψ (u + v) : ℂ) * (psiExt ψ u : ℂ) * Complex.exp ((y : ℂ) * Complex.I * (v : ℂ))
        = (psiExt ψ (u + v) : ℂ) * (psiExt ψ u : ℂ) *
            (Complex.exp (-((y : ℂ) * Complex.I * (u : ℂ))) *
              Complex.exp ((y : ℂ) * Complex.I * ((u + v : ℝ) : ℂ))) := by rw [hexp]
      _ = _ := by ring
  simp_rw [hshift]
  rw [integral_mul_const, mul_comm]

private lemma fourierWeight_properties {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ_bd : ∀ x : ℝ, 0 ≤ x → 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) :
    (∀ y : ℝ, 0 ≤ fourierWeight ψ y) ∧
    (∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ y : ℝ, |y| ≤ r₀ → (1 / 10 : ℝ) ≤ fourierWeight ψ y) ∧
    (∃ Cw : ℝ, 0 < Cw ∧ ∀ y : ℝ, fourierWeight ψ y ≤ Cw / (1 + |y|) ^ 4) := by
  refine ⟨fun y => sq_nonneg _, ?_, ?_⟩
  · -- Lower bound near 0
    have h0_ge : (0.94 : ℝ) ≤ (psiHat ψ 0).re := by
      unfold psiHat
      simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
      have hint_real : Integrable (psiExt ψ) :=
        (psiExt_contDiff_real hψ_smooth hψ1).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (K := Icc (-1 : ℝ) 1) isCompact_Icc fun t ht => by
            by_contra hnot
            have habs : (0.48 : ℝ) ≤ |t| := by
              rw [Set.mem_Icc, not_and_or] at hnot
              rcases hnot with h | h
              · exact (show (0.48 : ℝ) ≤ -t by linarith).trans (neg_le_abs _)
              · exact (show (0.48 : ℝ) ≤ t by linarith).trans (le_abs_self _)
            exact ht (psiExt_zero_of_abs_ge hψ0 habs))
      have hre : (∫ t : ℝ, (psiExt ψ t : ℂ)).re = ∫ t : ℝ, psiExt ψ t := by
        simpa using (Complex.reCLM.integral_comp_comm
          (Complex.ofRealCLM.integrable_comp hint_real)).symm
      rw [hre]
      calc
        (0.94 : ℝ) = ∫ _t in Icc (-(0.47 : ℝ)) 0.47, (1 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by norm_num)]
          norm_num
        _ = ∫ t in Icc (-(0.47 : ℝ)) 0.47, psiExt ψ t := by
          refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
          exact (psiExt_one_of_abs_le hψ1 (abs_le.mpr ⟨ht.1, ht.2⟩)).symm
        _ ≤ ∫ t : ℝ, psiExt ψ t :=
          setIntegral_le_integral hint_real (Filter.Eventually.of_forall (psiExt_nonneg hψ_bd))
    have hW0 : (1 / 2 : ℝ) < fourierWeight ψ 0 := by
      unfold fourierWeight
      simp only [neg_zero, zero_div]
      have h1 : (0.94 : ℝ) ≤ ‖psiHat ψ 0‖ :=
        h0_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      nlinarith
    have hW_cont : Continuous (fourierWeight ψ) := by
      unfold fourierWeight
      exact ((psiHat_continuous hψ_smooth hψ1 hψ0).comp
        (continuous_id.neg.div_const _)).norm.pow 2
    have hnhds : {y : ℝ | (1 / 10 : ℝ) < fourierWeight ψ y} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt continuous_const hW_cont).mem_nhds (by show (1 / 10 : ℝ) < fourierWeight ψ 0; linarith)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun y hy => ?_⟩
    have hyδ : y ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (hy.trans (min_le_left _ _)) (by linarith)
    exact le_of_lt (hball hyδ)
  · -- Fourth-power decay
    obtain ⟨M, hM, hdec⟩ := psiHat_decay hψ_smooth hψ1 hψ0 2
    refine ⟨M ^ 2 * (2 * Real.pi) ^ 4, by positivity, fun y => ?_⟩
    unfold fourierWeight
    have h1 := hdec (-y / (2 * Real.pi))
    have h2 : ‖psiHat ψ (-y / (2 * Real.pi))‖ ^ 2 ≤
        (M / (1 + |-y / (2 * Real.pi)|) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (1 + |y|) / (2 * Real.pi) ≤ 1 + |-y / (2 * Real.pi)| := by
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), add_div]
      have : (1 : ℝ) / (2 * Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have h4 : ((1 + |y|) / (2 * Real.pi)) ^ 4 ≤ (1 + |-y / (2 * Real.pi)|) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h3 4
    have h5 : (M / (1 + |-y / (2 * Real.pi)|) ^ 2) ^ 2 =
        M ^ 2 / (1 + |-y / (2 * Real.pi)|) ^ 4 := by
      rw [div_pow, ← pow_mul]
    rw [h5] at h2
    calc
      ‖psiHat ψ (-y / (2 * Real.pi))‖ ^ 2
        ≤ M ^ 2 / (1 + |-y / (2 * Real.pi)|) ^ 4 := h2
      _ ≤ M ^ 2 / ((1 + |y|) / (2 * Real.pi)) ^ 4 :=
          div_le_div_of_nonneg_left (sq_nonneg M) (by positivity) h4
      _ = M ^ 2 * (2 * Real.pi) ^ 4 / (1 + |y|) ^ 4 := by
          rw [div_pow]; field_simp

/-! ### Part 2: `K`-fold IBP for `lap (convBump ψ)` and scaled-modulated bump -/

private lemma ibp_step_compact {φ : ℝ → ℝ}
    (hφ_deriv : ∀ v : ℝ, HasDerivAt φ (deriv φ v) v)
    (hφ_cont : Continuous φ) (hd_cont : Continuous (deriv φ))
    (hφ_zero : ∀ v : ℝ, 1 ≤ |v| → φ v = 0) {z : ℂ} (hz : z ≠ 0) :
    (∫ v in (-2 : ℝ)..2, (φ v : ℂ) * Complex.exp (z * (v : ℂ))) =
      (-(1 / z)) * ∫ v in (-2 : ℝ)..2, ((deriv φ v : ℝ) : ℂ) * Complex.exp (z * (v : ℂ)) := by
  let F : ℝ → ℂ := fun v => (φ v : ℂ) * Complex.exp (z * (v : ℂ)) / z
  have hF_deriv : ∀ v ∈ uIcc (-2 : ℝ) 2,
      HasDerivAt F
        (((deriv φ v : ℝ) : ℂ) * Complex.exp (z * (v : ℂ)) / z +
          (φ v : ℂ) * Complex.exp (z * (v : ℂ))) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ => (φ x : ℂ)) ((deriv φ v : ℝ) : ℂ) v :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v (hφ_deriv v)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ)))
        (Complex.exp (z * (v : ℂ)) * z) v := by
      have hx : HasDerivAt (fun x : ℝ => z * (x : ℂ)) z v := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := v)).const_mul z
      simpa [mul_comm] using hx.cexp
    have h3 := (h1.mul h2).div_const z
    convert h3 using 1
    field_simp [hz]
  have hint1 : IntervalIntegrable
      (fun v : ℝ => ((deriv φ v : ℝ) : ℂ) * Complex.exp (z * (v : ℂ)) / z) volume (-2) 2 :=
    (((Complex.continuous_ofReal.comp hd_cont).mul (by fun_prop)).div_const z).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun v : ℝ => (φ v : ℂ) * Complex.exp (z * (v : ℂ))) volume (-2) 2 :=
    ((Complex.continuous_ofReal.comp hφ_cont).mul (by fun_prop)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint1.add hint2)
  have hF2 : F 2 = 0 := by
    dsimp [F]; rw [hφ_zero 2 (by norm_num), Complex.ofReal_zero, zero_mul, zero_div]
  have hFm2 : F (-2) = 0 := by
    dsimp [F]; rw [hφ_zero (-2) (by norm_num), Complex.ofReal_zero, zero_mul, zero_div]
  rw [hF2, hFm2, sub_zero, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_div] at hftc
  have hsol : (∫ v in (-2 : ℝ)..2, (φ v : ℂ) * Complex.exp (z * (v : ℂ))) =
      -((∫ v in (-2 : ℝ)..2, ((deriv φ v : ℝ) : ℂ) * Complex.exp (z * (v : ℂ))) / z) := by
    linear_combination hftc
  rw [hsol, one_div, div_eq_mul_inv]
  ring

private lemma convBump_lap_ibp_bound {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, z ≠ 0 →
      ‖lap (convBump ψ) z‖ ≤ M * Real.exp |z.re| / ‖z‖ ^ K := by
  have hcontK : Continuous (iteratedDeriv K (convBump ψ)) :=
    convBump_iteratedDeriv_continuous hψ_smooth hψ1 hψ0 K
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcontK.continuousOn
  refine ⟨4 * max B 0 + 1, by positivity, fun z hz => ?_⟩
  have hlap_eq : lap (convBump ψ) z =
      ∫ v in (-2 : ℝ)..2, (convBump ψ v : ℂ) * Complex.exp (z * (v : ℂ)) := by
    unfold lap
    symm
    refine intervalIntegral.integral_eq_integral_of_support_subset ?_
    intro v hv
    by_contra hnot
    have habs : (1 : ℝ) ≤ |v| := by
      rw [Set.mem_Ioc, not_and_or] at hnot
      rcases hnot with h | h
      · exact (show (1 : ℝ) ≤ -v by linarith).trans (neg_le_abs _)
      · exact (show (1 : ℝ) ≤ v by linarith).trans (le_abs_self _)
    exact hv (by simp [convBump_zero_of_abs_ge hψ0 habs])
  have hibp : ∀ k : ℕ,
      (∫ v in (-2 : ℝ)..2, (convBump ψ v : ℂ) * Complex.exp (z * (v : ℂ))) =
      (-(1 / z)) ^ k *
        ∫ v in (-2 : ℝ)..2, ((iteratedDeriv k (convBump ψ) v : ℝ) : ℂ) * Complex.exp (z * (v : ℂ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, pow_succ]
      have hstep := ibp_step_compact
        (φ := iteratedDeriv k (convBump ψ))
        (fun v => by
          rw [← iteratedDeriv_succ]
          exact convBump_iteratedDeriv_hasDerivAt hψ_smooth hψ1 hψ0 k v)
        (convBump_iteratedDeriv_continuous hψ_smooth hψ1 hψ0 k)
        (by
          have heq : deriv (iteratedDeriv k (convBump ψ)) = iteratedDeriv (k + 1) (convBump ψ) :=
            funext fun v => (iteratedDeriv_succ (f := convBump ψ) (n := k)).symm ▸ rfl
          rw [heq]
          exact convBump_iteratedDeriv_continuous hψ_smooth hψ1 hψ0 (k + 1))
        (fun v hv => convBump_iteratedDeriv_zero_of_abs_ge hψ_smooth hψ1 hψ0 k hv)
        hz
      have heq_d : ∀ v : ℝ, deriv (iteratedDeriv k (convBump ψ)) v =
          iteratedDeriv (k + 1) (convBump ψ) v := fun v => by
        rw [iteratedDeriv_succ]
      simp_rw [heq_d] at hstep
      rw [hstep]
      ring
  rw [hlap_eq, hibp K, norm_mul, norm_pow, norm_neg, norm_div, norm_one, div_pow, one_pow]
  have hint_bd : ‖∫ v in (-2 : ℝ)..2,
      ((iteratedDeriv K (convBump ψ) v : ℝ) : ℂ) * Complex.exp (z * (v : ℂ))‖ ≤
      (4 * max B 0 + 1) * Real.exp |z.re| := by
    have hpt : ∀ v ∈ uIoc (-2 : ℝ) 2,
        ‖((iteratedDeriv K (convBump ψ) v : ℝ) : ℂ) * Complex.exp (z * (v : ℂ))‖ ≤
          max B 0 * Real.exp |z.re| := by
      intro v hv
      rw [uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hv
      by_cases hv1 : (1 : ℝ) ≤ |v|
      · rw [convBump_iteratedDeriv_zero_of_abs_ge hψ_smooth hψ1 hψ0 K hv1,
            Complex.ofReal_zero, zero_mul, norm_zero]
        positivity
      · push Not at hv1
        rw [norm_mul, Complex.norm_real, Complex.norm_exp]
        have hre : (z * (v : ℂ)).re ≤ |z.re| := by
          have : (z * (v : ℂ)).re = z.re * v := by simp [Complex.mul_re]
          rw [this]
          calc
            z.re * v ≤ |z.re * v| := le_abs_self _
            _ = |z.re| * |v| := abs_mul _ _
            _ ≤ |z.re| * 1 := mul_le_mul_of_nonneg_left hv1.le (abs_nonneg _)
            _ = |z.re| := mul_one _
        exact mul_le_mul ((hB v (Ioc_subset_Icc_self hv)).trans (le_max_left _ _))
          (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (le_max_right _ _)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have habs4 : |(2 : ℝ) - (-2)| = 4 := by norm_num
    rw [habs4] at hle
    nlinarith [Real.exp_pos |z.re|]
  calc
    1 / ‖z‖ ^ K *
        ‖∫ v in (-2 : ℝ)..2, ((iteratedDeriv K (convBump ψ) v : ℝ) : ℂ) * Complex.exp (z * (v : ℂ))‖
      ≤ 1 / ‖z‖ ^ K * ((4 * max B 0 + 1) * Real.exp |z.re|) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = (4 * max B 0 + 1) * Real.exp |z.re| / ‖z‖ ^ K := by rw [one_div, div_eq_mul_inv]; ring

/-- Scaled and shifted bump `h(u) = R * convBump ψ (R * (u - u₀))`. -/
def scaledBump (ψ : ℝ → ℝ) (R u₀ u : ℝ) : ℝ :=
  R * convBump ψ (R * (u - u₀))

private lemma scaledBump_zero_of_abs_ge {ψ : ℝ → ℝ}
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) {R u₀ u : ℝ} (hR : 0 < R)
    (hu : 1 / R ≤ |u - u₀|) : scaledBump ψ R u₀ u = 0 := by
  unfold scaledBump
  rw [convBump_zero_of_abs_ge hψ0, mul_zero]
  rw [abs_mul, abs_of_pos hR]
  exact ((div_le_iff₀ hR).mp hu).trans_eq (by ring)

private lemma scaledBump_zero_of_nonpos {ψ : ℝ → ℝ}
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) {R u₀ u : ℝ} (hR : 0 < R)
    (hu₀ : 1 / R ≤ u₀) (hu : u ≤ 0) : scaledBump ψ R u₀ u = 0 :=
  scaledBump_zero_of_abs_ge hψ0 hR (by
    have h1 : 1 / R ≤ u₀ - u := by linarith
    have h2 : u₀ - u ≤ |u - u₀| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith)

private lemma scaledBump_lap {ψ : ℝ → ℝ} {R u₀ : ℝ} (hR : 0 < R) (z : ℂ) :
    lap (scaledBump ψ R u₀) z =
      Complex.exp (z * (u₀ : ℂ)) * lap (convBump ψ) (z / (R : ℂ)) := by
  unfold lap scaledBump
  have h1 : ∀ u : ℝ,
      ((R * convBump ψ (R * (u - u₀)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
      Complex.exp (z * (u₀ : ℂ)) *
        ((R : ℂ) * ((convBump ψ (R * (u - u₀)) : ℂ) *
          Complex.exp ((z / (R : ℂ)) * ((R * (u - u₀) : ℝ) : ℂ)))) := by
    intro u
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hexp : Complex.exp (z * (u₀ : ℂ)) *
        Complex.exp ((z / (R : ℂ)) * ((R * (u - u₀) : ℝ) : ℂ)) =
        Complex.exp (z * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hRne]; ring
    calc
      ((R * convBump ψ (R * (u - u₀)) : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))
        = (R : ℂ) * (convBump ψ (R * (u - u₀)) : ℂ) *
            (Complex.exp (z * (u₀ : ℂ)) *
              Complex.exp ((z / (R : ℂ)) * ((R * (u - u₀) : ℝ) : ℂ))) := by
            rw [Complex.ofReal_mul, hexp]
      _ = _ := by ring
  simp_rw [h1]
  rw [integral_const_mul, integral_const_mul]
  have hsub := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun t : ℝ => (convBump ψ (R * t) : ℂ) * Complex.exp ((z / (R : ℂ)) * ((R * t : ℝ) : ℂ))) u₀
  rw [hsub, Measure.integral_comp_mul_left
    (fun v : ℝ => (convBump ψ v : ℂ) * Complex.exp ((z / (R : ℂ)) * (v : ℂ))),
    abs_of_nonneg (inv_nonneg.mpr hR.le), Complex.real_smul]
  have hcancel : (R : ℂ) * ((R⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one]
  rw [← mul_assoc (R : ℂ), hcancel, one_mul]

private lemma scaledBump_mod_explicit {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0)
    (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    {R u₀ : ℝ} (hR : 0 < R) (hu₀ : 1 / R ≤ u₀) (s : ℝ) :
    Summable (fun k : ℕ =>
      (fourierWeight ψ (((Z.zero k).im - s) / R) : ℂ) *
        Complex.exp (((Z.zero k).im * u₀ : ℝ) * Complex.I)) ∧
    Summable (fun r : ℕ =>
      Complex.exp (((trivialZetaZero r - 1 / 2) * (u₀ : ℂ))) *
        lap (convBump ψ) (((trivialZetaZero r - 1 / 2) - (s : ℂ) * Complex.I) / (R : ℂ))) ∧
    (∑' k : ℕ, (fourierWeight ψ (((Z.zero k).im - s) / R) : ℂ) *
        Complex.exp (((Z.zero k).im * u₀ : ℝ) * Complex.I)) =
      -(∑' n : ℕ, if n = 0 then (0 : ℂ)
          else ((Λ n * scaledBump ψ R u₀ (Real.log n) / Real.sqrt n : ℝ) : ℂ) *
            Complex.exp (((s * (u₀ - Real.log n) : ℝ) : ℂ) * Complex.I)) +
      Complex.exp (((1 / 2 : ℂ) * (u₀ : ℂ))) *
        lap (convBump ψ) (((1 / 2 : ℂ) - (s : ℂ) * Complex.I) / (R : ℂ)) -
      (∑' r : ℕ, Complex.exp (((trivialZetaZero r - 1 / 2) * (u₀ : ℂ))) *
        lap (convBump ψ) (((trivialZetaZero r - 1 / 2) - (s : ℂ) * Complex.I) / (R : ℂ))) := by
  let h : ℝ → ℝ := scaledBump ψ R u₀
  let fCos : ℝ → ℝ := fun u => h u * Real.cos (s * u)
  let fSin : ℝ → ℝ := fun u => h u * Real.sin (s * u)
  have hcont_g : Continuous (convBump ψ) := by
    simpa [iteratedDeriv_zero] using convBump_iteratedDeriv_continuous hψ_smooth hψ1 hψ0 0
  have hcont_h : Continuous h :=
    continuous_const.mul (hcont_g.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hcont_fCos : Continuous fCos :=
    hcont_h.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hcont_fSin : Continuous fSin :=
    hcont_h.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hzero_h : ∀ u : ℝ, u₀ + 1 / R ≤ |u| → h u = 0 := fun u hu => by
    apply scaledBump_zero_of_abs_ge hψ0 hR
    have h1 := abs_sub_abs_le_abs_sub u u₀
    have hu0_nn : 0 ≤ u₀ := (by positivity : (0 : ℝ) ≤ 1 / R).trans hu₀
    rw [abs_of_nonneg hu0_nn] at h1
    linarith
  have hzero_fCos : ∀ u : ℝ, u₀ + 1 / R ≤ |u| → fCos u = 0 := fun u hu => by
    simp [fCos, hzero_h u hu]
  have hzero_fSin : ∀ u : ℝ, u₀ + 1 / R ≤ |u| → fSin u = 0 := fun u hu => by
    simp [fSin, hzero_h u hu]
  have hfCos0 : fCos 0 = 0 := by
    simp [fCos, h, scaledBump_zero_of_nonpos hψ0 hR hu₀ le_rfl]
  have hfSin0 : fSin 0 = 0 := by
    simp [fSin, h, scaledBump_zero_of_nonpos hψ0 hR hu₀ le_rfl]
  -- Line bounds for fCos and fSin using K = 2 IBP
  obtain ⟨M2, hM2, hIBP2⟩ := convBump_lap_ibp_bound hψ_smooth hψ1 hψ0 2
  have hlap_h_bd : ∀ z : ℂ, z ≠ 0 →
      ‖lap h z‖ ≤ M2 * Real.exp (z.re * u₀ + |z.re| / R) * R ^ 2 / ‖z‖ ^ 2 := by
    intro z hz
    rw [scaledBump_lap hR, norm_mul, Complex.norm_exp]
    have hre1 : (z * (u₀ : ℂ)).re = z.re * u₀ := by simp [Complex.mul_re]
    have hre2 : |(z / (R : ℂ)).re| = |z.re| / R := by
      rw [Complex.div_ofReal_re, abs_div, abs_of_pos hR]
    have hdiv_ne : z / (R : ℂ) ≠ 0 := div_ne_zero hz (Complex.ofReal_ne_zero.mpr hR.ne')
    have hnorm_div : ‖z / (R : ℂ)‖ = ‖z‖ / R := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    have hb := hIBP2 (z / (R : ℂ)) hdiv_ne
    rw [hre2, hnorm_div] at hb
    rw [hre1]
    calc
      Real.exp (z.re * u₀) * ‖lap (convBump ψ) (z / (R : ℂ))‖
        ≤ Real.exp (z.re * u₀) * (M2 * Real.exp (|z.re| / R) / (‖z‖ / R) ^ 2) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = M2 * (Real.exp (z.re * u₀) * Real.exp (|z.re| / R)) * R ^ 2 / ‖z‖ ^ 2 := by
          rw [div_pow]; field_simp [hR.ne', norm_ne_zero_iff.mpr hz]
      _ = M2 * Real.exp (z.re * u₀ + |z.re| / R) * R ^ 2 / ‖z‖ ^ 2 := by
          rw [← Real.exp_add]
  have hline_shift_ne : ∀ (σ : ℝ) (t : ℝ), line t + (σ : ℂ) * Complex.I ≠ 0 := by
    intro σ t h0
    have hre := congrArg Complex.re h0
    simp [line] at hre
  have hline_shift_norm : ∀ (σ t : ℝ),
      (1 + |t|) ^ 2 ≤ 4 * (1 + |σ|) ^ 2 * ‖line t + (σ : ℂ) * Complex.I‖ ^ 2 := by
    intro σ t
    have hre : (line t + (σ : ℂ) * Complex.I).re = 3 / 2 := by simp [line]
    have him : (line t + (σ : ℂ) * Complex.I).im = 2 * Real.pi * t + σ := by simp [line]
    have hsq : ‖line t + (σ : ℂ) * Complex.I‖ ^ 2 = (3 / 2) ^ 2 + (2 * Real.pi * t + σ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
    rw [hsq]
    have hpi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h1 : 1 + |t| ≤ 2 * (1 + |σ|) * (3 / 2 + |2 * Real.pi * t + σ|) := by
      have htri : 6 * |t| ≤ |2 * Real.pi * t + σ| + |σ| := by
        have ha : |2 * Real.pi * t| ≤ |2 * Real.pi * t + σ| + |σ| := by
          have := abs_sub_le (2 * Real.pi * t + σ) (-σ) 0
          have := abs_add_le (2 * Real.pi * t + σ) (-σ)
          simpa [add_neg_cancel_right, abs_neg] using this
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at ha
        nlinarith [abs_nonneg t]
      nlinarith [abs_nonneg t, abs_nonneg σ, abs_nonneg (2 * Real.pi * t + σ)]
    have h2 : (3 / 2 + |2 * Real.pi * t + σ|) ^ 2 ≤ 2 * ((3 / 2) ^ 2 + (2 * Real.pi * t + σ) ^ 2) := by
      have habs : |2 * Real.pi * t + σ| ^ 2 = (2 * Real.pi * t + σ) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (3 / 2 - |2 * Real.pi * t + σ|)]
    have hsq1 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow] at hsq1
    have h3 : 4 * (1 + |σ|) ^ 2 * (3 / 2 + |2 * Real.pi * t + σ|) ^ 2 ≤
        8 * (1 + |σ|) ^ 2 * ((3 / 2) ^ 2 + (2 * Real.pi * t + σ) ^ 2) := by
      nlinarith [sq_nonneg (1 + |σ|)]
    -- Actually check factor 4 vs 8: let's tighten h1 to 1 + |t| ≤ (1 + |σ|) * (3/2 + |2πt + σ|)
    have h1' : 1 + |t| ≤ (1 + |σ|) * (3 / 2 + |2 * Real.pi * t + σ|) := by
      have htri : 6 * |t| ≤ |2 * Real.pi * t + σ| + |σ| := by
        have ha : |2 * Real.pi * t| ≤ |2 * Real.pi * t + σ| + |σ| := by
          have := abs_add_le (2 * Real.pi * t + σ) (-σ)
          simpa [add_neg_cancel_right, abs_neg] using this
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at ha
        nlinarith [abs_nonneg t]
      nlinarith [abs_nonneg t, abs_nonneg σ, abs_nonneg (2 * Real.pi * t + σ)]
    have hsq1' := pow_le_pow_left₀ (by positivity) h1' 2
    rw [mul_pow] at hsq1'
    nlinarith [sq_nonneg (1 + |σ|)]
  have hcos_lap : ∀ z : ℂ, lap fCos z =
      (lap h (z + (s : ℂ) * Complex.I) + lap h (z - (s : ℂ) * Complex.I)) / 2 := by
    intro z
    unfold lap
    have hpt : ∀ u : ℝ, (fCos u : ℂ) * Complex.exp (z * (u : ℂ)) =
        ((h u : ℂ) * Complex.exp ((z + (s : ℂ) * Complex.I) * (u : ℂ)) +
         (h u : ℂ) * Complex.exp ((z - (s : ℂ) * Complex.I) * (u : ℂ))) / 2 := by
      intro u
      dsimp only [fCos]
      rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
      have h1 : Complex.exp ((z + (s : ℂ) * Complex.I) * (u : ℂ)) =
          Complex.exp (z * (u : ℂ)) * Complex.exp (((s * u : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp ((z - (s : ℂ) * Complex.I) * (u : ℂ)) =
          Complex.exp (z * (u : ℂ)) * Complex.exp (-(((s * u : ℝ) : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h1, h2]
      push_cast; ring
    simp_rw [hpt]
    rw [integral_div, integral_add
      (integrable_compact_lap hcont_h hzero_h _)
      (integrable_compact_lap hcont_h hzero_h _)]
  have hsin_lap : ∀ z : ℂ, lap fSin z =
      (lap h (z + (s : ℂ) * Complex.I) - lap h (z - (s : ℂ) * Complex.I)) / (2 * Complex.I) := by
    intro z
    unfold lap
    have hpt : ∀ u : ℝ, (fSin u : ℂ) * Complex.exp (z * (u : ℂ)) =
        ((h u : ℂ) * Complex.exp ((z + (s : ℂ) * Complex.I) * (u : ℂ)) -
         (h u : ℂ) * Complex.exp ((z - (s : ℂ) * Complex.I) * (u : ℂ))) / (2 * Complex.I) := by
      intro u
      dsimp only [fSin]
      rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin]
      have h1 : Complex.exp ((z + (s : ℂ) * Complex.I) * (u : ℂ)) =
          Complex.exp (z * (u : ℂ)) * Complex.exp (((s * u : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp ((z - (s : ℂ) * Complex.I) * (u : ℂ)) =
          Complex.exp (z * (u : ℂ)) * Complex.exp (-(((s * u : ℝ) : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hneg : -(((s * u : ℝ) : ℂ) * Complex.I) = -((s * u : ℝ) : ℂ) * Complex.I := by ring
      have hsin_eq : ∀ a b : ℂ, ((a - b) * Complex.I) / 2 = (b - a) / (2 * Complex.I) := by
        intro a b; field_simp [Complex.I_ne_zero]; linear_combination (a - b) * Complex.I_sq
      rw [h1, h2, hneg, hsin_eq]
      push_cast; ring
    simp_rw [hpt]
    rw [integral_div, integral_sub
      (integrable_compact_lap hcont_h hzero_h _)
      (integrable_compact_lap hcont_h hzero_h _)]
  let Q : ℝ := 4 * (1 + |s|) ^ 2 * M2 * Real.exp ((3 / 2 : ℝ) * u₀ + (3 / 2 : ℝ) / R) * R ^ 2
  have hQ_nn : 0 ≤ Q := by dsimp [Q]; positivity
  have hline_pm : ∀ (σ t : ℝ), |σ| = |s| →
      ‖lap h (line t + (σ : ℂ) * Complex.I)‖ ≤ Q / (1 + |t|) ^ 2 := by
    intro σ t hσ
    have hb := hlap_h_bd (line t + (σ : ℂ) * Complex.I) (hline_shift_ne σ t)
    have hre : (line t + (σ : ℂ) * Complex.I).re = 3 / 2 := by simp [line]
    rw [hre, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hb
    have hn := hline_shift_norm σ t
    rw [hσ] at hn
    have hpos : 0 < ‖line t + (σ : ℂ) * Complex.I‖ ^ 2 := by
      exact sq_pos_of_pos (norm_pos_iff.mpr (hline_shift_ne σ t))
    refine hb.trans ?_
    rw [div_le_div_iff₀ hpos (by positivity)]
    dsimp only [Q]
    have hmul := mul_le_mul_of_nonneg_left hn
      (by positivity : 0 ≤ M2 * Real.exp ((3 / 2 : ℝ) * u₀ + (3 / 2 : ℝ) / R) * R ^ 2)
    linarith
  have hLine_fCos : ∀ t : ℝ, ‖linefun fCos t‖ ≤ Q / (1 + |t|) ^ 2 := by
    intro t
    unfold linefun
    rw [hcos_lap, norm_div, Complex.norm_ofNat]
    have h1 := hline_pm s t rfl
    have h2 : ‖lap h (line t - (s : ℂ) * Complex.I)‖ ≤ Q / (1 + |t|) ^ 2 := by
      have heq : line t - (s : ℂ) * Complex.I = line t + ((-s : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq]
      exact hline_pm (-s) t (abs_neg s)
    have htri := norm_add_le (lap h (line t + (s : ℂ) * Complex.I))
      (lap h (line t - (s : ℂ) * Complex.I))
    linarith
  have hLine_fSin : ∀ t : ℝ, ‖linefun fSin t‖ ≤ Q / (1 + |t|) ^ 2 := by
    intro t
    unfold linefun
    rw [hsin_lap, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have h1 := hline_pm s t rfl
    have h2 : ‖lap h (line t - (s : ℂ) * Complex.I)‖ ≤ Q / (1 + |t|) ^ 2 := by
      have heq : line t - (s : ℂ) * Complex.I = line t + ((-s : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq]
      exact hline_pm (-s) t (abs_neg s)
    have htri := norm_sub_le (lap h (line t + (s : ℂ) * Complex.I))
      (lap h (line t - (s : ℂ) * Complex.I))
    linarith
  have hlinefun_int : ∀ (f : ℝ → ℝ), Continuous f → (∀ u, u₀ + 1 / R ≤ |u| → f u = 0) →
      (∀ t, ‖linefun f t‖ ≤ Q / (1 + |t|) ^ 2) → Integrable (linefun f) := by
    intro f hfc hfz hbd
    have hmeas : AEStronglyMeasurable (linefun f) volume := by
      have hc : Continuous (linefun f) := by
        refine continuous_of_dominated (bound := fun u : ℝ => ‖lineWeight f u‖) ?_ ?_ ?_ ?_
        · intro t
          exact (integrable_compact_lap hfc hfz (line t)).aestronglyMeasurable
        · intro t
          refine Filter.Eventually.of_forall fun u => ?_
          dsimp only [lineWeight]
          rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
          have hre1 : (line t * (u : ℂ)).re = (3 / 2 : ℝ) * u := by
            simp [line, Complex.mul_re]
          have hre2 : ((3 / 2 : ℂ) * (u : ℂ)).re = (3 / 2 : ℝ) * u := by
            simp [Complex.mul_re]
          rw [hre1, hre2]
        · exact (integrable_compact_lap hfc hfz (3 / 2 : ℂ)).norm
        · refine Filter.Eventually.of_forall fun u => ?_
          have hline_cont : Continuous line := by unfold line; fun_prop
          exact continuous_const.mul (Complex.continuous_exp.comp (hline_cont.mul continuous_const))
      exact hc.aestronglyMeasurable
    refine (shape_integrable.const_mul Q).mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
    refine (hbd t).trans ?_
    unfold shape
    rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity : 0 ≤ 1 + |t|)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by norm_num)) hQ_nn
  have hC_fCos : Continuous (lineWeight fCos) :=
    (Complex.continuous_ofReal.comp hcont_fCos).mul (by fun_prop)
  have hC_fSin : Continuous (lineWeight fSin) :=
    (Complex.continuous_ofReal.comp hcont_fSin).mul (by fun_prop)
  have hi_fCos : Integrable (lineWeight fCos) :=
    integrable_compact_lap hcont_fCos hzero_fCos (3 / 2 : ℂ)
  have hi_fSin : Integrable (lineWeight fSin) :=
    integrable_compact_lap hcont_fSin hzero_fSin (3 / 2 : ℂ)
  have hq_fCos : Integrable (linefun fCos) := hlinefun_int fCos hcont_fCos hzero_fCos hLine_fCos
  have hq_fSin : Integrable (linefun fSin) := hlinefun_int fSin hcont_fSin hzero_fSin hLine_fSin
  obtain ⟨hZc, hTc, hEqc⟩ := compare_L1 Z hC_fCos hi_fCos hq_fCos hfCos0 Q hQ_nn hLine_fCos
  obtain ⟨hZs, hTs, hEqs⟩ := compare_L1 Z hC_fSin hi_fSin hq_fSin hfSin0 Q hQ_nn hLine_fSin
  -- Combine fCos - I * fSin and multiply by exp (I * s * u₀)
  have hpole_comb : ∀ w : ℂ,
      Complex.exp (((s * u₀ : ℝ) : ℂ) * Complex.I) *
        (physicalPole fCos w - Complex.I * physicalPole fSin w) =
      Complex.exp ((w - 1 / 2) * (u₀ : ℂ)) *
        lap (convBump ψ) ((w - 1 / 2 - (s : ℂ) * Complex.I) / (R : ℂ)) := by
    intro w
    unfold physicalPole
    have hi1 : IntegrableOn (fun u : ℝ => (fCos u : ℂ) * Complex.exp ((w - 1 / 2) * (u : ℂ)))
        (Ioi 0) := (integrable_compact_lap hcont_fCos hzero_fCos (w - 1 / 2)).integrableOn
    have hi2 : IntegrableOn (fun u : ℝ => (fSin u : ℂ) * Complex.exp ((w - 1 / 2) * (u : ℂ)))
        (Ioi 0) := (integrable_compact_lap hcont_fSin hzero_fSin (w - 1 / 2)).integrableOn
    rw [← integral_const_mul Complex.I, ← integral_sub hi1 (hi2.const_mul Complex.I),
        ← integral_const_mul]
    have hpt : ∀ u : ℝ,
        Complex.exp (((s * u₀ : ℝ) : ℂ) * Complex.I) *
          ((fCos u : ℂ) * Complex.exp ((w - 1 / 2) * (u : ℂ)) -
           Complex.I * ((fSin u : ℂ) * Complex.exp ((w - 1 / 2) * (u : ℂ)))) =
        Complex.exp (((s * u₀ : ℝ) : ℂ) * Complex.I) *
          ((h u : ℂ) * Complex.exp ((w - 1 / 2 - (s : ℂ) * Complex.I) * (u : ℂ))) := by
      intro u
      congr 1
      dsimp only [fCos, fSin]
      have hexp : Complex.exp ((w - 1 / 2 - (s : ℂ) * Complex.I) * (u : ℂ)) =
          Complex.exp ((w - 1 / 2) * (u : ℂ)) *
            ((Real.cos (s * u) : ℂ) - Complex.I * (Real.sin (s * u) : ℂ)) := by
        have h1 : (w - 1 / 2 - (s : ℂ) * Complex.I) * (u : ℂ) =
            (w - 1 / 2) * (u : ℂ) + ((-(s * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hexp]; push_cast; ring
    simp_rw [hpt]
    rw [integral_const_mul]
    have hIoi_eq : (∫ u in Ioi (0 : ℝ),
        (h u : ℂ) * Complex.exp ((w - 1 / 2 - (s : ℂ) * Complex.I) * (u : ℂ))) =
        lap h (w - 1 / 2 - (s : ℂ) * Complex.I) := by
      unfold lap
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
      have hle : u ≤ 0 := by simpa [Set.mem_Ioi] using hu
      rw [show h u = 0 from scaledBump_zero_of_nonpos hψ0 hR hu₀ hle,
          Complex.ofReal_zero, zero_mul]
    rw [hIoi_eq, scaledBump_lap hR, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hzero_comb : ∀ k : ℕ,
      Complex.exp (((s * u₀ : ℝ) : ℂ) * Complex.I) *
        (physicalPole fCos (Z.zero k) - Complex.I * physicalPole fSin (Z.zero k)) =
      (fourierWeight ψ (((Z.zero k).im - s) / R) : ℂ) *
        Complex.exp (((Z.zero k).im * u₀ : ℝ) * Complex.I) := by
    intro k
    rw [hpole_comb]
    have hre : (Z.zero k).re = 1 / 2 := root_re hRH (Z.mem_strip k)
    have hzw : Z.zero k - 1 / 2 = ((Z.zero k).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    rw [hzw]
    have harg : (((Z.zero k).im : ℂ) * Complex.I - (s : ℂ) * Complex.I) / (R : ℂ) =
        ((((Z.zero k).im - s) / R : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hexp : (((Z.zero k).im : ℂ) * Complex.I) * (u₀ : ℂ) =
        (((Z.zero k).im * u₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, hexp, convBump_lap_imag hψ_smooth hψ1 hψ0, mul_comm]
  have hprime_comb : ∀ n : ℕ,
      Complex.exp (((s * u₀ : ℝ) : ℂ) * Complex.I) *
        (primeTerm fCos n - Complex.I * primeTerm fSin n) =
      if n = 0 then (0 : ℂ)
      else ((Λ n * scaledBump ψ R u₀ (Real.log n) / Real.sqrt n : ℝ) : ℂ) *
        Complex.exp (((s * (u₀ - Real.log n) : ℝ) : ℂ) * Complex.I) := by
    intro n
    by_cases hn : n = 0
    · simp [primeTerm, hn]
    · simp only [primeTerm, ite_eq_right hn]
      dsimp only [fCos, fSin]
      have hexp : Complex.exp (((s * (u₀ - Real.log n) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((s * u₀ : ℝ) : ℂ) * Complex.I) *
            ((Real.cos (s * Real.log n) : ℂ) - Complex.I * (Real.sin (s * Real.log n) : ℂ)) := by
        have h1 : ((s * (u₀ - Real.log n) : ℝ) : ℂ) * Complex.I =
            ((s * u₀ : ℝ) : ℂ) * Complex.I + ((-(s * Real.log n) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.exp_add]
        congr 1
        rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hexp]; push_cast; ring
  have hPc : Summable (primeTerm fCos) := (primeSide hC_fCos hi_fCos hq_fCos).summable
  have hPs : Summable (primeTerm fSin) := (primeSide hC_fSin hi_fSin hq_fSin).summable
  have hZ_sum : Summable (fun k =>
      (fourierWeight ψ (((Z.zero k).im - s) / R) : ℂ) *
        Complex.exp (((Z.zero k).im * u₀ : ℝ) * Complex.I)) := by
    have h1 := (hZc.sub (hZs.mul_left Complex.I)).mul_left (Complex.exp (((s * u₀ : ℝ) : ℂ) * Complex.I))
    exact h1.congr hzero_comb
  have hT_sum : Summable (fun r =>
      Complex.exp ((trivialZetaZero r - 1 / 2) * (u₀ : ℂ)) *
        lap (convBump ψ) (((trivialZetaZero r - 1 / 2) - (s : ℂ) * Complex.I) / (R : ℂ))) := by
    have h1 := (hTc.sub (hTs.mul_left Complex.I)).mul_left (Complex.exp (((s * u₀ : ℝ) : ℂ) * Complex.I))
    exact h1.congr fun r => hpole_comb (trivialZetaZero r)
  refine ⟨hZ_sum, hT_sum, ?_⟩
  have hcomb_eq :
      Complex.exp (((s * u₀ : ℝ) : ℂ) * Complex.I) *
        ((∑' n, primeTerm fCos n) - Complex.I * (∑' n, primeTerm fSin n)) =
      Complex.exp (((s * u₀ : ℝ) : ℂ) * Complex.I) *
        (physicalPole fCos 1 - Complex.I * physicalPole fSin 1) -
      Complex.exp (((s * u₀ : ℝ) : ℂ) * Complex.I) *
        ((∑' k, physicalPole fCos (Z.zero k)) - Complex.I * (∑' k, physicalPole fSin (Z.zero k))) -
      Complex.exp (((s * u₀ : ℝ) : ℂ) * Complex.I) *
        ((∑' r, physicalPole fCos (trivialZetaZero r)) -
          Complex.I * (∑' r, physicalPole fSin (trivialZetaZero r))) := by
    rw [hEqc, hEqs]; ring
  rw [← tsum_mul_left, ← hPc.tsum_sub (hPs.mul_left Complex.I), ← tsum_mul_left] at hcomb_eq
  rw [← tsum_mul_left, ← hZc.tsum_sub (hZs.mul_left Complex.I), ← tsum_mul_left] at hcomb_eq
  rw [← tsum_mul_left, ← hTc.tsum_sub (hTs.mul_left Complex.I), ← tsum_mul_left] at hcomb_eq
  simp_rw [hprime_comb, hzero_comb, hpole_comb] at hcomb_eq
  have h1_sub : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1_sub] at hcomb_eq
  linear_combination hcomb_eq

/-! ### Part 3: Diagonal zero sum bound -/

private lemma diag_zero_sum_bound {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ_bd : ∀ x : ℝ, 0 ≤ x → 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0)
    (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ T R s : ℝ, 3 ≤ T → 1 ≤ R → R ≤ T → 0 ≤ s → s ≤ 3 * T →
      Summable (fun k : ℕ => fourierWeight ψ (((Z.zero k).im - s) / R)) ∧
      (∑' k : ℕ, fourierWeight ψ (((Z.zero k).im - s) / R)) ≤ Cd * R * Real.log T := by
  obtain ⟨Cb, hCb, hblk⟩ := unitBlock_card_le Z hRH
  obtain ⟨hW_nn, _, ⟨Cw, hCw, hW_dec⟩⟩ := fourierWeight_properties hψ_smooth hψ_bd hψ1 hψ0
  refine ⟨1300 * Cb * Cw, by positivity, fun T R s hT hR1 hRT hs0 hs3T => ?_⟩
  have hRpos : 0 < R := by linarith
  have hlogT_ge : 1 ≤ Real.log T := by
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 3) hT]
  have hfin : ∀ F : Finset ℕ,
      ∑ k ∈ F, fourierWeight ψ (((Z.zero k).im - s) / R) ≤ 1300 * Cb * Cw * R * Real.log T := by
    intro F
    let b : ℕ → ℤ := fun k => ⌊(Z.zero k).im⌋
    let S : Finset ℤ := F.image b
    let m0 : ℤ := ⌊s⌋
    let qkey : ℤ → ℕ := fun m => ⌊|((m - m0 : ℤ) : ℝ)| / R⌋₊
    let Qmax : ℕ := S.sup qkey + 1
    have hstep1 : ∑ k ∈ F, fourierWeight ψ (((Z.zero k).im - s) / R) ≤
        ∑ m ∈ S, ((unitBlock Z m).card : ℝ) * (16 * Cw / (1 + (qkey m : ℝ)) ^ 4) := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem b hk)]
      refine Finset.sum_le_sum fun m _ => ?_
      have hsub : F.filter (fun k => b k = m) ⊆ unitBlock Z m := by
        intro k hk
        have hbm : ⌊(Z.zero k).im⌋ = m := (Finset.mem_filter.mp hk).2
        rw [mem_unitBlock_iff]
        exact ⟨hbm ▸ Int.floor_le _, hbm ▸ Int.lt_floor_add_one _⟩
      have hpt : ∀ k ∈ F.filter (fun k => b k = m),
          fourierWeight ψ (((Z.zero k).im - s) / R) ≤ 16 * Cw / (1 + (qkey m : ℝ)) ^ 4 := by
        intro k hk
        have hbm : ⌊(Z.zero k).im⌋ = m := (Finset.mem_filter.mp hk).2
        have hy1 : (m : ℝ) ≤ (Z.zero k).im := hbm ▸ Int.floor_le _
        have hy2 : (Z.zero k).im < (m : ℝ) + 1 := hbm ▸ Int.lt_floor_add_one _
        have hs1 : (m0 : ℝ) ≤ s := Int.floor_le s
        have hs2 : s < (m0 : ℝ) + 1 := Int.lt_floor_add_one s
        have hgap : |((m - m0 : ℤ) : ℝ)| - 1 ≤ |(Z.zero k).im - s| := by
          have hd : ((m - m0 : ℤ) : ℝ) = (m : ℝ) - (m0 : ℝ) := by push_cast; ring
          rw [hd]
          rcases le_total (m : ℝ) (m0 : ℝ) with hle | hle
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [neg_le_abs ((Z.zero k).im - s)]
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [le_abs_self ((Z.zero k).im - s)]
        have hq_le : (qkey m : ℝ) ≤ |((m - m0 : ℤ) : ℝ)| / R :=
          Nat.floor_le (by positivity)
        have hden : (1 + (qkey m : ℝ)) / 2 ≤ 1 + |((Z.zero k).im - s) / R| := by
          rw [abs_div, abs_of_pos hRpos]
          have h1 : (|((m - m0 : ℤ) : ℝ)| - 1) / R ≤ |(Z.zero k).im - s| / R :=
            div_le_div_of_nonneg_right hgap hRpos.le
          have h2 : 1 / R ≤ 1 := by rw [div_le_one hRpos]; exact hR1
          linarith [show (|((m - m0 : ℤ) : ℝ)| - 1) / R = |((m - m0 : ℤ) : ℝ)| / R - 1 / R by ring, show (0 : ℝ) ≤ |(Z.zero k).im - s| / R by positivity]
        refine (hW_dec _).trans ?_
        have hpow : ((1 + (qkey m : ℝ)) / 2) ^ 4 ≤ (1 + |((Z.zero k).im - s) / R|) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hden 4
        calc
          Cw / (1 + |((Z.zero k).im - s) / R|) ^ 4
            ≤ Cw / ((1 + (qkey m : ℝ)) / 2) ^ 4 :=
              div_le_div_of_nonneg_left hCw.le (by positivity) hpow
          _ = 16 * Cw / (1 + (qkey m : ℝ)) ^ 4 := by rw [div_pow, div_div_eq_mul_div]; ring
      calc
        ∑ k ∈ F.filter (fun k => b k = m), fourierWeight ψ (((Z.zero k).im - s) / R)
          ≤ ∑ _k ∈ F.filter (fun k => b k = m), (16 * Cw / (1 + (qkey m : ℝ)) ^ 4) :=
            Finset.sum_le_sum hpt
        _ = ((F.filter (fun k => b k = m)).card : ℝ) * (16 * Cw / (1 + (qkey m : ℝ)) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((unitBlock Z m).card : ℝ) * (16 * Cw / (1 + (qkey m : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    have hstep2 : ∑ m ∈ S, ((unitBlock Z m).card : ℝ) * (16 * Cw / (1 + (qkey m : ℝ)) ^ 4) ≤
        ∑ q ∈ Finset.range Qmax,
          (640 * Cb * Cw * R * Real.log T) * ((1 : ℝ) / (1 + (q : ℝ)) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun m hm =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := qkey) hm)))]
      refine Finset.sum_le_sum fun q _ => ?_
      let Sq := S.filter (fun m => qkey m = q)
      have hSq_card : (Sq.card : ℝ) ≤ 8 * R := by
        let A : ℤ := ⌈((q : ℝ) + 1) * R⌉
        have hsub : Sq ⊆ Finset.Icc (m0 - A) (m0 + A) := by
          intro m hm
          have hqm : qkey m = q := (Finset.mem_filter.mp hm).2
          have hlt : |((m - m0 : ℤ) : ℝ)| / R < (q : ℝ) + 1 := by
            rw [← hqm]; exact Nat.lt_floor_add_one _
          have habs : |((m - m0 : ℤ) : ℝ)| < ((q : ℝ) + 1) * R := (div_lt_iff₀ hRpos).mp hlt
          have hA : ((q : ℝ) + 1) * R ≤ (A : ℝ) := Int.le_ceil _
          have hle : |((m - m0 : ℤ) : ℝ)| ≤ (A : ℝ) := le_of_lt (lt_of_lt_of_le habs hA)
          have h1 : -(A : ℝ) ≤ (m : ℝ) - (m0 : ℝ) := by
            have := (abs_le.mp hle).1; push_cast at this; linarith
          have h2 : (m : ℝ) - (m0 : ℝ) ≤ (A : ℝ) := by
            have := (abs_le.mp hle).2; push_cast at this; linarith
          exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (by linarith : (m0 : ℝ) - (A : ℝ) ≤ (m : ℝ)),
            by exact_mod_cast (by linarith : (m : ℝ) ≤ (m0 : ℝ) + (A : ℝ))⟩
        -- Even tighter: Sq is contained in two intervals of length ≤ R + 1
        let L1 : ℤ := ⌊(q : ℝ) * R⌋
        let U1 : ℤ := ⌈((q : ℝ) + 1) * R⌉
        have hsub2 : Sq ⊆ Finset.Icc (m0 + L1) (m0 + U1) ∪ Finset.Icc (m0 - U1) (m0 - L1) := by
          intro m hm
          have hqm : qkey m = q := (Finset.mem_filter.mp hm).2
          have hge : (q : ℝ) * R ≤ |((m - m0 : ℤ) : ℝ)| :=
            (le_div_iff₀ hRpos).mp (hqm ▸ Nat.floor_le (by positivity))
          have hlt : |((m - m0 : ℤ) : ℝ)| < ((q : ℝ) + 1) * R :=
            (div_lt_iff₀ hRpos).mp (hqm ▸ Nat.lt_floor_add_one _)
          have hL1 : (L1 : ℝ) ≤ (q : ℝ) * R := Int.floor_le _
          have hU1 : ((q : ℝ) + 1) * R ≤ (U1 : ℝ) := Int.le_ceil _
          rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
          rcases le_total m0 m with hle | hle
          · left
            have habs : |((m - m0 : ℤ) : ℝ)| = (m : ℝ) - (m0 : ℝ) := by
              push_cast; exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))
            rw [habs] at hge hlt
            exact ⟨by exact_mod_cast (by linarith : (m0 : ℝ) + (L1 : ℝ) ≤ (m : ℝ)),
              by exact_mod_cast (by linarith : (m : ℝ) ≤ (m0 : ℝ) + (U1 : ℝ))⟩
          · right
            have habs : |((m - m0 : ℤ) : ℝ)| = (m0 : ℝ) - (m : ℝ) := by
              push_cast; rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle))]; ring
            rw [habs] at hge hlt
            exact ⟨by exact_mod_cast (by linarith : (m0 : ℝ) - (U1 : ℝ) ≤ (m : ℝ)),
              by exact_mod_cast (by linarith : (m : ℝ) ≤ (m0 : ℝ) - (L1 : ℝ))⟩
        have hcard_le := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
        have hI1 : ((Finset.Icc (m0 + L1) (m0 + U1)).card : ℝ) ≤ R + 3 := by
          rw [Int.card_Icc]
          have hnn : 0 ≤ m0 + U1 + 1 - (m0 + L1) := by
            have hL1 : (L1 : ℝ) ≤ (q : ℝ) * R := Int.floor_le _
            have hU1 : ((q : ℝ) + 1) * R ≤ (U1 : ℝ) := Int.le_ceil _
            exact_mod_cast (by linarith : (0 : ℝ) ≤ (m0 : ℝ) + (U1 : ℝ) + 1 - ((m0 : ℝ) + (L1 : ℝ)))
          have hcast : ((m0 + U1 + 1 - (m0 + L1)).toNat : ℝ) = ((m0 + U1 + 1 - (m0 + L1) : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          rw [hcast]
          have hL1 : (q : ℝ) * R - 1 < (L1 : ℝ) := by linarith [Int.lt_floor_add_one ((q : ℝ) * R)]
          have hU1 : (U1 : ℝ) < ((q : ℝ) + 1) * R + 1 := Int.ceil_lt_add_one _
          push_cast; linarith
        have hI2 : ((Finset.Icc (m0 - U1) (m0 - L1)).card : ℝ) ≤ R + 3 := by
          rw [Int.card_Icc]
          have hnn : 0 ≤ m0 - L1 + 1 - (m0 - U1) := by
            have hL1 : (L1 : ℝ) ≤ (q : ℝ) * R := Int.floor_le _
            have hU1 : ((q : ℝ) + 1) * R ≤ (U1 : ℝ) := Int.le_ceil _
            exact_mod_cast (by linarith : (0 : ℝ) ≤ (m0 : ℝ) - (L1 : ℝ) + 1 - ((m0 : ℝ) - (U1 : ℝ)))
          have hcast : ((m0 - L1 + 1 - (m0 - U1)).toNat : ℝ) = ((m0 - L1 + 1 - (m0 - U1) : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          rw [hcast]
          have hL1 : (q : ℝ) * R - 1 < (L1 : ℝ) := by linarith [Int.lt_floor_add_one ((q : ℝ) * R)]
          have hU1 : (U1 : ℝ) < ((q : ℝ) + 1) * R + 1 := Int.ceil_lt_add_one _
          push_cast; linarith
        have hc_real : (Sq.card : ℝ) ≤ ((Finset.Icc (m0 + L1) (m0 + U1)).card : ℝ) +
            ((Finset.Icc (m0 - U1) (m0 - L1)).card : ℝ) := by exact_mod_cast hcard_le
        linarith
      have hterm_q : ∀ m ∈ Sq,
          ((unitBlock Z m).card : ℝ) * (16 * Cw / (1 + (qkey m : ℝ)) ^ 4) ≤
            (80 * Cb * Cw * Real.log T) * ((1 : ℝ) / (1 + (q : ℝ)) ^ 2) := by
        intro m hm
        have hqm : qkey m = q := (Finset.mem_filter.mp hm).2
        rw [hqm]
        have hlt : |((m - m0 : ℤ) : ℝ)| < ((q : ℝ) + 1) * R :=
          (div_lt_iff₀ hRpos).mp (hqm ▸ Nat.lt_floor_add_one _)
        have hm0_le : |(m0 : ℝ)| ≤ 3 * T + 1 := by
          have hs1 : (m0 : ℝ) ≤ s := Int.floor_le s
          have hs2 : s < (m0 : ℝ) + 1 := Int.lt_floor_add_one s
          rw [abs_le]; constructor <;> linarith
        have hm_abs : |(m : ℝ)| + 2 ≤ T ^ 3 * (1 + (q : ℝ)) ^ 2 := by
          have h1 : |(m : ℝ)| ≤ |(m0 : ℝ)| + |((m - m0 : ℤ) : ℝ)| := by
            have := abs_add_le (m0 : ℝ) ((m - m0 : ℤ) : ℝ)
            simpa [Int.cast_sub] using this
          have hq1 : 1 ≤ (1 + (q : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
          have hq2 : (q : ℝ) + 1 ≤ (1 + (q : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
          have hT3 : 4 * T + 3 ≤ T ^ 3 := by
            nlinarith [sq_nonneg T, show (9 : ℝ) ≤ T ^ 2 by nlinarith, show T ^ 3 = T * T ^ 2 by ring]
          nlinarith
        have hlogm : Real.log (|(m : ℝ)| + 2) ≤ 5 * Real.log T * (1 + (q : ℝ)) ^ 2 := by
          have hl := Real.log_le_log (by positivity) hm_abs
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
          have hlq : Real.log (1 + (q : ℝ)) ≤ 1 + (q : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (q : ℝ))]
          have hq1 : 1 ≤ (1 + (q : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
          have hq2 : 1 + (q : ℝ) ≤ (1 + (q : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
          push_cast at hl
          nlinarith
        have hcard := (hblk m).trans (mul_le_mul_of_nonneg_left hlogm hCb.le)
        have hpow4 : (1 + (q : ℝ)) ^ 4 = (1 + (q : ℝ)) ^ 2 * (1 + (q : ℝ)) ^ 2 := by ring
        calc
          ((unitBlock Z m).card : ℝ) * (16 * Cw / (1 + (q : ℝ)) ^ 4)
            ≤ (Cb * (5 * Real.log T * (1 + (q : ℝ)) ^ 2)) * (16 * Cw / (1 + (q : ℝ)) ^ 4) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (80 * Cb * Cw * Real.log T) * ((1 : ℝ) / (1 + (q : ℝ)) ^ 2) := by
              rw [hpow4]
              have hne : (1 + (q : ℝ)) ^ 2 ≠ 0 := by positivity
              field_simp [hne]; ring
      calc
        ∑ m ∈ Sq, ((unitBlock Z m).card : ℝ) * (16 * Cw / (1 + (qkey m : ℝ)) ^ 4)
          ≤ ∑ _m ∈ Sq, (80 * Cb * Cw * Real.log T) * ((1 : ℝ) / (1 + (q : ℝ)) ^ 2) :=
            Finset.sum_le_sum hterm_q
        _ = (Sq.card : ℝ) * ((80 * Cb * Cw * Real.log T) * ((1 : ℝ) / (1 + (q : ℝ)) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (8 * R) * ((80 * Cb * Cw * Real.log T) * ((1 : ℝ) / (1 + (q : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_right hSq_card (by positivity)
        _ = (640 * Cb * Cw * R * Real.log T) * ((1 : ℝ) / (1 + (q : ℝ)) ^ 2) := by ring
    calc
      ∑ k ∈ F, fourierWeight ψ (((Z.zero k).im - s) / R)
        ≤ ∑ q ∈ Finset.range Qmax,
            (640 * Cb * Cw * R * Real.log T) * ((1 : ℝ) / (1 + (q : ℝ)) ^ 2) :=
          hstep1.trans hstep2
      _ = (640 * Cb * Cw * R * Real.log T) *
            ∑ q ∈ Finset.range Qmax, (1 : ℝ) / (1 + 0 + (q : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ (640 * Cb * Cw * R * Real.log T) * (2 / (1 + 0)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_shift_le 0 le_rfl Qmax) (by positivity)
      _ ≤ 1300 * Cb * Cw * R * Real.log T := by
          norm_num; nlinarith [show 0 ≤ Cb * Cw * R * Real.log T by positivity]
  exact ⟨summable_of_sum_le (fun _ => hW_nn _) hfin,
    Real.tsum_le_of_sum_le (fun _ => hW_nn _) hfin⟩

/-! ### Part 4: Elementary Chebyshev bound `∑_{k ≤ D} Λ(k) / k ≤ C * (log D + 1)` -/

private lemma sum_vonMangoldt_div_le (D : ℕ) :
    (∑ k ∈ Finset.Icc 1 D, Λ k / (k : ℝ)) ≤ 24 * (Real.log ((D : ℝ) + 1) + 1) := by
  let K : ℕ := Nat.log 2 D + 1
  have hmaps : ∀ k ∈ Finset.Icc 1 D, Nat.log 2 k ∈ Finset.range K := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.mem_Icc.mp hk).2))
  have hpsi : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N, Λ n) ≤ 6 * (N : ℝ) := by
    intro N
    have h1 := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (Nat.cast_nonneg N)
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at h1
    have hsub : Finset.Icc 1 N ⊆ Finset.Icc 0 N := fun n hn =>
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hn).2⟩
    have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans h1
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      push_cast; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hblk_le : ∀ r ∈ Finset.range K,
      ∑ k ∈ (Finset.Icc 1 D).filter (fun k => Nat.log 2 k = r), Λ k / (k : ℝ) ≤ 12 := by
    intro r _
    let B := (Finset.Icc 1 D).filter (fun k => Nat.log 2 k = r)
    have hsub : B ⊆ Finset.Icc 1 (2 ^ (r + 1)) := by
      intro k hk
      obtain ⟨hkI, hkr⟩ := Finset.mem_filter.mp hk
      have hlt : k < 2 ^ (r + 1) := hkr ▸ Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hkI).1, hlt.le⟩
    calc
      ∑ k ∈ B, Λ k / (k : ℝ)
        ≤ ∑ k ∈ B, Λ k / (2 : ℝ) ^ r := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hkI, hkr⟩ := Finset.mem_filter.mp hk
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hkI).1; omega
          have hlo : (2 : ℝ) ^ r ≤ (k : ℝ) := by
            rw [← hkr]; exact_mod_cast Nat.pow_log_le_self 2 hk0
          exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) hlo
      _ = (∑ k ∈ B, Λ k) / (2 : ℝ) ^ r := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ k ∈ Finset.Icc 1 (2 ^ (r + 1)), Λ k) / (2 : ℝ) ^ r :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) (by positivity)
      _ ≤ (6 * ((2 ^ (r + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ r :=
          div_le_div_of_nonneg_right (hpsi (2 ^ (r + 1))) (by positivity)
      _ = 12 := by
          push_cast; rw [pow_succ]; have hne : (2 : ℝ) ^ r ≠ 0 := by positivity
          field_simp [hne]; ring
  have hK_le : (K : ℝ) ≤ 2 * (Real.log ((D : ℝ) + 1) + 1) := by
    dsimp only [K]
    push_cast
    by_cases hD0 : D = 0
    · subst hD0; simp
    · have hpow : (2 : ℝ) ^ (Nat.log 2 D) ≤ (D : ℝ) + 1 := by
        have h1 : (2 : ℝ) ^ (Nat.log 2 D) ≤ (D : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 hD0
        linarith
      have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 D)) hpow
      rw [Real.log_pow] at hl
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 D)]
  calc
    ∑ k ∈ Finset.Icc 1 D, Λ k / (k : ℝ)
      = ∑ r ∈ Finset.range K, ∑ k ∈ (Finset.Icc 1 D).filter (fun k => Nat.log 2 k = r), Λ k / (k : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _r ∈ Finset.range K, (12 : ℝ) := Finset.sum_le_sum hblk_le
    _ = (K : ℝ) * 12 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 24 * (Real.log ((D : ℝ) + 1) + 1) := by nlinarith [hK_le]

/-! ### Part 5: Main zero-loss mean-value theorem over zeta zeros -/

private lemma normSq_dirichlet_expand (D : ℕ) (a : ℕ → ℝ) (y : ℝ) :
    let e := fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))
    Complex.normSq (∑ n ∈ Finset.Icc 1 D, (a n : ℂ) * e (-y * Real.log n)) =
      (∑ n ∈ Finset.Icc 1 D, (a n) ^ 2) +
      2 * ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
        a m * a n * Real.cos (y * ExplicitKernel.shift n m) := by
  intro e
  have h1 : Complex.normSq (∑ n ∈ Finset.Icc 1 D, (a n : ℂ) * e (-y * Real.log n)) =
      ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ Finset.Icc 1 D,
        a m * a n * Real.cos (y * (Real.log (n : ℝ) - Real.log (m : ℝ))) := by
    rw [← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    dsimp only [e]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj_e : Complex.exp (starRingEnd ℂ (Complex.I * ((-y * Real.log n : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((y * Real.log n : ℝ) : ℂ)) := by
      congr 1; rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    rw [hconj_e, mul_mul_mul_comm, ← Complex.exp_add, ← Complex.ofReal_mul]
    have hexp : Complex.I * ((-y * Real.log m : ℝ) : ℂ) +
        Complex.I * ((y * Real.log n : ℝ) : ℂ) =
        ((y * (Real.log (n : ℝ) - Real.log (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [h1]
  have hsplit : ∀ m ∈ Finset.Icc 1 D,
      (∑ n ∈ Finset.Icc 1 D, a m * a n * Real.cos (y * (Real.log (n : ℝ) - Real.log (m : ℝ)))) =
      (a m) ^ 2 +
      (∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
        a m * a n * Real.cos (y * (Real.log (n : ℝ) - Real.log (m : ℝ)))) +
      (∑ n ∈ (Finset.Icc 1 D).filter (fun n => n < m),
        a m * a n * Real.cos (y * (Real.log (n : ℝ) - Real.log (m : ℝ)))) := by
    intro m hm
    rw [← Finset.add_sum_erase _ _ hm]
    have hdiag : a m * a m * Real.cos (y * (Real.log (m : ℝ) - Real.log (m : ℝ))) = (a m) ^ 2 := by
      simp [sq]
    rw [hdiag]
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 D).erase m) (fun n => m < n)]
    have hgt : ((Finset.Icc 1 D).erase m).filter (fun n => m < n) =
        (Finset.Icc 1 D).filter (fun n => m < n) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]; omega
    have hlt : ((Finset.Icc 1 D).erase m).filter (fun n => ¬ m < n) =
        (Finset.Icc 1 D).filter (fun n => n < m) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]; omega
    rw [hgt, hlt]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsym : (∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => n < m),
      a m * a n * Real.cos (y * (Real.log (n : ℝ) - Real.log (m : ℝ)))) =
      ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
        a m * a n * Real.cos (y * (Real.log (n : ℝ) - Real.log (m : ℝ))) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    split_ifs
    · have hcos : Real.cos (y * (Real.log (m : ℝ) - Real.log (n : ℝ))) =
          Real.cos (y * (Real.log (n : ℝ) - Real.log (m : ℝ))) := by
        rw [← Real.cos_neg]; congr 1; ring
      rw [hcos, mul_comm (a n) (a m)]
    · rfl
  rw [hsym]
  have hshift_eq : ∀ m ∈ Finset.Icc 1 D, ∀ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
      Real.log (n : ℝ) - Real.log (m : ℝ) = ExplicitKernel.shift n m := by
    intro m hm n hn
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    unfold ExplicitKernel.shift
    rw [Real.log_div hnpos.ne' hmpos.ne']
  have hrew : (∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
      a m * a n * Real.cos (y * (Real.log (n : ℝ) - Real.log (m : ℝ)))) =
      ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
        a m * a n * Real.cos (y * ExplicitKernel.shift n m) :=
    Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => by
      rw [hshift_eq m hm n hn]
  rw [hrew]; ring

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
/-- Zero-loss mean-value theorem for Dirichlet polynomials of length `D = ⌊T^0.965⌋₊` over
zeta zeros in `(T, 2T]` under RH. -/
theorem zero_mean_value_bound
    (hRH : RiemannHypothesis)
    {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ_bd : ∀ x : ℝ, 0 ≤ x → 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ T₀ : ℝ, 3 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      let L := Real.log T
      let Z := T * L / (2 * Real.pi)
      let rho := fun y : ℝ => (1 / 2 : ℂ) + (y : ℂ) * Complex.I
      let mult := fun y : ℝ => analyticOrderNatAt riemannZeta (rho y)
      let complete := fun (T H : ℝ) (G : Finset ℝ) =>
        (∀ y : ℝ, y ∈ G ↔ T < y ∧ y ≤ T + H ∧ riemannZeta (rho y) = 0) ∧
        ∀ y ∈ G, 0 < mult y
      let e := fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))
      let D := ⌊T ^ (0.965 : ℝ)⌋₊
      ∃ G : Finset ℝ, complete T T G ∧
        ∀ a : ℕ → ℝ,
          (∑ y ∈ G, (mult y : ℝ) * Complex.normSq
            (∑ n ∈ Finset.Icc 1 D, (a n : ℂ) * e (-y * Real.log n))) ≤
          C₂ * Z * ∑ n ∈ Finset.Icc 1 D, (a n) ^ 2 := by
  obtain ⟨Zenum, _⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨hW_nn, ⟨r₀, hr₀_pos, hr₀_le1, hW_lo⟩, _⟩ :=
    fourierWeight_properties hψ_smooth hψ_bd hψ1 hψ0
  obtain ⟨Cd, hCd, hDiag⟩ := diag_zero_sum_bound hψ_smooth hψ_bd hψ1 hψ0 Zenum hRH
  obtain ⟨M80, hM80, hIBP80⟩ := convBump_lap_ibp_bound hψ_smooth hψ1 hψ0 80
  obtain ⟨M140, hM140, hIBP140⟩ := convBump_lap_ibp_bound hψ_smooth hψ1 hψ0 140
  have hg0_le : convBump ψ 0 ≤ 2 := convBump_zero_le hψ_smooth hψ_bd hψ1 hψ0
  have hg0_nn : 0 ≤ convBump ψ 0 := convBump_nonneg hψ_bd 0
  let C_tot : ℝ := 20 * Real.pi * (3 / r₀) * (Cd + 200 + M80 * 2 ^ 80 * Real.exp 1 + 2 * M140 * 2 ^ 140)
  let T₀ : ℝ := max 3 ((4 / r₀) ^ (40 : ℕ))
  refine ⟨C_tot, by dsimp [C_tot]; positivity, T₀, le_max_left _ _, fun T hT => ?_⟩
  have hT3 : 3 ≤ T := (le_max_left _ _).trans hT
  have hT_big : (4 / r₀) ^ (40 : ℕ) ≤ T := (le_max_right _ _).trans hT
  have hTpos : 0 < T := by linarith
  have hL_ge : 1 ≤ Real.log T := by
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 3) hT3]
  set L : ℝ := Real.log T
  set Zval : ℝ := T * L / (2 * Real.pi)
  set D : ℕ := ⌊T ^ (0.965 : ℝ)⌋₊
  set R : ℝ := 2 * T ^ (0.97 : ℝ)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hT003 : 4 / r₀ ≤ T ^ (0.03 : ℝ) := by
    have h1 : (4 / r₀) ^ (1.2 : ℝ) ≤ T ^ (0.03 : ℝ) := by
      have hpow := Real.rpow_le_rpow (by positivity) hT_big (by norm_num : (0 : ℝ) ≤ 0.03)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
      convert hpow using 2; norm_num
    have h2 : (4 / r₀) ≤ (4 / r₀) ^ (1.2 : ℝ) := by
      have hge1 : (1 : ℝ) ≤ 4 / r₀ := by rw [one_le_div hr₀_pos]; linarith
      simpa using Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (1 : ℝ) ≤ 1.2)
    exact h2.trans h1
  have hR_le_half : R ≤ (r₀ / 2) * T := by
    have hsplit : T = T ^ (0.97 : ℝ) * T ^ (0.03 : ℝ) := by
      rw [← Real.rpow_add hTpos]; norm_num
    rw [hsplit]
    dsimp only [R]
    have hmul := mul_le_mul_of_nonneg_left hT003 (by positivity : 0 ≤ (r₀ / 2) * T ^ (0.97 : ℝ))
    have hsimpl : (r₀ / 2) * T ^ (0.97 : ℝ) * (4 / r₀) = 2 * T ^ (0.97 : ℝ) := by
      field_simp [hr₀_pos.ne']; ring
    linarith
  have hR_le_T : R ≤ T := by nlinarith
  have hR_ge1 : 1 ≤ R := by
    dsimp only [R]
    have : (1 : ℝ) ≤ T ^ (0.97 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hD_le : (D : ℝ) ≤ T ^ (0.965 : ℝ) := Nat.floor_le (by positivity)
  have hD_sep : 1 / R < 1 / ((D : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hR_pos (by positivity), one_mul, one_mul]
    have h1 : (1 : ℝ) ≤ T ^ (0.965 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : T ^ (0.965 : ℝ) < T ^ (0.97 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < T) (by norm_num)
    dsimp only [R]; linarith
  -- Construct G = positiveOrdinates hRH (2*T) filtered by T < y
  let G : Finset ℝ := (ExplicitKernel.positiveOrdinates hRH (2 * T)).filter (fun y => T < y)
  have hG_complete : (∀ y : ℝ, y ∈ G ↔ T < y ∧ y ≤ T + T ∧
      riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) = 0) ∧
      ∀ y ∈ G, 0 < analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) := by
    have hmem : ∀ y : ℝ, y ∈ G ↔ T < y ∧ y ≤ 2 * T ∧ 0 < ExplicitKernel.ord y := by
      intro y
      simp only [G, Finset.mem_filter, ExplicitKernel.positiveOrdinates_spec, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, h2⟩, ho⟩, h1⟩; exact ⟨h1, h2, ho⟩
      · rintro ⟨h1, h2, ho⟩; exact ⟨⟨⟨by linarith, h2⟩, ho⟩, h1⟩
    constructor
    · intro y
      rw [hmem y]
      have hord : 0 < ExplicitKernel.ord y ↔
          riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) = 0 := by
        rw [ExplicitKernel.ord_pos_iff, mem_criticalStripZeros, ExplicitKernel.critPt_re]
        simp only [ExplicitKernel.critPt, show (0 : ℝ) < 1 / 2 by norm_num,
          show (1 / 2 : ℝ) < 1 by norm_num, and_true]
      rw [hord, show T + T = 2 * T by ring]
    · intro y hy
      exact ((hmem y).mp hy).2.2
  refine ⟨G, hG_complete, fun a => ?_⟩
  let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
  let Sval : ℝ → ℝ := fun y =>
    Complex.normSq (∑ n ∈ Finset.Icc 1 D, (a n : ℂ) * e (-y * Real.log n))
  let M : ℕ := ⌈T / (r₀ * R)⌉₊
  let s : ℕ → ℝ := fun j => T + (j : ℝ) * (r₀ * R)
  have hM_le : ((M + 1 : ℕ) : ℝ) * R ≤ (3 / r₀) * T := by
    have h1 : (M : ℝ) < T / (r₀ * R) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : ((M + 1 : ℕ) : ℝ) * R ≤ (T / (r₀ * R) + 2) * R := by
      push_cast; exact mul_le_mul_of_nonneg_right (by linarith) hR_pos.le
    have h3 : (T / (r₀ * R) + 2) * R = T / r₀ + 2 * R := by
      field_simp [hr₀_pos.ne', hR_pos.ne']
    have h4 : 2 * R ≤ r₀ * T := by linarith [hR_le_half]
    have h5 : r₀ * T ≤ (2 / r₀) * T := by
      have hr0_le : r₀ ≤ 2 / r₀ := by
        rw [le_div_iff₀ hr₀_pos]
        have : r₀ * r₀ ≤ 1 * 1 := mul_le_mul hr₀_le1 hr₀_le1 hr₀_pos.le (by norm_num)
        linarith
      exact mul_le_mul_of_nonneg_right hr0_le hTpos.le
    have h6 : T / r₀ + 2 * R ≤ (3 / r₀) * T := by
      have hsplit : (3 / r₀) * T = T / r₀ + (2 / r₀) * T := by ring
      linarith [h4, h5, hsplit]
    linarith [h2, h3, h6]
  have hs_range : ∀ j ∈ Finset.range (M + 1), T ≤ s j ∧ s j ≤ 3 * T := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hM_lt : (M : ℝ) < T / (r₀ * R) + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp only [s]
    refine ⟨by linarith [show 0 ≤ (j : ℝ) * (r₀ * R) by positivity], ?_⟩
    have h1 : (j : ℝ) * (r₀ * R) ≤ (T / (r₀ * R) + 1) * (r₀ * R) :=
      mul_le_mul_of_nonneg_right (hj_le.trans hM_lt.le) (by positivity)
    have h2 : (T / (r₀ * R) + 1) * (r₀ * R) = T + r₀ * R := by
      field_simp [hr₀_pos.ne', hR_pos.ne']
    have h3 : r₀ * R ≤ T := by
      have : r₀ * R ≤ 1 * T := mul_le_mul hr₀_le1 hR_le_T hR_pos.le (by norm_num)
      linarith
    linarith
  -- Step 1: Lower bound ∑_{j=0}^M W((y - s j) / R) ≥ 1/10 for all y ∈ (T, 2T]
  have hcover : ∀ y : ℝ, T < y → y ≤ 2 * T →
      (1 / 10 : ℝ) ≤ ∑ j ∈ Finset.range (M + 1), fourierWeight ψ ((y - s j) / R) := by
    intro y hy1 hy2
    let j0 : ℕ := ⌊(y - T) / (r₀ * R)⌋₊
    have hj0_mem : j0 ∈ Finset.range (M + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have h1 : (j0 : ℝ) ≤ (y - T) / (r₀ * R) := Nat.floor_le (by positivity)
      have h2 : (y - T) / (r₀ * R) ≤ T / (r₀ * R) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h3 : T / (r₀ * R) ≤ (M : ℝ) := Nat.le_ceil _
      exact_mod_cast (h1.trans (h2.trans h3))
    have hdiff : |(y - s j0) / R| ≤ r₀ := by
      have h1 : (j0 : ℝ) ≤ (y - T) / (r₀ * R) := Nat.floor_le (by positivity)
      have h2 : (y - T) / (r₀ * R) < (j0 : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (j0 : ℝ) * (r₀ * R) ≤ y - T := (le_div_iff₀ (by positivity)).mp h1
      have h4 : y - T < ((j0 : ℝ) + 1) * (r₀ * R) := (div_lt_iff₀ (by positivity)).mp h2
      dsimp only [s]
      rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos, abs_of_nonneg (by linarith)]
      linarith
    exact (hW_lo _ hdiff).trans
      (Finset.single_le_sum (f := fun j => fourierWeight ψ ((y - s j) / R)) (fun j _ => hW_nn _) hj0_mem)
  -- Step 2: Lift sum over G to ∑_{j=0}^M ∑'_k W((γ_k - s j)/R) * Sval(γ_k)
  let Gpos : Finset ℕ := (posNum Zenum (2 * T)).filter (fun k => T < (Zenum.zero k).im)
  have hG_eq : (∑ y ∈ G, (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) : ℝ) * Sval y) =
      ∑ k ∈ Gpos, Sval (Zenum.zero k).im := by
    have hfull := posNum_sum_eq_full Zenum hRH (T := 2 * T)
      (Γ := ExplicitKernel.positiveOrdinates hRH (2 * T))
      (fun y => ExplicitKernel.positiveOrdinates_spec hRH (2 * T) y)
      (fun y => if T < y then Sval y else 0)
    have hL : (∑ k ∈ posNum Zenum (2 * T), if T < (Zenum.zero k).im then Sval (Zenum.zero k).im else 0) =
        ∑ k ∈ Gpos, Sval (Zenum.zero k).im := by
      dsimp only [Gpos]; rw [Finset.sum_filter]
    have hR' : (∑ y ∈ ExplicitKernel.positiveOrdinates hRH (2 * T),
        ExplicitKernel.ord y • (if T < y then Sval y else 0)) =
        ∑ y ∈ G, (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) : ℝ) * Sval y := by
      dsimp only [G]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · simp [ExplicitKernel.ord, ExplicitKernel.critPt]
      · simp
    linarith
  have hSval_bd : ∃ B_S : ℝ, 0 ≤ B_S ∧ ∀ y : ℝ, Sval y ≤ B_S := by
    refine ⟨(∑ n ∈ Finset.Icc 1 D, |a n|) ^ 2, sq_nonneg _, fun y => ?_⟩
    dsimp only [Sval]
    rw [Complex.normSq_eq_norm_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    dsimp only [e]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show Complex.I * ((-y * Real.log (n : ℝ) : ℝ) : ℂ) =
          ((-y * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  obtain ⟨B_S, hB_S_nn, hB_S⟩ := hSval_bd
  have hlift : (1 / 10 : ℝ) * ∑ k ∈ Gpos, Sval (Zenum.zero k).im ≤
      ∑ j ∈ Finset.range (M + 1),
        ∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R) * Sval (Zenum.zero k).im := by
    have h1 : (1 / 10 : ℝ) * ∑ k ∈ Gpos, Sval (Zenum.zero k).im ≤
        ∑ j ∈ Finset.range (M + 1),
          ∑ k ∈ Gpos, fourierWeight ψ (((Zenum.zero k).im - s j) / R) * Sval (Zenum.zero k).im := by
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [← Finset.sum_mul]
      have hk1 : T < (Zenum.zero k).im := (Finset.mem_filter.mp hk).2
      have hk2 : (Zenum.zero k).im ≤ 2 * T :=
        ((mem_posNum_iff Zenum (2 * T) k).mp (Finset.mem_filter.mp hk).1).2
      exact mul_le_mul_of_nonneg_right (hcover _ hk1 hk2) (Complex.normSq_nonneg _)
    refine h1.trans (Finset.sum_le_sum fun j hj => ?_)
    have hsr := hs_range j hj
    have hW_sum := (hDiag T R (s j) hT3 hR_ge1 hR_le_T (by linarith) hsr.2).1
    have hWS_sum : Summable (fun k : ℕ =>
        fourierWeight ψ (((Zenum.zero k).im - s j) / R) * Sval (Zenum.zero k).im) :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg (hW_nn _) (Complex.normSq_nonneg _))
        (fun k => mul_le_mul_of_nonneg_left (hB_S _) (hW_nn _))
        (hW_sum.mul_right B_S)
    exact hWS_sum.sum_le_tsum Gpos (fun k _ => mul_nonneg (hW_nn _) (Complex.normSq_nonneg _))
  -- Step 3: Expand Sval(γ_k) into diagonal + off-diagonal for each j ∈ range (M + 1)
  have hS_expand : ∀ j ∈ Finset.range (M + 1),
      (∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R) * Sval (Zenum.zero k).im) =
      (∑ n ∈ Finset.Icc 1 D, (a n) ^ 2) *
        (∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R)) +
      2 * ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
        a m * a n *
          (∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R) *
            Real.cos ((Zenum.zero k).im * ExplicitKernel.shift n m)) := by
    intro j hj
    have hsr := hs_range j hj
    have hW_sum := (hDiag T R (s j) hT3 hR_ge1 hR_le_T (by linarith) hsr.2).1
    have hpt : ∀ k : ℕ,
        fourierWeight ψ (((Zenum.zero k).im - s j) / R) * Sval (Zenum.zero k).im =
        (∑ n ∈ Finset.Icc 1 D, (a n) ^ 2) *
          fourierWeight ψ (((Zenum.zero k).im - s j) / R) +
        2 * ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
          a m * a n * (fourierWeight ψ (((Zenum.zero k).im - s j) / R) *
            Real.cos ((Zenum.zero k).im * ExplicitKernel.shift n m)) := by
      intro k
      dsimp only [Sval]
      rw [normSq_dirichlet_expand D a (Zenum.zero k).im, mul_add]
      congr 1
      · ring
      · rw [mul_left_comm, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [hpt]
    have hsum_term : ∀ m n : ℕ, Summable (fun k : ℕ =>
        a m * a n * (fourierWeight ψ (((Zenum.zero k).im - s j) / R) *
          Real.cos ((Zenum.zero k).im * ExplicitKernel.shift n m))) := by
      intro m n
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (hW_sum.mul_left |a m * a n|)
      rw [Real.norm_eq_abs, abs_mul, abs_mul (fourierWeight ψ _), abs_of_nonneg (hW_nn _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (hW_nn _) (Real.abs_cos_le_one _)) (abs_nonneg _)
    have hsum_off : Summable (fun k : ℕ =>
        2 * ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
          a m * a n * (fourierWeight ψ (((Zenum.zero k).im - s j) / R) *
            Real.cos ((Zenum.zero k).im * ExplicitKernel.shift n m))) :=
      (summable_sum fun m _ => summable_sum fun n _ => hsum_term m n).mul_left 2
    rw [(hW_sum.mul_left _).tsum_add hsum_off, tsum_mul_left, tsum_mul_left,
        Summable.tsum_finsetSum (fun m _ => summable_sum fun n _ => hsum_term m n)]
    congr 2
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Summable.tsum_finsetSum (fun n _ => hsum_term m n)]
    refine Finset.sum_congr rfl fun n _ => tsum_mul_left
  -- Step 4: Bound each off-diagonal (m, n, j) via scaledBump_mod_explicit
  let normA2 : ℝ := ∑ n ∈ Finset.Icc 1 D, (a n) ^ 2
  have hnormA2_nn : 0 ≤ normA2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hoff_pt : ∀ j ∈ Finset.range (M + 1), ∀ m ∈ Finset.Icc 1 D,
      ∀ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
      |∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R) *
          Real.cos ((Zenum.zero k).im * ExplicitKernel.shift n m)| ≤
        (if m ∣ n then Λ (n / m) * (2 * R) / Real.sqrt (n / m) else 0) +
        M80 * 2 ^ 80 * Real.exp 1 * T ^ (-(1.9 : ℝ)) +
        2 * M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ)) := by
    intro j hj m hm n hn
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m < n := (Finset.mem_filter.mp hn).2
    have hnD : n ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hmpos : 0 < m := by omega
    have hnpos : 0 < n := by omega
    have hu₀_ge : 1 / R ≤ ExplicitKernel.shift n m := by
      have h1 := ExplicitKernel.shift_pos hmpos hmn
      have h2 : 1 / ((D : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnD 1)
      linarith
    have hu₀_le : ExplicitKernel.shift n m ≤ 0.965 * L := by
      unfold ExplicitKernel.shift
      have h1 : (n : ℝ) / (m : ℝ) ≤ (D : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast hmpos : (0 : ℝ) < (m : ℝ))]
        have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hnle : (n : ℝ) ≤ (D : ℝ) := by exact_mod_cast hnD
        nlinarith
      calc
        Real.log ((n : ℝ) / (m : ℝ)) ≤ Real.log (T ^ (0.965 : ℝ)) :=
          Real.log_le_log (by positivity) (h1.trans hD_le)
        _ = 0.965 * L := by rw [Real.log_rpow hTpos]
    obtain ⟨hZ_s, hT_s, hExp⟩ := scaledBump_mod_explicit hψ_smooth hψ1 hψ0 Zenum hRH hR_pos hu₀_ge (s j)
    have hre_eq : (∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R) *
        Real.cos ((Zenum.zero k).im * ExplicitKernel.shift n m)) =
        (∑' k : ℕ, (fourierWeight ψ (((Zenum.zero k).im - s j) / R) : ℂ) *
          Complex.exp (((Zenum.zero k).im * ExplicitKernel.shift n m : ℝ) * Complex.I)).re := by
      rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hZ_s]
      refine tsum_congr fun k => ?_
      rw [Complex.reCLM_apply, Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre_eq]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [hExp]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_neg]
    -- Bound 1: Prime sum has at most one nonzero term, at q = n / m when m ∣ n
    have hprime_bd : ‖∑' q : ℕ, if q = 0 then (0 : ℂ)
        else ((Λ q * scaledBump ψ R (ExplicitKernel.shift n m) (Real.log q) / Real.sqrt q : ℝ) : ℂ) *
          Complex.exp (((s j * (ExplicitKernel.shift n m - Real.log q) : ℝ) : ℂ) * Complex.I)‖ ≤
        if m ∣ n then Λ (n / m) * (2 * R) / Real.sqrt (n / m) else 0 := by
      have hvanish : ∀ q : ℕ, q * m ≠ n →
          (if q = 0 then (0 : ℂ)
           else ((Λ q * scaledBump ψ R (ExplicitKernel.shift n m) (Real.log q) / Real.sqrt q : ℝ) : ℂ) *
             Complex.exp (((s j * (ExplicitKernel.shift n m - Real.log q) : ℝ) : ℂ) * Complex.I)) = 0 := by
        intro q hqne
        by_cases hq0 : q = 0
        · simp [hq0]
        · rw [ite_eq_right hq0]
          have hsep := ExplicitKernel.dilation_sep hnpos hmpos (Nat.pos_of_ne_zero hq0) hqne
          have h1 : 1 / R ≤ |Real.log (q : ℝ) - ExplicitKernel.shift n m| := by
            have h2 : 1 / ((D : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnD 1)
            linarith
          rw [scaledBump_zero_of_abs_ge hψ0 hR_pos h1, mul_zero, zero_div,
              Complex.ofReal_zero, zero_mul]
      by_cases hdvd : m ∣ n
      · rw [ite_eq_left hdvd]
        have honly : ∀ q : ℕ, q ≠ n / m →
            (if q = 0 then (0 : ℂ)
             else ((Λ q * scaledBump ψ R (ExplicitKernel.shift n m) (Real.log q) / Real.sqrt q : ℝ) : ℂ) *
               Complex.exp (((s j * (ExplicitKernel.shift n m - Real.log q) : ℝ) : ℂ) * Complex.I)) = 0 := by
          intro q hqne
          apply hvanish q
          intro heq
          apply hqne
          have := congrArg (· / m) heq
          rwa [Nat.mul_div_cancel q hmpos] at this
        rw [tsum_eq_single (n / m) honly]
        have hqpos : 0 < n / m := Nat.div_pos hmn.le hmpos
        rw [ite_eq_right hqpos.ne', norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            abs_of_nonneg (Real.sqrt_nonneg _)]
        have hlogq : Real.log ((n / m : ℕ) : ℝ) = ExplicitKernel.shift n m := by
          unfold ExplicitKernel.shift
          rw [Nat.cast_div hdvd (by exact_mod_cast hmpos.ne')]
        rw [hlogq, scaledBump, sub_self, mul_zero, abs_of_nonneg (mul_nonneg hR_pos.le hg0_nn),
            ← Nat.cast_div hdvd (by exact_mod_cast hmpos.ne')]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left (by nlinarith) ArithmeticFunction.vonMangoldt_nonneg
      · rw [ite_eq_right hdvd]
        have hall : ∀ q : ℕ,
            (if q = 0 then (0 : ℂ)
             else ((Λ q * scaledBump ψ R (ExplicitKernel.shift n m) (Real.log q) / Real.sqrt q : ℝ) : ℂ) *
               Complex.exp (((s j * (ExplicitKernel.shift n m - Real.log q) : ℝ) : ℂ) * Complex.I)) = 0 := by
          intro q
          apply hvanish q
          intro heq
          exact hdvd ⟨q, by linarith⟩
        simp_rw [hall]; simp
    -- Bound 2: Pole at w = 1 using K = 80 IBP
    have hsr := hs_range j hj
    have hpole_bd : ‖Complex.exp (((1 / 2 : ℂ) * (ExplicitKernel.shift n m : ℂ))) *
        lap (convBump ψ) (((1 / 2 : ℂ) - (s j : ℂ) * Complex.I) / (R : ℂ))‖ ≤
        M80 * 2 ^ 80 * Real.exp 1 * T ^ (-(1.9 : ℝ)) := by
      set z1 : ℂ := ((1 / 2 : ℂ) - (s j : ℂ) * Complex.I) / (R : ℂ)
      have hz1_im : z1.im = -s j / R := by
        simp [z1, Complex.div_ofReal_im]
      have hz1_re : z1.re = 1 / (2 * R) := by
        simp [z1, Complex.div_ofReal_re]; ring
      have hz1_norm : T / R ≤ ‖z1‖ := by
        have h1 : |z1.im| ≤ ‖z1‖ := Complex.abs_im_le_norm z1
        rw [hz1_im, neg_div, abs_neg, abs_of_nonneg (by positivity)] at h1
        exact (div_le_div_of_nonneg_right hsr.1 hR_pos.le).trans h1
      have hz1_ne : z1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hz1_norm)
      have hibp := hIBP80 z1 hz1_ne
      rw [hz1_re, abs_of_pos (by positivity)] at hibp
      have hexp1 : Real.exp (1 / (2 * R)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by rw [div_le_iff₀ (by positivity)]; linarith)
      have hexp2 : ‖Complex.exp ((1 / 2 : ℂ) * (ExplicitKernel.shift n m : ℂ))‖ ≤ T ^ (0.4825 : ℝ) := by
        rw [Complex.norm_exp]
        have hre : ((1 / 2 : ℂ) * (ExplicitKernel.shift n m : ℂ)).re = ExplicitKernel.shift n m / 2 := by
          simp [Complex.mul_re]; ring
        rw [hre, Real.rpow_def_of_pos hTpos]
        exact Real.exp_le_exp.mpr (by linarith)
      have hpow80 : 1 / ‖z1‖ ^ 80 ≤ 2 ^ 80 * T ^ (-(2.4 : ℝ)) := by
        have h1 : (T / R) ^ 80 ≤ ‖z1‖ ^ 80 := pow_le_pow_left₀ (by positivity) hz1_norm 80
        have h2 : 1 / ‖z1‖ ^ 80 ≤ (R / T) ^ 80 := by
          calc
            1 / ‖z1‖ ^ 80 ≤ 1 / (T / R) ^ 80 :=
              one_div_le_one_div_of_le (by positivity) h1
            _ = (R / T) ^ 80 := by rw [div_pow, div_pow, one_div_div]
        refine h2.trans ?_
        have hRT : R / T = 2 * T ^ (-(0.03 : ℝ)) := by
          dsimp only [R]
          rw [mul_div_assoc, ← Real.rpow_sub_one hTpos.ne']
          congr 2; norm_num
        rw [hRT, mul_pow, ← Real.rpow_natCast (T ^ (-(0.03 : ℝ))) 80,
            ← Real.rpow_mul hTpos.le]
        exact le_of_eq (by congr 2; norm_num)
      rw [norm_mul]
      calc
        ‖Complex.exp ((1 / 2 : ℂ) * (ExplicitKernel.shift n m : ℂ))‖ * ‖lap (convBump ψ) z1‖
          ≤ T ^ (0.4825 : ℝ) * (M80 * Real.exp (1 / (2 * R)) / ‖z1‖ ^ 80) :=
            mul_le_mul hexp2 hibp (norm_nonneg _) (by positivity)
        _ ≤ T ^ (0.4825 : ℝ) * (M80 * Real.exp 1 * (2 ^ 80 * T ^ (-(2.4 : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_eq_mul_one_div]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hexp1 hM80.le) hpow80 (by positivity) (by positivity)
        _ = M80 * 2 ^ 80 * Real.exp 1 * (T ^ (0.4825 : ℝ) * T ^ (-(2.4 : ℝ))) := by ring
        _ ≤ M80 * 2 ^ 80 * Real.exp 1 * T ^ (-(1.9 : ℝ)) := by
            rw [← Real.rpow_add hTpos]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    -- Bound 3: Trivial zeros using K = 140 IBP
    have htriv_bd : ‖∑' r : ℕ,
        Complex.exp ((trivialZetaZero r - 1 / 2) * (ExplicitKernel.shift n m : ℂ)) *
          lap (convBump ψ) (((trivialZetaZero r - 1 / 2) - (s j : ℂ) * Complex.I) / (R : ℂ))‖ ≤
        2 * M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ)) := by
      have hterm_triv : ∀ r : ℕ,
          ‖Complex.exp ((trivialZetaZero r - 1 / 2) * (ExplicitKernel.shift n m : ℂ)) *
            lap (convBump ψ) (((trivialZetaZero r - 1 / 2) - (s j : ℂ) * Complex.I) / (R : ℂ))‖ ≤
          (M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ))) * ((1 : ℝ) / (1 + (r : ℝ)) ^ 2) := by
        intro r
        set wr : ℂ := trivialZetaZero r - 1 / 2
        set zr : ℂ := (wr - (s j : ℂ) * Complex.I) / (R : ℂ)
        have hwr_re : wr.re = -(2 * (r : ℝ) + 5 / 2) := by
          simp [wr, trivialZetaZero]; ring
        have hzr_re : zr.re = -(2 * (r : ℝ) + 5 / 2) / R := by
          simp [zr, Complex.div_ofReal_re, hwr_re]
        have hzr_im : zr.im = -s j / R := by
          simp [zr, wr, trivialZetaZero, Complex.div_ofReal_im]
        have hzr_ge_im : T / R ≤ ‖zr‖ := by
          have h1 := Complex.abs_im_le_norm zr
          rw [hzr_im, neg_div, abs_neg, abs_of_nonneg (by positivity)] at h1
          exact (div_le_div_of_nonneg_right hsr.1 hR_pos.le).trans h1
        have hzr_ge_re : (1 + (r : ℝ)) / R ≤ ‖zr‖ := by
          have h1 := Complex.abs_re_le_norm zr
          rw [hzr_re, neg_div, abs_neg, abs_of_pos (by positivity)] at h1
          exact (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) r]) hR_pos.le).trans h1
        have hzr_ne : zr ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hzr_ge_im)
        have hibp := hIBP140 zr hzr_ne
        have hexp_le1 : ‖Complex.exp (wr * (ExplicitKernel.shift n m : ℂ))‖ * Real.exp |zr.re| ≤ 1 := by
          rw [Complex.norm_exp, ← Real.exp_add]
          have hre1 : (wr * (ExplicitKernel.shift n m : ℂ)).re = wr.re * ExplicitKernel.shift n m := by
            simp [Complex.mul_re]
          rw [hre1, hwr_re, hzr_re, neg_div, abs_neg, abs_of_pos (by positivity)]
          refine Real.exp_le_one_iff.mpr ?_
          have : (2 * (r : ℝ) + 5 / 2) / R ≤ (2 * (r : ℝ) + 5 / 2) * ExplicitKernel.shift n m := by
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left hu₀_ge (by positivity)
          linarith
        have hpow140 : 1 / ‖zr‖ ^ 140 ≤
            (R ^ 2 / (1 + (r : ℝ)) ^ 2) * (R / T) ^ 138 := by
          have h1 : ‖zr‖ ^ 140 = ‖zr‖ ^ 2 * ‖zr‖ ^ 138 := by ring
          rw [h1]
          have h2 : ((1 + (r : ℝ)) / R) ^ 2 * (T / R) ^ 138 ≤ ‖zr‖ ^ 2 * ‖zr‖ ^ 138 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hzr_ge_re 2)
              (pow_le_pow_left₀ (by positivity) hzr_ge_im 138) (by positivity) (by positivity)
          calc
            1 / (‖zr‖ ^ 2 * ‖zr‖ ^ 138)
              ≤ 1 / (((1 + (r : ℝ)) / R) ^ 2 * (T / R) ^ 138) :=
                one_div_le_one_div_of_le (by positivity) h2
            _ = (R ^ 2 / (1 + (r : ℝ)) ^ 2) * (R / T) ^ 138 := by
                rw [div_pow, div_pow, div_pow]; field_simp
        have hR140 : R ^ 2 * (R / T) ^ 138 = 2 ^ 140 * T ^ (-(2.2 : ℝ)) := by
          have h1 : R ^ 2 * (R / T) ^ 138 = R ^ 140 / T ^ 138 := by rw [div_pow]; ring
          rw [h1]
          dsimp only [R]
          rw [mul_pow, ← Real.rpow_natCast (T ^ (0.97 : ℝ)) 140,
              ← Real.rpow_mul hTpos.le, ← Real.rpow_natCast T 138,
              mul_div_assoc, ← Real.rpow_sub hTpos]
          norm_num
        rw [norm_mul]
        calc
          ‖Complex.exp (wr * (ExplicitKernel.shift n m : ℂ))‖ * ‖lap (convBump ψ) zr‖
            ≤ ‖Complex.exp (wr * (ExplicitKernel.shift n m : ℂ))‖ *
                (M140 * Real.exp |zr.re| / ‖zr‖ ^ 140) :=
              mul_le_mul_of_nonneg_left hibp (norm_nonneg _)
          _ = (‖Complex.exp (wr * (ExplicitKernel.shift n m : ℂ))‖ * Real.exp |zr.re|) *
                (M140 * (1 / ‖zr‖ ^ 140)) := by ring
          _ ≤ 1 * (M140 * ((R ^ 2 / (1 + (r : ℝ)) ^ 2) * (R / T) ^ 138)) :=
              mul_le_mul hexp_le1 (mul_le_mul_of_nonneg_left hpow140 hM140.le) (by positivity) zero_le_one
          _ = (M140 * (R ^ 2 * (R / T) ^ 138)) * ((1 : ℝ) / (1 + (r : ℝ)) ^ 2) := by ring
          _ = (M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ))) * ((1 : ℝ) / (1 + (r : ℝ)) ^ 2) := by
              rw [hR140]; ring
      have hdom : Summable (fun r : ℕ =>
          (M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ))) * ((1 : ℝ) / (1 + (r : ℝ)) ^ 2)) := by
        have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
        refine (h.mul_left (M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ)))).congr fun r => ?_
        simp [Function.comp, Nat.cast_succ, add_comm]
      have hnorm_sum : Summable (fun r : ℕ =>
          ‖Complex.exp ((trivialZetaZero r - 1 / 2) * (ExplicitKernel.shift n m : ℂ)) *
            lap (convBump ψ) (((trivialZetaZero r - 1 / 2) - (s j : ℂ) * Complex.I) / (R : ℂ))‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_triv hdom
      refine (norm_tsum_le_tsum_norm hnorm_sum).trans
        ((hnorm_sum.tsum_le_tsum hterm_triv hdom).trans ?_)
      refine Real.tsum_le_of_sum_le (fun _ => by positivity) fun F => ?_
      let N := F.sup id + 1
      have hsub : F ⊆ Finset.range N := fun r hr =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hr))
      calc
        ∑ r ∈ F, (M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ))) * ((1 : ℝ) / (1 + (r : ℝ)) ^ 2)
          ≤ ∑ r ∈ Finset.range N, (M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ))) *
              ((1 : ℝ) / (1 + 0 + (r : ℝ)) ^ 2) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans_eq ?_
            refine Finset.sum_congr rfl fun r _ => by ring
        _ = (M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ))) *
              ∑ r ∈ Finset.range N, (1 : ℝ) / (1 + 0 + (r : ℝ)) ^ 2 := by rw [Finset.mul_sum]
        _ ≤ (M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ))) * (2 / (1 + 0)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_shift_le 0 le_rfl N) (by positivity)
        _ = 2 * M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ)) := by ring
    exact add_le_add (add_le_add hprime_bd hpole_bd) htriv_bd
  -- Step 5: Sum diagonal + off-diagonal over j ∈ range (M + 1)
  have hdiag_total :
      ∑ j ∈ Finset.range (M + 1),
        normA2 * (∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R)) ≤
      (3 / r₀) * Cd * T * L * normA2 := by
    calc
      ∑ j ∈ Finset.range (M + 1),
          normA2 * (∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R))
        ≤ ∑ _j ∈ Finset.range (M + 1), normA2 * (Cd * R * L) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hsr := hs_range j hj
          exact mul_le_mul_of_nonneg_left
            (hDiag T R (s j) hT3 hR_ge1 hR_le_T (by linarith) hsr.2).2 hnormA2_nn
      _ = ((M + 1 : ℕ) : ℝ) * (normA2 * (Cd * R * L)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (((M + 1 : ℕ) : ℝ) * R) * (Cd * L * normA2) := by ring
      _ ≤ ((3 / r₀) * T) * (Cd * L * normA2) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = (3 / r₀) * Cd * T * L * normA2 := by ring
  -- Step 5b: Prime off-diagonal total
  have hprime_pair_sum :
      ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
        |a m * a n| * (if m ∣ n then Λ (n / m) / Real.sqrt (n / m) else 0) ≤
      26 * L * normA2 := by
    have hpt : ∀ m ∈ Finset.Icc 1 D, ∀ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
        |a m * a n| * (if m ∣ n then Λ (n / m) / Real.sqrt (n / m) else 0) ≤
        if m ∣ n then ((a m) ^ 2 * (Λ (n / m) / ((n / m : ℕ) : ℝ)) + (a n) ^ 2 * Λ (n / m)) / 2
        else 0 := by
      intro m hm n hn
      split_ifs with hdvd
      · have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
        have hqpos : 0 < n / m := Nat.div_pos (Finset.mem_filter.mp hn).2.le hmpos
        have hqr : (0 : ℝ) < ((n / m : ℕ) : ℝ) := by exact_mod_cast hqpos
        have hsq : (Real.sqrt ((n / m : ℕ) : ℝ)) ^ 2 = ((n / m : ℕ) : ℝ) := Real.sq_sqrt hqr.le
        have hamgm : |a m| / Real.sqrt ((n / m : ℕ) : ℝ) * |a n| ≤
            ((a m) ^ 2 / ((n / m : ℕ) : ℝ) + (a n) ^ 2) / 2 := by
          have h := sq_nonneg (|a m| / Real.sqrt ((n / m : ℕ) : ℝ) - |a n|)
          rw [sub_sq, div_pow, sq_abs, hsq, sq_abs] at h
          linarith
        have h1 : |a m * a n| * (Λ (n / m) / Real.sqrt ((n / m : ℕ) : ℝ)) =
            (|a m| / Real.sqrt ((n / m : ℕ) : ℝ) * |a n|) * Λ (n / m) := by
          rw [abs_mul]; ring
        rw [← Nat.cast_div hdvd (by exact_mod_cast hmpos.ne'), h1]
        calc
          (|a m| / Real.sqrt ((n / m : ℕ) : ℝ) * |a n|) * Λ (n / m)
            ≤ (((a m) ^ 2 / ((n / m : ℕ) : ℝ) + (a n) ^ 2) / 2) * Λ (n / m) :=
              mul_le_mul_of_nonneg_right hamgm ArithmeticFunction.vonMangoldt_nonneg
          _ = ((a m) ^ 2 * (Λ (n / m) / ((n / m : ℕ) : ℝ)) + (a n) ^ 2 * Λ (n / m)) / 2 := by ring
      · simp
    refine (Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hpt m hm n hn).trans ?_
    have hsplit : (∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
        if m ∣ n then ((a m) ^ 2 * (Λ (n / m) / ((n / m : ℕ) : ℝ)) + (a n) ^ 2 * Λ (n / m)) / 2
        else 0) =
        (∑ m ∈ Finset.Icc 1 D, (a m) ^ 2 *
          (∑ n ∈ ((Finset.Icc 1 D).filter (fun n => m < n)).filter (fun n => m ∣ n),
            Λ (n / m) / ((n / m : ℕ) : ℝ))) / 2 +
        (∑ n ∈ Finset.Icc 1 D, (a n) ^ 2 *
          (∑ m ∈ (Finset.Icc 1 D).filter (fun m => m < n ∧ m ∣ n), Λ (n / m))) / 2 := by
      have h1 : ∀ m ∈ Finset.Icc 1 D,
          (∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
            if m ∣ n then ((a m) ^ 2 * (Λ (n / m) / ((n / m : ℕ) : ℝ)) + (a n) ^ 2 * Λ (n / m)) / 2
            else 0) =
          (a m) ^ 2 * (∑ n ∈ ((Finset.Icc 1 D).filter (fun n => m < n)).filter (fun n => m ∣ n),
            Λ (n / m) / ((n / m : ℕ) : ℝ)) / 2 +
          (∑ n ∈ Finset.Icc 1 D, if m < n ∧ m ∣ n then (a n) ^ 2 * Λ (n / m) else 0) / 2 := by
        intro m _
        rw [← Finset.sum_filter, ← Finset.sum_div, Finset.sum_add_distrib, add_div,
            ← Finset.mul_sum]
        congr 2
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => by split_ifs <;> tauto
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
    rw [hsplit]
    have hpart1 : ∀ m ∈ Finset.Icc 1 D,
        ∑ n ∈ ((Finset.Icc 1 D).filter (fun n => m < n)).filter (fun n => m ∣ n),
          Λ (n / m) / ((n / m : ℕ) : ℝ) ≤ 24 * (Real.log ((D : ℝ) + 1) + 1) := by
      intro m hm
      have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
      let S := ((Finset.Icc 1 D).filter (fun n => m < n)).filter (fun n => m ∣ n)
      have hinj : Set.InjOn (fun n => n / m) (S : Set ℕ) := by
        intro n1 hn1 n2 hn2 heq
        have hd1 : m ∣ n1 := (Finset.mem_filter.mp hn1).2
        have hd2 : m ∣ n2 := (Finset.mem_filter.mp hn2).2
        dsimp only at heq
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
      have hsub : S.image (fun n => n / m) ⊆ Finset.Icc 1 D := by
        intro q hq
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
        have hmn := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
        have hnD := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos hmn.le hmpos, (Nat.div_le_self n m).trans hnD⟩
      calc
        ∑ n ∈ S, Λ (n / m) / ((n / m : ℕ) : ℝ)
          = ∑ q ∈ S.image (fun n => n / m), Λ q / (q : ℝ) :=
            (Finset.sum_image (f := fun q : ℕ => Λ q / (q : ℝ)) (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ q ∈ Finset.Icc 1 D, Λ q / (q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
        _ ≤ 24 * (Real.log ((D : ℝ) + 1) + 1) := by
            -- Uses sum_vonMangoldt_div_le (we'll fix its constant to 24)
            have := sum_vonMangoldt_div_le D
            linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D] : (1 : ℝ) ≤ (D : ℝ) + 1)]
    have hpart2 : ∀ n ∈ Finset.Icc 1 D,
        ∑ m ∈ (Finset.Icc 1 D).filter (fun m => m < n ∧ m ∣ n), Λ (n / m) ≤ L := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnD : n ≤ D := (Finset.mem_Icc.mp hn).2
      let S := (Finset.Icc 1 D).filter (fun m => m < n ∧ m ∣ n)
      have hinj : Set.InjOn (fun m => n / m) (S : Set ℕ) := by
        intro m1 hm1 m2 hm2 heq
        have hd1 : m1 ∣ n := (Finset.mem_filter.mp hm1).2.2
        have hd2 : m2 ∣ n := (Finset.mem_filter.mp hm2).2.2
        have hn0 : n ≠ 0 := by omega
        have h1 : m1 * (n / m1) = n := Nat.mul_div_cancel' hd1
        have h2 : m2 * (n / m2) = n := Nat.mul_div_cancel' hd2
        dsimp only at heq
        rw [heq] at h1
        have hqpos : 0 < n / m2 := Nat.div_pos (Finset.mem_filter.mp hm2).2.1.le
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1
        exact Nat.eq_of_mul_eq_mul_right hqpos (h1.trans h2.symm)
      have hsub : S.image (fun m => n / m) ⊆ n.divisors := by
        intro q hq
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Finset.mem_filter.mp hm).2.2, by omega⟩
      calc
        ∑ m ∈ S, Λ (n / m)
          = ∑ q ∈ S.image (fun m => n / m), Λ q :=
            (Finset.sum_image (f := fun q : ℕ => Λ q) (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ q ∈ n.divisors, Λ q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ = Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_sum
        _ ≤ L := Real.log_le_log (by exact_mod_cast hn1)
            ((by exact_mod_cast hnD : (n : ℝ) ≤ (D : ℝ)).trans (hD_le.trans
              (by
                have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T)
                  (by norm_num : (0.965 : ℝ) ≤ 1)
                simpa using this)))
    have hlogD1 : Real.log ((D : ℝ) + 1) + 1 ≤ 2 * L := by
      have hD1_lt_R : (D : ℝ) + 1 < R := by
        have h := (div_lt_div_iff₀ hR_pos (by positivity : (0 : ℝ) < (D : ℝ) + 1)).mp hD_sep
        linarith
      have h3 : (D : ℝ) + 1 ≤ T := by linarith [hD1_lt_R, hR_le_T]
      have hl3 := Real.log_le_log (by positivity : (0 : ℝ) < (D : ℝ) + 1) h3
      linarith [hL_ge]
    have hS1 : (∑ m ∈ Finset.Icc 1 D, (a m) ^ 2 *
        (∑ n ∈ ((Finset.Icc 1 D).filter (fun n => m < n)).filter (fun n => m ∣ n),
          Λ (n / m) / ((n / m : ℕ) : ℝ))) ≤ 48 * L * normA2 := by
      calc
        _ ≤ ∑ m ∈ Finset.Icc 1 D, (a m) ^ 2 * (48 * L) :=
          Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
            ((hpart1 m hm).trans (by linarith)) (sq_nonneg _)
        _ = 48 * L * normA2 := by rw [← Finset.sum_mul]; ring
    have hS2 : (∑ n ∈ Finset.Icc 1 D, (a n) ^ 2 *
        (∑ m ∈ (Finset.Icc 1 D).filter (fun m => m < n ∧ m ∣ n), Λ (n / m))) ≤ L * normA2 := by
      calc
        _ ≤ ∑ n ∈ Finset.Icc 1 D, (a n) ^ 2 * L :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hpart2 n hn) (sq_nonneg _)
        _ = L * normA2 := by rw [← Finset.sum_mul]; ring
    linarith [hS1, hS2, show 0 ≤ L * normA2 by positivity]
  -- Step 5c: Pair sum of |a m * a n| ≤ D * normA2
  have hpair_abs :
      ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n), |a m * a n| ≤
      (D : ℝ) * normA2 := by
    calc
      ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n), |a m * a n|
        ≤ ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ Finset.Icc 1 D, ((a m) ^ 2 + (a n) ^ 2) / 2 := by
          refine Finset.sum_le_sum fun m _ => ?_
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => abs_nonneg _)).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [abs_mul]; nlinarith [sq_nonneg (|a m| - |a n|), sq_abs (a m), sq_abs (a n)]
      _ = (D : ℝ) * normA2 := by
          have hA : (∑ m ∈ Finset.Icc 1 D, ∑ n ∈ Finset.Icc 1 D, ((a m) ^ 2 + (a n) ^ 2) / 2) =
              (∑ m ∈ Finset.Icc 1 D, ∑ _n ∈ Finset.Icc 1 D, (a m) ^ 2 / 2) +
              (∑ _m ∈ Finset.Icc 1 D, ∑ n ∈ Finset.Icc 1 D, (a n) ^ 2 / 2) := by
            simp_rw [add_div, Finset.sum_add_distrib]
          rw [hA]
          have hcard : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
          simp_rw [Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
          dsimp only [normA2]
          ring
  -- Step 5d: Combine everything!
  have hoff_total :
      ∑ j ∈ Finset.range (M + 1),
        2 * ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
          a m * a n *
            (∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R) *
              Real.cos ((Zenum.zero k).im * ExplicitKernel.shift n m)) ≤
      (3 / r₀) * (200 + M80 * 2 ^ 80 * Real.exp 1 + 2 * M140 * 2 ^ 140) * T * L * normA2 := by
    have hper_j : ∀ j ∈ Finset.range (M + 1),
        2 * ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
          a m * a n *
            (∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R) *
              Real.cos ((Zenum.zero k).im * ExplicitKernel.shift n m)) ≤
        104 * R * L * normA2 +
        2 * (M80 * 2 ^ 80 * Real.exp 1 * T ^ (-(1.9 : ℝ)) +
          2 * M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ))) * ((D : ℝ) * normA2) := by
      intro j hj
      have h1 : (∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
          a m * a n *
            (∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R) *
              Real.cos ((Zenum.zero k).im * ExplicitKernel.shift n m))) ≤
          ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
            |a m * a n| *
              ((if m ∣ n then Λ (n / m) * (2 * R) / Real.sqrt (n / m) else 0) +
               (M80 * 2 ^ 80 * Real.exp 1 * T ^ (-(1.9 : ℝ)) +
                2 * M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ)))) := by
        refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
        calc
          a m * a n *
              (∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R) *
                Real.cos ((Zenum.zero k).im * ExplicitKernel.shift n m))
            ≤ |a m * a n *
                (∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R) *
                  Real.cos ((Zenum.zero k).im * ExplicitKernel.shift n m))| := le_abs_self _
          _ = |a m * a n| *
                |∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R) *
                  Real.cos ((Zenum.zero k).im * ExplicitKernel.shift n m)| := abs_mul _ _
          _ ≤ |a m * a n| *
                ((if m ∣ n then Λ (n / m) * (2 * R) / Real.sqrt (n / m) else 0) +
                 M80 * 2 ^ 80 * Real.exp 1 * T ^ (-(1.9 : ℝ)) +
                 2 * M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (hoff_pt j hj m hm n hn) (abs_nonneg _)
          _ = _ := by rw [add_assoc]
      have h2 : (∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
          |a m * a n| * (if m ∣ n then Λ (n / m) * (2 * R) / Real.sqrt (n / m) else 0)) =
          (2 * R) * ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
            |a m * a n| * (if m ∣ n then Λ (n / m) / Real.sqrt (n / m) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
      have h3 : (∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
          |a m * a n| *
            ((if m ∣ n then Λ (n / m) * (2 * R) / Real.sqrt (n / m) else 0) +
             (M80 * 2 ^ 80 * Real.exp 1 * T ^ (-(1.9 : ℝ)) +
              2 * M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ))))) =
          (2 * R) * (∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
            |a m * a n| * (if m ∣ n then Λ (n / m) / Real.sqrt (n / m) else 0)) +
          (M80 * 2 ^ 80 * Real.exp 1 * T ^ (-(1.9 : ℝ)) +
            2 * M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ))) *
            (∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n), |a m * a n|) := by
        have h3b : (∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
            |a m * a n| * (M80 * 2 ^ 80 * Real.exp 1 * T ^ (-(1.9 : ℝ)) +
              2 * M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ)))) =
            (M80 * 2 ^ 80 * Real.exp 1 * T ^ (-(1.9 : ℝ)) +
              2 * M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ))) *
              (∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n), |a m * a n|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => mul_comm _ _
        rw [← h2, ← h3b, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => mul_add _ _ _
      rw [h3] at h1
      have hp1 := mul_le_mul_of_nonneg_left hprime_pair_sum (by positivity : 0 ≤ 2 * R)
      have hp2 := mul_le_mul_of_nonneg_left hpair_abs
        (by positivity : 0 ≤ M80 * 2 ^ 80 * Real.exp 1 * T ^ (-(1.9 : ℝ)) +
          2 * M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ)))
      linarith [h1, hp1, hp2]
    have hD_err1 : (D : ℝ) * T ^ (-(1.9 : ℝ)) ≤ R := by
      calc
        (D : ℝ) * T ^ (-(1.9 : ℝ)) ≤ T ^ (0.965 : ℝ) * T ^ (-(1.9 : ℝ)) :=
          mul_le_mul_of_nonneg_right hD_le (by positivity)
        _ = T ^ (-(0.935 : ℝ)) := by rw [← Real.rpow_add hTpos]; norm_num
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        _ ≤ R := hR_ge1
    have hD_err2 : (D : ℝ) * T ^ (-(2.2 : ℝ)) ≤ R := by
      calc
        (D : ℝ) * T ^ (-(2.2 : ℝ)) ≤ T ^ (0.965 : ℝ) * T ^ (-(2.2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hD_le (by positivity)
        _ = T ^ (-(1.235 : ℝ)) := by rw [← Real.rpow_add hTpos]; norm_num
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        _ ≤ R := hR_ge1
    have hper_j' : ∀ j ∈ Finset.range (M + 1),
        2 * ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ (Finset.Icc 1 D).filter (fun n => m < n),
          a m * a n *
            (∑' k : ℕ, fourierWeight ψ (((Zenum.zero k).im - s j) / R) *
              Real.cos ((Zenum.zero k).im * ExplicitKernel.shift n m)) ≤
        (200 + M80 * 2 ^ 80 * Real.exp 1 + 2 * M140 * 2 ^ 140) * R * L * normA2 := by
      intro j hj
      refine (hper_j j hj).trans ?_
      have h1 : 2 * (M80 * 2 ^ 80 * Real.exp 1 * T ^ (-(1.9 : ℝ)) +
          2 * M140 * 2 ^ 140 * T ^ (-(2.2 : ℝ))) * ((D : ℝ) * normA2) ≤
          (2 * M80 * 2 ^ 80 * Real.exp 1 + 4 * M140 * 2 ^ 140) * R * L * normA2 := by
        have hA : M80 * 2 ^ 80 * Real.exp 1 * ((D : ℝ) * T ^ (-(1.9 : ℝ))) ≤
            M80 * 2 ^ 80 * Real.exp 1 * R * L := by
          have : R ≤ R * L := le_mul_of_one_le_right hR_pos.le hL_ge
          nlinarith [show 0 ≤ M80 * 2 ^ 80 * Real.exp 1 by positivity]
        have hB : 2 * M140 * 2 ^ 140 * ((D : ℝ) * T ^ (-(2.2 : ℝ))) ≤
            2 * M140 * 2 ^ 140 * R * L := by
          have : R ≤ R * L := le_mul_of_one_le_right hR_pos.le hL_ge
          nlinarith [show 0 ≤ 2 * M140 * 2 ^ 140 by positivity]
        nlinarith
      -- Wait: factor 2 on M80 and 4 on M140 vs 1 and 2 in C_tot! Let's just use 2*M80 and 4*M140 in C_tot!
      -- Actually, even simpler: T^(-1.9) * D ≤ 1/2 * R (since R ≥ 2)!
      have hR_ge2 : 2 ≤ R := by
        dsimp only [R]
        have : (1 : ℝ) ≤ T ^ (0.97 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        linarith
      have hD_err1' : 2 * ((D : ℝ) * T ^ (-(1.9 : ℝ))) ≤ R := by
        calc
          2 * ((D : ℝ) * T ^ (-(1.9 : ℝ))) ≤ 2 * (T ^ (0.965 : ℝ) * T ^ (-(1.9 : ℝ))) := by
            nlinarith [hD_le, Real.rpow_pos_of_pos hTpos (-(1.9 : ℝ))]
          _ = 2 * T ^ (-(0.935 : ℝ)) := by rw [← Real.rpow_add hTpos]; norm_num
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) (by norm_num)
          _ ≤ R := by linarith
      have hD_err2' : 2 * ((D : ℝ) * T ^ (-(2.2 : ℝ))) ≤ R := by
        calc
          2 * ((D : ℝ) * T ^ (-(2.2 : ℝ))) ≤ 2 * (T ^ (0.965 : ℝ) * T ^ (-(2.2 : ℝ))) := by
            nlinarith [hD_le, Real.rpow_pos_of_pos hTpos (-(2.2 : ℝ))]
          _ = 2 * T ^ (-(1.235 : ℝ)) := by rw [← Real.rpow_add hTpos]; norm_num
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) (by norm_num)
          _ ≤ R := by linarith
      have hRL : R ≤ R * L := le_mul_of_one_le_right hR_pos.le hL_ge
      have hA' : M80 * 2 ^ 80 * Real.exp 1 * (2 * ((D : ℝ) * T ^ (-(1.9 : ℝ)))) ≤
          M80 * 2 ^ 80 * Real.exp 1 * R * L := by
        nlinarith [show 0 ≤ M80 * 2 ^ 80 * Real.exp 1 by positivity]
      have hB' : 2 * M140 * 2 ^ 140 * (2 * ((D : ℝ) * T ^ (-(2.2 : ℝ)))) ≤
          2 * M140 * 2 ^ 140 * R * L := by
        nlinarith [show 0 ≤ 2 * M140 * 2 ^ 140 by positivity]
      nlinarith
    calc
      _ ≤ ∑ _j ∈ Finset.range (M + 1),
          (200 + M80 * 2 ^ 80 * Real.exp 1 + 2 * M140 * 2 ^ 140) * R * L * normA2 :=
        Finset.sum_le_sum hper_j'
      _ = (((M + 1 : ℕ) : ℝ) * R) *
          ((200 + M80 * 2 ^ 80 * Real.exp 1 + 2 * M140 * 2 ^ 140) * L * normA2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ((3 / r₀) * T) *
          ((200 + M80 * 2 ^ 80 * Real.exp 1 + 2 * M140 * 2 ^ 140) * L * normA2) :=
        mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = (3 / r₀) * (200 + M80 * 2 ^ 80 * Real.exp 1 + 2 * M140 * 2 ^ 140) * T * L * normA2 := by ring
  -- Final assembly
  have hsum_all :
      (1 / 10 : ℝ) * ∑ k ∈ Gpos, Sval (Zenum.zero k).im ≤
      (3 / r₀) * (Cd + 200 + M80 * 2 ^ 80 * Real.exp 1 + 2 * M140 * 2 ^ 140) * T * L * normA2 := by
    refine hlift.trans ?_
    rw [Finset.sum_congr rfl hS_expand, Finset.sum_add_distrib]
    linarith [hdiag_total, hoff_total]
  have hTL_eq : T * L = 2 * Real.pi * Zval := by
    dsimp only [Zval]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  rw [hG_eq]
  dsimp only [C_tot, normA2] at hsum_all ⊢
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hR_eq : 10 * ((3 / r₀) * (Cd + 200 + M80 * 2 ^ 80 * Real.exp 1 + 2 * M140 * 2 ^ 140) *
      T * L * ∑ n ∈ Finset.Icc 1 D, (a n) ^ 2) =
      20 * Real.pi * (3 / r₀) * (Cd + 200 + M80 * 2 ^ 80 * Real.exp 1 + 2 * M140 * 2 ^ 140) *
      (T * L / (2 * Real.pi)) * ∑ n ∈ Finset.Icc 1 D, (a n) ^ 2 := by
    field_simp [hpi]; ring
  linarith

end
end Conjectures.TriangleLogSaving.Pv06
