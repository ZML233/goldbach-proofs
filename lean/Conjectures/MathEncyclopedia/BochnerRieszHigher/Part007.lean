import Mathlib
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

noncomputable section WrapFile0278
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory FourierTransform Real
open scoped FourierTransform ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pow_mul_exp_neg_sq_bound (r : ℝ) (n : ℕ) :
    r ^ n * Real.exp (-(r ^ 2)) ≤ 1 + (n.factorial : ℝ) := by
  have hpow : r ^ n ≤ 1 + (r ^ 2) ^ n := by
    have he : (r ^ 2) ^ n = (r ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
    rw [he]
    nlinarith [sq_nonneg (r ^ n - 1 / 2)]
  have ht := Real.pow_div_factorial_le_exp (r ^ 2) (sq_nonneg r) n
  have hn : (0 : ℝ) < n.factorial := by positivity
  have ht' : (r ^ 2) ^ n ≤ Real.exp (r ^ 2) * (n.factorial : ℝ) :=
    (div_le_iff₀ hn).mp ht
  have hb := mul_le_mul_of_nonneg_right ht' (Real.exp_nonneg (-(r ^ 2)))
  have hc : Real.exp (r ^ 2) * Real.exp (-(r ^ 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have he : Real.exp (-(r ^ 2)) ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg r))
  have ha := mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg (-(r ^ 2)))
  calc
    _ ≤ (1 + (r ^ 2) ^ n) * Real.exp (-(r ^ 2)) := ha
    _ = Real.exp (-(r ^ 2)) + (r ^ 2) ^ n * Real.exp (-(r ^ 2)) := by ring
    _ ≤ 1 + (n.factorial : ℝ) := by
      have hh : (r ^ 2) ^ n * Real.exp (-(r ^ 2)) ≤ (n.factorial : ℝ) := by
        calc
          _ ≤ Real.exp (r ^ 2) * (n.factorial : ℝ) * Real.exp (-(r ^ 2)) := hb
          _ = (n.factorial : ℝ) := by rw [mul_right_comm, hc, one_mul]
      exact add_le_add he hh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def standardGaussian (x : E) : ℂ := Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_standardGaussian (x : E) :
    ‖standardGaussian x‖ = Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  simp [standardGaussian, Complex.norm_exp, ← Complex.ofReal_pow]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_standardGaussian : ContDiff ℝ ∞ (standardGaussian : E → ℂ) := by
  unfold standardGaussian
  have hnorm : ContDiff ℝ ∞ (fun x : E => (‖x‖ ^ 2 : ℝ)) := contDiff_norm_sq ℝ
  convert Complex.contDiff_exp.comp ((contDiff_const (c := -(Real.pi : ℂ))).mul
    (Complex.ofRealCLM.contDiff.comp hnorm)) using 1
  simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_pow]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_gaussian_moment (n : ℕ) :
    Integrable (fun x : E => ‖x‖ ^ n * ‖standardGaussian x‖) := by
  have hp : 0 < Real.pi - 1 := by linarith [Real.pi_gt_three]
  have hg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := ((Real.pi - 1 : ℝ) : ℂ)) (by simpa using hp) 0 (0 : E)
  have hg' : Integrable (fun x : E => Real.exp (-(Real.pi - 1) * ‖x‖ ^ 2)) := by
    simpa [Complex.norm_exp, ← Complex.ofReal_pow] using hg.norm
  apply (hg'.const_mul (1 + (n.factorial : ℝ))).mono'
    ((continuous_norm.pow n).mul contDiff_standardGaussian.continuous.norm).aestronglyMeasurable
  filter_upwards [] with x
  change ‖‖x‖ ^ n * ‖standardGaussian x‖‖ ≤ _
  rw [norm_standardGaussian, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _))]
  have he : Real.exp (-Real.pi * ‖x‖ ^ 2) =
      Real.exp (-(‖x‖ ^ 2)) * Real.exp (-(Real.pi - 1) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_sq_bound ‖x‖ n) (Real.exp_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourier_standardGaussian : 𝓕 (standardGaussian : E → ℂ) = standardGaussian := by
  funext x
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh := fourier_gaussian_innerProductSpace (V := E) (b := (Real.pi : ℂ))
    (by simpa using Real.pi_pos) x
  change 𝓕 (standardGaussian : E → ℂ) x = _ at hh
  rw [div_self hp, Complex.one_cpow, one_mul] at hh
  have he : -(Real.pi : ℂ) ^ 2 * ‖x‖ ^ 2 / Real.pi = -(Real.pi : ℂ) * ‖x‖ ^ 2 := by
    field_simp
  rw [he] at hh
  exact hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem standardGaussian_bounded_jets (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ N, ∀ x : E,
      ‖iteratedFDeriv ℝ n (standardGaussian : E → ℂ) x‖ ≤ C := by
  let c : ℕ → ℝ := fun n => ∫ y : E,
    ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) (standardGaussian : E → ℂ) y n‖
  have hc (n : ℕ) : 0 ≤ c n := integral_nonneg fun _ => norm_nonneg _
  refine ⟨∑ n ∈ Finset.range (N + 1), c n, Finset.sum_nonneg (fun n _ => hc n), ?_⟩
  intro n hn x
  have hd := iteratedFDeriv_fourier (N := (⊤ : ℕ∞))
    (fun n _ => integrable_gaussian_moment (E := E) n)
    contDiff_standardGaussian.continuous.aestronglyMeasurable (n := n) (by simp)
  rw [fourier_standardGaussian] at hd
  rw [hd]
  have hb : ‖𝓕 (fun y : E => VectorFourier.fourierPowSMulRight (innerSL ℝ)
      (standardGaussian : E → ℂ) y n) x‖ ≤ c n :=
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  exact hb.trans (Finset.single_le_sum (fun i _ => hc i)
    (Finset.mem_range.mpr (by omega)))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0278

noncomputable section WrapFile0279
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussian_scaled_composition_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : E → F, ContDiff ℝ ∞ ψ → ∀ B : ℝ, 1 ≤ B →
      ∀ scale : ℝ, 1 ≤ scale → ∀ n ≤ N, ∀ x : E,
      (∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
      ‖iteratedFDeriv ℝ n (fun y => standardGaussian (scale • ψ y)) x‖ ≤
        (n.factorial : ℝ) * C * B ^ n * scale ^ n := by
  obtain ⟨C, hC, hc⟩ := standardGaussian_bounded_jets (E := F) N
  refine ⟨C, hC, ?_⟩
  intro ψ hψ B hB scale hscale n hn x hx
  have hs : ContDiff ℝ ∞ (fun y => scale • ψ y) := hψ.const_smul scale
  have hb := norm_iteratedFDeriv_comp_le (contDiff_standardGaussian (E := F)) hs (by simp) x
    (fun j hj => hc j (hj.trans hn) _)
    (D := B * scale) (fun j hj hjn => ?_)
  · simpa only [Function.comp_def, mul_pow, mul_assoc] using hb
  · change ‖iteratedFDeriv ℝ j (scale • ψ) x‖ ≤ (B * scale) ^ j
    rw [iteratedFDeriv_const_smul_apply (hψ.of_le (by simp)).contDiffAt]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ scale)]
    have hBj : B ≤ B ^ j := le_self_pow₀ hB (by omega)
    have hscalej : scale ≤ scale ^ j := le_self_pow₀ hscale (by omega)
    calc
      scale * ‖iteratedFDeriv ℝ j ψ x‖ ≤ scale * B :=
        mul_le_mul_of_nonneg_left (hx j hj hjn) (by linarith)
      _ ≤ scale ^ j * B ^ j := mul_le_mul hscalej hBj (by linarith) (by positivity)
      _ = (B * scale) ^ j := by rw [mul_pow]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sqrt_pow_eq_half_rpow {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    Real.sqrt L ^ n = L ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL]
  congr 1
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussian_logarithmic_composition_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : E → F, ContDiff ℝ ∞ ψ → ∀ B : ℝ, 1 ≤ B →
      ∀ L : ℝ, 1 ≤ L → ∀ n ≤ N, ∀ x : E,
      (∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
      ‖iteratedFDeriv ℝ n (fun y => standardGaussian (Real.sqrt L • ψ y)) x‖ ≤
        (n.factorial : ℝ) * C * B ^ n * L ^ ((n : ℝ) / 2) := by
  obtain ⟨C, hC, hc⟩ := gaussian_scaled_composition_bound (E := E) (F := F) N
  refine ⟨C, hC, ?_⟩
  intro ψ hψ B hB L hL n hn x hx
  have hs : 1 ≤ Real.sqrt L := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  have hb := hc ψ hψ B hB (Real.sqrt L) hs n hn x hx
  rwa [sqrt_pow_eq_half_rpow (by linarith : 0 ≤ L)] at hb

end OAI.Analysis.PDE.Concentration
end
end WrapFile0279

noncomputable section WrapFile0280
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Metric
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_smooth_jets_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) {K : Set E} (hK : IsCompact K) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ N, ∀ x ∈ K, ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  have hb (n : ℕ) : ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ n f x‖ ≤ C :=
    hK.exists_bound_of_continuousOn (hf.continuous_iteratedFDeriv (by simp)).continuousOn
  choose A hA using hb
  refine ⟨∑ n ∈ Finset.range (N + 1), max 0 (A n),
    Finset.sum_nonneg (fun n _ => le_max_left _ _), ?_⟩
  intro n hn x hx
  exact ((hA n x hx).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (fun i _ => le_max_left _ _) (Finset.mem_range.mpr (by omega)))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def inverseStandardGaussian (x : F) : ℂ := Complex.exp ((Real.pi : ℂ) * ‖x‖ ^ 2)

omit [FiniteDimensional ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_inverseStandardGaussian : ContDiff ℝ ∞ (inverseStandardGaussian : F → ℂ) := by
  unfold inverseStandardGaussian
  have hnorm : ContDiff ℝ ∞ (fun x : F => (‖x‖ ^ 2 : ℝ)) := contDiff_norm_sq ℝ
  convert Complex.contDiff_exp.comp ((contDiff_const (c := (Real.pi : ℂ))).mul
    (Complex.ofRealCLM.contDiff.comp hnorm)) using 1
  simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_pow]

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussian_mul_inverse (x : F) : standardGaussian x * inverseStandardGaussian x = 1 := by
  rw [standardGaussian, inverseStandardGaussian, ← Complex.exp_add]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverse_gaussian_scaled_composition_bound (N : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : E → F, ContDiff ℝ ∞ ψ → ∀ B : ℝ, 1 ≤ B →
      ∀ scale : ℝ, 1 ≤ scale → ∀ n ≤ N, ∀ x : E, ‖scale • ψ x‖ ≤ R →
      (∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
      ‖iteratedFDeriv ℝ n (fun y => inverseStandardGaussian (scale • ψ y)) x‖ ≤
        (n.factorial : ℝ) * C * B ^ n * scale ^ n := by
  obtain ⟨C, hC, hc⟩ := compact_smooth_jets_bound
    (contDiff_inverseStandardGaussian (F := F)) (isCompact_closedBall (0 : F) R) N
  refine ⟨C, hC, ?_⟩
  intro ψ hψ B hB scale hscale n hn x hR hx
  have hs : ContDiff ℝ ∞ (fun y => scale • ψ y) := hψ.const_smul scale
  have hb := norm_iteratedFDeriv_comp_le contDiff_inverseStandardGaussian hs (by simp) x
    (fun j hj => hc j (hj.trans hn) _ (by simpa only [mem_closedBall, dist_zero_right] using hR))
    (D := B * scale) (fun j hj hjn => ?_)
  · simpa only [Function.comp_def, mul_pow, mul_assoc] using hb
  · change ‖iteratedFDeriv ℝ j (scale • ψ) x‖ ≤ (B * scale) ^ j
    rw [iteratedFDeriv_const_smul_apply (hψ.of_le (by simp)).contDiffAt]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ scale)]
    have hBj : B ≤ B ^ j := le_self_pow₀ hB (by omega)
    have hscalej : scale ≤ scale ^ j := le_self_pow₀ hscale (by omega)
    calc
      scale * ‖iteratedFDeriv ℝ j ψ x‖ ≤ scale * B :=
        mul_le_mul_of_nonneg_left (hx j hj hjn) (by linarith)
      _ ≤ scale ^ j * B ^ j := mul_le_mul hscalej hBj (by linarith) (by positivity)
      _ = (B * scale) ^ j := by rw [mul_pow]; ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0280

noncomputable section WrapFile0281
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set
open scoped ContDiff

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_iteratedFDeriv_partial_le {f : P × E → F} (hf : ContDiff ℝ ∞ f)
    (p : P) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f (p, y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (p, x)‖ := by
  let L : E →L[ℝ] P × E := ContinuousLinearMap.inr ℝ P E
  have ht : ContDiff ℝ ∞ (fun y : P × E => f ((p, 0) + y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have he : (fun y => f (p, y)) = (fun y : P × E => f ((p, 0) + y)) ∘ L := by
    ext y
    simp [L]
  rw [he, L.iteratedFDeriv_comp_right ht x (by simp), iteratedFDeriv_comp_add_left]
  have hb := (iteratedFDeriv ℝ n f ((p, 0) + L x)).norm_compContinuousLinearMap_le (fun _ => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  have hn : ‖L‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg L) (ContinuousLinearMap.norm_inr_le_one ℝ P E)
  have hh := hb.trans (mul_le_of_le_one_right (norm_nonneg _) hn)
  simpa [L] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_family_spatial_jets {f : P × E → F} (hf : ContDiff ℝ ∞ f)
    {K : Set P} {S : Set E} (hK : IsCompact K) (hS : IsCompact S) (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p ∈ K, ∀ x ∈ S, ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n (fun y => f (p, y)) x‖ ≤ B := by
  obtain ⟨C, hC, hc⟩ := compact_smooth_jets_bound hf (hK.prod hS) N
  refine ⟨C + 1, by linarith, ?_⟩
  intro p hp x hx n hn
  exact (norm_iteratedFDeriv_partial_le hf p x n).trans ((hc n hn _ ⟨hp, hx⟩).trans (by linarith))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0281

noncomputable section WrapFile0061
namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set intervalIntegral
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem primitive_power {p : ℝ} (hp : 0 < p) (b : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..b, p * t ^ (p - 1)) = b ^ p := by
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < p - 1))]
  simp only [sub_add_cancel, Real.zero_rpow (ne_of_gt hp), sub_zero]
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_power_layercake {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) =
      ∫⁻ t in Ioi (0 : ℝ), μ {x | t < f x} *
        ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
  have h := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Filter.Eventually.of_forall hfn) hf.aemeasurable
    (g := fun t : ℝ => p * t ^ (p - 1))
    (fun t ht => (intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul p)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg hp.le (Real.rpow_nonneg ht.le _))
  simp_rw [primitive_power hp] at h
  calc
    _ = ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ := by
      apply lintegral_congr; intro x
      exact ENNReal.ofReal_rpow_of_nonneg (hfn x) hp.le
    _ = _ := h.trans (lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_rpow_of_pos ht]
      exact (mul_assoc _ _ _).symm))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_power_Ioo {b q : ℝ} (hb : 0 ≤ b) (hq : -1 < q) :
    (∫⁻ t : ℝ in Ioo 0 b, ENNReal.ofReal t ^ q) =
      ENNReal.ofReal (b ^ (q + 1) / (q + 1)) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ q) (Ioo 0 b) :=
    (intervalIntegrable_rpow' hq (a := 0) (b := b)).1.mono_set Ioo_subset_Ioc_self
  have hn : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 b), 0 ≤ t ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le _
  calc
    _ = ∫⁻ t : ℝ in Ioo 0 b, ENNReal.ofReal (t ^ q) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ENNReal.ofReal_rpow_of_pos ht.1
    _ = ENNReal.ofReal (∫ t : ℝ in Ioo 0 b, t ^ q) := (ofReal_integral_eq_lintegral_ofReal hi hn).symm
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
        integral_rpow (Or.inl hq)]
      simp [Real.zero_rpow (by linarith : q + 1 ≠ 0)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_weighted_tail {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {q : ℝ} (hq : -1 < q) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ q) =
      ENNReal.ofReal (1 / (q + 1)) * ∫⁻ x, ENNReal.ofReal (f x) ^ (q + 2) ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | z.2 < f z.1}.indicator
    (fun z => ENNReal.ofReal (f z.1) * ENNReal.ofReal z.2 ^ q)
  have hF : Measurable F :=
    ((hf.comp measurable_fst).ennreal_ofReal.mul
      (measurable_snd.ennreal_ofReal.pow_const q)).indicator
      (measurableSet_lt measurable_snd (hf.comp measurable_fst))
  have hleft (t : ℝ) : (∫⁻ x, F (x, t) ∂μ) =
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ q := by
    change (∫⁻ x, {x | t < f x}.indicator
      (fun x => ENNReal.ofReal (f x) * ENNReal.ofReal t ^ q) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hf),
      lintegral_mul_const _ hf.ennreal_ofReal]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x, t)) =
      ENNReal.ofReal (1 / (q + 1)) * ENNReal.ofReal (f x) ^ (q + 2) := by
    change (∫⁻ t in Ioi (0 : ℝ), (Iio (f x)).indicator
      (fun t => ENNReal.ofReal (f x) * ENNReal.ofReal t ^ q) t) = _
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm (Iio (f x)), Ioi_inter_Iio,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_power_Ioo (hfn x) hq]
    have hq1 : 0 < q + 1 := by linarith
    have hq2 : 0 ≤ q + 2 := by linarith
    rw [ENNReal.ofReal_div_of_pos hq1, ← ENNReal.ofReal_rpow_of_nonneg (hfn x) hq1.le,
      ENNReal.ofReal_div_of_pos hq1, ENNReal.ofReal_one]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have he : ENNReal.ofReal (f x) ^ (q + 2) =
        ENNReal.ofReal (f x) ^ (q + 1) * ENNReal.ofReal (f x) := by
      simpa only [show q + 1 + 1 = q + 2 by ring, ENNReal.rpow_one] using
        (ENNReal.rpow_add_of_nonneg (x := ENNReal.ofReal (f x))
          (q + 1) 1 hq1.le zero_le_one)
    rw [he, one_mul]
    ac_rfl
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x, t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x, t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => F (x, t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem power_moment_le_of_truncated_weak_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {u f : X → ℝ} (hu : Measurable u) (hf : Measurable f)
    (hun : ∀ x, 0 ≤ u x) (hfn : ∀ x, 0 ≤ f x)
    {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    (hweak : ∀ t > 0, μ {x | t < u x} ≤
      ENNReal.ofReal C / ENNReal.ofReal t *
        ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) ≤
      ENNReal.ofReal (C * p / (p - 1)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), μ {x | t < u x} *
        ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) :=
      lintegral_power_layercake μ hu hun hp0
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal C * ENNReal.ofReal p) *
        ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) *
          ENNReal.ofReal t ^ (p - 2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have he : ENNReal.ofReal t ^ (p - 2) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t := by
        simpa only [show p - 1 - 1 = p - 2 by ring, ENNReal.rpow_one] using
          ENNReal.rpow_sub (x := ENNReal.ofReal t) (p - 1) 1
            (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
      calc
        _ ≤ (ENNReal.ofReal C / ENNReal.ofReal t *
              ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) *
              ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) :=
          by gcongr; exact hweak t ht
        _ = _ := by rw [he]; simp only [div_eq_mul_inv]; ac_rfl
    _ = (ENNReal.ofReal C * ENNReal.ofReal p) *
        (ENNReal.ofReal (1 / (p - 1)) *
          ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        lintegral_weighted_tail μ hf hfn (by linarith : -1 < p - 2)]
      simp only [show p - 2 + 1 = p - 1 by ring, show p - 2 + 2 = p by ring]
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC,
        ← ENNReal.ofReal_mul (mul_nonneg hC hp0.le)]
      congr 2
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measure_ball_union_le_of_integral
    {X I : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (s : Set I) (c : I → X) (r : I → ℝ)
    (R : ℝ) (hr0 : ∀ i ∈ s, 0 < r i) (hrR : ∀ i ∈ s, r i ≤ R)
    {D a : ℝ≥0∞}
    (hdbl : ∀ i ∈ s, μ (Metric.ball (c i) (5 * r i)) ≤ D * μ (Metric.ball (c i) (r i)))
    (havg : ∀ i ∈ s, μ (Metric.ball (c i) (r i)) ≤
      a * ∫⁻ x in Metric.ball (c i) (r i), f x ∂μ) :
    μ (⋃ i ∈ s, Metric.ball (c i) (r i)) ≤ D * a * ∫⁻ x, f x ∂μ := by
  obtain ⟨u, hus, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      s c r R hrR 5 (by norm_num)
  have huc : u.Countable := hdisj.countable_of_isOpen
    (fun i hi => Metric.isOpen_ball)
    (fun i hi => ⟨c i, Metric.mem_ball_self (hr0 i (hus hi))⟩)
  let : Countable u := huc.to_subtype
  have hsub : (⋃ i ∈ s, Metric.ball (c i) (r i)) ⊆
      ⋃ i : u, Metric.ball (c i) (5 * r i) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, hj, hij⟩ := hcover i hi
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hij hxi⟩
  calc
    _ ≤ μ (⋃ i : u, Metric.ball (c i) (5 * r i)) := measure_mono hsub
    _ ≤ ∑' i : u, μ (Metric.ball (c i) (5 * r i)) := measure_iUnion_le _
    _ ≤ ∑' i : u, D * (a * ∫⁻ x in Metric.ball (c i) (r i), f x ∂μ) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply (hdbl i (hus i.property)).trans
      gcongr
      exact havg i (hus i.property)
    _ = D * a * (∑' i : u, ∫⁻ x in Metric.ball (c i) (r i), f x ∂μ) := by
      simp_rw [← mul_assoc]
      exact ENNReal.tsum_mul_left
    _ = D * a * ∫⁻ x in ⋃ i : u, Metric.ball (c i) (r i), f x ∂μ := by
      rw [lintegral_iUnion (fun i => Metric.isOpen_ball.measurableSet) (hdisj.subtype _ _) f]
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measure_ball_union_le_of_integral_unbounded
    {X I : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (s : Set I) (c : I → X) (r : I → ℝ)
    (hr0 : ∀ i ∈ s, 0 < r i) {D a : ℝ≥0∞}
    (hdbl : ∀ i ∈ s, μ (Metric.ball (c i) (5 * r i)) ≤ D * μ (Metric.ball (c i) (r i)))
    (havg : ∀ i ∈ s, μ (Metric.ball (c i) (r i)) ≤
      a * ∫⁻ x in Metric.ball (c i) (r i), f x ∂μ) :
    μ (⋃ i ∈ s, Metric.ball (c i) (r i)) ≤ D * a * ∫⁻ x, f x ∂μ := by
  let U : ℕ → Set X := fun N => ⋃ i ∈ {i ∈ s | r i ≤ (N : ℝ)}, Metric.ball (c i) (r i)
  have hmono : Monotone U := by
    intro N M hNM
    apply iUnion₂_mono'
    intro i hi
    exact ⟨i, ⟨hi.1, hi.2.trans (by exact_mod_cast hNM)⟩, Subset.rfl⟩
  have hU : (⋃ i ∈ s, Metric.ball (c i) (r i)) = ⋃ N, U N := by
    ext x
    simp only [U, mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, hxi⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (r i)
      exact ⟨N, i, ⟨hi, hN⟩, hxi⟩
    · rintro ⟨N, i, ⟨hi, hN⟩, hxi⟩
      exact ⟨i, hi, hxi⟩
  rw [hU, hmono.measure_iUnion]
  apply iSup_le
  intro N
  exact measure_ball_union_le_of_integral μ f {i ∈ s | r i ≤ (N : ℝ)} c r N
    (fun i hi => hr0 i hi.1) (fun i hi => hi.2)
    (fun i hi => hdbl i hi.1) (fun i hi => havg i hi.1)

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0061

noncomputable section WrapFile0068
namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem power_moment_le_of_superlevel_add {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u v w : X → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (hun : ∀ x, 0 ≤ u x) (hvn : ∀ x, 0 ≤ v x) (hwn : ∀ x, 0 ≤ w x)
    {p : ℝ} (hp : 0 < p) (c : ℝ≥0∞)
    (h : ∀ t > 0, μ {x | t < u x} ≤ μ {x | t < v x} + c * μ {x | t < w x}) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (v x) ^ p ∂μ) +
        c * ∫⁻ x, ENNReal.ofReal (w x) ^ p ∂μ := by
  have hm (f : X → ℝ) : Measurable (fun t : ℝ => μ {x | t < f x} *
      ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1)) := by
    have hmono : Antitone (fun t : ℝ => μ {x | t < f x}) :=
      fun _ _ hst => measure_mono (fun _ hx => lt_of_le_of_lt hst hx)
    exact (hmono.measurable.mul measurable_const).mul
      (measurable_id.ennreal_ofReal.pow_const _)
  rw [lintegral_power_layercake μ hu hun hp,
    lintegral_power_layercake μ hv hvn hp, lintegral_power_layercake μ hw hwn hp]
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (μ {x | t < v x} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1)) + c *
        (μ {x | t < w x} * ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      calc
        _ ≤ (μ {x | t < v x} + c * μ {x | t < w x}) *
            ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
          gcongr
          exact h t ht
        _ = _ := by ring
    _ = _ := by rw [lintegral_add_left (hm v), lintegral_const_mul c (hm w)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ennreal_absorb {U V : ℝ≥0∞} {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hU : U < ∞)
    (h : U ≤ V + ENNReal.ofReal θ * U) :
    U ≤ ENNReal.ofReal (1 / (1 - θ)) * V := by
  have hs : 0 < 1 - θ := sub_pos.mpr hθ1
  have hc : 0 < (1 : ℝ) / (1 - θ) := div_pos zero_lt_one hs
  by_cases hV : V = ∞
  · rw [hV, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)]
    exact le_top
  have hmul : ENNReal.ofReal θ * U ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU.ne
  have hr := (ENNReal.toReal_le_toReal hU.ne (ENNReal.add_ne_top.mpr ⟨hV, hmul⟩)).mpr h
  rw [ENNReal.toReal_add hV hmul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ] at hr
  apply (ENNReal.toReal_le_toReal hU.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  calc
    U.toReal ≤ V.toReal / (1 - θ) := (le_div_iff₀ hs).mpr (by nlinarith)
    _ = (1 / (1 - θ)) * V.toReal := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem power_moment_le_of_good_lambda {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hun : ∀ x, 0 ≤ u x) (hvn : ∀ x, 0 ≤ v x)
    {p a η : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hsmall : η * a ^ p < 1)
    (hfin : (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) < ∞)
    (hgood : ∀ t > 0, μ {x | t < u x} ≤ μ {x | t < v x} +
      ENNReal.ofReal η * μ {x | t < a * u x}) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) ≤
      ENNReal.ofReal (1 / (1 - η * a ^ p)) *
        ∫⁻ x, ENNReal.ofReal (v x) ^ p ∂μ := by
  have hscale : (∫⁻ x, ENNReal.ofReal (a * u x) ^ p ∂μ) =
      ENNReal.ofReal (a ^ p) * ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ := by
    simp_rw [ENNReal.ofReal_mul ha, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg ha hp.le]
    exact lintegral_const_mul _ (hu.ennreal_ofReal.pow_const p)
  have h := power_moment_le_of_superlevel_add μ hu hv (hu.const_mul a)
    hun hvn (fun x => mul_nonneg ha (hun x)) hp (ENNReal.ofReal η) hgood
  rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul hη] at h
  exact ennreal_absorb (mul_nonneg hη (Real.rpow_nonneg ha _)) hsmall hfin h

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0068

noncomputable section WrapFile0062
namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set Metric
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def ballAverage (μ : Measure X) (f : X → ℝ≥0∞) (z : X × ℝ) : ℝ≥0∞ :=
  (∫⁻ y in ball z.1 z.2, f y ∂μ) / μ (ball z.1 z.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def ballMaximal (μ : Measure X) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ z : X × ℝ, ⨆ (_ : x ∈ ball z.1 z.2), ballAverage μ f z

omit [BorelSpace X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballMaximal_superlevel (μ : Measure X) (f : X → ℝ≥0∞) (t : ℝ≥0∞) :
    {x | t < ballMaximal μ f x} =
      ⋃ z ∈ {z : X × ℝ | 0 < z.2 ∧ t < ballAverage μ f z}, ball z.1 z.2 := by
  ext x
  simp only [Set.mem_ofPred_eq, ballMaximal, lt_iSup_iff, mem_iUnion]
  constructor
  · rintro ⟨z, hx, hz⟩
    exact ⟨z, ⟨nonempty_ball.mp ⟨x, hx⟩, hz⟩, hx⟩
  · rintro ⟨z, ⟨hr, hz⟩, hx⟩
    exact ⟨z, hx, hz⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_ballMaximal (μ : Measure X) (f : X → ℝ≥0∞) :
    Measurable (ballMaximal μ f) := by
  apply measurable_of_Ioi
  intro t
  change MeasurableSet {x | t < ballMaximal μ f x}
  rw [ballMaximal_superlevel]
  exact (isOpen_iUnion fun z => isOpen_iUnion fun hz => isOpen_ball).measurableSet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballMaximal_weak [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) {D : ℝ≥0∞}
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ D * μ (ball x r))
    {t : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞) :
    μ {x | t < ballMaximal μ f x} ≤ D * t⁻¹ * ∫⁻ x, f x ∂μ := by
  rw [ballMaximal_superlevel]
  apply measure_ball_union_le_of_integral_unbounded μ f
    {z : X × ℝ | 0 < z.2 ∧ t < ballAverage μ f z} Prod.fst Prod.snd
    (fun z hz => hz.1) (fun z hz => hdbl z.1 z.2 hz.1)
  intro z hz
  have hb := hball z.1 z.2 hz.1
  have hi : t * μ (ball z.1 z.2) < ∫⁻ y in ball z.1 z.2, f y ∂μ :=
    (ENNReal.lt_div_iff_mul_lt (.inl hb.1) (.inl hb.2)).mp hz.2
  rw [mul_comm t⁻¹, ← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (.inl ht0) (.inl httop)).mpr
  simpa only [mul_comm] using hi.le

omit [BorelSpace X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballMaximal_mono (μ : Measure X) {f g : X → ℝ≥0∞} (hfg : f ≤ g) :
    ballMaximal μ f ≤ ballMaximal μ g := by
  intro x
  apply iSup_le
  intro z
  apply iSup_le
  intro hx
  apply le_iSup_of_le z
  apply le_iSup_of_le hx
  exact ENNReal.div_le_div_right (lintegral_mono hfg) _

omit [BorelSpace X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballMaximal_add_le (μ : Measure X) {f g : X → ℝ≥0∞}
    (hf : Measurable f) (_ : Measurable g) (x : X) :
    ballMaximal μ (fun y => f y + g y) x ≤ ballMaximal μ f x + ballMaximal μ g x := by
  apply iSup_le
  intro z
  apply iSup_le
  intro hx
  change ((∫⁻ y in ball z.1 z.2, f y + g y ∂μ) / μ (ball z.1 z.2)) ≤ _
  rw [lintegral_add_left hf, ENNReal.add_div]
  exact add_le_add (le_iSup_of_le z (le_iSup_of_le hx le_rfl))
    (le_iSup_of_le z (le_iSup_of_le hx le_rfl))

omit [BorelSpace X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballMaximal_const_le (μ : Measure X) (a : ℝ≥0∞)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞) (x : X) :
    ballMaximal μ (fun _ => a) x ≤ a := by
  apply iSup_le
  intro z
  apply iSup_le
  intro hx
  have hb := hball z.1 z.2 (nonempty_ball.mp ⟨x, hx⟩)
  simp only [ballAverage, setLIntegral_const]
  rw [mul_div_assoc, ENNReal.div_self hb.1 hb.2, mul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballMaximal_truncated_weak [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) {D : ℝ≥0∞}
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ D * μ (ball x r))
    {t : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞) :
    μ {x | t + t < ballMaximal μ f x} ≤
      D * t⁻¹ * ∫⁻ x in {x | t < f x}, f x ∂μ := by
  let g := {x | t < f x}.indicator f
  have hg : Measurable g := hf.indicator (measurableSet_lt measurable_const hf)
  have hfg : f ≤ fun x => t + g x := by
    intro x
    by_cases hx : t < f x
    · simp only [g, Set.indicator, Set.mem_ofPred_eq, ite_eq_left hx]
      exact le_add_left le_rfl
    · simp only [g, Set.indicator, Set.mem_ofPred_eq, ite_eq_right hx, add_zero]
      exact le_of_not_gt hx
  have hsub : {x | t + t < ballMaximal μ f x} ⊆ {x | t < ballMaximal μ g x} := by
    intro x hx
    have h := (ballMaximal_mono μ hfg x).trans
      (ballMaximal_add_le μ measurable_const hg x)
    have hbound : ballMaximal μ f x ≤ t + ballMaximal μ g x :=
      h.trans (add_le_add (ballMaximal_const_le μ t hball x) le_rfl)
    by_contra hnot
    exact (not_lt_of_ge (hbound.trans (add_le_add le_rfl (le_of_not_gt hnot)))) hx
  have hw := (measure_mono hsub).trans (ballMaximal_weak μ g hball hdbl ht0 httop)
  simpa only [g, lintegral_indicator (measurableSet_lt measurable_const hf)] using hw

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballMaximal_strong_scaled [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p D : ℝ} (hp : 1 < p) (hD : 0 ≤ D)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ ENNReal.ofReal D * μ (ball x r)) :
    (∫⁻ x, (ballMaximal μ (fun y => ENNReal.ofReal (f y)) x / 2) ^ p ∂μ) ≤
      ENNReal.ofReal (D * p / (p - 1)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let M := ballMaximal μ (fun y => ENNReal.ofReal (f y))
  let U : ℕ → X → ℝ≥0∞ := fun N x => min (M x / 2) N
  have hp0 : 0 < p := by linarith
  have hM : Measurable M := measurable_ballMaximal μ _
  have hU (N : ℕ) : Measurable (U N) := (hM.div_const 2).min measurable_const
  have hUtop (N : ℕ) (x : X) : U N x ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (by simp))
  have hN (N : ℕ) : (∫⁻ x, U N x ^ p ∂μ) ≤
      ENNReal.ofReal (D * p / (p - 1)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
    have hu : Measurable (fun x => (U N x).toReal) := (hU N).ennreal_toReal
    have hw (t : ℝ) (ht : 0 < t) : μ {x | t < (U N x).toReal} ≤
        ENNReal.ofReal D / ENNReal.ofReal t *
          ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ := by
      have hsub : {x | t < (U N x).toReal} ⊆
          {x | ENNReal.ofReal t + ENNReal.ofReal t < M x} := by
        intro x hx
        have htU : ENNReal.ofReal t < U N x := by
          rw [← ENNReal.ofReal_toReal (hUtop N x)]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr hx
        have htM := htU.trans_le (min_le_left (M x / 2) (N : ℝ≥0∞))
        have htM' := (ENNReal.lt_div_iff_mul_lt
          (b := (2 : ℝ≥0∞)) (Or.inl (by norm_num)) (Or.inl (by norm_num))).mp htM
        change ENNReal.ofReal t + ENNReal.ofReal t < M x
        simpa only [mul_two] using htM'
      have hw' := (measure_mono hsub).trans
        (ballMaximal_truncated_weak μ hf.ennreal_ofReal hball hdbl
          (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top)
      have hs : {x | ENNReal.ofReal t < ENNReal.ofReal (f x)} = {x | t < f x} := by
        ext x
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le
      simpa only [hs, div_eq_mul_inv] using hw'
    have h := power_moment_le_of_truncated_weak_bound μ hu hf
      (fun x => ENNReal.toReal_nonneg) hfn hp hD hw
    simpa only [ENNReal.ofReal_toReal (hUtop N _)] using h
  have hlim (x : X) : (⨆ N, U N x ^ p) = (M x / 2) ^ p := by
    have hh := (ENNReal.orderIsoRpow p hp0).map_iSup (fun N => U N x)
    change (⨆ N, U N x) ^ p = ⨆ N, U N x ^ p at hh
    rw [← hh]
    change (⨆ N : ℕ, (M x / 2) ⊓ (N : ℝ≥0∞)) ^ p = _
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  calc
    _ = ∫⁻ x, ⨆ N, U N x ^ p ∂μ := by simp_rw [hlim]; rfl
    _ = ⨆ N, ∫⁻ x, U N x ^ p ∂μ := by
      apply lintegral_iSup (fun N => (hU N).pow_const p)
      intro N K hNK x
      apply ENNReal.rpow_le_rpow _ hp0.le
      exact min_le_min le_rfl (by exact_mod_cast hNK)
    _ ≤ _ := iSup_le hN

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballMaximal_strong_moment [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p D : ℝ} (hp : 1 < p) (hD : 0 ≤ D)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ ENNReal.ofReal D * μ (ball x r)) :
    (∫⁻ x, ballMaximal μ (fun y => ENNReal.ofReal (f y)) x ^ p ∂μ) ≤
      (2 : ℝ≥0∞) ^ p * ENNReal.ofReal (D * p / (p - 1)) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp0 : 0 ≤ p := by linarith
  have he (a : ℝ≥0∞) : a ^ p = (2 : ℝ≥0∞) ^ p * (a / 2) ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0,
      ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  conv_lhs => arg 2; ext x; rw [he]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 (by norm_num))]
  have h := ballMaximal_strong_scaled μ hf hfn hp hD hball hdbl
  calc
    _ ≤ (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal (D * p / (p - 1)) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_ballMaximal_le [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p D : ℝ} (hp : 1 < p) (hD : 0 ≤ D)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ ENNReal.ofReal D * μ (ball x r)) :
    eLpNorm (ballMaximal μ (fun y => ENNReal.ofReal (f y))) (ENNReal.ofReal p) μ ≤
      (2 * ENNReal.ofReal (D * p / (p - 1)) ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
      (measurable_ballMaximal μ _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable]
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hp0.le]
  simp_rw [Real.enorm_eq_ofReal (hfn _)]
  have h := ENNReal.rpow_le_rpow (ballMaximal_strong_moment μ hf hfn hp hD hball hdbl) hq
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq,
    ← ENNReal.rpow_mul, show p * (1 / p) = 1 by field_simp, ENNReal.rpow_one] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_ballMaximal [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p D : ℝ} (hp : 1 < p) (hD : 0 ≤ D)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ ENNReal.ofReal D * μ (ball x r))
    (hfp : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (ballMaximal μ (fun y => ENNReal.ofReal (f y))) (ENNReal.ofReal p) μ := by
  apply (eLpNorm_ballMaximal_le μ hf hfn hp hD hball hdbl).trans_lt
  apply ENNReal.mul_lt_top _ hfp
  have hq : 0 ≤ 1 / p := by positivity
  exact ENNReal.mul_lt_top (by norm_num)
    (ENNReal.rpow_lt_top_of_nonneg hq ENNReal.ofReal_ne_top)

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0062

noncomputable section WrapFile0257
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_power_Ici {b q : ℝ} (hb : 0 < b) (hq : q < -1) :
    (∫⁻ t : ℝ in Ici b, ENNReal.ofReal t ^ q) =
      ENNReal.ofReal (b ^ (q + 1) / (-q - 1)) := by
  rw [← restrict_Ioi_eq_restrict_Ici]
  have hi := integrableOn_Ioi_rpow_of_lt hq hb
  calc
    _ = ∫⁻ t : ℝ in Ioi b, ENNReal.ofReal (t ^ q) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact ENNReal.ofReal_rpow_of_pos (hb.trans ht)
    _ = ENNReal.ofReal (∫ t : ℝ in Ioi b, t ^ q) :=
      (ofReal_integral_eq_lintegral_ofReal hi (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (hb.trans ht).le _)).symm
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt hq hb]
      congr 1
      rw [show -q - 1 = -(q + 1) by ring, div_neg, neg_div]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_weighted_head_square {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) *
        ENNReal.ofReal t ^ (p - 3)) =
      ENNReal.ofReal (1 / (2 - p)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | f z.1 ≤ z.2}.indicator
    (fun z ↦ ENNReal.ofReal (f z.1) ^ (2 : ℝ) * ENNReal.ofReal z.2 ^ (p - 3))
  have hF : Measurable F :=
    (((hf.comp measurable_fst).ennreal_ofReal.pow_const (2 : ℝ)).mul
      (measurable_snd.ennreal_ofReal.pow_const (p - 3))).indicator
      (measurableSet_le (hf.comp measurable_fst) measurable_snd)
  have hleft (t : ℝ) : (∫⁻ x, F (x, t) ∂μ) =
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) *
        ENNReal.ofReal t ^ (p - 3) := by
    change (∫⁻ x, {x | f x ≤ t}.indicator
      (fun x ↦ ENNReal.ofReal (f x) ^ (2 : ℝ) * ENNReal.ofReal t ^ (p - 3)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_le hf measurable_const),
      lintegral_mul_const _ (hf.ennreal_ofReal.pow_const (2 : ℝ))]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x, t)) =
      ENNReal.ofReal (1 / (2 - p)) * ENNReal.ofReal (f x) ^ p := by
    by_cases hx0 : f x = 0
    · simp [F, Set.indicator_apply, hx0, show 0 < p by linarith]
    have hx : 0 < f x := lt_of_le_of_ne (hfn x) (Ne.symm hx0)
    change (∫⁻ t in Ioi (0 : ℝ), (Ici (f x)).indicator
      (fun t ↦ ENNReal.ofReal (f x) ^ (2 : ℝ) * ENNReal.ofReal t ^ (p - 3)) t) = _
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (by intro t ht; exact hx.trans_le ht),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
      lintegral_power_Ici hx (by linarith)]
    have hd : 0 < 2 - p := by linarith
    simp only [show p - 3 + 1 = p - 2 by ring, show -(p - 3) - 1 = 2 - p by ring]
    rw [ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_rpow_of_pos hx,
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_one]
    have he : ENNReal.ofReal (f x) ^ (2 : ℝ) * ENNReal.ofReal (f x) ^ (p - 2) =
        ENNReal.ofReal (f x) ^ p := by
      rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hx) ENNReal.ofReal_ne_top]
      congr 1
      ring
    simp only [div_eq_mul_inv, one_mul]
    rw [← mul_assoc, he, mul_comm]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x, t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x, t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t ↦ F (x, t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const p)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0257

noncomputable section WrapFile0258
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_tailMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    Measurable (fun t : ℝ ↦ ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ a ∂μ) := by
  let F : ℝ × X → ℝ≥0∞ := {z | z.1 < f z.2}.indicator
    (fun z ↦ ENNReal.ofReal (f z.2) ^ a)
  have hF : Measurable F := ((hf.comp measurable_snd).ennreal_ofReal.pow_const a).indicator
    (measurableSet_lt measurable_fst (hf.comp measurable_snd))
  have h := hF.lintegral_prod_right' (ν := μ)
  convert h using 1
  funext t
  change _ = ∫⁻ x, {x | t < f x}.indicator (fun x ↦ ENNReal.ofReal (f x) ^ a) x ∂μ
  rw [lintegral_indicator (measurableSet_lt measurable_const hf)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_headMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    Measurable (fun t : ℝ ↦ ∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ a ∂μ) := by
  let F : ℝ × X → ℝ≥0∞ := {z | f z.2 ≤ z.1}.indicator
    (fun z ↦ ENNReal.ofReal (f z.2) ^ a)
  have hF : Measurable F := ((hf.comp measurable_snd).ennreal_ofReal.pow_const a).indicator
    (measurableSet_le (hf.comp measurable_snd) measurable_fst)
  have h := hF.lintegral_prod_right' (ν := μ)
  convert h using 1
  funext t
  change _ = ∫⁻ x, {x | f x ≤ t}.indicator (fun x ↦ ENNReal.ofReal (f x) ^ a) x ∂μ
  rw [lintegral_indicator (measurableSet_le hf measurable_const)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem power_moment_le_of_two_truncations
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    {f : X → ℝ} {u : Y → ℝ} (hf : Measurable f) (hu : Measurable u)
    (hfn : ∀ x, 0 ≤ f x) (hun : ∀ y, 0 ≤ u y)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {A B : ℝ≥0∞}
    (hweak : ∀ t > 0, ν {y | t < u y} ≤
      A / ENNReal.ofReal t * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) +
      B / ENNReal.ofReal t ^ (2 : ℝ) *
        (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ)) :
    (∫⁻ y, ENNReal.ofReal (u y) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have htail : Measurable (fun t : ℝ ↦
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ (p - 2)) := by
    convert (measurable_tailMoment μ hf 1).mul
      (measurable_id.ennreal_ofReal.pow_const (p - 2)) using 1
    funext t
    simp only [Pi.mul_apply, ENNReal.rpow_one, id_eq]
  have hhead : Measurable (fun t : ℝ ↦
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) * ENNReal.ofReal t ^ (p - 3)) := by
    convert (measurable_headMoment μ hf 2).mul
      (measurable_id.ennreal_ofReal.pow_const (p - 3)) using 1
    funext t
    rfl
  have hAtail : Measurable (fun t : ℝ ↦ (A * ENNReal.ofReal p) *
      ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ (p - 2))) := by
    convert (measurable_const (a := A * ENNReal.ofReal p)).mul htail using 1
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | t < u y} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1) := OAI.Analysis.Fourier.SquareFunction.lintegral_power_layercake ν hu hun hp0
    _ ≤ ∫⁻ t in Ioi (0 : ℝ),
        (A * ENNReal.ofReal p) *
          ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ (p - 2)) +
        (B * ENNReal.ofReal p) *
          ((∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) * ENNReal.ofReal t ^ (p - 3)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 := ENNReal.ofReal_ne_zero_iff.mpr ht
      have he1 : ENNReal.ofReal t ^ (p - 2) = ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t := by
        simpa only [show p - 1 - 1 = p - 2 by ring, ENNReal.rpow_one] using
          ENNReal.rpow_sub (x := ENNReal.ofReal t) (p - 1) 1 ht0 ENNReal.ofReal_ne_top
      have he2 : ENNReal.ofReal t ^ (p - 3) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t ^ (2 : ℝ) := by
        simpa only [show p - 1 - 2 = p - 3 by ring] using
          ENNReal.rpow_sub (x := ENNReal.ofReal t) (p - 1) 2 ht0 ENNReal.ofReal_ne_top
      calc
        _ ≤ (A / ENNReal.ofReal t * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) +
            B / ENNReal.ofReal t ^ (2 : ℝ) *
              (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ)) *
            ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by gcongr; exact hweak t ht
        _ = _ := by
          rw [he1, he2]
          simp only [div_eq_mul_inv]
          ring
    _ = (A * ENNReal.ofReal p) * (ENNReal.ofReal (1 / (p - 1)) *
          ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) +
        (B * ENNReal.ofReal p) * (ENNReal.ofReal (1 / (2 - p)) *
          ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) := by
      rw [lintegral_add_left hAtail,
        lintegral_const_mul _ htail, lintegral_const_mul _ hhead,
        OAI.Analysis.Fourier.SquareFunction.lintegral_weighted_tail μ hf hfn (by linarith : -1 < p - 2),
        lintegral_weighted_head_square μ hf hfn hp hp2]
      simp only [show p - 2 + 1 = p - 1 by ring, show p - 2 + 2 = p by ring]
    _ = _ := by
      have h1 : ENNReal.ofReal p * ENNReal.ofReal (1 / (p - 1)) = ENNReal.ofReal (p / (p - 1)) := by
        rw [← ENNReal.ofReal_mul hp0.le]
        congr 1
        ring
      have h2 : ENNReal.ofReal p * ENNReal.ofReal (1 / (2 - p)) = ENNReal.ofReal (p / (2 - p)) := by
        rw [← ENNReal.ofReal_mul hp0.le]
        congr 1
        ring
      simp only [← mul_assoc, add_mul]
      rw [mul_assoc A (ENNReal.ofReal p) (ENNReal.ofReal (1 / (p - 1))), h1,
        mul_assoc B (ENNReal.ofReal p) (ENNReal.ofReal (1 / (2 - p))), h2]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0258

noncomputable section WrapFile0259
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_tail_power {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1)) =
      ENNReal.ofReal (1 / (p - q)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | z.2 < f z.1}.indicator
    (fun z => ENNReal.ofReal (f z.1) ^ q * ENNReal.ofReal z.2 ^ (p - q - 1))
  have hF : Measurable F :=
    (((hf.comp measurable_fst).ennreal_ofReal.pow_const q).mul
      (measurable_snd.ennreal_ofReal.pow_const (p - q - 1))).indicator
      (measurableSet_lt measurable_snd (hf.comp measurable_fst))
  have hleft (t : ℝ) : (∫⁻ x, F (x,t) ∂μ) =
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1) := by
    change (∫⁻ x, {x | t < f x}.indicator
      (fun x => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hf),
      lintegral_mul_const _ (hf.ennreal_ofReal.pow_const q)]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x,t)) =
      ENNReal.ofReal (1 / (p - q)) * ENNReal.ofReal (f x) ^ p := by
    change (∫⁻ t in Ioi (0 : ℝ), (Iio (f x)).indicator
      (fun t => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) t) = _
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm (Iio (f x)), Ioi_inter_Iio,
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
      OAI.Analysis.Fourier.SquareFunction.lintegral_power_Ioo (hfn x) (by linarith)]
    have hd : 0 < p - q := sub_pos.mpr hqp
    simp only [show p - q - 1 + 1 = p - q by ring]
    rw [ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_rpow_of_nonneg (hfn x) hd.le,
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_one]
    have he : ENNReal.ofReal (f x) ^ q * ENNReal.ofReal (f x) ^ (p - q) =
        ENNReal.ofReal (f x) ^ p := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hq.le hd.le]
      congr 1
      ring
    simp only [div_eq_mul_inv,one_mul]
    rw [← mul_assoc,he,mul_comm]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x,t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x,t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => F (x,t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_head_power {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1)) =
      ENNReal.ofReal (1 / (q - p)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | f z.1 ≤ z.2}.indicator
    (fun z => ENNReal.ofReal (f z.1) ^ q * ENNReal.ofReal z.2 ^ (p - q - 1))
  have hq : 0 < q := hp.trans hpq
  have hF : Measurable F :=
    (((hf.comp measurable_fst).ennreal_ofReal.pow_const q).mul
      (measurable_snd.ennreal_ofReal.pow_const (p - q - 1))).indicator
      (measurableSet_le (hf.comp measurable_fst) measurable_snd)
  have hleft (t : ℝ) : (∫⁻ x, F (x,t) ∂μ) =
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1) := by
    change (∫⁻ x, {x | f x ≤ t}.indicator
      (fun x => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_le hf measurable_const),
      lintegral_mul_const _ (hf.ennreal_ofReal.pow_const q)]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x,t)) =
      ENNReal.ofReal (1 / (q - p)) * ENNReal.ofReal (f x) ^ p := by
    by_cases hx0 : f x = 0
    · simp [F,Set.indicator_apply,hx0,hp,hq]
    have hx : 0 < f x := lt_of_le_of_ne (hfn x) (Ne.symm hx0)
    change (∫⁻ t in Ioi (0 : ℝ), (Ici (f x)).indicator
      (fun t => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) t) = _
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (by intro t ht; exact hx.trans_le ht),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
      OAI.Analysis.Fourier.Restriction.lintegral_power_Ici hx (by linarith)]
    have hd : 0 < q - p := sub_pos.mpr hpq
    simp only [show p - q - 1 + 1 = p - q by ring,
      show -(p - q - 1) - 1 = q - p by ring]
    rw [ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_rpow_of_pos hx,
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_one]
    have he : ENNReal.ofReal (f x) ^ q * ENNReal.ofReal (f x) ^ (p - q) =
        ENNReal.ofReal (f x) ^ p := by
      rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hx) ENNReal.ofReal_ne_top]
      congr 1
      ring
    simp only [div_eq_mul_inv,one_mul]
    rw [← mul_assoc,he,mul_comm]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x,t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x,t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => F (x,t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const p)

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0259

noncomputable section WrapFile0260
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem power_moment_le_of_tail
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    {f : X → ℝ} {u : Y → ℝ} (hf : Measurable f) (hu : Measurable u)
    (hfn : ∀ x, 0 ≤ f x) (hun : ∀ y, 0 ≤ u y)
    {p q : ℝ} (hq : 0 < q) (hqp : q < p) {A : ℝ≥0∞}
    (hweak : ∀ t > 0, ν {y | t < u y} ≤
      A / ENNReal.ofReal t ^ q * ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) :
    (∫⁻ y, ENNReal.ofReal (u y) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - q))) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp : 0 < p := hq.trans hqp
  have ht : Measurable (fun t : ℝ =>
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1)) :=
    (OAI.Analysis.Fourier.Restriction.measurable_tailMoment μ hf q).mul
      (measurable_id.ennreal_ofReal.pow_const (p - q - 1))
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | t < u y} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1) := OAI.Analysis.Fourier.SquareFunction.lintegral_power_layercake ν hu hun hp
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (A * ENNReal.ofReal p) *
        ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
          ENNReal.ofReal t ^ (p - q - 1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
      have he : ENNReal.ofReal t ^ (p - q - 1) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t ^ q := by
        simpa only [show p - 1 - q = p - q - 1 by ring] using
          ENNReal.rpow_sub (p - 1) q (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
      calc
        _ ≤ (A / ENNReal.ofReal t ^ q * ∫⁻ x in {x | t < f x},
            ENNReal.ofReal (f x) ^ q ∂μ) * ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
              gcongr; exact hweak t ht0
        _ = _ := by rw [he]; simp only [div_eq_mul_inv]; ring
    _ = _ := by
      rw [lintegral_const_mul _ ht,weighted_tail_power μ hf hfn hq hqp]
      have he : ENNReal.ofReal p * ENNReal.ofReal (1 / (p - q)) =
          ENNReal.ofReal (p / (p - q)) := by
        rw [← ENNReal.ofReal_mul hp.le]
        congr 1
        ring
      rw [← mul_assoc, mul_assoc A,he]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem power_moment_le_of_two_tails
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    {f : X → ℝ} {u : Y → ℝ} (hf : Measurable f) (hu : Measurable u)
    (hfn : ∀ x, 0 ≤ f x) (hun : ∀ y, 0 ≤ u y)
    {p q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (h₀p : q₀ < p) (hp₁ : p < q₁)
    {A B : ℝ≥0∞}
    (hweak : ∀ t > 0, ν {y | t < u y} ≤
      A / ENNReal.ofReal t ^ q₀ * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) +
      B / ENNReal.ofReal t ^ q₁ * (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ)) :
    (∫⁻ y, ENNReal.ofReal (u y) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - q₀)) + B * ENNReal.ofReal (p / (q₁ - p))) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp : 0 < p := hq₀.trans h₀p
  have ht : Measurable (fun t : ℝ =>
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) *
        ENNReal.ofReal t ^ (p - q₀ - 1)) :=
    (OAI.Analysis.Fourier.Restriction.measurable_tailMoment μ hf q₀).mul
      (measurable_id.ennreal_ofReal.pow_const _)
  have hh : Measurable (fun t : ℝ =>
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ) *
        ENNReal.ofReal t ^ (p - q₁ - 1)) :=
    (OAI.Analysis.Fourier.Restriction.measurable_headMoment μ hf q₁).mul
      (measurable_id.ennreal_ofReal.pow_const _)
  have hAt : Measurable (fun t : ℝ => (A * ENNReal.ofReal p) *
      ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) *
        ENNReal.ofReal t ^ (p - q₀ - 1))) := measurable_const.mul ht
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | t < u y} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1) := OAI.Analysis.Fourier.SquareFunction.lintegral_power_layercake ν hu hun hp
    _ ≤ ∫⁻ t in Ioi (0 : ℝ),
        (A * ENNReal.ofReal p) * ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) *
          ENNReal.ofReal t ^ (p - q₀ - 1)) +
        (B * ENNReal.ofReal p) * ((∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ) *
          ENNReal.ofReal t ^ (p - q₁ - 1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
      have he (q : ℝ) : ENNReal.ofReal t ^ (p - q - 1) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t ^ q := by
        simpa only [show p - 1 - q = p - q - 1 by ring] using
          ENNReal.rpow_sub (p - 1) q (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
      calc
        _ ≤ (A / ENNReal.ofReal t ^ q₀ * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) +
            B / ENNReal.ofReal t ^ q₁ * (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ)) *
              ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
          gcongr; exact hweak t ht0
        _ = _ := by rw [he q₀,he q₁]; simp only [div_eq_mul_inv]; ring
    _ = _ := by
      rw [lintegral_add_left hAt,lintegral_const_mul _ ht,lintegral_const_mul _ hh,
        weighted_tail_power μ hf hfn hq₀ h₀p,weighted_head_power μ hf hfn hp hp₁]
      have he (q : ℝ) : ENNReal.ofReal p * ENNReal.ofReal (1 / q) =
          ENNReal.ofReal (p / q) := by
        rw [← ENNReal.ofReal_mul hp.le]
        congr 1
        ring
      simp only [← mul_assoc,add_mul]
      rw [mul_assoc A (ENNReal.ofReal p),he,mul_assoc B (ENNReal.ofReal p),he]

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0260

noncomputable section WrapFile0066
namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def IsLaminar {X : Type*} (s : Finset (Set X)) : Prop :=
  ∀ A ∈ s, ∀ B ∈ s, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def maximalSets {X : Type*} (s : Finset (Set X)) : Finset (Set X) := by
  classical
  exact s.filter (fun A => Maximal (· ∈ s) A)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mem_maximalSets {X : Type*} {s : Finset (Set X)} {A : Set X} :
    A ∈ maximalSets s ↔ Maximal (· ∈ s) A := by
  classical
  simp only [maximalSets, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximalSets_subset {X : Type*} (s : Finset (Set X)) : maximalSets s ⊆ s := by
  intro A hA
  exact (mem_maximalSets.mp hA).1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem iUnion_maximalSets {X : Type*} (s : Finset (Set X)) :
    (⋃ A ∈ maximalSets s, A) = ⋃ A ∈ s, A := by
  apply Subset.antisymm
  · exact iUnion₂_mono' (fun A hA => ⟨A, maximalSets_subset s hA, Subset.rfl⟩)
  · intro x hx
    rcases mem_iUnion₂.mp hx with ⟨A, hA, hxA⟩
    obtain ⟨B, hAB, hB⟩ := s.exists_le_maximal hA
    exact mem_iUnion₂.mpr ⟨B, mem_maximalSets.mpr hB, hAB hxA⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximalSets_pairwiseDisjoint {X : Type*} {s : Finset (Set X)}
    (hs : IsLaminar s) : (maximalSets s : Set (Set X)).PairwiseDisjoint id := by
  intro A hA B hB hne
  have hA' := mem_maximalSets.mp hA
  have hB' := mem_maximalSets.mp hB
  rcases hs A hA'.1 B hB'.1 with hAB | hBA | hd
  · exact (hne (Subset.antisymm hAB (hA'.2 hB'.1 hAB))).elim
  · exact (hne (Subset.antisymm (hB'.2 hA'.1 hBA) hBA)).elim
  · exact hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem IsLaminar.mono {X : Type*} {s t : Finset (Set X)}
    (hs : IsLaminar s) (ht : t ⊆ s) : IsLaminar t :=
  fun A hA B hB => hs A (ht hA) B (ht hB)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laminar_weak_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {s : Finset (Set X)} (hs : IsLaminar s)
    (hm : ∀ A ∈ s, MeasurableSet A) (f : X → ℝ≥0∞) (t : ℝ≥0∞)
    (hhigh : ∀ A ∈ s, t * μ A ≤ ∫⁻ x in A, f x ∂μ) :
    t * μ (⋃ A ∈ s, A) ≤ ∫⁻ x in ⋃ A ∈ s, A, f x ∂μ := by
  let u := maximalSets s
  have hu : (u : Set (Set X)).PairwiseDisjoint id := maximalSets_pairwiseDisjoint hs
  have hum : ∀ A ∈ u, MeasurableSet A := fun A hA => hm A (maximalSets_subset s hA)
  rw [← iUnion_maximalSets s]
  change t * μ (⋃ A ∈ u, A) ≤ ∫⁻ x in ⋃ A ∈ u, A, f x ∂μ
  have hmeasure : μ (⋃ A ∈ u, A) = ∑ A ∈ u, μ A := by
    simpa only [id_eq] using measure_biUnion_finset (μ := μ) hu hum
  have hintegral : (∫⁻ x in ⋃ A ∈ u, A, f x ∂μ) = ∑ A ∈ u, ∫⁻ x in A, f x ∂μ := by
    simpa only [id_eq] using lintegral_biUnion_finset (μ := μ) hu hum f
  rw [hmeasure, hintegral, Finset.mul_sum]
  exact Finset.sum_le_sum (fun A hA => hhigh A (maximalSets_subset s hA))

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0066

noncomputable section WrapFile0067
namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def positiveSetMean {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) : ℝ≥0∞ :=
  (∫⁻ x in Q, ENNReal.ofReal (f x) ∂μ) / μ Q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def setOscillation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) : ℝ≥0∞ :=
  (∫⁻ x in Q, ‖f x - (positiveSetMean μ f Q).toReal‖ₑ ∂μ) / μ Q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def familySup {X : Type*} (s : Finset (Set X))
    (a : Set X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ Q : s, Q.val.indicator (fun _ => a Q.val) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem familySup_superlevel {X : Type*} (s : Finset (Set X))
    (a : Set X → ℝ≥0∞) (t : ℝ≥0∞) :
    {x | t < familySup s a x} = ⋃ Q ∈ s.filter (fun Q => t < a Q), Q := by
  classical
  ext x
  simp only [familySup, Set.mem_ofPred_eq, lt_iSup_iff, mem_iUnion, Finset.mem_filter]
  constructor
  · rintro ⟨Q, hQ⟩
    have hx : x ∈ Q.val := by
      by_contra h
      simp [Set.indicator_of_notMem h] at hQ
    exact ⟨Q.val, ⟨Q.property, by simpa [Set.indicator_of_mem hx] using hQ⟩, hx⟩
  · rintro ⟨Q, ⟨hQ, ht⟩, hx⟩
    exact ⟨⟨Q, hQ⟩, by simpa [Set.indicator_of_mem hx] using ht⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_familySup {X : Type*} [MeasurableSpace X]
    (s : Finset (Set X)) (hm : ∀ Q ∈ s, MeasurableSet Q)
    (a : Set X → ℝ≥0∞) : Measurable (familySup s a) := by
  classical
  exact Measurable.iSup fun Q : s => measurable_const.indicator (hm Q.val Q.property)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem le_familySup_of_mem {X : Type*} {s : Finset (Set X)} {a : Set X → ℝ≥0∞}
    {Q : Set X} (hQ : Q ∈ s) {x : X} (hx : x ∈ Q) : a Q ≤ familySup s a x := by
  classical
  exact (by simpa only [familySup, Set.indicator_of_mem hx] using
    (le_iSup (fun R : s => R.val.indicator (fun _ => a R.val) x) ⟨Q, hQ⟩))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem familySup_le_sum {X : Type*} (s : Finset (Set X)) (a : Set X → ℝ≥0∞)
    (x : X) : familySup s a x ≤ ∑ Q ∈ s, a Q := by
  classical
  apply iSup_le
  intro Q
  exact (Set.indicator_le_self Q.val (fun _ => a Q.val) x).trans
    (Finset.single_le_sum (fun R _ => bot_le) Q.property)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem familySup_mono {X : Type*} {s t : Finset (Set X)} (hst : s ⊆ t)
    (a : Set X → ℝ≥0∞) (x : X) : familySup s a x ≤ familySup t a x := by
  apply iSup_le
  intro Q
  exact le_iSup (fun R : t => R.val.indicator (fun _ => a R.val) x) ⟨Q.val, hst Q.property⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem familySup_ne_top {X : Type*} (s : Finset (Set X)) (a : Set X → ℝ≥0∞)
    (ha : ∀ Q ∈ s, a Q ≠ ∞) (x : X) : familySup s a x ≠ ∞ := by
  classical
  have hsum : (∑ Q ∈ s, a Q) ≠ ∞ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert Q s hQ ih =>
      rw [Finset.sum_insert hQ]
      exact ENNReal.add_ne_top.mpr ⟨ha Q (Finset.mem_insert_self Q s),
        ih (fun R hR => ha R (Finset.mem_insert_of_mem hR))⟩
  exact ne_top_of_le_ne_top hsum (familySup_le_sum s a x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem familySup_power_integral_lt_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (s : Finset (Set X)) (a : Set X → ℝ≥0∞)
    (ha : ∀ Q ∈ s, a Q ≠ ∞) {p : ℝ} (hp : 0 ≤ p) :
    (∫⁻ x, familySup s a x ^ p ∂μ) < ∞ := by
  classical
  have hsum : (∑ Q ∈ s, a Q) ≠ ∞ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert Q s hQ ih =>
      rw [Finset.sum_insert hQ]
      exact ENNReal.add_ne_top.mpr ⟨ha Q (Finset.mem_insert_self Q s),
        ih (fun R hR => ha R (Finset.mem_insert_of_mem hR))⟩
  have hb : (∫⁻ x, familySup s a x ^ p ∂μ) ≤
      (∑ Q ∈ s, a Q) ^ p * μ univ := by
    calc
      _ ≤ ∫⁻ _ : X, (∑ Q ∈ s, a Q) ^ p ∂μ :=
        lintegral_mono (fun x => ENNReal.rpow_le_rpow (familySup_le_sum s a x) hp)
      _ = _ := lintegral_const _
  exact hb.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp hsum)
    (measure_lt_top μ univ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem positiveSetMean_ne_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hfn : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f Q μ) (hQ0 : μ Q ≠ 0) : positiveSetMean μ f Q ≠ ∞ := by
  have hi := hf.hasFiniteIntegral
  change (∫⁻ x in Q, ‖f x‖ₑ ∂μ) < ∞ at hi
  simp only [Real.enorm_eq_ofReal (hfn _)] at hi
  exact ENNReal.div_ne_top hi.ne hQ0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem setOscillation_ne_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X)
    (hf : IntegrableOn f Q μ) (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) :
    setOscillation μ f Q ≠ ∞ := by
  have hc : IntegrableOn (fun _ : X => (positiveSetMean μ f Q).toReal) Q μ :=
    integrableOn_const (by simpa using hQtop)
  have hi := (hf.sub hc).hasFiniteIntegral
  change (∫⁻ x in Q, ‖f x - (positiveSetMean μ f Q).toReal‖ₑ ∂μ) < ∞ at hi
  exact ENNReal.div_ne_top hi.ne hQ0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem positiveSetMean_mul_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) :
    positiveSetMean μ f Q * μ Q = ∫⁻ x in Q, ENNReal.ofReal (f x) ∂μ := by
  rw [positiveSetMean, div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hQ0 hQtop, mul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem setOscillation_mul_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) :
    setOscillation μ f Q * μ Q =
      ∫⁻ x in Q, ‖f x - (positiveSetMean μ f Q).toReal‖ₑ ∂μ := by
  rw [setOscillation, div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hQ0 hQtop, mul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_le_oscillation_add {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (R : Set X) (hfn : ∀ x, 0 ≤ f x)
    {c : ℝ≥0∞} (hc : c ≠ ∞) :
    (∫⁻ x in R, ENNReal.ofReal (f x) ∂μ) ≤
      (∫⁻ x in R, ‖f x - c.toReal‖ₑ ∂μ) + c * μ R := by
  calc
    _ ≤ ∫⁻ x in R, ‖f x - c.toReal‖ₑ + c ∂μ := by
      apply lintegral_mono
      intro x
      have h := enorm_add_le (f x - c.toReal) c.toReal
      simpa only [sub_add_cancel, Real.enorm_eq_ofReal (hfn x),
        Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc] using h
    _ = _ := by rw [lintegral_add_right _ measurable_const, setLIntegral_const]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mean_gap_le_oscillation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (R : Set X) (hfn : ∀ x, 0 ≤ f x)
    (hR0 : μ R ≠ 0) (hRtop : μ R ≠ ∞)
    {c t : ℝ≥0∞} (hc : c ≠ ∞) (hgap : c + t ≤ positiveSetMean μ f R) :
    t * μ R ≤ ∫⁻ x in R, ‖f x - c.toReal‖ₑ ∂μ := by
  have h : c * μ R + t * μ R ≤
      c * μ R + ∫⁻ x in R, ‖f x - c.toReal‖ₑ ∂μ := by
    calc
      _ = (c + t) * μ R := (add_mul _ _ _).symm
      _ ≤ positiveSetMean μ f R * μ R := mul_le_mul_left hgap _
      _ = _ := positiveSetMean_mul_measure μ f R hR0 hRtop
      _ ≤ _ := by simpa only [add_comm] using lintegral_le_oscillation_add μ f R hfn hc
  exact ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top hc hRtop) h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laminar_mean_gap_weak {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hfn : ∀ x, 0 ≤ f x)
    {s : Finset (Set X)} (hs : IsLaminar s)
    (hm : ∀ R ∈ s, MeasurableSet R) (hR0 : ∀ R ∈ s, μ R ≠ 0)
    (hRtop : ∀ R ∈ s, μ R ≠ ∞) {Q : Set X} (hsub : ∀ R ∈ s, R ⊆ Q)
    {c t : ℝ≥0∞} (hc : c ≠ ∞)
    (hgap : ∀ R ∈ s, c + t ≤ positiveSetMean μ f R) :
    t * μ (⋃ R ∈ s, R) ≤ ∫⁻ x in Q, ‖f x - c.toReal‖ₑ ∂μ := by
  refine (laminar_weak_bound μ hs hm (fun x => ‖f x - c.toReal‖ₑ) t
    (fun R hR => mean_gap_le_oscillation μ f R hfn (hR0 R hR) (hRtop R hR) hc
      (hgap R hR))).trans ?_
  exact lintegral_mono_set (iUnion₂_subset hsub)

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0067

noncomputable section WrapFile0069
namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem stoppingMean_le_of_parent {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (s : Finset (Set X)) (root : Set X)
    (hQ0 : ∀ Q ∈ s, μ Q ≠ 0) (hQtop : ∀ Q ∈ s, μ Q ≠ ∞)
    {D t : ℝ≥0∞} (hroot : positiveSetMean μ f root ≤ t)
    (hparent : ∀ Q ∈ s, Q ≠ root → ∃ P ∈ s, Q ⊂ P ∧ μ P ≤ D * μ Q)
    {Q : Set X} (hQ : Q ∈ maximalSets (s.filter (fun Q => t < positiveSetMean μ f Q))) :
    positiveSetMean μ f Q ≤ D * t := by
  classical
  have hmax := mem_maximalSets.mp hQ
  obtain ⟨hQs, hQhigh⟩ := Finset.mem_filter.mp hmax.1
  have hQroot : Q ≠ root := by
    intro he
    subst Q
    exact (not_lt_of_ge hroot) hQhigh
  obtain ⟨P, hPs, hQP, hvol⟩ := hparent Q hQs hQroot
  have hPmean : positiveSetMean μ f P ≤ t := by
    by_contra! hP
    have hPQ := hmax.2 (Finset.mem_filter.mpr ⟨hPs, hP⟩) hQP.1
    exact hQP.2 hPQ
  have hbound : positiveSetMean μ f Q * μ Q ≤ (D * t) * μ Q := by
    calc
      _ = ∫⁻ x in Q, ENNReal.ofReal (f x) ∂μ :=
        positiveSetMean_mul_measure μ f Q (hQ0 Q hQs) (hQtop Q hQs)
      _ ≤ ∫⁻ x in P, ENNReal.ofReal (f x) ∂μ := lintegral_mono_set hQP.1
      _ = positiveSetMean μ f P * μ P :=
        (positiveSetMean_mul_measure μ f P (hQ0 P hPs) (hQtop P hPs)).symm
      _ ≤ t * (D * μ Q) := mul_le_mul hPmean hvol bot_le bot_le
      _ = _ := by ac_rfl
  calc
    _ = (positiveSetMean μ f Q * μ Q) * (μ Q)⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel (hQ0 Q hQs) (hQtop Q hQs), mul_one]
    _ ≤ ((D * t) * μ Q) * (μ Q)⁻¹ := mul_le_mul_left hbound _
    _ = D * t := by rw [mul_assoc, ENNReal.mul_inv_cancel (hQ0 Q hQs) (hQtop Q hQs), mul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_family_good_lambda {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (s : Finset (Set X)) (hs : IsLaminar s)
    (hm : ∀ Q ∈ s, MeasurableSet Q) (hQ0 : ∀ Q ∈ s, μ Q ≠ 0)
    (hQtop : ∀ Q ∈ s, μ Q ≠ ∞)
    (hmean : ∀ Q ∈ s, positiveSetMean μ f Q ≠ ∞)
    {t β γ : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞) (htβ : t ≤ β)
    (hstop : ∀ Q ∈ maximalSets (s.filter (fun Q => t < positiveSetMean μ f Q)),
      positiveSetMean μ f Q + t ≤ β) :
    μ {x | β < familySup s (positiveSetMean μ f) x ∧
      familySup s (setOscillation μ f) x ≤ γ * t} ≤
        γ * μ {x | t < familySup s (positiveSetMean μ f) x} := by
  classical
  let low := s.filter (fun Q => t < positiveSetMean μ f Q)
  let stop := maximalSets low
  let E := {x | β < familySup s (positiveSetMean μ f) x ∧
    familySup s (setOscillation μ f) x ≤ γ * t}
  have hlow : low ⊆ s := Finset.filter_subset _ _
  have hstopS : stop ⊆ s := (maximalSets_subset low).trans hlow
  have hcover : E ⊆ ⋃ Q ∈ stop, E ∩ Q := by
    intro x hx
    have hxlow : x ∈ {x | t < familySup s (positiveSetMean μ f) x} :=
      htβ.trans_lt hx.1
    rw [familySup_superlevel, ← iUnion_maximalSets] at hxlow
    rcases mem_iUnion₂.mp hxlow with ⟨Q, hQ, hxQ⟩
    exact mem_iUnion₂.mpr ⟨Q, hQ, hx, hxQ⟩
  have hlocal (Q : Set X) (hQ : Q ∈ stop) : μ (E ∩ Q) ≤ γ * μ Q := by
    by_cases hE : (E ∩ Q).Nonempty
    · obtain ⟨z, hzE, hzQ⟩ := hE
      let r := s.filter (fun R => R ⊆ Q ∧ β < positiveSetMean μ f R)
      have hrs : r ⊆ s := Finset.filter_subset _ _
      have hQr : E ∩ Q ⊆ ⋃ R ∈ r, R := by
        intro x hx
        have hxhigh : x ∈ {x | β < familySup s (positiveSetMean μ f) x} := hx.1.1
        rw [familySup_superlevel] at hxhigh
        rcases mem_iUnion₂.mp hxhigh with ⟨R, hR, hxR⟩
        obtain ⟨hRs, hRhigh⟩ := Finset.mem_filter.mp hR
        have hRlow : R ∈ low := Finset.mem_filter.mpr ⟨hRs, htβ.trans_lt hRhigh⟩
        have hRQ : R ⊆ Q := by
          rcases hs R hRs Q (hstopS hQ) with h | h | h
          · exact h
          · exact (mem_maximalSets.mp hQ).2 hRlow h
          · exact (Set.disjoint_left.mp h hxR hx.2).elim
        exact mem_iUnion₂.mpr ⟨R, Finset.mem_filter.mpr ⟨hRs, hRQ, hRhigh⟩, hxR⟩
      have hweak : t * μ (⋃ R ∈ r, R) ≤
          ∫⁻ x in Q, ‖f x - (positiveSetMean μ f Q).toReal‖ₑ ∂μ :=
        laminar_mean_gap_weak μ f hfn (hs.mono hrs)
          (fun R hR => hm R (hrs hR)) (fun R hR => hQ0 R (hrs hR))
          (fun R hR => hQtop R (hrs hR))
          (fun R hR => (Finset.mem_filter.mp hR).2.1) (hmean Q (hstopS hQ))
          (fun R hR => (hstop Q hQ).trans (Finset.mem_filter.mp hR).2.2.le)
      have hsharp : setOscillation μ f Q ≤ γ * t :=
        (le_familySup_of_mem (hstopS hQ) hzQ).trans hzE.2
      have hbound : t * μ (E ∩ Q) ≤ t * (γ * μ Q) := by
        calc
          _ ≤ t * μ (⋃ R ∈ r, R) := mul_le_mul_right (measure_mono hQr) _
          _ ≤ _ := hweak
          _ = setOscillation μ f Q * μ Q :=
            (setOscillation_mul_measure μ f Q (hQ0 Q (hstopS hQ)) (hQtop Q (hstopS hQ))).symm
          _ ≤ (γ * t) * μ Q := mul_le_mul_left hsharp _
          _ = _ := by ac_rfl
      calc
        μ (E ∩ Q) = t⁻¹ * (t * μ (E ∩ Q)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ht0 httop, one_mul]
        _ ≤ t⁻¹ * (t * (γ * μ Q)) := mul_le_mul_right hbound _
        _ = γ * μ Q := by rw [← mul_assoc, ENNReal.inv_mul_cancel ht0 httop, one_mul]
    · simp [Set.not_nonempty_iff_eq_empty.mp hE]
  have hdisj := maximalSets_pairwiseDisjoint (hs.mono hlow)
  have hmeas (Q : Set X) (hQ : Q ∈ stop) := hm Q (hstopS hQ)
  have hsum : (∑ Q ∈ stop, μ Q) = μ (⋃ Q ∈ stop, Q) := by
    simpa only [id_eq] using (measure_biUnion_finset (μ := μ) hdisj hmeas).symm
  change μ E ≤ _
  calc
    μ E ≤ μ (⋃ Q ∈ stop, E ∩ Q) := measure_mono hcover
    _ ≤ ∑ Q ∈ stop, μ (E ∩ Q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ Q ∈ stop, γ * μ Q := Finset.sum_le_sum hlocal
    _ = γ * μ (⋃ Q ∈ stop, Q) := by rw [← Finset.mul_sum, hsum]
    _ = _ := by rw [iUnion_maximalSets, ← familySup_superlevel]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_dyadic_good_lambda {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (s : Finset (Set X)) (hs : IsLaminar s)
    (hm : ∀ Q ∈ s, MeasurableSet Q) (hQ0 : ∀ Q ∈ s, μ Q ≠ 0)
    (hQtop : ∀ Q ∈ s, μ Q ≠ ∞)
    (hmean : ∀ Q ∈ s, positiveSetMean μ f Q ≠ ∞)
    (root : Set X) {D t γ : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞)
    (hroot : positiveSetMean μ f root ≤ t)
    (hparent : ∀ Q ∈ s, Q ≠ root → ∃ P ∈ s, Q ⊂ P ∧ μ P ≤ D * μ Q) :
    μ {x | D * t + t < familySup s (positiveSetMean μ f) x ∧
      familySup s (setOscillation μ f) x ≤ γ * t} ≤
        γ * μ {x | t < familySup s (positiveSetMean μ f) x} := by
  apply finite_family_good_lambda μ f hfn s hs hm hQ0 hQtop hmean ht0 httop
  · exact (zero_add t).symm.trans_le (add_le_add bot_le le_rfl)
  · intro Q hQ
    exact add_le_add (stoppingMean_le_of_parent μ f s root hQ0 hQtop hroot hparent hQ) le_rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_dyadic_distribution {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (s : Finset (Set X)) (hs : IsLaminar s)
    (hm : ∀ Q ∈ s, MeasurableSet Q) (hQ0 : ∀ Q ∈ s, μ Q ≠ 0)
    (hQtop : ∀ Q ∈ s, μ Q ≠ ∞)
    (hmean : ∀ Q ∈ s, positiveSetMean μ f Q ≠ ∞)
    (root : Set X) {D t γ : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞)
    (hroot : positiveSetMean μ f root ≤ t)
    (hparent : ∀ Q ∈ s, Q ≠ root → ∃ P ∈ s, Q ⊂ P ∧ μ P ≤ D * μ Q) :
    μ {x | D * t + t < familySup s (positiveSetMean μ f) x} ≤
      μ {x | γ * t < familySup s (setOscillation μ f) x} +
        γ * μ {x | t < familySup s (positiveSetMean μ f) x} := by
  have hsub : {x | D * t + t < familySup s (positiveSetMean μ f) x} ⊆
      {x | γ * t < familySup s (setOscillation μ f) x} ∪
        {x | D * t + t < familySup s (positiveSetMean μ f) x ∧
          familySup s (setOscillation μ f) x ≤ γ * t} := by
    intro x hx
    by_cases hh : γ * t < familySup s (setOscillation μ f) x
    · exact Or.inl hh
    · exact Or.inr ⟨hx, le_of_not_gt hh⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  exact add_le_add le_rfl (finite_dyadic_good_lambda μ f hfn s hs hm hQ0 hQtop hmean
    root ht0 httop hroot hparent)

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0069

noncomputable section WrapFile1458
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_norm_le_of_holder_remainder
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {t A K b : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hf : ∀ y ∈ closedBall x t, DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x t, ‖f y‖ ≤ A)
    (hder : ∀ y ∈ closedBall x t,
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ K * ‖y - x‖ ^ b) :
    ‖fderiv ℝ f x‖ ≤ 2 * A / t + K * t ^ b := by
  have hx : x ∈ closedBall x t := mem_closedBall_self ht.le
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let z := x + t • v
  have hzx : z - x = t • v := by dsimp [z]; abel
  have hn : ‖z - x‖ = t := by rw [hzx, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have hz : z ∈ closedBall x t := by
    simpa only [mem_closedBall, dist_eq_norm, hn] using (le_rfl : t ≤ t)
  have hr := Convex.norm_image_sub_le_of_norm_fderiv_le' hf
    (fun y hy => (hder y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (by simpa only [mem_closedBall, dist_eq_norm] using hy) hb) hK))
    (convex_closedBall x t) hx hz
  rw [hn] at hr
  have hvv : ‖f z - f x‖ ≤ 2 * A :=
    (norm_sub_le _ _).trans (by linarith [hval z hz, hval x hx])
  have hd : ‖fderiv ℝ f x (z - x)‖ ≤ 2 * A + K * t ^ b * t := by
    have he : fderiv ℝ f x (z - x) = (f z - f x) - (f z - f x - fderiv ℝ f x (z - x)) := by abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hvv hr)
  rw [hzx, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hd
  calc
    ‖fderiv ℝ f x v‖ ≤ (2 * A + K * t ^ b * t) / t :=
      (le_div_iff₀ ht).2 (by nlinarith)
    _ = 2 * A / t + K * t ^ b := by field_simp

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1458

noncomputable section WrapFile1459
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_boundary_decay_of_scaled_holder
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {h A B a b : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ y ∈ closedBall x (h / 2), DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x (h / 2), ‖f y‖ ≤ A * h ^ (1 + a))
    (hder : ∀ y ∈ closedBall x (h / 2),
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * (‖y - x‖ / h) ^ b) :
    ‖fderiv ℝ f x‖ ≤ (4 * A + B) * h ^ (a * b / (1 + b)) := by
  let k := a / (1 + b)
  let γ := a * b / (1 + b)
  have hden : 0 < 1 + b := by linarith
  have hk : 0 < k := div_pos ha hden
  have hkγ : k + γ = a := by dsimp [k, γ]; field_simp
  have hbγ : (1 + k) * b = b + γ := by dsimp [k, γ]; field_simp
  let t := h ^ (1 + k) / 2
  have ht : 0 < t := div_pos (Real.rpow_pos_of_pos hh _) (by norm_num)
  have hth : t ≤ h / 2 := by
    have hp : h ^ (1 + k) ≤ h ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
    simpa only [Real.rpow_one] using div_le_div_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 2)
  have hsub : closedBall x t ⊆ closedBall x (h / 2) := closedBall_subset_closedBall hth
  have hp := fderiv_norm_le_of_holder_remainder ht
    (show 0 ≤ A * h ^ (1 + a) by positivity)
    (show 0 ≤ B / h ^ b by positivity) hb.le
    (fun y hy => hf y (hsub hy)) (fun y hy => hval y (hsub hy))
    (fun y hy => by
      have hd := hder y (hsub hy)
      rw [Real.div_rpow (norm_nonneg _) hh.le] at hd
      exact hd.trans_eq (by ring))
  have hpower : h ^ (1 + a) = h ^ (1 + k) * h ^ γ := by
    rw [← Real.rpow_add hh]
    congr 1
    linarith [hkγ]
  have hfirst : 2 * (A * h ^ (1 + a)) / t = 4 * A * h ^ γ := by
    rw [hpower]
    dsimp [t]
    field_simp
    ring
  have hsecond : (B / h ^ b) * t ^ b ≤ B * h ^ γ := by
    have htbase : t ≤ h ^ (1 + k) := by
      dsimp [t]
      linarith [Real.rpow_pos_of_pos hh (1 + k)]
    have hpow := Real.rpow_le_rpow ht.le htbase hb.le
    have he : (h ^ (1 + k)) ^ b = h ^ b * h ^ γ := by
      rw [← Real.rpow_mul hh.le, hbγ, Real.rpow_add hh]
    rw [he] at hpow
    calc
      (B / h ^ b) * t ^ b ≤ (B / h ^ b) * (h ^ b * h ^ γ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = B * h ^ γ := by field_simp
  rw [hfirst] at hp
  dsimp only [γ] at *
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1459

noncomputable section WrapFile1460
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_boundary_decay_on_smaller_ball
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {h κ A B a b : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ y ∈ closedBall x (κ * h / 2), DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x (κ * h / 2), ‖f y‖ ≤ A * h ^ (1 + a))
    (hder : ∀ y ∈ closedBall x (κ * h / 2),
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * (‖y - x‖ / h) ^ b) :
    ‖fderiv ℝ f x‖ ≤ (4 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b)) := by
  have hscale : 0 < κ * h := mul_pos hκ hh
  have hscaleh : κ * h ≤ h := mul_le_of_le_one_left hh.le hκ1
  have hscale1 : κ * h ≤ 1 := hscaleh.trans hh1
  have hkpow : 0 < κ ^ (1 + a) := Real.rpow_pos_of_pos hκ _
  have hp := fderiv_boundary_decay_of_scaled_holder hscale hscale1
    (show 0 ≤ A / κ ^ (1 + a) by positivity) hB ha hb hf
    (fun y hy => by
      have he : (A / κ ^ (1 + a)) * (κ * h) ^ (1 + a) = A * h ^ (1 + a) := by
        rw [Real.mul_rpow hκ.le hh.le]
        field_simp
      rw [he]
      exact hval y hy)
    (fun y hy => (hder y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left (norm_nonneg _) hscale hscaleh) hb.le) hB))
  have hγ : 0 ≤ a * b / (1 + b) := by positivity
  have hpow := Real.rpow_le_rpow hscale.le hscaleh hγ
  have hcoef : 0 ≤ 4 * (A / κ ^ (1 + a)) + B := by positivity
  apply hp.trans
  convert mul_le_mul_of_nonneg_left hpow hcoef using 1 ; ring

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1460

noncomputable section WrapFile1461
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric InnerProductSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_approaches_boundary_slope_on_smaller_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {v z : E} {h κ A B a b s : ℝ}
    (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ y ∈ closedBall (z + h • v) (κ * h / 2), DifferentiableAt ℝ u y)
    (hexp : ∀ y, ‖y - z‖ ≤ 2 * h → 0 ≤ inner ℝ v y →
      |u y - s * inner ℝ v y| ≤ A * h ^ a * inner ℝ v y)
    (hder : ∀ y ∈ closedBall (z + h • v) (κ * h / 2),
      ‖fderiv ℝ u y - fderiv ℝ u (z + h • v)‖ ≤ B * (‖y - (z + h • v)‖ / h) ^ b) :
    ‖fderiv ℝ u (z + h • v) - s • innerSL ℝ v‖ ≤
      (8 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b)) := by
  let x := z + h • v
  let L : E →L[ℝ] ℝ := s • innerSL ℝ v
  let f := fun y => u y - L y
  have hx : x ∈ closedBall x (κ * h / 2) := mem_closedBall_self (by positivity)
  have hfx (y) (hy : y ∈ closedBall x (κ * h / 2)) :
      HasFDerivAt f (fderiv ℝ u y - L) y :=
    (hu y hy).hasFDerivAt.sub L.hasFDerivAt
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hheight : inner ℝ v x = h := by
    dsimp [x]
    rw [inner_add_right, hz, real_inner_smul_right, hvv]
    ring
  have hval (y) (hy : y ∈ closedBall x (κ * h / 2)) :
      ‖f y‖ ≤ (2 * A) * h ^ (1 + a) := by
    have hdist : ‖y - x‖ ≤ h / 2 := by
      have hd : ‖y - x‖ ≤ κ * h / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
      exact hd.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left hh.le hκ1) (by norm_num))
    have hheightdiff : |inner ℝ v y - h| ≤ h / 2 := by
      calc
        |inner ℝ v y - h| = |inner ℝ v (y - x)| := by rw [inner_sub_right, hheight]
        _ ≤ h / 2 := (abs_real_inner_le_norm v (y - x)).trans
          (by simpa only [hv, one_mul] using hdist)
    have hypos : 0 ≤ inner ℝ v y := by linarith [(abs_le.mp hheightdiff).1]
    have hyupper : inner ℝ v y ≤ 2 * h := by linarith [(abs_le.mp hheightdiff).2]
    have hxz : ‖x - z‖ = h := by
      dsimp [x]
      rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hh]
    have hynorm : ‖y - z‖ ≤ 2 * h := by
      have hn := norm_add_le (y - x) (x - z)
      rw [sub_add_sub_cancel, hxz] at hn
      linarith
    have he := hexp y hynorm hypos
    change |u y - s * inner ℝ v y| ≤ _
    calc
      _ ≤ A * h ^ a * inner ℝ v y := he
      _ ≤ A * h ^ a * (2 * h) := mul_le_mul_of_nonneg_left hyupper (by positivity)
      _ = (2 * A) * h ^ (1 + a) := by rw [Real.rpow_add hh, Real.rpow_one]; ring
  have hp := fderiv_boundary_decay_on_smaller_ball hh hh1 hκ hκ1 (show 0 ≤ 2 * A by positivity)
    hB ha hb (fun y hy => (hfx y hy).differentiableAt) hval (fun y hy => by
      rw [(hfx y hy).fderiv, (hfx x hx).fderiv]
      simpa only [sub_sub_sub_cancel_right] using hder y hy)
  rw [(hfx x hx).fderiv] at hp
  convert hp using 1 ; ring

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1461

noncomputable section WrapFile1471
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def liftFirstJet (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (x : E) : E →L[ℝ] ℝ :=
  (ℓ x * s x) • ℓ + ((ℓ x) ^ 2 / 2) • D x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def liftSecondJet (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (s x) • ℓ.smulRight ℓ + (ℓ x) • ((D x).smulRight ℓ + ℓ.smulRight (D x)) +
    ((ℓ x) ^ 2 / 2) • DD x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_halfSquare (ℓ : E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2) ((ℓ x) • ℓ) x := by
  have h : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (ℓ x) (ℓ x) := by
    convert! (hasDerivAt_pow 2 (ℓ x)).div_const 2 using 1 ; norm_num
  exact h.comp_hasFDerivAt x ℓ.hasFDerivAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_quadraticLift (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (x : E)
    (hs : HasFDerivAt s (D x) x) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * s y) (liftFirstJet ℓ s D x) x := by
  convert! (hasFDerivAt_halfSquare ℓ x).mul hs using 1
  ext v
  simp only [liftFirstJet, add_apply, smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_liftFirstJet (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) (hs : HasFDerivAt s (D x) x) (hD : HasFDerivAt D (DD x) x) :
    HasFDerivAt (liftFirstJet ℓ s D) (liftSecondJet ℓ s D DD x) x := by
  have h1 := (ℓ.hasFDerivAt.mul hs).smul_const ℓ
  have h2 := (hasFDerivAt_halfSquare ℓ x).smul hD
  convert! h1.add h2 using 1
  ext v w
  simp only [liftSecondJet, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem liftFirstJet_boundary (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) {x : E} (hx : ℓ x = 0) :
    liftFirstJet ℓ s D x = 0 := by simp [liftFirstJet, hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem liftSecondJet_boundary (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    {x : E} (hx : ℓ x = 0) :
    liftSecondJet ℓ s D DD x = (s x) • ℓ.smulRight ℓ := by
  ext v w
  simp [liftSecondJet, hx]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1471

noncomputable section WrapFile1200
noncomputable section
open Set Metric TopologicalSpace Function MeasureTheory Module
  ContinuousLinearMap Filter MeasureTheory.Measure Bornology
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_cutoff_with_open_plateau {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    ∃ (η : E → ℝ) (U : Set E), IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω ∧
      (∀ y, η y ∈ Icc (0 : ℝ) 1) ∧ (∀ y ∈ U, η y = 1) := by
  obtain ⟨d, hd, hdsub⟩ : ∃ d : ℝ, 0 < d ∧ Euclidean.closedBall x d ⊆ Ω :=
    Euclidean.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  let c : ContDiffBump (toEuclidean x) :=
    { rIn := d / 2, rOut := d, rIn_pos := half_pos hd, rIn_lt_rOut := half_lt_self hd }
  let η : E → ℝ := c ∘ toEuclidean
  let U := Euclidean.ball x (d / 2)
  have hs : support η ⊆ Euclidean.ball x d := by
    intro y hy
    have hc : toEuclidean y ∈ support c := by
      simpa only [η, mem_support, comp_apply, Ne] using hy
    rwa [c.support_eq] at hc
  have hts : tsupport η ⊆ Euclidean.closedBall x d := by
    rw [tsupport, ← Euclidean.closure_ball _ hd.ne']
    exact closure_mono hs
  have hc : HasCompactSupport η := by
    apply isCompact_of_isClosed_isBounded isClosed_closure
    exact Euclidean.isCompact_closedBall.isBounded.subset hts
  have hcd : ContDiff ℝ ∞ η := c.contDiff.comp (ContinuousLinearEquiv.contDiff _)
  have hone : ∀ y ∈ U, η y = 1 := by
    intro y hy
    apply c.one_of_mem_closedBall
    change dist (toEuclidean y) (toEuclidean x) < d / 2 at hy
    exact hy.le
  refine ⟨η, U, Euclidean.isOpen_ball, ?_, ?_, hcd, hc, hts.trans hdsub, ?_, hone⟩
  · exact Euclidean.mem_ball_self (half_pos hd)
  · intro y hy
    exact hdsub (hts (subset_tsupport η (by
      change η y ≠ 0
      rw [hone y hy]
      norm_num)))
  · intro y
    exact ⟨c.nonneg, c.le_one⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1200
