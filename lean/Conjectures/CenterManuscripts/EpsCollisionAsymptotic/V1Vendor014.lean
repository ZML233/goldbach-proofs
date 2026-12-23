import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor013
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor007
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor005

-- ===== Vendored from Conjectures.Goldbach.Ogp00ApDistinct.GaussianPrefix =====

-- OurGoldbachProofs/anon-manuscript (Apache-2.0), aeb26a667.
-- Adapted AllScalesEPSElliott/Assembly/GaussianPrefix.lean to the community modules.


namespace AllScalesEPSElliott

open Real
noncomputable section

def gaussianDensity (u : ℝ) (m : ℤ) : ℝ :=
  latticeGaussianMass u m

private theorem gaussian_reparam {u : ℝ} (hu : 0 < u) (m : ℤ) :
    gaussianDensity u m = 1/(√u*(2*√π)) * exp (-((m:ℝ)/√u)^2/4) := by
  rw [gaussianDensity, latticeGaussianMass, sqrt_mul pi_pos.le, div_pow, sq_sqrt hu.le]
  have he : -((m:ℝ)^2/u)/4 = -((m:ℝ)^2)/(4*u) := by ring
  rw [he]
  ring

/-- A comparison independent of the lattice displacement. -/
theorem gaussian_variance_error {U V : ℝ} (hU : 0 < U) (hhalf : U/2 ≤ V) (m : ℤ) :
    |gaussianDensity V m - gaussianDensity U m| ≤ 12*|V-U|/(√U)^3 := by
  have hV : 0 < V := by linarith
  have hs : √U/2 ≤ √V := by
    nlinarith only [sq_sqrt hU.le, sq_sqrt hV.le, hhalf,
      sq_nonneg (√V-√U/2), sqrt_nonneg V, sqrt_nonneg U,
      mul_self_le_mul_self_iff (sqrt_nonneg V) (show 0 ≤ √U/2 by positivity)]
  have h := llt_gaussian_scale_error (sqrt_pos.mpr hU) hs m
  rw [gaussian_reparam hV, gaussian_reparam hU]
  simpa only [sq_sqrt hU.le, sq_sqrt hV.le] using h

/-- The variance can be frozen at the outer scale uniformly in the integer
displacement, even on the last retained half-open interval. -/
theorem dyadic_gaussian_variation {X x : ℝ} (hX : 16 ≤ X)
    (hu : 2*log 4 ≤ log (log X)) (hx : x ∈ Set.Icc (√X/2) (X/2)) (m : ℤ) :
    |gaussianDensity (log (log x)) m - gaussianDensity (log (log X)) m| ≤
      12 * log 4 / (√(log (log X))) ^ 3 := by
  let U := log (log X)
  let V := log (log x)
  obtain ⟨hlo,hhi⟩ := dyadic_loglog_variation hX hx
  change U-log 4 ≤ V at hlo
  change V ≤ U at hhi
  change 2*log 4 ≤ U at hu
  have hU : 0 < U := by linarith [log_pos (by norm_num : (1:ℝ)<4)]
  apply (gaussian_variance_error hU (by linarith : U/2 ≤ V) m).trans
  rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
  gcongr
  linarith only [hlo]

/-- Pass a dyadic absolute-error LLT with varying Gaussian to the closed
initial interval count. The sole endpoint discrepancy is at most one integer. -/
theorem countDiff_prefix_of_dyadic_gaussian {X E : ℝ} (hX : 16 ≤ X)
    (hu : 2*log 4 ≤ log (log X)) (hE : 0 ≤ E) (f : ℕ → ℕ) (m : ℤ)
    (h : ∀ x ∈ Set.Icc (√X/2) (X/2),
      |(dyadicDiffCount f m x:ℝ) - x*gaussianDensity (log (log x)) m| ≤ x*E) :
    |(countDiff f X m:ℝ) - X*gaussianDensity (log (log X)) m| ≤
      1 + (X*(E + 12*log 4 / (√(log (log X)))^3) + √X*(1+|gaussianDensity (log (log X)) m|)) := by
  apply countDiff_of_dyadic (by linarith) (add_nonneg hE (by positivity)) f m
  intro x hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
  apply (abs_sub_le _ (x*gaussianDensity (log (log x)) m) _).trans
  rw [← mul_sub, abs_mul, abs_of_nonneg hx0, mul_add]
  exact add_le_add (h x hx) (mul_le_mul_of_nonneg_left (dyadic_gaussian_variation hX hu hx m) hx0)

end
end AllScalesEPSElliott

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.MertensBridge =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Community.MertensBridge with local module paths and explicit expressions.

namespace AllScalesEPSElliott

open Finset Filter Real
open AnalyticNumberTheory.PrimeDistribution

noncomputable section

theorem proved_mertens_input : MertensInput := by
  refine ⟨meisselMertensConstant, 2 * mertensOneBound, by linarith [mertensOneBound_pos], ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have h := abs_mertens_two_sub_le hx
  unfold primeMass primesTo
  rwa [sub_add_eq_sub_sub] at h

theorem proved_mertens_first_and_third :
    ∃ C₁ > (0 : ℝ), ∃ C₃ > (0 : ℝ), ∀ z : ℕ, 3 ≤ z →
      (∑ p ∈ Nat.primesLE z, log (p : ℝ) / (p : ℝ)) ≤ log (z : ℝ) + C₁ ∧
      (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)) ≤ C₃ / log (z : ℝ) := by
  have hB := mertensOneBound_pos
  have hT : 0 < mertensThreeBound := by
    unfold mertensThreeBound
    have : 0 < 2 * mertensOneBound + 1 := by linarith
    positivity
  have hlog3 : 1 ≤ log (3 : ℝ) := by
    rw [le_log_iff_exp_le (by norm_num)]
    linarith [exp_one_lt_d9]
  refine ⟨mertensOneBound, hB, exp (-Real.eulerMascheroniConstant) + mertensThreeBound,
    by positivity, ?_⟩
  intro z hz
  have hz3 : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hlogz : 1 ≤ log (z : ℝ) := hlog3.trans (log_le_log (by norm_num) hz3)
  have h1 := abs_mertens_one_sub_log_le (x := (z : ℝ)) (by linarith)
  have h3 := abs_mertens_three_sub_le (x := (z : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at h1 h3
  constructor
  · linarith [(abs_le.mp h1).2]
  · have hsq : mertensThreeBound / (log (z : ℝ)) ^ 2 ≤ mertensThreeBound / log (z : ℝ) := by
      apply div_le_div_of_nonneg_left hT.le (by linarith)
      nlinarith
    have h3u := (abs_le.mp h3).2
    rw [add_div]
    linarith

end
end AllScalesEPSElliott
