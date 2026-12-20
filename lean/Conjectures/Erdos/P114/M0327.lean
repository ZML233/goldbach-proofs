import Conjectures.Erdos.P114.M0320
noncomputable section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
def modelProjectionSlope (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), |normalProjection θ u|
theorem modelProjectionSlope_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ modelProjectionSlope n θ :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)
theorem modelProjectionSlope_le (n : ℕ) (hn : 0 < n) (θ : ℝ) :
    modelProjectionSlope n θ ≤ 2 * n := by
  have hn2 : 0 < 2 * n := by omega
  have hcard : (nthRootsFinset (2 * n) (1 : ℂ)).card = 2 * n :=
    (Complex.isPrimitiveRoot_exp (2 * n) hn2.ne').card_nthRootsFinset
  calc
    _ ≤ ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      exact (abs_normalProjection_le θ u).trans_eq
        (Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne')
    _ = 2 * n := by simp [hcard]
theorem inverse_line_projection_renormalized_identity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    modelProjectionSlope p.natDegree θ * b - projectionLength (inverseLineTruncation p b) θ =
      modelProjectionSlope p.natDegree θ * a - projectionLength (inverseLineTruncation p a) θ -
        ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
          ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
            |normalProjection θ u|) := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hint (u : ℂ) (hu : u ∈ U) :
      IntervalIntegrable (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))|)
        volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro r hr
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    have hbound : a ≤ ‖u * (r : ℂ)‖ := by
      simpa [norm_mul, hunit, abs_of_pos (ha.trans_le hr.1)] using hr.1
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => deriv f (u * (t : ℂ))) r :=
      (hanalytic _ hbound).deriv.continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact (continuous_abs.continuousAt.comp
      ((continuous_normalProjection θ).continuousAt.comp (hd.const_mul u))).continuousWithinAt
  have heach (u : ℂ) (hu : u ∈ U) :
      (∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) =
      (∫ r in a..b, |normalProjection θ (u * deriv f (u * (r : ℂ)))|) -
        (b - a) * |normalProjection θ u| := by
    rw [intervalIntegral.integral_sub (hint u hu) intervalIntegrable_const]
    simp
  have hsum :
      (∑ u ∈ U, ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) =
      (∑ u ∈ U, ∫ r in a..b, |normalProjection θ (u * deriv f (u * (r : ℂ)))|) -
        (b - a) * modelProjectionSlope p.natDegree θ := by
    rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [inverse_line_real_projection_decomposition p hn f a b θ ha hab hinj hanalytic hpower]
  change _ = _ - ∑ u ∈ U, _
  rw [hsum]
  ring
theorem exists_centered_projection_deficit_limits (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ D : ℝ → ℝ, ∀ θ : ℝ, Tendsto
      (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
        projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ)) := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U, ∀ θ : ℝ,
      IntegrableOn (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|) (Set.Ici a) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    obtain ⟨R, hR, hlim⟩ := projected_ray_error_integrable f hO' u hunit
    filter_upwards [eventually_ge_atTop R] with a ha
    exact (hlim a ha).2
  obtain ⟨a, ha⟩ := (hevent.and (eventually_ge_atTop R₀)).exists
  have hap : 0 < a := hR₀.trans_le ha.2
  have hinja : Set.InjOn f {w | a ≤ ‖w‖} :=
    hinj.mono (fun w hw => ha.2.trans hw)
  have hana : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w := fun w hw => (hall w (ha.2.trans hw)).1
  have hpowa : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => (hall w (ha.2.trans hw)).2
  let D : ℝ → ℝ := fun θ => modelProjectionSlope p.natDegree θ * a -
    projectionLength (inverseLineTruncation p a) θ -
    ∑ u ∈ U, ∫ r in Set.Ioi a, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
      |normalProjection θ u|)
  refine ⟨D, fun θ => ?_⟩
  have ht : Tendsto (fun b : ℝ => modelProjectionSlope p.natDegree θ * a -
      projectionLength (inverseLineTruncation p a) θ -
      ∑ u ∈ U, ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) atTop (𝓝 (D θ)) := by
    apply tendsto_const_nhds.sub
    apply tendsto_finsetSum U
    intro u hu
    exact intervalIntegral_tendsto_integral_Ioi a
      ((ha.1 u hu θ).mono_set Set.Ioi_subset_Ici_self) tendsto_id
  apply ht.congr'
  filter_upwards [eventually_ge_atTop a] with b hab
  exact (inverse_line_projection_renormalized_identity p hn f a b θ hap hab hinja hana hpowa).symm
end EHP
