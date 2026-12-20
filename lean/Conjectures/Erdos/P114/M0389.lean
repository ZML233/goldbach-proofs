import Conjectures.Erdos.P114.M0363
import Conjectures.Erdos.P114.M0194
import Mathlib.Analysis.Calculus.FDeriv.Measurable
section
noncomputable section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal
namespace EHP
theorem normalized_square_root_derivative_at_zero (J H : ℂ → ℂ) (R : ℝ)
    (hR : 0 < R) (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) R)) (hH0 : H 0 = 1)
    (hpow : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β) :
    deriv H 0 = deriv J 0 / 2 := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hd := (hH 0 h0).differentiableAt.hasDerivAt.pow 2
  have he : (fun β => H β ^ 2) =ᶠ[𝓝 (0 : ℂ)] J := by
    filter_upwards [isOpen_ball.mem_nhds h0] with β hβ
    exact hpow β hβ
  have heq := (hd.congr_of_eventuallyEq he.symm).unique
    (hJ 0 h0).differentiableAt.hasDerivAt
  simp only [hH0, Nat.cast_ofNat, one_pow, mul_one] at heq
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  simpa only [mul_comm] using heq
theorem analytic_jacobian_average_lower_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (J : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hinit : ∀ x, J x 0 = 1)
    (hne : ∀ x β, β ∈ ball (0 : ℂ) R → J x β ≠ 0) :
    μ univ + ENNReal.ofReal (r ^ 2 / 4) *
      (∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) ≤
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, ENNReal.ofReal ‖J x (circleMap 0 r θ)‖ ∂μ := by
  have hR : 0 < R := hr.trans hrR
  choose H hH0 hHa hH using
    (fun x => exists_normalized_analytic_square_root (J x) R hR (ha x) (hne x) (hinit x))
  have hpow (x : X) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : H x β ^ 2 = J x β :=
    (hH x β hβ).1
  rw [integrated_normalized_sqrt_parseval μ J H R r hr hrR ha hm hHa hH0 hpow]
  let a : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (r ^ (2 * k)) *
    ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ
  have ha0 : a 0 = μ univ := by
    simp [a, hH0]
  have ha1 : a 1 = ENNReal.ofReal (r ^ 2 / 4) *
      (∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) := by
    have hfirst (x : X) : deriv (H x) 0 = deriv (J x) 0 / 2 :=
      normalized_square_root_derivative_at_zero (J x) (H x) R hR (ha x) (hHa x)
        (hH0 x) (hpow x)
    have hnorm (x : X) : ‖deriv (J x) 0 / (2 : ℂ)‖ ^ 2 = ‖deriv (J x) 0‖ ^ 2 / 4 := by
      rw [norm_div, Complex.norm_ofNat, div_pow]
      norm_num
    simp only [a, Nat.mul_one, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one,
      div_one, hfirst, hnorm]
    simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    ac_rfl
  have Hle := sum_le_tsum (f := a) ({0, 1} : Finset ℕ)
  simpa only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), ha0, ha1] using Hle
theorem analytic_jacobian_average_strict {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (J : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hinit : ∀ x, J x 0 = 1)
    (hne : ∀ x β, β ∈ ball (0 : ℂ) R → J x β ≠ 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) :
    μ univ < (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, ENNReal.ofReal ‖J x (circleMap 0 r θ)‖ ∂μ := by
  have hp : 0 < ENNReal.ofReal (r ^ 2 / 4) *
      (∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) :=
    ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by positivity), hpos⟩
  have H := analytic_jacobian_average_lower_bound μ J R r hr hrR ha hm hinit hne
  exact (ENNReal.lt_add_right (measure_ne_top μ univ) hp.ne').trans_le H
end EHP
end
end
section
noncomputable section
open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology Real ENNReal NNReal
namespace EHP
theorem exists_length_increase_of_analytic_variation
    (p : ℂ[X]) (hn : 0 < p.natDegree) (F : ℂ → ℂ[X]) (Ψ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hcurve : lemniscate p ⊆ U) (R r : ℝ) (hr : 0 < r) (hrR : r < R)
    (hspatial : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Ψ t) U)
    (hinj : ∀ t ∈ ball (0 : ℂ) R, InjOn (Ψ t) U)
    (hparam : ∀ z ∈ lemniscate p, AnalyticOnNhd ℂ (fun t => deriv (Ψ t) z) (ball (0 : ℂ) R))
    (hinit : ∀ z ∈ lemniscate p, deriv (Ψ 0) z = 1)
    (hne : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ lemniscate p, deriv (Ψ t) z ≠ 0)
    (hmap : ∀ t ∈ ball (0 : ℂ) R, MapsTo (Ψ t) (lemniscate p) (lemniscate (F t)))
    (hpos : 0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ)) :
    ∃ t ∈ sphere (0 : ℂ) r, length p < length (F t) := by
  classical
  let J : lemniscate p → ℂ → ℂ := fun z t => deriv (Ψ t) z
  let μ : Measure (lemniscate p) := (μH[1] : Measure ℂ).comap Subtype.val
  have hs : MeasurableSet (lemniscate p) := (isCompact_lemniscate p hn).measurableSet
  have hmass : μ univ = length p := by
    rw [show μ univ = (μH[1] : Measure ℂ) (Subtype.val '' (univ : Set (lemniscate p))) from
      comap_subtype_coe_apply hs _ univ]
    simp only [image_univ, Subtype.range_coe, length]
  let : IsFiniteMeasure μ := ⟨by rw [hmass]; exact length_lt_top p hn⟩
  have henergy : 0 < ∫⁻ z, ENNReal.ofReal (‖deriv (J z) 0‖ ^ 2) ∂μ := by
    rw [show (∫⁻ z, ENNReal.ofReal (‖deriv (J z) 0‖ ^ 2) ∂μ) =
      ∫⁻ z in lemniscate p,
        ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ) from
      by simpa only [J, μ] using!
        lintegral_subtype_comap (μ := (μH[1] : Measure ℂ)) hs
          (fun z : ℂ => ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2))]
    exact hpos
  have H := analytic_jacobian_average_strict μ J R r hr hrR
    (fun z => hparam z z.property)
    (fun t _ => (measurable_deriv (Ψ t)).comp measurable_subtype_coe)
    (fun z => hinit z z.property) (fun z t ht => hne t ht z z.property) henergy
  rw [hmass] at H
  by_contra hno
  push Not at hno
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ sphere (0 : ℂ) r := by
    simpa only [abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ
  have htime (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R :=
    closedBall_subset_ball hrR (sphere_subset_closedBall (hcircle θ))
  have hupper (θ : ℝ) : (∫⁻ z, ENNReal.ofReal ‖J z (circleMap 0 r θ)‖ ∂μ) ≤ length p := by
    let t := circleMap 0 r θ
    have hlength := lemniscate_image_length p hn (Ψ t) (deriv (Ψ t))
      ((hinj t (htime θ)).mono hcurve)
      (fun z hz => (hspatial t (htime θ) z (hcurve hz)).hasStrictDerivAt)
      (hne t (htime θ))
    have hi : (∫⁻ z, ENNReal.ofReal ‖J z t‖ ∂μ) = μH[1] (Ψ t '' lemniscate p) := by
      rw [hlength]
      simpa only [J, μ, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal] using!
        lintegral_subtype_comap hs (fun z : ℂ => ENNReal.ofReal ‖deriv (Ψ t) z‖)
    rw [hi]
    exact (measure_mono (hmap t (htime θ)).image_subset).trans (hno t (hcircle θ))
  have hle : (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ z, ENNReal.ofReal ‖J z (circleMap 0 r θ)‖ ∂μ) ≤
        length p := by
    calc
      _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          (∫⁻ _θ in Ioc 0 (2 * Real.pi), length p) :=
        by gcongr; exact hupper _
      _ = length p := by
        simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
          Real.volume_Ioc, sub_zero]
        rw [mul_left_comm, ENNReal.inv_mul_cancel
          (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)) ENNReal.ofReal_ne_top, mul_one]
  exact (not_lt_of_ge hle) H
end EHP
end
end
