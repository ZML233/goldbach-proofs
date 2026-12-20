import Conjectures.Erdos.P114.M0695
import Conjectures.Erdos.P114.M0249
section
noncomputable section
open Polynomial Complex Set Metric MeasureTheory Filter
open scoped Topology
namespace EHP
theorem straight_tail_constant_scaling (c R x E : ℝ) (hc : 0 < c) (hR : 0 < R) :
    c^x * (4*(Real.sqrt E*(R/c)^x*(1/(R/c))^2 /
        ((2-x)*Real.sqrt (1-(1/(R/c))^4))) +
      2*(2*E*(R/c)^(-3*x)/(3*x*(1-(1/(R/c))^4)))) =
    4*(Real.sqrt E*R^x*(c/R)^2/((2-x)*Real.sqrt (1-(c/R)^4))) +
      2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4))) := by
  have hdiv : (1 : ℝ)/(R/c) = c/R := by field_simp
  have hlinear : c^x*(R/c)^x = R^x := by
    rw [Real.div_rpow hR.le hc.le]
    field_simp
  have hquad : c^x*(R/c)^(-3*x) = c^(4*x)*R^(-3*x) := by
    rw [Real.div_rpow hR.le hc.le]
    calc
      c^x*(R^(-3*x)/c^(-3*x)) = (c^x/c^(-3*x))*R^(-3*x) := by ring
      _ = c^(x-(-3*x))*R^(-3*x) := by rw [← Real.rpow_sub hc]
      _ = _ := by congr 2; ring
  rw [hdiv]
  calc
    c^x * (4*(Real.sqrt E*(R/c)^x*(c/R)^2 /
        ((2-x)*Real.sqrt (1-(c/R)^4))) +
      2*(2*E*(R/c)^(-3*x)/(3*x*(1-(c/R)^4)))) =
      4*(Real.sqrt E*(c^x*(R/c)^x)*(c/R)^2 /
        ((2-x)*Real.sqrt (1-(c/R)^4))) +
      2*(2*E*(c^x*(R/c)^(-3*x))/(3*x*(1-(c/R)^4))) := by ring
    _ = _ := by rw [hlinear, hquad]; ring
theorem exterior_straight_family_bound_radius
    (n : ℕ) (hn : 2 ≤ n) [NeZero (2*n)]
    (F : ℂ → ℂ[X]) (b c R : ℝ) (hb : 0 < b) (hc : 0 < c) (hR : c < R)
    (hFa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) b))
    (hF : ∀ β ∈ ball (0 : ℂ) b, (F β).Monic ∧ (F β).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ c)
    (β : ℂ) (hβ : ‖β‖ < b) :
    let x : ℝ := (n : ℝ)⁻¹
    let E := mobiusUniversalBound n/(2*Real.pi)-1
    (∫ r in Ioi R, twoRayRelativeDensity (F β) r) -
      (∫ r in Ioi R, twoRayRelativeDensity (F 0) r) ≤
        (4*(Real.sqrt E*R^x*(c/R)^2/((2-x)*Real.sqrt (1-(c/R)^4))) +
          2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4))))*‖β‖/(b-‖β‖) := by
  let x : ℝ := (n : ℝ)⁻¹
  let s : ℝ := c^(-x)
  let Q : ℂ → ℂ[X] := fun t => (F t).scaleRoots (s : ℂ)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < s := Real.rpow_pos_of_pos hc _
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsN : ‖(s : ℂ)‖ = s := by simp [abs_of_pos hs]
  have hsn : s^n = c⁻¹ := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    have he : -x*(n : ℝ) = -1 := by dsimp only [x]; field_simp
    rw [he, Real.rpow_neg_one]
  have hcs : c^x*s = 1 := by
    dsimp only [s]
    rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  have hQ : ∀ t ∈ ball (0 : ℂ) b, (Q t).Monic ∧ (Q t).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (Q t) ζ → ‖(Q t).eval ζ‖ ≤ 1 := by
    intro t ht
    refine ⟨(monic_scaleRoots_iff _).mpr (hF t ht).1,
      by simp only [Q, natDegree_scaleRoots, (hF t ht).2.1], ?_⟩
    intro ζ hζ
    have hh := criticalValues_scaleRoots_bound (F t) (s : ℂ) hsC c (hF t ht).2.2 ζ hζ
    simpa only [hsN, (hF t ht).2.1, hsn, inv_mul_cancel₀ hc.ne'] using hh
  have hQa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) (ball (0 : ℂ) b) := by
    intro j hj t ht
    have hh : AnalyticAt ℂ (fun a => (F a).coeff j*(s : ℂ)^(n-j)) t :=
      (hFa j hj t ht).mul analyticAt_const
    apply hh.congr
    filter_upwards [isOpen_ball.mem_nhds ht] with a ha
    simp only [Q, coeff_scaleRoots, (hF a ha).2.1]
  have hRc : 1 < R/c := (one_lt_div hc).mpr hR
  have hv := exterior_straight_family_bound n hn Q b (R/c) hb hRc hQa hQ β hβ
  have hi (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :
      c^x*(∫ r in Ioi (R/c), twoRayRelativeDensity (Q t) r) =
        ∫ r in Ioi R, twoRayRelativeDensity (F t) r := by
    have hh := twoRayRelativeDensity_integral_scaleRoots (F t)
      (by rw [(hF t ht).2.1]; omega) s R hs (hc.trans hR)
    rw [(hF t ht).2.1, hsn] at hh
    have hcut : c⁻¹*R = R/c := by ring
    rw [hcut] at hh
    rw [hh, ← mul_assoc, hcs, one_mul]
  have hm := mul_le_mul_of_nonneg_left hv (Real.rpow_pos_of_pos hc x).le
  dsimp only at hm ⊢
  rw [mul_sub, hi β (by simpa only [mem_ball, dist_zero_right] using hβ),
    hi 0 (mem_ball_self hb)] at hm
  convert! hm using 1
  have hh := straight_tail_constant_scaling c R x
    (mobiusUniversalBound n/(2*Real.pi)-1) hc (hc.trans hR)
  dsimp only [x] at hh ⊢
  linear_combination -(‖β‖/(b-‖β‖))*hh
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set Metric MeasureTheory
open scoped Topology
namespace EHP
theorem mobius_straight_tail_comparison
    (n : ℕ) (hn : 2 ≤ n) [NeZero (2*n)] (F : ℂ → ℂ[X])
    (b R : ℝ) (hb : 0 < b) (hb1 : b < 1) (hR : 1/(1-b) < R)
    (hF : ∀ β ∈ ball (0 : ℂ) b, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) b → HasDerivAt
      (fun t => (F t).coeff j) ((deformationRemainder (F β)).coeff j) β)
    (hinit : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (β : ℂ) (hβ : ‖β‖ < b) :
    let x : ℝ := (n : ℝ)⁻¹
    let E := mobiusUniversalBound n/(2*Real.pi)-1
    let c := 1/(1-b)
    (∫ r in Ioi R, twoRayRelativeDensity (F β) r) -
      (∫ r in Ioi R, twoRayRelativeDensity (F 0) r) ≤
        (4*(Real.sqrt E*R^x*(c/R)^2/((2-x)*Real.sqrt (1-(c/R)^4))) +
          2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4))))*‖β‖/(b-‖β‖) := by
  have hcv := mobius_flow_critical_value_bound n hn F (ball (0 : ℂ) b)
    isOpen_ball (convex_ball (0 : ℂ) b).isPreconnected (mem_ball_self hb)
    hF hcenter hder hinit b hb1 ball_subset_closedBall
  have ha (j : ℕ) : AnalyticOnNhd ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) b) :=
    (show DifferentiableOn ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) b) from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  exact exterior_straight_family_bound_radius n hn F b (1/(1-b)) R hb
    (one_div_pos.mpr (sub_pos.mpr hb1)) hR (fun j _ => ha j)
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2, hcv t ht⟩) β hβ
end EHP
end
end
