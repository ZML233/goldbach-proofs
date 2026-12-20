import Conjectures.Erdos.P114.M0055
import Mathlib.Analysis.Complex.Liouville
import Conjectures.Erdos.P114.M0056
import Conjectures.Erdos.P114.M0148
import Conjectures.Erdos.P114.M0090
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Erdos.P114.M0147
section
noncomputable section
open Complex Metric Filter Set
open scoped Topology BigOperators
namespace EHP
theorem analytic_norm_sub_bound_closed_disk (f : ℂ → ℂ) (r A : ℝ)
    (hr : 0 < r) (_hA : 0 ≤ A)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r))
    (hb : ∀ w ∈ sphere (0 : ℂ) r, ‖f w‖ ≤ A) (z : ℂ) (hz : ‖z‖ < r) :
    ‖f z - f 0‖ ≤ A * ‖z‖ / (r-‖z‖) := by
  let a : ℕ → ℂ := fun j => iteratedDeriv j f 0 / (j.factorial : ℂ)
  have hd : DiffContOnCl ℂ f (ball (0 : ℂ) r) := by
    apply DifferentiableOn.diffContOnCl
    simpa only [closure_ball (0 : ℂ) hr.ne'] using hf.differentiableOn
  have hc (j : ℕ) : ‖a j‖ ≤ A / r^j := by
    have hj := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hd hb
    have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    dsimp only [a]
    rw [norm_div, Complex.norm_natCast]
    calc
      _ ≤ ((j.factorial : ℝ) * A / r^j) / (j.factorial : ℝ) :=
        div_le_div_of_nonneg_right hj hfac.le
      _ = _ := by field_simp
  let q : ℝ := ‖z‖ / r
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg _) hr.le
  have hq1 : q < 1 := (div_lt_one hr).mpr hz
  have hs := analytic_taylor_hasSum_on_disk f r hr hf z hz
  have ht : HasSum (fun k => z^(k+1) * a (k+1)) (f z - f 0) := by
    simpa only [Finset.sum_range_one, pow_zero, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul] using (hasSum_nat_add_iff' 1).mpr hs
  have hmajor : HasSum (fun k : ℕ => A * q^(k+1)) (A*q*(1-q)⁻¹) := by
    simpa only [pow_succ', mul_assoc] using
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left (A*q)
  have hterm (k : ℕ) : ‖z^(k+1) * a (k+1)‖ ≤ A*q^(k+1) := by
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ‖z‖^(k+1) * (A/r^(k+1)) :=
        mul_le_mul_of_nonneg_left (hc (k+1)) (by positivity)
      _ = _ := by dsimp only [q]; rw [div_pow]; ring
  have hnorm : Summable (fun k => ‖z^(k+1) * a (k+1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmajor.summable
  calc
    ‖f z-f 0‖ = ‖∑' k, z^(k+1) * a (k+1)‖ := congrArg norm ht.tsum_eq.symm
    _ ≤ ∑' k, ‖z^(k+1) * a (k+1)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k, A*q^(k+1) := hnorm.tsum_le_tsum hterm hmajor.summable
    _ = A*q*(1-q)⁻¹ := hmajor.tsum_eq
    _ = _ := by dsimp only [q]; field_simp
theorem analytic_norm_sub_bound_open_disk (f : ℂ → ℂ) (R A : ℝ)
    (hR : 0 < R) (hA : 0 ≤ A)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R))
    (hb : ∀ w ∈ ball (0 : ℂ) R, ‖f w‖ ≤ A) (z : ℂ) (hz : ‖z‖ < R) :
    ‖f z-f 0‖ ≤ A*‖z‖/(R-‖z‖) := by
  have hc : ContinuousAt (fun r : ℝ => A*‖z‖/(r-‖z‖)) R :=
    continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_pos.mpr hz).ne'
  apply ge_of_tendsto (hc.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[<] R ≤ 𝓝 R))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hR).filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds hz).filter_mono nhdsWithin_le_nhds] with r hr hr0 hzr
  exact analytic_norm_sub_bound_closed_disk f r A hr0 hA
    (hf.mono (closedBall_subset_ball hr))
    (fun w hw => hb w (closedBall_subset_ball hr (sphere_subset_closedBall hw))) z hzr
end EHP
end
end
section
noncomputable section
open Complex Metric Set Filter
open scoped Topology BigOperators
namespace EHP
def exteriorLinearTail (m : ℕ) (H : ℂ → ℂ) (c x R : ℝ) : ℂ :=
  (R ^ x : ℝ) * ∑' k : ℕ,
    (linearTailWeight ((c / R)^2) x k : ℂ) *
      (iteratedDeriv (m*(k+1)) H 0 / ((m*(k+1)).factorial : ℂ))
theorem exteriorLinearTail_bound (m : ℕ) (hm : 2 ≤ m) (H : ℂ → ℂ)
    (c x R E : ℝ) (hc : 0 < c) (hRc : c < R) (hx : x < 2)
    (hs : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) H 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k+2) H 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) :
    ‖exteriorLinearTail m H c x R‖ ≤
      Real.sqrt E * R^x * (c/R)^2 / ((2-x)*Real.sqrt (1-(c/R)^4)) := by
  have hR : 0 < R := hc.trans hRc
  have hq0 : 0 ≤ c/R := (div_pos hc hR).le
  have hq1 : c/R < 1 := (div_lt_one hR).mpr hRc
  have hq2 : (c/R)^2 < 1 := pow_lt_one₀ hq0 hq1 (by norm_num)
  obtain ⟨hu, hsub⟩ := positive_multiple_coefficient_energy m hm
    (fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)) hs
  have hb := (linear_tail_series_bound
    (fun k => iteratedDeriv (m*(k+1)) H 0 / ((m*(k+1)).factorial : ℂ))
    ((c/R)^2) x E (sq_nonneg _) hq2 hx hu (hsub.trans hE)).2
  unfold exteriorLinearTail
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hR x)]
  calc
    _ ≤ R^x * (Real.sqrt E * (c/R)^2 / ((2-x)*Real.sqrt (1-((c/R)^2)^2))) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hR.le x)
    _ = _ := by rw [← pow_mul]; norm_num only [Nat.reduceMul]; ring
theorem exteriorLinearTail_analytic (m : ℕ) (hm : 2 ≤ m)
    (H : ℂ → ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (c x R E : ℝ) (hc : 0 < c) (hRc : c < R) (hx : x < 2)
    (ha : ∀ j, AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) U)
    (hs : ∀ β ∈ U, Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : ∀ β ∈ U, (∑' k : ℕ, ‖iteratedDeriv (k+2) (H β) 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) :
    AnalyticOnNhd ℂ (fun β => exteriorLinearTail m (H β) c x R) U := by
  have hR : 0 < R := hc.trans hRc
  have hq0 : 0 ≤ c/R := (div_pos hc hR).le
  have hq1 : c/R < 1 := (div_lt_one hR).mpr hRc
  have hq2 : (c/R)^2 < 1 := pow_lt_one₀ hq0 hq1 (by norm_num)
  apply analyticOnNhd_const.mul
  apply linear_tail_series_analytic _ U hU ((c/R)^2) x (Real.sqrt E)
    (sq_nonneg _) hq2 hx (fun k => ha (m*(k+1)))
  intro k β hβ
  obtain ⟨hu, hsub⟩ := positive_multiple_coefficient_energy m hm
    (fun j => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) (hs β hβ)
  have hE0 : 0 ≤ E := (tsum_nonneg (fun k => sq_nonneg _)).trans (hE β hβ)
  exact (Real.le_sqrt (norm_nonneg _) hE0).mpr
    (((hu.le_tsum k (fun j _ => sq_nonneg _)).trans hsub).trans (hE β hβ))
theorem exteriorLinearTail_variation (m : ℕ) (hm : 2 ≤ m)
    (H : ℂ → ℂ → ℂ) (b c x R E : ℝ) (hb : 0 < b)
    (hc : 0 < c) (hRc : c < R) (hx : x < 2)
    (ha : ∀ j, AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) (ball (0 : ℂ) b))
    (hs : ∀ β ∈ ball (0 : ℂ) b, Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : ∀ β ∈ ball (0 : ℂ) b, (∑' k : ℕ, ‖iteratedDeriv (k+2) (H β) 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) (β : ℂ) (hβ : ‖β‖ < b) :
    ‖exteriorLinearTail m (H β) c x R - exteriorLinearTail m (H 0) c x R‖ ≤
      (Real.sqrt E * R^x * (c/R)^2 / ((2-x)*Real.sqrt (1-(c/R)^4))) *
        ‖β‖ / (b-‖β‖) := by
  refine analytic_norm_sub_bound_open_disk
    (fun w => exteriorLinearTail m (H w) c x R) b _ hb ?_ ?_ ?_ β hβ
  · have hR : 0 < R := hc.trans hRc
    have hx0 : 0 < 2-x := by linarith
    positivity
  · exact exteriorLinearTail_analytic m hm H _ isOpen_ball c x R E hc hRc hx ha hs hE
  · intro w hw
    exact exteriorLinearTail_bound m hm (H w) c x R E hc hRc hx (hs w hw) (hE w hw)
end EHP
end
end
section
noncomputable section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
theorem radialLinearSeries_integral (u : ℕ → ℂ) (f : ℝ → ℂ)
    (c x R B : ℝ) (hc : 0 < c) (hRc : c < R) (hx : x < 2)
    (hu : ∀ k, ‖u k‖ ≤ B)
    (hf : ContinuousOn f (Ioi R))
    (hseries : ∀ r ∈ Ioi R,
      HasSum (fun k => (radialLinearKernel c x k r : ℂ) * u k) (f r)) :
    IntegrableOn f (Ioi R) ∧
      (∫ r in Ioi R, f r) = (R^x : ℝ) *
        ∑' k : ℕ, (linearTailWeight ((c/R)^2) x k : ℂ) * u k := by
  have hR : 0 < R := hc.trans hRc
  have hB : 0 ≤ B := (norm_nonneg (u 0)).trans (hu 0)
  let q : ℝ := (c/R)^2
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q < 1 := pow_lt_one₀ (div_pos hc hR).le ((div_lt_one hR).mpr hRc) (by norm_num)
  let a : ℕ → ℝ → ℝ := fun k r => B*c^2*q^k*r^(x-3)
  let major : ℝ → ℝ := fun r => (B*c^2/(1-q))*r^(x-3)
  have hmajor : IntegrableOn major (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : x-3 < -1) hR).const_mul _
  have hsum (r : ℝ) : HasSum (fun k => a k r) (major r) := by
    convert! (hasSum_geometric_of_lt_one hq0 hq1).mul_left (B*c^2*r^(x-3)) using 1
    · ext k; dsimp only [a]; ring
    · dsimp only [major]; ring
  have hbound (k : ℕ) (r : ℝ) (hr : r ∈ Ioi R) :
      ‖(radialLinearKernel c x k r : ℂ)*u k‖ ≤ a k r := by
    have hr0 : 0 < r := hR.trans hr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (radialLinearKernel_nonneg c x k r (hR.trans hr).le)]
    calc
      _ ≤ (c^2*((c/R)^2)^k*r^(x-3))*B :=
        mul_le_mul (radialLinearKernel_le c x R r k hc.le hR hr.le) (hu k)
          (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [a, q]; ring
  have hi : IntegrableOn f (Ioi R) := by
    apply hmajor.mono' (hf.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (hseries r hr).norm_le_of_bounded (hsum r) (fun k => hbound k r hr)
  have hterms (k : ℕ) : IntegrableOn
      (fun r => (radialLinearKernel c x k r : ℂ)*u k) (Ioi R) :=
    ((radialLinearKernel_integral c x R k hR hx).1.ofReal).mul_const (u k)
  have hs := hasSum_integral_of_dominated_convergence a
    (fun k => (hterms k).aestronglyMeasurable)
    (fun k => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hbound k r hr)
    (Eventually.of_forall (fun r => (hsum r).summable))
    (by
      have he : (fun r => ∑' k, a k r) = major := funext (fun r => (hsum r).tsum_eq)
      rw [he]
      exact hmajor)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hseries r hr)
  have he (k : ℕ) : (∫ r in Ioi R, (radialLinearKernel c x k r : ℂ)*u k) =
      (R^x : ℝ) * ((linearTailWeight ((c/R)^2) x k : ℂ)*u k) := by
    rw [integral_mul_const, integral_complex_ofReal,
      (radialLinearKernel_integral c x R k hR hx).2, Complex.ofReal_mul]
    ring
  refine ⟨hi, ?_⟩
  rw [← hs.tsum_eq]
  simp only [he, tsum_mul_left]
end EHP
end
end
section
noncomputable section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
def radialRootLinear (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x r : ℝ) : ℂ :=
  (r^(x-1) : ℝ) *
    ((∑ ν : ZMod m, H (((c/r)^x : ℝ) * ZMod.stdAddChar ν))/(m : ℂ)-1)
theorem radialRootLinear_hasSum (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 1)
    (c x r : ℝ) (hc : 0 < c) (hx : 0 < x) (hmx : (m : ℝ)*x = 2) (hrc : c < r) :
    HasSum (fun k : ℕ => (radialLinearKernel c x k r : ℂ) *
      (iteratedDeriv (m*(k+1)) H 0 / ((m*(k+1)).factorial : ℂ)))
      (radialRootLinear m H c x r) := by
  have hr : 0 < r := hc.trans hrc
  have hcr : 0 < c/r := div_pos hc hr
  have hq : 0 < (c/r)^x := Real.rpow_pos_of_pos hcr _
  have hq1 : (c/r)^x < 1 := Real.rpow_lt_one hcr.le ((div_lt_one hr).mpr hrc) hx
  have hqc : ‖((c/r)^x : ℝ)‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hq] using hq1
  have hs := (analytic_root_average_sub_one_hasSum m H hHa hH0 (((c/r)^x : ℝ) : ℂ)
    (by simpa only [Complex.norm_real] using hqc)).mul_left ((r^(x-1) : ℝ) : ℂ)
  have he (k : ℕ) : ((c/r)^x : ℝ)^(m*(k+1)) = (c/r)^(2*(k+1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcr.le, ← Real.rpow_natCast (c/r)]
    congr 1
    push_cast
    nlinarith [hmx]
  convert! hs using 1
  ext k
  simp only [radialLinearKernel, Complex.ofReal_mul, Complex.ofReal_pow, ← mul_assoc]
  simp only [← Complex.ofReal_pow, he]
theorem radialRootLinear_continuousOn (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (c x R : ℝ) (hc : 0 < c) (hx : 0 < x) (hRc : c < R) :
    ContinuousOn (radialRootLinear m H c x) (Ioi R) := by
  intro r hr
  have hr0 : 0 < r := hc.trans (hRc.trans hr)
  have hcr : 0 < c/r := div_pos hc hr0
  have hq : 0 < (c/r)^x := Real.rpow_pos_of_pos hcr _
  have hq1 : (c/r)^x < 1 :=
    Real.rpow_lt_one hcr.le ((div_lt_one hr0).mpr (hRc.trans hr)) hx
  have hqc : ContinuousAt (fun t : ℝ => (c/t)^x) r :=
    (continuousAt_const.div continuousAt_id hr0.ne').rpow_const (Or.inl hcr.ne')
  have hs (ν : ZMod m) : ContinuousAt
      (fun t : ℝ => H (((c/t)^x : ℝ) * ZMod.stdAddChar ν)) r := by
    have hz : (((c/r)^x : ℝ) : ℂ) * ZMod.stdAddChar ν ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hq, AddChar.norm_apply, mul_one] using hq1
    exact (hHa _ hz).continuousAt.comp
      (f := fun t : ℝ => (((c/t)^x : ℝ) : ℂ) * ZMod.stdAddChar ν)
      ((Complex.continuous_ofReal.continuousAt.comp hqc).mul continuousAt_const)
  exact ((Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_id.rpow_const (Or.inl hr0.ne'))).mul
    (((tendsto_finsetSum _ (fun ν _ => hs ν)).div_const (m : ℂ)).sub
      continuousAt_const)).continuousWithinAt
theorem radialRootLinear_integral (m : ℕ) (hm : 2 ≤ m) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 1)
    (c x R E : ℝ) (hc : 0 < c) (hx : 0 < x) (hx2 : x < 2)
    (hmx : (m : ℝ)*x = 2) (hRc : c < R)
    (hu : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) H 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k+2) H 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) :
    IntegrableOn (radialRootLinear m H c x) (Ioi R) ∧
      (∫ r in Ioi R, radialRootLinear m H c x r) = exteriorLinearTail m H c x R := by
  obtain ⟨hs, hsub⟩ := positive_multiple_coefficient_energy m hm
    (fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)) hu
  have hE0 : 0 ≤ E := (tsum_nonneg (fun k => sq_nonneg _)).trans hE
  apply radialLinearSeries_integral _ _ c x R (Real.sqrt E) hc hRc hx2
  · intro k
    exact (Real.le_sqrt (norm_nonneg _) hE0).mpr
      (((hs.le_tsum k (fun j _ => sq_nonneg _)).trans hsub).trans hE)
  · exact radialRootLinear_continuousOn m H hHa c x R hc hx hRc
  · intro r hr
    exact radialRootLinear_hasSum m H hHa hH0 c x r hc hx hmx (hRc.trans hr)
end EHP
end
end
section
noncomputable section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
def radialRootExcess (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x r : ℝ) : ℝ :=
  2*r^(x-1) *
    ((∑ ν : ZMod m, ‖H (((c/r)^x : ℝ) * ZMod.stdAddChar ν)‖^2)/(m : ℝ)-1)
theorem radialRootExcess_eq (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x r : ℝ) :
    radialRootExcess m H c x r =
      4*(radialRootLinear m H c x r).re + radialRootEnergy m H c x r := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have he (z : ℂ) : ‖z‖^2 = 2*z.re-1+‖z-1‖^2 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]
    ring
  have hs (z : ZMod m → ℂ) :
      (∑ ν, ‖z ν‖^2) = 2*(∑ ν, z ν).re-(m : ℝ)+∑ ν, ‖z ν-1‖^2 := by
    calc
      _ = ∑ ν, (2*(z ν).re-1+‖z ν-1‖^2) := Finset.sum_congr rfl (fun ν _ => he (z ν))
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      Finset.mul_sum, Complex.re_sum]
  unfold radialRootExcess radialRootLinear radialRootEnergy
  rw [hs]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re,
    one_re, ← Complex.ofReal_natCast, div_ofReal_re]
  field_simp
  ring
theorem radialRootExcess_integral (m : ℕ) (hm : 2 ≤ m) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (c x R E : ℝ) (hc : 0 < c) (hx : 0 < x) (hx2 : x < 2)
    (hmx : (m : ℝ)*x = 2) (hRc : c < R)
    (hu : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) H 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k+2) H 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) :
    IntegrableOn (radialRootExcess m H c x) (Ioi R) ∧
      (∫ r in Ioi R, radialRootExcess m H c x r) =
        4*(exteriorLinearTail m H c x R).re +
          ∫ r in Ioi R, radialRootEnergy m H c x r := by
  obtain ⟨hi, he⟩ := radialRootLinear_integral m hm H hHa hH0 c x R E hc hx hx2 hmx hRc hu hE
  obtain ⟨hj, _⟩ := radialRootEnergy_integral_bound m H hHa hH0 hH1 c x R E hc hx hmx hRc hu hE
  have hf : radialRootExcess m H c x =
      (fun r => 4*(radialRootLinear m H c x r).re + radialRootEnergy m H c x r) :=
    funext (radialRootExcess_eq m H c x)
  have hir : IntegrableOn (fun r => (radialRootLinear m H c x r).re) (Ioi R) := by
    simpa only [RCLike.re_eq_complex_re] using hi.re
  have hire : (∫ r in Ioi R, (radialRootLinear m H c x r).re) =
      (∫ r in Ioi R, radialRootLinear m H c x r).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re hi
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact (hir.const_mul 4).add hj
  · rw [hf, integral_add (hir.const_mul 4) hj, integral_const_mul, hire, he]
end EHP
end
end
