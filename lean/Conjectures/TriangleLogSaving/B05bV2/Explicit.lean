import Conjectures.TriangleLogSaving.B05bV2.Series

/-! The explicit formula for the constructed density, including arbitrary real
cutoffs in the ordinate. -/

noncomputable section
namespace TLSJoin
open Real Finset MeasureTheory Set Filter Topology

def column (x y : ℝ) : ℂ := ((x:ℂ)^(rho y) - (x₀:ℂ)^(rho y)) / rho y

theorem column_eq {x : ℝ} (hx : 0 < x) (y : ℝ) :
    column x y = (√x₀:ℂ) * twist 0 cutoff y - (√x:ℂ)*twist 0 (log x) y := by
  rw [column,cpow_wave hx,cpow_wave x₀_pos,log_x₀]
  simp only [twist,weight,zero_sub,inv_neg,div_eq_mul_inv]
  ring

theorem column_decays {x : ℝ} (hx : 0 < x) : decays (column x) := by
  refine ⟨1, 2*(√x₀ + √x),by positivity,?_⟩
  intro y hy
  have ht (u : ℝ) : ‖twist 0 u y‖ ≤ 2/|y| :=
    twist_small (by linarith) (by simp [abs_nonneg])
  rw [column_eq hx]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ √x₀ * (2/|y|) + √x * (2/|y|) := by gcongr <;> exact ht _
    _ = _ := by ring

theorem column_integral {x : ℝ} (hx : x₀ ≤ x) :
    Tendsto (fun n => ∑ y ∈ prefixSet n, column x y) atTop
      (𝓝 ((∫ t in x₀..x, osc W t : ℝ):ℂ)) := by
  have ht : ∀ᵐ t ∂(volume.restrict (Ioc x₀ x)), x₀ ≤ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h using h.1.le
  have hw : Integrable (fun _ : ℝ => (1:ℂ)) (volume.restrict (Ioc x₀ x)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
  have hi (y : ℝ) : Integrable (fun t => mode y t * 1) (volume.restrict (Ioc x₀ x)) := by
    simp only [mul_one,mode]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
      (intervalIntegral.intervalIntegrable_cpow' (by simp))
  have he (y : ℝ) : (∫ t in Ioc x₀ x, mode y t * 1) = column x y := by
    simp only [mul_one,mode]
    rw [← intervalIntegral.integral_of_le hx,integral_cpow (.inl (by simp)),
      sub_add_cancel,column]
  have hp := finite_limit _ _ ht hw hi he (column_decays (x₀_pos.trans_le hx))
  simp only [mul_one] at hp
  rwa [← intervalIntegral.integral_ofReal,intervalIntegral.integral_of_le hx]

def boundaryValue (x : ℝ) := (√x:ℂ) * series 0 (log x)

theorem column_sum {x : ℝ} (hx : 0 < x) (S : Finset ℝ) :
    ∑ y ∈ S, column x y =
    (√x₀:ℂ)*(∑ y ∈ S, twist 0 cutoff y) - (√x:ℂ)*(∑ y ∈ S, twist 0 (log x) y) := by
  simp_rw [column_eq hx]
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]

theorem osc_as_series {x : ℝ} (hx : x₀ ≤ x) :
    ((∫ t in x₀..x, osc W t : ℝ):ℂ) = boundaryValue x₀ - boundaryValue x := by
  apply tendsto_nhds_unique (column_integral hx)
  simp_rw [column_sum (x₀_pos.trans_le hx)]
  unfold boundaryValue
  rw [log_x₀]
  exact ((prefix_series 0 (show 1 ≤ cutoff by linarith [cutoff_ge])).const_mul _).sub
    ((prefix_series 0 (log_large hx).le).const_mul _)

theorem prim_as_series {x : ℝ} (hx : x₀ ≤ x) :
    (prim x:ℂ) = boundaryValue x - (1 + boundaryValue x₀) := by
  rw [prim_eq hx,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one,osc_as_series hx]
  ring

theorem sharp_formula {x : ℝ} (hx : x₀ ≤ x) :
    Tendsto (fun t => ∑ y ∈ trunc t, column x y) atTop
      (𝓝 ((x - 2 - (∫ u in (2:ℝ)..x, f u):ℝ):ℂ)) := by
  rw [osc_formula hx,osc_as_series hx]
  simp_rw [column_sum (x₀_pos.trans_le hx)]
  unfold boundaryValue
  rw [log_x₀]
  exact ((trunc_series 0 (show 1 ≤ cutoff by linarith [cutoff_ge])).const_mul _).sub
    ((trunc_series 0 (log_large hx).le).const_mul _)

end TLSJoin
