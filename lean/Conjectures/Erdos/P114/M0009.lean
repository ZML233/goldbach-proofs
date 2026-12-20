import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem arctan_double_image_positive :
    (fun x : ℝ => 2*Real.arctan x) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) Real.pi := by
  ext θ
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨mul_pos (by norm_num) (Real.arctan_pos.mpr hx), by linarith [Real.arctan_lt_pi_div_two x]⟩
  · rintro ⟨hθ0,hθπ⟩
    refine ⟨Real.tan (θ/2), Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith), ?_⟩
    dsimp only
    rw [Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi/2) < θ/2) (by linarith)]
    ring
theorem lintegral_arctan_double (g : ℝ → ℝ≥0∞) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, g θ) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (2/(1+x^2))*g (2*Real.arctan x) := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => 2*Real.arctan x) (2/(1+x^2)) x := by
    simpa only [mul_one_div] using (Real.hasDerivAt_arctan x).const_mul 2
  have hi : InjOn (fun x : ℝ => 2*Real.arctan x) (Ioi (0 : ℝ)) := by
    intro x _ y _ he
    exact Real.arctan_injective (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) he)
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun x _ => (hd x).hasDerivWithinAt) hi g
  rw [arctan_double_image_positive] at h
  rw [h]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only
  rw [abs_of_pos (by positivity : 0 < 2/(1+x^2))]
theorem integrable_inv_sq_add_sq_Ioi (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => 1/(x^2+c^2)) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), 1/(x^2+c^2)) = Real.pi/(2*c) := by
  let f : ℝ → ℝ := fun x => Real.arctan (x/c)/c
  have hd (x : ℝ) : HasDerivAt f (1/(x^2+c^2)) x := by
    have h := ((Real.hasDerivAt_arctan (x/c)).comp x
      ((hasDerivAt_id x).div_const c)).div_const c
    have h' : HasDerivAt f (1 / (1 + (x / c)^2) * (1/c)/c) x := by
      simpa only [f, Function.comp_def, id_eq] using! h
    convert! h' using 1
    field_simp [hc.ne']
    ring
  have ht : Tendsto (fun x : ℝ => x/c) atTop atTop :=
    tendsto_id.atTop_div_const hc
  have hf : Tendsto f atTop (𝓝 (Real.pi/(2*c))) := by
    have h := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht).div_const c
    simpa [f, div_div] using h
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x) (fun x _ => by positivity) hf, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun x _ => hd x) (fun x _ => by positivity) hf
  simpa [f] using h
theorem lintegral_inv_positive_quadratic (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1/(a+b*x^2))) =
      ENNReal.ofReal (Real.pi/(2*Real.sqrt (a*b))) := by
  let c : ℝ := Real.sqrt (a/b)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos ha hb)
  have hc2 : c^2 = a/b := Real.sq_sqrt (div_nonneg ha.le hb.le)
  have he (x : ℝ) : 1/(a+b*x^2) = (1/b)*(1/(x^2+c^2)) := by
    rw [hc2]
    field_simp
    ring
  have hi := integrable_inv_sq_add_sq_Ioi c hc
  simp_rw [he, ENNReal.ofReal_mul (by positivity : 0 ≤ 1/b)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hi.1 (Eventually.of_forall (fun _ => by positivity)),
    hi.2, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/b)]
  have hbc : b*c = Real.sqrt (a*b) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, hc2, Real.sq_sqrt (by positivity)]
    field_simp
  congr 1
  rw [← hbc]
  ring
end EHP
