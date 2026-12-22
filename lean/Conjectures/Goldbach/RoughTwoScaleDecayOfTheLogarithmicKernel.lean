import Conjectures.Goldbach.RoughTwoScaleDecayOfTheLogarithmicKernel.Major
open MeasureTheory ScaleKernel
set_option maxHeartbeats 2000000 in

theorem Conjectures.Goldbach.RoughTwoScaleDecayOfTheLogarithmicKernel : (by
  classical
  exact
    ∀ z : ℝ, 1 / 2 < z → z < 3 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ h k : ℝ, 0 < h → h ≤ 1 → 0 < k → k ≤ 1 →
    let D := (Set.Ioi (0 : ℝ)).prod (Set.Ioi (0 : ℝ))
    let W := fun y : ℝ × ℝ =>
      min 1 (h * y.1) * min 1 (k * y.2) / (y.1^2 * y.2^2) *
        (((1 + (y.1 + y.2)^2) / (1 + (y.1 - y.2)^2))^z - 1)
    MeasureTheory.IntegrableOn W D ∧
    (∫ y in D, W y) ≤ C * (h * k) ^ ((3 : ℝ) / 2 - z)) := by
  classical
  intro z a b
  let r := min 1 z
  have ra : 1/2 < r := lt_min (by norm_num) a
  have rb : r < 3/2 := (min_le_right 1 z).trans_lt b
  refine ⟨3 * |bill r| + 4 * |bill z| + 1,by positivity,?_⟩
  intro h k hh hu hk ku D W
  have hp := mul_pos hh hk
  have hlo : h*k ≤ 1 := (mul_le_of_le_one_left hk.le hu).trans ku
  have shift : (h*k)^gain r ≤ (h*k)^gain z :=
    Real.rpow_le_rpow_of_exponent_ge hp hlo (sub_le_sub_left (min_le_right 1 z) _)
  obtain ⟨ir,vr⟩ := major_integral ra rb hh hk
  obtain ⟨iz,vz⟩ := major_integral a b hh hk
  let B := fun p => 3 * major r h k p + 4 * major z h k p
  have ib : Integrable B := (ir.const_mul 3).add (iz.const_mul 4)
  have hd : MeasurableSet D := measurableSet_Ioi.prod measurableSet_Ioi
  have hb : ∀ᵐ p ∂volume.restrict D, ‖W p‖ ≤ B p :=
    (ae_restrict_mem hd).mono fun p hx => bound a b hh hk p hx.1 hx.2
  have wm : Measurable W := by
    dsimp only [W]
    fun_prop
  have iw : IntegrableOn W D := ib.integrableOn.mono' wm.aestronglyMeasurable hb
  refine ⟨iw,?_⟩
  calc
    _ ≤ ∫ p in D, B p := integral_mono_ae iw ib.integrableOn
      (hb.mono fun p t => (le_abs_self _).trans (by rw [← Real.norm_eq_abs];exact t))
    _ ≤ ∫ p, B p := setIntegral_le_integral ib (Filter.Eventually.of_forall fun p =>
      (add_nonneg (mul_nonneg (by norm_num) (major_nn hh hk r p))
        (mul_nonneg (by norm_num) (major_nn hh hk z p))))
    _ = 3 * (bill r * (h*k)^gain r) + 4 * (bill z * (h*k)^gain z) := by
      unfold B
      rw [integral_add (ir.const_mul 3) (iz.const_mul 4),integral_const_mul,
        integral_const_mul,vr,vz]
    _ ≤ _ := by
      have v := mul_le_mul (le_abs_self (bill r)) shift
        (Real.rpow_nonneg hp.le _) (abs_nonneg _)
      have u := mul_le_mul_of_nonneg_right (le_abs_self (bill z))
        (Real.rpow_nonneg hp.le (gain z))
      change _ ≤ _ * (h*k)^gain z
      linarith only [v,u,Real.rpow_nonneg hp.le (gain z)]
