import Mathlib
import Conjectures.TriangleLogSaving.SF4V2.Arith
import Conjectures.TriangleLogSaving.SF4V2.Kernel
import Conjectures.TriangleLogSaving.SF4V2.Abel
import Conjectures.TriangleLogSaving.SF10V2.Arith
import Conjectures.TriangleLogSaving.SF10V2.Variance

namespace Conjectures.TriangleLogSaving.SF10V2Aux

open Finset Real MeasureTheory Filter Topology
open Conjectures.TriangleLogSaving.SF4V2

noncomputable section

def sf10SdCent (Φ : ℝ → ℝ) (a d : ℕ) (h Y y : ℝ) : ℂ :=
  (∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)) -
    ((6 / (Real.pi ^ 2 * (d : ℝ)) : ℝ) : ℂ) *
      (∑' q : ℕ, sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ))

private lemma sf10_Sd_cent_Id_sq {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {C12' : ℝ} (hC12' : 0 < C12') (hb12' : ∀ u : ℝ, ‖deriv (sf4F Φ) u‖ ≤ C12' / (1 + |u|) ^ 12)
    {xd ud y : ℝ} (hxd0 : 0 < xd) (hud0 : 0 < ud) (hy : y ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    let Hd : ℝ := ud / y ^ 2
    ‖((1 / Hd : ℝ) : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
      ((sf10E1 t - sf10E1 xd : ℝ) : ℂ) * deriv (sf4F Φ) ((xd - t) / Hd)‖ ^ 2 ≤
      Real.pi * (9 / 4 * C12') ^ 2 * ∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
        (if xd - ud * w < 0 then 0 else (sf10E1 (xd - ud * w) - sf10E1 xd) ^ 2) := by
  intro Hd
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  have hy2_le : y ^ 2 ≤ 9 / 4 := by nlinarith only [hy.1, hy.2]
  have hy2_ge1 : 1 ≤ y ^ 2 := by nlinarith only [hy.1]
  have hHd0 : 0 < Hd := div_pos hud0 (sq_pos_of_pos hy0)
  let Id : ℂ := ((1 / Hd : ℝ) : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
    ((sf10E1 t - sf10E1 xd : ℝ) : ℂ) * deriv (sf4F Φ) ((xd - t) / Hd)
  have hint_I := (sf4_abel_identity hΦ hsupp zero_le_one sf10_mu_sq_abs_le_one sf10_six_div_pi_sq_abs_le_one hxd0 hHd0).2.1
  have harg_eq : ∀ w : ℝ, (xd - (xd - ud * w)) / Hd = y ^ 2 * w := by
    intro w; unfold Hd; rw [sub_sub_cancel]; field_simp [hy0.ne', hud0.ne']
  have himg_w : (fun w : ℝ => xd - ud * w) '' Set.Iio (xd / ud) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · rintro ⟨w, hw, rfl⟩; have := (lt_div_iff₀ hud0).mp hw; linarith
    · intro ht; refine ⟨(xd - t) / ud, (div_lt_div_iff_of_pos_right hud0).mpr (by linarith), ?_⟩
      field_simp [hud0.ne']; ring
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Iio (xd / ud)) (f := fun w : ℝ => xd - ud * w) (f' := fun _ => -ud)
    measurableSet_Iio
    (fun w _ => ((hasDerivAt_id w).const_mul ud |>.const_sub xd).hasDerivWithinAt.congr_deriv (by ring))
    (fun _ _ _ _ h => mul_left_cancel₀ hud0.ne' (by linarith))
    (fun t => ((sf10E1 t - sf10E1 xd : ℝ) : ℂ) * deriv (sf4F Φ) ((xd - t) / Hd))
  rw [himg_w] at hch
  have hint_w : IntegrableOn (fun w : ℝ =>
      ((sf10E1 (xd - ud * w) - sf10E1 xd : ℝ) : ℂ) * deriv (sf4F Φ) ((xd - (xd - ud * w)) / Hd))
      (Set.Iio (xd / ud)) := by
    have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Set.Iio (xd / ud)) (f := fun w : ℝ => xd - ud * w) (f' := fun _ => -ud)
      (g := fun t => ((sf10E1 t - sf10E1 xd : ℝ) : ℂ) * deriv (sf4F Φ) ((xd - t) / Hd))
      measurableSet_Iio
      (fun w _ => ((hasDerivAt_id w).const_mul ud |>.const_sub xd).hasDerivWithinAt.congr_deriv (by ring))
      (fun _ _ _ _ h => mul_left_cancel₀ hud0.ne' (by linarith))).mp (by rw [himg_w]; exact hint_I)
    have h2 : (fun w => |-ud| • (((sf10E1 (xd - ud * w) - sf10E1 xd : ℝ) : ℂ) *
        deriv (sf4F Φ) ((xd - (xd - ud * w)) / Hd))) =
        fun w => ud • (((sf10E1 (xd - ud * w) - sf10E1 xd : ℝ) : ℂ) *
          deriv (sf4F Φ) ((xd - (xd - ud * w)) / Hd)) := by ext w; rw [abs_neg, abs_of_pos hud0]
    rw [h2] at h1
    exact (h1.smul ud⁻¹).congr (Filter.Eventually.of_forall (fun w => by
      simp only [Pi.smul_apply, inv_smul_smul₀ hud0.ne']))
  have hId_rw : ‖Id‖ ≤ ∫ w in Set.Iio (xd / ud), (9 / 4 * C12' / (1 + |w|) ^ 12) *
      |sf10E1 (xd - ud * w) - sf10E1 xd| := by
    have h1 : ‖Id‖ = y ^ 2 * ‖∫ w in Set.Iio (xd / ud),
        ((sf10E1 (xd - ud * w) - sf10E1 xd : ℝ) : ℂ) * deriv (sf4F Φ) ((xd - (xd - ud * w)) / Hd)‖ := by
      dsimp only [Id]
      rw [hch, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hpull : (∫ w in Set.Iio (xd / ud), |-ud| • (((sf10E1 (xd - ud * w) - sf10E1 xd : ℝ) : ℂ) *
          deriv (sf4F Φ) ((xd - (xd - ud * w)) / Hd))) =
          ud • ∫ w in Set.Iio (xd / ud), (((sf10E1 (xd - ud * w) - sf10E1 xd : ℝ) : ℂ) *
            deriv (sf4F Φ) ((xd - (xd - ud * w)) / Hd)) := by
        simp_rw [abs_neg, abs_of_pos hud0]; exact integral_smul _ _
      rw [hpull, norm_smul, Real.norm_eq_abs, abs_of_pos hud0, ← mul_assoc]
      have : (1 / Hd) * ud = y ^ 2 := by unfold Hd; field_simp [hy0.ne', hud0.ne']
      rw [this]
    rw [h1]
    have hinv1_c : Continuous (fun w : ℝ => (1 : ℝ) / (1 + |w|)) :=
      continuous_const.div (continuous_const.add continuous_abs)
        (fun w => by change (1 : ℝ) + |w| ≠ 0; positivity)
    have hinv12_c : Continuous (fun w : ℝ => (9 / 4 * C12') / (1 + |w|) ^ 12) := by
      have heq : (fun w : ℝ => (9 / 4 * C12') / (1 + |w|) ^ 12) =
          fun w => (9 / 4 * C12') * ((1 : ℝ) / (1 + |w|)) ^ 12 := by
        ext w; rw [one_div_pow, mul_one_div]
      rw [heq]; exact continuous_const.mul (hinv1_c.pow 12)
    have hdom_int : Integrable (fun w : ℝ => (9 / 4 * C12' / (1 + |w|) ^ 12) * (2 * (ud * |w| + 1))) := by
      have h10 := (sf4_integral_inv_one_add_abs_pow (m := 10) (by norm_num)).1.const_mul
        (9 / 4 * C12' * (2 * (ud + 1)))
      have hcont : Continuous (fun w : ℝ => (9 / 4 * C12' / (1 + |w|) ^ 12) * (2 * (ud * |w| + 1))) :=
        hinv12_c.mul (continuous_const.mul ((continuous_const.mul continuous_abs).add continuous_const))
      refine h10.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun w => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hw1 : ud * |w| + 1 ≤ (ud + 1) * (1 + |w|) := by nlinarith only [abs_nonneg w, hud0]
      have hden : (1 + |w|) ^ 10 ≤ (1 + |w|) ^ 11 := pow_le_pow_right₀ (by linarith only [abs_nonneg w]) (by norm_num)
      have hne : (1 : ℝ) + |w| ≠ 0 := ne_of_gt (by linarith only [abs_nonneg w])
      calc (9 / 4 * C12' / (1 + |w|) ^ 12) * (2 * (ud * |w| + 1))
          ≤ (9 / 4 * C12' / (1 + |w|) ^ 12) * (2 * ((ud + 1) * (1 + |w|))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw1 (by positivity)) (by positivity)
        _ = (9 / 4 * C12' * (2 * (ud + 1))) / (1 + |w|) ^ 11 := by field_simp [hne]
        _ ≤ (9 / 4 * C12' * (2 * (ud + 1))) * (1 / (1 + |w|) ^ 10) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hdom_w : IntegrableOn (fun w : ℝ => (9 / 4 * C12' / (1 + |w|) ^ 12) *
        |sf10E1 (xd - ud * w) - sf10E1 xd|) (Set.Iio (xd / ud)) := by
      have habs_m : Measurable (fun w : ℝ => |w|) := continuous_abs.measurable
      have hmeas : Measurable (fun w : ℝ => (9 / 4 * C12' / (1 + |w|) ^ 12) *
          |sf10E1 (xd - ud * w) - sf10E1 xd|) := by
        unfold sf10E1
        exact hinv12_c.measurable.mul
          (habs_m.comp (((sf4CenterSum_measurable _ _).comp (measurable_const.sub (measurable_const.mul measurable_id))).sub
            measurable_const))
      refine hdom_int.integrableOn.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with w hw
      have hxuw : 0 ≤ xd - ud * w := by have := (lt_div_iff₀ hud0).mp hw; linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub := sf4CenterSum_sub_abs_le zero_le_one sf10_mu_sq_abs_le_one sf10_six_div_pi_sq_abs_le_one
        (s := xd) (t := xd - ud * w) hxd0.le hxuw
      have hdiff : |(xd - ud * w) - xd| = ud * |w| := by
        rw [show (xd - ud * w) - xd = -(ud * w) by ring, abs_neg, abs_mul, abs_of_pos hud0]
      rw [hdiff] at hsub; simpa only [sf10E1, mul_one, one_mul] using hsub
    calc y ^ 2 * ‖∫ w in Set.Iio (xd / ud), _‖
        ≤ y ^ 2 * ∫ w in Set.Iio (xd / ud), ‖((sf10E1 (xd - ud * w) - sf10E1 xd : ℝ) : ℂ) *
            deriv (sf4F Φ) ((xd - (xd - ud * w)) / Hd)‖ :=
          mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (by positivity)
      _ = ∫ w in Set.Iio (xd / ud), y ^ 2 * ‖((sf10E1 (xd - ud * w) - sf10E1 xd : ℝ) : ℂ) *
            deriv (sf4F Φ) ((xd - (xd - ud * w)) / Hd)‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ w in Set.Iio (xd / ud), (9 / 4 * C12' / (1 + |w|) ^ 12) * |sf10E1 (xd - ud * w) - sf10E1 xd| := by
          refine MeasureTheory.setIntegral_mono_on (hint_w.norm.const_mul _) hdom_w measurableSet_Iio (fun w _ => ?_)
          rw [harg_eq w, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1w : 1 + |w| ≤ 1 + |y ^ 2 * w| := by
            rw [abs_mul, abs_of_pos (sq_pos_of_pos hy0)]; nlinarith only [hy2_ge1, abs_nonneg w]
          have hder : ‖deriv (sf4F Φ) (y ^ 2 * w)‖ ≤ C12' / (1 + |w|) ^ 12 :=
            (hb12' _).trans (div_le_div_of_nonneg_left hC12'.le (by positivity)
              (pow_le_pow_left₀ (by positivity) h1w 12))
          calc y ^ 2 * (|sf10E1 (xd - ud * w) - sf10E1 xd| * ‖deriv (sf4F Φ) (y ^ 2 * w)‖)
              ≤ (9 / 4 : ℝ) * (|sf10E1 (xd - ud * w) - sf10E1 xd| * (C12' / (1 + |w|) ^ 12)) :=
                mul_le_mul hy2_le (mul_le_mul_of_nonneg_left hder (abs_nonneg _)) (by positivity) (by norm_num)
            _ = (9 / 4 * C12' / (1 + |w|) ^ 12) * |sf10E1 (xd - ud * w) - sf10E1 xd| := by ring
  let f1 : ℝ → ℝ := fun w => (1 : ℝ) / (1 + |w|) ^ 2
  let f2 : ℝ → ℝ := fun w => (9 / 4 * C12') ^ 2 * ((1 : ℝ) / (1 + |w|) ^ 22 *
    (if xd - ud * w < 0 then 0 else (sf10E1 (xd - ud * w) - sf10E1 xd) ^ 2))
  have hf1_int : Integrable f1 := (sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).1
  have hinv1_m : Measurable (fun w : ℝ => (1 : ℝ) / (1 + |w|)) :=
    (continuous_const.div (continuous_const.add continuous_abs)
      (fun w => by change (1 : ℝ) + |w| ≠ 0; positivity)).measurable
  have hinv22_m : Measurable (fun w : ℝ => (1 : ℝ) / (1 + |w|) ^ 22) := by
    have heq : (fun w : ℝ => (1 : ℝ) / (1 + |w|) ^ 22) = fun w => ((1 : ℝ) / (1 + |w|)) ^ 22 := by
      ext w; rw [one_div_pow]
    rw [heq]; exact hinv1_m.pow_const 22
  have hinv12_m : Measurable (fun w : ℝ => (9 / 4 * C12') / (1 + |w|) ^ 12) := by
    have heq : (fun w : ℝ => (9 / 4 * C12') / (1 + |w|) ^ 12) =
        fun w => (9 / 4 * C12') * ((1 : ℝ) / (1 + |w|)) ^ 12 := by
      ext w; rw [one_div_pow, mul_one_div]
    rw [heq]; exact measurable_const.mul (hinv1_m.pow_const 12)
  have hf2_int : Integrable f2 := by
    have hdom2 : Integrable (fun w : ℝ => (9 / 4 * C12') ^ 2 * (2 * (ud + 1)) ^ 2 * (1 / (1 + |w|) ^ 20)) :=
      (sf4_integral_inv_one_add_abs_pow (m := 20) (by norm_num)).1.const_mul _
    have hmeas2 : Measurable f2 := by
      unfold f2 sf10E1
      refine measurable_const.mul (hinv22_m.mul ?_)
      refine Measurable.ite (measurableSet_lt (measurable_const.sub (measurable_const.mul measurable_id)) measurable_const)
        measurable_const ?_
      exact (((sf4CenterSum_measurable _ _).comp (measurable_const.sub (measurable_const.mul measurable_id))).sub
        measurable_const).pow_const 2
    refine hdom2.mono' hmeas2.aestronglyMeasurable (Filter.Eventually.of_forall (fun w => ?_))
    dsimp only [f2]
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs with hlt
    · rw [mul_zero, mul_zero]; positivity
    · push Not at hlt
      have hsub := sf4CenterSum_sub_abs_le zero_le_one sf10_mu_sq_abs_le_one sf10_six_div_pi_sq_abs_le_one
        (s := xd) (t := xd - ud * w) hxd0.le hlt
      have hdiff : |(xd - ud * w) - xd| = ud * |w| := by
        rw [show (xd - ud * w) - xd = -(ud * w) by ring, abs_neg, abs_mul, abs_of_pos hud0]
      rw [hdiff] at hsub
      have h1 : 2 * 1 * (ud * |w| + 1) ≤ (2 * (ud + 1)) * (1 + |w|) := by nlinarith only [abs_nonneg w, hud0]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hsub.trans h1) 2
      rw [sq_abs, mul_pow] at hsq
      have hsq' : (sf10E1 (xd - ud * w) - sf10E1 xd) ^ 2 ≤ (2 * (ud + 1)) ^ 2 * (1 + |w|) ^ 2 := by
        simpa only [sf10E1] using hsq
      have hne : (1 : ℝ) + |w| ≠ 0 := ne_of_gt (by linarith only [abs_nonneg w])
      calc (9 / 4 * C12') ^ 2 * (1 / (1 + |w|) ^ 22 * (sf10E1 (xd - ud * w) - sf10E1 xd) ^ 2)
          ≤ (9 / 4 * C12') ^ 2 * (1 / (1 + |w|) ^ 22 * ((2 * (ud + 1)) ^ 2 * (1 + |w|) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq' (by positivity)) (by positivity)
        _ = (9 / 4 * C12') ^ 2 * (2 * (ud + 1)) ^ 2 * (1 / (1 + |w|) ^ 20) := by field_simp [hne]
  let J : ℝ := ∫ w in Set.Iio (xd / ud), (9 / 4 * C12' / (1 + |w|) ^ 12) * |sf10E1 (xd - ud * w) - sf10E1 xd|
  let I2 : ℝ := ∫ w : ℝ, f2 w
  have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Iio (fun _ _ => by positivity)
  have hI2_nn : 0 ≤ I2 := integral_nonneg (fun w => by dsimp only [f2]; split_ifs <;> positivity)
  have hAMGM : ∀ t : ℝ, 0 < t → J ≤ (t / 2) * Real.pi + (1 / (2 * t)) * I2 := by
    intro t ht
    have hpt_am : ∀ w ∈ Set.Iio (xd / ud),
        (9 / 4 * C12' / (1 + |w|) ^ 12) * |sf10E1 (xd - ud * w) - sf10E1 xd| ≤
          (t / 2) * f1 w + (1 / (2 * t)) * f2 w := by
      intro w hw
      have hxuw : ¬ (xd - ud * w < 0) := by have := (lt_div_iff₀ hud0).mp hw; linarith
      dsimp only [f1, f2]; rw [ite_eq_right hxuw]
      set u1 : ℝ := 1 + |w|
      set dA : ℝ := sf10E1 (xd - ud * w) - sf10E1 xd
      let A1' : ℝ := Real.sqrt t / u1
      let A2' : ℝ := (9 / 4 * C12') * |dA| / (Real.sqrt t * u1 ^ 11)
      have hsq := sq_nonneg (A1' - A2')
      have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have hA1sq : A1' ^ 2 = t / u1 ^ 2 := by unfold A1'; rw [div_pow, Real.sq_sqrt ht.le]
      have hA2sq : A2' ^ 2 = (9 / 4 * C12') ^ 2 / u1 ^ 22 * dA ^ 2 / t := by
        unfold A2'; rw [div_pow, mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt ht.le, ← pow_mul]; ring
      have hA1A2 : A1' * A2' = (9 / 4 * C12' / u1 ^ 12) * |dA| := by
        unfold A1' A2'
        rw [div_mul_div_comm, mul_comm u1 (Real.sqrt t * u1 ^ 11),
          mul_assoc (Real.sqrt t) (u1 ^ 11) u1, ← pow_succ, mul_div_mul_left _ _ hst, mul_div_right_comm]
      have h1 : A1' * A2' ≤ (A1' ^ 2 + A2' ^ 2) / 2 := by nlinarith only [hsq]
      rw [hA1A2, hA1sq, hA2sq] at h1
      linarith only [h1, show (t / u1 ^ 2 + (9 / 4 * C12') ^ 2 / u1 ^ 22 * dA ^ 2 / t) / 2 =
          t / 2 * (1 / u1 ^ 2) + 1 / (2 * t) * ((9 / 4 * C12') ^ 2 * (1 / u1 ^ 22 * dA ^ 2)) by ring]
    have hJ_int : IntegrableOn (fun w : ℝ => (9 / 4 * C12' / (1 + |w|) ^ 12) *
        |sf10E1 (xd - ud * w) - sf10E1 xd|) (Set.Iio (xd / ud)) := by
      have habs_m : Measurable (fun w : ℝ => |w|) := continuous_abs.measurable
      have hmeas : Measurable (fun w : ℝ => (9 / 4 * C12' / (1 + |w|) ^ 12) *
          |sf10E1 (xd - ud * w) - sf10E1 xd|) := by
        unfold sf10E1
        exact hinv12_m.mul
          (habs_m.comp (((sf4CenterSum_measurable _ _).comp (measurable_const.sub (measurable_const.mul measurable_id))).sub
            measurable_const))
      refine ((hf1_int.const_mul (t / 2)).add (hf2_int.const_mul (1 / (2 * t)))).integrableOn.mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt_am w hw
    calc J ≤ ∫ w in Set.Iio (xd / ud), ((t / 2) * f1 w + (1 / (2 * t)) * f2 w) :=
          MeasureTheory.setIntegral_mono_on hJ_int
            ((hf1_int.const_mul _).add (hf2_int.const_mul _)).integrableOn measurableSet_Iio hpt_am
      _ ≤ ∫ w : ℝ, ((t / 2) * f1 w + (1 / (2 * t)) * f2 w) :=
          MeasureTheory.setIntegral_le_integral ((hf1_int.const_mul _).add (hf2_int.const_mul _))
            (Filter.Eventually.of_forall (fun w => by dsimp only [f1, f2]; split_ifs <;> positivity))
      _ = (t / 2) * (∫ w : ℝ, f1 w) + (1 / (2 * t)) * I2 := by
          rw [MeasureTheory.integral_add (hf1_int.const_mul _) (hf2_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (t / 2) * Real.pi + (1 / (2 * t)) * I2 :=
          (add_le_add (mul_le_mul_of_nonneg_left (sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).2 (by positivity)) le_rfl)
  have hJsq : J ^ 2 ≤ Real.pi * I2 := by
    by_cases hI20 : I2 = 0
    · have hJ0 : J = 0 := by
        by_contra hne
        have hJpos : 0 < J := lt_of_le_of_ne hJ_nn (Ne.symm hne)
        have h1 := hAMGM (J / Real.pi) (div_pos hJpos Real.pi_pos)
        rw [hI20, mul_zero, add_zero] at h1
        have : (J / Real.pi) / 2 * Real.pi = J / 2 := by field_simp [Real.pi_pos.ne']
        linarith only [h1, this, hJpos]
      rw [hJ0, hI20]; norm_num
    · have hI2pos : 0 < I2 := lt_of_le_of_ne hI2_nn (Ne.symm hI20)
      let t0 : ℝ := Real.sqrt (I2 / Real.pi)
      have ht0 : 0 < t0 := Real.sqrt_pos.mpr (div_pos hI2pos Real.pi_pos)
      have h1 := hAMGM t0 ht0
      have hval : (t0 / 2) * Real.pi + (1 / (2 * t0)) * I2 = Real.sqrt (Real.pi * I2) := by
        have hsq : t0 ^ 2 = I2 / Real.pi := Real.sq_sqrt (div_nonneg hI2_nn Real.pi_pos.le)
        have hsq2 : t0 ^ 2 * Real.pi = I2 := by rw [hsq]; field_simp [Real.pi_pos.ne']
        have hprod : Real.sqrt (Real.pi * I2) = t0 * Real.pi := by
          have hmul : (t0 * Real.pi) ^ 2 = Real.pi * I2 := by rw [mul_pow, hsq]; field_simp [Real.pi_pos.ne']
          rw [← hmul, Real.sqrt_sq (by positivity)]
        rw [hprod]; field_simp [ht0.ne', Real.pi_pos.ne']; linarith only [hsq2]
      rw [hval] at h1
      calc J ^ 2 ≤ (Real.sqrt (Real.pi * I2)) ^ 2 := pow_le_pow_left₀ hJ_nn h1 2
        _ = Real.pi * I2 := Real.sq_sqrt (by positivity)
  have hI2eq : I2 = (9 / 4 * C12') ^ 2 * ∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
      (if xd - ud * w < 0 then 0 else (sf10E1 (xd - ud * w) - sf10E1 xd) ^ 2) := by
    unfold I2 f2; exact integral_const_mul _ _
  calc ‖Id‖ ^ 2 ≤ J ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hId_rw 2
    _ ≤ Real.pi * I2 := hJsq
    _ = Real.pi * (9 / 4 * C12') ^ 2 * _ := by rw [hI2eq]; ring

private lemma sf10_Sd_cent_pt_sq {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {C12 C12' : ℝ} (hC12 : 0 < C12) (hb12 : ∀ u : ℝ, ‖sf4F Φ u‖ ≤ C12 / (1 + |u|) ^ 12)
    (hC12' : 0 < C12') (hb12' : ∀ u : ℝ, ‖deriv (sf4F Φ) u‖ ≤ C12' / (1 + |u|) ^ 12)
    {a d : ℕ} {h Y : ℝ} (ha : 1 ≤ a) (hd : 1 ≤ d) (hh : 4 ≤ h) (hY : h ^ (5 / 2 : ℝ) ≤ Y)
    {y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    let Xd : ℝ := (a : ℝ) * Y / (d : ℝ)
    let ud : ℝ := (a : ℝ) * h / (d : ℝ)
    let M : ℝ := ((a : ℝ) * h) ^ (1 / 4 : ℝ) + (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ)
    ‖sf10SdCent Φ a d h Y y‖ ^ 2 ≤
      3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
        (if Xd / y - ud * w < 0 then 0 else (sf10E1 (Xd / y - ud * w) - sf10E1 (Xd / y)) ^ 2)) +
      3 * (4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2 +
      3 * ((2 * Real.pi * C12' + C12) * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2 := by
  intro Xd ud M
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hh0 : 0 < h := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hh0 _) hY
  have hXd0 : 0 < Xd := by unfold Xd; positivity
  have hud0 : 0 < ud := by unfold ud; positivity
  have hy0 : 0 < y := by linarith [hy.1]
  have hy2_le : y ^ 2 ≤ 9 / 4 := by nlinarith [hy.1, hy.2]
  have hy2_ge1 : 1 ≤ y ^ 2 := by nlinarith [hy.1]
  let x : ℝ := (a : ℝ) * Y / y
  let H : ℝ := sf4H a h y
  let xd : ℝ := Xd / y
  let Hd : ℝ := ud / y ^ 2
  have hx0 : 0 < x := by unfold x; positivity
  have hH0 : 0 < H := by unfold H sf4H; positivity
  have hxd0 : 0 < xd := div_pos hXd0 hy0
  have hHd0 : 0 < Hd := div_pos hud0 (sq_pos_of_pos hy0)
  have hratio : xd / Hd = x / H := by unfold xd Hd x H Xd ud sf4H; field_simp [hy0.ne', hd0.ne', ha0.ne', hh0.ne']
  have hHscale : (6 / (Real.pi ^ 2 * (d : ℝ))) * (1 * H) = (6 / Real.pi ^ 2) * Hd := by
    unfold H Hd ud sf4H; field_simp [hy0.ne', hd0.ne', Real.pi_pos.ne']
  have hid1 := (sf4_abel_identity hΦ hsupp zero_le_one sf10_mu_sq_abs_le_one sf10_six_div_pi_sq_abs_le_one hxd0 hHd0).2.2.2
  have hid2 := (sf4_abel_identity hΦ hsupp zero_le_one (b := fun _ => (1 : ℝ)) (α := 1)
    (fun _ => by norm_num) (by norm_num) hx0 hH0).2.2.2
  have hS1_eq : (∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)) =
      ∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4F Φ ((xd - ((n + 1 : ℕ) : ℝ)) / Hd) := by
    refine tsum_congr (fun n => congrArg (_ * ·) (congrArg (sf4F Φ) ?_))
    unfold xd Hd Xd ud sf4H; push_cast; field_simp [hy0.ne', hd0.ne']
  have hS2_eq : (∑' q : ℕ, sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)) =
      ∑' q : ℕ, ((1 : ℝ) : ℂ) * sf4F Φ ((x - ((q + 1 : ℕ) : ℝ)) / H) := by
    refine tsum_congr (fun q => by simp [sf4K, x, H])
  let Id : ℂ := ((1 / Hd : ℝ) : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
    ((sf10E1 t - sf10E1 xd : ℝ) : ℂ) * deriv (sf4F Φ) ((xd - t) / Hd)
  let Bd : ℂ := (sf10E1 xd : ℂ) * sf4F Φ (x / H)
  let A1 : ℝ → ℝ := sf4CenterSum (fun _ => (1 : ℝ)) 1
  let R1 : ℂ := ((1 / H : ℝ) : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
    ((A1 t - A1 x : ℝ) : ℂ) * deriv (sf4F Φ) ((x - t) / H)
  let R2 : ℂ := (A1 x : ℂ) * sf4F Φ (x / H)
  let Ry : ℂ := R1 + R2
  have hdecomp : sf10SdCent Φ a d h Y y = Id + Bd - ((6 / (Real.pi ^ 2 * (d : ℝ)) : ℝ) : ℂ) * Ry := by
    unfold sf10SdCent
    rw [hS1_eq, hS2_eq, hid1, hid2, hratio]
    have hcancel : (((6 / (Real.pi ^ 2 * (d : ℝ)) : ℝ) : ℂ) * (((1 : ℝ) * H : ℝ) : ℂ)) =
        (((6 / Real.pi ^ 2) * Hd : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, hHscale]
    let IntF : ℂ := ∫ s in Set.Ioi (x / H), sf4F Φ s
    change (Id - (((6 / Real.pi ^ 2) * Hd : ℝ) : ℂ) * IntF + Bd) -
        ((6 / (Real.pi ^ 2 * (d : ℝ)) : ℝ) : ℂ) * (R1 - (((1 : ℝ) * H : ℝ) : ℂ) * IntF + R2) = _
    dsimp only [Ry]
    calc (Id - (((6 / Real.pi ^ 2) * Hd : ℝ) : ℂ) * IntF + Bd) -
          ((6 / (Real.pi ^ 2 * (d : ℝ)) : ℝ) : ℂ) * (R1 - (((1 : ℝ) * H : ℝ) : ℂ) * IntF + R2)
        = Id + Bd - ((6 / (Real.pi ^ 2 * (d : ℝ)) : ℝ) : ℂ) * (R1 + R2) +
            (((6 / (Real.pi ^ 2 * (d : ℝ)) : ℝ) : ℂ) * (((1 : ℝ) * H : ℝ) : ℂ) -
              (((6 / Real.pi ^ 2) * Hd : ℝ) : ℂ)) * IntF := by ring
      _ = Id + Bd - ((6 / (Real.pi ^ 2 * (d : ℝ)) : ℝ) : ℂ) * (R1 + R2) := by rw [hcancel, sub_self, zero_mul, add_zero]
  have hBconst : 4 * C12 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((a : ℝ) * Y) ^ (1 / 2 : ℝ) * (h / Y) ^ 12 ≤
      4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M := by
    have hd_cmp : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (d : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    have ha_cmp : (a : ℝ) ^ (1 / 2 : ℝ) ≤ (a : ℝ) ^ (61 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    have hhy_cmp : Y ^ (1 / 2 : ℝ) * (h / Y) ^ 12 ≤ h * Y ^ (-39 / 100 : ℝ) := by
      rw [div_pow, show (-39 / 100 : ℝ) = -(39 / 100 : ℝ) by norm_num, Real.rpow_neg hY0.le, ← div_eq_mul_inv,
        mul_div_assoc', div_le_div_iff₀ (pow_pos hY0 12) (by positivity)]
      have h1 : h ^ (11 : ℝ) ≤ Y ^ (1111 / 100 : ℝ) := by
        calc h ^ (11 : ℝ) ≤ h ^ ((5 / 2 : ℝ) * (1111 / 100 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
          _ = (h ^ (5 / 2 : ℝ)) ^ (1111 / 100 : ℝ) := Real.rpow_mul hh0.le _ _
          _ ≤ Y ^ (1111 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      calc Y ^ (1 / 2 : ℝ) * h ^ 12 * Y ^ (39 / 100 : ℝ)
          = h * Y ^ (89 / 100 : ℝ) * h ^ (11 : ℝ) := by
              rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              have : Y ^ (1 / 2 : ℝ) * Y ^ (39 / 100 : ℝ) = Y ^ (89 / 100 : ℝ) := by
                rw [← Real.rpow_add hY0]; norm_num
              rw [← this]; ring
        _ ≤ h * Y ^ (89 / 100 : ℝ) * Y ^ (1111 / 100 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = h * Y ^ 12 := by
              rw [mul_assoc, ← Real.rpow_add hY0, show (89 / 100 : ℝ) + 1111 / 100 = ((12 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]
    have hM2 : (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ) ≤ M := by
      unfold M; linarith [show 0 ≤ ((a : ℝ) * h) ^ (1 / 4 : ℝ) by positivity]
    rw [Real.mul_rpow ha0.le hY0.le]
    calc 4 * C12 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((a : ℝ) ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) * (h / Y) ^ 12
        = 4 * C12 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((a : ℝ) ^ (1 / 2 : ℝ) * (Y ^ (1 / 2 : ℝ) * (h / Y) ^ 12)) := by ring
      _ ≤ 4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * ((a : ℝ) ^ (61 / 100 : ℝ) * (h * Y ^ (-39 / 100 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd_cmp (by positivity))
            (mul_le_mul ha_cmp hhy_cmp (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = 4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * ((a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ)) := by ring
      _ ≤ 4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M := mul_le_mul_of_nonneg_left hM2 (by positivity)
  have hBd_le : ‖Bd‖ ≤ 4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M := by
    dsimp only [Bd]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hE1 := sf10_sqfree_error_le_four_sqrt xd hxd0.le
    have hxd_le : Real.sqrt xd ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((a : ℝ) * Y) ^ (1 / 2 : ℝ) := by
      have h1 : xd ≤ (a : ℝ) * Y / (d : ℝ) := div_le_self hXd0.le hy.1
      calc Real.sqrt xd ≤ Real.sqrt ((a : ℝ) * Y / (d : ℝ)) := Real.sqrt_le_sqrt h1
        _ = ((a : ℝ) * Y / (d : ℝ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ = (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((a : ℝ) * Y) ^ (1 / 2 : ℝ) := by
            rw [Real.div_rpow (by positivity) hd0.le, Real.rpow_neg hd0.le, div_eq_inv_mul]
    have hxH_ge : Y / h ≤ x / H := by
      have : x / H = y * (Y / h) := by unfold x H sf4H; field_simp [hy0.ne', ha0.ne', hh0.ne']
      rw [this]; nlinarith [hy.1, show 0 ≤ Y / h by positivity]
    have hF : ‖sf4F Φ (x / H)‖ ≤ C12 * (h / Y) ^ 12 := by
      have h1 : Y / h ≤ 1 + |x / H| := by rw [abs_of_pos (div_pos hx0 hH0)]; linarith
      calc ‖sf4F Φ (x / H)‖ ≤ C12 / (1 + |x / H|) ^ 12 := hb12 _
        _ ≤ C12 / (Y / h) ^ 12 := div_le_div_of_nonneg_left hC12.le (by positivity) (pow_le_pow_left₀ (by positivity) h1 12)
        _ = C12 * (h / Y) ^ 12 := by rw [div_pow, div_pow, div_div_eq_mul_div, mul_div_assoc]
    calc |sf10E1 xd| * ‖sf4F Φ (x / H)‖
        ≤ (4 * ((d : ℝ) ^ (-(1 / 2 : ℝ)) * ((a : ℝ) * Y) ^ (1 / 2 : ℝ))) * (C12 * (h / Y) ^ 12) :=
          mul_le_mul (hE1.trans (mul_le_mul_of_nonneg_left hxd_le (by norm_num))) hF (norm_nonneg _) (by positivity)
      _ = 4 * C12 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((a : ℝ) * Y) ^ (1 / 2 : ℝ) * (h / Y) ^ 12 := by ring
      _ ≤ 4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M := hBconst
  have hRy_le : ‖((6 / (Real.pi ^ 2 * (d : ℝ)) : ℝ) : ℂ) * Ry‖ ≤
      (2 * Real.pi * C12' + C12) * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M := by
    have hA1_le : ∀ t : ℝ, 0 ≤ t → |A1 t| ≤ 1 := by
      intro t ht; unfold A1 sf4CenterSum
      rw [ite_eq_right (not_lt.mpr ht), Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one, one_mul]
      have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
      have h2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
      rw [abs_le]; constructor <;> linarith
    have hint_R : IntegrableOn (fun t : ℝ => ((A1 t - A1 x : ℝ) : ℂ) * deriv (sf4F Φ) ((x - t) / H)) (Set.Ioi (0 : ℝ)) :=
      (sf4_abel_identity hΦ hsupp zero_le_one (b := fun _ => (1 : ℝ)) (α := 1)
        (fun _ => by norm_num) (by norm_num) hx0 hH0).2.1
    have hdom_R : Integrable (fun t : ℝ => 2 * (C12' / (1 + |(x - t) / H|) ^ 2)) := by
      have h1 := (sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).1
      have h2 := ((h1.comp_div hH0.ne').comp_sub_left x).const_mul (2 * C12')
      refine h2.congr (Filter.Eventually.of_forall (fun t => by dsimp only; ring))
    have hI_R : ‖((1 / H : ℝ) : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
        ((A1 t - A1 x : ℝ) : ℂ) * deriv (sf4F Φ) ((x - t) / H)‖ ≤ 2 * Real.pi * C12' := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 : ‖∫ t in Set.Ioi (0 : ℝ), ((A1 t - A1 x : ℝ) : ℂ) * deriv (sf4F Φ) ((x - t) / H)‖ ≤
          ∫ t in Set.Ioi (0 : ℝ), 2 * (C12' / (1 + |(x - t) / H|) ^ 2) := by
        calc _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖((A1 t - A1 x : ℝ) : ℂ) * deriv (sf4F Φ) ((x - t) / H)‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ t in Set.Ioi (0 : ℝ), 2 * (C12' / (1 + |(x - t) / H|) ^ 2) := by
              refine MeasureTheory.setIntegral_mono_on hint_R.norm hdom_R.integrableOn measurableSet_Ioi (fun t ht => ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hA : |A1 t - A1 x| ≤ 2 := (abs_sub _ _).trans (by linarith [hA1_le t (le_of_lt ht), hA1_le x hx0.le])
              have hd2 : ‖deriv (sf4F Φ) ((x - t) / H)‖ ≤ C12' / (1 + |(x - t) / H|) ^ 2 :=
                (hb12' _).trans (div_le_div_of_nonneg_left hC12'.le (by positivity)
                  (pow_le_pow_right₀ (by linarith [abs_nonneg ((x - t) / H)]) (by norm_num)))
              exact mul_le_mul hA hd2 (norm_nonneg _) (by norm_num)
      have h2 : (∫ t in Set.Ioi (0 : ℝ), 2 * (C12' / (1 + |(x - t) / H|) ^ 2)) ≤
          ∫ t : ℝ, 2 * (C12' / (1 + |(x - t) / H|) ^ 2) :=
        MeasureTheory.setIntegral_le_integral hdom_R (Filter.Eventually.of_forall (fun _ => by positivity))
      have h3 : (∫ t : ℝ, 2 * (C12' / (1 + |(x - t) / H|) ^ 2)) =
          H * (2 * C12' * ∫ s : ℝ, (1 : ℝ) / (1 + |s|) ^ 2) := by
        have heq : (fun t : ℝ => 2 * (C12' / (1 + |(x - t) / H|) ^ 2)) =
            fun t => (2 * C12') * ((1 : ℝ) / (1 + |(x - t) / H|) ^ 2) := by ext t; ring
        have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
          (s := Set.univ) (f := fun t : ℝ => (x - t) / H) (f' := fun _ => -(1 / H))
          MeasurableSet.univ
          (fun t _ => (((hasDerivAt_id t).const_sub x).div_const H).hasDerivWithinAt.congr_deriv (by ring))
          (fun t₁ _ t₂ _ h => by
            have h1 : x - t₁ = x - t₂ := by
              have hmul := congrArg (· * H) h
              rw [div_mul_cancel₀ _ hH0.ne', div_mul_cancel₀ _ hH0.ne'] at hmul
              exact hmul
            linarith only [h1])
          (fun s : ℝ => (1 : ℝ) / (1 + |s|) ^ 2)
        have himg : (fun t : ℝ => (x - t) / H) '' (Set.univ : Set ℝ) = Set.univ := by
          ext s; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
          refine ⟨x - H * s, ?_⟩; field_simp [hH0.ne']; ring
        rw [himg, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ] at hch
        have hpull : (∫ t : ℝ, |-(1 / H)| • ((1 : ℝ) / (1 + |(x - t) / H|) ^ 2)) =
            (1 / H) * ∫ t : ℝ, (1 : ℝ) / (1 + |(x - t) / H|) ^ 2 := by
          simp_rw [abs_neg, abs_of_pos (div_pos zero_lt_one hH0), smul_eq_mul]
          exact integral_const_mul _ _
        rw [hpull] at hch
        have hint_eq : (∫ t : ℝ, (1 : ℝ) / (1 + |(x - t) / H|) ^ 2) =
            H * ∫ s : ℝ, (1 : ℝ) / (1 + |s|) ^ 2 := by
          calc (∫ t : ℝ, (1 : ℝ) / (1 + |(x - t) / H|) ^ 2)
              = H * ((1 / H) * ∫ t : ℝ, (1 : ℝ) / (1 + |(x - t) / H|) ^ 2) := by field_simp [hH0.ne']
            _ = H * ∫ s : ℝ, (1 : ℝ) / (1 + |s|) ^ 2 := by rw [← hch]
        rw [heq, integral_const_mul, hint_eq]; ring
      calc (1 / H) * ‖∫ t in Set.Ioi (0 : ℝ), _‖
          ≤ (1 / H) * (H * (2 * C12' * ∫ s : ℝ, (1 : ℝ) / (1 + |s|) ^ 2)) :=
            mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3.le)) (by positivity)
        _ = 2 * C12' * ∫ s : ℝ, (1 : ℝ) / (1 + |s|) ^ 2 := by field_simp [hH0.ne']
        _ ≤ 2 * C12' * Real.pi := mul_le_mul_of_nonneg_left (sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).2 (by positivity)
        _ = 2 * Real.pi * C12' := by ring
    have hF_R : ‖(A1 x : ℂ) * sf4F Φ (x / H)‖ ≤ C12 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hF : ‖sf4F Φ (x / H)‖ ≤ C12 :=
        (hb12 _).trans (div_le_self hC12.le (one_le_pow₀ (by linarith [abs_nonneg (x / H)])))
      calc |A1 x| * ‖sf4F Φ (x / H)‖ ≤ 1 * C12 := mul_le_mul (hA1_le x hx0.le) hF (norm_nonneg _) zero_le_one
        _ = C12 := one_mul _
    have hRconst : (6 / (Real.pi ^ 2 * (d : ℝ))) * (2 * Real.pi * C12' + C12) ≤
        (2 * Real.pi * C12' + C12) * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M := by
      have h6pi : (6 : ℝ) / Real.pi ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith [Real.pi_gt_three]) (sq_nonneg _)
      have hd_cmp : (d : ℝ)⁻¹ ≤ (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
      have h1M : 1 ≤ M := by
        have h1 : (1 : ℝ) ≤ ((a : ℝ) * h) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by nlinarith) (by norm_num)
        unfold M; linarith [show 0 ≤ (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ) by positivity]
      calc (6 / (Real.pi ^ 2 * (d : ℝ))) * (2 * Real.pi * C12' + C12)
          = (6 / Real.pi ^ 2) * (d : ℝ)⁻¹ * (2 * Real.pi * C12' + C12) := by ring
        _ ≤ 1 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * (2 * Real.pi * C12' + C12) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h6pi hd_cmp (by positivity) zero_le_one) (by positivity)
        _ = (2 * Real.pi * C12' + C12) * (d : ℝ) ^ (-(1 / 4 : ℝ)) * 1 := by ring
        _ ≤ (2 * Real.pi * C12' + C12) * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M := mul_le_mul_of_nonneg_left h1M (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hI_R hF_R)) (by positivity)).trans hRconst
  have hId_sq : ‖Id‖ ^ 2 ≤ Real.pi * (9 / 4 * C12') ^ 2 * ∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
      (if xd - ud * w < 0 then 0 else (sf10E1 (xd - ud * w) - sf10E1 xd) ^ 2) :=
    sf10_Sd_cent_Id_sq hΦ hsupp hC12' hb12' hxd0 hud0 hy
  have h3sq : ∀ z₁ z₂ z₃ : ℂ, ‖z₁ + z₂ - z₃‖ ^ 2 ≤ 3 * ‖z₁‖ ^ 2 + 3 * ‖z₂‖ ^ 2 + 3 * ‖z₃‖ ^ 2 := by
    intro z₁ z₂ z₃
    have h1 : ‖z₁ + z₂ - z₃‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith only [h2, sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₂‖ - ‖z₃‖), sq_nonneg (‖z₁‖ - ‖z₃‖)]
  rw [hdecomp]
  have h1 := h3sq Id Bd (((6 / (Real.pi ^ 2 * (d : ℝ)) : ℝ) : ℂ) * Ry)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hBd_le 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hRy_le 2
  linarith only [h1, hId_sq, h2, h3]

lemma sf10_Sd_cent_L2 {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a d : ℕ) (h Y : ℝ), 1 ≤ a → 1 ≤ d → 4 ≤ h → h ^ (5 / 2 : ℝ) ≤ Y →
      IntegrableOn (fun y : ℝ => ‖sf10SdCent Φ a d h Y y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) ∧
      (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖sf10SdCent Φ a d h Y y‖ ^ 2) ≤
        C * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
          (((a : ℝ) * h) ^ (1 / 4 : ℝ) + (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ)) ^ 2 := by
  obtain ⟨C12, hC12, hb12⟩ := sf4F_decay hΦ hsupp 12
  obtain ⟨C12', hC12', hb12'⟩ := sf4F_deriv_decay hΦ hsupp 12
  obtain ⟨Cvar, hCvar, hvar⟩ := sf10_Vw_bound
  let Ctot : ℝ := 1000 * (Real.pi * (9 / 4 * C12') ^ 2 * Cvar + C12 ^ 2 + (Real.pi * C12' + C12) ^ 2)
  refine ⟨Ctot, by unfold Ctot; positivity, ?_⟩
  intro a d h Y ha hd hh hY
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hh0 _) hY
  let Xd : ℝ := (a : ℝ) * Y / (d : ℝ)
  let ud : ℝ := (a : ℝ) * h / (d : ℝ)
  let M : ℝ := ((a : ℝ) * h) ^ (1 / 4 : ℝ) + (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ)
  have hXd0 : 0 < Xd := by unfold Xd; positivity
  have hud0 : 0 < ud := by unfold ud; positivity
  let K : ℝ × ℝ → ℝ := fun p =>
    (1 : ℝ) / (1 + |p.2|) ^ 22 *
      (if Xd / p.1 - ud * p.2 < 0 then 0 else (sf10E1 (Xd / p.1 - ud * p.2) - sf10E1 (Xd / p.1)) ^ 2)
  have hK_meas : Measurable K := by
    have habs_m : Measurable (fun w : ℝ => |w|) := continuous_abs.measurable
    unfold K sf10E1
    refine (measurable_const.div ((measurable_const.add (habs_m.comp measurable_snd)).pow_const 22)).mul ?_
    refine Measurable.ite
      (measurableSet_lt ((measurable_const.div measurable_fst).sub (measurable_const.mul measurable_snd)) measurable_const)
      measurable_const ?_
    exact (((sf4CenterSum_measurable _ _).comp ((measurable_const.div measurable_fst).sub (measurable_const.mul measurable_snd))).sub
      ((sf4CenterSum_measurable _ _).comp (measurable_const.div measurable_fst))).pow_const 2
  have hK_prod_int : Integrable K ((volume.restrict (Set.Icc (1 : ℝ) (3 / 2))).prod volume) := by
    have hdom_prod : Integrable (fun p : ℝ × ℝ => (2 * (ud + 1)) ^ 2 * (1 / (1 + |p.2|) ^ 20))
        ((volume.restrict (Set.Icc (1 : ℝ) (3 / 2))).prod volume) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).mul_prod
        (sf4_integral_inv_one_add_abs_pow (m := 20) (by norm_num)).1
    refine hdom_prod.mono' hK_meas.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Icc (1 : ℝ) (3 / 2))).prod volume),
        p ∈ Set.Icc (1 : ℝ) (3 / 2) ×ˢ (Set.univ : Set ℝ) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod MeasurableSet.univ)).mpr
        ((ae_restrict_mem measurableSet_Icc).mono (fun y hy => Filter.Eventually.of_forall (fun w => ⟨hy, trivial⟩)))
    filter_upwards [hae] with p hp
    unfold K sf10E1
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs with hlt
    · rw [mul_zero]; positivity
    · push Not at hlt
      have hy0 : 0 < p.1 := by linarith [hp.1.1]
      have hsub := sf4CenterSum_sub_abs_le zero_le_one sf10_mu_sq_abs_le_one sf10_six_div_pi_sq_abs_le_one
        (div_nonneg hXd0.le hy0.le) hlt
      have hdiff : |(Xd / p.1 - ud * p.2) - Xd / p.1| = ud * |p.2| := by
        rw [show (Xd / p.1 - ud * p.2) - Xd / p.1 = -(ud * p.2) by ring, abs_neg, abs_mul, abs_of_pos hud0]
      rw [hdiff] at hsub
      have h1 : 2 * 1 * (ud * |p.2| + 1) ≤ (2 * (ud + 1)) * (1 + |p.2|) := by nlinarith [abs_nonneg p.2]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hsub.trans h1) 2
      rw [sq_abs, mul_pow] at hsq
      have hne : (1 : ℝ) + |p.2| ≠ 0 := by positivity
      calc (1 : ℝ) / (1 + |p.2|) ^ 22 * _
          ≤ (1 : ℝ) / (1 + |p.2|) ^ 22 * ((2 * (ud + 1)) ^ 2 * (1 + |p.2|) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 * (ud + 1)) ^ 2 * (1 / (1 + |p.2|) ^ 20) := by field_simp [hne]
  have hS_meas : Measurable (fun y : ℝ => ‖sf10SdCent Φ a d h Y y‖ ^ 2) := by
    unfold sf10SdCent
    have hk_m : ∀ q : ℝ, Measurable (fun y : ℝ => sf4K Φ a h Y y q) := fun q => by
      unfold sf4K sf4H
      exact (sf4F_continuous hΦ hsupp).measurable.comp
        (((measurable_const.div measurable_id).sub measurable_const).div
          (measurable_const.div (measurable_id.pow_const 2)))
    refine (Measurable.norm ((Measurable.tsum (fun n => measurable_const.mul (hk_m _))).sub
      (measurable_const.mul (Measurable.tsum (fun q => hk_m _))))).pow_const 2
  have hRHS_int : IntegrableOn (fun y : ℝ =>
      3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ w : ℝ, K (y, w)) +
      3 * (4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2 +
      3 * ((2 * Real.pi * C12' + C12) * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2)
      (Set.Icc (1 : ℝ) (3 / 2)) :=
    (((hK_prod_int.integral_prod_left.const_mul _).const_mul _).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hpt_sq : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
      ‖sf10SdCent Φ a d h Y y‖ ^ 2 ≤
        3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ w : ℝ, K (y, w)) +
        3 * (4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2 +
        3 * ((2 * Real.pi * C12' + C12) * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2 :=
    fun _ hy => sf10_Sd_cent_pt_sq hΦ hsupp hC12 hb12 hC12' hb12' ha hd hh hY hy
  have hS_int : IntegrableOn (fun y : ℝ => ‖sf10SdCent Φ a d h Y y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) := by
    refine hRHS_int.mono' hS_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt_sq y hy
  refine ⟨hS_int, ?_⟩
  let Gx : ℝ × ℝ → ℝ := fun p =>
    (1 : ℝ) / (1 + |p.2|) ^ 22 *
      (if p.1 - ud * p.2 < 0 then 0 else (sf10E1 (p.1 - ud * p.2) - sf10E1 p.1) ^ 2)
  have hGx_prod_int : Integrable Gx ((volume.restrict (Set.Icc ((2 / 3 : ℝ) * Xd) Xd)).prod volume) := by
    have hGx_meas : Measurable Gx := by
      have habs_m : Measurable (fun w : ℝ => |w|) := continuous_abs.measurable
      unfold Gx sf10E1
      refine (measurable_const.div ((measurable_const.add (habs_m.comp measurable_snd)).pow_const 22)).mul ?_
      refine Measurable.ite
        (measurableSet_lt (measurable_fst.sub (measurable_const.mul measurable_snd)) measurable_const)
        measurable_const ?_
      exact (((sf4CenterSum_measurable _ _).comp (measurable_fst.sub (measurable_const.mul measurable_snd))).sub
        ((sf4CenterSum_measurable _ _).comp measurable_fst)).pow_const 2
    have hdom_prod : Integrable (fun p : ℝ × ℝ => (2 * (ud + 1)) ^ 2 * (1 / (1 + |p.2|) ^ 20))
        ((volume.restrict (Set.Icc ((2 / 3 : ℝ) * Xd) Xd)).prod volume) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).mul_prod
        (sf4_integral_inv_one_add_abs_pow (m := 20) (by norm_num)).1
    refine hdom_prod.mono' hGx_meas.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Icc ((2 / 3 : ℝ) * Xd) Xd)).prod volume),
        p ∈ Set.Icc ((2 / 3 : ℝ) * Xd) Xd ×ˢ (Set.univ : Set ℝ) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod MeasurableSet.univ)).mpr
        ((ae_restrict_mem measurableSet_Icc).mono (fun x hx => Filter.Eventually.of_forall (fun w => ⟨hx, trivial⟩)))
    filter_upwards [hae] with p hp
    unfold Gx sf10E1
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs with hlt
    · rw [mul_zero]; positivity
    · push Not at hlt
      have hsub := sf4CenterSum_sub_abs_le zero_le_one sf10_mu_sq_abs_le_one sf10_six_div_pi_sq_abs_le_one
        (s := p.1) (t := p.1 - ud * p.2) (by linarith [hp.1.1, hXd0]) hlt
      have hdiff : |(p.1 - ud * p.2) - p.1| = ud * |p.2| := by
        rw [show (p.1 - ud * p.2) - p.1 = -(ud * p.2) by ring, abs_neg, abs_mul, abs_of_pos hud0]
      rw [hdiff] at hsub
      have h1 : 2 * 1 * (ud * |p.2| + 1) ≤ (2 * (ud + 1)) * (1 + |p.2|) := by nlinarith [abs_nonneg p.2]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hsub.trans h1) 2
      rw [sq_abs, mul_pow] at hsq
      have hne : (1 : ℝ) + |p.2| ≠ 0 := by positivity
      calc (1 : ℝ) / (1 + |p.2|) ^ 22 * _
          ≤ (1 : ℝ) / (1 + |p.2|) ^ 22 * ((2 * (ud + 1)) ^ 2 * (1 + |p.2|) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 * (ud + 1)) ^ 2 * (1 / (1 + |p.2|) ^ 20) := by field_simp [hne]
  have hw_rhs_int : Integrable (fun w : ℝ => (1 : ℝ) / (1 + |w|) ^ 22 *
      ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
        if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) := by
    refine hGx_prod_int.integral_prod_right.congr (Filter.Eventually.of_forall (fun w => ?_))
    dsimp only [Gx]; rw [integral_const_mul]
  have hpull_w : ∀ w : ℝ,
      (∫ y in Set.Icc (1 : ℝ) (3 / 2), K (y, w)) ≤
        (9 / (4 * Xd)) * ((1 : ℝ) / (1 + |w|) ^ 22 *
          ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
            if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) := by
    intro w
    let fw : ℝ → ℝ := fun x =>
      if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2
    have hfw_meas : Measurable fw := by
      unfold fw sf10E1
      refine Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const) measurable_const)
        measurable_const ?_
      exact (((sf4CenterSum_measurable _ _).comp (measurable_id.sub measurable_const)).sub
        (sf4CenterSum_measurable _ _)).pow_const 2
    have hfw_nn : ∀ x : ℝ, 0 ≤ fw x := fun x => by unfold fw; split_ifs <;> positivity
    have hfw_bd : ∀ x : ℝ, 0 ≤ x → fw x ≤ (2 * (ud * |w| + 1)) ^ 2 := by
      intro x hx; unfold fw; split_ifs with hlt
      · positivity
      · push Not at hlt
        have hsub := sf4CenterSum_sub_abs_le zero_le_one sf10_mu_sq_abs_le_one sf10_six_div_pi_sq_abs_le_one hx hlt
        have hdiff : |(x - ud * w) - x| = ud * |w| := by
          rw [show (x - ud * w) - x = -(ud * w) by ring, abs_neg, abs_mul, abs_of_pos hud0]
        rw [hdiff] at hsub
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
        rw [sq_abs] at hsq; simpa only [sf10E1, mul_one, one_mul] using hsq
    have hfw_int_x : IntegrableOn fw (Set.Icc ((2 / 3 : ℝ) * Xd) Xd) := sf10_fw_integrableOn hXd0 hud0 w
    have himg : (fun y : ℝ => Xd / y) '' Set.Icc (1 : ℝ) (3 / 2) = Set.Icc ((2 / 3 : ℝ) * Xd) Xd := by
      ext x; simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨y, ⟨hy1, hy32⟩, rfl⟩
        exact ⟨by rw [le_div_iff₀ (by linarith)]; nlinarith, div_le_self hXd0.le hy1⟩
      · rintro ⟨hxlo, hxhi⟩
        have hx0 : 0 < x := by linarith
        refine ⟨Xd / x, ⟨(one_le_div hx0).mpr hxhi, (div_le_iff₀ hx0).mpr (by linarith)⟩, ?_⟩
        field_simp [hx0.ne']
    have hinj : Set.InjOn (fun y : ℝ => Xd / y) (Set.Icc (1 : ℝ) (3 / 2)) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have hy₁0 : y₁ ≠ 0 := by linarith [hy₁.1]
      have hy₂0 : y₂ ≠ 0 := by linarith [hy₂.1]
      field_simp [hy₁0, hy₂0] at heq; exact heq.symm
    have hderiv : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
        HasDerivWithinAt (fun y : ℝ => Xd / y) (-Xd / y ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) y := by
      intro y hy
      have hy0 : y ≠ 0 := by linarith [hy.1]
      have hd1 := ((hasDerivAt_id y).inv hy0).const_mul Xd
      have heq : (fun y : ℝ => Xd / y) = fun y => Xd * y⁻¹ := by ext t; rw [div_eq_mul_inv]
      rw [heq]; refine hd1.hasDerivWithinAt.congr_deriv (by dsimp only [id]; ring)
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hderiv hinj fw
    rw [himg] at hch
    have hjac_int : IntegrableOn (fun y => |-Xd / y ^ 2| • fw (Xd / y)) (Set.Icc (1 : ℝ) (3 / 2)) :=
      (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul (g := fw)
        measurableSet_Icc hderiv hinj).mp (by rwa [himg])
    have hcomp_int : IntegrableOn (fun y => fw (Xd / y)) (Set.Icc (1 : ℝ) (3 / 2)) := by
      refine (integrableOn_const (C := (2 * (ud * |w| + 1)) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
        (hfw_meas.comp (measurable_const.div measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (hfw_nn _)]
      exact hfw_bd _ (div_nonneg hXd0.le (by linarith [hy.1]))
    have hpt_j : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
        fw (Xd / y) ≤ (9 / (4 * Xd)) * (|-Xd / y ^ 2| • fw (Xd / y)) := by
      intro y hy
      have hy0 : 0 < y := by linarith [hy.1]
      have hy2 : y ^ 2 ≤ 9 / 4 := by nlinarith [hy.1, hy.2]
      rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos hXd0, abs_of_pos (sq_pos_of_pos hy0)]
      have h1 : (1 : ℝ) ≤ (9 / (4 * Xd)) * (Xd / y ^ 2) := by
        have : (9 / (4 * Xd)) * (Xd / y ^ 2) = (9 / 4) / y ^ 2 := by field_simp [hXd0.ne', hy0.ne']
        rw [this, one_le_div (sq_pos_of_pos hy0)]; exact hy2
      calc fw (Xd / y) = 1 * fw (Xd / y) := (one_mul _).symm
        _ ≤ ((9 / (4 * Xd)) * (Xd / y ^ 2)) * fw (Xd / y) := mul_le_mul_of_nonneg_right h1 (hfw_nn _)
        _ = (9 / (4 * Xd)) * (Xd / y ^ 2 * fw (Xd / y)) := by ring
    have hfy_le : (∫ y in Set.Icc (1 : ℝ) (3 / 2), fw (Xd / y)) ≤
        (9 / (4 * Xd)) * ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd, fw x := by
      calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), fw (Xd / y))
          ≤ ∫ y in Set.Icc (1 : ℝ) (3 / 2), (9 / (4 * Xd)) * (|-Xd / y ^ 2| • fw (Xd / y)) :=
            MeasureTheory.setIntegral_mono_on hcomp_int (hjac_int.const_mul _) measurableSet_Icc hpt_j
        _ = (9 / (4 * Xd)) * ∫ y in Set.Icc (1 : ℝ) (3 / 2), |-Xd / y ^ 2| • fw (Xd / y) := integral_const_mul _ _
        _ = (9 / (4 * Xd)) * ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd, fw x := by rw [hch]
    have hKeq : (∫ y in Set.Icc (1 : ℝ) (3 / 2), K (y, w)) =
        (1 : ℝ) / (1 + |w|) ^ 22 * ∫ y in Set.Icc (1 : ℝ) (3 / 2), fw (Xd / y) := by
      dsimp only [K, fw]; rw [integral_const_mul]
    rw [hKeq]
    calc (1 : ℝ) / (1 + |w|) ^ 22 * ∫ y in Set.Icc (1 : ℝ) (3 / 2), fw (Xd / y)
        ≤ (1 : ℝ) / (1 + |w|) ^ 22 * ((9 / (4 * Xd)) * ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd, fw x) :=
          mul_le_mul_of_nonneg_left hfy_le (by positivity)
      _ = (9 / (4 * Xd)) * ((1 : ℝ) / (1 + |w|) ^ 22 * ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd, fw x) := by ring
  have hswap : (∫ y in Set.Icc (1 : ℝ) (3 / 2), ∫ w : ℝ, K (y, w)) ≤
      (9 / 4 : ℝ) * (Cvar * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2) := by
    rw [MeasureTheory.integral_integral_swap hK_prod_int]
    calc (∫ w : ℝ, ∫ y in Set.Icc (1 : ℝ) (3 / 2), K (y, w))
        ≤ ∫ w : ℝ, (9 / (4 * Xd)) * ((1 : ℝ) / (1 + |w|) ^ 22 *
            ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
              if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) :=
          MeasureTheory.integral_mono hK_prod_int.integral_prod_right (hw_rhs_int.const_mul _) hpull_w
      _ = (9 / 4 : ℝ) * ((1 / Xd) * ∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
            ∫ x in Set.Icc ((2 / 3 : ℝ) * Xd) Xd,
              if x - ud * w < 0 then 0 else (sf10E1 (x - ud * w) - sf10E1 x) ^ 2) := by
          rw [integral_const_mul]; ring
      _ ≤ (9 / 4 : ℝ) * (Cvar * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2) :=
          mul_le_mul_of_nonneg_left (hvar a d h Y ha hd hh hY) (by norm_num)
  have hvol : volume.real (Set.Icc (1 : ℝ) (3 / 2)) = 1 / 2 := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hsq_d : ((d : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast ((d : ℝ) ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hd0.le]; norm_num
  have hRHS_eq : (∫ y in Set.Icc (1 : ℝ) (3 / 2),
      (3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ w : ℝ, K (y, w)) +
       3 * (4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2 +
       3 * ((2 * Real.pi * C12' + C12) * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2)) =
      3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ y in Set.Icc (1 : ℝ) (3 / 2), ∫ w : ℝ, K (y, w)) +
      (1 / 2 : ℝ) * (3 * (4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2) +
      (1 / 2 : ℝ) * (3 * ((2 * Real.pi * C12' + C12) * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2) := by
    let g1 : ℝ → ℝ := fun y => 3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ w : ℝ, K (y, w))
    let c2 : ℝ := 3 * (4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2
    let c3 : ℝ := 3 * ((2 * Real.pi * C12' + C12) * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2
    have hg1 : IntegrableOn g1 (Set.Icc (1 : ℝ) (3 / 2)) :=
      (hK_prod_int.integral_prod_left.const_mul _).const_mul _
    have hc2 : IntegrableOn (fun _ : ℝ => c2) (Set.Icc (1 : ℝ) (3 / 2)) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hc3 : IntegrableOn (fun _ : ℝ => c3) (Set.Icc (1 : ℝ) (3 / 2)) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have h12 : IntegrableOn (fun y => g1 y + c2) (Set.Icc (1 : ℝ) (3 / 2)) := hg1.add hc2
    change (∫ y in Set.Icc (1 : ℝ) (3 / 2), (g1 y + c2) + c3) = _
    rw [MeasureTheory.integral_add (f := fun y => g1 y + c2) (g := fun _ => c3) h12 hc3,
      MeasureTheory.integral_add (f := g1) (g := fun _ => c2) hg1 hc2]
    dsimp only [g1, c2, c3]
    rw [integral_const_mul, integral_const_mul, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, hvol]
  calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖sf10SdCent Φ a d h Y y‖ ^ 2)
      ≤ ∫ y in Set.Icc (1 : ℝ) (3 / 2),
          (3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ w : ℝ, K (y, w)) +
           3 * (4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2 +
           3 * ((2 * Real.pi * C12' + C12) * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2) :=
        MeasureTheory.setIntegral_mono_on hS_int hRHS_int measurableSet_Icc hpt_sq
    _ = 3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ y in Set.Icc (1 : ℝ) (3 / 2), ∫ w : ℝ, K (y, w)) +
        (1 / 2 : ℝ) * (3 * (4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2) +
        (1 / 2 : ℝ) * (3 * ((2 * Real.pi * C12' + C12) * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2) := hRHS_eq
    _ ≤ 3 * (Real.pi * (9 / 4 * C12') ^ 2 * ((9 / 4 : ℝ) * (Cvar * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2))) +
        (1 / 2 : ℝ) * (3 * (16 * C12 ^ 2 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2)) +
        (1 / 2 : ℝ) * (3 * (4 * (Real.pi * C12' + C12) ^ 2 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2)) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hswap (by positivity)) (by norm_num)
        · have heq : (4 * C12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2 = 16 * C12 ^ 2 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, hsq_d]; ring
          rw [heq]
        · have hle : (2 * Real.pi * C12' + C12) ^ 2 ≤ 4 * (Real.pi * C12' + C12) ^ 2 := by
            have h1 : 2 * Real.pi * C12' + C12 ≤ 2 * (Real.pi * C12' + C12) := by linarith
            have h2 := pow_le_pow_left₀ (by positivity) h1 2
            linarith only [h2, show (2 * (Real.pi * C12' + C12)) ^ 2 = 4 * (Real.pi * C12' + C12) ^ 2 by ring]
          have heq : ((2 * Real.pi * C12' + C12) * (d : ℝ) ^ (-(1 / 4 : ℝ)) * M) ^ 2 =
              (2 * Real.pi * C12' + C12) ^ 2 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 := by
            rw [mul_pow, mul_pow, hsq_d]
          rw [heq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (sq_nonneg M))
            (by norm_num)) (by norm_num)
    _ ≤ Ctot * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 := by
        unfold Ctot
        have hnn : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2 := by positivity
        have hcoeff : 3 * (9 / 4 : ℝ) * (Real.pi * (9 / 4 * C12') ^ 2 * Cvar) + 24 * C12 ^ 2 + 6 * (Real.pi * C12' + C12) ^ 2 ≤
            1000 * (Real.pi * (9 / 4 * C12') ^ 2 * Cvar + C12 ^ 2 + (Real.pi * C12' + C12) ^ 2) := by
          nlinarith only [show 0 ≤ Real.pi * (9 / 4 * C12') ^ 2 * Cvar by positivity,
            sq_nonneg C12, sq_nonneg (Real.pi * C12' + C12)]
        have h1 := mul_le_mul_of_nonneg_right hcoeff hnn
        linarith only [h1]


end

end Conjectures.TriangleLogSaving.SF10V2Aux
