import Mathlib
noncomputable section
namespace RsCut
open Complex Filter
open scoped Classical Topology
private def num (p : ℂ) := Complex.cos (2 * (Real.pi : ℂ) * (p ^ 2 - p - 1/16))
private def den (p : ℂ) := Complex.cos (2 * (Real.pi : ℂ) * p)
private def corr (p : ℂ) := if p = 1 / 4 ∨ p = 3 / 4 then 1/2 else num p / den p

private theorem atC (p : ℂ) (hl : -1/4 < p.re) (hu : p.re < 5/4) :
    AnalyticAt ℂ corr p := by
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha : AnalyticAt ℂ num p := by unfold num; fun_prop
  have hb : AnalyticAt ℂ den p := by unfold den; fun_prop
  have dz (x : ℂ) (h : x = 1/4 ∨ x = 3/4) : den x = 0 := by
    unfold den
    rcases h with rfl|rfl
    · rw [show 2 * (Real.pi:ℂ) * (1/4) = Real.pi / 2 by ring, Complex.cos_pi_div_two]
    · rw [show 2 * (Real.pi:ℂ) * (3/4) = Real.pi / 2 + Real.pi by ring,
        Complex.cos_add_pi, Complex.cos_pi_div_two, neg_zero]
  by_cases hd : den p = 0
  · obtain ⟨k,hk⟩ := Complex.cos_eq_zero_iff.mp hd
    have he : p = (2*(k:ℂ)+1)/4 := by
      apply mul_left_cancel₀ (show 2*(Real.pi:ℂ) ≠ 0 by exact mul_ne_zero two_ne_zero hπ)
      rw [hk]; ring
    have hr : p.re = (2*(k:ℝ)+1)/4 := by rw [he]; norm_num [Complex.div_re]
    have hk0 : -1 < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
    have hk1 : k < 2 := by exact_mod_cast (show (k:ℝ) < 2 by linarith)
    have hp : p = 1/4 ∨ p = 3/4 := by interval_cases k <;> norm_num at he ⊢ <;> aesop
    have harg : 2 * (Real.pi:ℂ) * (p^2-p-1/16) = -(Real.pi:ℂ)/2 := by
      rcases hp with rfl | rfl <;> ring
    have hn : num p = 0 := by
      unfold num
      rw [harg, neg_div, Complex.cos_neg, Complex.cos_pi_div_two]
    have df : deriv den p = -Complex.sin (2 * (Real.pi:ℂ) * p) * (2 * (Real.pi:ℂ) * 1) :=
      ((hasDerivAt_id' p).const_mul (2*(Real.pi:ℂ))).ccos.deriv
    have dg := (((((hasDerivAt_id' p).pow 2).sub (hasDerivAt_id' p)).sub_const
      (1/16:ℂ)).const_mul (2*(Real.pi:ℂ))).ccos.deriv
    change deriv num p = _ at dg
    simp only [Pi.pow_apply, Pi.sub_apply] at dg
    have hne : dslope den p p ≠ 0 := by
      rw [dslope_same, df]
      apply mul_ne_zero (neg_ne_zero.mpr _) (mul_ne_zero (mul_ne_zero two_ne_zero hπ) one_ne_zero)
      have hh := Complex.sin_sq_add_cos_sq (2 * (Real.pi:ℂ) * p)
      unfold den at hd
      intro hz
      rw [hd,hz] at hh
      norm_num at hh
    apply ((ha.dslope p).div (hb.dslope p) hne).congr
    filter_upwards [(hb.dslope p).continuousAt.eventually_ne hne] with x hx
    rw [Pi.div_apply]
    by_cases hxp : x = p
    · subst x
      unfold corr
      rw [if_pos hp, div_eq_iff hx, dslope_same, dslope_same, df,dg,harg,neg_div,Complex.sin_neg,
        Complex.sin_pi_div_two]
      rcases hp with rfl|rfl
      · rw [show 2 * (Real.pi:ℂ) * (1/4) = Real.pi / 2 by ring, Complex.sin_pi_div_two]; ring
      · rw [show 2 * (Real.pi:ℂ) * (3/4) = Real.pi / 2 + Real.pi by ring,
          Complex.sin_add_pi,Complex.sin_pi_div_two]; ring
    · have hdx : den x ≠ 0 := by
        intro hx'
        apply hx
        rw [dslope_of_ne _ hxp, slope_def_field, hd,hx', sub_self, zero_div]
      rw [dslope_of_ne _ hxp,dslope_of_ne _ hxp,slope_def_field,slope_def_field, hn,hd,
        sub_zero,sub_zero,corr,if_neg (mt (dz x) hdx)]
      field_simp [sub_ne_zero.mpr hxp]
  · apply (ha.div hb hd).congr
    filter_upwards [hb.continuousAt.eventually_ne hd] with x hx
    rw [Pi.div_apply]
    rw [corr,if_neg (mt (dz x) hx)]

set_option maxHeartbeats 1600000 in
private theorem atR (K : ℕ) (z : ℂ) (hk : 1 ≤ K)
    (hl : 2 * Real.pi * (K : ℝ) ^ 2 < z.re)
    (hu : z.re < 2 * Real.pi * ((K : ℝ) + 1) ^ 2)
    (hi : |z.im| ≤ 1) :
    AnalyticAt ℂ (fun z : ℂ =>
      let y := z / (2 * (Real.pi : ℂ))
      let p := y ^ (1 / 2 : ℂ) - (K : ℂ)
      (-1 : ℂ) ^ (K - 1) * y ^ (-1 / 4 : ℂ) * corr p) z := by
  let Y (x : ℂ) := x / (2 * (Real.pi : ℂ))
  let y := Y z
  let w := y ^ (1/2:ℂ)
  have hk1 : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hπ := Real.pi_gt_three
  have hp : 0 < 2 * Real.pi := by linarith
  have hy : y = z / ((2 * Real.pi : ℝ):ℂ) := by simp [y,Y]
  have yl : (K:ℝ)^2 < y.re := by
    rw [hy,Complex.div_ofReal_re,lt_div_iff₀ hp]; linarith
  have yu : y.re < ((K:ℝ)+1)^2 := by
    rw [hy,Complex.div_ofReal_re,div_lt_iff₀ hp]; linarith
  have yi : |y.im| ≤ 1/4 := by
    rw [hy,Complex.div_ofReal_im,abs_div,abs_of_pos hp,div_le_iff₀ hp]; linarith
  have yp : 0 < y.re := lt_of_le_of_lt (sq_nonneg _) yl
  have yn : y ≠ 0 := fun h => by rw [h,Complex.zero_re] at yp; exact (lt_irrefl _ yp)
  have ws : w^2 = y := by
    unfold w
    rw [← Complex.cpow_mul_nat]
    norm_num
  have wp : 0 ≤ w.re := by
    unfold w
    rw [Complex.cpow_def_of_ne_zero yn,Complex.exp_re]
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_mem_Icc
    norm_num [Complex.mul_im,Complex.div_re,Complex.div_im]
    rw [Complex.log_im]
    constructor <;> linarith [Complex.neg_pi_lt_arg y, Complex.arg_le_pi y]
  have wl : (K:ℝ) < w.re := by
    rw [← ws, sq w, Complex.mul_re] at yl
    nlinarith [sq_nonneg w.im]
  have wu : w.re < (K:ℝ) + 5/4 := by
    have he := Complex.norm_le_abs_re_add_abs_im y
    rw [abs_of_pos yp, ← ws, norm_pow,ws] at he
    have hb := Complex.re_le_norm w
    nlinarith [sq_nonneg (‖w‖-w.re)]
  have hY : AnalyticAt ℂ Y z := by
    unfold Y
    have h0 : (2*(Real.pi:ℂ)) ≠ 0 := by norm_num [Real.pi_ne_zero]
    have ha : AnalyticAt ℂ (fun t : ℂ => t) z := analyticAt_id
    have hb : AnalyticAt ℂ (fun _ : ℂ => 2*(Real.pi:ℂ)) z := analyticAt_const
    exact ha.div hb h0
  have hs : Y z ∈ Complex.slitPlane := Or.inl yp
  have hW : AnalyticAt ℂ (fun t => (Y t) ^ (1/2:ℂ) - (K:ℂ)) z :=
    (hY.cpow analyticAt_const hs).sub analyticAt_const
  have hc := atC (w-(K:ℂ)) (by rw [Complex.sub_re,Complex.natCast_re];linarith)
    (by rw [Complex.sub_re,Complex.natCast_re];linarith)
  have hv : AnalyticAt ℂ (fun t => (Y t)^(-1/4:ℂ)) z := hY.cpow analyticAt_const hs
  have hk0 : AnalyticAt ℂ (fun _ : ℂ => (-1:ℂ)^(K-1)) z := analyticAt_const
  exact (hk0.mul hv).mul (hc.comp (f := fun t => (Y t) ^ (1/2:ℂ) - (K:ℂ)) (x := z) hW)
end RsCut

theorem Conjectures.TriangleLogSaving.Rsv1Cut2 : (open scoped Classical in
let C₀ : ℂ → ℂ := fun p =>
  if p = 1 / 4 ∨ p = 3 / 4 then (1 / 2 : ℂ) else
    Complex.cos (2 * (Real.pi : ℂ) * (p ^ 2 - p - 1 / 16)) /
      Complex.cos (2 * (Real.pi : ℂ) * p)
let Rr (K : ℕ) : ℂ → ℂ := fun z =>
  let y := z / (2 * (Real.pi : ℂ))
  let p := y ^ (1 / 2 : ℂ) - (K : ℂ)
  (-1 : ℂ) ^ (K - 1) * y ^ (-1 / 4 : ℂ) * C₀ p
(∀ p : ℂ, -1 / 4 < p.re → p.re < 5 / 4 → AnalyticAt ℂ C₀ p) ∧
(∀ (K : ℕ) (z : ℂ), 1 ≤ K →
  2 * Real.pi * (K : ℝ) ^ 2 < z.re →
  z.re < 2 * Real.pi * ((K : ℝ) + 1) ^ 2 →
  |z.im| ≤ 1 →
  AnalyticAt ℂ (Rr K) z)) := by
  exact ⟨RsCut.atC, RsCut.atR⟩
