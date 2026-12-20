import Conjectures.Erdos.P114.M0129
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
noncomputable section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
def radialRootEnergy (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x r : ℝ) : ℝ :=
  2 * r ^ (x - 1) *
    ((∑ ν : ZMod m, ‖H (((c / r) ^ x : ℝ) * ZMod.stdAddChar ν) - 1‖ ^ 2) / (m : ℝ))
theorem radialRootEnergy_nonneg (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x r : ℝ)
    (hr : 0 ≤ r) : 0 ≤ radialRootEnergy m H c x r := by
  unfold radialRootEnergy
  positivity
theorem radialRootEnergy_bound (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (c x R r E : ℝ) (hc : 0 < c) (hx : 0 < x)
    (hmx : (m : ℝ) * x = 2) (hRc : c < R) (hrR : R ≤ r)
    (hu : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k + 2) H 0 / ((k + 2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k + 2) H 0 /
      ((k + 2).factorial : ℂ)‖ ^ 2) ≤ E) :
    radialRootEnergy m H c x r ≤
      (2 * E * c ^ (4 * x) / (1 - (c / R) ^ 4)) * r ^ (-3 * x - 1) := by
  have hR : 0 < R := hc.trans hRc
  have hr : 0 < r := hR.trans_le hrR
  have hcr : 0 < c / r := div_pos hc hr
  have hcr1 : c / r < 1 := (div_lt_one hr).mpr (hRc.trans_le hrR)
  have hcR : 0 < c / R := div_pos hc hR
  have hcR1 : c / R < 1 := (div_lt_one hR).mpr hRc
  let q : ℝ := (c / r) ^ x
  have hq : 0 < q := Real.rpow_pos_of_pos hcr _
  have hq1 : q < 1 := Real.rpow_lt_one hcr.le hcr1 hx
  have hden : 0 < 1 - (c / R) ^ 4 := by
    exact sub_pos.mpr (pow_lt_one₀ hcR.le hcR1 (by norm_num))
  have he0 : 0 ≤ E := (tsum_nonneg (fun _ => sq_nonneg _)).trans hE
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hqpow : q ^ (2 * m) = (c / r) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast]
    dsimp only [q]
    rw [← Real.rpow_mul hcr.le]
    congr 1
    push_cast
    nlinarith [hmx]
  have hdenle : 1 - (c / R) ^ 4 ≤ 1 - q ^ (2 * m) := by
    rw [hqpow]
    have hdiv : c / r ≤ c / R := div_le_div_of_nonneg_left hc.le hR hrR
    exact sub_le_sub_left (pow_le_pow_left₀ hcr.le hdiv 4) 1
  have hs := analytic_root_energy_bound m H hHa hH0 hH1 q E hq.le hq1 hu hE
  have havg : (∑ ν : ZMod m, ‖H ((q : ℂ) * ZMod.stdAddChar ν) - 1‖ ^ 2) / (m : ℝ) ≤
      E * q ^ 4 / (1 - (c / R) ^ 4) := by
    apply (div_le_iff₀ hm).mpr
    calc
      _ ≤ (m : ℝ) * E * q ^ 4 / (1 - q ^ (2 * m)) := hs
      _ ≤ (m : ℝ) * E * q ^ 4 / (1 - (c / R) ^ 4) :=
        div_le_div_of_nonneg_left (by positivity) hden hdenle
      _ = _ := by ring
  have hprod : r ^ (x - 1) * q ^ 4 = c ^ (4 * x) * r ^ (-3 * x - 1) := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcr.le]
    norm_num only [Nat.cast_ofNat]
    rw [show x * 4 = 4 * x by ring, Real.div_rpow hc.le hr.le,
      div_eq_mul_inv, ← Real.rpow_neg hr.le]
    calc
      _ = c ^ (4 * x) * (r ^ (x - 1) * r ^ (-(4 * x))) := by ring
      _ = _ := by rw [← Real.rpow_add hr]; congr 2; ring
  unfold radialRootEnergy
  calc
    _ ≤ 2 * r ^ (x - 1) * (E * q ^ 4 / (1 - (c / R) ^ 4)) :=
      mul_le_mul_of_nonneg_left havg (by positivity)
    _ = 2 * E / (1 - (c / R) ^ 4) * (r ^ (x - 1) * q ^ 4) := by ring
    _ = _ := by rw [hprod]; ring
theorem radialRootEnergy_continuousOn (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (c x R : ℝ) (hc : 0 < c) (hx : 0 < x) (hRc : c < R) :
    ContinuousOn (radialRootEnergy m H c x) (Ioi R) := by
  intro r hr
  have hr0 : 0 < r := hc.trans (hRc.trans hr)
  have hcr : 0 < c / r := div_pos hc hr0
  have hcr1 : c / r < 1 := (div_lt_one hr0).mpr (hRc.trans hr)
  have hq : 0 ≤ (c / r) ^ x := Real.rpow_nonneg hcr.le _
  have hq1 : (c / r) ^ x < 1 := Real.rpow_lt_one hcr.le hcr1 hx
  have hqc : ContinuousAt (fun t : ℝ => (c / t) ^ x) r :=
    (continuousAt_const.div continuousAt_id hr0.ne').rpow_const (Or.inl hcr.ne')
  have hs (ν : ZMod m) : ContinuousAt
      (fun t : ℝ => ‖H (((c / t) ^ x : ℝ) * ZMod.stdAddChar ν) - 1‖ ^ 2) r := by
    have hz : (((c / r) ^ x : ℝ) : ℂ) * ZMod.stdAddChar ν ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hq, AddChar.norm_apply, mul_one] using hq1
    have hzc : ContinuousAt (fun t : ℝ =>
        (((c / t) ^ x : ℝ) : ℂ) * ZMod.stdAddChar ν) r :=
      (Complex.continuous_ofReal.continuousAt.comp hqc).mul continuousAt_const
    exact (((hHa _ hz).continuousAt.comp (f := fun t : ℝ =>
      (((c / t) ^ x : ℝ) : ℂ) * ZMod.stdAddChar ν) hzc).sub
      continuousAt_const).norm.pow 2
  exact (((continuousAt_const.mul
    (continuousAt_id.rpow_const (Or.inl hr0.ne'))).mul
      ((tendsto_finsetSum _ (fun ν _ => hs ν)).div_const (m : ℝ)))).continuousWithinAt
theorem radialRootEnergy_integral_bound (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (c x R E : ℝ) (hc : 0 < c) (hx : 0 < x)
    (hmx : (m : ℝ) * x = 2) (hRc : c < R)
    (hu : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k + 2) H 0 / ((k + 2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k + 2) H 0 /
      ((k + 2).factorial : ℂ)‖ ^ 2) ≤ E) :
    IntegrableOn (radialRootEnergy m H c x) (Ioi R) ∧
      (∫ r in Ioi R, radialRootEnergy m H c x r) ≤
        2 * E * c ^ (4 * x) * R ^ (-3 * x) / (3 * x * (1 - (c / R) ^ 4)) := by
  let B : ℝ := 2 * E * c ^ (4 * x) / (1 - (c / R) ^ 4)
  have hR : 0 < R := hc.trans hRc
  have hpow : -3 * x - 1 < -1 := by linarith
  have hmajor : IntegrableOn (fun r : ℝ => B * r ^ (-3 * x - 1)) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt hpow hR).const_mul B
  have hbound (r : ℝ) (hr : r ∈ Ioi R) :
      radialRootEnergy m H c x r ≤ B * r ^ (-3 * x - 1) :=
    radialRootEnergy_bound m H hHa hH0 hH1 c x R r E hc hx hmx hRc hr.le hu hE
  have hi : IntegrableOn (radialRootEnergy m H c x) (Ioi R) := by
    apply hmajor.mono'
      ((radialRootEnergy_continuousOn m H hHa c x R hc hx hRc).aestronglyMeasurable
        measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (radialRootEnergy_nonneg m H c x r (hR.trans hr).le)] using hbound r hr
  refine ⟨hi, ?_⟩
  calc
    (∫ r in Ioi R, radialRootEnergy m H c x r) ≤
        ∫ r in Ioi R, B * r ^ (-3 * x - 1) := by
      apply integral_mono_ae hi hmajor
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hbound r hr
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hpow hR]
      rw [show -3 * x - 1 + 1 = -3 * x by ring]
      dsimp only [B]
      field_simp
end EHP
