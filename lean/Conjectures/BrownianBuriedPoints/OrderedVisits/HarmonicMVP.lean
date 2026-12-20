import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace Conjectures.BrownianBuriedPoints.OrderedVisitsHarmonicMVP

open MeasureTheory Set Topology Filter Metric
open scoped Convolution Real ENNReal

noncomputable section

/-! ### Exponential map `E`, local inverse `invE`, and lift uniqueness -/

def E (p : ℝ × ℝ) : ℂ :=
  Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

lemma continuous_E : Continuous E := by
  unfold E
  fun_prop

lemma norm_E (p : ℝ × ℝ) : ‖E p‖ = Real.exp p.1 := by
  unfold E
  rw [Complex.norm_exp]
  simp

lemma E_ne_zero (p : ℝ × ℝ) : E p ≠ 0 := by
  unfold E
  exact Complex.exp_ne_zero _

lemma E_add (p q : ℝ × ℝ) : E (p.1 + q.1, p.2 + q.2) = E p * E q := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma E_sub (p q : ℝ × ℝ) : E (p.1 - q.1, p.2 - q.2) = E p / E q := by
  unfold E
  rw [← Complex.exp_sub]
  congr 1
  push_cast
  ring

lemma E_re (p : ℝ × ℝ) : (E p).re = Real.exp p.1 * Real.cos p.2 := by
  simp [E, Complex.exp_re]

lemma E_im (p : ℝ × ℝ) : (E p).im = Real.exp p.1 * Real.sin p.2 := by
  simp [E, Complex.exp_im]

lemma E_eq_iff (p q : ℝ × ℝ) :
    E p = E q ↔ p.1 = q.1 ∧ ∃ k : ℤ, p.2 = q.2 + (k : ℝ) * (2 * Real.pi) := by
  unfold E
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    have hre := congrArg Complex.re hk
    have him := congrArg Complex.im hk
    have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [h2pi] at hre him
    simp at hre him
    exact ⟨hre, k, by linarith⟩
  · rintro ⟨h1, k, h2⟩
    refine ⟨k, ?_⟩
    apply Complex.ext
    · have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [h2pi]; simp [h1]
    · have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [h2pi]; simp [h2]

/-- Explicit local inverse of `E` around `p₀`, valid on `Metric.ball (E p₀) (Real.exp p₀.1 / 2)`. -/
def invE (p₀ : ℝ × ℝ) (z : ℂ) : ℝ × ℝ :=
  (p₀.1 + (Complex.log (z / E p₀)).re, p₀.2 + (Complex.log (z / E p₀)).im)

lemma div_E_mem_slitPlane {p₀ : ℝ × ℝ} {z : ℂ}
    (hz : dist z (E p₀) < Real.exp p₀.1 / 2) :
    z / E p₀ ∈ Complex.slitPlane := by
  have hexp_pos : 0 < Real.exp p₀.1 := Real.exp_pos p₀.1
  have hnorm : ‖z / E p₀ - 1‖ < 1 / 2 := by
    have h1 : z / E p₀ - 1 = (z - E p₀) / E p₀ := by
      field_simp [E_ne_zero p₀]
    rw [h1, norm_div, norm_E, div_lt_iff₀ hexp_pos]
    rw [dist_eq_norm] at hz
    linarith
  have hre : 0 < (z / E p₀).re := by
    have h1 : |(z / E p₀ - 1).re| ≤ ‖z / E p₀ - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re, abs_le] at h1
    linarith
  exact Or.inl hre

lemma E_invE {p₀ : ℝ × ℝ} {z : ℂ} (hz : dist z (E p₀) < Real.exp p₀.1 / 2) :
    E (invE p₀ z) = z := by
  have hslit := div_E_mem_slitPlane hz
  have hne : z / E p₀ ≠ 0 := Complex.slitPlane_ne_zero hslit
  set w : ℂ := Complex.log (z / E p₀)
  change E (p₀.1 + w.re, p₀.2 + w.im) = z
  rw [E_add p₀ (w.re, w.im)]
  have hElog : E (w.re, w.im) = z / E p₀ := by
    change Complex.exp ((w.re : ℂ) + (w.im : ℂ) * Complex.I) = z / E p₀
    rw [Complex.re_add_im w, Complex.exp_log hne]
  rw [hElog, mul_div_cancel₀ _ (E_ne_zero p₀)]

lemma invE_E {p₀ p : ℝ × ℝ} (hp : |p.2 - p₀.2| < Real.pi) :
    invE p₀ (E p) = p := by
  unfold invE
  rw [← E_sub]
  have hlog : Complex.log (E (p.1 - p₀.1, p.2 - p₀.2)) =
      ((p.1 - p₀.1 : ℝ) : ℂ) + ((p.2 - p₀.2 : ℝ) : ℂ) * Complex.I := by
    unfold E
    apply Complex.log_exp
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      linarith [(abs_lt.mp hp).1]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      linarith [(abs_lt.mp hp).2]
  rw [hlog]
  ext <;> simp

lemma invE_self (p₀ : ℝ × ℝ) : invE p₀ (E p₀) = p₀ := by
  apply invE_E
  simp [Real.pi_pos]

lemma continuousOn_invE (p₀ : ℝ × ℝ) :
    ContinuousOn (invE p₀) (Metric.ball (E p₀) (Real.exp p₀.1 / 2)) := by
  intro z hz
  have hdiv : ContinuousAt (fun w : ℂ => w / E p₀) z :=
    continuousAt_id.div_const (E p₀)
  have hlog : ContinuousAt (fun w : ℂ => Complex.log (w / E p₀)) z :=
    ContinuousAt.comp (g := Complex.log) (f := fun w : ℂ => w / E p₀)
      (continuousAt_clog (div_E_mem_slitPlane hz)) hdiv
  have h1 : ContinuousAt (fun w : ℂ => p₀.1 + (Complex.log (w / E p₀)).re) z :=
    continuousAt_const.add (Complex.continuous_re.continuousAt.comp hlog)
  have h2 : ContinuousAt (fun w : ℂ => p₀.2 + (Complex.log (w / E p₀)).im) z :=
    continuousAt_const.add (Complex.continuous_im.continuousAt.comp hlog)
  exact (h1.prodMk h2).continuousWithinAt

lemma measurable_invE (p₀ : ℝ × ℝ) : Measurable (invE p₀) := by
  unfold invE
  have hdiv : Measurable (fun w : ℂ => w / E p₀) := measurable_id.div_const _
  have hlog : Measurable (fun w : ℂ => Complex.log (w / E p₀)) :=
    Complex.measurable_log.comp hdiv
  exact (measurable_const.add (Complex.measurable_re.comp hlog)).prodMk
    (measurable_const.add (Complex.measurable_im.comp hlog))

lemma norm_E_sub_le {p₀ p : ℝ × ℝ} (hp : dist p p₀ ≤ 1 / 2) :
    ‖E p - E p₀‖ ≤ 3 * Real.exp p₀.1 * dist p p₀ := by
  have h1 : E p - E p₀ = E p₀ * (E (p.1 - p₀.1, p.2 - p₀.2) - 1) := by
    have hp_eq : E p = E p₀ * E (p.1 - p₀.1, p.2 - p₀.2) := by
      rw [← E_add]; congr 1; ext <;> simp
    rw [hp_eq]; ring
  set w : ℂ := ((p.1 - p₀.1 : ℝ) : ℂ) + ((p.2 - p₀.2 : ℝ) : ℂ) * Complex.I
  have hw_norm : ‖w‖ ≤ Real.sqrt 2 * dist p p₀ := by
    have hdx : |p.1 - p₀.1| ≤ dist p p₀ := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have hdy : |p.2 - p₀.2| ≤ dist p p₀ := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt 2 * dist p p₀) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num)]
      have hre : w.re = p.1 - p₀.1 := by simp [w]
      have him : w.im = p.2 - p₀.2 := by simp [w]
      rw [hre, him]
      have h1' : (p.1 - p₀.1) ^ 2 ≤ dist p p₀ ^ 2 := by
        nlinarith [sq_abs (p.1 - p₀.1), abs_nonneg (p.1 - p₀.1), dist_nonneg (x := p) (y := p₀)]
      have h2' : (p.2 - p₀.2) ^ 2 ≤ dist p p₀ ^ 2 := by
        nlinarith [sq_abs (p.2 - p₀.2), abs_nonneg (p.2 - p₀.2), dist_nonneg (x := p) (y := p₀)]
      nlinarith
    nlinarith [norm_nonneg w, mul_nonneg (Real.sqrt_nonneg 2) (dist_nonneg (x := p) (y := p₀))]
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hw_le1 : ‖w‖ ≤ 1 := by
    have : Real.sqrt 2 * dist p p₀ ≤ (3 / 2) * (1 / 2) :=
      mul_le_mul hsqrt2_le hp dist_nonneg (by norm_num)
    linarith
  have hexp : ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le hw_le1
  rw [h1, norm_mul, norm_E]
  change Real.exp p₀.1 * ‖Complex.exp w - 1‖ ≤ 3 * Real.exp p₀.1 * dist p p₀
  have hexp_pos : 0 < Real.exp p₀.1 := Real.exp_pos p₀.1
  have h2w : 2 * ‖w‖ ≤ 3 * dist p p₀ := by nlinarith [hw_norm, hsqrt2_le, dist_nonneg (x := p) (y := p₀)]
  nlinarith

lemma dist_invE_le {p₀ : ℝ × ℝ} {z : ℂ}
    (hz : dist z (E p₀) ≤ Real.exp p₀.1 / 2) :
    dist (invE p₀ z) p₀ ≤ (3 / 2) * dist z (E p₀) / Real.exp p₀.1 := by
  have hexp_pos : 0 < Real.exp p₀.1 := Real.exp_pos p₀.1
  set ζ : ℂ := (z - E p₀) / E p₀
  have hζ_norm : ‖ζ‖ ≤ 1 / 2 := by
    dsimp only [ζ]
    rw [norm_div, norm_E, div_le_iff₀ hexp_pos, ← dist_eq_norm]
    linarith
  have hdiv : z / E p₀ = 1 + ζ := by
    dsimp only [ζ]
    field_simp [E_ne_zero p₀]
    ring
  have hlog := Complex.norm_log_one_add_half_le_self hζ_norm
  rw [← hdiv] at hlog
  have hdist : dist (invE p₀ z) p₀ ≤ ‖Complex.log (z / E p₀)‖ := by
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · simp only [invE, Real.dist_eq, add_sub_cancel_left]
      exact Complex.abs_re_le_norm _
    · simp only [invE, Real.dist_eq, add_sub_cancel_left]
      exact Complex.abs_im_le_norm _
  calc dist (invE p₀ z) p₀
      ≤ ‖Complex.log (z / E p₀)‖ := hdist
    _ ≤ (3 / 2) * ‖ζ‖ := hlog
    _ = (3 / 2) * dist z (E p₀) / Real.exp p₀.1 := by
        dsimp only [ζ]
        rw [norm_div, norm_E, ← dist_eq_norm, mul_div_assoc]

/-- Uniqueness of continuous lifts of `E` on a connected interval `[a, b]`. -/
lemma unique_lift_E {a b : ℝ} (hab : a ≤ b) {Z₁ Z₂ : ℝ → ℝ × ℝ}
    (h1 : ContinuousOn Z₁ (Set.Icc a b)) (h2 : ContinuousOn Z₂ (Set.Icc a b))
    (h0 : Z₁ a = Z₂ a) (hE : ∀ t ∈ Set.Icc a b, E (Z₁ t) = E (Z₂ t)) :
    ∀ t ∈ Set.Icc a b, Z₁ t = Z₂ t := by
  have hdiff_cont : ContinuousOn (fun t => (Z₁ t).2 - (Z₂ t).2) (Set.Icc a b) :=
    (continuous_snd.comp_continuousOn h1).sub (continuous_snd.comp_continuousOn h2)
  have hconn : IsConnected ((fun t => (Z₁ t).2 - (Z₂ t).2) '' Set.Icc a b) :=
    (isConnected_Icc hab).image _ hdiff_cont
  have hmem0 : (0 : ℝ) ∈ (fun t => (Z₁ t).2 - (Z₂ t).2) '' Set.Icc a b :=
    ⟨a, ⟨le_rfl, hab⟩, by dsimp; rw [h0, sub_self]⟩
  have hsub : (fun t => (Z₁ t).2 - (Z₂ t).2) '' Set.Icc a b ⊆ {0} := by
    intro y hy
    by_contra hy0
    have hyne : y ≠ 0 := hy0
    rcases hy with ⟨t, ht, rfl⟩
    have hkt := (E_eq_iff (Z₁ t) (Z₂ t)).mp (hE t ht)
    have hpi : (Real.pi : ℝ) ∈ Set.Icc (min 0 ((Z₁ t).2 - (Z₂ t).2))
        (max 0 ((Z₁ t).2 - (Z₂ t).2)) ∨
        (-Real.pi : ℝ) ∈ Set.Icc (min 0 ((Z₁ t).2 - (Z₂ t).2))
        (max 0 ((Z₁ t).2 - (Z₂ t).2)) := by
      rcases hkt.2 with ⟨k, hk⟩
      have hsub_eq : (Z₁ t).2 - (Z₂ t).2 = (k : ℝ) * (2 * Real.pi) := by linarith
      have hk0 : k ≠ 0 := by
        intro hk0; apply hyne; dsimp; rw [hsub_eq, hk0]; simp
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      rcases lt_or_gt_of_ne hk0 with hkn | hkp
      · right
        have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkn
        have hle : (Z₁ t).2 - (Z₂ t).2 ≤ -2 * Real.pi := by nlinarith
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · left
        have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkp
        have hge : 2 * Real.pi ≤ (Z₁ t).2 - (Z₂ t).2 := by nlinarith
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        exact ⟨by linarith, by linarith⟩
    have hit_bad : ∀ c : ℝ, c ∈ (fun t => (Z₁ t).2 - (Z₂ t).2) '' Set.Icc a b →
        ∃ k : ℤ, c = (k : ℝ) * (2 * Real.pi) := by
      rintro c ⟨s, hs, rfl⟩
      rcases ((E_eq_iff (Z₁ s) (Z₂ s)).mp (hE s hs)).2 with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    have hIcc : Set.Icc (min 0 ((Z₁ t).2 - (Z₂ t).2)) (max 0 ((Z₁ t).2 - (Z₂ t).2)) ⊆
        (fun t => (Z₁ t).2 - (Z₂ t).2) '' Set.Icc a b := by
      rcases le_total 0 ((Z₁ t).2 - (Z₂ t).2) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        exact hconn.isPreconnected.Icc_subset hmem0 ⟨t, ht, rfl⟩
      · rw [min_eq_right hle, max_eq_left hle]
        exact hconn.isPreconnected.Icc_subset ⟨t, ht, rfl⟩ hmem0
    rcases hpi with hpi | hpi
    · obtain ⟨k, hk⟩ := hit_bad Real.pi (hIcc hpi)
      have h2k : (2 : ℝ) * (k : ℝ) = 1 := by
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        have : Real.pi * ((2 : ℝ) * (k : ℝ) - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hpi0
        · linarith
      have h2ki : (2 : ℤ) * k = 1 := by exact_mod_cast h2k
      omega
    · obtain ⟨k, hk⟩ := hit_bad (-Real.pi) (hIcc hpi)
      have h2k : (2 : ℝ) * (k : ℝ) = -1 := by
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        have : Real.pi * ((2 : ℝ) * (k : ℝ) + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hpi0
        · linarith
      have h2ki : (2 : ℤ) * k = -1 := by exact_mod_cast h2k
      omega
  intro t ht
  have h1t := ((E_eq_iff (Z₁ t) (Z₂ t)).mp (hE t ht)).1
  have h2t : (Z₁ t).2 - (Z₂ t).2 = 0 := hsub ⟨t, ht, rfl⟩
  exact Prod.ext h1t (sub_eq_zero.mp h2t)

/-! ### Circular Mean Value Property implies `C^∞` and `Δv = 0` -/

private def bump1D : ContDiffBump (0 : ℝ) :=
  { rIn := 1 / 4
    rOut := 1
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }

/-- A 2D radial `C^∞` mollifier on `ℝ × ℝ` supported in `closedBall 0 ε` with integral `1`. -/
private def radialBumpRaw (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  bump1D ((p.1 ^ 2 + p.2 ^ 2) / ε ^ 2)

private lemma contDiff_radialBumpRaw (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radialBumpRaw ε) := by
  unfold radialBumpRaw
  have hb : ContDiff ℝ (⊤ : ℕ∞) bump1D := bump1D.contDiff
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) / ε ^ 2) := by
    exact ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const _
  exact hb.comp harg

private lemma radialBumpRaw_nonneg (ε : ℝ) (p : ℝ × ℝ) : 0 ≤ radialBumpRaw ε p :=
  bump1D.nonneg

private lemma radialBumpRaw_eq_zero_of_ge {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ}
    (hp : ε ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) : radialBumpRaw ε p = 0 := by
  unfold radialBumpRaw
  apply bump1D.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (one_le_div (sq_pos_of_pos hε)).mpr hp

private lemma radialBumpRaw_eq_one_of_le {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 ≤ ε ^ 2 / 4) : radialBumpRaw ε p = 1 := by
  unfold radialBumpRaw
  apply bump1D.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  change (p.1 ^ 2 + p.2 ^ 2) / ε ^ 2 ≤ 1 / 4
  rw [div_le_iff₀ (sq_pos_of_pos hε)]
  linarith

private lemma hasCompactSupport_radialBumpRaw {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (radialBumpRaw ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) ε) ?_
  intro p hp
  rw [Function.mem_support] at hp
  rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq,
    sub_zero, sub_zero]
  by_contra hgt
  push Not at hgt
  have hsq : ε ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
    rcases lt_max_iff.mp hgt with h1 | h2
    · have : ε ^ 2 ≤ p.1 ^ 2 := by nlinarith [sq_abs p.1, abs_nonneg p.1]
      nlinarith [sq_nonneg p.2]
    · have : ε ^ 2 ≤ p.2 ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2]
      nlinarith [sq_nonneg p.1]
  exact hp (radialBumpRaw_eq_zero_of_ge hε hsq)

private lemma integral_radialBumpRaw_pos {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ p : ℝ × ℝ, radialBumpRaw ε p := by
  have hint : Integrable (radialBumpRaw ε) volume :=
    (contDiff_radialBumpRaw ε).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialBumpRaw hε)
  rw [integral_pos_iff_support_of_nonneg (radialBumpRaw_nonneg ε) hint]
  have hsub : Metric.ball (0 : ℝ × ℝ) (ε / 4) ⊆ Function.support (radialBumpRaw ε) := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq,
      sub_zero, sub_zero, max_lt_iff] at hp
    have hsq : p.1 ^ 2 + p.2 ^ 2 ≤ ε ^ 2 / 4 := by
      have h1 : p.1 ^ 2 ≤ (ε / 4) ^ 2 := by nlinarith [sq_abs p.1, abs_nonneg p.1, hp.1]
      have h2 : p.2 ^ 2 ≤ (ε / 4) ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2, hp.2]
      nlinarith
    rw [Function.mem_support, radialBumpRaw_eq_one_of_le hε hsq]
    norm_num
  exact lt_of_lt_of_le (measure_ball_pos volume (0 : ℝ × ℝ) (by positivity)) (measure_mono hsub)

private def radialMollifier (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  radialBumpRaw ε p / ∫ q : ℝ × ℝ, radialBumpRaw ε q

private lemma integral_radialMollifier {ε : ℝ} (hε : 0 < ε) :
    ∫ p : ℝ × ℝ, radialMollifier ε p = 1 := by
  unfold radialMollifier
  rw [integral_div, div_self (integral_radialBumpRaw_pos hε).ne']

private lemma contDiff_radialMollifier (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radialMollifier ε) :=
  (contDiff_radialBumpRaw ε).div_const _

private lemma hasCompactSupport_radialMollifier {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (radialMollifier ε) := by
  refine (hasCompactSupport_radialBumpRaw hε).mono ?_
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  simp [radialMollifier, h0]

private lemma radialMollifier_neg (ε : ℝ) (p : ℝ × ℝ) :
    radialMollifier ε (-p) = radialMollifier ε p := by
  simp [radialMollifier, radialBumpRaw]

private lemma radialMollifier_polar (ε r θ : ℝ) :
    radialMollifier ε (r * Real.cos θ, r * Real.sin θ) =
      bump1D (r ^ 2 / ε ^ 2) / ∫ q : ℝ × ℝ, radialBumpRaw ε q := by
  unfold radialMollifier radialBumpRaw
  have h1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    have := Real.cos_sq_add_sin_sq θ
    nlinarith
  rw [h1]

private lemma integrableOn_polarCoord_of_integrable {f : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • f (polarCoord.symm p)) polarCoord.target volume := by
  refine ⟨?_, ?_⟩
  · have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => f (polarCoord.symm p))
        (volume.restrict polarCoord.target) := by
      have hqmp : QuasiMeasurePreserving polarCoord.symm (volume.restrict polarCoord.target) volume := by
        refine ⟨continuous_polarCoord_symm.measurable.aemeasurable,
          Measure.AbsolutelyContinuous.mk fun s hs hvol0 => ?_⟩
        rw [Measure.map_apply continuous_polarCoord_symm.measurable hs]
        have hlin : ∫⁻ p in polarCoord.target,
            Set.indicator s (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) * ENNReal.ofReal p.1 = 0 := by
          have hcomp := lintegral_comp_polarCoord_symm (Set.indicator s (1 : ℝ × ℝ → ℝ≥0∞))
          have heq : (∫⁻ p in polarCoord.target,
              ENNReal.ofReal p.1 * Set.indicator s (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p)) =
              ∫⁻ q, Set.indicator s (1 : ℝ × ℝ → ℝ≥0∞) q := by simpa [smul_eq_mul] using hcomp
          rw [lintegral_indicator_one hs, hvol0] at heq
          simpa [mul_comm] using heq
        have hae := (setLIntegral_eq_zero_iff' (polarCoord.open_target.measurableSet)
          ((((measurable_const.indicator hs).comp continuous_polarCoord_symm.measurable).mul
            (ENNReal.measurable_ofReal.comp measurable_fst)).aemeasurable)).mp hlin
        have hsub : polarCoord.target ∩ polarCoord.symm ⁻¹' s ⊆
            {p | ¬ (p ∈ polarCoord.target →
              Set.indicator s (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) * ENNReal.ofReal p.1 = 0)} := by
          intro p ⟨hp_t, hp_s⟩ h0
          have h1 := h0 hp_t
          rw [Set.indicator_of_mem (show polarCoord.symm p ∈ s from hp_s)] at h1
          simp only [Pi.one_apply, one_mul, ENNReal.ofReal_eq_zero] at h1
          have hp_pos : 0 < p.1 := hp_t.1
          linarith
        rw [Measure.restrict_apply (hs.preimage continuous_polarCoord_symm.measurable), Set.inter_comm]
        exact measure_mono_null hsub (ae_iff.mp hae)
      exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    exact (continuous_fst.aestronglyMeasurable).smul hm
  · unfold HasFiniteIntegral
    have hnorm : ∀ p ∈ polarCoord.target,
        ‖p.1 • f (polarCoord.symm p)‖ₑ = ENNReal.ofReal p.1 * ‖f (polarCoord.symm p)‖ₑ := by
      intro p hp
      rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hp.1]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hnorm]
    have hcomp := lintegral_comp_polarCoord_symm (fun q => ‖f q‖ₑ)
    simpa [smul_eq_mul] using hcomp.trans_lt hf.hasFiniteIntegral

/-- Key theorem: any continuous function on a ball in `ℝ × ℝ` satisfying the circular
mean value property is `C^∞` (in particular `C^2`) and harmonic (`v_xx + v_yy = 0`). -/
lemma contDiff_harmonic_of_circular_mvp {z₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    {v : ℝ × ℝ → ℝ} (hcont : ContinuousOn v (Metric.ball z₀ R))
    (hmvp : ∀ z ∈ Metric.ball z₀ R, ∀ r : ℝ, 0 < r → r < R - dist z z₀ →
      v z = (2 * Real.pi)⁻¹ *
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, v (z.1 + r * Real.cos θ, z.2 + r * Real.sin θ)) :
    ContDiffAt ℝ 2 v z₀ ∧
    deriv (fun x => deriv (fun x' => v (x', z₀.2)) x) z₀.1 +
      deriv (fun y => deriv (fun y' => v (z₀.1, y')) y) z₀.2 = 0 := by
  set ε : ℝ := R / 4
  have hε : 0 < ε := by positivity
  set B₃ : Set (ℝ × ℝ) := Metric.closedBall z₀ (3 * R / 4)
  have hB₃_sub : B₃ ⊆ Metric.ball z₀ R :=
    Metric.closedBall_subset_ball (by linarith)
  set v₀ : ℝ × ℝ → ℝ := Set.indicator B₃ v
  have hv₀_int : Integrable v₀ volume := by
    have hcont_B3 : ContinuousOn v B₃ := hcont.mono hB₃_sub
    exact (hcont_B3.integrableOn_compact (isCompact_closedBall z₀ (3 * R / 4))).integrable_indicator
      measurableSet_closedBall
  have hv₀_loc : LocallyIntegrable v₀ volume := hv₀_int.locallyIntegrable
  let L := ContinuousLinearMap.mul ℝ ℝ
  let w : ℝ × ℝ → ℝ := convolution v₀ (radialMollifier ε) L volume
  have hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w :=
    (hasCompactSupport_radialMollifier hε).contDiff_convolution_right L hv₀_loc
      (contDiff_radialMollifier ε)
  have hw_eq : ∀ z ∈ Metric.ball z₀ (R / 4), w z = v z := by
    intro z hz
    have hz_ball : z ∈ Metric.ball z₀ R := Metric.ball_subset_ball (by linarith) hz
    have hconv : w z = ∫ y : ℝ × ℝ, v₀ (z + y) * radialMollifier ε y := by
      dsimp only [w]
      rw [convolution_def]
      change ∫ t : ℝ × ℝ, v₀ t * radialMollifier ε (z - t) = _
      have h1 := integral_sub_left_eq_self (fun t : ℝ × ℝ => v₀ t * radialMollifier ε (z - t))
        volume z
      have h2 : (fun t : ℝ × ℝ => v₀ (z - t) * radialMollifier ε (z - (z - t))) =
          (fun t : ℝ × ℝ => v₀ (z - t) * radialMollifier ε t) := by
        ext t; simp
      rw [← h1, h2]
      have h3 := integral_neg_eq_self (fun t : ℝ × ℝ => v₀ (z - t) * radialMollifier ε t) volume
      rw [← h3]
      congr 1; ext t
      rw [sub_neg_eq_add, radialMollifier_neg]
    rw [hconv]
    rw [← integral_comp_polarCoord_symm]
    have hprod_meas : (volume : Measure (ℝ × ℝ)).restrict polarCoord.target =
        (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
      rw [polarCoord_target, Measure.volume_eq_prod, Measure.prod_restrict]
    have hint_f : Integrable (fun p : ℝ × ℝ => v₀ (z + p) * radialMollifier ε p) volume := by
      have hcomp : IsCompact (norm '' (v '' B₃)) :=
        ((isCompact_closedBall z₀ (3 * R / 4)).image_of_continuousOn
          (hcont.mono hB₃_sub)).image continuous_norm
      have hbd : ∀ p : ℝ × ℝ, ‖v₀ (z + p) * radialMollifier ε p‖ ≤
          (sSup (norm '' (v '' B₃)) + 1) * ‖radialMollifier ε p‖ := by
        intro p
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        by_cases hmem : z + p ∈ B₃
        · dsimp only [v₀]
          rw [Set.indicator_of_mem hmem]
          have hle : ‖v (z + p)‖ ≤ sSup (norm '' (v '' B₃)) :=
            le_csSup hcomp.bddAbove ⟨v (z + p), ⟨z + p, hmem, rfl⟩, rfl⟩
          linarith
        · dsimp only [v₀]
          rw [Set.indicator_of_notMem hmem, norm_zero]
          have hnn : 0 ≤ sSup (norm '' (v '' B₃)) := by
            apply Real.sSup_nonneg
            rintro _ ⟨_, _, rfl⟩
            exact norm_nonneg _
          linarith
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => v₀ (z + p) * radialMollifier ε p) volume := by
        have hv₀_m : AEStronglyMeasurable (fun p : ℝ × ℝ => v₀ (z + p)) volume :=
          hv₀_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_add_left volume z).quasiMeasurePreserving
        exact hv₀_m.mul (contDiff_radialMollifier ε).continuous.aestronglyMeasurable
      exact (((contDiff_radialMollifier ε).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radialMollifier hε)).norm.const_mul _).mono' hm
        (Filter.Eventually.of_forall hbd)
    have hint_pol : Integrable (fun p : ℝ × ℝ => p.1 • (v₀ (z + polarCoord.symm p) *
        radialMollifier ε (polarCoord.symm p)))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rw [← hprod_meas]
      exact integrableOn_polarCoord_of_integrable hint_f
    rw [hprod_meas]
    rw [integral_prod _ hint_pol]
    have hinner : ∀ r : ℝ, r ∈ Set.Ioi (0 : ℝ) →
        (∫ θ in Set.Ioo (-Real.pi) Real.pi,
          r • (v₀ (z + (r * Real.cos θ, r * Real.sin θ)) *
            radialMollifier ε (r * Real.cos θ, r * Real.sin θ))) =
        v z * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          r • radialMollifier ε (r * Real.cos θ, r * Real.sin θ) := by
      intro r hr
      rw [Set.mem_Ioi] at hr
      by_cases hrε : r < ε
      · have hmem_B3 : ∀ θ : ℝ, z + (r * Real.cos θ, r * Real.sin θ) ∈ B₃ := by
          intro θ
          rw [Metric.mem_closedBall]
          have hstep : dist (z + (r * Real.cos θ, r * Real.sin θ)) z ≤ r := by
            rw [Prod.dist_eq]
            simp only [Prod.fst_add, Prod.snd_add, Real.dist_eq, add_sub_cancel_left]
            refine max_le ?_ ?_
            · rw [abs_mul, abs_of_pos hr]
              calc r * |Real.cos θ| ≤ r * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) hr.le
                _ = r := mul_one r
            · rw [abs_mul, abs_of_pos hr]
              calc r * |Real.sin θ| ≤ r * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hr.le
                _ = r := mul_one r
          have hdz : dist z z₀ < R / 4 := Metric.mem_ball.mp hz
          calc dist (z + (r * Real.cos θ, r * Real.sin θ)) z₀
              ≤ dist (z + (r * Real.cos θ, r * Real.sin θ)) z + dist z z₀ := dist_triangle _ _ _
            _ ≤ r + R / 4 := by linarith
            _ ≤ 3 * R / 4 := by linarith [show ε = R / 4 from rfl]
        set c_r : ℝ := bump1D (r ^ 2 / ε ^ 2) / ∫ q : ℝ × ℝ, radialBumpRaw ε q
        have hcongr1 : ∀ θ : ℝ,
            r • (v₀ (z + (r * Real.cos θ, r * Real.sin θ)) *
              radialMollifier ε (r * Real.cos θ, r * Real.sin θ)) =
            (r * c_r) * v (z.1 + r * Real.cos θ, z.2 + r * Real.sin θ) := by
          intro θ
          dsimp only [v₀]
          rw [Set.indicator_of_mem (hmem_B3 θ), radialMollifier_polar ε r θ, smul_eq_mul]
          change r * (v (z.1 + r * Real.cos θ, z.2 + r * Real.sin θ) * c_r) = _
          ring
        have hcongr2 : ∀ θ : ℝ,
            r • radialMollifier ε (r * Real.cos θ, r * Real.sin θ) = r * c_r := by
          intro θ; rw [radialMollifier_polar ε r θ, smul_eq_mul]
        simp_rw [hcongr1, hcongr2]
        rw [integral_const_mul, setIntegral_const, smul_eq_mul]
        have hvol_Ioo : (volume.real (Set.Ioo (-Real.pi) Real.pi)) = 2 * Real.pi := by
          rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
          ring
        rw [hvol_Ioo]
        have hr_lt : r < R - dist z z₀ := by
          have : dist z z₀ < R / 4 := Metric.mem_ball.mp hz
          linarith [show ε = R / 4 from rfl]
        have hmvp_z := hmvp z hz_ball r hr hr_lt
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hint_eq : (∫ θ in Set.Ioo (-Real.pi) Real.pi,
            v (z.1 + r * Real.cos θ, z.2 + r * Real.sin θ)) = 2 * Real.pi * v z := by
          rw [hmvp_z]
          field_simp [h2pi]
        rw [hint_eq]
        ring
      · push Not at hrε
        have hzero : ∀ θ : ℝ, radialMollifier ε (r * Real.cos θ, r * Real.sin θ) = 0 := by
          intro θ
          unfold radialMollifier
          have hsq : ε ^ 2 ≤ (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
            have := Real.cos_sq_add_sin_sq θ
            have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by nlinarith
            rw [this]
            nlinarith
          rw [radialBumpRaw_eq_zero_of_ge hε hsq, zero_div]
        simp_rw [hzero, mul_zero, smul_zero, integral_zero, mul_zero]
    simp only [polarCoord_symm_apply]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
    have hint_mol : Integrable (fun p : ℝ × ℝ => p.1 • radialMollifier ε (polarCoord.symm p))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rw [← hprod_meas]
      exact integrableOn_polarCoord_of_integrable
        ((contDiff_radialMollifier ε).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_radialMollifier hε))
    have hmol_eq : (∫ r in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        r • radialMollifier ε (r * Real.cos θ, r * Real.sin θ)) = 1 := by
      have h1 := integral_prod (fun p : ℝ × ℝ => p.1 • radialMollifier ε (polarCoord.symm p)) hint_mol
      have h2 : (∫ p : ℝ × ℝ in polarCoord.target, p.1 • radialMollifier ε (polarCoord.symm p)) = 1 := by
        rw [integral_comp_polarCoord_symm, integral_radialMollifier hε]
      rw [← hprod_meas] at h1
      rw [h2] at h1
      simpa [polarCoord_symm_apply] using h1.symm
    rw [hmol_eq, mul_one]
  have hw_ev : w =ᶠ[𝓝 z₀] v := by
    filter_upwards [Metric.ball_mem_nhds z₀ (by positivity : 0 < R / 4)] with z hz
    exact hw_eq z hz
  have hv_smooth_at : ContDiffAt ℝ (⊤ : ℕ∞) v z₀ :=
    (hw_smooth.contDiffAt (x := z₀)).congr_of_eventuallyEq hw_ev.symm
  have hv_c2 : ContDiffAt ℝ 2 v z₀ :=
    hv_smooth_at.of_le (by simp)
  refine ⟨hv_c2, ?_⟩
  have hF_const : ∀ r ∈ Set.Ioo (-ε) ε,
      (∫ θ in (-Real.pi)..Real.pi, w (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ)) =
      2 * Real.pi * v z₀ := by
    intro r hr
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rcases lt_trichotomy r 0 with hrn | rfl | hrp
    · have hpos : 0 < -r := neg_pos.mpr hrn
      have hlt : -r < R - dist z₀ z₀ := by simp; linarith [hr.1, show ε = R / 4 from rfl]
      have hw_on : ∀ θ : ℝ, w (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ) =
          v (z₀.1 + (-r) * Real.cos (θ + Real.pi), z₀.2 + (-r) * Real.sin (θ + Real.pi)) := by
        intro θ
        have hpt : (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ) =
            (z₀.1 + (-r) * Real.cos (θ + Real.pi), z₀.2 + (-r) * Real.sin (θ + Real.pi)) := by
          rw [Real.cos_add_pi, Real.sin_add_pi]; ext <;> ring
        rw [hpt]
        apply hw_eq
        rw [Metric.mem_ball, Prod.dist_eq]
        simp only [Real.dist_eq, add_sub_cancel_left]
        refine max_lt ?_ ?_
        · rw [abs_mul, abs_of_pos hpos]
          calc (-r) * |Real.cos (θ + Real.pi)| ≤ (-r) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hpos.le
            _ = -r := mul_one _
            _ < R / 4 := by linarith [hr.1, show ε = R / 4 from rfl]
        · rw [abs_mul, abs_of_pos hpos]
          calc (-r) * |Real.sin (θ + Real.pi)| ≤ (-r) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hpos.le
            _ = -r := mul_one _
            _ < R / 4 := by linarith [hr.1, show ε = R / 4 from rfl]
      simp_rw [hw_on]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      let g : ℝ → ℝ := fun θ => v (z₀.1 + (-r) * Real.cos θ, z₀.2 + (-r) * Real.sin θ)
      have hg_per : Function.Periodic g (2 * Real.pi) := fun θ => by
        simp only [g, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hshift : (∫ θ in (-Real.pi)..Real.pi, g (θ + Real.pi)) =
          ∫ θ in (-Real.pi)..Real.pi, g θ := by
        rw [intervalIntegral.integral_comp_add_right]
        have hlen2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
        calc (∫ x in (-Real.pi + Real.pi)..(Real.pi + Real.pi), g x)
            = ∫ x in (0 : ℝ)..(0 + 2 * Real.pi), g x := by congr 1 <;> ring
          _ = ∫ x in (-Real.pi)..(-Real.pi + 2 * Real.pi), g x :=
              hg_per.intervalIntegral_add_eq 0 (-Real.pi)
          _ = ∫ x in (-Real.pi)..Real.pi, g x := by rw [hlen2]
      change (∫ θ in (-Real.pi)..Real.pi, g (θ + Real.pi)) = _
      rw [hshift, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hmvp0 := hmvp z₀ (Metric.mem_ball_self hR) (-r) hpos hlt
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      dsimp only [g]
      rw [hmvp0]; field_simp [h2pi]
    · simp only [zero_mul, add_zero, hw_eq z₀ (Metric.mem_ball_self (by positivity))]
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    · have hlt : r < R - dist z₀ z₀ := by simp; linarith [hr.2, show ε = R / 4 from rfl]
      have hw_on : ∀ θ : ℝ, w (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ) =
          v (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ) := fun θ => by
        apply hw_eq
        rw [Metric.mem_ball, Prod.dist_eq]
        simp only [Real.dist_eq, add_sub_cancel_left]
        refine max_lt ?_ ?_
        · rw [abs_mul, abs_of_pos hrp]
          calc r * |Real.cos θ| ≤ r * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hrp.le
            _ = r := mul_one _
            _ < R / 4 := by linarith [hr.2, show ε = R / 4 from rfl]
        · rw [abs_mul, abs_of_pos hrp]
          calc r * |Real.sin θ| ≤ r * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hrp.le
            _ = r := mul_one _
            _ < R / 4 := by linarith [hr.2, show ε = R / 4 from rfl]
      simp_rw [hw_on]
      have hmvp0 := hmvp z₀ (Metric.mem_ball_self hR) r hrp hlt
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      rw [hmvp0]; field_simp [h2pi]
  let wx : ℝ × ℝ → ℝ := fun p => deriv (fun x => w (x, p.2)) p.1
  let wy : ℝ × ℝ → ℝ := fun p => deriv (fun y => w (p.1, y)) p.2
  let wxx : ℝ × ℝ → ℝ := fun p => deriv (fun x => wx (x, p.2)) p.1
  let wxy : ℝ × ℝ → ℝ := fun p => deriv (fun y => wx (p.1, y)) p.2
  let wyx : ℝ × ℝ → ℝ := fun p => deriv (fun x => wy (x, p.2)) p.1
  let wyy : ℝ × ℝ → ℝ := fun p => deriv (fun y => wy (p.1, y)) p.2
  have hwx_eq : ∀ p : ℝ × ℝ, wx p = fderiv ℝ w p (1, 0) := fun p => by
    have hf : HasFDerivAt w (fderiv ℝ w p) p := (hw_smooth.differentiable (by simp) p).hasFDerivAt
    have hg : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hf.comp_hasDerivAt p.1 hg).deriv
  have hwy_eq : ∀ p : ℝ × ℝ, wy p = fderiv ℝ w p (0, 1) := fun p => by
    have hf : HasFDerivAt w (fderiv ℝ w p) p := (hw_smooth.differentiable (by simp) p).hasFDerivAt
    have hg : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hf.comp_hasDerivAt p.2 hg).deriv
  have hwx_smooth : ContDiff ℝ (⊤ : ℕ∞) wx := by
    have hfun : wx = fun p => fderiv ℝ w p (1, 0) := funext hwx_eq
    rw [hfun]
    exact (hw_smooth.fderiv_right (by simp)).clm_apply contDiff_const
  have hwy_smooth : ContDiff ℝ (⊤ : ℕ∞) wy := by
    have hfun : wy = fun p => fderiv ℝ w p (0, 1) := funext hwy_eq
    rw [hfun]
    exact (hw_smooth.fderiv_right (by simp)).clm_apply contDiff_const
  have hwxx_eq : ∀ p : ℝ × ℝ, wxx p = fderiv ℝ wx p (1, 0) := fun p => by
    have hf : HasFDerivAt wx (fderiv ℝ wx p) p := (hwx_smooth.differentiable (by simp) p).hasFDerivAt
    have hg : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hf.comp_hasDerivAt p.1 hg).deriv
  have hwxy_eq : ∀ p : ℝ × ℝ, wxy p = fderiv ℝ wx p (0, 1) := fun p => by
    have hf : HasFDerivAt wx (fderiv ℝ wx p) p := (hwx_smooth.differentiable (by simp) p).hasFDerivAt
    have hg : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hf.comp_hasDerivAt p.2 hg).deriv
  have hwyx_eq : ∀ p : ℝ × ℝ, wyx p = fderiv ℝ wy p (1, 0) := fun p => by
    have hf : HasFDerivAt wy (fderiv ℝ wy p) p := (hwy_smooth.differentiable (by simp) p).hasFDerivAt
    have hg : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hf.comp_hasDerivAt p.1 hg).deriv
  have hwyy_eq : ∀ p : ℝ × ℝ, wyy p = fderiv ℝ wy p (0, 1) := fun p => by
    have hf : HasFDerivAt wy (fderiv ℝ wy p) p := (hwy_smooth.differentiable (by simp) p).hasFDerivAt
    have hg : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hf.comp_hasDerivAt p.2 hg).deriv
  have h_dir : ∀ (g : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → ∀ (r θ : ℝ),
      HasDerivAt (fun s : ℝ => g (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ))
        (fderiv ℝ g (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ) (1, 0) * Real.cos θ +
         fderiv ℝ g (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ) (0, 1) * Real.sin θ) r := by
    intro g hg r θ
    have hf : HasFDerivAt g (fderiv ℝ g (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ))
        (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ) :=
      (hg.differentiable (by simp) _).hasFDerivAt
    have hγ : HasDerivAt (fun s : ℝ => (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ))
        (Real.cos θ, Real.sin θ) r := by
      have h1 : HasDerivAt (fun s : ℝ => z₀.1 + s * Real.cos θ) (Real.cos θ) r := by
        simpa using (hasDerivAt_id r).mul_const (Real.cos θ) |>.const_add z₀.1
      have h2 : HasDerivAt (fun s : ℝ => z₀.2 + s * Real.sin θ) (Real.sin θ) r := by
        simpa using (hasDerivAt_id r).mul_const (Real.sin θ) |>.const_add z₀.2
      exact h1.prodMk h2
    have hcomp := hf.comp_hasDerivAt r hγ
    have hlin : (fderiv ℝ g (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ))
        (Real.cos θ, Real.sin θ) =
        fderiv ℝ g (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ) (1, 0) * Real.cos θ +
        fderiv ℝ g (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ) (0, 1) * Real.sin θ := by
      have hv_split : (Real.cos θ, Real.sin θ) =
          Real.cos θ • ((1 : ℝ), (0 : ℝ)) + Real.sin θ • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hv_split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rwa [hlin] at hcomp
  let F : ℝ → ℝ := fun r =>
    ∫ θ in (-Real.pi)..Real.pi, w (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ)
  let F' : ℝ → ℝ := fun r =>
    ∫ θ in (-Real.pi)..Real.pi,
      (wx (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ) * Real.cos θ +
       wy (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ) * Real.sin θ)
  have hF_deriv : ∀ r ∈ Set.Ioo (-ε) ε, HasDerivAt F (F' r) r := by
    intro r hr
    set K : Set (ℝ × ℝ) := Metric.closedBall z₀ (2 * ε)
    have hK : IsCompact K := isCompact_closedBall _ _
    obtain ⟨Cx, hCx⟩ := hK.exists_bound_of_continuousOn hwx_smooth.continuous.continuousOn
    obtain ⟨Cy, hCy⟩ := hK.exists_bound_of_continuousOn hwy_smooth.continuous.continuousOn
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s θ => w (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ))
      (F' := fun s θ =>
        wx (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.cos θ +
        wy (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.sin θ)
      (a := -Real.pi) (b := Real.pi) (x₀ := r) (s := Set.Ioo (-ε) ε)
      (bound := fun _ => max Cx 0 + max Cy 0)
      (Ioo_mem_nhds hr.1 hr.2)
      (Filter.Eventually.of_forall fun s =>
        ((hw_smooth.continuous.comp (by fun_prop : Continuous fun θ =>
          (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ)))).aestronglyMeasurable)
      ((hw_smooth.continuous.comp (by fun_prop : Continuous fun θ =>
        (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ))).intervalIntegrable _ _)
      (((hwx_smooth.continuous.comp (by fun_prop : Continuous fun θ =>
        (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ))).mul Real.continuous_cos).add
        ((hwy_smooth.continuous.comp (by fun_prop : Continuous fun θ =>
          (z₀.1 + r * Real.cos θ, z₀.2 + r * Real.sin θ))).mul Real.continuous_sin)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ _ s hs => by
        have hmemK : (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) ∈ K := by
          rw [Metric.mem_closedBall, Prod.dist_eq]
          simp only [Real.dist_eq, add_sub_cancel_left]
          refine max_le ?_ ?_
          · rw [abs_mul]
            calc |s| * |Real.cos θ| ≤ ε * 1 :=
                  mul_le_mul (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
                    (Real.abs_cos_le_one θ) (abs_nonneg _) hε.le
              _ ≤ 2 * ε := by linarith
          · rw [abs_mul]
            calc |s| * |Real.sin θ| ≤ ε * 1 :=
                  mul_le_mul (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
                    (Real.abs_sin_le_one θ) (abs_nonneg _) hε.le
              _ ≤ 2 * ε := by linarith
        calc ‖wx (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.cos θ +
              wy (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.sin θ‖
            ≤ ‖wx (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.cos θ‖ +
              ‖wy (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.sin θ‖ := norm_add_le _ _
          _ ≤ max Cx 0 * 1 + max Cy 0 * 1 := by
              rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.cos θ), Real.norm_eq_abs (Real.sin θ)]
              refine add_le_add ?_ ?_
              · exact mul_le_mul ((hCx _ hmemK).trans (le_max_left _ _)) (Real.abs_cos_le_one θ)
                  (abs_nonneg _) (le_max_right _ _)
              · exact mul_le_mul ((hCy _ hmemK).trans (le_max_left _ _)) (Real.abs_sin_le_one θ)
                  (abs_nonneg _) (le_max_right _ _)
          _ = max Cx 0 + max Cy 0 := by ring)
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun θ _ s _ => by
        simpa [hwx_eq, hwy_eq] using h_dir w hw_smooth s θ)
    exact h.2
  have hF'_zero : ∀ r ∈ Set.Ioo (-ε) ε, F' r = 0 := by
    intro r hr
    have hconst : HasDerivAt F 0 r := by
      have heq : F =ᶠ[𝓝 r] fun _ => 2 * Real.pi * v z₀ := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
        exact hF_const s hs
      exact (hasDerivAt_const r (2 * Real.pi * v z₀)).congr_of_eventuallyEq heq
    exact (hF_deriv r hr).unique hconst
  let F''0 : ℝ := ∫ θ in (-Real.pi)..Real.pi,
    ((wxx z₀ * Real.cos θ + wxy z₀ * Real.sin θ) * Real.cos θ +
     (wyx z₀ * Real.cos θ + wyy z₀ * Real.sin θ) * Real.sin θ)
  have hF'_deriv0 : HasDerivAt F' F''0 0 := by
    set K : Set (ℝ × ℝ) := Metric.closedBall z₀ (2 * ε)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hwxx_c : Continuous wxx := by
      have : wxx = fun p => fderiv ℝ wx p (1, 0) := funext hwxx_eq
      rw [this]
      exact ((hwx_smooth.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
    have hwxy_c : Continuous wxy := by
      have : wxy = fun p => fderiv ℝ wx p (0, 1) := funext hwxy_eq
      rw [this]
      exact ((hwx_smooth.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
    have hwyx_c : Continuous wyx := by
      have : wyx = fun p => fderiv ℝ wy p (1, 0) := funext hwyx_eq
      rw [this]
      exact ((hwy_smooth.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
    have hwyy_c : Continuous wyy := by
      have : wyy = fun p => fderiv ℝ wy p (0, 1) := funext hwyy_eq
      rw [this]
      exact ((hwy_smooth.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
    obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hwxx_c.continuousOn
    obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hwxy_c.continuousOn
    obtain ⟨C3, hC3⟩ := hK.exists_bound_of_continuousOn hwyx_c.continuousOn
    obtain ⟨C4, hC4⟩ := hK.exists_bound_of_continuousOn hwyy_c.continuousOn
    set B : ℝ := max C1 0 + max C2 0 + max C3 0 + max C4 0
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s θ =>
        wx (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.cos θ +
        wy (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.sin θ)
      (F' := fun s θ =>
        (wxx (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.cos θ +
         wxy (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.sin θ) * Real.cos θ +
        (wyx (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.cos θ +
         wyy (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.sin θ) * Real.sin θ)
      (a := -Real.pi) (b := Real.pi) (x₀ := 0) (s := Set.Ioo (-ε) ε)
      (bound := fun _ => B)
      (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
      (Filter.Eventually.of_forall fun s =>
        (((hwx_smooth.continuous.comp (by fun_prop : Continuous fun θ =>
          (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ))).mul Real.continuous_cos).add
         ((hwy_smooth.continuous.comp (by fun_prop : Continuous fun θ =>
          (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ))).mul Real.continuous_sin)).aestronglyMeasurable)
      ((((hwx_smooth.continuous.comp (by fun_prop : Continuous fun θ =>
          (z₀.1 + 0 * Real.cos θ, z₀.2 + 0 * Real.sin θ))).mul Real.continuous_cos).add
        ((hwy_smooth.continuous.comp (by fun_prop : Continuous fun θ =>
          (z₀.1 + 0 * Real.cos θ, z₀.2 + 0 * Real.sin θ))).mul Real.continuous_sin)).intervalIntegrable _ _)
      (((((hwxx_c.comp (by fun_prop : Continuous fun θ =>
          (z₀.1 + 0 * Real.cos θ, z₀.2 + 0 * Real.sin θ))).mul Real.continuous_cos).add
         ((hwxy_c.comp (by fun_prop : Continuous fun θ =>
          (z₀.1 + 0 * Real.cos θ, z₀.2 + 0 * Real.sin θ))).mul Real.continuous_sin)).mul Real.continuous_cos).add
       ((((hwyx_c.comp (by fun_prop : Continuous fun θ =>
          (z₀.1 + 0 * Real.cos θ, z₀.2 + 0 * Real.sin θ))).mul Real.continuous_cos).add
         ((hwyy_c.comp (by fun_prop : Continuous fun θ =>
          (z₀.1 + 0 * Real.cos θ, z₀.2 + 0 * Real.sin θ))).mul Real.continuous_sin)).mul Real.continuous_sin)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ _ s hs => by
        have hmemK : (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) ∈ K := by
          rw [Metric.mem_closedBall, Prod.dist_eq]
          simp only [Real.dist_eq, add_sub_cancel_left]
          refine max_le ?_ ?_
          · rw [abs_mul]
            calc |s| * |Real.cos θ| ≤ ε * 1 :=
                  mul_le_mul (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
                    (Real.abs_cos_le_one θ) (abs_nonneg _) hε.le
              _ ≤ 2 * ε := by linarith
          · rw [abs_mul]
            calc |s| * |Real.sin θ| ≤ ε * 1 :=
                  mul_le_mul (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
                    (Real.abs_sin_le_one θ) (abs_nonneg _) hε.le
              _ ≤ 2 * ε := by linarith
        have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
        have hsn : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
        have hb1 : ‖wxx (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ)‖ ≤ max C1 0 :=
          (hC1 _ hmemK).trans (le_max_left _ _)
        have hb2 : ‖wxy (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ)‖ ≤ max C2 0 :=
          (hC2 _ hmemK).trans (le_max_left _ _)
        have hb3 : ‖wyx (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ)‖ ≤ max C3 0 :=
          (hC3 _ hmemK).trans (le_max_left _ _)
        have hb4 : ‖wyy (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ)‖ ≤ max C4 0 :=
          (hC4 _ hmemK).trans (le_max_left _ _)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.cos θ), Real.norm_eq_abs (Real.sin θ)]
        have hA : ‖wxx (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.cos θ +
            wxy (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.sin θ‖ * |Real.cos θ| ≤
            max C1 0 + max C2 0 := by
          have h1 : ‖wxx (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.cos θ +
              wxy (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.sin θ‖ ≤
              max C1 0 + max C2 0 := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, Real.norm_eq_abs]
              calc ‖wxx _‖ * |Real.cos θ| ≤ max C1 0 * 1 := mul_le_mul hb1 hc (abs_nonneg _) (le_max_right _ _)
                _ = max C1 0 := mul_one _
            · rw [norm_mul, Real.norm_eq_abs]
              calc ‖wxy _‖ * |Real.sin θ| ≤ max C2 0 * 1 := mul_le_mul hb2 hsn (abs_nonneg _) (le_max_right _ _)
                _ = max C2 0 := mul_one _
          calc _ ≤ (max C1 0 + max C2 0) * 1 :=
                mul_le_mul h1 hc (abs_nonneg _) (add_nonneg (le_max_right _ _) (le_max_right _ _))
            _ = max C1 0 + max C2 0 := mul_one _
        have hB : ‖wyx (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.cos θ +
            wyy (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.sin θ‖ * |Real.sin θ| ≤
            max C3 0 + max C4 0 := by
          have h1 : ‖wyx (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.cos θ +
              wyy (z₀.1 + s * Real.cos θ, z₀.2 + s * Real.sin θ) * Real.sin θ‖ ≤
              max C3 0 + max C4 0 := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, Real.norm_eq_abs]
              calc ‖wyx _‖ * |Real.cos θ| ≤ max C3 0 * 1 := mul_le_mul hb3 hc (abs_nonneg _) (le_max_right _ _)
                _ = max C3 0 := mul_one _
            · rw [norm_mul, Real.norm_eq_abs]
              calc ‖wyy _‖ * |Real.sin θ| ≤ max C4 0 * 1 := mul_le_mul hb4 hsn (abs_nonneg _) (le_max_right _ _)
                _ = max C4 0 := mul_one _
          calc _ ≤ (max C3 0 + max C4 0) * 1 :=
                mul_le_mul h1 hsn (abs_nonneg _) (add_nonneg (le_max_right _ _) (le_max_right _ _))
            _ = max C3 0 + max C4 0 := mul_one _
        dsimp only [B]; linarith)
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun θ _ s _ => by
        have h1 := ((h_dir wx hwx_smooth s θ).mul_const (Real.cos θ))
        have h2 := ((h_dir wy hwy_smooth s θ).mul_const (Real.sin θ))
        convert h1.add h2 using 1
        simp [hwxx_eq, hwxy_eq, hwyx_eq, hwyy_eq])
    simpa [F''0] using h.2
  have hF''0_eq_zero : F''0 = 0 := by
    have hconst : HasDerivAt F' 0 0 := by
      have heq : F' =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with s hs
        exact hF'_zero s hs
      exact (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq heq
    exact hF'_deriv0.unique hconst
  have h_cos2 : ∫ θ in (-Real.pi)..Real.pi, (Real.cos θ) ^ 2 = Real.pi := by
    have hanti : ∀ θ : ℝ, HasDerivAt (fun t => t / 2 + Real.sin (2 * t) / 4) ((Real.cos θ) ^ 2) θ := by
      intro θ
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) * 2 / 4) θ := by
        have := (Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
        simpa [mul_comm] using this.div_const 4
      convert h1.add h2 using 1
      rw [Real.cos_two_mul]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hanti θ)
      ((Real.continuous_cos.pow 2).intervalIntegrable _ _)]
    have h1 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
    have h2 : Real.sin (2 * -Real.pi) = 0 := by
      rw [mul_neg, Real.sin_neg, Real.sin_two_pi, neg_zero]
    rw [h1, h2]; ring
  have h_sin2 : ∫ θ in (-Real.pi)..Real.pi, (Real.sin θ) ^ 2 = Real.pi := by
    have hanti : ∀ θ : ℝ, HasDerivAt (fun t => t / 2 - Real.sin (2 * t) / 4) ((Real.sin θ) ^ 2) θ := by
      intro θ
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) * 2 / 4) θ := by
        have := (Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
        simpa [mul_comm] using this.div_const 4
      convert h1.sub h2 using 1
      rw [Real.cos_two_mul']
      nlinarith [Real.cos_sq_add_sin_sq θ]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hanti θ)
      ((Real.continuous_sin.pow 2).intervalIntegrable _ _)]
    have h1 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
    have h2 : Real.sin (2 * -Real.pi) = 0 := by
      rw [mul_neg, Real.sin_neg, Real.sin_two_pi, neg_zero]
    rw [h1, h2]; ring
  have h_cossin : ∫ θ in (-Real.pi)..Real.pi, Real.cos θ * Real.sin θ = 0 := by
    have hanti : ∀ θ : ℝ, HasDerivAt (fun t => (Real.sin t) ^ 2 / 2) (Real.cos θ * Real.sin θ) θ := by
      intro θ
      have := ((Real.hasDerivAt_sin θ).pow 2).div_const 2
      convert this using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hanti θ)
      ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
    simp [Real.sin_pi]
  have hF''0_val : F''0 = Real.pi * (wxx z₀ + wyy z₀) := by
    have hrewrite : ∀ θ : ℝ,
        (wxx z₀ * Real.cos θ + wxy z₀ * Real.sin θ) * Real.cos θ +
        (wyx z₀ * Real.cos θ + wyy z₀ * Real.sin θ) * Real.sin θ =
        wxx z₀ * (Real.cos θ) ^ 2 + (wxy z₀ + wyx z₀) * (Real.cos θ * Real.sin θ) +
        wyy z₀ * (Real.sin θ) ^ 2 := fun θ => by ring
    dsimp only [F''0]
    simp_rw [hrewrite]
    have hi1 : IntervalIntegrable (fun θ => wxx z₀ * (Real.cos θ) ^ 2) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ => (wxy z₀ + wyx z₀) * (Real.cos θ * Real.sin θ))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul (Real.continuous_cos.mul Real.continuous_sin)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun θ => wyy z₀ * (Real.sin θ) ^ 2) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, h_cos2, h_cossin, h_sin2]
    ring
  have hlap_w : wxx z₀ + wyy z₀ = 0 := by
    have : Real.pi * (wxx z₀ + wyy z₀) = 0 := hF''0_val.symm.trans hF''0_eq_zero
    exact (mul_eq_zero.mp this).resolve_left Real.pi_ne_zero
  have hdx_ev : (fun x => deriv (fun x' => w (x', z₀.2)) x) =ᶠ[𝓝 z₀.1]
      (fun x => deriv (fun x' => v (x', z₀.2)) x) := by
    filter_upwards [Metric.ball_mem_nhds z₀.1 (by positivity : 0 < R / 4)] with x hx
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.ball_mem_nhds x (by
      have := Metric.mem_ball.mp hx; linarith : 0 < R / 4 - dist x z₀.1)] with x' hx'
    apply hw_eq
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ (by simp; positivity)
    calc dist x' z₀.1 ≤ dist x' x + dist x z₀.1 := dist_triangle _ _ _
      _ < (R / 4 - dist x z₀.1) + dist x z₀.1 := add_lt_add_of_lt_of_le (Metric.mem_ball.mp hx') le_rfl
      _ = R / 4 := sub_add_cancel _ _
  have hdy_ev : (fun y => deriv (fun y' => w (z₀.1, y')) y) =ᶠ[𝓝 z₀.2]
      (fun y => deriv (fun y' => v (z₀.1, y')) y) := by
    filter_upwards [Metric.ball_mem_nhds z₀.2 (by positivity : 0 < R / 4)] with y hy
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.ball_mem_nhds y (by
      have := Metric.mem_ball.mp hy; linarith : 0 < R / 4 - dist y z₀.2)] with y' hy'
    apply hw_eq
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt (by simp; positivity) ?_
    calc dist y' z₀.2 ≤ dist y' y + dist y z₀.2 := dist_triangle _ _ _
      _ < (R / 4 - dist y z₀.2) + dist y z₀.2 := add_lt_add_of_lt_of_le (Metric.mem_ball.mp hy') le_rfl
      _ = R / 4 := sub_add_cancel _ _
  have hxx_eq : wxx z₀ = deriv (fun x => deriv (fun x' => v (x', z₀.2)) x) z₀.1 :=
    hdx_ev.deriv_eq
  have hyy_eq : wyy z₀ = deriv (fun y => deriv (fun y' => v (z₀.1, y')) y) z₀.2 :=
    hdy_ev.deriv_eq
  rw [← hxx_eq, ← hyy_eq]
  exact hlap_w

/-! ### Conformal pullback of harmonicity by `E` and radial logarithmic harmonicity -/

/-- Pullback of a `C^2` harmonic function on `ℝ × ℝ` by the holomorphic map `E`. -/
lemma contDiff_harmonic_pullback_E {p₀ : ℝ × ℝ} {v : ℝ × ℝ → ℝ}
    (hv_c2 : ContDiffAt ℝ 2 v ((E p₀).re, (E p₀).im))
    (hv_harm :
      deriv (fun x => deriv (fun x' => v (x', (E p₀).im)) x) (E p₀).re +
      deriv (fun y => deriv (fun y' => v ((E p₀).re, y')) y) (E p₀).im = 0) :
    let u : ℝ × ℝ → ℝ := fun p => v ((E p).re, (E p).im)
    ContDiffAt ℝ 2 u p₀ ∧
    deriv (fun x => deriv (fun x' => u (x', p₀.2)) x) p₀.1 +
      deriv (fun y => deriv (fun y' => u (p₀.1, y')) y) p₀.2 = 0 := by
  intro u
  let E_real : ℝ × ℝ → ℝ × ℝ := fun p => ((E p).re, (E p).im)
  have hE_eq : E_real = fun p => (Real.exp p.1 * Real.cos p.2, Real.exp p.1 * Real.sin p.2) := by
    ext p <;> simp [E_real, E_re, E_im]
  have hE_smooth : ContDiff ℝ 2 E_real := by
    rw [hE_eq]; fun_prop
  have hu_c2 : ContDiffAt ℝ 2 u p₀ := hv_c2.comp p₀ hE_smooth.contDiffAt
  refine ⟨hu_c2, ?_⟩
  obtain ⟨s, hs_nhds, hv_on⟩ := hv_c2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hs_nhds
  have hv_ball : ContDiffOn ℝ 2 v (Metric.ball (E_real p₀) ρ) := hv_on.mono hball
  let vx : ℝ × ℝ → ℝ := fun q => fderiv ℝ v q (1, 0)
  let vy : ℝ × ℝ → ℝ := fun q => fderiv ℝ v q (0, 1)
  have hv_diff : ∀ q ∈ Metric.ball (E_real p₀) ρ, DifferentiableAt ℝ v q := fun q hq =>
    (hv_ball.differentiableOn (by norm_num)).differentiableAt (Metric.isOpen_ball.mem_nhds hq)
  have hv_fderiv_c1 : ContDiffAt ℝ 1 (fderiv ℝ v) (E_real p₀) :=
    hv_c2.fderiv_right (m := 1) (by norm_num)
  have hvx_diff : DifferentiableAt ℝ vx (E_real p₀) :=
    (hv_fderiv_c1.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hvy_diff : DifferentiableAt ℝ vy (E_real p₀) :=
    (hv_fderiv_c1.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hu_dx_ev : (fun x => deriv (fun x' => u (x', p₀.2)) x) =ᶠ[𝓝 p₀.1]
      (fun x => vx (E_real (x, p₀.2)) * (Real.exp x * Real.cos p₀.2) +
        vy (E_real (x, p₀.2)) * (Real.exp x * Real.sin p₀.2)) := by
    have hcont_x : ContinuousAt (fun x => E_real (x, p₀.2)) p₀.1 :=
      hE_smooth.continuous.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [hcont_x.preimage_mem_nhds (Metric.ball_mem_nhds (E_real p₀) hρ)] with x hx
    have hfv : HasFDerivAt v (fderiv ℝ v (E_real (x, p₀.2))) (E_real (x, p₀.2)) :=
      (hv_diff _ hx).hasFDerivAt
    have hγ : HasDerivAt (fun x' => E_real (x', p₀.2))
        (Real.exp x * Real.cos p₀.2, Real.exp x * Real.sin p₀.2) x := by
      rw [hE_eq]
      exact ((Real.hasDerivAt_exp x).mul_const (Real.cos p₀.2)).prodMk
        ((Real.hasDerivAt_exp x).mul_const (Real.sin p₀.2))
    have hcomp := hfv.comp_hasDerivAt x hγ
    have hlin : fderiv ℝ v (E_real (x, p₀.2)) (Real.exp x * Real.cos p₀.2, Real.exp x * Real.sin p₀.2) =
        vx (E_real (x, p₀.2)) * (Real.exp x * Real.cos p₀.2) +
        vy (E_real (x, p₀.2)) * (Real.exp x * Real.sin p₀.2) := by
      have hsp : (Real.exp x * Real.cos p₀.2, Real.exp x * Real.sin p₀.2) =
          (Real.exp x * Real.cos p₀.2) • ((1 : ℝ), (0 : ℝ)) +
          (Real.exp x * Real.sin p₀.2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [vx, vy]; ring
    rw [← hlin]
    exact hcomp.deriv
  have hu_dy_ev : (fun y => deriv (fun y' => u (p₀.1, y')) y) =ᶠ[𝓝 p₀.2]
      (fun y => vx (E_real (p₀.1, y)) * (-(Real.exp p₀.1 * Real.sin y)) +
        vy (E_real (p₀.1, y)) * (Real.exp p₀.1 * Real.cos y)) := by
    have hcont_y : ContinuousAt (fun y => E_real (p₀.1, y)) p₀.2 :=
      hE_smooth.continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    filter_upwards [hcont_y.preimage_mem_nhds (Metric.ball_mem_nhds (E_real p₀) hρ)] with y hy
    have hfv : HasFDerivAt v (fderiv ℝ v (E_real (p₀.1, y))) (E_real (p₀.1, y)) :=
      (hv_diff _ hy).hasFDerivAt
    have hγ : HasDerivAt (fun y' => E_real (p₀.1, y'))
        (-(Real.exp p₀.1 * Real.sin y), Real.exp p₀.1 * Real.cos y) y := by
      rw [hE_eq]
      have h1 : HasDerivAt (fun y' => Real.exp p₀.1 * Real.cos y')
          (-(Real.exp p₀.1 * Real.sin y)) y := by
        simpa [mul_neg] using (Real.hasDerivAt_cos y).const_mul (Real.exp p₀.1)
      have h2 : HasDerivAt (fun y' => Real.exp p₀.1 * Real.sin y')
          (Real.exp p₀.1 * Real.cos y) y := (Real.hasDerivAt_sin y).const_mul (Real.exp p₀.1)
      exact h1.prodMk h2
    have hcomp := hfv.comp_hasDerivAt y hγ
    have hlin : fderiv ℝ v (E_real (p₀.1, y)) (-(Real.exp p₀.1 * Real.sin y), Real.exp p₀.1 * Real.cos y) =
        vx (E_real (p₀.1, y)) * (-(Real.exp p₀.1 * Real.sin y)) +
        vy (E_real (p₀.1, y)) * (Real.exp p₀.1 * Real.cos y) := by
      have hsp : (-(Real.exp p₀.1 * Real.sin y), Real.exp p₀.1 * Real.cos y) =
          (-(Real.exp p₀.1 * Real.sin y)) • ((1 : ℝ), (0 : ℝ)) +
          (Real.exp p₀.1 * Real.cos y) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [vx, vy]; ring
    rw [← hlin]
    exact hcomp.deriv
  set a : ℝ := Real.exp p₀.1 * Real.cos p₀.2
  set b : ℝ := Real.exp p₀.1 * Real.sin p₀.2
  have hγx0 : HasDerivAt (fun x' => E_real (x', p₀.2)) (a, b) p₀.1 := by
    rw [hE_eq]
    exact ((Real.hasDerivAt_exp p₀.1).mul_const (Real.cos p₀.2)).prodMk
      ((Real.hasDerivAt_exp p₀.1).mul_const (Real.sin p₀.2))
  have hγy0 : HasDerivAt (fun y' => E_real (p₀.1, y')) (-b, a) p₀.2 := by
    rw [hE_eq]
    have h1 : HasDerivAt (fun y' => Real.exp p₀.1 * Real.cos y') (-b) p₀.2 := by
      simpa [b, mul_neg] using (Real.hasDerivAt_cos p₀.2).const_mul (Real.exp p₀.1)
    have h2 : HasDerivAt (fun y' => Real.exp p₀.1 * Real.sin y') a p₀.2 :=
      (Real.hasDerivAt_sin p₀.2).const_mul (Real.exp p₀.1)
    exact h1.prodMk h2
  have hlin_f : ∀ (g : ℝ × ℝ → ℝ) (c d : ℝ),
      fderiv ℝ g (E_real p₀) (c, d) =
        fderiv ℝ g (E_real p₀) (1, 0) * c + fderiv ℝ g (E_real p₀) (0, 1) * d := by
    intro g c d
    have hsp : (c, d) = c • ((1 : ℝ), (0 : ℝ)) + d • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have huxx : deriv (fun x => deriv (fun x' => u (x', p₀.2)) x) p₀.1 =
      (fderiv ℝ vx (E_real p₀) (1, 0) * a + fderiv ℝ vx (E_real p₀) (0, 1) * b) * a +
      vx (E_real p₀) * a +
      (fderiv ℝ vy (E_real p₀) (1, 0) * a + fderiv ℝ vy (E_real p₀) (0, 1) * b) * b +
      vy (E_real p₀) * b := by
    rw [hu_dx_ev.deriv_eq]
    have h1 := ((hvx_diff.hasFDerivAt.comp_hasDerivAt p₀.1 hγx0).mul
      ((Real.hasDerivAt_exp p₀.1).mul_const (Real.cos p₀.2)))
    have h2 := ((hvy_diff.hasFDerivAt.comp_hasDerivAt p₀.1 hγx0).mul
      ((Real.hasDerivAt_exp p₀.1).mul_const (Real.sin p₀.2)))
    have h12 : HasDerivAt
        (fun x => vx (E_real (x, p₀.2)) * (Real.exp x * Real.cos p₀.2) +
          vy (E_real (x, p₀.2)) * (Real.exp x * Real.sin p₀.2))
        ((fderiv ℝ vx (E_real p₀) (a, b) * a + vx (E_real p₀) * a) +
         (fderiv ℝ vy (E_real p₀) (a, b) * b + vy (E_real p₀) * b)) p₀.1 := by
      convert h1.add h2 using 1
      · ext x; rfl
      · dsimp only [a, b, Function.comp_apply]
    rw [h12.deriv, hlin_f vx a b, hlin_f vy a b]; ring
  have huyy : deriv (fun y => deriv (fun y' => u (p₀.1, y')) y) p₀.2 =
      (fderiv ℝ vx (E_real p₀) (1, 0) * (-b) + fderiv ℝ vx (E_real p₀) (0, 1) * a) * (-b) +
      vx (E_real p₀) * (-a) +
      (fderiv ℝ vy (E_real p₀) (1, 0) * (-b) + fderiv ℝ vy (E_real p₀) (0, 1) * a) * a +
      vy (E_real p₀) * (-b) := by
    rw [hu_dy_ev.deriv_eq]
    have ha_y : HasDerivAt (fun y => -(Real.exp p₀.1 * Real.sin y)) (-a) p₀.2 := by
      have h := ((Real.hasDerivAt_sin p₀.2).const_mul (Real.exp p₀.1)).neg
      exact h
    have hb_y : HasDerivAt (fun y => Real.exp p₀.1 * Real.cos y) (-b) p₀.2 := by
      simpa [b, mul_neg] using (Real.hasDerivAt_cos p₀.2).const_mul (Real.exp p₀.1)
    have h1 := (hvx_diff.hasFDerivAt.comp_hasDerivAt p₀.2 hγy0).mul ha_y
    have h2 := (hvy_diff.hasFDerivAt.comp_hasDerivAt p₀.2 hγy0).mul hb_y
    have h12 : HasDerivAt
        (fun y => vx (E_real (p₀.1, y)) * -(Real.exp p₀.1 * Real.sin y) +
          vy (E_real (p₀.1, y)) * (Real.exp p₀.1 * Real.cos y))
        ((fderiv ℝ vx (E_real p₀) (-b, a) * (-b) + vx (E_real p₀) * (-a)) +
         (fderiv ℝ vy (E_real p₀) (-b, a) * a + vy (E_real p₀) * (-b))) p₀.2 := by
      convert h1.add h2 using 1
      · ext y; rfl
      · dsimp only [a, b, Function.comp_apply]
    rw [h12.deriv, hlin_f vx (-b) a, hlin_f vy (-b) a]; ring
  have hschwarz : fderiv ℝ vx (E_real p₀) (0, 1) = fderiv ℝ vy (E_real p₀) (1, 0) := by
    have hsym := ContDiffAt.isSymmSndFDerivAt hv_c2 (by simp)
    have hfd := hv_fderiv_c1.differentiableAt (by norm_num)
    have h1 : fderiv ℝ vx (E_real p₀) (0, 1) = fderiv ℝ (fderiv ℝ v) (E_real p₀) (0, 1) (1, 0) := by
      have hclm : HasFDerivAt (fun q => fderiv ℝ v q (1, 0))
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ v) (E_real p₀)))
          (E_real p₀) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (E_real p₀)
          hfd.hasFDerivAt
      have heq := hclm.fderiv
      change fderiv ℝ (fun q => fderiv ℝ v q (1, 0)) (E_real p₀) (0, 1) = _
      rw [heq]; rfl
    have h2 : fderiv ℝ vy (E_real p₀) (1, 0) = fderiv ℝ (fderiv ℝ v) (E_real p₀) (1, 0) (0, 1) := by
      have hclm : HasFDerivAt (fun q => fderiv ℝ v q (0, 1))
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ v) (E_real p₀)))
          (E_real p₀) :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (E_real p₀)
          hfd.hasFDerivAt
      have heq := hclm.fderiv
      change fderiv ℝ (fun q => fderiv ℝ v q (0, 1)) (E_real p₀) (1, 0) = _
      rw [heq]; rfl
    rw [h1, h2]
    exact hsym.eq (0, 1) (1, 0)
  have hvxx_id : fderiv ℝ vx (E_real p₀) (1, 0) =
      deriv (fun x => deriv (fun x' => v (x', (E p₀).im)) x) (E p₀).re := by
    have hev : (fun x => vx (x, (E p₀).im)) =ᶠ[𝓝 (E p₀).re]
        (fun x => deriv (fun x' => v (x', (E p₀).im)) x) := by
      filter_upwards [Metric.ball_mem_nhds (E p₀).re hρ] with x hx
      have hmem : (x, (E p₀).im) ∈ Metric.ball (E_real p₀) ρ := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (Metric.mem_ball.mp hx) (by simp [E_real, hρ])
      have hfv := (hv_diff _ hmem).hasFDerivAt
      have hg : HasDerivAt (fun x' : ℝ => (x', (E p₀).im)) (1, 0) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x _)
      exact (hfv.comp_hasDerivAt x hg).deriv.symm
    rw [← hev.deriv_eq]
    have hg : HasDerivAt (fun x' : ℝ => (x', (E p₀).im)) (1, 0) (E p₀).re :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    exact (hvx_diff.hasFDerivAt.comp_hasDerivAt (E p₀).re hg).deriv.symm
  have hvyy_id : fderiv ℝ vy (E_real p₀) (0, 1) =
      deriv (fun y => deriv (fun y' => v ((E p₀).re, y')) y) (E p₀).im := by
    have hev : (fun y => vy ((E p₀).re, y)) =ᶠ[𝓝 (E p₀).im]
        (fun y => deriv (fun y' => v ((E p₀).re, y')) y) := by
      filter_upwards [Metric.ball_mem_nhds (E p₀).im hρ] with y hy
      have hmem : ((E p₀).re, y) ∈ Metric.ball (E_real p₀) ρ := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (by simp [E_real, hρ]) (Metric.mem_ball.mp hy)
      have hfv := (hv_diff _ hmem).hasFDerivAt
      have hg : HasDerivAt (fun y' : ℝ => ((E p₀).re, y')) (0, 1) y :=
        (hasDerivAt_const y _).prodMk (hasDerivAt_id y)
      exact (hfv.comp_hasDerivAt y hg).deriv.symm
    rw [← hev.deriv_eq]
    have hg : HasDerivAt (fun y' : ℝ => ((E p₀).re, y')) (0, 1) (E p₀).im :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact (hvy_diff.hasFDerivAt.comp_hasDerivAt (E p₀).im hg).deriv.symm
  rw [huxx, huyy, hschwarz]
  have hsum :
      (fderiv ℝ vx (E_real p₀) (1, 0) * a + fderiv ℝ vy (E_real p₀) (1, 0) * b) * a +
      vx (E_real p₀) * a +
      (fderiv ℝ vy (E_real p₀) (1, 0) * a + fderiv ℝ vy (E_real p₀) (0, 1) * b) * b +
      vy (E_real p₀) * b +
      ((fderiv ℝ vx (E_real p₀) (1, 0) * -b + fderiv ℝ vy (E_real p₀) (1, 0) * a) * -b +
      vx (E_real p₀) * -a +
      (fderiv ℝ vy (E_real p₀) (1, 0) * -b + fderiv ℝ vy (E_real p₀) (0, 1) * a) * a +
      vy (E_real p₀) * -b) =
      (a ^ 2 + b ^ 2) * (fderiv ℝ vx (E_real p₀) (1, 0) + fderiv ℝ vy (E_real p₀) (0, 1)) := by
    ring
  rw [hsum, hvxx_id, hvyy_id, hv_harm, mul_zero]

/-- Any `C^2` radial harmonic function on the annulus `R₁ < ‖p‖ < R₂` with boundary limits
`0` at `R₁⁺` and `1` at `R₂⁻` equals `log (r / R₁) / log (R₂ / R₁)`. -/
lemma radial_harmonic_log {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {h : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    (hrad : ∀ p : ℝ × ℝ, R₁ < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) →
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < R₂ → h p = φ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))
    (hc2 : ∀ r ∈ Set.Ioo R₁ R₂, ContDiffAt ℝ 2 h (r, 0))
    (hharm : ∀ r ∈ Set.Ioo R₁ R₂,
      deriv (fun x => deriv (fun x' => h (x', 0)) x) r +
      deriv (fun y => deriv (fun y' => h (r, y')) y) 0 = 0)
    (hlim1 : Tendsto φ (nhdsWithin R₁ (Set.Ioi R₁)) (nhds 0))
    (hlim2 : Tendsto φ (nhdsWithin R₂ (Set.Iio R₂)) (nhds 1)) :
    ∀ r ∈ Set.Ioo R₁ R₂, φ r = Real.log (r / R₁) / Real.log (R₂ / R₁) := by
  have hφ_eq : ∀ r ∈ Set.Ioo R₁ R₂, φ r = h (r, 0) := fun r hr => by
    have hr0 : 0 < r := hR₁.trans hr.1
    have hsq : Real.sqrt (r ^ 2 + 0 ^ 2) = r := by
      rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq hr0.le]
    have := hrad (r, 0) (by rw [hsq]; exact hr.1) (by rw [hsq]; exact hr.2)
    rw [hsq] at this
    exact this.symm
  have hφ_c2 : ∀ r ∈ Set.Ioo R₁ R₂, ContDiffAt ℝ 2 φ r := fun r hr => by
    have h1 : ContDiffAt ℝ 2 (fun x => h (x, 0)) r :=
      (hc2 r hr).comp r (contDiffAt_id.prodMk contDiffAt_const)
    have hev : (fun x => h (x, 0)) =ᶠ[𝓝 r] φ := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact (hφ_eq x hx).symm
    exact h1.congr_of_eventuallyEq hev.symm
  have hφ_d2_at : ∀ r ∈ Set.Ioo R₁ R₂, DifferentiableAt ℝ (deriv φ) r := fun r hr => by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ φ) r := (hφ_c2 r hr).fderiv_right (m := 1) (by norm_num)
    have h2 : ContDiffAt ℝ 1 (fun x => fderiv ℝ φ x 1) r := h1.clm_apply contDiffAt_const
    have hfun : (fun x => fderiv ℝ φ x 1) = deriv φ := by ext x; rfl
    rw [hfun] at h2
    exact h2.differentiableAt (by norm_num)
  have hode : ∀ r ∈ Set.Ioo R₁ R₂, deriv (fun x => x * deriv φ x) r = 0 := by
    intro r hr
    have hr0 : 0 < r := hR₁.trans hr.1
    have hφ_d2 : DifferentiableAt ℝ (deriv φ) r := hφ_d2_at r hr
    have hhy_ev : (fun y => deriv (fun y' => h (r, y')) y) =ᶠ[𝓝 (0 : ℝ)]
        (fun y => deriv φ (Real.sqrt (r ^ 2 + y ^ 2)) * (y / Real.sqrt (r ^ 2 + y ^ 2))) := by
      have hcont_s : ContinuousAt (fun y : ℝ => Real.sqrt (r ^ 2 + y ^ 2)) 0 := by fun_prop
      have hs0 : Real.sqrt (r ^ 2 + (0 : ℝ) ^ 2) = r := by
        rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq hr0.le]
      have hmem0 : Real.sqrt (r ^ 2 + (0 : ℝ) ^ 2) ∈ Set.Ioo R₁ R₂ := by rw [hs0]; exact hr
      filter_upwards [hcont_s.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem0)] with y hy
      have hpos_sq : 0 < r ^ 2 + y ^ 2 := by nlinarith
      have hev_y : (fun y' => h (r, y')) =ᶠ[𝓝 y] (fun y' => φ (Real.sqrt (r ^ 2 + y' ^ 2))) := by
        have hcont_sy : ContinuousAt (fun y' : ℝ => Real.sqrt (r ^ 2 + y' ^ 2)) y := by fun_prop
        filter_upwards [hcont_sy.preimage_mem_nhds (isOpen_Ioo.mem_nhds hy)] with y' hy'
        exact hrad (r, y') hy'.1 hy'.2
      rw [hev_y.deriv_eq]
      have hsd : HasDerivAt (fun y' : ℝ => Real.sqrt (r ^ 2 + y' ^ 2))
          (y / Real.sqrt (r ^ 2 + y ^ 2)) y := by
        have h1 : HasDerivAt (fun y' : ℝ => r ^ 2 + y' ^ 2) (2 * y) y := by
          simpa using ((hasDerivAt_pow 2 y).const_add (r ^ 2))
        have h2 := h1.sqrt hpos_sq.ne'
        convert h2 using 1; field_simp
      have hφ_dy : DifferentiableAt ℝ φ (Real.sqrt (r ^ 2 + y ^ 2)) :=
        (hφ_c2 _ hy).differentiableAt (by norm_num)
      exact (hφ_dy.hasDerivAt.comp y hsd).deriv
    have hyy_val : deriv (fun y => deriv (fun y' => h (r, y')) y) 0 = deriv φ r / r := by
      rw [hhy_ev.deriv_eq]
      have hs0 : Real.sqrt (r ^ 2 + (0 : ℝ) ^ 2) = r := by
        rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq hr0.le]
      have h1 : HasDerivAt (fun y : ℝ => Real.sqrt (r ^ 2 + y ^ 2)) 0 0 := by
        have hsq : HasDerivAt (fun y : ℝ => r ^ 2 + y ^ 2) 0 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_add (r ^ 2))
        have := hsq.sqrt (by positivity : r ^ 2 + (0 : ℝ) ^ 2 ≠ 0)
        simpa using this
      have h2 : HasDerivAt (fun y : ℝ => deriv φ (Real.sqrt (r ^ 2 + y ^ 2))) 0 0 := by
        have hφ_at : HasDerivAt (deriv φ) (deriv (deriv φ) r) (Real.sqrt (r ^ 2 + (0 : ℝ) ^ 2)) := by
          rw [hs0]; exact hφ_d2.hasDerivAt
        have hc := hφ_at.comp (0 : ℝ) h1
        convert hc using 1
        · ext y; rfl
        · ring
      have h3 : HasDerivAt (fun y : ℝ => y / Real.sqrt (r ^ 2 + y ^ 2)) (1 / r) 0 := by
        have hdiv := (hasDerivAt_id (0 : ℝ)).div h1 (by rw [hs0]; exact hr0.ne')
        convert hdiv using 1
        · ext y; rfl
        · rw [hs0]; simp; field_simp [hr0.ne']
      have hmul : HasDerivAt
          (fun y : ℝ => deriv φ (Real.sqrt (r ^ 2 + y ^ 2)) * (y / Real.sqrt (r ^ 2 + y ^ 2)))
          (0 * (0 / Real.sqrt (r ^ 2 + (0 : ℝ) ^ 2)) +
            deriv φ (Real.sqrt (r ^ 2 + (0 : ℝ) ^ 2)) * (1 / r)) 0 := h2.mul h3
      rw [hmul.deriv, hs0]
      simp [div_eq_mul_inv]
    have hxx_val : deriv (fun x => deriv (fun x' => h (x', 0)) x) r = deriv (deriv φ) r := by
      have hev1 : (fun x => deriv (fun x' => h (x', 0)) x) =ᶠ[𝓝 r] deriv φ := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
        have hev2 : (fun x' => h (x', 0)) =ᶠ[𝓝 x] φ := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with x' hx'
          exact (hφ_eq x' hx').symm
        exact hev2.deriv_eq
      exact hev1.deriv_eq
    have hsum := hharm r hr
    rw [hxx_val, hyy_val] at hsum
    have hprod : HasDerivAt (fun x => x * deriv φ x) (1 * deriv φ r + r * deriv (deriv φ) r) r :=
      (hasDerivAt_id r).mul hφ_d2.hasDerivAt
    rw [hprod.deriv, one_mul]
    have hr_ne : r ≠ 0 := hr0.ne'
    have : r * (deriv (deriv φ) r + deriv φ r / r) = 0 := by rw [hsum, mul_zero]
    field_simp [hr_ne] at this
    linarith
  set r₀ : ℝ := (R₁ + R₂) / 2
  have hr₀ : r₀ ∈ Set.Ioo R₁ R₂ := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  set C : ℝ := r₀ * deriv φ r₀
  have hC : ∀ r ∈ Set.Ioo R₁ R₂, r * deriv φ r = C := by
    intro r hr
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (differentiableAt_id.mul (hφ_d2_at x hx)).differentiableWithinAt)
      hode hr hr₀
  set D : ℝ := φ r₀ - C * Real.log r₀
  have hD : ∀ r ∈ Set.Ioo R₁ R₂, φ r - C * Real.log r = D := by
    intro r hr
    have hder0 : ∀ x ∈ Set.Ioo R₁ R₂, deriv (fun t => φ t - C * Real.log t) x = 0 := by
      intro x hx
      have hx0 : 0 < x := hR₁.trans hx.1
      have h1 : HasDerivAt φ (deriv φ x) x := ((hφ_c2 x hx).differentiableAt (by norm_num)).hasDerivAt
      have h2 : HasDerivAt (fun t => C * Real.log t) (C * x⁻¹) x :=
        (Real.hasDerivAt_log hx0.ne').const_mul C
      have hsubd := (h1.sub h2).deriv
      change deriv (φ - fun t => C * Real.log t) x = 0
      rw [hsubd]
      have hCx := hC x hx
      have hxne : x ≠ 0 := hx0.ne'
      field_simp [hxne]
      linarith
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (((hφ_c2 x hx).differentiableAt (by norm_num)).sub
        ((Real.differentiableAt_log (hR₁.trans hx.1).ne').const_mul C)).differentiableWithinAt)
      hder0 hr hr₀
  have hformula : ∀ r ∈ Set.Ioo R₁ R₂, φ r = C * Real.log r + D := fun r hr => by
    linarith [hD r hr]
  have hlim1' : Tendsto (fun r => C * Real.log r + D) (nhdsWithin R₁ (Set.Ioi R₁))
      (nhds (C * Real.log R₁ + D)) := by
    have hc : ContinuousAt (fun r => C * Real.log r + D) R₁ :=
      ((Real.continuousAt_log hR₁.ne').const_mul C).add continuousAt_const
    exact hc.continuousWithinAt
  have heq1 : C * Real.log R₁ + D = 0 := by
    have hev : φ =ᶠ[nhdsWithin R₁ (Set.Ioi R₁)] fun r => C * Real.log r + D := by
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr using hformula r hr
    exact tendsto_nhds_unique (hlim1'.congr' hev.symm) hlim1
  have hlim2' : Tendsto (fun r => C * Real.log r + D) (nhdsWithin R₂ (Set.Iio R₂))
      (nhds (C * Real.log R₂ + D)) := by
    have hc : ContinuousAt (fun r => C * Real.log r + D) R₂ :=
      ((Real.continuousAt_log (hR₁.trans hR).ne').const_mul C).add continuousAt_const
    exact hc.continuousWithinAt
  have heq2 : C * Real.log R₂ + D = 1 := by
    have hev : φ =ᶠ[nhdsWithin R₂ (Set.Iio R₂)] fun r => C * Real.log r + D := by
      filter_upwards [Ioo_mem_nhdsLT hR] with r hr using hformula r hr
    exact tendsto_nhds_unique (hlim2'.congr' hev.symm) hlim2
  have hlog_pos : 0 < Real.log (R₂ / R₁) := Real.log_pos ((one_lt_div hR₁).mpr hR)
  have hC_val : C = (Real.log (R₂ / R₁))⁻¹ := by
    have hsub : C * (Real.log R₂ - Real.log R₁) = 1 := by linarith
    rw [← Real.log_div (hR₁.trans hR).ne' hR₁.ne'] at hsub
    exact eq_inv_of_mul_eq_one_left (by linarith)
  intro r hr
  rw [hformula r hr, Real.log_div (hR₁.trans hr.1).ne' hR₁.ne']
  have hD_val : D = -C * Real.log R₁ := by linarith
  rw [hD_val, hC_val]
  field_simp [hlog_pos.ne']
  ring

end

end Conjectures.BrownianBuriedPoints.OrderedVisitsHarmonicMVP
