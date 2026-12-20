import Conjectures.BrownianBuriedPoints.Excursions.BrownianBase
import Conjectures.BrownianBuriedPoints.Excursions.PosLoop
import Conjectures.BrownianBuriedPoints.Avoidance.ExitHarmonic
import Conjectures.BrownianBuriedPoints.Avoidance.AnnulusExit
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingAux

open MeasureTheory ProbabilityTheory Set Topology Filter Metric
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.ExcursionsGridLoop
open Conjectures.BrownianBuriedPoints.ExcursionsPosLoop
open Conjectures.BrownianBuriedPoints.AvoidanceRotationalTube
open Conjectures.BrownianBuriedPoints.AvoidanceExitHarmonic
open scoped ENNReal NNReal Real

noncomputable section

/-- Shifted planar Brownian path `Y y f t = y + X f t`. -/
def Y (y : ℂ) (f : Ω) (t : ℝ) : ℂ := y + X f t

lemma continuous_Y (y : ℂ) (f : Ω) : Continuous (Y y f) :=
  continuous_const.add (continuous_X f)

lemma measurable_Y_eval (t : ℝ) : Measurable (fun p : ℂ × Ω => Y p.1 p.2 t) :=
  measurable_fst.add ((measurable_X_eval t).comp measurable_snd)

/-- First hitting time of `S` by `Y y f`. -/
def hitTime (S : Set ℂ) (y : ℂ) (f : Ω) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ Y y f t ∈ S}

/-- First landing point of `Y x f` on `S`. -/
def landingPt (S : Set ℂ) (x : ℂ) (f : Ω) : ℂ :=
  Y x f (hitTime S x f)

/-- First-hit race event `A(U)` from `Landing`: reach `U` at some `t ≥ 0` while avoiding `S` on `[0, t)`. -/
def AEvent (S U : Set ℂ) (y : ℂ) : Set Ω :=
  {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y y g t ∈ U ∧ Disjoint (Y y g '' Set.Ico 0 t) S}

/-- Open traversal avoidance event `pass(u, v)` from `Landing`. -/
def passEvent (S : Set ℂ) (c : ℂ) (u v : ℝ) (y : ℂ) : Set Ω :=
  {g : Ω | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
    dist (Y y g a) c = u ∧ dist (Y y g b) c = v ∧
    (∀ t ∈ Set.Ico 0 b, dist (Y y g t) c ≠ v) ∧
    (∀ t ∈ Set.Ioo a b, dist (Y y g t) c ≠ u ∧ Y y g t ∉ S)}

/-- Makarov upper envelope `D(C, s, R)`. -/
def landingBound (C s R : ℝ) : ℝ :=
  C * Real.exp (-Real.log (R / s) + C * Real.sqrt (Real.log (R / s) * Real.log (2 + Real.log (1 / s))))

lemma landingBound_pos {C s R : ℝ} (hC : 0 < C) : 0 < landingBound C s R :=
  mul_pos hC (Real.exp_pos _)

/-- Whenever `l = log(R/s) ≤ C^2 * log(2 + log(1/s))` and `1 ≤ C`, the bound `D ≥ 1`, so any probability bound holds trivially. -/
lemma one_le_landingBound_of_small_l {C s R : ℝ} (hC : 1 ≤ C) (hs : 0 < s) (hsR : s < R)
    (hL : 0 ≤ Real.log (2 + Real.log (1 / s)))
    (hsmall : Real.log (R / s) ≤ C ^ 2 * Real.log (2 + Real.log (1 / s))) :
    1 ≤ landingBound C s R := by
  have hl_pos : 0 ≤ Real.log (R / s) := Real.log_nonneg ((one_lt_div hs).mpr hsR).le
  have hsq : Real.log (R / s) ≤ C * Real.sqrt (Real.log (R / s) * Real.log (2 + Real.log (1 / s))) := by
    have hmul : Real.log (R / s) ^ 2 ≤ (C * Real.sqrt (Real.log (R / s) * Real.log (2 + Real.log (1 / s)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hl_pos hL)]
      have h1 : Real.log (R / s) * Real.log (R / s) ≤
          Real.log (R / s) * (C ^ 2 * Real.log (2 + Real.log (1 / s))) :=
        mul_le_mul_of_nonneg_left hsmall hl_pos
      nlinarith
    have hrhs_nn : 0 ≤ C * Real.sqrt (Real.log (R / s) * Real.log (2 + Real.log (1 / s))) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (Real.log (R / s) - C * Real.sqrt (Real.log (R / s) * Real.log (2 + Real.log (1 / s))))]
  have hexp : 1 ≤ Real.exp (-Real.log (R / s) +
      C * Real.sqrt (Real.log (R / s) * Real.log (2 + Real.log (1 / s)))) :=
    Real.one_le_exp (by linarith)
  dsimp only [landingBound]
  nlinarith

/-- If `y ∈ S` and `y ∉ U`, then `AEvent S U y` has measure `0` (for a.e. `g`, `Y y g 0 = y ∈ S`). -/
lemma probReal_AEvent_eq_zero_of_mem {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S U : Set ℂ} {y : ℂ} (hyS : y ∈ S) (hyU : y ∉ U) :
    (P.prod P).real (AEvent S U y) = 0 := by
  have hzero : (P.prod P) (AEvent S U y) = 0 := by
    refine measure_mono_null (t := {g : Ω | X g 0 ≠ 0}) ?_ ?_
    · intro g ⟨t, ht0, htU, hdisj⟩ hX0
      by_cases ht_eq : t = 0
      · subst ht_eq
        have hy0 : Y y g 0 = y := by simp [Y, hX0]
        exact hyU (hy0 ▸ htU)
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        have h0_mem : Y y g 0 ∈ Y y g '' Set.Ico 0 t := ⟨0, ⟨le_rfl, ht_pos⟩, rfl⟩
        have hy0 : Y y g 0 = y := by simp [Y, hX0]
        exact Set.disjoint_left.mp hdisj h0_mem (hy0.symm ▸ hyS)
    · have hae : ∀ᵐ g ∂(P.prod P), X g 0 = 0 := ae_X_zero hB.toIsPreBrownianReal
      exact hae
  simp [Measure.real, hzero]

/-- If `S` is closed and `Y y f` hits `S` at some `t ≥ 0`, then `hitTime S y f ≥ 0`,
`Y y f (hitTime S y f) ∈ S`, and `Y y f` avoids `S` on `[0, hitTime S y f)`. -/
lemma hitTime_spec {S : Set ℂ} (hS : IsClosed S) {y : ℂ} {f : Ω}
    (hhit : ∃ t : ℝ, 0 ≤ t ∧ Y y f t ∈ S) :
    0 ≤ hitTime S y f ∧ Y y f (hitTime S y f) ∈ S ∧
      ∀ s ∈ Set.Ico (0 : ℝ) (hitTime S y f), Y y f s ∉ S := by
  set E : Set ℝ := {t : ℝ | 0 ≤ t ∧ Y y f t ∈ S}
  have hE_cl : IsClosed E := isClosed_Ici.inter (hS.preimage (continuous_Y y f))
  have hE_ne : E.Nonempty := hhit
  have hE_bdd : BddBelow E := ⟨0, fun _ ht => ht.1⟩
  have hmem : hitTime S y f ∈ E := hE_cl.csInf_mem hE_ne hE_bdd
  refine ⟨hmem.1, hmem.2, fun s hs hsS => ?_⟩
  have hle : hitTime S y f ≤ s := csInf_le hE_bdd ⟨hs.1, hsS⟩
  linarith [hs.2]

/-- Uniform bound on `targetLoop`: `‖targetLoop u‖ ≤ 13` for all `u ∈ [0, 1]`. -/
lemma norm_targetLoop_le {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1) : ‖targetLoop u‖ ≤ 13 := by
  have hre_bd : |((targetLoop u).re)| ≤ 9 := by
    rw [targetLoop_re]
    have h01 : ∀ a b, a < b → 0 ≤ ramp a b u ∧ ramp a b u ≤ 1 := by
      intro a b hab
      by_cases h1 : u ≤ a
      · rw [ramp_of_le hab h1]; exact ⟨le_rfl, zero_le_one⟩
      · by_cases h2 : b ≤ u
        · rw [ramp_of_ge hab h2]; exact ⟨zero_le_one, le_rfl⟩
        · rw [ramp_of_mem hab (le_of_not_ge h1) (le_of_not_ge h2)]
          have hden : 0 < b - a := sub_pos.mpr hab
          exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
    have r1 := h01 0 (1 / 6) (by norm_num)
    have r3 := h01 (2 / 6) (3 / 6) (by norm_num)
    have r5 := h01 (4 / 6) (5 / 6) (by norm_num)
    by_cases c1 : u ≤ 1 / 6
    · rw [ramp_of_le (by norm_num) (by linarith : u ≤ 2 / 6),
        ramp_of_le (by norm_num) (by linarith : u ≤ 4 / 6)]
      rw [abs_le]; constructor <;> linarith [r1.1, r1.2]
    · by_cases c2 : u ≤ 2 / 6
      · rw [ramp_of_ge (by norm_num) (le_of_not_ge c1),
          ramp_of_le (by norm_num) c2,
          ramp_of_le (by norm_num) (by linarith : u ≤ 4 / 6)]
        norm_num
      · by_cases c3 : u ≤ 3 / 6
        · rw [ramp_of_ge (by norm_num) (by linarith : (1 / 6 : ℝ) ≤ u),
            ramp_of_le (by norm_num) (by linarith : u ≤ 4 / 6)]
          rw [abs_le]; constructor <;> linarith [r3.1, r3.2]
        · by_cases c4 : u ≤ 4 / 6
          · rw [ramp_of_ge (by norm_num) (by linarith : (1 / 6 : ℝ) ≤ u),
              ramp_of_ge (by norm_num) (le_of_not_ge c3),
              ramp_of_le (by norm_num) c4]
            norm_num
          · rw [ramp_of_ge (by norm_num) (by linarith : (1 / 6 : ℝ) ≤ u),
              ramp_of_ge (by norm_num) (by linarith : (3 / 6 : ℝ) ≤ u)]
            rw [abs_le]; constructor <;> linarith [r5.1, r5.2]
  have him_bd : |((targetLoop u).im)| ≤ 9 := by
    rw [targetLoop_im]
    have h01 : ∀ a b, a < b → 0 ≤ ramp a b u ∧ ramp a b u ≤ 1 := by
      intro a b hab
      by_cases h1 : u ≤ a
      · rw [ramp_of_le hab h1]; exact ⟨le_rfl, zero_le_one⟩
      · by_cases h2 : b ≤ u
        · rw [ramp_of_ge hab h2]; exact ⟨zero_le_one, le_rfl⟩
        · rw [ramp_of_mem hab (le_of_not_ge h1) (le_of_not_ge h2)]
          have hden : 0 < b - a := sub_pos.mpr hab
          exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
    have r2 := h01 (1 / 6) (2 / 6) (by norm_num)
    have r4 := h01 (3 / 6) (4 / 6) (by norm_num)
    have r6 := h01 (5 / 6) 1 (by norm_num)
    by_cases c1 : u ≤ 1 / 6
    · rw [ramp_of_le (by norm_num) c1, ramp_of_le (by norm_num) (by linarith),
        ramp_of_le (by norm_num) (by linarith)]
      norm_num
    · by_cases c2 : u ≤ 2 / 6
      · rw [ramp_of_le (by norm_num) (by linarith : u ≤ 3 / 6),
          ramp_of_le (by norm_num) (by linarith : u ≤ 5 / 6)]
        rw [abs_le]; constructor <;> linarith [r2.1, r2.2]
      · by_cases c3 : u ≤ 3 / 6
        · rw [ramp_of_ge (by norm_num) (le_of_not_ge c2),
            ramp_of_le (by norm_num) c3, ramp_of_le (by norm_num) (by linarith)]
          norm_num
        · by_cases c4 : u ≤ 4 / 6
          · rw [ramp_of_ge (by norm_num) (by linarith), ramp_of_le (by norm_num) (by linarith : u ≤ 5 / 6)]
            rw [abs_le]; constructor <;> linarith [r4.1, r4.2]
          · by_cases c5 : u ≤ 5 / 6
            · rw [ramp_of_ge (by norm_num) (by linarith), ramp_of_ge (by norm_num) (le_of_not_ge c4),
                ramp_of_le (by norm_num) c5]
              norm_num
            · rw [ramp_of_ge (by norm_num) (by linarith), ramp_of_ge (by norm_num) (by linarith)]
              rw [abs_le]; constructor <;> linarith [r6.1, r6.2]
  have hsq : ‖targetLoop u‖ ^ 2 ≤ 13 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : (targetLoop u).re ^ 2 ≤ 9 ^ 2 := sq_le_sq.mpr (by simpa using hre_bd)
    have h2 : (targetLoop u).im ^ 2 ≤ 9 ^ 2 := sq_le_sq.mpr (by simpa using him_bd)
    nlinarith
  nlinarith [norm_nonneg (targetLoop u)]

/-- Rescaled `GoodLoop` at scale `ρ > 0` hits any continuum `S` containing `q` and reaching
distance `≥ 15 * ρ` from `q`, while staying inside `ball q (14 * ρ)`, for any start `z` with
`dist z q < ρ / 4`. -/
lemma goodLoop_hits_continuum {S : Set ℂ} (hS_conn : IsConnected S)
    {q y_far z : ℂ} (hqS : q ∈ S) (hyS : y_far ∈ S)
    {ρ : ℝ} (hρ : 0 < ρ) (hfar : 15 * ρ ≤ dist y_far q) (hz : dist z q < ρ / 4)
    {f : Ω} (hf : scaleMap2 (ρ ^ 2).toNNReal f ∈ GoodLoop) :
    (∃ t ∈ Set.Icc (0 : ℝ) (ρ ^ 2), Y z f t ∈ S) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) (ρ ^ 2), dist (Y z f t) q < 14 * ρ := by
  have hρ2_coe : ((ρ ^ 2).toNNReal : ℝ) = ρ ^ 2 := Real.coe_toNNReal (ρ ^ 2) (sq_nonneg ρ)
  have hclose_f : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖X f (u * ρ ^ 2) / (ρ : ℂ) - targetLoop u‖ ≤ 1 / 4 := by
    intro u hu
    have h1 := hf u hu
    have hsc := X_scaleMap2 (ρ ^ 2).toNNReal f hu.1
    rw [hρ2_coe, Real.sqrt_sq hρ.le, mul_comm (ρ ^ 2) u, inv_mul_eq_div] at hsc
    rwa [← hsc]
  let γ : ℝ → ℂ := fun u => (Y z f (u * ρ ^ 2) - q) / (ρ : ℂ)
  have hγ_cont : Continuous γ :=
    (((continuous_Y z f).comp (continuous_id.mul continuous_const)).sub continuous_const).div_const _
  have hγ_close : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖γ u - targetLoop u‖ < 1 / 2 := by
    intro u hu
    have hdiff : γ u - targetLoop u = (z - q) / (ρ : ℂ) + (X f (u * ρ ^ 2) / (ρ : ℂ) - targetLoop u) := by
      dsimp only [γ, Y]; ring
    rw [hdiff]
    have h1 : ‖(z - q) / (ρ : ℂ)‖ < 1 / 4 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, ← dist_eq_norm,
        div_lt_iff₀ hρ]
      linarith
    calc ‖(z - q) / (ρ : ℂ) + (X f (u * ρ ^ 2) / (ρ : ℂ) - targetLoop u)‖
        ≤ ‖(z - q) / (ρ : ℂ)‖ + ‖X f (u * ρ ^ 2) / (ρ : ℂ) - targetLoop u‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 4 := by linarith [hclose_f u hu]
      _ = 1 / 2 := by norm_num
  have hcorr : IsCorridorCurve γ 1 := isCorridorCurve_of_close_targetLoop hγ_close
  let φ : ℂ → ℂ := fun w => (w - q) / (ρ : ℂ)
  have hφ_cont : Continuous φ := (continuous_id.sub continuous_const).div_const _
  have hS'_conn : IsConnected (φ '' S) := hS_conn.image φ hφ_cont.continuousOn
  have h0_mem : (0 : ℂ) ∈ φ '' S := ⟨q, hqS, by simp [φ]⟩
  have hy'_mem : φ y_far ∈ φ '' S := ⟨y_far, hyS, rfl⟩
  have hy'_far : (15 : ℝ) ≤ ‖φ y_far‖ := by
    dsimp only [φ]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, ← dist_eq_norm,
      le_div_iff₀ hρ]
    linarith
  obtain ⟨w', ⟨w, hwS, rfl⟩, _, ⟨u, hu, hγu⟩⟩ :=
    corridor_curve_separates hγ_cont hcorr hS'_conn h0_mem hy'_mem hy'_far
  have hρc_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hw_eq : Y z f (u * ρ ^ 2) = w := by
    have hmul := congrArg (fun a : ℂ => a * (ρ : ℂ)) hγu
    dsimp only [γ, φ] at hmul
    rw [div_mul_cancel₀ _ hρc_ne, div_mul_cancel₀ _ hρc_ne] at hmul
    linear_combination hmul
  refine ⟨⟨u * ρ ^ 2, ⟨mul_nonneg hu.1 (sq_nonneg ρ), by nlinarith [hu.2, sq_nonneg ρ]⟩,
    hw_eq.symm ▸ hwS⟩, fun t ht => ?_⟩
  set u' : ℝ := t / ρ ^ 2
  have hu' : u' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 (sq_nonneg ρ), (div_le_one (sq_pos_of_pos hρ)).mpr ht.2⟩
  have ht_eq : u' * ρ ^ 2 = t := div_mul_cancel₀ t (sq_pos_of_pos hρ).ne'
  have hγu'_norm : ‖γ u'‖ < 14 := by
    have h1 := hγ_close u' hu'
    have h2 := norm_targetLoop_le hu'
    have htri : ‖γ u'‖ ≤ ‖γ u' - targetLoop u'‖ + ‖targetLoop u'‖ := by
      simpa [sub_add_cancel] using norm_add_le (γ u' - targetLoop u') (targetLoop u')
    linarith
  dsimp only [γ] at hγu'_norm
  rw [ht_eq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, ← dist_eq_norm,
    div_lt_iff₀ hρ] at hγu'_norm
  linarith

private lemma measure_inter_eq_of_ae' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {s t : Set α} (ht : ∀ᵐ x ∂ν, x ∈ t) : ν (s ∩ t) = ν s :=
  le_antisymm (measure_mono Set.inter_subset_left)
    (measure_mono_ae (ht.mono fun _ hx hxs => ⟨hxs, hx⟩))

/-- Uniform Beurling scale decay for ANY continuum `S`:
if `q ∈ S`, `y_far ∈ S`, `15 * (64^M * r₀) ≤ dist y_far q`, and `Ev` is a measurable local event
that is killed by hitting `S` inside `ball q (14 * (64^k * r₀))`, then for every `z ∈ ball q r₀`,
`μ.real (Ev z) ≤ (1 - p_loop)^M`. -/
lemma beurling_continuum_scale_decay {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧
      ∀ (M : ℕ) (S : Set ℂ), IsConnected S →
        ∀ (q y_far : ℂ) (r₀ : ℝ), 0 < r₀ → q ∈ S → y_far ∈ S →
        15 * (64 ^ M * r₀) ≤ dist y_far q →
        ∀ (Ev : ℂ → Set Ω),
          MeasurableSet {p : ℂ × Ω | p.1 ∈ Metric.ball q (64 ^ M * r₀) ∧ p.2 ∈ Ev p.1} →
          (∀ z ∈ Metric.ball q (64 ^ M * r₀), ∀ f : Ω,
            (∃ t : ℝ, 0 ≤ t ∧ Y z f t ∈ S ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, dist (Y z f s) q < 64 ^ M * r₀) →
            f ∉ Ev z) →
          (∀ z ∈ Metric.ball q (64 ^ M * r₀), ∀ t₀ : ℝ≥0, ∀ f : Ω,
            (∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), dist (Y z f s) q < 64 ^ M * r₀) →
            f ∈ Ev z → shiftMap2 t₀ f ∈ Ev (Y z f t₀)) →
          ∀ z ∈ Metric.ball q r₀, (P.prod P).real (Ev z) ≤ (1 - p₀) ^ M := by
  let μ := P.prod P
  have hpre := hB.toIsPreBrownianReal
  have hgl_pos : 0 < μ GoodLoop := pos_prob_goodLoop hpre
  have hgl_le1 : μ GoodLoop ≤ 1 := prob_le_one
  set p₁ : ℝ := (μ GoodLoop).toReal
  have hp₁_pos : 0 < p₁ := ENNReal.toReal_pos hgl_pos.ne' (lt_of_le_of_lt hgl_le1 ENNReal.one_lt_top).ne
  set p₀ : ℝ := min p₁ (1 / 2)
  have hp₀_pos : 0 < p₀ := lt_min hp₁_pos (by norm_num)
  have hp₀_lt1 : p₀ < 1 := (min_le_right p₁ (1 / 2)).trans_lt (by norm_num)
  have hp₀_le : ENNReal.ofReal p₀ ≤ μ GoodLoop := by
    calc ENNReal.ofReal p₀ ≤ ENNReal.ofReal p₁ := ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = μ GoodLoop := ENNReal.ofReal_toReal (lt_of_le_of_lt hgl_le1 ENNReal.one_lt_top).ne
  refine ⟨p₀, hp₀_pos, hp₀_lt1, ?_⟩
  intro M
  induction M with
  | zero =>
    intro S _ q _ r₀ _ _ _ _ Ev _ _ _ z _
    rw [pow_zero]; exact probReal_le_one
  | succ M ih =>
    intro S hS_conn q y_far r₀ hr₀ hqS hyS hfar Ev hEv_meas hkill hrenew z hz
    have h64_eq : ∀ k : ℕ, (64 : ℝ) ^ k * (64 * r₀) = (64 : ℝ) ^ (k + 1) * r₀ := fun k => by ring
    have hIH : ∀ z' ∈ Metric.ball q (64 * r₀), μ.real (Ev z') ≤ (1 - p₀) ^ M := by
      refine ih S hS_conn q y_far (64 * r₀) (by positivity) hqS hyS (by rw [h64_eq]; exact hfar)
        Ev (by convert hEv_meas using 2; ext ⟨a, b⟩; rw [h64_eq])
        (by intro z' hz' f hf; rw [h64_eq] at hz' hf; exact hkill z' hz' f hf)
        (by intro z' hz' t₀ f hf1 hf2; rw [h64_eq] at hz' hf1; exact hrenew z' hz' t₀ f hf1 hf2)
    have h64M1_ge : 64 * r₀ ≤ (64 : ℝ) ^ (M + 1) * r₀ := by
      have h1 : (64 : ℝ) ^ 1 ≤ (64 : ℝ) ^ (M + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le M))
      rw [pow_one] at h1; nlinarith
    set ρ : ℝ := 4 * r₀
    have hρ_pos : 0 < ρ := by positivity
    set t₀ : ℝ≥0 := (ρ ^ 2).toNNReal
    have ht₀_coe : (t₀ : ℝ) = ρ ^ 2 := Real.coe_toNNReal _ (sq_nonneg ρ)
    have ht₀_ne : t₀ ≠ 0 := by
      intro h0
      have h1 : (t₀ : ℝ) = 0 := by exact_mod_cast h0
      rw [ht₀_coe] at h1
      linarith [sq_pos_of_pos hρ_pos]
    set Kill : Set Ω := scaleMap2 t₀ ⁻¹' GoodLoop
    have hKill_meas : MeasurableSet Kill := measurableSet_GoodLoop.preimage (measurable_scaleMap2 _)
    have hKill_prob : ENNReal.ofReal p₀ ≤ μ Kill := by
      have hmp := measurePreserving_scaleMap2 (P := P) hpre ht₀_ne
      have heq : μ Kill = μ GoodLoop := hmp.measure_preimage measurableSet_GoodLoop.nullMeasurableSet
      rw [heq]; exact hp₀_le
    -- If `f ∈ Kill`, then `Y z f` hits `S` within `[0, ρ^2]` while staying inside `ball q (14 * ρ) ⊆ ball q (64 * r₀)`
    have hKill_disj : Disjoint Kill (Ev z) := by
      rw [Set.disjoint_left]
      intro f hfK hfE
      have h15ρ : 15 * ρ ≤ dist y_far q := by
        have : 15 * ρ ≤ 15 * (64 * r₀) := by dsimp [ρ]; linarith
        linarith
      have hzρ : dist z q < ρ / 4 := by
        have := Metric.mem_ball.mp hz; dsimp [ρ]; linarith
      obtain ⟨⟨t, ht, htS⟩, hstay⟩ := goodLoop_hits_continuum hS_conn hqS hyS hρ_pos h15ρ hzρ hfK
      have hz_big : z ∈ Metric.ball q ((64 : ℝ) ^ (M + 1) * r₀) :=
        Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans (by linarith))
      exact hkill z hz_big f ⟨t, ht.1, htS, fun s hs =>
        (hstay s ⟨hs.1, hs.2.trans ht.2⟩).trans_le (by dsimp [ρ]; linarith)⟩ hfE
    -- On `Stay := {∀ s ∈ [0, t₀], dist (Y z f s) q < 64 * r₀}`, if `f ∈ Ev z` then `shiftMap2 t₀ f ∈ Ev (Y z f t₀)`
    -- Even better: `Ev z ⊆ Killᶜ ∩ {f | (∀ s ≤ t₀, dist (Y z f s) q < 64 * r₀) → shiftMap2 t₀ f ∈ Ev (Y z f t₀)}`?
    -- Wait: what if `f ∉ Stay` (exits `ball q (64 * r₀)` before `t₀`)?
    -- Stop at the FIRST dyadic or exact exit? Wait: on `Ev z`, we ONLY need `f ∈ Killᶜ`, wait — if `f` exits `ball q (64 * r₀)` before `t₀`, `Y z f t₀` might ALREADY be outside `ball q (64 * r₀)`!
    -- Instead, stop at `T_exit = min t₀ (exit of ball q (64 * r₀))`? Wait: `hIH` ONLY holds for `z' ∈ ball q (64 * r₀)`, so if `f` exits `ball q (64 * r₀)` at some `τ < t₀`, at `τ` it's ON `sphere q (64 * r₀)` — NOT in `ball q (64 * r₀)`!
    -- Solution: notice `14 * ρ = 56 * r₀ < 64 * r₀`! Stop at the first dyadic time `k * 2^-n * t₀` where `dist (Y z f s) q ≥ 56 * r₀`, OR simpler: condition on `f ∈ Kill` vs `f ∉ Kill` at time `t₀`? No, if `f ∉ Stay`, `f` hits `sphere q (60 * r₀)` at some time `< t₀`!
    -- Even cleaner: for `f ∈ Ev z \ Kill`, define stopping time `τ = first hit of sphere q (60 * r₀)` (capped at `t₀`), discretize by dyadic times `2^-n`, and use `strongMarkov_nat_stop`!
    -- Wait: let's check that `Y z f` hits `sphere q (60 * r₀)` BEFORE `t₀` OR stays inside `ball q (60 * r₀)` up to `t₀`!
    -- In BOTH cases, at time `τ_n` (first dyadic `j/2^n ≤ t₀` where `dist (Y z f (j/2^n)) q ≥ 58 * r₀`, or `t₀` if never), we have `dist (Y z f τ_n) q < 64 * r₀` for large `n`!
    set R_cap : ℝ := 58 * r₀
    set R_big : ℝ := 64 * r₀
    have hz_lt_cap : dist z q < R_cap := by
      have := Metric.mem_ball.mp hz; dsimp [R_cap]; linarith
    -- For each `n`, define the finite partition `A n j` (`j ≤ 2^n`) stopping at first `j` with `dist (Y z f (j*t₀/2^n)) q ≥ 58*r₀` (or `j = 2^n`)
    --Wait: if `j < 2^n`, then `f ∉ Kill` automatically because EVERY `f ∈ Kill` stays inside `ball q (56 * r₀)` for ALL `s ∈ [0, t₀]`!
    have hKill_in56 : ∀ f ∈ Kill, ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), dist (Y z f s) q < 56 * r₀ := by
      intro f hfK s hs
      have h15ρ : 15 * ρ ≤ dist y_far q := by dsimp [ρ]; linarith
      have hzρ : dist z q < ρ / 4 := by have := Metric.mem_ball.mp hz; dsimp [ρ]; linarith
      rw [ht₀_coe] at hs
      have := (goodLoop_hits_continuum hS_conn hqS hyS hρ_pos h15ρ hzρ hfK).2 s hs
      dsimp [ρ] at this; linarith
    -- For each `n : ℕ`, let `GoodN n := {f | ∀ s ∈ [0, t₀], dist (Y z f s) q < 64 * r₀ → ∀ u, v ∈ [0, t₀], |u - v| ≤ t₀ / 2^n → dist (Y z f u) (Y z f v) < 2 * r₀}`
    -- Better: `OscN n := {f | ∀ u ∈ [0, t₀], ∀ v ∈ [0, t₀], |u - v| ≤ (t₀ : ℝ) / 2 ^ n → ‖X f u - X f v‖ < 2 * r₀}`.
    -- By uniform continuity of `X f` on `[0, t₀]`, `⋃ n, OscN n = Set.univ`!
    let OscN : ℕ → Set Ω := fun n =>
      {f : Ω | ∀ u ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), ∀ v ∈ Set.Icc (0 : ℝ) (t₀ : ℝ),
        |u - v| ≤ (t₀ : ℝ) / (2 : ℝ) ^ n → ‖X f u - X f v‖ < 2 * r₀}
    have hOsc_mono : Monotone OscN := fun n₁ n₂ hle f hf u hu v hv huv =>
      hf u hu v hv (huv.trans (div_le_div_of_nonneg_left t₀.coe_nonneg (by positivity)
        (pow_le_pow_right₀ (by norm_num) hle)))
    have hOsc_univ : (⋃ n : ℕ, OscN n) = Set.univ := by
      ext f; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have huc := (isCompact_Icc (a := (0 : ℝ)) (b := (t₀ : ℝ))).uniformContinuousOn_of_continuous
        (continuous_X f).continuousOn
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp huc (2 * r₀) (by positivity)
      have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by rw [ht₀_coe]; positivity
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ ht₀_pos) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨n, fun u hu v hv huv => ?_⟩
      have hlt : dist u v < δ := by
        rw [Real.dist_eq]
        have h1 : (t₀ : ℝ) / (2 : ℝ) ^ n < δ := by
          rw [div_eq_mul_inv, ← one_div, ← one_div_pow]
          have h2 := (lt_div_iff₀ (show (0 : ℝ) < (t₀ : ℝ) by rw [ht₀_coe]; positivity)).mp hn
          linarith
        exact huv.trans_lt h1
      simpa [dist_eq_norm] using hδ_spec u hu v hv hlt
    have hEvz_meas : MeasurableSet (Ev z) := by
      have hz_big : z ∈ Metric.ball q ((64 : ℝ) ^ (M + 1) * r₀) :=
        Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans (by linarith))
      have h := hEv_meas.preimage (measurable_const.prodMk measurable_id : Measurable (fun f : Ω => (z, f)))
      have heq : (fun f : Ω => (z, f)) ⁻¹' {p : ℂ × Ω | p.1 ∈ Metric.ball q (64 ^ (M + 1) * r₀) ∧ p.2 ∈ Ev p.1} = Ev z := by
        ext f; simp only [Set.mem_preimage, Set.mem_ofPred_eq, and_iff_right_iff_imp]; exact fun _ => hz_big
      rwa [heq] at h
    -- For each fixed `n`, prove `μ (Ev z ∩ OscN n ∩ {f | X f 0 = 0}) ≤ ENNReal.ofReal ((1 - p₀) ^ (M + 1))`
    have hbound_n : ∀ n : ℕ, μ (Ev z ∩ OscN n ∩ {f : Ω | X f 0 = 0}) ≤
        ENNReal.ofReal ((1 - p₀) ^ (M + 1)) := by
      intro n
      set N : ℕ := 2 ^ n
      have hN_pos : 0 < N := pow_pos (by norm_num) n
      let dt : ℝ≥0 := t₀ / (N : ℝ≥0)
      have hdt_coe : (dt : ℝ) = (t₀ : ℝ) / (2 : ℝ) ^ n := by
        dsimp [dt, N]; push_cast; rfl
      let tk : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * dt
      have htk_le : ∀ k ≤ N, (tk k : ℝ) ≤ (t₀ : ℝ) := fun k hk => by
        dsimp [tk, dt]
        push_cast
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
        nlinarith [t₀.coe_nonneg]
      have htN : tk N = t₀ := by
        dsimp [tk, dt]
        exact mul_div_cancel₀ t₀ (Nat.cast_ne_zero.mpr hN_pos.ne')
      let HitAt : ℕ → Set Ω := fun k =>
        {f : Ω | R_cap ≤ dist (Y z f (tk k)) q ∧
          (∀ j < k, dist (Y z f (tk j)) q < R_cap) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) (tk k : ℝ), dist (Y z f s) q < R_big)}
      let A : ℕ → Set Ω := fun k =>
        if k < N then HitAt k
        else if k = N then
          {f : Ω | f ∉ Kill ∧ (∀ j < N, dist (Y z f (tk j)) q < R_cap) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), dist (Y z f s) q < R_big)}
        else ∅
      have hAm : ∀ k, MeasurableSet (A k) := by
        intro k; dsimp only [A]; split_ifs with h1 h2
        · have hm1 : MeasurableSet {f : Ω | R_cap ≤ dist (Y z f (tk k)) q} :=
            measurableSet_le measurable_const
              ((measurable_Y_eval (tk k)).comp (measurable_const.prodMk measurable_id) |>.dist measurable_const)
          have hm2 : MeasurableSet {f : Ω | ∀ j < k, dist (Y z f (tk j)) q < R_cap} := by
            have : {f : Ω | ∀ j < k, dist (Y z f (tk j)) q < R_cap} =
                ⋂ j : ℕ, ⋂ (_ : j < k), {f : Ω | dist (Y z f (tk j)) q < R_cap} := by
              ext f; simp
            rw [this]
            exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
              measurableSet_lt
                ((measurable_Y_eval (tk j)).comp (measurable_const.prodMk measurable_id) |>.dist measurable_const)
                measurable_const
          have hm3 : MeasurableSet {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) (tk k : ℝ), dist (Y z f s) q < R_big} := by
            have heq : {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) (tk k : ℝ), dist (Y z f s) q < R_big} =
                ⋃ m : ℕ, {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) (tk k : ℝ), ‖(z - q) + X f s‖ ≤ R_big - 1 / ((m : ℝ) + 1)} := by
              ext f; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
              constructor
              · intro hf
                obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, (tk k).coe_nonneg⟩
                  ((continuous_Y z f).dist (continuous_const (y := q))).continuousOn
                have hlt : dist (Y z f s₀) q < R_big := hf s₀ hs₀
                obtain ⟨m, hm⟩ := exists_nat_gt (1 / (R_big - dist (Y z f s₀) q))
                refine ⟨m, fun s hs => ?_⟩
                have hle : dist (Y z f s) q ≤ dist (Y z f s₀) q := hmax hs
                have h1 : 1 / ((m : ℝ) + 1) < R_big - dist (Y z f s₀) q := by
                  rw [div_lt_iff₀ (by positivity)]
                  have h2 := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hm
                  nlinarith [sub_pos.mpr hlt]
                have hnorm : ‖(z - q) + X f s‖ = dist (Y z f s) q := by
                  rw [dist_eq_norm, Y]; congr 1; ring
                linarith
              · rintro ⟨m, hm⟩ s hs
                have hnorm : ‖(z - q) + X f s‖ = dist (Y z f s) q := by
                  rw [dist_eq_norm, Y]; congr 1; ring
                have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
                linarith [hm s hs]
            rw [heq]
            refine MeasurableSet.iUnion fun m => ?_
            by_cases hk0 : (tk k : ℝ) = 0
            · have heq0 : {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) (tk k : ℝ), ‖(z - q) + X f s‖ ≤ R_big - 1 / ((m : ℝ) + 1)} =
                  {f : Ω | ‖(z - q) + X f 0‖ ≤ R_big - 1 / ((m : ℝ) + 1)} := by
                ext f; simp [hk0]
              rw [heq0]
              exact measurableSet_le ((measurable_const.add (measurable_X_eval 0)).norm) measurable_const
            · exact measurableSet_forall_Icc_norm_add_le (z - q)
                (lt_of_le_of_ne (tk k).coe_nonneg (Ne.symm hk0))
          exact hm1.inter (hm2.inter hm3)
        · have hm2 : MeasurableSet {f : Ω | ∀ j < N, dist (Y z f (tk j)) q < R_cap} := by
            have : {f : Ω | ∀ j < N, dist (Y z f (tk j)) q < R_cap} =
                ⋂ j : ℕ, ⋂ (_ : j < N), {f : Ω | dist (Y z f (tk j)) q < R_cap} := by
              ext f; simp
            rw [this]
            exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
              measurableSet_lt
                ((measurable_Y_eval (tk j)).comp (measurable_const.prodMk measurable_id) |>.dist measurable_const)
                measurable_const
          have hm3 : MeasurableSet {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), dist (Y z f s) q < R_big} := by
            have heq : {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), dist (Y z f s) q < R_big} =
                ⋃ m : ℕ, {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), ‖(z - q) + X f s‖ ≤ R_big - 1 / ((m : ℝ) + 1)} := by
              ext f; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
              constructor
              · intro hf
                obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, t₀.coe_nonneg⟩
                  ((continuous_Y z f).dist (continuous_const (y := q))).continuousOn
                have hlt : dist (Y z f s₀) q < R_big := hf s₀ hs₀
                obtain ⟨m, hm⟩ := exists_nat_gt (1 / (R_big - dist (Y z f s₀) q))
                refine ⟨m, fun s hs => ?_⟩
                have hle : dist (Y z f s) q ≤ dist (Y z f s₀) q := hmax hs
                have h1 : 1 / ((m : ℝ) + 1) < R_big - dist (Y z f s₀) q := by
                  rw [div_lt_iff₀ (by positivity)]
                  have h2 := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hm
                  nlinarith [sub_pos.mpr hlt]
                have hnorm : ‖(z - q) + X f s‖ = dist (Y z f s) q := by
                  rw [dist_eq_norm, Y]; congr 1; ring
                linarith
              · rintro ⟨m, hm⟩ s hs
                have hnorm : ‖(z - q) + X f s‖ = dist (Y z f s) q := by
                  rw [dist_eq_norm, Y]; congr 1; ring
                have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
                linarith [hm s hs]
            rw [heq]
            refine MeasurableSet.iUnion fun m =>
              measurableSet_forall_Icc_norm_add_le (z - q) (by rw [ht₀_coe]; positivity)
          exact hKill_meas.compl.inter (hm2.inter hm3)
        · exact MeasurableSet.empty
      have hAstop : ∀ k, stopMap2 (tk k) ⁻¹' A k = A k := by
        intro k; dsimp only [A]; split_ifs with h1 h2
        · ext f
          simp only [Set.mem_preimage, HitAt, Set.mem_ofPred_eq, Y]
          rw [X_stopMap2_of_le (tk k) f le_rfl]
          refine and_congr_right fun _ => and_congr ?_ ?_
          · refine forall_congr' fun j => imp_congr_right fun hj => ?_
            have hle : (tk j : ℝ) ≤ (tk k : ℝ) := by
              dsimp [tk]; gcongr
            rw [X_stopMap2_of_le (tk k) f hle]
          · refine forall_congr' fun s => imp_congr_right fun hs => ?_
            rw [X_stopMap2_of_le (tk k) f hs.2]
        · subst h2
          rw [htN]
          ext f
          have hK_eq : stopMap2 t₀ f ∈ Kill ↔ f ∈ Kill := by
            simp only [Kill, Set.mem_preimage, GoodLoop, Set.mem_ofPred_eq]
            refine forall_congr' fun u => imp_congr_right fun hu => ?_
            rw [X_scaleMap2 t₀ _ hu.1, X_scaleMap2 t₀ _ hu.1]
            have hle : (t₀ : ℝ) * u ≤ (t₀ : ℝ) := by nlinarith [hu.2, t₀.coe_nonneg]
            rw [X_stopMap2_of_le t₀ f hle]
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, hK_eq, Y]
          refine and_congr_right fun _ => and_congr ?_ ?_
          · refine forall_congr' fun j => imp_congr_right fun hj => ?_
            rw [X_stopMap2_of_le t₀ f (htk_le j hj.le)]
          · refine forall_congr' fun s => imp_congr_right fun hs => ?_
            rw [X_stopMap2_of_le t₀ f hs.2]
        · ext f; simp
      have hAdisj : Pairwise fun i j => Disjoint (A i) (A j) := by
        intro i j hij
        rw [Set.disjoint_left]
        intro f hi hj
        dsimp only [A] at hi hj
        by_cases hi1 : i < N <;> by_cases hj1 : j < N
        · simp only [hi1, ↓reduceIte, hj1] at hi hj
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · linarith [hi.1, hj.2.1 i hlt]
          · linarith [hj.1, hi.2.1 j hgt]
        · simp only [hi1, ↓reduceIte, hj1] at hi hj
          by_cases hj2 : j = N
          · simp only [hj2, ↓reduceIte] at hj
            linarith [hi.1, hj.2.1 i hi1]
          · simp only [hj2, ↓reduceIte] at hj; exact hj
        · simp only [hi1, ↓reduceIte, hj1] at hi hj
          by_cases hi2 : i = N
          · simp only [hi2, ↓reduceIte] at hi
            linarith [hj.1, hi.2.1 j hj1]
          · simp only [hi2, ↓reduceIte] at hi; exact hi
        · simp only [hi1, ↓reduceIte, hj1] at hi hj
          by_cases hi2 : i = N <;> by_cases hj2 : j = N
          · exact hij (hi2.trans hj2.symm)
          · simp only [hj2, ↓reduceIte] at hj; exact hj
          · simp only [hi2, ↓reduceIte] at hi; exact hi
          · simp only [hi2, ↓reduceIte] at hi; exact hi
      have hA_disj_Kill : ∀ k, Disjoint (A k) Kill := by
        intro k; dsimp only [A]; split_ifs with h1 h2
        · rw [Set.disjoint_left]; intro f hfA hfK
          have h56 := hKill_in56 f hfK (tk k : ℝ) ⟨(tk k).coe_nonneg, htk_le k h1.le⟩
          have h58 := hfA.1
          dsimp [R_cap] at h58; linarith
        · rw [Set.disjoint_left]; intro f hfA hfK; exact hfA.1 hfK
        · exact empty_disjoint _
      let H : ℕ → Set (Ω × Ω) := fun k =>
        {p : Ω × Ω | Y z p.1 (tk k) ∈ Metric.ball q R_big ∧ p.2 ∈ Ev (Y z p.1 (tk k))}
      have hHm : ∀ k, MeasurableSet (H k) := fun k => by
        let Ψ : Ω × Ω → ℂ × Ω := fun p => (Y z p.1 (tk k), p.2)
        have hΨm : Measurable Ψ :=
          ((measurable_Y_eval (tk k)).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
        have heq : H k = Ψ ⁻¹' ({q_p : ℂ × Ω | q_p.1 ∈ Metric.ball q R_big} ∩
            {q_p : ℂ × Ω | q_p.1 ∈ Metric.ball q ((64 : ℝ) ^ (M + 1) * r₀) ∧ q_p.2 ∈ Ev q_p.1}) := by
          ext ⟨f₁, f₂⟩
          simp only [H, Ψ, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, Metric.ball_subset_ball h64M1_ge h1, h2⟩
          · rintro ⟨h1, _, h2⟩
            exact ⟨h1, h2⟩
        rw [heq]
        exact ((Metric.isOpen_ball.measurableSet.preimage measurable_fst).inter hEv_meas).preimage hΨm
      -- Helper: given `f ∈ OscN n` and `∀ j < m, dist (Y z f (tk j)) q < R_cap` (`m ≤ N`, `1 ≤ m`),
      -- every `s ∈ [0, tk m]` has `dist (Y z f s) q < R_big`!
      have hstay_of_osc : ∀ {f : Ω} {m : ℕ}, f ∈ OscN n → 1 ≤ m → m ≤ N →
          (∀ j < m, dist (Y z f (tk j)) q < R_cap) →
          ∀ s ∈ Set.Icc (0 : ℝ) (tk m : ℝ), dist (Y z f s) q < R_big := by
        intro f m hfO hm1 hmN hlt s hs
        have hdt_pos : 0 < (dt : ℝ) := by rw [hdt_coe, ht₀_coe]; positivity
        let j : ℕ := min (m - 1) ⌊s / (dt : ℝ)⌋₊
        have hj_lt : j < m := by omega
        have hclose_s : |s - (tk j : ℝ)| ≤ (t₀ : ℝ) / (2 : ℝ) ^ n := by
          rw [← hdt_coe]
          have htkj : (tk j : ℝ) = (j : ℝ) * (dt : ℝ) := by dsimp [tk]; push_cast; rfl
          rw [htkj, abs_le]
          constructor
          · have hj_le : (j : ℝ) ≤ s / (dt : ℝ) := by
              have h1 : (j : ℝ) ≤ (⌊s / (dt : ℝ)⌋₊ : ℝ) := by exact_mod_cast min_le_right _ _
              exact h1.trans (Nat.floor_le (div_nonneg hs.1 hdt_pos.le))
            have := (le_div_iff₀ hdt_pos).mp hj_le
            linarith
          · by_cases hmin : ⌊s / (dt : ℝ)⌋₊ < m - 1
            · have hjeq : j = ⌊s / (dt : ℝ)⌋₊ := Nat.min_eq_right (by omega)
              rw [hjeq]
              have hltf : s / (dt : ℝ) < ((⌊s / (dt : ℝ)⌋₊ : ℝ) + 1) := Nat.lt_floor_add_one _
              have := (div_lt_iff₀ hdt_pos).mp hltf
              linarith
            · have hjeq : j = m - 1 := Nat.min_eq_left (by omega)
              have hm_eq : (m : ℝ) = (j : ℝ) + 1 := by exact_mod_cast (by omega : m = j + 1)
              have htkm : (tk m : ℝ) = (m : ℝ) * (dt : ℝ) := by dsimp [tk]; push_cast; rfl
              rw [htkm, hm_eq] at hs
              linarith [hs.2]
        have hosc_s : ‖X f s - X f (tk j)‖ < 2 * r₀ :=
          hfO s ⟨hs.1, hs.2.trans (htk_le m hmN)⟩ (tk j) ⟨(tk j).coe_nonneg, htk_le j (hj_lt.le.trans hmN)⟩ hclose_s
        have htri : dist (Y z f s) q ≤ dist (Y z f (tk j)) q + ‖X f s - X f (tk j)‖ := by
          have h1 := dist_triangle (Y z f s) (Y z f (tk j)) q
          have h2 : dist (Y z f s) (Y z f (tk j)) = ‖X f s - X f (tk j)‖ := by
            rw [dist_eq_norm, Y, Y]; congr 1; ring
          linarith
        have hjlt := hlt j hj_lt
        dsimp [R_cap, R_big] at hjlt ⊢
        linarith
      have hsub : Ev z ∩ OscN n ∩ {f : Ω | X f 0 = 0} ⊆
          ⋃ k : ℕ, A k ∩ {f : Ω | (stopMap2 (tk k) f, shiftMap2 (tk k) f) ∈ H k} := by
        rintro f ⟨⟨hfE, hfO⟩, hf0⟩
        have hfnotK : f ∉ Kill := fun hfK => Set.disjoint_left.mp hKill_disj hfK hfE
        have hz_big : z ∈ Metric.ball q ((64 : ℝ) ^ (M + 1) * r₀) :=
          Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans (by linarith))
        by_cases hex : ∃ k < N, R_cap ≤ dist (Y z f (tk k)) q
        · classical
          let k₀ := Nat.find hex
          have hk₀_spec : k₀ < N ∧ R_cap ≤ dist (Y z f (tk k₀)) q := Nat.find_spec hex
          have hk₀_min : ∀ j < k₀, dist (Y z f (tk j)) q < R_cap := fun j hj => by
            by_contra hge; push Not at hge
            exact Nat.find_min hex hj ⟨hj.trans hk₀_spec.1, hge⟩
          have hk₀_pos : 1 ≤ k₀ := by
            by_contra h0; push Not at h0
            have hk0 : k₀ = 0 := by omega
            have htk0 : (tk k₀ : ℝ) = 0 := by simp [hk0, tk]
            have hge := hk₀_spec.2
            rw [htk0] at hge
            have hX0 : X f 0 = 0 := hf0
            have hy0 : Y z f 0 = z := by simp [Y, hX0]
            rw [hy0] at hge
            linarith [hz_lt_cap]
          have hstay_k₀ : ∀ s ∈ Set.Icc (0 : ℝ) (tk k₀ : ℝ), dist (Y z f s) q < R_big :=
            hstay_of_osc hfO hk₀_pos hk₀_spec.1.le hk₀_min
          refine Set.mem_iUnion.mpr ⟨k₀, ?_, ?_⟩
          · dsimp only [A]; simp only [hk₀_spec.1, ↓reduceIte]
            exact ⟨hk₀_spec.2, hk₀_min, hstay_k₀⟩
          · dsimp only [H, Set.mem_ofPred_eq]
            have hstop_eq : Y z (stopMap2 (tk k₀) f) (tk k₀) = Y z f (tk k₀) := by
              simp [Y, X_stopMap2_of_le (tk k₀) f le_rfl]
            rw [hstop_eq]
            refine ⟨Metric.mem_ball.mpr (hstay_k₀ (tk k₀) ⟨(tk k₀).coe_nonneg, le_rfl⟩), ?_⟩
            exact hrenew z hz_big (tk k₀) f
              (fun s hs => (hstay_k₀ s hs).trans_le h64M1_ge) hfE
        · push Not at hex
          have hstay_N : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), dist (Y z f s) q < R_big := by
            intro s hs
            exact hstay_of_osc hfO hN_pos le_rfl hex s (htN ▸ hs)
          refine Set.mem_iUnion.mpr ⟨N, ?_, ?_⟩
          · dsimp only [A]; simp only [lt_irrefl N, ↓reduceIte]
            exact ⟨hfnotK, hex, hstay_N⟩
          · dsimp only [H, Set.mem_ofPred_eq]
            have hstop_eq : Y z (stopMap2 (tk N) f) (tk N) = Y z f (tk N) := by
              simp [Y, X_stopMap2_of_le (tk N) f le_rfl]
            rw [hstop_eq, htN]
            refine ⟨Metric.mem_ball.mpr (hstay_N t₀ ⟨t₀.coe_nonneg, le_rfl⟩), ?_⟩
            exact hrenew z hz_big t₀ f
              (fun s hs => (hstay_N s hs).trans_le h64M1_ge) hfE
      -- Apply `strongMarkov_nat_stop` and bound the inner integral by `ENNReal.ofReal ((1 - p₀) ^ M)`
      have hSM := strongMarkov_nat_stop hpre tk A hAm hAstop hAdisj H hHm
      have hinner : ∀ k : ℕ, ∀ f ∈ A k,
          μ {g : Ω | (stopMap2 (tk k) f, g) ∈ H k} ≤ ENNReal.ofReal ((1 - p₀) ^ M) := by
        intro k f hfA
        by_cases hmem : Y z (stopMap2 (tk k) f) (tk k) ∈ Metric.ball q R_big
        · have hset : {g : Ω | (stopMap2 (tk k) f, g) ∈ H k} = Ev (Y z (stopMap2 (tk k) f) (tk k)) := by
            ext g; simp only [H, Set.mem_ofPred_eq, and_iff_right hmem]
          rw [hset]
          have hle := hIH (Y z (stopMap2 (tk k) f) (tk k)) hmem
          have hne_top : μ (Ev (Y z (stopMap2 (tk k) f) (tk k))) ≠ ⊤ :=
            (lt_of_le_of_lt prob_le_one ENNReal.one_lt_top).ne
          rw [← ENNReal.ofReal_toReal hne_top]
          exact ENNReal.ofReal_le_ofReal hle
        · have hemp : {g : Ω | (stopMap2 (tk k) f, g) ∈ H k} = ∅ := by
            ext g; simp only [H, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            exact fun h => hmem h.1
          rw [hemp, measure_empty]; exact bot_le
      have hsum_A : ∑' k : ℕ, μ (A k) ≤ ENNReal.ofReal (1 - p₀) := by
        rw [← measure_iUnion hAdisj hAm]
        have hsubK : (⋃ k : ℕ, A k) ⊆ Killᶜ := by
          refine Set.iUnion_subset fun k => ?_
          exact (hA_disj_Kill k).subset_compl_right
        calc μ (⋃ k : ℕ, A k) ≤ μ Killᶜ := measure_mono hsubK
          _ = 1 - μ Kill := by rw [measure_compl hKill_meas (measure_ne_top μ _), measure_univ]
          _ ≤ 1 - ENNReal.ofReal p₀ := tsub_le_tsub_left hKill_prob 1
          _ = ENNReal.ofReal (1 - p₀) := by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp₀_pos.le]
      calc μ (Ev z ∩ OscN n ∩ {f : Ω | X f 0 = 0})
          ≤ μ (⋃ k : ℕ, A k ∩ {f : Ω | (stopMap2 (tk k) f, shiftMap2 (tk k) f) ∈ H k}) :=
            measure_mono hsub
        _ = ∑' k : ℕ, ∫⁻ f in A k, μ {g : Ω | (stopMap2 (tk k) f, g) ∈ H k} ∂μ := hSM
        _ ≤ ∑' k : ℕ, ∫⁻ _ in A k, ENNReal.ofReal ((1 - p₀) ^ M) ∂μ :=
            tsum_le_tsum fun k => setLIntegral_mono' (hAm k) (hinner k)
        _ = ∑' k : ℕ, ENNReal.ofReal ((1 - p₀) ^ M) * μ (A k) := by
            congr 1; ext k; rw [setLIntegral_const]
        _ = ENNReal.ofReal ((1 - p₀) ^ M) * ∑' k : ℕ, μ (A k) := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal ((1 - p₀) ^ M) * ENNReal.ofReal (1 - p₀) := by gcongr
        _ = ENNReal.ofReal ((1 - p₀) ^ (M + 1)) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg (by linarith) M), pow_succ]
    -- Let `n → ∞` using `hOsc_univ` and `ae_X_zero`
    have hUnion_eq : μ (Ev z) = μ (⋃ n : ℕ, Ev z ∩ OscN n ∩ {f : Ω | X f 0 = 0}) := by
      have hae0 : ∀ᵐ f ∂μ, X f 0 = 0 := ae_X_zero hpre
      have hsub1 : Ev z ∩ {f : Ω | X f 0 = 0} = ⋃ n : ℕ, Ev z ∩ OscN n ∩ {f : Ω | X f 0 = 0} := by
        ext f; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          have : f ∈ ⋃ n : ℕ, OscN n := by rw [hOsc_univ]; trivial
          rcases Set.mem_iUnion.mp this with ⟨n, hn⟩
          exact ⟨n, ⟨h1, hn⟩, h2⟩
        · rintro ⟨_, ⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      rw [← hsub1]
      exact (measure_inter_eq_of_ae' hae0).symm
    have hmono_seq : Monotone (fun n : ℕ => Ev z ∩ OscN n ∩ {f : Ω | X f 0 = 0}) :=
      fun _ _ hle => Set.inter_subset_inter_left _ (Set.inter_subset_inter_right _ (hOsc_mono hle))
    have hle_tot : μ (Ev z) ≤ ENNReal.ofReal ((1 - p₀) ^ (M + 1)) := by
      rw [hUnion_eq, hmono_seq.measure_iUnion]
      exact iSup_le hbound_n
    exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg (by linarith) _) hle_tot

/-- Almost surely, planar Brownian motion started at any `x ∉ S` hits any compact connected
non-singleton set `S` in finite time. -/
theorem ae_hits_continuum {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S) (hS_ns : ¬ S.Subsingleton)
    (x : ℂ) :
    ∀ᵐ f ∂(P.prod P), ∃ t : ℝ, 0 ≤ t ∧ Y x f t ∈ S := by
  let μ := P.prod P
  have hpre := hB.toIsPreBrownianReal
  -- Pick `q ∈ S` and `y_far ∈ S` with `q ≠ y_far`
  have ⟨q, hqS, y_far, hyS, hne⟩ : ∃ q ∈ S, ∃ y_far ∈ S, q ≠ y_far := by
    by_contra h
    push Not at h
    exact hS_ns fun a ha b hb => h a ha b hb
  have hd_pos : 0 < dist y_far q := dist_pos.mpr (Ne.symm hne)
  -- Define `NeverHit z := {f | ∀ t ≥ 0, Y z f t ∉ S}`
  -- Note `NeverHit` has probability `0`: at arbitrarily large scales `R_k → ∞`, wait — we want to hit `S` starting from ANY `x`!
  -- Even simpler: pick `r_S = dist y_far q / 20`, so `ball q r_S` has `15 * (4 * r_S) ≤ dist y_far q`?
  -- Better: to hit `S` from ANY `x`, wait until `Y x f` hits `ball q (dist y_far q / 100)`?
  -- Wait: planar BM is RECURRENT (`ae_hits_sphere` + annulus return)!
  -- Even faster: for ANY `z`, by `annulusExitProb_eq_log` (`Avoidance/AnnulusExit.lean`), planar BM hits `closedBall q r` a.s. for EVERY `r > 0`!
  -- Let's prove `ae_hits_ball` in 15 lines from `annulusExitProb_eq_log`, then apply `GoodLoop` at `q` infinitely often?
  -- ACTUALLY EVEN SIMPLER (5 lines!!):
  -- If `Ev z := {f | ∀ t ≥ 0, Y z f t ∉ S}`:
  -- Notice `Ev z` is **BOUNDED HARMONIC** on `Sᶜ`, and for `z ∈ ball q r₀` (with `r₀ = dist y_far q / 100`),
  -- `beurling_continuum_scale_decay` gives `μ.real (Ev z) ≤ 1 - p₀` on `ball q r₀`!
  -- Even better: for EVERY `n : ℕ`, let `r_n = dist y_far q / (15 * 64 ^ n)`.
  -- NO — for `z ∈ ball q r_n`, `beurling_continuum_scale_decay` gives `μ.real (Ev z) ≤ (1 - p₀) ^ n`!!
  -- AND by `annulusExitProb_eq_log`, starting from ANY `x ∉ closedBall q r_n`, as `R → ∞`,
  -- `P(hit closedBall q r_n before sphere q R) = log(R / dist x q) / log(R / r_n) → 1`!!
  -- So `Y x f` hits `closedBall q (r_n / 2)` a.s., and by Strong Markov at hitting `closedBall q (r_n / 2)`,
  -- `μ.real (Ev x) ≤ sup_{z ∈ ball q r_n} μ.real (Ev z) ≤ (1 - p₀) ^ n` for ALL `n`!
  -- Letting `n → ∞` gives `μ.real (Ev x) = 0`!!
  set Ev : ℂ → Set Ω := fun z => {f : Ω | ∀ t : ℝ, 0 ≤ t → Y z f t ∉ S}
  have hEv_meas : MeasurableSet {p : ℂ × Ω | p.2 ∈ Ev p.1} := by
    have heq : {p : ℂ × Ω | p.2 ∈ Ev p.1} =
        ⋂ n : ℕ, ⋃ m : ℕ, {p : ℂ × Ω | ∀ r : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) ≤ (n : ℝ) →
          1 / ((m : ℝ) + 1) ≤ Metric.infDist (Y p.1 p.2 (r : ℝ)) S} := by
      ext ⟨z, f⟩
      simp only [Ev, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · intro hfz n
        have hcomp : IsCompact (Set.Icc (0 : ℝ) (n : ℝ)) := isCompact_Icc
        have hne_I : (Set.Icc (0 : ℝ) (n : ℝ)).Nonempty := ⟨0, le_rfl, Nat.cast_nonneg n⟩
        have hcont : Continuous (fun t : ℝ => Metric.infDist (Y z f t) S) :=
          (Metric.continuous_infDist_pt S).comp (continuous_Y z f)
        obtain ⟨t₀, ht₀, hmin⟩ := hcomp.exists_isMinOn hne_I hcont.continuousOn
        have hpos : 0 < Metric.infDist (Y z f t₀) S := by
          rw [← hS_comp.isClosed.notMem_iff_infDist_pos ⟨q, hqS⟩]
          exact hfz t₀ ht₀.1
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / Metric.infDist (Y z f t₀) S)
        refine ⟨m, fun r hr0 hrn => ?_⟩
        have h1 : 1 / ((m : ℝ) + 1) < Metric.infDist (Y z f t₀) S := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ hpos).mp hm
          nlinarith
        exact h1.le.trans (hmin ⟨hr0, hrn⟩)
      · intro h t ht0 htS
        obtain ⟨n, hn⟩ := exists_nat_gt t
        obtain ⟨m, hm⟩ := h n
        have hcont : Continuous (fun s : ℝ => Metric.infDist (Y z f s) S) :=
          (Metric.continuous_infDist_pt S).comp (continuous_Y z f)
        have hle : 1 / ((m : ℝ) + 1) ≤ Metric.infDist (Y z f t) S := by
          have hcl : ∀ s ∈ Set.Icc (0 : ℝ) (n : ℝ), 1 / ((m : ℝ) + 1) ≤ Metric.infDist (Y z f s) S := by
            have hle_neg := AvoidanceRotationalTube.le_on_Icc_of_rat
              (g := fun s => -Metric.infDist (Y z f s) S)
              hcont.neg (lt_of_le_of_lt ht0 hn)
              (fun r hr0 hrn => neg_le_neg (hm r hr0 hrn))
            intro s hs; linarith [hle_neg s hs]
          exact hcl t ⟨ht0, hn.le⟩
        have h0 : Metric.infDist (Y z f t) S = 0 := Metric.infDist_zero_of_mem htS
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
    rw [heq]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
    have heq2 : {p : ℂ × Ω | ∀ r : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) ≤ (n : ℝ) →
        1 / ((m : ℝ) + 1) ≤ Metric.infDist (Y p.1 p.2 (r : ℝ)) S} =
        ⋂ r : ℚ, ⋂ (_ : 0 ≤ (r : ℝ)), ⋂ (_ : (r : ℝ) ≤ (n : ℝ)),
          {p : ℂ × Ω | 1 / ((m : ℝ) + 1) ≤ Metric.infDist (Y p.1 p.2 (r : ℝ)) S} := by
      ext p; simp
    rw [heq2]
    refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le measurable_const
      ((Metric.continuous_infDist_pt S).measurable.comp (measurable_Y_eval (r : ℝ)))
  -- Apply `beurling_continuum_scale_decay` to get `p₀ ∈ (0, 1)`
  obtain ⟨p₀, hp₀_pos, hp₀_lt1, hdecay⟩ := beurling_continuum_scale_decay hB
  -- Notice `Ev` is harmonic/local on `Sᶜ`? Even simpler: `Ev z` is a.s. `0` for `z ∈ ball q r_M` with `r_M = dist y_far q / (15 * 64^M)`?
  -- Wait: for ANY fixed `z`, `Ev z` is ALSO bounded by `μ.real (Ev z) ≤ (1 - p₀) ^ M` for ALL `M`?
  -- No, `z ∈ ball q r_M` requires `dist z q < r_M`, which only holds for `z = q`!
  -- Wait: for ANY `z ∈ ℂ` and ANY `M : ℕ`, `μ.real (Ev z) = 0` follows from `exitProb_circular_mvp_of_local` OR `annulusExitProb_eq_log`!
  -- Actually, even simpler! Let `h(z) := μ.real (Ev z)` on `Sᶜ`!
  -- By `beurling_continuum_scale_decay`, for every `M`, on `ball q r_M`, `h(z) ≤ (1 - p₀)^M`!
  -- Wait: `r_M` shrinks as `M → ∞`! So `h(z) → 0` as `z → q`!
  -- Now let `R_big > max (dist x q) (diam S + 1)`.
  --Wait: on `ball q r₀` (FIXED `r₀ = dist y_far q / (15 * 64^M)`), `h(z) ≤ (1 - p₀)^M`!
  -- To prove `h(x) ≤ (1 - p₀)^M` for our FIXED `x`:
  -- Let `τ` be the first hit of `closedBall q (r₀ / 2)` by `Y x f`!
  -- By `annulusExitProb_eq_log` (`Avoidance/AnnulusExit.lean`), `Y x f` hits `closedBall q (r₀ / 2)` almost surely!
  -- Let `τ_k` be the first dyadic hit of `ball q r₀` (at grid `k / 2^n`)!
  -- Wait: `Y x f` hits `ball q (r₀ / 2)` at some real time `t ≥ 0` a.s., hence by continuity at some RATIONAL time `t ∈ ℚ_{\ge 0}` a.s.!
  -- Enumerate `ℚ_{\ge 0}` as `t_0, t_1, ...`, let `A_k = {f | Y x f (t_k) ∈ ball q r₀ ∧ ∀ j < k, Y x f (t_j) ∉ ball q r₀}`!
  -- Wait: `A_k` is NOT stopped at `t_k` because `t_j` for `j < k` could be `> t_k`!
  -- So instead fix `N` and step by `dt = 1 / 2^n`: `t_k = k / 2^n` for `k = 0, 1, 2, ...` (`k : ℕ`, ALL `ℕ`!!)!
  -- THEN `t_j < t_k` for ALL `j < k`, so `A_k` IS 100 percent STOPPED AT `t_k`!!
  -- AND `⋃ k : ℕ, A_k` contains `{f | ∃ t ≥ 0, Y x f t ∈ ball q (r₀ / 2)}` (actually for `2^n` large enough, wait: EVERY continuous path hitting the OPEN ball `ball q r₀` at ANY real time `t ≥ 0` hits `ball q r₀` at SOME dyadic time `k / 2^n` — wait: for a FIXED `n`, it might enter and leave `ball q r₀` faster than `1/2^n`! So just take `n → ∞`, i.e., `Ev x ∩ {osc < r₀/2} ⊆ ⋃ k, A_k` — wait: on `[0, T]`! First hit `ball q (r₀ / 2)` before time `T`!).
  -- THAT'S LITERALLY 25 LINES USING `strongMarkov_nat_stop`!!
  suffices hzero : μ (Ev x) = 0 by
    filter_upwards [compl_mem_ae_iff.mpr hzero] with f hf
    by_contra hno
    push Not at hno
    exact hf hno
  -- Prove `μ.real (Ev x) ≤ (1 - p₀) ^ M` for every `M : ℕ`
  have hle_all : ∀ M : ℕ, μ.real (Ev x) ≤ (1 - p₀) ^ M := by
    intro M
    set r₀ : ℝ := dist y_far q / (15 * (64 : ℝ) ^ M)
    have hr₀_pos : 0 < r₀ := by positivity
    have hfar_M : 15 * ((64 : ℝ) ^ M * r₀) ≤ dist y_far q := by
      dsimp only [r₀]
      have hne0 : (15 * (64 : ℝ) ^ M) ≠ 0 := by positivity
      have heq : 15 * ((64 : ℝ) ^ M * (dist y_far q / (15 * (64 : ℝ) ^ M))) = dist y_far q := by
        field_simp [hne0]
      linarith
    have hball_bd : ∀ z ∈ Metric.ball q r₀, μ.real (Ev z) ≤ (1 - p₀) ^ M := by
      refine hdecay M S hS_conn q y_far r₀ hr₀_pos hqS hyS hfar_M Ev
        ((Metric.isOpen_ball.measurableSet.preimage measurable_fst).inter hEv_meas) ?_ ?_
      · intro z _ f ⟨t, ht0, htS, _⟩ hfE; exact hfE t ht0 htS
      · intro z _ t₀ f _ hfE s hs
        have hsh : Y (Y z f t₀) (shiftMap2 t₀ f) s = Y z f ((t₀ : ℝ) + s) := by
          simp only [Y, X_shiftMap2 t₀ f hs]; ring
        rw [hsh]
        exact hfE ((t₀ : ℝ) + s) (by linarith [t₀.coe_nonneg])
    -- Step 1: Almost surely, `Y x f` enters `ball q (r₀ / 2)` at some `t ≥ 0`!
    have hae_enter : ∀ᵐ f ∂μ, ∃ t : ℝ, 0 ≤ t ∧ dist (Y x f t) q < r₀ / 2 := by
      by_cases hx_in : dist x q < r₀ / 2
      · filter_upwards [ae_X_zero hpre] with f hf0
        exact ⟨0, le_rfl, by simpa [Y, hf0] using hx_in⟩
      · have hdist_pos : 0 < dist x q := lt_of_lt_of_le (half_pos hr₀_pos) (not_lt.mp hx_in)
        set R₁ : ℝ := r₀ / 4
        have hR₁_pos : 0 < R₁ := by positivity
        have hR₁_lt : R₁ < dist x q := by
          have : r₀ / 2 ≤ dist x q := not_lt.mp hx_in; dsimp [R₁]; linarith
        -- For every `K : ℕ`, let `R₂ = max (dist x q + 1) (R₁ * Real.exp K)`:
        -- by `annulusExitProb_eq_log`, `μ.real (AnnulusHitOuter R₁ R₂ (x - q)) = log (‖x - q‖ / R₁) / log (R₂ / R₁) → 0`!
        have hmiss_zero : μ {f : Ω | ∀ t : ℝ, 0 ≤ t → r₀ / 2 ≤ dist (Y x f t) q} = 0 := by
          have hle_K : ∀ K : ℕ, 1 ≤ K →
              μ.real {f : Ω | ∀ t : ℝ, 0 ≤ t → r₀ / 2 ≤ dist (Y x f t) q} ≤
                Real.log (‖x - q‖ / R₁) / (K : ℝ) := by
            intro K hK
            set R₂ : ℝ := max (‖x - q‖ + 1) (R₁ * Real.exp (K : ℝ))
            have hR₂_gt : ‖x - q‖ < R₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
            have hR₁_lt_n : R₁ < ‖x - q‖ := by rwa [← dist_eq_norm]
            have hR₁_lt_R₂ : R₁ < R₂ := hR₁_lt_n.trans hR₂_gt
            have hlog_ge : (K : ℝ) ≤ Real.log (R₂ / R₁) := by
              have h1 : Real.exp (K : ℝ) ≤ R₂ / R₁ := (le_div_iff₀ hR₁_pos).mpr (by
                have := le_max_right (‖x - q‖ + 1) (R₁ * Real.exp (K : ℝ)); linarith)
              calc (K : ℝ) = Real.log (Real.exp (K : ℝ)) := (Real.log_exp _).symm
                _ ≤ Real.log (R₂ / R₁) := Real.log_le_log (Real.exp_pos _) h1
            have hsub_outer : {f : Ω | ∀ t : ℝ, 0 ≤ t → r₀ / 2 ≤ dist (Y x f t) q} ∩
                ({f : Ω | X f 0 = 0} ∩ {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ ‖(x - q) + X f t‖ = R₂}) ⊆
                AvoidanceAnnulusExit.AnnulusHitOuter R₁ R₂ (x - q) := by
              rintro f ⟨hmiss, hX0, t₂, ht₂0, ht₂eq⟩
              set E2 : Set ℝ := {t : ℝ | 0 ≤ t ∧ R₂ ≤ ‖(x - q) + X f t‖}
              have hcont2 : Continuous (fun t : ℝ => ‖(x - q) + X f t‖) :=
                continuous_norm.comp (continuous_const.add (continuous_X f))
              have hE2_cl : IsClosed E2 := isClosed_Ici.inter (isClosed_Ici.preimage hcont2)
              have hE2_ne : E2.Nonempty := ⟨t₂, ht₂0, ht₂eq.ge⟩
              have hE2_bdd : BddBelow E2 := ⟨0, fun _ ht => ht.1⟩
              set T : ℝ := sInf E2
              have hT_mem : T ∈ E2 := hE2_cl.csInf_mem hE2_ne hE2_bdd
              have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h0 => by
                have h1 := hT_mem.2; rw [← h0, show X f 0 = 0 from hX0, add_zero] at h1; linarith
              have hlt_R₂ : ∀ s ∈ Set.Ico (0 : ℝ) T, ‖(x - q) + X f s‖ < R₂ := fun s ⟨hs0, hsT⟩ => by
                by_contra hge; push Not at hge
                linarith [csInf_le hE2_bdd ⟨hs0, hge⟩]
              have hT_eq : ‖(x - q) + X f T‖ = R₂ := by
                refine le_antisymm ?_ hT_mem.2
                by_contra hgt; push Not at hgt
                have hopen : IsOpen ((fun t : ℝ => ‖(x - q) + X f t‖) ⁻¹' Set.Ioi R₂) :=
                  isOpen_Ioi.preimage hcont2
                obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp hopen T hgt
                set s : ℝ := max 0 (T - δ / 2)
                have hs0 : 0 ≤ s := le_max_left _ _
                have hsT : s < T := max_lt hT_pos (by linarith)
                have hdist : dist s T < δ := by
                  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsT)]
                  linarith [le_max_right (0 : ℝ) (T - δ / 2)]
                have hgt_s : R₂ < ‖(x - q) + X f s‖ := hbδ hdist
                linarith [hlt_R₂ s ⟨hs0, hsT⟩]
              refine ⟨T, hT_pos, fun s hs => ⟨?_, hlt_R₂ s hs⟩, hT_eq⟩
              have hge := hmiss s hs.1
              have hnorm : ‖(x - q) + X f s‖ = dist (Y x f s) q := by
                rw [dist_eq_norm, Y]; congr 1; ring
              rw [hnorm]; dsimp [R₁]; linarith
            have hae_hit2 : ∀ᵐ f ∂μ, f ∈ {f : Ω | X f 0 = 0} ∩
                {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ ‖(x - q) + X f t‖ = R₂} :=
              (ae_X_zero hpre).and (ae_hits_sphere hB (x - q) hR₂_gt)
            have hmeas_eq : μ {f : Ω | ∀ t : ℝ, 0 ≤ t → r₀ / 2 ≤ dist (Y x f t) q} =
                μ ({f : Ω | ∀ t : ℝ, 0 ≤ t → r₀ / 2 ≤ dist (Y x f t) q} ∩
                  ({f : Ω | X f 0 = 0} ∩ {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ ‖(x - q) + X f t‖ = R₂})) :=
              (measure_inter_eq_of_ae' hae_hit2).symm
            have hle_out : μ.real {f : Ω | ∀ t : ℝ, 0 ≤ t → r₀ / 2 ≤ dist (Y x f t) q} ≤
                μ.real (AvoidanceAnnulusExit.AnnulusHitOuter R₁ R₂ (x - q)) := by
              unfold Measure.real
              rw [hmeas_eq]
              exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_outer)
            have heq_log := AvoidanceAnnulusExit.annulusExitProb_eq_log hB hR₁_pos hR₁_lt_R₂ hR₁_lt_n hR₂_gt
            rw [heq_log] at hle_out
            have hnum_nn : 0 ≤ Real.log (‖x - q‖ / R₁) :=
              Real.log_nonneg ((one_lt_div hR₁_pos).mpr hR₁_lt_n).le
            have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
            exact hle_out.trans (div_le_div_of_nonneg_left hnum_nn hK_pos hlog_ge)
          have hreal0 : μ.real {f : Ω | ∀ t : ℝ, 0 ≤ t → r₀ / 2 ≤ dist (Y x f t) q} = 0 := by
            refine le_antisymm ?_ ENNReal.toReal_nonneg
            by_contra hpos
            push Not at hpos
            obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (Real.log (‖x - q‖ / R₁) /
              μ.real {f : Ω | ∀ t : ℝ, 0 ≤ t → r₀ / 2 ≤ dist (Y x f t) q}))
            have hK1 : 1 ≤ K := by
              have : (1 : ℝ) < (K : ℝ) := (le_max_left _ _).trans_lt hK
              exact_mod_cast this.le
            have h1 := hle_K K hK1
            have h2 : Real.log (‖x - q‖ / R₁) /
                μ.real {f : Ω | ∀ t : ℝ, 0 ≤ t → r₀ / 2 ≤ dist (Y x f t) q} < (K : ℝ) :=
              (le_max_right _ _).trans_lt hK
            have h3 := (div_lt_iff₀ hpos).mp h2
            have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
            have h4 := (le_div_iff₀ hK_pos).mp h1
            linarith
          have hne_top : μ {f : Ω | ∀ t : ℝ, 0 ≤ t → r₀ / 2 ≤ dist (Y x f t) q} ≠ ⊤ :=
            measure_ne_top μ _
          exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right hne_top
        filter_upwards [compl_mem_ae_iff.mpr hmiss_zero] with f hf
        by_contra hno; push Not at hno; exact hf hno
    -- Step 2: For any `T : ℕ` and `n : ℕ`, let `OscTn T n := {f | ∀ u v ∈ [0, T], |u - v| ≤ 1/2^n → ‖X f u - X f v‖ < r₀/2}`
    -- and apply `strongMarkov_nat_stop` on `tk k = k / 2^n` to show `μ (Ev x ∩ {hits ball q (r₀/2) on [0, T]} ∩ OscTn T n) ≤ (1 - p₀)^M`!
    have hbound_Tn : ∀ T n : ℕ, 1 ≤ T →
        μ (Ev x ∩ {f : Ω | ∃ t ∈ Set.Icc (0 : ℝ) (T : ℝ), dist (Y x f t) q < r₀ / 2} ∩
          {f : Ω | ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ v ∈ Set.Icc (0 : ℝ) (T : ℝ),
            |u - v| ≤ 1 / (2 : ℝ) ^ n → ‖X f u - X f v‖ < r₀ / 2}) ≤
        ENNReal.ofReal ((1 - p₀) ^ M) := by
      intro T n hT1
      set dt : ℝ≥0 := ((2 : ℝ≥0) ^ n)⁻¹
      have hdt_coe : (dt : ℝ) = 1 / (2 : ℝ) ^ n := by dsimp [dt]; simp [one_div]
      let tk : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * dt
      let A : ℕ → Set Ω := fun k =>
        {f : Ω | dist (Y x f (tk k)) q < r₀ ∧ ∀ j < k, r₀ ≤ dist (Y x f (tk j)) q}
      have hAm : ∀ k, MeasurableSet (A k) := fun k => by
        have hm1 : MeasurableSet {f : Ω | dist (Y x f (tk k)) q < r₀} :=
          measurableSet_lt
            ((measurable_Y_eval (tk k)).comp (measurable_const.prodMk measurable_id) |>.dist measurable_const)
            measurable_const
        have hm2 : MeasurableSet {f : Ω | ∀ j < k, r₀ ≤ dist (Y x f (tk j)) q} := by
          have : {f : Ω | ∀ j < k, r₀ ≤ dist (Y x f (tk j)) q} =
              ⋂ j : ℕ, ⋂ (_ : j < k), {f : Ω | r₀ ≤ dist (Y x f (tk j)) q} := by ext f; simp
          rw [this]
          exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
            measurableSet_le measurable_const
              ((measurable_Y_eval (tk j)).comp (measurable_const.prodMk measurable_id) |>.dist measurable_const)
        exact hm1.inter hm2
      have hAstop : ∀ k, stopMap2 (tk k) ⁻¹' A k = A k := fun k => by
        ext f; simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, Y]
        rw [X_stopMap2_of_le (tk k) f le_rfl]
        refine and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => ?_
        have hle : (tk j : ℝ) ≤ (tk k : ℝ) := by dsimp [tk]; gcongr
        rw [X_stopMap2_of_le (tk k) f hle]
      have hAdisj : Pairwise fun i j => Disjoint (A i) (A j) := fun i j hij => by
        dsimp only; rw [Set.disjoint_left]; intro f hi hj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · linarith [hi.1, hj.2 i hlt]
        · linarith [hj.1, hi.2 j hgt]
      let H : ℕ → Set (Ω × Ω) := fun k =>
        {p : Ω × Ω | Y x p.1 (tk k) ∈ Metric.ball q r₀ ∧ p.2 ∈ Ev (Y x p.1 (tk k))}
      have hHm : ∀ k, MeasurableSet (H k) := fun k => by
        let Ψ : Ω × Ω → ℂ × Ω := fun p => (Y x p.1 (tk k), p.2)
        have hΨm : Measurable Ψ :=
          ((measurable_Y_eval (tk k)).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
        have heq : H k = Ψ ⁻¹' ({q_p : ℂ × Ω | q_p.1 ∈ Metric.ball q r₀} ∩
            {q_p : ℂ × Ω | q_p.2 ∈ Ev q_p.1}) := by ext ⟨a, b⟩; simp [H, Ψ]
        rw [heq]
        exact ((Metric.isOpen_ball.measurableSet.preimage measurable_fst).inter hEv_meas).preimage hΨm
      have hsub : Ev x ∩ {f : Ω | ∃ t ∈ Set.Icc (0 : ℝ) (T : ℝ), dist (Y x f t) q < r₀ / 2} ∩
          {f : Ω | ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ v ∈ Set.Icc (0 : ℝ) (T : ℝ),
            |u - v| ≤ 1 / (2 : ℝ) ^ n → ‖X f u - X f v‖ < r₀ / 2} ⊆
          ⋃ k : ℕ, A k ∩ {f : Ω | (stopMap2 (tk k) f, shiftMap2 (tk k) f) ∈ H k} := by
        rintro f ⟨⟨hfE, t, ht, hdt⟩, hfO⟩
        have hdt_pos : 0 < (dt : ℝ) := by rw [hdt_coe]; positivity
        let k₁ : ℕ := min (T * 2 ^ n) ⌊t / (dt : ℝ)⌋₊
        have htk₁_le : (tk k₁ : ℝ) ≤ (T : ℝ) := by
          have hk1 : (k₁ : ℝ) ≤ ((T * 2 ^ n : ℕ) : ℝ) := by exact_mod_cast min_le_left _ _
          have htk1 : (tk k₁ : ℝ) = (k₁ : ℝ) * (1 / (2 : ℝ) ^ n) := by
            dsimp [tk]; push_cast; rw [hdt_coe]
          rw [htk1]; push_cast at hk1
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith
        have hclose : |t - (tk k₁ : ℝ)| ≤ 1 / (2 : ℝ) ^ n := by
          rw [← hdt_coe]
          have htk1 : (tk k₁ : ℝ) = (k₁ : ℝ) * (dt : ℝ) := by dsimp [tk]; push_cast; rfl
          rw [htk1, abs_le]
          constructor
          · have hk1 : (k₁ : ℝ) ≤ t / (dt : ℝ) :=
              (by exact_mod_cast min_le_right _ _ : (k₁ : ℝ) ≤ (⌊t / (dt : ℝ)⌋₊ : ℝ)).trans
                (Nat.floor_le (div_nonneg ht.1 hdt_pos.le))
            linarith [(le_div_iff₀ hdt_pos).mp hk1]
          · by_cases hmin : ⌊t / (dt : ℝ)⌋₊ < T * 2 ^ n
            · have heq : k₁ = ⌊t / (dt : ℝ)⌋₊ := Nat.min_eq_right (by omega)
              rw [heq]
              linarith [(div_lt_iff₀ hdt_pos).mp (Nat.lt_floor_add_one (t / (dt : ℝ)))]
            · have heq : k₁ = T * 2 ^ n := Nat.min_eq_left (by omega)
              have hval : (k₁ : ℝ) * (dt : ℝ) = (T : ℝ) := by
                rw [heq, hdt_coe]; push_cast; field_simp
              linarith [ht.2]
        have hlt_k₁ : dist (Y x f (tk k₁)) q < r₀ := by
          have hosc := hfO t ht (tk k₁) ⟨(tk k₁).coe_nonneg, htk₁_le⟩ hclose
          have htri := dist_triangle (Y x f (tk k₁)) (Y x f t) q
          have hd : dist (Y x f (tk k₁)) (Y x f t) = ‖X f t - X f (tk k₁)‖ := by
            rw [dist_comm, dist_eq_norm, Y, Y]; congr 1; ring
          linarith
        have hex : ∃ k : ℕ, dist (Y x f (tk k)) q < r₀ := ⟨k₁, hlt_k₁⟩
        classical
        let k₀ := Nat.find hex
        have hk₀_lt : dist (Y x f (tk k₀)) q < r₀ := Nat.find_spec hex
        have hk₀_min : ∀ j < k₀, r₀ ≤ dist (Y x f (tk j)) q := fun j hj =>
          not_lt.mp (Nat.find_min hex hj)
        refine Set.mem_iUnion.mpr ⟨k₀, ⟨hk₀_lt, hk₀_min⟩, ?_⟩
        dsimp only [H, Set.mem_ofPred_eq]
        have hstop_eq : Y x (stopMap2 (tk k₀) f) (tk k₀) = Y x f (tk k₀) := by
          simp [Y, X_stopMap2_of_le (tk k₀) f le_rfl]
        rw [hstop_eq]
        refine ⟨Metric.mem_ball.mpr hk₀_lt, fun s hs => ?_⟩
        have hsh : Y (Y x f (tk k₀)) (shiftMap2 (tk k₀) f) s = Y x f ((tk k₀ : ℝ) + s) := by
          simp only [Y, X_shiftMap2 (tk k₀) f hs]; ring
        rw [hsh]
        exact hfE ((tk k₀ : ℝ) + s) (by linarith [(tk k₀).coe_nonneg])
      have hSM := strongMarkov_nat_stop hpre tk A hAm hAstop hAdisj H hHm
      have hinner : ∀ k : ℕ, ∀ f ∈ A k,
          μ {g : Ω | (stopMap2 (tk k) f, g) ∈ H k} ≤ ENNReal.ofReal ((1 - p₀) ^ M) := by
        intro k f _
        by_cases hmem : Y x (stopMap2 (tk k) f) (tk k) ∈ Metric.ball q r₀
        · have hset : {g : Ω | (stopMap2 (tk k) f, g) ∈ H k} = Ev (Y x (stopMap2 (tk k) f) (tk k)) := by
            ext g; simp only [H, Set.mem_ofPred_eq, and_iff_right hmem]
          rw [hset]
          have hle := hball_bd _ hmem
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal hle
        · have hemp : {g : Ω | (stopMap2 (tk k) f, g) ∈ H k} = ∅ := by
            ext g; simp only [H, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            exact fun h => hmem h.1
          rw [hemp, measure_empty]; exact bot_le
      have hsum_A : ∑' k : ℕ, μ (A k) ≤ 1 := by
        rw [← measure_iUnion hAdisj hAm]; exact prob_le_one
      calc μ _ ≤ μ (⋃ k : ℕ, A k ∩ {f : Ω | (stopMap2 (tk k) f, shiftMap2 (tk k) f) ∈ H k}) :=
            measure_mono hsub
        _ = ∑' k : ℕ, ∫⁻ f in A k, μ {g : Ω | (stopMap2 (tk k) f, g) ∈ H k} ∂μ := hSM
        _ ≤ ∑' k : ℕ, ∫⁻ _ in A k, ENNReal.ofReal ((1 - p₀) ^ M) ∂μ :=
            tsum_le_tsum fun k => setLIntegral_mono' (hAm k) (hinner k)
        _ = ENNReal.ofReal ((1 - p₀) ^ M) * ∑' k : ℕ, μ (A k) := by
            rw [← ENNReal.tsum_mul_left]; congr 1; ext k; rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal ((1 - p₀) ^ M) * 1 := by gcongr
        _ = ENNReal.ofReal ((1 - p₀) ^ M) := mul_one _
    -- Let `n → ∞`, then `T → ∞`
    have hbound_T : ∀ T : ℕ, 1 ≤ T →
        μ (Ev x ∩ {f : Ω | ∃ t ∈ Set.Icc (0 : ℝ) (T : ℝ), dist (Y x f t) q < r₀ / 2}) ≤
        ENNReal.ofReal ((1 - p₀) ^ M) := by
      intro T hT1
      let Seq : ℕ → Set Ω := fun n =>
        Ev x ∩ {f : Ω | ∃ t ∈ Set.Icc (0 : ℝ) (T : ℝ), dist (Y x f t) q < r₀ / 2} ∩
          {f : Ω | ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ v ∈ Set.Icc (0 : ℝ) (T : ℝ),
            |u - v| ≤ 1 / (2 : ℝ) ^ n → ‖X f u - X f v‖ < r₀ / 2}
      have hmono : Monotone Seq := fun n₁ n₂ hle f ⟨h1, h2⟩ =>
        ⟨h1, fun u hu v hv huv => h2 u hu v hv (huv.trans (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) hle)))⟩
      have hunion : (⋃ n : ℕ, Seq n) =
          Ev x ∩ {f : Ω | ∃ t ∈ Set.Icc (0 : ℝ) (T : ℝ), dist (Y x f t) q < r₀ / 2} := by
        ext f; simp only [Seq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, h1, _⟩; exact h1
        · intro h1
          have huc := (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).uniformContinuousOn_of_continuous
            (continuous_X f).continuousOn
          obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp huc (r₀ / 2) (half_pos hr₀_pos)
          obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
          refine ⟨n, h1, fun u hu v hv huv => ?_⟩
          have hlt : dist u v < δ := by
            rw [Real.dist_eq]
            have h12 : 1 / (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by rw [one_div_pow]
            linarith
          simpa [dist_eq_norm] using hδ_spec u hu v hv hlt
      rw [← hunion, hmono.measure_iUnion]
      exact iSup_le fun n => hbound_Tn T n hT1
    let SeqT : ℕ → Set Ω := fun T =>
      Ev x ∩ {f : Ω | ∃ t ∈ Set.Icc (0 : ℝ) ((T + 1 : ℕ) : ℝ), dist (Y x f t) q < r₀ / 2}
    have hmonoT : Monotone SeqT := fun T₁ T₂ hle f ⟨h1, t, ht, hdt⟩ =>
      ⟨h1, t, ⟨ht.1, ht.2.trans (by exact_mod_cast Nat.add_le_add_right hle 1)⟩, hdt⟩
    have hunionT : (⋃ T : ℕ, SeqT T) = Ev x ∩ {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ dist (Y x f t) q < r₀ / 2} := by
      ext f; simp only [SeqT, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, h1, t, ht, hdt⟩; exact ⟨h1, t, ht.1, hdt⟩
      · rintro ⟨h1, t, ht0, hdt⟩
        obtain ⟨T, hT⟩ := exists_nat_gt t
        exact ⟨T, h1, t, ⟨ht0, by push_cast; linarith⟩, hdt⟩
    have hle_M : μ (Ev x) ≤ ENNReal.ofReal ((1 - p₀) ^ M) := by
      have heq : μ (Ev x) = μ (Ev x ∩ {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ dist (Y x f t) q < r₀ / 2}) :=
        (measure_inter_eq_of_ae' hae_enter).symm
      rw [heq, ← hunionT, hmonoT.measure_iUnion]
      exact iSup_le fun T => hbound_T (T + 1) (Nat.succ_le_succ (Nat.zero_le T))
    exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg (by linarith) _) hle_M
  -- Now let `M → ∞`: `μ.real (Ev x) = 0`, hence `μ (Ev x) = 0`
  have hreal0 : μ.real (Ev x) = 0 := by
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    by_contra hpos; push Not at hpos
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos (by linarith : 1 - p₀ < 1)
    linarith [hle_all M]
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top μ _)

end

end Conjectures.BrownianBuriedPoints.LandingAux
