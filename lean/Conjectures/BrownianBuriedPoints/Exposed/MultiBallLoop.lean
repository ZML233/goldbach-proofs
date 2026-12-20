import Conjectures.BrownianBuriedPoints.Excursions.PosLoop

namespace Conjectures.BrownianBuriedPoints.ExposedMultiBall

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.ExcursionsGridLoop
open Conjectures.BrownianBuriedPoints.ExcursionsPosLoop
open scoped ENNReal NNReal Classical

/-! ### Part 1: Target loop norm bound and `GoodLoop` geometric consequences -/

lemma ramp_nonneg (a b u : ℝ) : 0 ≤ ramp a b u := by
  unfold ramp
  exact le_min zero_le_one (le_max_left 0 _)

lemma ramp_le_one (a b u : ℝ) : ramp a b u ≤ 1 := by
  unfold ramp
  exact min_le_left 1 _

lemma ramp_antitone_intervals {a₁ b₁ a₂ b₂ u : ℝ} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (hb : b₁ ≤ a₂) : ramp a₂ b₂ u ≤ ramp a₁ b₁ u := by
  by_cases hu : u ≤ a₂
  · rw [ramp_of_le h2 hu]; exact ramp_nonneg a₁ b₁ u
  · push Not at hu
    rw [ramp_of_ge h1 (hb.trans hu.le)]
    exact ramp_le_one a₂ b₂ u

lemma norm_targetLoop_le (u : ℝ) : ‖targetLoop u‖ ≤ 16 := by
  have hr1 : 0 ≤ ramp 0 (1 / 6) u := ramp_nonneg _ _ _
  have hr2 : 0 ≤ ramp (2 / 6) (3 / 6) u := ramp_nonneg _ _ _
  have hr3 : 0 ≤ ramp (4 / 6) (5 / 6) u := ramp_nonneg _ _ _
  have hr1_le : ramp 0 (1 / 6) u ≤ 1 := ramp_le_one _ _ _
  have hr2_le : ramp (2 / 6) (3 / 6) u ≤ 1 := ramp_le_one _ _ _
  have hr21 : ramp (2 / 6) (3 / 6) u ≤ ramp 0 (1 / 6) u :=
    ramp_antitone_intervals (by norm_num) (by norm_num) (by norm_num)
  have hr32 : ramp (4 / 6) (5 / 6) u ≤ ramp (2 / 6) (3 / 6) u :=
    ramp_antitone_intervals (by norm_num) (by norm_num) (by norm_num)
  have hre : |(targetLoop u).re| ≤ 8 := by
    rw [targetLoop_re, abs_le]; constructor <;> linarith
  have hi1 : 0 ≤ ramp (1 / 6) (2 / 6) u := ramp_nonneg _ _ _
  have hi2 : 0 ≤ ramp (3 / 6) (4 / 6) u := ramp_nonneg _ _ _
  have hi3 : 0 ≤ ramp (5 / 6) 1 u := ramp_nonneg _ _ _
  have hi1_le : ramp (1 / 6) (2 / 6) u ≤ 1 := ramp_le_one _ _ _
  have hi2_le : ramp (3 / 6) (4 / 6) u ≤ 1 := ramp_le_one _ _ _
  have hi21 : ramp (3 / 6) (4 / 6) u ≤ ramp (1 / 6) (2 / 6) u :=
    ramp_antitone_intervals (by norm_num) (by norm_num) (by norm_num)
  have hi32 : ramp (5 / 6) 1 u ≤ ramp (3 / 6) (4 / 6) u :=
    ramp_antitone_intervals (by norm_num) (by norm_num) (by norm_num)
  have him : |(targetLoop u).im| ≤ 8 := by
    rw [targetLoop_im, abs_le]; constructor <;> linarith
  exact (complex_norm_le_abs_re_add_abs_im (targetLoop u)).trans (by linarith)

/-- If `scaleMap2 (ρ^2) (shiftMap2 t₀ f) ∈ GoodLoop`, then `X f (t₀ + u * ρ^2)` stays within
distance `17 * ρ` of `X f t₀` for all `u ∈ [0, 1]`. -/
lemma goodLoop_displacement_le {f : Ω} {t₀ : ℝ≥0} {ρ : ℝ} (hρ : 0 < ρ)
    (hgood : scaleMap2 ((ρ ^ 2).toNNReal) (shiftMap2 t₀ f) ∈ GoodLoop)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    dist (X f ((t₀ : ℝ) + u * ρ ^ 2)) (X f (t₀ : ℝ)) ≤ 17 * ρ := by
  have hmem := hgood u hu
  have hs_coe : (((ρ ^ 2).toNNReal : ℝ≥0) : ℝ) = ρ ^ 2 := Real.coe_toNNReal _ (sq_nonneg ρ)
  have hsqrt : Real.sqrt (((ρ ^ 2).toNNReal : ℝ≥0) : ℝ) = ρ := by
    rw [hs_coe, Real.sqrt_sq hρ.le]
  rw [X_scaleMap2 ((ρ ^ 2).toNNReal) (shiftMap2 t₀ f) hu.1, hsqrt, hs_coe,
    X_shiftMap2 t₀ f (mul_nonneg (sq_nonneg ρ) hu.1), mul_comm (ρ ^ 2) u] at hmem
  have h1 : ‖((ρ : ℂ)⁻¹) * (X f ((t₀ : ℝ) + u * ρ ^ 2) - X f (t₀ : ℝ))‖ ≤ 17 := by
    have htri := norm_add_le
      (((ρ : ℂ)⁻¹) * (X f ((t₀ : ℝ) + u * ρ ^ 2) - X f (t₀ : ℝ)) - targetLoop u) (targetLoop u)
    rw [sub_add_cancel] at htri
    linarith [hmem, norm_targetLoop_le u]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
    inv_mul_le_iff₀ hρ] at h1
  rw [Complex.dist_eq]
  linarith

/-- If `scaleMap2 (ρ^2) (shiftMap2 t₀ f) ∈ GoodLoop` starting within `< ρ / 4` of a frontier point
`z ∈ frontier U` of a connected set `U` disjoint from `X f '' Icc 0 1` with a point `y ∈ U` at
distance `≥ 16 * ρ`, we get a contradiction via `corridor_curve_separates`. -/
lemma goodLoop_contradicts_exposed {f : Ω} {U : Set ℂ} (hU_conn : IsConnected U)
    (hU_disj : Disjoint U (X f '' Set.Icc (0 : ℝ) 1))
    {z y : ℂ} (hz : z ∈ frontier U) (hy : y ∈ U)
    {ρ : ℝ} (hρ : 0 < ρ) (hfar : 16 * ρ ≤ dist y z)
    {t₀ : ℝ≥0} (ht1 : (t₀ : ℝ) + ρ ^ 2 ≤ 1) (hclose : dist (X f (t₀ : ℝ)) z < ρ / 4)
    (hgood : scaleMap2 ((ρ ^ 2).toNNReal) (shiftMap2 t₀ f) ∈ GoodLoop) : False := by
  set δ : ℝ := min ((ρ / 4 - dist (X f (t₀ : ℝ)) z) / 2) (ρ / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  obtain ⟨z', hz'U, hz'd⟩ := Metric.mem_closure_iff.mp hz.1 δ hδ_pos
  have hdz' : dist (X f (t₀ : ℝ)) z' < ρ / 4 := by
    have htri := dist_triangle (X f (t₀ : ℝ)) z z'
    have h1 : dist z z' < (ρ / 4 - dist (X f (t₀ : ℝ)) z) / 2 :=
      hz'd.trans_le (min_le_left _ _)
    linarith
  have hfar' : 15 * ρ ≤ dist y z' := by
    have htri := dist_triangle y z' z
    have h1 : dist z' z < ρ / 2 := by
      rw [dist_comm]; exact hz'd.trans_le (min_le_right _ _)
    linarith
  let γ : ℝ → ℂ := fun u => (X f ((t₀ : ℝ) + u * ρ ^ 2) - z') / (ρ : ℂ)
  have hγ_cont : Continuous γ := by
    dsimp only [γ]
    exact (((continuous_X f).comp (continuous_const.add (continuous_id.mul continuous_const))).sub
      continuous_const).div_const _
  have hγ_close : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖γ u - targetLoop u‖ < 1 / 2 := by
    intro u hu
    have hmem := hgood u hu
    have hs_coe : (((ρ ^ 2).toNNReal : ℝ≥0) : ℝ) = ρ ^ 2 := Real.coe_toNNReal _ (sq_nonneg ρ)
    have hsqrt : Real.sqrt (((ρ ^ 2).toNNReal : ℝ≥0) : ℝ) = ρ := by
      rw [hs_coe, Real.sqrt_sq hρ.le]
    rw [X_scaleMap2 ((ρ ^ 2).toNNReal) (shiftMap2 t₀ f) hu.1, hsqrt, hs_coe,
      X_shiftMap2 t₀ f (mul_nonneg (sq_nonneg ρ) hu.1), mul_comm (ρ ^ 2) u] at hmem
    have hsplit : γ u - targetLoop u =
        (((ρ : ℂ)⁻¹) * (X f ((t₀ : ℝ) + u * ρ ^ 2) - X f (t₀ : ℝ)) - targetLoop u) +
        (X f (t₀ : ℝ) - z') / (ρ : ℂ) := by
      dsimp only [γ]; field_simp [Complex.ofReal_ne_zero.mpr hρ.ne']; ring
    rw [hsplit]
    have h2 : ‖(X f (t₀ : ℝ) - z') / (ρ : ℂ)‖ < 1 / 4 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_iff₀ hρ]
      rw [Complex.dist_eq] at hdz'
      linarith
    calc ‖(((ρ : ℂ)⁻¹) * (X f ((t₀ : ℝ) + u * ρ ^ 2) - X f (t₀ : ℝ)) - targetLoop u) +
            (X f (t₀ : ℝ) - z') / (ρ : ℂ)‖
        ≤ ‖((ρ : ℂ)⁻¹) * (X f ((t₀ : ℝ) + u * ρ ^ 2) - X f (t₀ : ℝ)) - targetLoop u‖ +
            ‖(X f (t₀ : ℝ) - z') / (ρ : ℂ)‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add_of_le_of_lt hmem h2
      _ = 1 / 2 := by norm_num
  have hcorr : IsCorridorCurve γ 1 := isCorridorCurve_of_close_targetLoop hγ_close
  let φ : ℂ → ℂ := fun w => (w - z') / (ρ : ℂ)
  have hφ_cont : Continuous φ := (continuous_id.sub continuous_const).div_const _
  set Γ : Set ℂ := φ '' U
  have hΓ_conn : IsConnected Γ := hU_conn.image φ hφ_cont.continuousOn
  have h0Γ : (0 : ℂ) ∈ Γ := ⟨z', hz'U, by simp [φ]⟩
  have hyΓ : φ y ∈ Γ := ⟨y, hy, rfl⟩
  have hy_far : (15 : ℝ) ≤ ‖φ y‖ := by
    dsimp only [φ]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, le_div_iff₀ hρ]
    rwa [← Complex.dist_eq]
  obtain ⟨w, ⟨u_pt, hu_pt, rfl⟩, _, ⟨s, hs, hγs⟩⟩ :=
    corridor_curve_separates hγ_cont hcorr hΓ_conn h0Γ hyΓ hy_far
  have hu_eq : u_pt = X f ((t₀ : ℝ) + s * ρ ^ 2) := by
    dsimp only [φ, γ] at hγs
    have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    have hmul := congrArg (fun a : ℂ => a * (ρ : ℂ)) hγs
    rw [div_mul_cancel₀ _ hρ_ne, div_mul_cancel₀ _ hρ_ne] at hmul
    linear_combination -hmul
  have ht_mem : (t₀ : ℝ) + s * ρ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨add_nonneg (NNReal.coe_nonneg t₀) (mul_nonneg hs.1 (sq_nonneg ρ)), ?_⟩
    have hmul : s * ρ ^ 2 ≤ ρ ^ 2 := mul_le_of_le_one_left (sq_nonneg ρ) hs.2
    linarith
  exact Set.disjoint_left.mp hU_disj hu_pt ⟨(t₀ : ℝ) + s * ρ ^ 2, ht_mem, hu_eq.symm⟩

/-! ### Part 2: Oscillation on `[0, 1]` tending to zero -/

private def OscBadUnit (γ₀ : ℝ) (n : ℕ) : Set Ω :=
  ⋃ r₁ : ℚ, ⋃ r₂ : ℚ,
    ⋃ (_ : (0 : ℝ) ≤ (r₁ : ℝ) ∧ (r₁ : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ (r₂ : ℝ) ∧ (r₂ : ℝ) ≤ 1 ∧
      |(r₁ : ℝ) - (r₂ : ℝ)| ≤ (2 : ℝ) / (2 : ℝ) ^ n),
    {f : Ω | γ₀ / 2 < ‖X f (r₁ : ℝ) - X f (r₂ : ℝ)‖}

private lemma oscBadUnit_tendsto_zero {P : Measure F} [IsProbabilityMeasure P]
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    Filter.Tendsto (fun n => (P.prod P) (OscBadUnit γ₀ n)) Filter.atTop (𝓝 0) := by
  have hmeas : ∀ n, MeasurableSet (OscBadUnit γ₀ n) := fun n =>
    MeasurableSet.iUnion fun r₁ => MeasurableSet.iUnion fun r₂ =>
      MeasurableSet.iUnion fun _ =>
        measurableSet_lt measurable_const ((measurable_X_eval _).sub (measurable_X_eval _)).norm
  have hanti : Antitone (OscBadUnit γ₀) := by
    intro n₁ n₂ hle f hf
    simp only [OscBadUnit, Set.mem_iUnion, Set.mem_ofPred_eq] at hf ⊢
    rcases hf with ⟨r₁, r₂, ⟨h1, h2, h3, h4, hdist⟩, hnorm⟩
    have hpow : (2 : ℝ) ^ n₁ ≤ (2 : ℝ) ^ n₂ := pow_le_pow_right₀ (by norm_num) hle
    have hdiv : (2 : ℝ) / (2 : ℝ) ^ n₂ ≤ (2 : ℝ) / (2 : ℝ) ^ n₁ :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    exact ⟨r₁, r₂, ⟨h1, h2, h3, h4, hdist.trans hdiv⟩, hnorm⟩
  have hinter : (⋂ n : ℕ, OscBadUnit γ₀ n) = ∅ := by
    ext f
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hall
    have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      (continuous_X f).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (γ₀ / 2) (half_pos hγ₀)
    have htend : Filter.Tendsto (fun n : ℕ => (2 : ℝ) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0) := by
      have h1 : (fun n : ℕ => (2 : ℝ) / (2 : ℝ) ^ n) = fun n => 2 * ((1 : ℝ) / 2) ^ n := by
        ext n; rw [one_div, inv_pow, div_eq_mul_inv]
      rw [h1, ← mul_zero (2 : ℝ)]
      exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
    have hfn := hall n
    simp only [OscBadUnit, Set.mem_iUnion, Set.mem_ofPred_eq] at hfn
    rcases hfn with ⟨r₁, r₂, ⟨h1, h2, h3, h4, hdist⟩, hnorm⟩
    have hlt := hδ (r₁ : ℝ) ⟨h1, h2⟩ (r₂ : ℝ) ⟨h3, h4⟩ (by
      rw [Real.dist_eq]; exact hdist.trans_lt hn)
    rw [Complex.dist_eq] at hlt
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := P.prod P) (fun n => (hmeas n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rwa [hinter, measure_empty] at ht

private lemma dist_X_le_of_not_oscBadUnit {f : Ω} {γ₀ : ℝ} {n : ℕ}
    (_hγ₀ : 0 < γ₀) (hnot : f ∉ OscBadUnit γ₀ n)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hdist : |s - t| ≤ (1 : ℝ) / (2 : ℝ) ^ n) :
    dist (X f s) (X f t) ≤ γ₀ / 2 := by
  by_contra hgt; push Not at hgt
  set ε : ℝ := (dist (X f s) (X f t) - γ₀ / 2) / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hcs := Metric.continuousAt_iff.mp ((continuous_X f).continuousAt (x := s)) ε hε
  have hct := Metric.continuousAt_iff.mp ((continuous_X f).continuousAt (x := t)) ε hε
  rcases hcs with ⟨δ₁, hδ₁, hb₁⟩
  rcases hct with ⟨δ₂, hδ₂, hb₂⟩
  set δ : ℝ := min (min δ₁ δ₂) (1 / (4 * (2 : ℝ) ^ n))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by positivity)
  have hex_rat : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ r : ℚ,
      (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧ |(r : ℝ) - x| < δ := by
    intro x hx
    set lo : ℝ := max 0 (x - δ / 2)
    set hi : ℝ := min 1 (x + δ / 2)
    have hlt : lo < hi := by
      dsimp only [lo, hi]
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨by norm_num, by linarith [hx.1]⟩, ⟨by linarith [hx.2], by linarith⟩⟩
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    refine ⟨r, (le_max_left 0 _).trans hr1.le, hr2.le.trans (min_le_left 1 _), ?_⟩
    rw [abs_lt]
    have h1 : x - δ / 2 ≤ lo := le_max_right _ _
    have h2 : hi ≤ x + δ / 2 := min_le_right _ _
    constructor <;> linarith
  obtain ⟨r₁, hr1a, hr1b, hr1d⟩ := hex_rat s hs
  obtain ⟨r₂, hr2a, hr2b, hr2d⟩ := hex_rat t ht
  apply hnot
  simp only [OscBadUnit, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨r₁, r₂, ⟨hr1a, hr1b, hr2a, hr2b, ?_⟩, ?_⟩
  · have hδ_le : δ ≤ 1 / (4 * (2 : ℝ) ^ n) := min_le_right _ _
    have htri : |(r₁ : ℝ) - (r₂ : ℝ)| ≤ |(r₁ : ℝ) - s| + |s - t| + |(r₂ : ℝ) - t| := by
      have h1 : (r₁ : ℝ) - (r₂ : ℝ) = ((r₁ : ℝ) - s) + (s - t) - ((r₂ : ℝ) - t) := by ring
      rw [h1]
      calc |((r₁ : ℝ) - s) + (s - t) - ((r₂ : ℝ) - t)|
          ≤ |((r₁ : ℝ) - s) + (s - t)| + |(r₂ : ℝ) - t| := abs_sub _ _
        _ ≤ |(r₁ : ℝ) - s| + |s - t| + |(r₂ : ℝ) - t| := add_le_add_left (abs_add_le _ _) _
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h4 : 1 / (4 * (2 : ℝ) ^ n) + 1 / (2 : ℝ) ^ n + 1 / (4 * (2 : ℝ) ^ n) ≤ 2 / (2 : ℝ) ^ n := by
      have heq : 1 / (4 * (2 : ℝ) ^ n) + 1 / (2 : ℝ) ^ n + 1 / (4 * (2 : ℝ) ^ n) =
          (3 / 2) / (2 : ℝ) ^ n := by
        field_simp [hpow_pos.ne']; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by norm_num) hpow_pos.le
    linarith
  · have hd1 : dist (X f (r₁ : ℝ)) (X f s) < ε := hb₁ (by
      rw [Real.dist_eq]; exact hr1d.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hd2 : dist (X f (r₂ : ℝ)) (X f t) < ε := hb₂ (by
      rw [Real.dist_eq]; exact hr2d.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have htri : dist (X f s) (X f t) ≤
        dist (X f s) (X f (r₁ : ℝ)) + dist (X f (r₁ : ℝ)) (X f (r₂ : ℝ)) + dist (X f (r₂ : ℝ)) (X f t) := by
      have h1 := dist_triangle (X f s) (X f (r₁ : ℝ)) (X f t)
      have h2 := dist_triangle (X f (r₁ : ℝ)) (X f (r₂ : ℝ)) (X f t)
      linarith
    rw [dist_comm (X f s) (X f (r₁ : ℝ)), Complex.dist_eq (X f (r₁ : ℝ)) (X f (r₂ : ℝ))] at htri
    dsimp only [ε] at hd1 hd2
    linarith

/-! ### Part 3: Multi-ball specification and discrete stopping-time avoidance bound -/

structure BallSpec where
  c : ℂ
  r_in : ℝ
  r_mid : ℝ
  r_out : ℝ
  ρ : ℝ
  hr_in : 0 < r_in
  hgap : r_in < r_mid
  hρ_pos : 0 < ρ
  hstay : r_mid + 17 * ρ ≤ r_out

def BadMultiBall {L : ℕ} (spec : Fin L → BallSpec) : Set Ω :=
  {f : Ω |
    (∀ ℓ : Fin L, ∃ t ∈ Set.Icc (0 : ℝ) 1, X f t ∈ Metric.closedBall (spec ℓ).c (spec ℓ).r_in) ∧
    (∀ ℓ : Fin L, ∀ t₀ : ℝ≥0, (t₀ : ℝ) + (spec ℓ).ρ ^ 2 ≤ 1 →
      X f (t₀ : ℝ) ∈ Metric.closedBall (spec ℓ).c (spec ℓ).r_mid →
      scaleMap2 (((spec ℓ).ρ ^ 2).toNNReal) (shiftMap2 t₀ f) ∉ GoodLoop)}

/-- Discrete-grid multi-ball loop-avoidance bound via finite induction on unvisited balls
using ONLY `measure_stop_inter_shift` and `measurePreserving_scaleMap2`. -/
lemma measure_badMultiBall_le {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {L : ℕ} (hL : 1 ≤ L) (spec : Fin L → BallSpec)
    (hdisj : ∀ ℓ₁ ℓ₂ : Fin L, ℓ₁ ≠ ℓ₂ →
      Disjoint (Metric.closedBall (spec ℓ₁).c (spec ℓ₁).r_out)
        (Metric.closedBall (spec ℓ₂).c (spec ℓ₂).r_out))
    (hdyadic : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ℓ : Fin L, ∃ d : ℕ, 0 < d ∧
      ((spec ℓ).ρ) ^ 2 = (d : ℝ) / (2 : ℝ) ^ n) :
    (P.prod P) (BadMultiBall spec) ≤ ((P.prod P) GoodLoopᶜ) ^ (L - 1) := by
  let μ := P.prod P
  set q : ℝ≥0∞ := μ GoodLoopᶜ
  have hq_ne_top : q ≠ ⊤ := measure_ne_top μ _
  suffices hη : ∀ η : ℝ, 0 < η → μ (BadMultiBall spec) ≤ q ^ (L - 1) + ENNReal.ofReal η by
    by_contra hgt; push Not at hgt
    have hlt_top : μ (BadMultiBall spec) ≠ ⊤ := measure_ne_top μ _
    have hq_pow_ne_top : q ^ (L - 1) ≠ ⊤ := ENNReal.pow_ne_top hq_ne_top
    set a := (μ (BadMultiBall spec)).toReal
    set b := (q ^ (L - 1)).toReal
    have hab : b < a := (ENNReal.toReal_lt_toReal hq_pow_ne_top hlt_top).mpr hgt
    have hle := hη ((a - b) / 2) (by linarith)
    have hle' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hq_pow_ne_top, ENNReal.ofReal_ne_top⟩) hle
    rw [ENNReal.toReal_add hq_pow_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith)] at hle'
    linarith
  intro η hη
  obtain ⟨n₀, hn₀⟩ := hdyadic
  have hFin_ne : (Finset.univ : Finset (Fin L)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨ℓ_min, _, hℓ_min⟩ :=
    (Finset.univ : Finset (Fin L)).exists_min_image (fun ℓ => (spec ℓ).r_mid - (spec ℓ).r_in) hFin_ne
  set γ₀ : ℝ := (spec ℓ_min).r_mid - (spec ℓ_min).r_in
  have hγ₀_pos : 0 < γ₀ := sub_pos.mpr (spec ℓ_min).hgap
  have hOsc_ev := (oscBadUnit_tendsto_zero (P := P) hγ₀_pos).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨n, hn_ge, hOsc_lt⟩ := ((Filter.eventually_ge_atTop n₀).and hOsc_ev).exists
  choose d hd_pos hd_eq using hn₀ n hn_ge
  set Ng : ℕ := 2 ^ n
  let tGrid : ℕ → ℝ≥0 := fun j => ((j : ℝ) / (2 : ℝ) ^ n).toNNReal
  have htGrid_coe : ∀ j : ℕ, (tGrid j : ℝ) = (j : ℝ) / (2 : ℝ) ^ n := fun j =>
    Real.coe_toNNReal _ (by positivity)
  have htGrid_mono : ∀ i j : ℕ, i ≤ j → (tGrid i : ℝ) ≤ (tGrid j : ℝ) := fun i j hij => by
    rw [htGrid_coe, htGrid_coe]; gcongr
  let Bmid : Fin L → Set ℂ := fun ℓ => Metric.closedBall (spec ℓ).c (spec ℓ).r_mid
  let Bout : Fin L → Set ℂ := fun ℓ => Metric.closedBall (spec ℓ).c (spec ℓ).r_out
  have hmid_sub_out : ∀ ℓ : Fin L, Bmid ℓ ⊆ Bout ℓ := fun ℓ =>
    Metric.closedBall_subset_closedBall (by linarith [(spec ℓ).hstay, (spec ℓ).hρ_pos])
  have hmid_disj : ∀ ℓ₁ ℓ₂ : Fin L, ℓ₁ ≠ ℓ₂ → Disjoint (Bmid ℓ₁) (Bmid ℓ₂) := fun ℓ₁ ℓ₂ hne =>
    (hdisj ℓ₁ ℓ₂ hne).mono (hmid_sub_out ℓ₁) (hmid_sub_out ℓ₂)
  have hmid_meas : ∀ j : ℕ, ∀ ℓ : Fin L, MeasurableSet {f : Ω | X f (tGrid j : ℝ) ∈ Bmid ℓ} :=
    fun j ℓ => Metric.isClosed_closedBall.measurableSet.preimage (measurable_X_eval _)
  have hout_meas : ∀ j : ℕ, ∀ ℓ : Fin L, MeasurableSet {f : Ω | X f (tGrid j : ℝ) ∈ Bout ℓ} :=
    fun j ℓ => Metric.isClosed_closedBall.measurableSet.preimage (measurable_X_eval _)
  let sScale : Fin L → ℝ≥0 := fun ℓ => ((spec ℓ).ρ ^ 2).toNNReal
  have hsScale_coe : ∀ ℓ, (sScale ℓ : ℝ) = (spec ℓ).ρ ^ 2 := fun ℓ =>
    Real.coe_toNNReal _ (sq_nonneg _)
  have hsScale_ne0 : ∀ ℓ, sScale ℓ ≠ 0 := fun ℓ h0 => by
    have : (sScale ℓ : ℝ) = 0 := by simp [h0]
    rw [hsScale_coe] at this
    exact (pow_pos (spec ℓ).hρ_pos 2).ne' this
  let FailLoop : ℕ → Fin L → Set Ω := fun i ℓ =>
    shiftMap2 (tGrid i) ⁻¹' (scaleMap2 (sScale ℓ) ⁻¹' GoodLoopᶜ)
  have hFail_meas : ∀ i ℓ, MeasurableSet (FailLoop i ℓ) := fun i ℓ =>
    (measurableSet_GoodLoop.compl.preimage (measurable_scaleMap2 _)).preimage (measurable_shiftMap2 _)
  have hFail_stop : ∀ i ℓ, stopMap2 (tGrid (i + d ℓ)) ⁻¹' FailLoop i ℓ = FailLoop i ℓ := by
    intro i ℓ; ext f
    simp only [FailLoop, Set.mem_preimage, Set.mem_compl_iff, GoodLoop, Set.mem_ofPred_eq]
    refine not_congr (forall_congr' fun u => imp_congr_right fun hu => ?_)
    have hsu0 : 0 ≤ (sScale ℓ : ℝ) * u := mul_nonneg (NNReal.coe_nonneg _) hu.1
    rw [X_scaleMap2 (sScale ℓ) (shiftMap2 (tGrid i) (stopMap2 (tGrid (i + d ℓ)) f)) hu.1,
      X_scaleMap2 (sScale ℓ) (shiftMap2 (tGrid i) f) hu.1,
      X_shiftMap2 (tGrid i) (stopMap2 (tGrid (i + d ℓ)) f) hsu0,
      X_shiftMap2 (tGrid i) f hsu0]
    have hi_le : (tGrid i : ℝ) ≤ (tGrid (i + d ℓ) : ℝ) := htGrid_mono i (i + d ℓ) (Nat.le_add_right _ _)
    have hiu_le : (tGrid i : ℝ) + (sScale ℓ : ℝ) * u ≤ (tGrid (i + d ℓ) : ℝ) := by
      rw [htGrid_coe, htGrid_coe, hsScale_coe, hd_eq ℓ, Nat.cast_add, add_div]
      have hmul : ((d ℓ : ℝ) / (2 : ℝ) ^ n) * u ≤ (d ℓ : ℝ) / (2 : ℝ) ^ n :=
        mul_le_of_le_one_right (by positivity) hu.2
      linarith
    rw [X_stopMap2_of_le _ f hi_le, X_stopMap2_of_le _ f hiu_le]
  let Survive : ℕ → Finset (Fin L) → Set Ω := fun j V =>
    {f : Ω |
      (∀ ℓ : Fin L, ℓ ∉ V → ∃ i ∈ Finset.Icc j Ng, X f (tGrid i : ℝ) ∈ Bmid ℓ) ∧
      (∀ ℓ : Fin L, ∀ i ∈ Finset.Icc j Ng, i + d ℓ ≤ Ng →
        X f (tGrid i : ℝ) ∈ Bmid ℓ → f ∈ FailLoop i ℓ)}
  -- Cover `BadMultiBall spec ⊆ OscBadUnit γ₀ n ∪ Survive 0 ∅`
  have hcov : BadMultiBall spec ⊆ OscBadUnit γ₀ n ∪ Survive 0 ∅ := by
    intro f hf
    by_cases hosc : f ∈ OscBadUnit γ₀ n
    · exact Or.inl hosc
    · right
      refine ⟨fun ℓ _ => ?_, fun ℓ i hi hle hmid => ?_⟩
      · obtain ⟨t, ht, ht_in⟩ := hf.1 ℓ
        set j : ℕ := min Ng (Nat.floor (t * (2 : ℝ) ^ n))
        have hj_mem : j ∈ Finset.Icc 0 Ng := Finset.mem_Icc.mpr ⟨Nat.zero_le _, min_le_left _ _⟩
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have ht_grid_mem : (tGrid j : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          rw [htGrid_coe]
          refine ⟨by positivity, (div_le_one hpow_pos).mpr ?_⟩
          have : (j : ℝ) ≤ (Ng : ℝ) := by exact_mod_cast min_le_left Ng _
          simpa [Ng] using this
        have htdist : |t - (tGrid j : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ n := by
          rw [htGrid_coe]
          by_cases hfl : Nat.floor (t * (2 : ℝ) ^ n) ≤ Ng
          · have hj_eq : j = Nat.floor (t * (2 : ℝ) ^ n) := min_eq_right hfl
            rw [hj_eq]
            have h1 : (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) ≤ t * (2 : ℝ) ^ n :=
              Nat.floor_le (mul_nonneg ht.1 hpow_pos.le)
            have h2 : t * (2 : ℝ) ^ n < (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            rw [abs_le]
            constructor
            · have : (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n ≤ t :=
                (div_le_iff₀ hpow_pos).mpr h1
              linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n by positivity]
            · have : t - (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ n := by
                rw [le_div_iff₀ hpow_pos, sub_mul, div_mul_cancel₀ _ hpow_pos.ne']; linarith
              exact this
          · have hj_eq : j = Ng := min_eq_left (by omega)
            rw [hj_eq]
            have hNg_eq : (Ng : ℝ) / (2 : ℝ) ^ n = 1 := by simp [Ng]
            rw [hNg_eq]
            have hge : (Ng : ℝ) < t * (2 : ℝ) ^ n := by
              have hlt : Ng < Nat.floor (t * (2 : ℝ) ^ n) := Nat.lt_of_not_ge hfl
              have h1 : (Ng : ℝ) < (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) := by exact_mod_cast hlt
              exact h1.trans_le (Nat.floor_le (mul_nonneg ht.1 hpow_pos.le))
            have ht_eq1 : t = 1 := by
              have h1 : 1 < t := by
                have : (2 : ℝ) ^ n < t * (2 : ℝ) ^ n := by simpa [Ng] using hge
                nlinarith
              linarith [ht.2]
            rw [ht_eq1, sub_self, abs_zero]; positivity
        have hXdist := dist_X_le_of_not_oscBadUnit hγ₀_pos hosc ht ht_grid_mem htdist
        refine ⟨j, hj_mem, ?_⟩
        rw [Metric.mem_closedBall] at ht_in ⊢
        have htri := dist_triangle (X f (tGrid j : ℝ)) (X f t) (spec ℓ).c
        rw [dist_comm (X f (tGrid j : ℝ)) (X f t)] at htri
        have hγle : γ₀ ≤ (spec ℓ).r_mid - (spec ℓ).r_in := hℓ_min ℓ (Finset.mem_univ ℓ)
        linarith
      · have hle1 : (tGrid i : ℝ) + (spec ℓ).ρ ^ 2 ≤ 1 := by
          rw [htGrid_coe, hd_eq ℓ, ← add_div, div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
          have : ((i + d ℓ : ℕ) : ℝ) ≤ (Ng : ℝ) := by exact_mod_cast hle
          simpa [Ng, Nat.cast_add] using this
        exact hf.2 ℓ (tGrid i) hle1 hmid
  -- Key inductive bound: for `m ≥ 1`, any `j ≤ Ng`, any `V` with `(univ \ V).card = m`,
  -- and any `stopMap2 (tGrid j)`-invariant measurable `A`:
  -- `μ (A ∩ Survive j V) ≤ μ A * q ^ (m - 1)`.
  have hind : ∀ (m : ℕ), 1 ≤ m → ∀ (j : ℕ) (V : Finset (Fin L)) (A : Set Ω),
      (Finset.univ \ V).card = m →
      MeasurableSet A → stopMap2 (tGrid j) ⁻¹' A = A →
      μ (A ∩ Survive j V) ≤ μ A * q ^ (m - 1) := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ j V A hcard hA_meas hA_stop
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.add_sub_cancel, pow_zero, mul_one]
        exact measure_mono Set.inter_subset_left
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        -- Define first-hit events `H i ℓ` for `i ∈ Icc j Ng`, `ℓ ∉ V`
        let H : ℕ → Fin L → Set Ω := fun i ℓ =>
          A ∩ (⋂ u ∈ Finset.Ico j i, ⋂ ℓ' ∈ (Finset.univ \ V),
                {f : Ω | X f (tGrid u : ℝ) ∉ Bmid ℓ'}) ∩
            {f : Ω | X f (tGrid i : ℝ) ∈ Bmid ℓ}
        have hH_meas : ∀ i ℓ, MeasurableSet (H i ℓ) := fun i ℓ =>
          (hA_meas.inter (MeasurableSet.biInter (Set.to_countable _) fun u _ =>
            MeasurableSet.biInter (Set.to_countable _) fun ℓ' _ =>
              (hmid_meas u ℓ').compl)).inter (hmid_meas i ℓ)
        have hH_stop : ∀ i ∈ Finset.Icc j Ng, ∀ ℓ, stopMap2 (tGrid i) ⁻¹' H i ℓ = H i ℓ := by
          intro i hi ℓ
          have hji : j ≤ i := (Finset.mem_Icc.mp hi).1
          have hA_i : stopMap2 (tGrid i) ⁻¹' A = A := by
            have hcomp : stopMap2 (tGrid j) ∘ stopMap2 (tGrid i) = stopMap2 (tGrid j) := by
              have hle : tGrid j ≤ tGrid i := by
                rw [← NNReal.coe_le_coe]; exact htGrid_mono j i hji
              ext f t
              · change f.1 (min (min t (tGrid j)) (tGrid i)) = f.1 (min t (tGrid j))
                rw [min_assoc, min_eq_left hle]
              · change f.2 (min (min t (tGrid j)) (tGrid i)) = f.2 (min t (tGrid j))
                rw [min_assoc, min_eq_left hle]
            calc stopMap2 (tGrid i) ⁻¹' A
                = stopMap2 (tGrid i) ⁻¹' (stopMap2 (tGrid j) ⁻¹' A) := by rw [hA_stop]
              _ = (stopMap2 (tGrid j) ∘ stopMap2 (tGrid i)) ⁻¹' A := rfl
              _ = stopMap2 (tGrid j) ⁻¹' A := by rw [hcomp]
              _ = A := hA_stop
          ext f
          simp only [H, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
          have hA_iff : stopMap2 (tGrid i) f ∈ A ↔ f ∈ A := by
            change f ∈ stopMap2 (tGrid i) ⁻¹' A ↔ f ∈ A; rw [hA_i]
          rw [hA_iff, X_stopMap2_of_le (tGrid i) f le_rfl]
          refine and_congr_left fun _ => and_congr_right fun _ =>
            forall_congr' fun u => imp_congr_right fun hu =>
            forall_congr' fun ℓ' => imp_congr_right fun _ => ?_
          have hui : u ≤ i := (Finset.mem_Ico.mp hu).2.le
          rw [X_stopMap2_of_le (tGrid i) f (htGrid_mono u i hui)]
        -- Pairwise disjointness of `H i ℓ` over `(i, ℓ) ∈ Icc j Ng ×ˢ (univ \ V)`:
        have hH_disj : ∀ p₁ ∈ Finset.Icc j Ng ×ˢ (Finset.univ \ V),
            ∀ p₂ ∈ Finset.Icc j Ng ×ˢ (Finset.univ \ V),
            p₁ ≠ p₂ → Disjoint (H p₁.1 p₁.2) (H p₂.1 p₂.2) := by
          intro ⟨i₁, ℓ₁⟩ hp₁ ⟨i₂, ℓ₂⟩ hp₂ hne
          rw [Set.disjoint_left]
          intro f hf₁ hf₂
          simp only [Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
          rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
          · have hno := Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hf₂.1.2 i₁
              (Finset.mem_Ico.mpr ⟨hp₁.1.1, hlt⟩)) ℓ₁ hp₁.2
            exact hno hf₁.2
          · have hℓne : ℓ₁ ≠ ℓ₂ := fun heq => hne (Prod.ext rfl heq)
            exact Set.disjoint_left.mp (hmid_disj ℓ₁ ℓ₂ hℓne) hf₁.2 hf₂.2
          · have hno := Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hf₁.1.2 i₂
              (Finset.mem_Ico.mpr ⟨hp₂.1.1, hgt⟩)) ℓ₂ hp₂.2
            exact hno hf₂.2
        have hH_sum_le : ∑ p ∈ Finset.Icc j Ng ×ˢ (Finset.univ \ V), μ (H p.1 p.2) ≤ μ A := by
          rw [← measure_biUnion_finset (fun p₁ hp₁ p₂ hp₂ hne => hH_disj p₁ hp₁ p₂ hp₂ hne)
            (fun p _ => hH_meas p.1 p.2)]
          refine measure_mono fun f hf => ?_
          obtain ⟨p, _, hfp⟩ := Set.mem_iUnion₂.mp hf
          exact hfp.1.1
        -- Define exit/failure events `F i ℓ k` for `k ∈ Ioc i (min (i + d ℓ) Ng)`:
        let Fev : ℕ → Fin L → ℕ → Set Ω := fun i ℓ k =>
          (⋂ u ∈ Finset.Ioo i k, {f : Ω | X f (tGrid u : ℝ) ∈ Bout ℓ}) ∩
          (if k < i + d ℓ then {f : Ω | X f (tGrid k : ℝ) ∉ Bout ℓ} else FailLoop i ℓ)
        have hF_meas : ∀ i ℓ k, MeasurableSet (Fev i ℓ k) := fun i ℓ k =>
          (MeasurableSet.biInter (Set.to_countable _) fun u _ => hout_meas u ℓ).inter
            (by split_ifs; exact (hout_meas k ℓ).compl; exact hFail_meas i ℓ)
        have hHF_stop : ∀ i ∈ Finset.Icc j Ng, ∀ ℓ, ∀ k ∈ Finset.Ioc i (min (i + d ℓ) Ng),
            stopMap2 (tGrid k) ⁻¹' (H i ℓ ∩ Fev i ℓ k) = H i ℓ ∩ Fev i ℓ k := by
          intro i hi ℓ k hk
          have hik : i < k := (Finset.mem_Ioc.mp hk).1
          have hki : k ≤ i + d ℓ := (Finset.mem_Ioc.mp hk).2.trans (min_le_left _ _)
          have hH_k : stopMap2 (tGrid k) ⁻¹' H i ℓ = H i ℓ := by
            have hcomp : stopMap2 (tGrid i) ∘ stopMap2 (tGrid k) = stopMap2 (tGrid i) := by
              have hle : tGrid i ≤ tGrid k := by rw [← NNReal.coe_le_coe]; exact htGrid_mono i k hik.le
              ext f t
              · change f.1 (min (min t (tGrid i)) (tGrid k)) = f.1 (min t (tGrid i))
                rw [min_assoc, min_eq_left hle]
              · change f.2 (min (min t (tGrid i)) (tGrid k)) = f.2 (min t (tGrid i))
                rw [min_assoc, min_eq_left hle]
            calc stopMap2 (tGrid k) ⁻¹' H i ℓ
                = stopMap2 (tGrid k) ⁻¹' (stopMap2 (tGrid i) ⁻¹' H i ℓ) := by rw [hH_stop i hi ℓ]
              _ = (stopMap2 (tGrid i) ∘ stopMap2 (tGrid k)) ⁻¹' H i ℓ := rfl
              _ = stopMap2 (tGrid i) ⁻¹' H i ℓ := by rw [hcomp]
              _ = H i ℓ := hH_stop i hi ℓ
          rw [Set.preimage_inter, hH_k]
          congr 1
          ext f
          simp only [Fev, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
          refine and_congr (forall_congr' fun u => imp_congr_right fun hu => ?_) ?_
          · have huk : u ≤ k := (Finset.mem_Ioo.mp hu).2.le
            rw [X_stopMap2_of_le (tGrid k) f (htGrid_mono u k huk)]
          · split_ifs with hlt
            · simp only [Set.mem_ofPred_eq]
              rw [X_stopMap2_of_le (tGrid k) f le_rfl]
            · have hk_eq : k = i + d ℓ := le_antisymm hki (le_of_not_gt hlt)
              subst hk_eq
              change f ∈ stopMap2 (tGrid (i + d ℓ)) ⁻¹' FailLoop i ℓ ↔ f ∈ FailLoop i ℓ
              rw [hFail_stop i ℓ]
        -- For fixed `(i, ℓ)`, the events `H i ℓ ∩ Fev i ℓ k` are pairwise disjoint and all lie in `H i ℓ ∩ FailLoop i ℓ`!
        have hHF_disj : ∀ i ℓ, ∀ k₁ ∈ Finset.Ioc i (min (i + d ℓ) Ng),
            ∀ k₂ ∈ Finset.Ioc i (min (i + d ℓ) Ng), k₁ ≠ k₂ →
            Disjoint (H i ℓ ∩ Fev i ℓ k₁) (H i ℓ ∩ Fev i ℓ k₂) := by
          intro i ℓ k₁ hk₁ k₂ hk₂ hne
          have hstep : ∀ a b, a ∈ Finset.Ioc i (min (i + d ℓ) Ng) →
              b ∈ Finset.Ioc i (min (i + d ℓ) Ng) → a < b →
              Disjoint (H i ℓ ∩ Fev i ℓ a) (H i ℓ ∩ Fev i ℓ b) := by
            intro a b ha hb hab
            rw [Set.disjoint_left]
            intro f hf₁ hf₂
            have ha_lt : a < i + d ℓ := lt_of_lt_of_le hab ((Finset.mem_Ioc.mp hb).2.trans (min_le_left _ _))
            have hnot_out : X f (tGrid a : ℝ) ∉ Bout ℓ := by
              have h2 := hf₁.2.2; rw [ite_eq_left ha_lt] at h2; exact h2
            have hin_out : X f (tGrid a : ℝ) ∈ Bout ℓ :=
              Set.mem_iInter₂.mp hf₂.2.1 a (Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioc.mp ha).1, hab⟩)
            exact hnot_out hin_out
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hstep k₁ k₂ hk₁ hk₂ hlt
          · exact (hstep k₂ k₁ hk₂ hk₁ hgt).symm
        have hHF_sub_fail : ∀ i ℓ, ∀ k ∈ Finset.Ioc i (min (i + d ℓ) Ng),
            H i ℓ ∩ Fev i ℓ k ⊆ H i ℓ ∩ FailLoop i ℓ := by
          intro i ℓ k hk f ⟨hfH, hfF⟩
          refine ⟨hfH, ?_⟩
          have h2 := hfF.2
          by_cases hlt : k < i + d ℓ
          · rw [ite_eq_left hlt] at h2
            -- `X f (tGrid i) ∈ Bmid ℓ` and `X f (tGrid k) ∉ Bout ℓ` with `i < k < i + d ℓ` contradicts `GoodLoop`!
            intro hgood
            apply h2
            set u : ℝ := ((k - i : ℕ) : ℝ) / (d ℓ : ℝ)
            have hik : i < k := (Finset.mem_Ioc.mp hk).1
            have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
              refine ⟨by positivity, (div_le_one (by exact_mod_cast hd_pos ℓ)).mpr ?_⟩
              exact_mod_cast (show k - i ≤ d ℓ by omega)
            have htime : (tGrid i : ℝ) + u * (spec ℓ).ρ ^ 2 = (tGrid k : ℝ) := by
              rw [htGrid_coe, htGrid_coe, hd_eq ℓ]
              dsimp only [u]
              have hd_ne : (d ℓ : ℝ) ≠ 0 := by exact_mod_cast (hd_pos ℓ).ne'
              have hsub : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := Nat.cast_sub hik.le
              rw [hsub]; field_simp [hd_ne]; ring
            have hdisp := goodLoop_displacement_le (spec ℓ).hρ_pos hgood hu
            rw [htime] at hdisp
            have hmid_i : dist (X f (tGrid i : ℝ)) (spec ℓ).c ≤ (spec ℓ).r_mid :=
              Metric.mem_closedBall.mp hfH.2
            have htri := dist_triangle (X f (tGrid k : ℝ)) (X f (tGrid i : ℝ)) (spec ℓ).c
            exact Metric.mem_closedBall.mpr (by linarith [(spec ℓ).hstay])
          · rw [ite_eq_right hlt] at h2
            exact h2
        -- Cover `A ∩ Survive j V` by `⋃_{(i,ℓ)} ⋃_k ((H i ℓ ∩ Fev i ℓ k) ∩ Survive k (insert ℓ V))`!
        have hstep_cov : A ∩ Survive j V ⊆
            ⋃ p ∈ Finset.Icc j Ng ×ˢ (Finset.univ \ V),
            ⋃ k ∈ Finset.Ioc p.1 (min (p.1 + d p.2) Ng),
              (H p.1 p.2 ∩ Fev p.1 p.2 k) ∩ Survive k (insert p.2 V) := by
          intro f ⟨hfA, hfS1, hfS2⟩
          -- Existence of at least one hit in `[j, Ng]` for an unvisited ball:
          have hne_V : (Finset.univ \ V).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨ℓ₀, hℓ₀⟩ := hne_V
          obtain ⟨i₀, hi₀, hhit₀⟩ := hfS1 ℓ₀ (Finset.mem_sdiff.mp hℓ₀).2
          -- Pick the minimum grid index `i ∈ Icc j Ng` where some `ℓ ∉ V` is hit:
          let hitSet : Finset ℕ := (Finset.Icc j Ng).filter fun u =>
            ∃ ℓ ∈ Finset.univ \ V, X f (tGrid u : ℝ) ∈ Bmid ℓ
          have hhit_ne : hitSet.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, ℓ₀, hℓ₀, hhit₀⟩⟩
          set i : ℕ := hitSet.min' hhit_ne
          have hi_mem : i ∈ hitSet := Finset.min'_mem hitSet hhit_ne
          have hi_Icc : i ∈ Finset.Icc j Ng := (Finset.mem_filter.mp hi_mem).1
          obtain ⟨ℓ, hℓ_sdiff, hf_hit_i⟩ := (Finset.mem_filter.mp hi_mem).2
          have hfH : f ∈ H i ℓ := by
            refine ⟨⟨hfA, ?_⟩, hf_hit_i⟩
            refine Set.mem_iInter₂.mpr fun u hu => Set.mem_iInter₂.mpr fun ℓ' hℓ' hbad => ?_
            have hu_Icc : u ∈ Finset.Icc j Ng := Finset.mem_Icc.mpr
              ⟨(Finset.mem_Ico.mp hu).1, (Finset.mem_Ico.mp hu).2.le.trans (Finset.mem_Icc.mp hi_Icc).2⟩
            have hu_hit : u ∈ hitSet := Finset.mem_filter.mpr ⟨hu_Icc, ℓ', hℓ', hbad⟩
            have hle := Finset.min'_le hitSet u hu_hit
            have hlt : u < i := (Finset.mem_Ico.mp hu).2
            omega
          -- Since `card (univ \ V) = m + 1 ≥ 2`, there is another `ℓ₂ ∈ univ \ V` with `ℓ₂ ≠ ℓ`,
          -- so `f` must hit `Bmid ℓ₂` at some `u₂ ∈ [j, Ng]`, hence `u₂ > i` and `X f (tGrid u₂) ∉ Bout ℓ`!
          have hex_other : ∃ u₂ ∈ Finset.Ioc i Ng, X f (tGrid u₂ : ℝ) ∉ Bout ℓ := by
            have hcard_er : ((Finset.univ \ V).erase ℓ).card = m := by
              rw [Finset.card_erase_of_mem hℓ_sdiff, hcard]; omega
            obtain ⟨ℓ₂, hℓ₂_er⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ \ V).erase ℓ).card)
            have hℓ₂_ne : ℓ₂ ≠ ℓ := (Finset.mem_erase.mp hℓ₂_er).1
            have hℓ₂_sdiff : ℓ₂ ∈ Finset.univ \ V := (Finset.mem_erase.mp hℓ₂_er).2
            obtain ⟨u₂, hu₂_Icc, hu₂_hit⟩ := hfS1 ℓ₂ (Finset.mem_sdiff.mp hℓ₂_sdiff).2
            have hu₂_ge : i ≤ u₂ := Finset.min'_le hitSet u₂
              (Finset.mem_filter.mpr ⟨hu₂_Icc, ℓ₂, hℓ₂_sdiff, hu₂_hit⟩)
            have hu₂_ne : u₂ ≠ i := fun heq => by
              subst heq
              exact Set.disjoint_left.mp (hmid_disj ℓ₂ ℓ hℓ₂_ne) hu₂_hit hf_hit_i
            refine ⟨u₂, Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp hu₂_Icc).2⟩, fun hout => ?_⟩
            exact Set.disjoint_left.mp (hdisj ℓ₂ ℓ hℓ₂_ne) (hmid_sub_out ℓ₂ hu₂_hit) hout
          -- Pick the first exit `k` from `Bout ℓ` in `(i, min (i + d ℓ) Ng]`, or `i + d ℓ` if none earlier!
          let exitSet : Finset ℕ := (Finset.Ioc i (min (i + d ℓ) Ng)).filter fun u =>
            X f (tGrid u : ℝ) ∉ Bout ℓ ∨ u = i + d ℓ
          have hexit_ne : exitSet.Nonempty := by
            obtain ⟨u₂, hu₂_Ioc, hu₂_not⟩ := hex_other
            by_cases hle : u₂ ≤ i + d ℓ
            · exact ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
                ⟨(Finset.mem_Ioc.mp hu₂_Ioc).1, le_min hle (Finset.mem_Ioc.mp hu₂_Ioc).2⟩,
                Or.inl hu₂_not⟩⟩
            · have hid_le : i + d ℓ ≤ Ng := by
                have := (Finset.mem_Ioc.mp hu₂_Ioc).2; omega
              exact ⟨i + d ℓ, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
                ⟨by have := hd_pos ℓ; omega, le_min le_rfl hid_le⟩, Or.inr rfl⟩⟩
          set k : ℕ := exitSet.min' hexit_ne
          have hk_mem : k ∈ exitSet := Finset.min'_mem exitSet hexit_ne
          have hk_Ioc : k ∈ Finset.Ioc i (min (i + d ℓ) Ng) := (Finset.mem_filter.mp hk_mem).1
          have hk_prop : X f (tGrid k : ℝ) ∉ Bout ℓ ∨ k = i + d ℓ := (Finset.mem_filter.mp hk_mem).2
          have hall_in_out : ∀ u ∈ Finset.Ioo i k, X f (tGrid u : ℝ) ∈ Bout ℓ := by
            intro u hu
            by_contra hnot
            have hu_Ioc : u ∈ Finset.Ioc i (min (i + d ℓ) Ng) := Finset.mem_Ioc.mpr
              ⟨(Finset.mem_Ioo.mp hu).1, (Finset.mem_Ioo.mp hu).2.le.trans (Finset.mem_Ioc.mp hk_Ioc).2⟩
            have hle := Finset.min'_le exitSet u (Finset.mem_filter.mpr ⟨hu_Ioc, Or.inl hnot⟩)
            have hlt : u < k := (Finset.mem_Ioo.mp hu).2
            omega
          have hfF : f ∈ Fev i ℓ k := by
            refine ⟨Set.mem_iInter₂.mpr hall_in_out, ?_⟩
            split_ifs with hlt
            · rcases hk_prop with h1 | h2
              · exact h1
              · omega
            · have hk_eq : k = i + d ℓ :=
                le_antisymm ((Finset.mem_Ioc.mp hk_Ioc).2.trans (min_le_left _ _)) (le_of_not_gt hlt)
              have hid_le : i + d ℓ ≤ Ng := hk_eq ▸ ((Finset.mem_Ioc.mp hk_Ioc).2.trans (min_le_right _ _))
              exact hfS2 ℓ i hi_Icc hid_le hf_hit_i
          have hfS_next : f ∈ Survive k (insert ℓ V) := by
            refine ⟨fun ℓ' hℓ' => ?_, fun ℓ' u hu hle hmid =>
              hfS2 ℓ' u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi_Icc).1.trans
                ((Finset.mem_Ioc.mp hk_Ioc).1.le.trans (Finset.mem_Icc.mp hu).1),
                (Finset.mem_Icc.mp hu).2⟩) hle hmid⟩
            have hℓ'_ne : ℓ' ≠ ℓ := fun h => hℓ' (Finset.mem_insert.mpr (Or.inl h))
            have hℓ'_notV : ℓ' ∉ V := fun h => hℓ' (Finset.mem_insert.mpr (Or.inr h))
            obtain ⟨u, hu_Icc, hu_mid⟩ := hfS1 ℓ' hℓ'_notV
            have hu_ge_i : i ≤ u := Finset.min'_le hitSet u
              (Finset.mem_filter.mpr ⟨hu_Icc, ℓ', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hℓ'_notV⟩, hu_mid⟩)
            have hu_ne_i : u ≠ i := fun heq => by
              subst heq; exact Set.disjoint_left.mp (hmid_disj ℓ' ℓ hℓ'_ne) hu_mid hf_hit_i
            have hu_ge_k : k ≤ u := by
              by_contra hlt; push Not at hlt
              have hin := hall_in_out u (Finset.mem_Ioo.mpr ⟨by omega, hlt⟩)
              exact Set.disjoint_left.mp (hdisj ℓ' ℓ hℓ'_ne) (hmid_sub_out ℓ' hu_mid) hin
            exact ⟨u, Finset.mem_Icc.mpr ⟨hu_ge_k, (Finset.mem_Icc.mp hu_Icc).2⟩, hu_mid⟩
          refine Set.mem_iUnion₂.mpr ⟨(i, ℓ), Finset.mem_product.mpr ⟨hi_Icc, hℓ_sdiff⟩, ?_⟩
          exact Set.mem_iUnion₂.mpr ⟨k, hk_Ioc, ⟨hfH, hfF⟩, hfS_next⟩
        -- Apply union bound + IH + `measure_stop_inter_shift`!
        calc μ (A ∩ Survive j V)
            ≤ μ (⋃ p ∈ Finset.Icc j Ng ×ˢ (Finset.univ \ V),
                ⋃ k ∈ Finset.Ioc p.1 (min (p.1 + d p.2) Ng),
                  (H p.1 p.2 ∩ Fev p.1 p.2 k) ∩ Survive k (insert p.2 V)) := measure_mono hstep_cov
          _ ≤ ∑ p ∈ Finset.Icc j Ng ×ˢ (Finset.univ \ V),
                μ (⋃ k ∈ Finset.Ioc p.1 (min (p.1 + d p.2) Ng),
                  (H p.1 p.2 ∩ Fev p.1 p.2 k) ∩ Survive k (insert p.2 V)) :=
              measure_biUnion_finset_le _ _
          _ ≤ ∑ p ∈ Finset.Icc j Ng ×ˢ (Finset.univ \ V),
                ∑ k ∈ Finset.Ioc p.1 (min (p.1 + d p.2) Ng),
                  μ ((H p.1 p.2 ∩ Fev p.1 p.2 k) ∩ Survive k (insert p.2 V)) :=
              Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
          _ ≤ ∑ p ∈ Finset.Icc j Ng ×ˢ (Finset.univ \ V),
                ∑ k ∈ Finset.Ioc p.1 (min (p.1 + d p.2) Ng),
                  μ (H p.1 p.2 ∩ Fev p.1 p.2 k) * q ^ (m - 1) := by
              refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk => ?_
              have hp_Icc : p.1 ∈ Finset.Icc j Ng := (Finset.mem_product.mp hp).1
              have hp_sdiff : p.2 ∈ Finset.univ \ V := (Finset.mem_product.mp hp).2
              have hcard' : (Finset.univ \ insert p.2 V).card = m := by
                have heq : Finset.univ \ insert p.2 V = (Finset.univ \ V).erase p.2 := by
                  ext x; simp
                rw [heq, Finset.card_erase_of_mem hp_sdiff, hcard]; omega
              exact ih hm1 k (insert p.2 V) (H p.1 p.2 ∩ Fev p.1 p.2 k) hcard'
                ((hH_meas p.1 p.2).inter (hF_meas p.1 p.2 k))
                (hHF_stop p.1 hp_Icc p.2 k hk)
          _ = ∑ p ∈ Finset.Icc j Ng ×ˢ (Finset.univ \ V),
                (∑ k ∈ Finset.Ioc p.1 (min (p.1 + d p.2) Ng),
                  μ (H p.1 p.2 ∩ Fev p.1 p.2 k)) * q ^ (m - 1) := by
              refine Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ p ∈ Finset.Icc j Ng ×ˢ (Finset.univ \ V),
                (μ (H p.1 p.2) * q) * q ^ (m - 1) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp_Icc : p.1 ∈ Finset.Icc j Ng := (Finset.mem_product.mp hp).1
              have hsum_k : ∑ k ∈ Finset.Ioc p.1 (min (p.1 + d p.2) Ng),
                  μ (H p.1 p.2 ∩ Fev p.1 p.2 k) ≤ μ (H p.1 p.2) * q := by
                rw [← measure_biUnion_finset (hHF_disj p.1 p.2)
                  (fun k _ => (hH_meas p.1 p.2).inter (hF_meas p.1 p.2 k))]
                calc μ (⋃ k ∈ Finset.Ioc p.1 (min (p.1 + d p.2) Ng), H p.1 p.2 ∩ Fev p.1 p.2 k)
                    ≤ μ (H p.1 p.2 ∩ FailLoop p.1 p.2) :=
                      measure_mono (Set.iUnion₂_subset (hHF_sub_fail p.1 p.2))
                  _ = μ (H p.1 p.2) * q := by
                      dsimp only [FailLoop, μ, q]
                      rw [← hH_stop p.1 hp_Icc p.2,
                        measure_stop_inter_shift hB (tGrid p.1) (hH_meas p.1 p.2)
                          (measurableSet_GoodLoop.compl.preimage (measurable_scaleMap2 _)),
                        hH_stop p.1 hp_Icc p.2,
                        (measurePreserving_scaleMap2 hB (hsScale_ne0 p.2)).measure_preimage
                          measurableSet_GoodLoop.compl.nullMeasurableSet]
              exact mul_le_mul_left hsum_k _
          _ = (∑ p ∈ Finset.Icc j Ng ×ˢ (Finset.univ \ V), μ (H p.1 p.2)) * q ^ m := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hm1]
          _ ≤ μ A * q ^ m := mul_le_mul_left hH_sum_le _
          _ = μ A * q ^ (m + 1 - 1) := by simp
  -- Combine `hcov` and `hind L hL 0 ∅ univ`:
  have hS0 : μ (Survive 0 ∅) ≤ q ^ (L - 1) := by
    have hcard : (Finset.univ \ (∅ : Finset (Fin L))).card = L := by simp
    have h := hind L hL 0 ∅ Set.univ hcard MeasurableSet.univ rfl
    rwa [Set.univ_inter, measure_univ, one_mul] at h
  calc μ (BadMultiBall spec)
      ≤ μ (OscBadUnit γ₀ n ∪ Survive 0 ∅) := measure_mono hcov
    _ ≤ μ (OscBadUnit γ₀ n) + μ (Survive 0 ∅) := measure_union_le _ _
    _ ≤ ENNReal.ofReal η + q ^ (L - 1) := add_le_add hOsc_lt.le hS0
    _ = q ^ (L - 1) + ENNReal.ofReal η := add_comm _ _

end

end Conjectures.BrownianBuriedPoints.ExposedMultiBall
