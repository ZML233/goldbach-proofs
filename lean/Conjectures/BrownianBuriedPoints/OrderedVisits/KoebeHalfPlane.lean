import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.BrownianBuriedPoints.OrderedVisits.KoebeCore

namespace Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe

open MeasureTheory Set Topology Filter Metric Complex
open scoped ENNReal NNReal Real

noncomputable section

/-- Upper half-plane `ℍ = {z : ℂ | 0 < z.im}`. -/
def UHP : Set ℂ := {z : ℂ | 0 < z.im}

lemma isOpen_UHP : IsOpen UHP := isOpen_lt continuous_const Complex.continuous_im

/-- Cayley transform `ball 0 1 → UHP`. -/
def cayley (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

/-- Inverse Cayley transform `UHP → ball 0 1`. -/
def invCayley (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

lemma cayley_denom_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have : w = 1 := (sub_eq_zero.mp h).symm
  rw [this, norm_one] at hw
  exact lt_irrefl 1 hw

lemma invCayley_denom_ne_zero {z : ℂ} (hz : z ∈ UHP) : z + Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
  have hz' : 0 < z.im := hz
  linarith

lemma cayley_mem_UHP {w : ℂ} (hw : ‖w‖ < 1) : cayley w ∈ UHP := by
  change 0 < (cayley w).im
  have hden := cayley_denom_ne_zero hw
  have hnsq_pos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hden
  have him : (cayley w).im = (1 - ‖w‖ ^ 2) / Complex.normSq (1 - w) := by
    dsimp only [cayley]
    rw [Complex.div_im]
    have hnum : (Complex.I * (1 + w)).im * (1 - w).re - (Complex.I * (1 + w)).re * (1 - w).im =
        1 - ‖w‖ ^ 2 := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [← sub_div, hnum]
  rw [him]
  exact div_pos (by nlinarith [norm_nonneg w]) hnsq_pos

lemma invCayley_mem_ball {z : ℂ} (hz : z ∈ UHP) : invCayley z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, invCayley, norm_div]
  have hden := invCayley_denom_ne_zero hz
  rw [div_lt_one (norm_pos_iff.mpr hden)]
  have hsq : ‖z - Complex.I‖ ^ 2 < ‖z + Complex.I‖ ^ 2 := by
    have hid : ‖z + Complex.I‖ ^ 2 - ‖z - Complex.I‖ ^ 2 = 4 * z.im := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.I_re, Complex.I_im]
      ring
    have hz' : 0 < z.im := hz
    linarith
  nlinarith [norm_nonneg (z - Complex.I), norm_nonneg (z + Complex.I)]

lemma one_sub_norm_sq_invCayley {z : ℂ} (hz : z ∈ UHP) :
    1 - ‖invCayley z‖ ^ 2 = 4 * z.im / ‖z + Complex.I‖ ^ 2 := by
  have hden_pos : 0 < ‖z + Complex.I‖ := norm_pos_iff.mpr (invCayley_denom_ne_zero hz)
  dsimp only [invCayley]
  rw [norm_div, div_pow]
  have hid : ‖z + Complex.I‖ ^ 2 - ‖z - Complex.I‖ ^ 2 = 4 * z.im := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im]
    ring
  field_simp [hden_pos.ne']
  linarith

lemma cayley_invCayley {z : ℂ} (hz : z ∈ UHP) : cayley (invCayley z) = z := by
  have h1 := invCayley_denom_ne_zero hz
  have h2 := cayley_denom_ne_zero (by simpa [Metric.mem_ball, dist_zero_right] using invCayley_mem_ball hz)
  dsimp only [cayley, invCayley] at h2 ⊢
  field_simp [h1, h2]
  ring_nf

lemma invCayley_cayley {w : ℂ} (hw : ‖w‖ < 1) : invCayley (cayley w) = w := by
  have h1 := cayley_denom_ne_zero hw
  have h2 := invCayley_denom_ne_zero (cayley_mem_UHP hw)
  dsimp only [cayley, invCayley] at h2 ⊢
  field_simp [h1, h2]
  ring

lemma cayley_bijOn : Set.BijOn cayley (Metric.ball 0 1) UHP :=
  ⟨fun _ hw => cayley_mem_UHP (by simpa [Metric.mem_ball, dist_zero_right] using hw),
    fun w₁ hw₁ w₂ hw₂ heq => by
      have h1 : ‖w₁‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw₁
      have h2 : ‖w₂‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw₂
      rw [← invCayley_cayley h1, ← invCayley_cayley h2, heq],
    fun z hz => ⟨invCayley z, invCayley_mem_ball hz, cayley_invCayley hz⟩⟩

lemma cayley_hasDerivAt {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt cayley (2 * Complex.I / (1 - w) ^ 2) w := by
  have hden := cayley_denom_ne_zero hw
  have hnum : HasDerivAt (fun t : ℂ => Complex.I * (1 + t)) Complex.I w := by
    have := ((hasDerivAt_const w (1 : ℂ)).add (hasDerivAt_id w)).const_mul Complex.I
    simpa using this
  have hden_d : HasDerivAt (fun t : ℂ => 1 - t) (-1) w :=
    ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)).congr_deriv (by ring)
  have hq : HasDerivAt cayley _ w := hnum.div hden_d hden
  refine hq.congr_deriv ?_
  ring

lemma cayley_differentiableOn : DifferentiableOn ℂ cayley (Metric.ball 0 1) :=
  fun _ hw => (cayley_hasDerivAt (by simpa [Metric.mem_ball, dist_zero_right] using hw)).differentiableAt.differentiableWithinAt

lemma cayley_zero : cayley 0 = Complex.I := by simp [cayley]

lemma invCayley_I : invCayley Complex.I = 0 := by simp [invCayley]

/-- For a closed nonempty `S ⊆ ℂ` and `x ∉ S`, `V := connectedComponentIn Sᶜ x` is open
and for every `p ∈ V`, `Metric.infDist p Vᶜ = Metric.infDist p S`. -/
lemma infDist_connectedComponentIn_eq {S : Set ℂ} (hSc : IsClosed S) (hSne : S.Nonempty)
    {x : ℂ} (_hx : x ∉ S) {p : ℂ} (hp : p ∈ connectedComponentIn Sᶜ x) :
    Metric.infDist p (connectedComponentIn Sᶜ x)ᶜ = Metric.infDist p S := by
  set V : Set ℂ := connectedComponentIn Sᶜ x
  have hV_sub : V ⊆ Sᶜ := connectedComponentIn_subset Sᶜ x
  have hS_sub : S ⊆ Vᶜ := Set.subset_compl_comm.mp hV_sub
  apply le_antisymm
  · exact Metric.infDist_le_infDist_of_subset hS_sub hSne
  · rw [Metric.le_infDist (hSne.mono hS_sub)]
    intro q hq
    by_contra hlt; push Not at hlt
    set R : ℝ := Metric.infDist p S
    have hR_pos : 0 < R := (hSc.notMem_iff_infDist_pos hSne).mp (hV_sub hp)
    have hball_sub_Sc : Metric.ball p R ⊆ Sᶜ := by
      intro w hw hwS
      have hle : R ≤ dist p w := Metric.infDist_le_dist_of_mem hwS
      rw [Metric.mem_ball, dist_comm] at hw
      linarith
    have hball_sub_V : Metric.ball p R ⊆ V := by
      have hconn : IsConnected (Metric.ball p R) :=
        (convex_ball p R).isConnected ⟨p, Metric.mem_ball_self hR_pos⟩
      have hcc_eq : connectedComponentIn Sᶜ p = V := (connectedComponentIn_eq hp).symm
      rw [← hcc_eq]
      exact hconn.isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hR_pos) hball_sub_Sc
    exact hq (hball_sub_V (by rw [Metric.mem_ball, dist_comm]; exact hlt))

/-- Global Koebe clearance lower bound on `UHP`:
for `z ∈ UHP` with `exp (-l) ≤ ‖z‖ ≤ 1` and `(2 : ℝ)⁻¹ ^ (j + 1) ≤ z.im / ‖z‖`,
`Metric.infDist (g z) Vᶜ ≥ (δ / 256) * exp (-2 * l) * (2 : ℝ)⁻¹ ^ (2 * j)`. -/
lemma halfPlane_clearance_lb {V : Set ℂ} (hVne : Vᶜ.Nonempty)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UHP) (hbij : Set.BijOn g UHP V)
    {δ l : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ Metric.infDist (g Complex.I) Vᶜ)
    {j : ℕ} {z : ℂ} (hz : z ∈ UHP)
    (hz_lo : Real.exp (-l) ≤ ‖z‖) (hz_hi : ‖z‖ ≤ 1)
    (hz_sin : (2 : ℝ)⁻¹ ^ (j + 1) ≤ z.im / ‖z‖) :
    (δ / 256) * Real.exp (-2 * l) * (2 : ℝ)⁻¹ ^ (2 * j) ≤ Metric.infDist (g z) Vᶜ := by
  let f : ℂ → ℂ := g ∘ cayley
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    hg.comp cayley_differentiableOn cayley_bijOn.mapsTo
  have hf_bij : Set.BijOn f (Metric.ball 0 1) V := hbij.comp cayley_bijOn
  have hf_img : f '' Metric.ball 0 1 = V := hf_bij.image_eq
  have hf0 : f 0 = g Complex.I := by simp [f, cayley_zero]
  -- Upper bound `δ ≤ ‖deriv f 0‖` via Schwarz lemma on `ball (f 0) δ ⊆ V`
  have hδ_le_deriv : δ ≤ ‖deriv f 0‖ := by
    have hball_sub : Metric.ball (f 0) δ ⊆ f '' Metric.ball 0 1 := by
      rw [hf_img, hf0]
      intro y hy
      by_contra hnot
      have hle : Metric.infDist (g Complex.I) Vᶜ ≤ dist (g Complex.I) y :=
        Metric.infDist_le_dist_of_mem hnot
      rw [Metric.mem_ball, dist_comm] at hy
      linarith
    have hs := (schwarz_ball_bounds hf_diff hf_bij.injOn (Metric.mem_ball_self zero_lt_one) hδ hball_sub).1
    simpa using hs
  -- Evaluate at `w = invCayley z ∈ ball 0 1`
  set w : ℂ := invCayley z
  have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 := invCayley_mem_ball hz
  have hw_lt1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw_mem
  have hfw : f w = g z := by simp [f, w, cayley_invCayley hz]
  have hk_inf := koebe_infDist_lower hf_diff hf_bij.injOn (by rwa [hf_img]) hw_mem
  rw [hf_img, hfw] at hk_inf
  have hk_dist := (koebe_distortion_deriv hf_diff hf_bij.injOn hw_mem).1
  have h1mw2_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h1pw_pos : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
  have h1pw_lt2 : 1 + ‖w‖ < 2 := by linarith
  -- Algebraic lower bound `(1 - ‖w‖^2)^2 / 64 ≤ (1/4) * (1 - ‖w‖^2) * ((1 - ‖w‖) / (1 + ‖w‖)^3)`
  have hfactor : (1 - ‖w‖ ^ 2) ^ 2 / 64 ≤
      (1 / 4) * (1 - ‖w‖ ^ 2) * ((1 - ‖w‖) / (1 + ‖w‖) ^ 3) := by
    have hnum_eq : (1 - ‖w‖ ^ 2) * (1 - ‖w‖) = (1 - ‖w‖ ^ 2) ^ 2 / (1 + ‖w‖) := by
      have : 1 - ‖w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) := by ring
      field_simp [h1pw_pos.ne']; linarith
    have hrhs_eq : (1 / 4) * (1 - ‖w‖ ^ 2) * ((1 - ‖w‖) / (1 + ‖w‖) ^ 3) =
        (1 - ‖w‖ ^ 2) ^ 2 / (4 * (1 + ‖w‖) ^ 4) := by
      have : 1 - ‖w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) := by ring
      field_simp [h1pw_pos.ne']
      ring
    rw [hrhs_eq]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    have h1 : (1 + ‖w‖) ^ 2 ≤ 4 := by nlinarith
    have h2 : (1 + ‖w‖) ^ 4 ≤ 16 := by
      have : (1 + ‖w‖) ^ 4 = ((1 + ‖w‖) ^ 2) ^ 2 := by ring
      nlinarith
    linarith
  -- Lower bound `1 - ‖w‖^2 ≥ exp (-l) * 2^{-(j+1)}`
  have h1mw2_lb : Real.exp (-l) * (2 : ℝ)⁻¹ ^ (j + 1) ≤ 1 - ‖w‖ ^ 2 := by
    rw [one_sub_norm_sq_invCayley hz]
    have hnorm_zI : ‖z + Complex.I‖ ≤ 2 := by
      calc ‖z + Complex.I‖ ≤ ‖z‖ + ‖Complex.I‖ := norm_add_le z Complex.I
        _ ≤ 1 + 1 := by rw [Complex.norm_I]; linarith
        _ = 2 := by norm_num
    have hden_pos : 0 < ‖z + Complex.I‖ ^ 2 := by
      have := norm_pos_iff.mpr (invCayley_denom_ne_zero hz); positivity
    have hden_le4 : ‖z + Complex.I‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (z + Complex.I)]
    have hz_im_ge : Real.exp (-l) * (2 : ℝ)⁻¹ ^ (j + 1) ≤ z.im := by
      have hz_pos : 0 < ‖z‖ := (Real.exp_pos (-l)).trans_le hz_lo
      have h1 : ‖z‖ * (2 : ℝ)⁻¹ ^ (j + 1) ≤ z.im := by
        have := (le_div_iff₀ hz_pos).mp hz_sin; linarith
      have h2 : Real.exp (-l) * (2 : ℝ)⁻¹ ^ (j + 1) ≤ ‖z‖ * (2 : ℝ)⁻¹ ^ (j + 1) :=
        mul_le_mul_of_nonneg_right hz_lo (by positivity)
      linarith
    have hz_im_pos : 0 < z.im := hz
    calc Real.exp (-l) * (2 : ℝ)⁻¹ ^ (j + 1) ≤ z.im := hz_im_ge
      _ = 4 * z.im / 4 := by ring
      _ ≤ 4 * z.im / ‖z + Complex.I‖ ^ 2 :=
          div_le_div_of_nonneg_left (by linarith) hden_pos hden_le4
  -- Square and combine!
  have hsq_lb : (1 / 4) * Real.exp (-2 * l) * (2 : ℝ)⁻¹ ^ (2 * j) ≤ (1 - ‖w‖ ^ 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) h1mw2_lb 2
    have hlhs : (Real.exp (-l) * (2 : ℝ)⁻¹ ^ (j + 1)) ^ 2 =
        (1 / 4) * Real.exp (-2 * l) * (2 : ℝ)⁻¹ ^ (2 * j) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul]
      have he : (2 : ℕ) * (-l) = -2 * l := by push_cast; ring
      have hp : (2 : ℝ)⁻¹ ^ ((j + 1) * 2) = (1 / 4) * (2 : ℝ)⁻¹ ^ (2 * j) := by
        rw [show (j + 1) * 2 = 2 * j + 2 by ring, pow_add]; norm_num; ring
      rw [he, hp]; ring
    linarith
  have hstep1 : (1 - ‖w‖ ^ 2) ^ 2 / 64 * δ ≤ Metric.infDist (g z) Vᶜ := by
    calc (1 - ‖w‖ ^ 2) ^ 2 / 64 * δ
        ≤ (1 - ‖w‖ ^ 2) ^ 2 / 64 * ‖deriv f 0‖ :=
          mul_le_mul_of_nonneg_left hδ_le_deriv (by positivity)
      _ ≤ ((1 / 4) * (1 - ‖w‖ ^ 2) * ((1 - ‖w‖) / (1 + ‖w‖) ^ 3)) * ‖deriv f 0‖ :=
          mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
      _ = (1 / 4) * (1 - ‖w‖ ^ 2) * (((1 - ‖w‖) / (1 + ‖w‖) ^ 3) * ‖deriv f 0‖) := by ring
      _ ≤ (1 / 4) * (1 - ‖w‖ ^ 2) * ‖deriv f w‖ :=
          mul_le_mul_of_nonneg_left hk_dist (by positivity)
      _ ≤ Metric.infDist (g z) Vᶜ := hk_inf
  have hstep0 : (δ / 256) * Real.exp (-2 * l) * (2 : ℝ)⁻¹ ^ (2 * j) ≤ (1 - ‖w‖ ^ 2) ^ 2 / 64 * δ := by
    have : (δ / 256) * Real.exp (-2 * l) * (2 : ℝ)⁻¹ ^ (2 * j) =
        ((1 / 4) * Real.exp (-2 * l) * (2 : ℝ)⁻¹ ^ (2 * j)) / 64 * δ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq_lb (by norm_num)) hδ.le
  linarith

/-- Every `y ∈ (0, 1]` lies in `[2^{-(j+1)}, 2^{-j}]` for some `j : ℕ`. -/
lemma exists_dyadic_sin_band {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ∃ j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) ≤ y ∧ y ≤ (2 : ℝ)⁻¹ ^ j := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_y : Real.log y ≤ 0 := Real.log_nonpos hy0.le hy1
  set x : ℝ := -Real.log y / Real.log 2
  have hx_nn : 0 ≤ x := div_nonneg (by linarith) hlog2.le
  set j : ℕ := Nat.floor x
  refine ⟨j, ?_, ?_⟩
  · have hlt : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
    have h1 : -Real.log y < ((j : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hlt
    have h2 : Real.log ((2 : ℝ)⁻¹ ^ (j + 1)) < Real.log y := by
      rw [Real.log_pow, Real.log_inv]; push_cast; linarith
    exact ((Real.log_lt_log_iff (by positivity) hy0).mp h2).le
  · have hle : (j : ℝ) ≤ x := Nat.floor_le hx_nn
    have h1 : (j : ℝ) * Real.log 2 ≤ -Real.log y := (le_div_iff₀ hlog2).mp hle
    have h2 : Real.log y ≤ Real.log ((2 : ℝ)⁻¹ ^ j) := by
      rw [Real.log_pow, Real.log_inv]; linarith
    exact (Real.log_le_log_iff hy0 (by positivity)).mp h2

/-- Elementary chord-arc bound `‖exp (a * I) - exp (b * I)‖ ≤ |a - b|`. -/
lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hdiff : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    push_cast; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
  rw [hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set t : ℝ := a - b
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul' (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      have hpyth := Real.sin_sq_add_cos_sq (t / 2)
      linarith
    have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      have := Real.sin_two_mul (t / 2)
      rwa [show 2 * (t / 2) = t by ring] at this
    have hpyth := Real.sin_sq_add_cos_sq (t / 2)
    rw [hcos, hsin]
    nlinarith [sq_nonneg (Real.sin (t / 2))]
  have hle_sin : |2 * Real.sin (t / 2)| ≤ |t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := Real.abs_sin_le_abs (x := t / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  have hnorm_eq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = |2 * Real.sin (t / 2)| := by
    nlinarith [sq_abs (2 * Real.sin (t / 2)), norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg (2 * Real.sin (t / 2))]
  rw [hnorm_eq]; exact hle_sin

/-- Half-plane Schwarz contraction around a center `z₀ ∈ UHP`:
if `ball (g z₀) R ⊆ V` and `y ∈ ball (g z₀) (R / 20)`, then `‖gInv y - z₀‖ ≤ (2 / 19) * z₀.im`. -/
lemma halfPlane_schwarz_ball {V : Set ℂ} (hV : IsOpen V)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UHP) (hbij : Set.BijOn g UHP V)
    {z₀ : ℂ} (hz₀ : z₀ ∈ UHP) {R : ℝ} (hR : 0 < R)
    (hball : Metric.ball (g z₀) R ⊆ V) {y : ℂ} (hy : y ∈ Metric.ball (g z₀) (R / 20)) :
    y ∈ V ∧ ‖Function.invFunOn g UHP y - z₀‖ < z₀.im / 8 := by
  have hyR : y ∈ Metric.ball (g z₀) R := Metric.ball_subset_ball (by linarith) hy
  have hyV : y ∈ V := hball hyR
  refine ⟨hyV, ?_⟩
  obtain ⟨hbij_inv, hleft, _, _, hinv_diff, _⟩ :=
    holo_inv_differentiableOn isOpen_UHP hV hg hbij
  set gInv := Function.invFunOn g UHP
  -- Holomorphic map `ψ₀ z := (z - z₀) / (z - conj z₀)` from `UHP` into `ball 0 1` with `ψ₀ z₀ = 0`!
  let ψ₀ : ℂ → ℂ := fun z => (z - z₀) / (z - starRingEnd ℂ z₀)
  have hden_ne : ∀ z ∈ UHP, z - starRingEnd ℂ z₀ ≠ 0 := by
    intro z hz h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add] at him
    have hz' : 0 < z.im := hz
    have hz₀' : 0 < z₀.im := hz₀
    linarith
  have hψ₀_maps : Set.MapsTo ψ₀ UHP (Metric.ball 0 1) := by
    intro z hz
    dsimp only [ψ₀]
    rw [Metric.mem_ball, dist_zero_right, norm_div, div_lt_one (norm_pos_iff.mpr (hden_ne z hz))]
    have hid : ‖z - starRingEnd ℂ z₀‖ ^ 2 - ‖z - z₀‖ ^ 2 = 4 * z.im * z₀.im := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      ring
    have hpos : 0 < 4 * z.im * z₀.im := by
      have hz' : 0 < z.im := hz; have hz₀' : 0 < z₀.im := hz₀; positivity
    nlinarith [norm_nonneg (z - z₀), norm_nonneg (z - starRingEnd ℂ z₀)]
  have hψ₀_diff : DifferentiableOn ℂ ψ₀ UHP :=
    (differentiableOn_id.sub (differentiableOn_const z₀)).div
      (differentiableOn_id.sub (differentiableOn_const (starRingEnd ℂ z₀))) hden_ne
  let F : ℂ → ℂ := fun u => ψ₀ (gInv (g z₀ + (R : ℂ) * u))
  have hlin_maps : Set.MapsTo (fun u : ℂ => g z₀ + (R : ℂ) * u) (Metric.ball 0 1) (Metric.ball (g z₀) R) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR]
    nlinarith
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    hψ₀_diff.comp (hinv_diff.comp ((differentiableOn_const _).add (differentiableOn_id.const_mul (R : ℂ)))
      (hlin_maps.mono_right hball)) (fun u hu => hbij_inv.mapsTo (hball (hlin_maps hu)))
  have hF_maps : Set.MapsTo F (Metric.ball 0 1) (Metric.ball 0 1) := fun u hu =>
    hψ₀_maps (hbij_inv.mapsTo (hball (hlin_maps hu)))
  have hF0 : F 0 = 0 := by
    dsimp only [F, ψ₀]
    rw [mul_zero, add_zero, hleft z₀ hz₀, sub_self, zero_div]
  have hsch : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖F u‖ ≤ ‖u‖ := fun u hu =>
    Complex.norm_le_norm_of_mapsTo_ball hF_diff (hF_maps.mono_right Metric.ball_subset_closedBall) hF0
      (by simpa [Metric.mem_ball, dist_zero_right] using hu)
  set u : ℂ := (y - g z₀) / (R : ℂ)
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hu_norm : ‖u‖ < 1 / 20 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_lt_iff₀ hR]
    linarith
  have hu_mem : u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hval : g z₀ + (R : ℂ) * u = y := by
    dsimp only [u]; field_simp [Complex.ofReal_ne_zero.mpr hR.ne']; ring
  have hbound : ‖ψ₀ (gInv y)‖ < 1 / 20 := by
    have := hsch u hu_mem
    dsimp only [F] at this
    rw [hval] at this
    exact this.trans_lt hu_norm
  set z : ℂ := gInv y
  have hzU : z ∈ UHP := hbij_inv.mapsTo hyV
  dsimp only [ψ₀] at hbound
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr (hden_ne z hzU))] at hbound
  have htri : ‖z - starRingEnd ℂ z₀‖ ≤ ‖z - z₀‖ + 2 * z₀.im := by
    have hdiff_conj : ‖z₀ - starRingEnd ℂ z₀‖ = 2 * z₀.im := by
      have heq : z₀ - starRingEnd ℂ z₀ = ((2 * z₀.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_of_pos (by have : 0 < z₀.im := hz₀; linarith)]
    calc ‖z - starRingEnd ℂ z₀‖ = ‖(z - z₀) + (z₀ - starRingEnd ℂ z₀)‖ := by congr 1; ring
      _ ≤ ‖z - z₀‖ + ‖z₀ - starRingEnd ℂ z₀‖ := norm_add_le _ _
      _ = ‖z - z₀‖ + 2 * z₀.im := by rw [hdiff_conj]
  have hz₀_im : 0 < z₀.im := hz₀
  linarith

/-- Explicit 2048-ball Whitney cover of the dyadic angular arc `{z ∈ UHP | ‖z‖ = exp p, 2^{-(j+1)} ≤ z.im / ‖z‖ ≤ 2^{-j}}`. -/
def dyadicArcCenter (g : ℂ → ℂ) (p : ℤ) (j : ℕ) (α : Fin 2048) : ℂ :=
  let a : ℝ := (2 : ℝ)⁻¹ ^ (j + 1)
  let b : ℝ := min (Real.pi / 2) (2 * (2 : ℝ)⁻¹ ^ j)
  let m : ℕ := if α.1 < 1024 then α.1 else α.1 - 1024
  let θ : ℝ := a + ((m : ℝ) + 1 / 2) * ((b - a) / 1024)
  let ψ : ℝ := if α.1 < 1024 then θ else Real.pi - θ
  g ((Real.exp (p : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))

set_option maxHeartbeats 600000 in
/-- Properties of the 2048-ball dyadic Whitney cover `dyadicArcCenter`:
1. Every center `c α` lies in `V`, with `r α := infDist (c α) Vᶜ / 10 ≥ (δ / 10240) * exp (-2 l) * 2^{-2 j}`.
2. Every `z ∈ UHP` with `‖z‖ = exp p` and `z.im / ‖z‖ ∈ [2^{-(j+1)}, 2^{-j}]` satisfies
   `∃ α : Fin 2048, g z ∈ ball (c α) (r α / 4)`.
3. Every `y ∈ ball (c α) (r α / 2)` lies in `V` and satisfies
   `|Real.log ‖gInv y‖ - p| < 1 / 2` and `(gInv y).im / ‖gInv y‖ < 4 * 2^{-j}`. -/
lemma dyadicArcCover_spec {V : Set ℂ} (hV : IsOpen V) (hVne : Vᶜ.Nonempty)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UHP) (hbij : Set.BijOn g UHP V)
    {δ l : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ Metric.infDist (g Complex.I) Vᶜ)
    {p : ℤ} (hp_lo : -l ≤ (p : ℝ)) (hp_hi : (p : ℝ) ≤ 0) (j : ℕ) :
    let c := dyadicArcCenter g p j
    let r := fun α : Fin 2048 => Metric.infDist (c α) Vᶜ / 10
    (∀ α : Fin 2048,
      c α ∈ V ∧
      (δ / 10240) * Real.exp (-2 * l) * (2 : ℝ)⁻¹ ^ (2 * j) ≤ r α ∧
      ∀ y ∈ Metric.ball (c α) (r α / 2),
        y ∈ V ∧
        |Real.log ‖Function.invFunOn g UHP y‖ - (p : ℝ)| < 1 / 2 ∧
        (Function.invFunOn g UHP y).im / ‖Function.invFunOn g UHP y‖ < 4 * (2 : ℝ)⁻¹ ^ j) ∧
    (∀ z ∈ UHP, ‖z‖ = Real.exp (p : ℝ) →
      (2 : ℝ)⁻¹ ^ (j + 1) ≤ z.im / ‖z‖ → z.im / ‖z‖ ≤ (2 : ℝ)⁻¹ ^ j →
      ∃ α : Fin 2048, g z ∈ Metric.ball (c α) (r α / 4)) := by
  intro c r
  set R : ℝ := Real.exp (p : ℝ)
  have hR_pos : 0 < R := Real.exp_pos _
  have hR_lo : Real.exp (-l) ≤ R := Real.exp_le_exp.mpr hp_lo
  have hR_hi : R ≤ 1 := Real.exp_le_one_iff.mpr hp_hi
  set a : ℝ := (2 : ℝ)⁻¹ ^ (j + 1)
  set b : ℝ := min (Real.pi / 2) (2 * (2 : ℝ)⁻¹ ^ j)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_le_half : a ≤ 1 / 2 := by
    dsimp [a]
    rw [pow_succ']
    have hpow : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have ha_le_b : a ≤ b := by
    dsimp [b]
    refine le_min (by linarith) ?_
    dsimp [a]; rw [pow_succ']; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) j]
  have hb_le_pi2 : b ≤ Real.pi / 2 := min_le_left _ _
  have hb_le_2 : b ≤ 2 * (2 : ℝ)⁻¹ ^ j := min_le_right _ _
  -- Preimage point `z₀ α ∈ UHP` of `c α = g (z₀ α)`
  let θ_of : Fin 2048 → ℝ := fun α =>
    let m : ℕ := if α.1 < 1024 then α.1 else α.1 - 1024
    a + ((m : ℝ) + 1 / 2) * ((b - a) / 1024)
  let ψ_of : Fin 2048 → ℝ := fun α => if α.1 < 1024 then θ_of α else Real.pi - θ_of α
  let z₀ : Fin 2048 → ℂ := fun α => (R : ℂ) * Complex.exp ((ψ_of α : ℂ) * Complex.I)
  have hc_eq : ∀ α, c α = g (z₀ α) := fun _ => rfl
  have hθ_range : ∀ α : Fin 2048, a ≤ θ_of α ∧ θ_of α ≤ b := by
    intro α
    dsimp only [θ_of]
    set m : ℕ := if α.1 < 1024 then α.1 else α.1 - 1024
    have hm_lt : m < 1024 := by dsimp only [m]; split_ifs <;> omega
    have hm_r : (m : ℝ) + 1 / 2 ≤ 1024 := by
      have : (m : ℝ) ≤ 1023 := by exact_mod_cast Nat.le_of_lt_succ (by omega : m < 1024)
      linarith
    have hba : 0 ≤ b - a := by linarith
    constructor
    · nlinarith [Nat.cast_nonneg (α := ℝ) m]
    · have : ((m : ℝ) + 1 / 2) * ((b - a) / 1024) ≤ b - a := by nlinarith
      linarith
  have hsin_ψ : ∀ α : Fin 2048, Real.sin (ψ_of α) = Real.sin (θ_of α) := fun α => by
    dsimp only [ψ_of]; split_ifs
    · rfl
    · exact Real.sin_pi_sub (θ_of α)
  have hsin_lb : ∀ α : Fin 2048, (2 : ℝ)⁻¹ ^ (j + 2) ≤ Real.sin (θ_of α) := by
    intro α
    have h1 := Real.mul_le_sin (ha_pos.le.trans (hθ_range α).1) ((hθ_range α).2.trans hb_le_pi2)
    have h2 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    have h3 : (1 / 2 : ℝ) * a ≤ (2 / Real.pi) * θ_of α := by
      nlinarith [(hθ_range α).1]
    have h4 : (2 : ℝ)⁻¹ ^ (j + 2) = (1 / 2 : ℝ) * a := by
      dsimp [a]; rw [pow_succ']; ring
    linarith
  have hsin_ub : ∀ α : Fin 2048, Real.sin (θ_of α) ≤ 2 * (2 : ℝ)⁻¹ ^ j := fun α => by
    have h1 := Real.sin_le (ha_pos.le.trans (hθ_range α).1)
    linarith [(hθ_range α).2]
  have hz₀_norm : ∀ α, ‖z₀ α‖ = R := fun α => by
    dsimp only [z₀]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz₀_im : ∀ α, (z₀ α).im = R * Real.sin (θ_of α) := fun α => by
    dsimp only [z₀]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, hsin_ψ α]
  have hz₀_UHP : ∀ α, z₀ α ∈ UHP := fun α => by
    change 0 < (z₀ α).im
    rw [hz₀_im α]
    exact mul_pos hR_pos ((by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j + 2)).trans_le (hsin_lb α))
  have hr_lb : ∀ α : Fin 2048, (δ / 10240) * Real.exp (-2 * l) * (2 : ℝ)⁻¹ ^ (2 * j) ≤ r α := by
    intro α
    have hcl := halfPlane_clearance_lb hVne hg hbij hδ hδ_le (j := j + 1) (hz₀_UHP α)
      (by rw [hz₀_norm α]; exact hR_lo) (by rw [hz₀_norm α]; exact hR_hi)
      (by rw [hz₀_im α, hz₀_norm α, mul_div_cancel_left₀ _ hR_pos.ne']; exact hsin_lb α)
    have hpow : (2 : ℝ)⁻¹ ^ (2 * (j + 1)) = (1 / 4) * (2 : ℝ)⁻¹ ^ (2 * j) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]; norm_num; ring
    rw [hpow] at hcl
    dsimp only [r]; rw [hc_eq α]
    linarith
  have hr_pos : ∀ α : Fin 2048, 0 < r α := fun α =>
    (by positivity : 0 < (δ / 10240) * Real.exp (-2 * l) * (2 : ℝ)⁻¹ ^ (2 * j)).trans_le (hr_lb α)
  constructor
  · intro α
    refine ⟨by rw [hc_eq α]; exact hbij.mapsTo (hz₀_UHP α), hr_lb α, ?_⟩
    intro y hy
    have hball_sub : Metric.ball (g (z₀ α)) (10 * r α) ⊆ V := by
      intro w hw
      by_contra hnot
      have hle : Metric.infDist (c α) Vᶜ ≤ dist (c α) w := Metric.infDist_le_dist_of_mem hnot
      rw [Metric.mem_ball, dist_comm] at hw
      dsimp only [r] at hw; rw [hc_eq α] at hle hw
      linarith
    have hy20 : y ∈ Metric.ball (g (z₀ α)) (10 * r α / 20) := by
      have : 10 * r α / 20 = r α / 2 := by ring
      rw [this, ← hc_eq α]; exact hy
    obtain ⟨hyV, hdist_z⟩ := halfPlane_schwarz_ball hV hg hbij (hz₀_UHP α) (by linarith [hr_pos α]) hball_sub hy20
    set z : ℂ := Function.invFunOn g UHP y
    have hzim_le_R : (z₀ α).im ≤ R := by
      rw [hz₀_im α]
      have := Real.sin_le_one (θ_of α)
      nlinarith
    have hnorm_hi : ‖z‖ < (9 / 8 : ℝ) * R := by
      calc ‖z‖ = ‖z₀ α + (z - z₀ α)‖ := by congr 1; ring
        _ ≤ ‖z₀ α‖ + ‖z - z₀ α‖ := norm_add_le _ _
        _ < R + (z₀ α).im / 8 := by rw [hz₀_norm α]; linarith
        _ ≤ (9 / 8 : ℝ) * R := by linarith
    have hnorm_lo : (7 / 8 : ℝ) * R < ‖z‖ := by
      have htri : ‖z₀ α‖ ≤ ‖z‖ + ‖z - z₀ α‖ := by
        calc ‖z₀ α‖ = ‖z + (-(z - z₀ α))‖ := by congr 1; ring
          _ ≤ ‖z‖ + ‖-(z - z₀ α)‖ := norm_add_le _ _
          _ = ‖z‖ + ‖z - z₀ α‖ := by rw [norm_neg]
      rw [hz₀_norm α] at htri
      linarith
    have hnorm_pos : 0 < ‖z‖ := by linarith
    refine ⟨hyV, ?_, ?_⟩
    · rw [abs_lt]
      have hexp_hi : (9 / 8 : ℝ) < Real.exp (1 / 2) := by
        have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
      have hexp_lo : Real.exp (-(1 / 2 : ℝ)) < 7 / 8 := by
        rw [Real.exp_neg]
        have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
          have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
        have h2 : (Real.exp (1 / 2))⁻¹ ≤ (3 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
        linarith [show ((3 / 2 : ℝ)⁻¹ : ℝ) = 2 / 3 by norm_num]
      constructor
      · have h1 : Real.exp ((p : ℝ) - 1 / 2) < ‖z‖ := by
          rw [sub_eq_add_neg, Real.exp_add]
          nlinarith
        have h2 := (Real.log_lt_log_iff (Real.exp_pos _) hnorm_pos).mpr h1
        rw [Real.log_exp] at h2; linarith
      · have h1 : ‖z‖ < Real.exp ((p : ℝ) + 1 / 2) := by
          rw [Real.exp_add]
          nlinarith
        have h2 := (Real.log_lt_log_iff hnorm_pos (Real.exp_pos _)).mpr h1
        rw [Real.log_exp] at h2; linarith
    · have hzim_ub : z.im < (9 / 8 : ℝ) * (z₀ α).im := by
        have h1 : z.im - (z₀ α).im ≤ ‖z - z₀ α‖ := by
          have := Complex.im_le_norm (z - z₀ α)
          simpa using this
        linarith
      have hzim_ub2 : z.im < (9 / 4 : ℝ) * R * (2 : ℝ)⁻¹ ^ j := by
        rw [hz₀_im α] at hzim_ub
        have hsu := hsin_ub α
        nlinarith
      rw [div_lt_iff₀ hnorm_pos]
      have hpow_pos : 0 < (2 : ℝ)⁻¹ ^ j := by positivity
      nlinarith
  · -- Part 2: Covering every `z ∈ I_{p, j}` by some `ball (c α) (r α / 4)`!
    intro z hz hzn hz_sin_lo hz_sin_hi
    have hz_pos : 0 < ‖z‖ := by rw [hzn]; exact hR_pos
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    set t : ℝ := z.arg
    have hsin_t : Real.sin t = z.im / ‖z‖ := Complex.sin_arg z
    have ht_pos : 0 < t := by
      by_contra hle; push Not at hle
      have h1 : Real.sin t ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg z).le
      rw [hsin_t] at h1
      have h2 : 0 < z.im / ‖z‖ := div_pos hz hz_pos
      linarith
    have ht_le_pi : t ≤ Real.pi := Complex.arg_le_pi z
    set φ : ℝ := min t (Real.pi - t)
    have hsin_φ : Real.sin φ = z.im / ‖z‖ := by
      dsimp only [φ]
      by_cases hle : t ≤ Real.pi / 2
      · rw [min_eq_left (by linarith)]; exact hsin_t
      · rw [min_eq_right (by linarith), Real.sin_pi_sub]; exact hsin_t
    have hφ_nn : 0 ≤ φ := le_min ht_pos.le (by linarith)
    have hφ_le_pi2 : φ ≤ Real.pi / 2 := by
      dsimp only [φ]; by_cases hle : t ≤ Real.pi / 2
      · exact (min_le_left _ _).trans hle
      · exact (min_le_right _ _).trans (by linarith)
    have hφ_ge_a : a ≤ φ := hz_sin_lo.trans (hsin_φ ▸ Real.sin_le hφ_nn)
    have hφ_le_b : φ ≤ b := by
      refine le_min hφ_le_pi2 ?_
      have h1 := Real.mul_le_sin hφ_nn hφ_le_pi2
      have h2 : (2 / Real.pi) * φ ≤ (2 : ℝ)⁻¹ ^ j := h1.trans (hsin_φ.symm ▸ hz_sin_hi)
      have h3 : φ ≤ (Real.pi / 2) * (2 : ℝ)⁻¹ ^ j := by
        rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h2; linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) j]
    -- Pick subinterval index `m < 1024` such that `|φ - θ_m| ≤ (b - a) / 2048`!
    have hm_ex : ∃ m : ℕ, m < 1024 ∧
        |φ - (a + ((m : ℝ) + 1 / 2) * ((b - a) / 1024))| ≤ (b - a) / 2048 := by
      by_cases hab : b = a
      · refine ⟨0, by norm_num, ?_⟩
        have hφa : φ = a := le_antisymm (hab ▸ hφ_le_b) hφ_ge_a
        rw [hφa, hab]; simp
      · have hba_pos : 0 < b - a := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hab).symm
        set s : ℝ := (φ - a) / ((b - a) / 1024)
        have hs_nn : 0 ≤ s := div_nonneg (by linarith) (by positivity)
        have hs_le : s ≤ 1024 := by
          dsimp only [s]; rw [div_le_iff₀ (by positivity)]; linarith
        set m : ℕ := min 1023 (Nat.floor s)
        refine ⟨m, by omega, ?_⟩
        have hm_le_s : (m : ℝ) ≤ s := by
          have h1 : (m : ℝ) ≤ (Nat.floor s : ℝ) := by exact_mod_cast min_le_right 1023 (Nat.floor s)
          exact h1.trans (Nat.floor_le hs_nn)
        have hs_le_m1 : s ≤ (m : ℝ) + 1 := by
          by_cases hfl : Nat.floor s < 1024
          · have hm_eq : m = Nat.floor s := min_eq_right (by omega)
            rw [hm_eq]; exact (Nat.lt_floor_add_one s).le
          · have hm_eq : m = 1023 := min_eq_left (by omega)
            rw [hm_eq]; norm_num; exact hs_le
        have hdiff_s : |s - ((m : ℝ) + 1 / 2)| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
        have hid : φ - (a + ((m : ℝ) + 1 / 2) * ((b - a) / 1024)) =
            (s - ((m : ℝ) + 1 / 2)) * ((b - a) / 1024) := by
          dsimp only [s]; field_simp [hba_pos.ne']; ring
        rw [hid, abs_mul, abs_of_pos (by positivity : 0 < (b - a) / 1024)]
        nlinarith
    obtain ⟨m, hm_lt, hφ_close⟩ := hm_ex
    set idx : ℕ := if t ≤ Real.pi / 2 then m else 1024 + m
    have hidx_lt : idx < 2048 := by dsimp only [idx]; split_ifs <;> omega
    refine ⟨⟨idx, hidx_lt⟩, ?_⟩
    set α : Fin 2048 := ⟨idx, hidx_lt⟩
    have ht_close : |t - ψ_of α| ≤ (2 : ℝ)⁻¹ ^ (j + 1) / 512 := by
      have hba_le : (b - a) / 2048 ≤ (2 : ℝ)⁻¹ ^ (j + 1) / 512 := by
        have h1 : b - a ≤ 2 * (2 : ℝ)⁻¹ ^ j := by linarith
        have h2 : 2 * (2 : ℝ)⁻¹ ^ j = 4 * (2 : ℝ)⁻¹ ^ (j + 1) := by rw [pow_succ']; ring
        linarith
      by_cases hle : t ≤ Real.pi / 2
      · have hidx_eq : α.1 = m := by dsimp [α, idx]; split_ifs; rfl
        have hψ_eq : ψ_of α = a + ((m : ℝ) + 1 / 2) * ((b - a) / 1024) := by
          dsimp only [ψ_of, θ_of]
          rw [hidx_eq]
          split_ifs
          rfl
        have hφ_eq : φ = t := min_eq_left (by linarith)
        rw [hψ_eq, ← hφ_eq]
        exact hφ_close.trans hba_le
      · have hidx_eq : α.1 = 1024 + m := by dsimp [α, idx]; split_ifs; rfl
        have hψ_eq : ψ_of α = Real.pi - (a + ((m : ℝ) + 1 / 2) * ((b - a) / 1024)) := by
          dsimp only [ψ_of, θ_of]
          rw [hidx_eq]
          split_ifs
          · omega
          · have hsub : 1024 + m - 1024 = m := by omega
            rw [hsub]
        have hφ_eq : φ = Real.pi - t := min_eq_right (by linarith)
        have heq_abs : |t - ψ_of α| = |φ - (a + ((m : ℝ) + 1 / 2) * ((b - a) / 1024))| := by
          rw [hψ_eq, hφ_eq, ← abs_neg]; congr 1; ring
        rw [heq_abs]
        exact hφ_close.trans hba_le
    -- Apply Koebe growth + Koebe 1/4 to `f_loc u := g (z₀ α + (z₀ α).im * u)` on `ball 0 1`!
    have hz_polar : z = (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hzn] at this; exact this.symm
    have hdist_zz0 : ‖z - z₀ α‖ ≤ (z₀ α).im / 256 := by
      have h1 : ‖z - z₀ α‖ ≤ R * |t - ψ_of α| := by
        rw [hz_polar]
        dsimp only [z₀]
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
        exact mul_le_mul_of_nonneg_left (norm_exp_I_sub_le t (ψ_of α)) hR_pos.le
      have h2 : R * (2 : ℝ)⁻¹ ^ (j + 2) ≤ (z₀ α).im := by
        rw [hz₀_im α]; exact mul_le_mul_of_nonneg_left (hsin_lb α) hR_pos.le
      have h3 : (2 : ℝ)⁻¹ ^ (j + 1) / 512 = (2 : ℝ)⁻¹ ^ (j + 2) / 256 := by
        rw [pow_succ']; ring
      nlinarith
    let f_loc : ℂ → ℂ := fun u => g (z₀ α + ((z₀ α).im : ℂ) * u)
    have hzim_pos : 0 < (z₀ α).im := hz₀_UHP α
    have haff_maps : Set.MapsTo (fun u : ℂ => z₀ α + ((z₀ α).im : ℂ) * u) (Metric.ball 0 1) UHP := by
      intro u hu
      change 0 < (z₀ α + ((z₀ α).im : ℂ) * u).im
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hu_im : -1 < u.im := by
        have := (abs_le.mp (Complex.abs_im_le_norm u)).1; linarith
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      nlinarith
    have hfloc_diff : DifferentiableOn ℂ f_loc (Metric.ball 0 1) :=
      hg.comp ((differentiableOn_const _).add (differentiableOn_id.const_mul ((z₀ α).im : ℂ))) haff_maps
    have hfloc_inj : Set.InjOn f_loc (Metric.ball 0 1) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 := hbij.injOn (haff_maps hu₁) (haff_maps hu₂) heq
      have h2 : ((z₀ α).im : ℂ) * u₁ = ((z₀ α).im : ℂ) * u₂ := add_left_cancel h1
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hzim_pos.ne') h2
    -- Koebe 1/4 on `f_loc` at `0`: `(1/4) * ‖deriv f_loc 0‖ ≤ infDist (c α) Vᶜ = 10 * r α`
    have hkq_floc : (1 / 4 : ℝ) * ‖deriv f_loc 0‖ ≤ 10 * r α := by
      have hball_sub : Metric.ball (f_loc 0) ((1 / 4) * ‖deriv f_loc 0‖) ⊆ V := by
        have hsub1 := koebe_quarter_ball_subset hfloc_diff hfloc_inj (Metric.mem_ball_self zero_lt_one)
        simp only [norm_zero, sq, mul_zero, sub_zero, mul_one] at hsub1
        refine hsub1.trans ?_
        rintro _ ⟨u, hu, rfl⟩
        exact hbij.mapsTo (haff_maps hu)
      have hf0_eq : f_loc 0 = c α := by simp [f_loc, hc_eq]
      rw [hf0_eq] at hball_sub
      have hle : (1 / 4 : ℝ) * ‖deriv f_loc 0‖ ≤ Metric.infDist (c α) Vᶜ := by
        rw [Metric.le_infDist hVne]
        intro w hw
        by_contra hlt; push Not at hlt
        exact hw (hball_sub (by rw [Metric.mem_ball, dist_comm]; exact hlt))
      dsimp only [r]; linarith
    -- Koebe growth on `f_loc` at `u := (z - z₀ α) / (z₀ α).im` (`‖u‖ ≤ 1 / 256`):
    set u : ℂ := (z - z₀ α) / ((z₀ α).im : ℂ)
    have hu_norm : ‖u‖ ≤ 1 / 256 := by
      dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzim_pos, div_le_iff₀ hzim_pos]
      linarith
    have hu_mem : u ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hfloc_u : f_loc u = g z := by
      dsimp only [f_loc, u]
      have hval : z₀ α + ((z₀ α).im : ℂ) * ((z - z₀ α) / ((z₀ α).im : ℂ)) = z := by
        field_simp [Complex.ofReal_ne_zero.mpr hzim_pos.ne']; ring
      rw [hval]
    have hkg := koebe_growth_bound hfloc_diff hfloc_inj hu_mem
    have hf0_eq : f_loc 0 = c α := by simp [f_loc, hc_eq]
    rw [hfloc_u, hf0_eq] at hkg
    rw [Metric.mem_ball, dist_eq_norm]
    have hfrac : ‖u‖ / (1 - ‖u‖) ^ 2 ≤ 1 / 200 := by
      have h1 : (255 / 256 : ℝ) ≤ 1 - ‖u‖ := by linarith
      have h2 : (255 / 256 : ℝ) ^ 2 ≤ (1 - ‖u‖) ^ 2 := by nlinarith
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    have hle_final : ‖g z - c α‖ ≤ (1 / 200 : ℝ) * ‖deriv f_loc 0‖ :=
      hkg.trans (mul_le_mul_of_nonneg_right hfrac (norm_nonneg _))
    linarith [hr_pos α]

end

end Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe
