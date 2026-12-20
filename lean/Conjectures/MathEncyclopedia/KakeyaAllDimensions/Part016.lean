import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part004
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part006
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part008
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part009

noncomputable section WrapFile0738
namespace OAI.Analysis.PDE.Concentration

open Set Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_global_smooth_eq_near_closed {f : E → ℝ} {K U : Set E}
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ ∀ x ∈ K, F =ᶠ[nhds x] f := by
  obtain ⟨W, hW, hKW, hWU⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨V, hV, hKV, hVW⟩ := normal_exists_closure_subset hK hW hKW
  obtain ⟨β, hβ, _, hβsupp, hβone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW isClosed_closure hVW
  have hβts : tsupport β ⊆ U := by simpa [tsupport, hβsupp] using hWU
  refine ⟨fun x => β x * f x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport β
    · exact hβ.contDiffAt.mul ((hf x (hβts hx)).contDiffAt (hU.mem_nhds (hβts hx)))
    · have he : (fun y => β y * f y) =ᶠ[nhds x] (fun _ => 0) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro x hx
    filter_upwards [hV.mem_nhds (hKV hx)] with y hy
    rw [(hβone y).mp (subset_closure hy), one_mul]

end OAI.Analysis.PDE.Concentration
end WrapFile0738

noncomputable section WrapFile0737
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfBall_integral_le_weighted {f : E → ℝ} (hf : Continuous f)
    (x : E) {r c : ℝ} (hr : 0 ≤ r)
    (hc : ∀ y ∈ closedBall (0 : E) (1 / 2), c ≤ meanWeight y)
    (hn : ∀ y ∈ closedBall x r, 0 ≤ f y) :
    c * (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) ≤
      weightedBallAverage f x r := by
  have hcont : Continuous (fun y : E => f (x + r • y)) :=
    hf.comp (continuous_const.add (continuous_id.const_smul r))
  have hi := hcont.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall (0 : E) (1 / 2))
  have hwi : Integrable (fun y : E => meanWeight y * f (x + r • y)) :=
    (contDiff_meanWeight.continuous.mul hcont).integrable_of_hasCompactSupport
      hasCompactSupport_meanWeight.mul_right
  have hnonneg {y : E} (hy : ‖y‖ ≤ 1) : 0 ≤ f (x + r • y) := by
    apply hn
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hy
  rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall]
  apply integral_mono ((integrable_indicator_iff measurableSet_closedBall).mpr (hi.const_mul c)) hwi
  intro y
  dsimp only
  by_cases hy : y ∈ closedBall (0 : E) (1 / 2)
  · rw [indicator_of_mem hy]
    apply mul_le_mul_of_nonneg_right (hc y hy)
    apply hnonneg
    have h : ‖y‖ ≤ 1 / 2 := by simpa using hy
    linarith
  · rw [indicator_of_notMem hy]
    by_cases hy1 : ‖y‖ ≤ 1
    · exact mul_nonneg (meanWeight_nonneg y) (hnonneg hy1)
    · rw [meanWeight_zero (lt_of_not_ge hy1), zero_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_halfBall_mean_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (f : E → ℝ), ContDiff ℝ 2 f → ∀ (x : E) (r : ℝ), 0 ≤ r →
      (∀ y ∈ closedBall x r, 0 ≤ f y) → (∀ y ∈ closedBall x r, Δ f y ≤ 0) →
      (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) ≤ C * f x := by
  obtain ⟨c, hc, hminor⟩ := meanWeight_lower_on_half_ball (E := E)
  let C : ℝ := (∫ y : E, meanWeight y) / c + 1
  have hm : 0 ≤ ∫ y : E, meanWeight y := integral_nonneg meanWeight_nonneg
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro f hf x r hr hn hΔ
  have h1 := halfBall_integral_le_weighted hf.continuous x hr hminor hn
  have h2 := weightedBallAverage_le hf x hr hΔ
  have hfx := hn x (mem_closedBall_self hr)
  have h3 : (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) ≤
      ((∫ y : E, meanWeight y) / c) * f x := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).mpr
    nlinarith [h1.trans h2]
  dsimp [C]
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfBall_affine_integral (f : E → ℝ) (x : E) {r : ℝ} (hr : 0 < r) :
    (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) =
      (r ^ Module.finrank ℝ E)⁻¹ * ∫ y in closedBall x (r / 2), f y := by
  classical
  let g : E → ℝ := (closedBall x (r / 2)).indicator f
  have he (y : E) : (closedBall (0 : E) (1 / 2)).indicator
      (fun y => f (x + r • y)) y = g (x + r • y) := by
    have hm : x + r • y ∈ closedBall x (r / 2) ↔ y ∈ closedBall (0 : E) (1 / 2) := by
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      rw [div_eq_mul_inv r 2]
      simpa using (mul_le_mul_iff_right₀ hr : r * ‖y‖ ≤ r * (1 / 2) ↔ ‖y‖ ≤ 1 / 2)
    by_cases hy : y ∈ closedBall (0 : E) (1 / 2)
    · simp only [indicator_of_mem hy, g, indicator_of_mem (hm.mpr hy)]
    · simp only [indicator_of_notMem hy, g, indicator_of_notMem (mt hm.mp hy)]
  rw [← integral_indicator measurableSet_closedBall]
  simp_rw [he]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z => g (x + z)) r (hR := hr.le),
    integral_add_left_eq_self g x]
  rw [integral_indicator measurableSet_closedBall]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_ball_mean_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (f : E → ℝ), ContDiff ℝ 2 f → ∀ (x : E) (r : ℝ), 0 < r →
      (∀ y ∈ closedBall x r, 0 ≤ f y) → (∀ y ∈ closedBall x r, Δ f y ≤ 0) →
      (∫ y in closedBall x (r / 2), f y) ≤ C * r ^ Module.finrank ℝ E * f x := by
  obtain ⟨C, hC, hmean⟩ := exists_uniform_halfBall_mean_constant (E := E)
  refine ⟨C, hC, ?_⟩
  intro f hf x r hr hn hΔ
  have h := hmean f hf x r hr.le hn hΔ
  rw [halfBall_affine_integral f x hr] at h
  have hp : 0 < r ^ Module.finrank ℝ E := pow_pos hr _
  have h' := (mul_le_mul_iff_right₀ hp).mpr h
  simpa only [mul_inv_cancel_left₀ hp.ne', mul_left_comm, mul_assoc] using h'

end OAI.Analysis.PDE.Concentration
end WrapFile0737

noncomputable section WrapFile0740
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_ball_overlap_constant {s : ℝ} (hs : 0 < s) : ∃ D : ℝ, 0 < D ∧
    ∀ (f : E → ℝ), ContDiff ℝ 2 f → ∀ (x x' : E), dist x' x ≤ s →
      (∀ y ∈ closedBall x (7 * s), 0 ≤ f y) →
      (∀ y ∈ closedBall x (7 * s), Δ f y ≤ 0) →
      (∫ y in closedBall x' s, f y) ≤ D * ∫ y in closedBall x s, f y := by
  obtain ⟨C, hC, hmean⟩ := exists_uniform_ball_mean_constant (E := E)
  let V : ℝ := volume.real (closedBall (0 : E) s)
  have hV : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos volume 0 hs).ne'
    measure_closedBall_lt_top.ne
  let D : ℝ := C * (6 * s) ^ Module.finrank ℝ E / V
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro f hf x x' hdist hn hΔ
  have hsub {y : E} (hy : y ∈ closedBall x s) : closedBall y (6 * s) ⊆ closedBall x (7 * s) := by
    intro z hz
    have hzy : dist z y ≤ 6 * s := hz
    have hyx : dist y x ≤ s := hy
    change dist z x ≤ 7 * s
    linarith [dist_triangle z y x]
  have hpoint (y : E) (hy : y ∈ closedBall x s) :
      (∫ z in closedBall x' s, f z) ≤ C * (6 * s) ^ Module.finrank ℝ E * f y := by
    have ht : closedBall x' s ⊆ closedBall y (3 * s) := by
      intro z hz
      have hzx : dist z x' ≤ s := hz
      have hxy : dist x y ≤ s := by simpa only [mem_closedBall, dist_comm] using hy
      change dist z y ≤ 3 * s
      linarith [dist_triangle z x' y, dist_triangle x' x y]
    have hnb : ∀ z ∈ closedBall y (3 * s), 0 ≤ f z := by
      intro z hz
      apply hn z (hsub hy ?_)
      exact closedBall_subset_closedBall (by linarith) hz
    have hle : (∫ z in closedBall x' s, f z) ≤ ∫ z in closedBall y (3 * s), f z := by
      apply setIntegral_mono_set
        (hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall y (3 * s)))
      · filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
        exact hnb z hz
      · exact Eventually.of_forall ht
    have hb := hmean f hf y (6 * s) (by positivity)
      (fun z hz => hn z (hsub hy hz)) (fun z hz => hΔ z (hsub hy hz))
    have hhalf : 6 * s / 2 = 3 * s := by ring
    rw [hhalf] at hb
    exact hle.trans hb
  have hi : IntegrableOn f (closedBall x s) :=
    hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x s)
  have : IsFiniteMeasure (volume.restrict (closedBall x s)) :=
    ⟨by simpa using (measure_closedBall_lt_top (μ := (volume : Measure E)) (x := x) (r := s))⟩
  have hmain := integral_mono_ae (μ := volume.restrict (closedBall x s))
    (integrable_const (∫ z in closedBall x' s, f z))
    (hi.const_mul (C * (6 * s) ^ Module.finrank ℝ E))
    (by filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy; exact hpoint y hy)
  rw [integral_const, integral_const_mul, smul_eq_mul] at hmain
  simp only [measureReal_def, Measure.restrict_apply_univ] at hmain
  rw [← measureReal_def, Measure.addHaar_real_closedBall_center] at hmain
  change V * (∫ z in closedBall x' s, f z) ≤
    C * (6 * s) ^ Module.finrank ℝ E * ∫ y in closedBall x s, f y at hmain
  dsimp [D]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hV).mpr
  nlinarith [hmain]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_compact_ball_mixing
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (hc : Convex ℝ K)
    {φ : P → E} (hφ : ContinuousOn φ K) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : E → ℝ, ContDiff ℝ 2 f →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), 0 ≤ f y) →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), Δ f y ≤ 0) →
      ∀ x ∈ φ '' K, ∀ z ∈ φ '' K, (∫ y in closedBall z s, f y) ≤ M * f x := by
  obtain ⟨N, _, hchains⟩ := compact_convex_image_uniform_chain hK hc hφ hs
  obtain ⟨D, hD, hover⟩ := exists_ball_overlap_constant (E := E) hs
  obtain ⟨C, hC, hmean⟩ := exists_uniform_ball_mean_constant (E := E)
  refine ⟨D ^ N * (C * (2 * s) ^ Module.finrank ℝ E), by positivity, ?_⟩
  intro f hf hn hΔ x hx z hz
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hz
  obtain ⟨γ, hγ0, hγN, hγK, hγdist⟩ := hchains p hp q hq
  have hiter : ∀ j ≤ N, (∫ y in closedBall (γ j) s, f y) ≤
      D ^ j * ∫ y in closedBall (γ 0) s, f y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hjN : j < N := Nat.lt_of_succ_le hj
      have hstep := hover f hf (γ j) (γ (j + 1)) (hγdist j hjN)
        (hn _ (hγK j hjN.le)) (hΔ _ (hγK j hjN.le))
      calc
        _ ≤ D * ∫ y in closedBall (γ j) s, f y := hstep
        _ ≤ D * (D ^ j * ∫ y in closedBall (γ 0) s, f y) :=
          mul_le_mul_of_nonneg_left (ih hjN.le) hD.le
        _ = _ := by rw [pow_succ]; ring
  have hstart := hmean f hf (φ p) (2 * s) (by positivity)
    (fun y hy => hn _ ⟨p, hp, rfl⟩ y (closedBall_subset_closedBall (by linarith) hy))
    (fun y hy => hΔ _ ⟨p, hp, rfl⟩ y (closedBall_subset_closedBall (by linarith) hy))
  have htwo : 2 * s / 2 = s := by ring
  rw [htwo] at hstart
  have hend := hiter N le_rfl
  rw [hγ0, hγN] at hend
  exact hend.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstart (pow_nonneg hD.le N))

end OAI.Analysis.PDE.Concentration
end WrapFile0740

noncomputable section WrapFile0741
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_integral_le_ball_sum {A : Set E} (hA : IsCompact A)
    {f : E → ℝ} (hf : Continuous f) {s : ℝ} (S : Finset E)
    (hcover : A ⊆ ⋃ z ∈ S, closedBall z s)
    (hn : ∀ z ∈ S, ∀ y ∈ closedBall z s, 0 ≤ f y) :
    (∫ y in A, f y) ≤ ∑ z ∈ S, ∫ y in closedBall z s, f y := by
  classical
  have hi (z : E) : Integrable ((closedBall z s).indicator f) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall z s))
  have hnonneg (z : E) (hz : z ∈ S) (y : E) : 0 ≤ (closedBall z s).indicator f y := by
    by_cases hy : y ∈ closedBall z s
    · simpa only [indicator_of_mem hy] using hn z hz y hy
    · simp only [indicator_of_notMem hy, le_refl]
  have hpoint (y : E) : A.indicator f y ≤ ∑ z ∈ S, (closedBall z s).indicator f y := by
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
      calc
        f y = (closedBall z s).indicator f y := (indicator_of_mem hyz f).symm
        _ ≤ ∑ w ∈ S, (closedBall w s).indicator f y :=
          Finset.single_le_sum (fun w hw => hnonneg w hw y) hz
    · rw [indicator_of_notMem hy]
      exact Finset.sum_nonneg (fun z hz => hnonneg z hz y)
  have hh := integral_mono
    ((integrable_indicator_iff hA.measurableSet).mpr (hf.continuousOn.integrableOn_compact hA))
    (MeasureTheory.integrable_finsetSum S (fun z _ => hi z)) hpoint
  rw [integral_indicator hA.measurableSet, MeasureTheory.integral_finsetSum S (fun z _ => hi z)] at hh
  simpa only [integral_indicator measurableSet_closedBall] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_compact_volume_mixing
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (hc : Convex ℝ K)
    {φ : P → E} (hφ : ContinuousOn φ K) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : E → ℝ, ContDiff ℝ 2 f →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), 0 ≤ f y) →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), Δ f y ≤ 0) →
      ∀ x ∈ φ '' K, (∫ y in φ '' K, f y) ≤ M * f x := by
  classical
  have hA : IsCompact (φ '' K) := hK.image_of_continuousOn hφ
  obtain ⟨S, hSA, hS, hcover⟩ := hA.elim_finite_subcover_image
    (b := φ '' K) (c := fun z => ball z s) (fun _ _ => isOpen_ball)
    (fun z hz => mem_iUnion₂.mpr ⟨z, hz, mem_ball_self hs⟩)
  obtain ⟨M, hM, hmix⟩ := exists_uniform_compact_ball_mixing hK hc hφ hs
  refine ⟨(hS.toFinset.card : ℝ) * M + 1, by positivity, ?_⟩
  intro f hf hn hΔ x hx
  have hfx : 0 ≤ f x := hn x hx x (mem_closedBall_self (by positivity))
  have hh := compact_integral_le_ball_sum hA hf.continuous hS.toFinset
    (fun y hy => by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
      exact mem_iUnion₂.mpr ⟨z, hS.mem_toFinset.mpr hz, ball_subset_closedBall hyz⟩)
    (fun z hz y hy => hn z (hSA (hS.mem_toFinset.mp hz)) y
      (closedBall_subset_closedBall (by linarith) hy))
  have hb : (∑ z ∈ hS.toFinset, ∫ y in closedBall z s, f y) ≤
      (hS.toFinset.card : ℝ) * (M * f x) := by
    calc
      _ ≤ ∑ _z ∈ hS.toFinset, M * f x := Finset.sum_le_sum (fun z hz =>
        hmix f hf hn hΔ x hx z (hSA (hS.mem_toFinset.mp hz)))
      _ = _ := by simp
  nlinarith [hh.trans hb]

end OAI.Analysis.PDE.Concentration
end WrapFile0741

noncomputable section WrapFile0742
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_local_compact_volume_mixing
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (hc : Convex ℝ K)
    {φ : P → E} (hφ : ContinuousOn φ K) {s : ℝ} (hs : 0 < s)
    {U : Set E} (hU : IsOpen U)
    (hdom : ∀ x ∈ φ '' K, closedBall x (7 * s) ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : E → ℝ, ContDiffOn ℝ ∞ f U →
      (∀ y ∈ U, 0 ≤ f y) → (∀ y ∈ U, Δ f y ≤ 0) →
      ∀ x ∈ φ '' K, (∫ y in φ '' K, f y) ≤ M * f x := by
  obtain ⟨M, hM, hmix⟩ := exists_uniform_compact_volume_mixing hK hc hφ hs
  refine ⟨M, hM, ?_⟩
  intro f hf hn hΔ
  let A := φ '' K
  let B := (fun p : E × E => p.1 + p.2) '' (A ×ˢ closedBall (0 : E) (7 * s))
  have hA : IsCompact A := hK.image_of_continuousOn hφ
  have hB : IsCompact B := (hA.prod (isCompact_closedBall 0 (7 * s))).image
    (continuous_fst.add continuous_snd)
  have hBU : B ⊆ U := by
    rintro y ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    apply hdom x hx
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hB.isClosed hU hBU hf
  have hball {x y : E} (hx : x ∈ A) (hy : y ∈ closedBall x (7 * s)) : y ∈ B := by
    refine ⟨(x, y - x), ⟨hx, ?_⟩, ?_⟩
    · simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hy
    · simp
  have hAB : A ⊆ B := fun x hx => hball hx (mem_closedBall_self (by positivity))
  have hbound := hmix F (hF.of_le (by simp))
    (fun x hx y hy => by rw [(he y (hball hx hy)).self_of_nhds]; exact hn y (hdom x hx hy))
    (fun x hx y hy => by
      rw [(laplacian_congr_nhds (he y (hball hx hy))).self_of_nhds]
      exact hΔ y (hdom x hx hy))
  have hint : (∫ y in A, F y) = ∫ y in A, f y :=
    setIntegral_congr_fun hA.measurableSet (fun y hy => (he y (hAB hy)).self_of_nhds)
  intro x hx
  have hh := hbound x hx
  change (∫ y in A, F y) ≤ M * F x at hh
  rw [hint, (he x (hAB hx)).self_of_nhds] at hh
  exact hh

end OAI.Analysis.PDE.Concentration
end WrapFile0742

noncomputable section WrapFile1607
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_fixed_cover_holder_constant
    {X E : Type*} [MetricSpace X] [CompactSpace X] [NormedAddCommGroup E]
    (r : X → ℝ) (hr : ∀ x, 0 < r x) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (f : X → E) M, 0 ≤ M →
      (∀ x y, dist y x ≤ r x → ‖f y‖ ≤ M ∧
        ∀ z, dist z x ≤ r x → ‖f y-f z‖ ≤ M * dist y z ^ α) →
      (∀ x, ‖f x‖ ≤ C * M) ∧
      (∀ x y, ‖f x-f y‖ ≤ C * M * dist x y ^ α) := by
  let P := {p : (X → E) × ℝ // 0 ≤ p.2 ∧
    ∀ x y, dist y x ≤ r x → ‖p.1 y‖ ≤ p.2 ∧
      ∀ z, dist z x ≤ r x → ‖p.1 y-p.1 z‖ ≤ p.2 * dist y z ^ α}
  have hloc : ∀ x ∈ (univ : Set X), ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (p : P) y, y ∈ (univ : Set X) → dist y x ≤ ρ →
        ‖p.val.1 y‖ ≤ C * p.val.2 ∧
        ∀ z, z ∈ (univ : Set X) → dist z x ≤ ρ →
          ‖p.val.1 y-p.val.1 z‖ ≤ C * p.val.2 * dist y z ^ α := by
    intro x _
    refine ⟨r x, 1, hr x, zero_lt_one, ?_⟩
    intro p y _ hy
    obtain ⟨hn, hh⟩ := p.property.2 x y hy
    refine ⟨by simpa only [one_mul] using hn, ?_⟩
    intro z _ hz
    simpa only [one_mul] using hh z hz
  obtain ⟨C, hC, hn, hh⟩ := OAI.Analysis.PDE.Elliptic.compact_family_fixed_holder_of_local
    (isCompact_univ : IsCompact (univ : Set X))
    (fun p : P => p.val.1) (fun p : P => p.val.2)
    (fun p => p.property.1) hα hloc
  refine ⟨C, hC, ?_⟩
  intro f M hM hlocal
  let p : P := ⟨(f, M), hM, hlocal⟩
  exact ⟨fun x => hn p x (mem_univ x),
    fun x y => hh p x (mem_univ x) y (mem_univ y)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_holder_norm_absorption
    {X E I : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : X → ℝ) (hr : ∀ x, 0 < r x) {α : ℝ} (hα : 0 < α)
    (u : I → OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ ε > 0, ∃ D > 0, ∀ i x y, dist y x ≤ r x →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value (u i) y‖ ≤ ε * ‖u i‖ + D * N i ∧
      ∀ z, dist z x ≤ r x →
        ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value (u i) y-OAI.Analysis.Normed.Function.Holder.HolderMap.value (u i) z‖ ≤
          (ε * ‖u i‖ + D * N i) * dist y z ^ α) :
    ∃ C > 0, ∀ i, ‖u i‖ ≤ C * N i := by
  obtain ⟨K, hK, hcover⟩ := compact_fixed_cover_holder_constant (E := E) r hr hα
  obtain ⟨D, hD, hloc⟩ := hlocal (1 / (2*K)) (by positivity)
  refine ⟨2*K*D, by positivity, ?_⟩
  intro i
  have hNi := hN i
  have hbudget : 0 ≤ (1 / (2*K)) * ‖u i‖ + D * N i := by positivity
  obtain ⟨hn, hh⟩ := hcover (OAI.Analysis.Normed.Function.Holder.HolderMap.value (u i))
    ((1 / (2*K)) * ‖u i‖ + D * N i) hbudget (hloc i)
  have hu := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα.le
    (mul_nonneg hK.le hbudget) (u i) hn hh
  have hid : K * ((1 / (2*K)) * ‖u i‖ + D * N i) =
      ‖u i‖ / 2 + K*D*N i := by field_simp
  rw [hid] at hu
  nlinarith only [hu]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1607

noncomputable section WrapFile0129
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_tube {n : ℕ} (δ : ℝ) (ω x : Space n) : IsOpen (OAI.OMeasureTheory.Kakeya.tube δ ω x) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurableSet_tube {n : ℕ} (δ : ℝ) (ω x : Space n) :
    MeasurableSet (OAI.OMeasureTheory.Kakeya.tube δ ω x) := (isOpen_tube δ ω x).measurableSet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mem_tube_iff {n : ℕ} {δ : ℝ} {ω x y : Space n} :
    y ∈ OAI.OMeasureTheory.Kakeya.tube δ ω x ↔
      ∃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), dist y (x + t • ω) < δ := by
  simp [OAI.OMeasureTheory.Kakeya.tube, Metric.mem_ball]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem center_ball_subset_tube {n : ℕ} (δ : ℝ) (ω x : Space n) :
    Metric.ball x δ ⊆ OAI.OMeasureTheory.Kakeya.tube δ ω x := by
  intro y hy
  apply mem_tube_iff.mpr
  exact ⟨0, by norm_num, by simpa using hy⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem unitSegment_subset_tube {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ω x : Space n) :
    OAI.OMeasureTheory.Kakeya.unitSegment ω x ⊆ OAI.OMeasureTheory.Kakeya.tube δ ω x := by
  rintro y ⟨t, ht, rfl⟩
  exact mem_tube_iff.mpr ⟨t, ht, by simpa using hδ⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tube_mono {n : ℕ} {δ η : ℝ} (hδη : δ ≤ η) (ω x : Space n) :
    OAI.OMeasureTheory.Kakeya.tube δ ω x ⊆ OAI.OMeasureTheory.Kakeya.tube η ω x := by
  intro y hy
  rcases mem_tube_iff.mp hy with ⟨t, ht, hyt⟩
  exact mem_tube_iff.mpr ⟨t, ht, hyt.trans_le hδη⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem corresponding_segment_points_close {n : ℕ} {η t : ℝ} {ω v x : Space n}
    (ht : t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2)) (hωv : dist ω v ≤ η) :
    dist (x + t • ω) (x + t • v) ≤ η / 2 := by
  rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have ht' : |t| ≤ 1 / 2 := abs_le.mpr ht
  have hnorm : ‖ω - v‖ ≤ η := by simpa only [dist_eq_norm] using hωv
  calc
    |t| * ‖ω - v‖ ≤ (1 / 2) * ‖ω - v‖ :=
      mul_le_mul_of_nonneg_right ht' (norm_nonneg _)
    _ ≤ (1 / 2) * η := mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = η / 2 := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tube_direction_inclusion {n : ℕ} {δ η : ℝ} {ω v x : Space n}
    (hωv : dist ω v ≤ η) : OAI.OMeasureTheory.Kakeya.tube δ ω x ⊆ OAI.OMeasureTheory.Kakeya.tube (δ + η / 2) v x := by
  intro y hy
  rcases mem_tube_iff.mp hy with ⟨t, ht, hyt⟩
  apply mem_tube_iff.mpr
  refine ⟨t, ht, ?_⟩
  calc
    dist y (x + t • v) ≤ dist y (x + t • ω) + dist (x + t • ω) (x + t • v) :=
      dist_triangle _ _ _
    _ < δ + η / 2 := add_lt_add_of_lt_of_le hyt (corresponding_segment_points_close ht hωv)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tube_direction_inclusion_double {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {ω v x : Space n} (hωv : dist ω v ≤ δ) : OAI.OMeasureTheory.Kakeya.tube δ ω x ⊆ OAI.OMeasureTheory.Kakeya.tube (2 * δ) v x :=
  (tube_direction_inclusion hωv).trans (tube_mono (by linarith) _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tube_subset_ball {n : ℕ} (δ : ℝ) (ω x : Space n) :
    OAI.OMeasureTheory.Kakeya.tube δ ω x ⊆ Metric.ball x (δ + ‖ω‖ / 2) := by
  intro y hy
  rcases mem_tube_iff.mp hy with ⟨t, ht, hyt⟩
  have hp : dist (x + t • ω) x ≤ ‖ω‖ / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hta : |t| ≤ 1 / 2 := abs_le.mpr ht
    nlinarith [mul_le_mul_of_nonneg_right hta (norm_nonneg ω)]
  exact lt_of_le_of_lt (dist_triangle _ _ _) (add_lt_add_of_lt_of_le hyt hp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_tube_lt_top {n : ℕ} (δ : ℝ) (ω x : Space n) :
    volume (OAI.OMeasureTheory.Kakeya.tube δ ω x) < ∞ :=
  (measure_mono (tube_subset_ball δ ω x)).trans_lt measure_ball_lt_top

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_tube_pos {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ω x : Space n) :
    0 < volume (OAI.OMeasureTheory.Kakeya.tube δ ω x) :=
  (Metric.measure_ball_pos volume x hδ).trans_le (measure_mono (center_ball_subset_tube δ ω x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem one_le_kakeyaMaximal_indicator {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {A : Set (Space n)} {ω x : Space n} (hA : OAI.OMeasureTheory.Kakeya.tube δ ω x ⊆ A) :
    1 ≤ OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ))) ω := by
  have hi : (∫⁻ y in OAI.OMeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) =
      volume (OAI.OMeasureTheory.Kakeya.tube δ ω x) := by
    calc
      (∫⁻ y in OAI.OMeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) =
          ∫⁻ _y in OAI.OMeasureTheory.Kakeya.tube δ ω x, (1 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_tube δ ω x)] with y hy
        simp [Set.indicator_of_mem (hA hy)]
      _ = _ := by simp
  have hq : (∫⁻ y in OAI.OMeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) /
      volume (OAI.OMeasureTheory.Kakeya.tube δ ω x) = 1 := by
    rw [hi, ENNReal.div_self (ne_of_gt (volume_tube_pos hδ ω x)) (volume_tube_lt_top δ ω x).ne]
  exact hq.symm.le.trans (le_iSup (fun x ↦
    (∫⁻ y in OAI.OMeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) / volume (OAI.OMeasureTheory.Kakeya.tube δ ω x)) x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphere_phase_identity {n : ℕ} {ω v : Space n} (hω : ‖ω‖ = 1) (hv : ‖v‖ = 1) :
    inner ℝ v (ω - v) = -(‖ω - v‖ ^ 2) / 2 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have h := norm_sub_sq_real ω v
  rw [hω, hv] at h
  rw [hv]
  nlinarith [real_inner_comm ω v]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cap_packet_phase_bound {n : ℕ} {δ c t : ℝ} {ω v z : Space n}
    (hδ : 0 < δ) (hc : 0 ≤ c) (hω : ‖ω‖ = 1) (hv : ‖v‖ = 1)
    (ht : |t| ≤ 1 / 2) (hz : ‖z‖ ≤ 2 * δ) (hcap : ‖ω - v‖ ≤ c * δ) :
    |inner ℝ (t • v + z) (ω - v) / δ ^ 2| ≤ c ^ 2 / 4 + 2 * c := by
  have hq := norm_nonneg (ω - v)
  have hq2 : ‖ω - v‖ ^ 2 ≤ (c * δ) ^ 2 := sq_le_sq₀ hq (mul_nonneg hc hδ.le) |>.mpr hcap
  have hqmul : δ * ‖ω - v‖ ≤ c * δ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hcap hδ.le]
  rw [abs_div, abs_of_pos (sq_pos_of_pos hδ)]
  apply (div_le_iff₀ (sq_pos_of_pos hδ)).mpr
  calc
    |inner ℝ (t • v + z) (ω - v)| ≤
      |inner ℝ (t • v) (ω - v)| + |inner ℝ z (ω - v)| := by
        rw [inner_add_left]
        exact abs_add_le _ _
    _ = |t| * (‖ω - v‖ ^ 2 / 2) + |inner ℝ z (ω - v)| := by
      rw [real_inner_smul_left, sphere_phase_identity hω hv, abs_mul, neg_div, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ ‖ω - v‖ ^ 2 / 2)]
    _ ≤ (1 / 2) * (‖ω - v‖ ^ 2 / 2) + (2 * δ) * ‖ω - v‖ := by
      apply add_le_add (mul_le_mul_of_nonneg_right ht (by positivity))
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz hq)
    _ ≤ (c ^ 2 / 4 + 2 * c) * δ ^ 2 := by nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cap_packet_phase_bound_small {n : ℕ} {δ t : ℝ} {ω v z : Space n}
    (hδ : 0 < δ) (hω : ‖ω‖ = 1) (hv : ‖v‖ = 1)
    (ht : |t| ≤ 1 / 2) (hz : ‖z‖ ≤ 2 * δ) (hcap : ‖ω - v‖ ≤ δ / 32) :
    |inner ℝ (t • v + z) (ω - v) / δ ^ 2| < 1 / 4 := by
  have h := cap_packet_phase_bound hδ (by norm_num : (0 : ℝ) ≤ 1 / 32)
    hω hv ht hz (by simpa only [one_div_mul_eq_div] using hcap)
  norm_num at h ⊢
  exact h.trans_lt (by norm_num)

end OAI.OMeasureTheory.Kakeya
end WrapFile0129

noncomputable section WrapFile0130
open OAI.Analysis.Fourier.Wave

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def openNeighborhood {n : ℕ} (δ : ℝ) (F : Set (Space n)) : Set (Space n) :=
  ⋃ x ∈ F, Metric.ball x δ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_openNeighborhood {n : ℕ} (δ : ℝ) (F : Set (Space n)) :
    IsOpen (openNeighborhood δ F) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tube_subset_openNeighborhood {n : ℕ} {δ : ℝ} {F : Set (Space n)}
    {ω x : Space n} (hF : OAI.OMeasureTheory.Kakeya.unitSegment ω x ⊆ F) :
    OAI.OMeasureTheory.Kakeya.tube δ ω x ⊆ openNeighborhood δ F := by
  intro y hy
  rcases mem_tube_iff.mp hy with ⟨t, ht, hyt⟩
  exact Set.mem_iUnion.mpr ⟨x + t • ω,
    Set.mem_iUnion.mpr ⟨hF ⟨t, ht, rfl⟩, hyt⟩⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ae_sphereMeasure_norm (n : ℕ) :
    ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n, ‖ω‖ = 1 := by
  unfold OAI.Analysis.Fourier.Restriction.sphereMeasure
  apply (ae_map_iff measurable_subtype_coe.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  exact Eventually.of_forall fun ω ↦ by
    simpa only [Metric.mem_sphere, dist_zero_right] using ω.property

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kakeya_neighborhood_maximal_lower {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {F : Set (Space n)} (hF : OAI.OMeasureTheory.Kakeya.IsKakeyaSet F) :
    ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n,
      1 ≤ OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ ((openNeighborhood δ F).indicator (fun _ ↦ (1 : ℂ))) ω := by
  filter_upwards [ae_sphereMeasure_norm n] with ω hω
  obtain ⟨x, hx⟩ := hF ω hω
  exact one_le_kakeyaMaximal_indicator hδ (tube_subset_openNeighborhood hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kakeyaMaximal_implies_neighborhood_bound (hK : OAI.OMeasureTheory.Kakeya.KakeyaMaximalConjecture)
    (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ F : Set (Space n),
      OAI.OMeasureTheory.Kakeya.IsKakeyaSet F → volume (openNeighborhood δ F) ≠ ∞ →
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / (n : ℝ)) ≤
        ENNReal.ofReal (C * δ ^ (-ε)) *
          volume (openNeighborhood δ F) ^ (1 / (n : ℝ)) := by
  obtain ⟨C, hC, hCf⟩ := hK n hn ε hε
  refine ⟨C, hC, fun δ hδ hδ1 F hF hfinite ↦ ?_⟩
  have hmeas := (isOpen_openNeighborhood δ F).measurableSet
  let f : Space n → ℂ := (openNeighborhood δ F).indicator (fun _ ↦ 1)
  have hf : MemLp f n := memLp_indicator_const n hmeas.nullMeasurableSet 1 (.inr hfinite)
  obtain ⟨_, hbound⟩ := hCf δ hδ hδ1 f hf
  have hlo : eLpNorm (fun _ : Space n ↦ (1 : ℝ≥0∞)) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      eLpNorm (OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply eLpNorm_mono_enorm_ae aestronglyMeasurable_const
    exact kakeya_neighborhood_maximal_lower hδ hF
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hninf : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have hnorm : eLpNorm f n volume = volume (openNeighborhood δ F) ^ (1 / (n : ℝ)) := by
    simpa only [f, enorm_one, one_mul, ENNReal.toReal_natCast] using
      (eLpNorm_indicator_const (c := (1 : ℂ)) hmeas.nullMeasurableSet hn0 hninf)
  have hone : eLpNorm (fun _ : Space n ↦ (1 : ℝ≥0∞)) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ^ (1 / (n : ℝ)) := by
    simpa only [enorm_eq_self, one_mul, ENNReal.toReal_natCast] using
      (eLpNorm_const' (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (1 : ℝ≥0∞) hn0 hninf)
  rw [← hone, ← hnorm]
  exact hlo.trans hbound

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0130

noncomputable section WrapFile0131
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def sphereCosineKernel {n : ℕ} (x : Space n) : ℝ :=
  ∫ ω, Real.cos (inner ℝ x ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def axisSphereCosineKernel {n : ℕ} (v : Space n) (r : ℝ) : ℝ :=
  sphereCosineKernel (r • v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphereCosineKernel_orthogonal {n : ℕ}
    (e : Space n ≃ₗᵢ[ℝ] Space n) (x : Space n) :
    sphereCosineKernel (e x) = sphereCosineKernel x := by
  have H := (measurePreserving_sphere_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ω => Real.cos (inner ℝ (e x) ω))
  simpa only [sphereCosineKernel, e.inner_map_map] using H.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphereCosineKernel_eq_of_norm_eq {n : ℕ} {x y : Space n}
    (h : ‖x‖ = ‖y‖) : sphereCosineKernel x = sphereCosineKernel y := by
  let e : Space n ≃ₗᵢ[ℝ] Space n := (ℝ ∙ (x - y))ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub h
  rw [← he]
  exact (sphereCosineKernel_orthogonal e x).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphereCosineKernel_radial {n : ℕ} {v : Space n} (hv : ‖v‖ = 1)
    (x : Space n) : sphereCosineKernel x = axisSphereCosineKernel v ‖x‖ := by
  apply sphereCosineKernel_eq_of_norm_eq
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), hv, mul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_sphere_cosine {n : ℕ} (x : Space n) :
    Integrable (fun ω => Real.cos (inner ℝ x ω)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (1 : ℝ)).mono'
    (by fun_prop)
  filter_upwards [] with ω
  exact Real.abs_cos_le_one _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_sphereCosineKernel (n : ℕ) : Continuous (sphereCosineKernel (n := n)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall (fun z => (integrable_sphere_cosine z).aestronglyMeasurable)
  · exact Eventually.of_forall (fun z => Eventually.of_forall (fun ω => Real.abs_cos_le_one _))
  · exact integrable_const _
  · exact Eventually.of_forall (fun ω => (by fun_prop : Continuous (fun z : Space n =>
      Real.cos (inner ℝ z ω))).tendsto x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem axisSphereCosineKernel_zero {n : ℕ} (v : Space n) :
    axisSphereCosineKernel v 0 = (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real univ := by
  simp [axisSphereCosineKernel, sphereCosineKernel]

end OAI.Analysis.Fourier.Radial
end
end WrapFile0131

noncomputable section WrapFile0141
open OAI.Analysis.Fourier.Wave

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetCap {n : ℕ} (δ : ℝ) (v : Space n) : Set (Space n) :=
  {ω | ‖ω‖ = 1 ∧ ‖ω - v‖ ≤ δ / 32}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurableSet_packetCap {n : ℕ} (δ : ℝ) (v : Space n) :
    MeasurableSet (packetCap δ v) := by
  have hc : Continuous (fun ω : Space n ↦ ‖ω - v‖) := by fun_prop
  exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (isClosed_le hc continuous_const).measurableSet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCaps_disjoint {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {v w : Space n} (hsep : δ ≤ dist v w) :
    Disjoint (packetCap δ v) (packetCap δ w) := by
  apply Set.disjoint_left.mpr
  intro ω hωv hωw
  have ht := dist_triangle v ω w
  have hv : dist v ω ≤ δ / 32 := by simpa only [dist_comm v ω, dist_eq_norm] using hωv.2
  have hw : dist ω w ≤ δ / 32 := by simpa only [dist_eq_norm] using hωw.2
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def capPacket {n : ℕ} (δ : ℝ) (v x : Space n) : Space n → ℂ :=
  (packetCap δ v).indicator (fun ω ↦
    Complex.exp (-Complex.I * ((inner ℝ x ω / δ ^ 2 : ℝ) : ℂ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_capPacket {n : ℕ} (δ : ℝ) (v x : Space n) :
    Integrable (capPacket δ v x) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hm : AEStronglyMeasurable
      (fun ω : Space n ↦ Complex.exp (-Complex.I * ((inner ℝ x ω / δ ^ 2 : ℝ) : ℂ)))
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by fun_prop
  apply Integrable.indicator _ (measurableSet_packetCap δ v)
  apply (integrable_const (1 : ℝ)).mono' hm
  exact Filter.Eventually.of_forall fun ω ↦ by
    simp only [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, zero_mul, mul_zero, sub_zero, Real.exp_zero, le_refl]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_capPacket {n : ℕ} (δ : ℝ) (v x ω : Space n) :
    ‖capPacket δ v x ω‖ = (packetCap δ v).indicator (fun _ ↦ (1 : ℝ)) ω := by
  by_cases hω : ω ∈ packetCap δ v
  · simp only [capPacket, Set.indicator_of_mem hω, Complex.norm_exp, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero, Real.exp_zero]
  · simp [capPacket, hω]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_mul_capPacket_rpow {n : ℕ} (δ : ℝ) (v x ω : Space n)
    (c : ℂ) {p : ℝ} (hp : 0 < p) :
    ‖c * capPacket δ v x ω‖ ^ p =
      (packetCap δ v).indicator (fun _ ↦ ‖c‖ ^ p) ω := by
  rw [norm_mul, norm_capPacket]
  by_cases hω : ω ∈ packetCap δ v <;> simp [hω, Real.zero_rpow hp.ne']

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_norm_mul_capPacket_rpow {n : ℕ} (δ : ℝ) (v x : Space n)
    (c : ℂ) {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω ↦ ‖c * capPacket δ v x ω‖ ^ p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  simp_rw [norm_mul_capPacket_rpow δ v x _ c hp]
  exact (integrable_const _).indicator (measurableSet_packetCap δ v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_norm_mul_capPacket_rpow {n : ℕ} (δ : ℝ) (v x : Space n)
    (c : ℂ) {p : ℝ} (hp : 0 < p) :
    (∫ ω, ‖c * capPacket δ v x ω‖ ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      ‖c‖ ^ p * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ v) := by
  simp_rw [norm_mul_capPacket_rpow δ v x _ c hp]
  rw [integral_indicator (measurableSet_packetCap δ v), setIntegral_const]
  simp only [smul_eq_mul, mul_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_phase_factorization {n : ℕ} (δ : ℝ) (x y v ω : Space n) :
    Complex.exp (Complex.I * ((inner ℝ ((δ ^ 2)⁻¹ • y) ω : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((inner ℝ x ω / δ ^ 2 : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((inner ℝ (y - x) v / δ ^ 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((inner ℝ (y - x) (ω - v) / δ ^ 2 : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [real_inner_smul_left, inner_sub_left, inner_sub_right]
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_extension_capPacket {n : ℕ} (δ : ℝ) (v x y : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (capPacket δ v x) ((δ ^ 2)⁻¹ • y)‖ =
      ‖∫ ω in packetCap δ v,
        Complex.exp (Complex.I * ((inner ℝ (y - x) (ω - v) / δ ^ 2 : ℝ) : ℂ))
          ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ := by
  have heq : OAI.Analysis.Fourier.Restriction.sphericalExtension (capPacket δ v x) ((δ ^ 2)⁻¹ • y) =
      Complex.exp (Complex.I * ((inner ℝ (y - x) v / δ ^ 2 : ℝ) : ℂ)) *
      ∫ ω in packetCap δ v,
        Complex.exp (Complex.I * ((inner ℝ (y - x) (ω - v) / δ ^ 2 : ℝ) : ℂ))
          ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
    calc
      OAI.Analysis.Fourier.Restriction.sphericalExtension (capPacket δ v x) ((δ ^ 2)⁻¹ • y) =
        ∫ ω in packetCap δ v,
          Complex.exp (Complex.I * ((inner ℝ ((δ ^ 2)⁻¹ • y) ω : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((inner ℝ x ω / δ ^ 2 : ℝ) : ℂ)) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
            rw [OAI.Analysis.Fourier.Restriction.sphericalExtension, ← integral_indicator (measurableSet_packetCap δ v)]
            apply integral_congr_ae
            exact Eventually.of_forall fun ω ↦ by
              by_cases hω : ω ∈ packetCap δ v <;> simp [capPacket, hω]
      _ = _ := by
        simp_rw [packet_phase_factorization δ x y v]
        exact integral_const_mul _ _
  rw [heq, norm_mul]
  have hnorm : ‖Complex.exp (Complex.I * ((inner ℝ (y - x) v / δ ^ 2 : ℝ) : ℂ))‖ = 1 := by
    simp only [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Real.exp_zero]
  rw [hnorm, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cap_packet_lower_bound {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {v x y : Space n} (hv : ‖v‖ = 1) (hy : y ∈ OAI.OMeasureTheory.Kakeya.tube (2 * δ) v x) :
    (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ v) / 2 ≤
      ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (capPacket δ v x) ((δ ^ 2)⁻¹ • y)‖ := by
  rcases mem_tube_iff.mp hy with ⟨t, ht, hyt⟩
  let z := y - (x + t • v)
  have hz : ‖z‖ ≤ 2 * δ := by simpa only [z, dist_eq_norm] using hyt.le
  have hyz : y - x = t • v + z := by dsimp [z]; abel
  have hsmall : ∀ᵐ ω ∂(OAI.Analysis.Fourier.Restriction.sphereMeasure n).restrict (packetCap δ v),
      |inner ℝ (y - x) (ω - v) / δ ^ 2| ≤ 1 / 4 := by
    filter_upwards [ae_restrict_mem (measurableSet_packetCap δ v)] with ω hω
    rw [hyz]
    exact (cap_packet_phase_bound_small hδ hω.1 hv (abs_le.mpr ht) hz hω.2).le
  have h := OAI.Analysis.Fourier.Restriction.small_phase_integral_lower_bound
    ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).restrict (packetCap δ v))
    (fun ω ↦ inner ℝ (y - x) (ω - v) / δ ^ 2) (by fun_prop) hsmall
  rw [norm_extension_capPacket]
  simpa [Measure.real] using h

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0141

noncomputable section WrapFile0133
open OAI.Analysis.Fourier.Wave

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ae_sphere_inner_bound {n : ℕ} (v : Space n) :
    ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n, |inner ℝ v ω| ≤ ‖v‖ := by
  filter_upwards [OAI.OMeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
  simpa only [hω, mul_one] using abs_real_inner_le_norm v ω

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_sphere_inner {n : ℕ} (v : Space n) :
    Integrable (fun ω => inner ℝ v ω) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) ‖v‖).mono' (by fun_prop)
  exact ae_sphere_inner_bound v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def sphereCosineLineDeriv {n : ℕ} (x v : Space n) (t : ℝ) : ℝ :=
  ∫ ω, -(inner ℝ v ω) * Real.sin (inner ℝ (x + t • v) ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def sphereCosineLineSecond {n : ℕ} (x v : Space n) (t : ℝ) : ℝ :=
  ∫ ω, -(inner ℝ v ω) ^ 2 * Real.cos (inner ℝ (x + t • v) ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_sphereCosineLine {n : ℕ} (x v : Space n) (t : ℝ) :
    HasDerivAt (fun s => sphereCosineKernel (x + s • v)) (sphereCosineLineDeriv x v t) t := by
  have H := hasDerivAt_cosineIntegral
    (w := fun _ : Space n => (1 : ℝ))
    (a := fun ω => inner ℝ x ω) (b := fun ω => inner ℝ v ω)
    (integrable_const _) (by fun_prop) (by fun_prop) (ae_sphere_inner_bound v) t
  simpa only [sphereCosineKernel, sphereCosineLineDeriv, one_mul, neg_mul,
    inner_add_left, real_inner_smul_left] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_sphereCosineLineDeriv {n : ℕ} (x v : Space n) (t : ℝ) :
    HasDerivAt (sphereCosineLineDeriv x v) (sphereCosineLineSecond x v t) t := by
  have H := hasDerivAt_sineIntegral (integrable_sphere_inner v).neg
    (a := fun ω => inner ℝ x ω) (b := fun ω => inner ℝ v ω)
    (by fun_prop) (by fun_prop) (ae_sphere_inner_bound v) t
  convert H using 1
  · funext s
    simp only [sphereCosineLineDeriv, inner_add_left, real_inner_smul_left, Pi.neg_apply]
  · apply integral_congr_ae
    filter_upwards [] with ω
    simp only [inner_add_left, real_inner_smul_left, Pi.neg_apply]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_axisSphereCosineKernel {n : ℕ} (v : Space n) (t : ℝ) :
    HasDerivAt (axisSphereCosineKernel v) (sphereCosineLineDeriv 0 v t) t := by
  change HasDerivAt (fun s => sphereCosineKernel (s • v)) _ t
  simpa only [zero_add] using hasDerivAt_sphereCosineLine 0 v t

end OAI.Analysis.Fourier.Radial
end
end WrapFile0133

noncomputable section WrapFile0135
open OAI.Analysis.Fourier.Wave

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_orthogonal_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : inner ℝ v w = 0) (r t : ℝ) :
    ‖r • v + t • w‖ = radialTransverseCurve r t := by
  have H : ‖r • v + t • w‖ ^ 2 = r ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hv, hw, mul_one,
      real_inner_smul_left, real_inner_smul_right, hvw, mul_zero, add_zero,
      sq_abs]
  calc
    _ = Real.sqrt (‖r • v + t • w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = radialTransverseCurve r t := congrArg Real.sqrt H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphereCosine_transverse_deriv {n : ℕ} {v w : Space n}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    sphereCosineLineDeriv (r • v) w t =
      sphereCosineLineDeriv 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t) := by
  have H := (hasDerivAt_axisSphereCosineKernel v (radialTransverseCurve r t)).comp t
    (hasDerivAt_radialTransverseCurve hr t)
  have Heq : (fun s => sphereCosineKernel (r • v + s • w)) =
      (fun s => axisSphereCosineKernel v (radialTransverseCurve r s)) := by
    funext s
    rw [sphereCosineKernel_radial hv, norm_orthogonal_line hv hw hvw]
  apply (hasDerivAt_sphereCosineLine (r • v) w t).unique
  rw [Heq]
  exact H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphereCosine_transverse_second {n : ℕ} {v w : Space n}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    {r : ℝ} (hr : 0 < r) :
    sphereCosineLineSecond (r • v) w 0 = sphereCosineLineDeriv 0 v r / r := by
  have H := hasDerivAt_radialTransverseSecond hr
    (hasDerivAt_sphereCosineLineDeriv 0 v r)
  apply (hasDerivAt_sphereCosineLineDeriv (r • v) w 0).unique
  have Heq : sphereCosineLineDeriv (r • v) w =
      (fun t => sphereCosineLineDeriv 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t)) := by
    funext t
    exact sphereCosine_transverse_deriv hv hw hvw hr t
  rw [Heq]
  exact H

end OAI.Analysis.Fourier.Radial
end
end WrapFile0135

noncomputable section WrapFile0152
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped BigOperators

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def splitSigns (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun ε := (ε 0, fun i ↦ ε i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv ε := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  right_inv p := by ext <;> simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_signs_succ {β : Type*} [AddCommMonoid β] (n : ℕ)
    (F : (Fin (n + 1) → Bool) → β) :
    ∑ ε, F ε = ∑ b : Bool, ∑ ε : Fin n → Bool, F (Fin.cons b ε) := by
  have h := (splitSigns n).symm.sum_comp F
  simpa only [Fintype.sum_prod_type, splitSigns, Equiv.coe_fn_symm_mk] using h.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def signedSum {m : ℕ} (z : Fin m → ℂ) (ε : Fin m → Bool) : ℂ :=
  ∑ i, if ε i then z i else -z i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem signedSum_cons {m : ℕ} (z : Fin (m + 1) → ℂ) (b : Bool) (ε : Fin m → Bool) :
    signedSum z (Fin.cons b ε) = (if b then z 0 else -z 0) + signedSum (fun i ↦ z i.succ) ε := by
  simp [signedSum, Fin.sum_univ_succ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_signedSum_rpow_disjoint {m : ℕ} (z : Fin m → ℂ) (ε : Fin m → Bool)
    {p : ℝ} (hp : 0 < p) (hdis : ∀ i j, i ≠ j → z i = 0 ∨ z j = 0) :
    ‖signedSum z ε‖ ^ p = ∑ i, ‖z i‖ ^ p := by
  classical
  by_cases hz : ∀ i, z i = 0
  · simp [signedSum, hz, Real.zero_rpow hp.ne']
  · obtain ⟨i, hi⟩ := not_forall.mp hz
    have hzero (j : Fin m) (hji : j ≠ i) : z j = 0 :=
      (hdis j i hji).resolve_right hi
    have hs : signedSum z ε = if ε i then z i else -z i := by
      unfold signedSum
      apply Finset.sum_eq_single i
      · intro j _ hji
        simp [hzero j hji]
      · simp
    have hr : (∑ j, ‖z j‖ ^ p) = ‖z i‖ ^ p := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        simp [hzero j hji, Real.zero_rpow hp.ne']
      · simp
    rw [hs, hr]
    cases ε i <;> simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_signedPackets_rpow {n m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (v x : Fin m → Space n) (c : Fin m → ℂ) (ε : Fin m → Bool)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    {p : ℝ} (hp : 0 < p) (ω : Space n) :
    ‖signedSum (fun i ↦ c i * capPacket δ (v i) (x i) ω) ε‖ ^ p =
      ∑ i, ‖c i * capPacket δ (v i) (x i) ω‖ ^ p := by
  apply norm_signedSum_rpow_disjoint _ _ hp
  intro i j hij
  by_cases hωi : ω ∈ packetCap δ (v i)
  · right
    have hωj : ω ∉ packetCap δ (v j) := fun hj ↦
      Set.disjoint_left.mp (packetCaps_disjoint hδ (hsep i j hij)) hωi hj
    simp [capPacket, hωj]
  · left
    simp [capPacket, hωi]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_norm_signedPackets_rpow {n m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (v x : Fin m → Space n) (c : Fin m → ℂ) (ε : Fin m → Bool)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    {p : ℝ} (hp : 0 < p) :
    (∫ ω, ‖signedSum (fun i ↦ c i * capPacket δ (v i) (x i) ω) ε‖ ^ p
      ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      ∑ i, ‖c i‖ ^ p * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)) := by
  simp_rw [norm_signedPackets_rpow hδ v x c ε hsep hp]
  rw [integral_finsetSum Finset.univ
    (fun i _ ↦ integrable_norm_mul_capPacket_rpow δ (v i) (x i) (c i) hp)]
  simp_rw [integral_norm_mul_capPacket_rpow δ _ _ _ hp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_signedPackets {n m : ℕ} (δ : ℝ)
    (v x : Fin m → Space n) (c : Fin m → ℂ) (ε : Fin m → Bool) :
    Integrable (fun ω ↦ signedSum (fun i ↦ c i * capPacket δ (v i) (x i) ω) ε)
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply integrable_finsetSum
  intro i _
  cases hε : ε i
  · simpa [hε] using ((integrable_capPacket δ (v i) (x i)).const_mul (c i)).neg
  · simpa [hε] using (integrable_capPacket δ (v i) (x i)).const_mul (c i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_signedPackets {n m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (v x : Fin m → Space n) (c : Fin m → ℂ) (ε : Fin m → Bool)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    {p : ℝ} (hp : 0 < p) :
    MemLp (fun ω ↦ signedSum (fun i ↦ c i * capPacket δ (v i) (x i) ω) ε)
      (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hm := (integrable_signedPackets δ v x c ε).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  simp only [ENNReal.toReal_ofReal hp.le]
  simp_rw [norm_signedPackets_rpow hδ v x c ε hsep hp]
  exact integrable_finsetSum Finset.univ
    (fun i _ ↦ integrable_norm_mul_capPacket_rpow δ (v i) (x i) (c i) hp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_signedSum {n m : ℕ} (g : Fin m → Space n → ℂ)
    (hg : ∀ i, Integrable (g i) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (ε : Fin m → Bool) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ signedSum (fun i ↦ g i ω) ε) x =
      signedSum (fun i ↦ OAI.Analysis.Fourier.Restriction.sphericalExtension (g i) x) ε := by
  have hint (i : Fin m) : Integrable (fun ω ↦ if ε i then g i ω else -g i ω)
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    cases hε : ε i
    · simpa [hε] using (hg i).neg
    · simpa [hε] using hg i
  unfold signedSum
  rw [OAI.Analysis.Fourier.Restriction.sphericalExtension_sum Finset.univ _ (fun i _ ↦ hint i)]
  apply Finset.sum_congr rfl
  intro i _
  cases hε : ε i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simpa only [neg_one_mul] using OAI.Analysis.Fourier.Restriction.sphericalExtension_const_mul (-1) (g i) x
  · simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sign_square_sum (m : ℕ) (z : Fin m → ℂ) :
    ∑ ε : Fin m → Bool, ‖signedSum z ε‖ ^ 2 = (2 : ℝ) ^ m * ∑ i, ‖z i‖ ^ 2 := by
  induction m with
  | zero => simp [signedSum]
  | succ m ih =>
    rw [sum_signs_succ]
    simp only [signedSum_cons]
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    have hpar (ε : Fin m → Bool) :
        ‖z 0 + signedSum (fun i ↦ z i.succ) ε‖ ^ 2 +
          ‖-z 0 + signedSum (fun i ↦ z i.succ) ε‖ ^ 2 =
        2 * (‖z 0‖ ^ 2 + ‖signedSum (fun i ↦ z i.succ) ε‖ ^ 2) := by
      have h := parallelogram_law_with_norm ℂ (signedSum (fun i ↦ z i.succ) ε) (z 0)
      simpa only [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
    simp_rw [hpar, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Fin.sum_univ_succ, pow_succ]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_average_rpow_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 1 ≤ q) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ((∑ i, a i) / Fintype.card ι) ^ q ≤ (∑ i, a i ^ q) / Fintype.card ι := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : (∑ _i : ι, (Fintype.card ι : ℝ)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard.ne'
  have h := (convexOn_rpow hq).map_sum_le
    (t := Finset.univ) (w := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
    (p := a) (fun _ _ ↦ inv_nonneg.mpr hcard.le) hw (fun i _ ↦ ha i)
  calc
    ((∑ i, a i) / Fintype.card ι) ^ q =
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i, a i) ^ q := by congr 1; ring
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, a i ^ q := by
      simpa only [smul_eq_mul, ← Finset.mul_sum] using h
    _ = (∑ i, a i ^ q) / Fintype.card ι := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sign_randomization_lower {m : ℕ} (z : Fin m → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    (∑ i, ‖z i‖ ^ 2) ^ (p / 2) ≤
      (∑ ε : Fin m → Bool, ‖signedSum z ε‖ ^ p) / (2 : ℝ) ^ m := by
  have h := finite_average_rpow_le (by linarith : 1 ≤ p / 2)
    (fun ε : Fin m → Bool ↦ ‖signedSum z ε‖ ^ 2) (fun _ ↦ sq_nonneg _)
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by simp
  rw [hcard, sign_square_sum] at h
  have hcancel : ((2 : ℝ) ^ m * ∑ i, ‖z i‖ ^ 2) / 2 ^ m = ∑ i, ‖z i‖ ^ 2 := by
    field_simp
  rw [hcancel] at h
  have hrpow (ε : Fin m → Bool) :
      (‖signedSum z ε‖ ^ 2) ^ (p / 2) = ‖signedSum z ε‖ ^ p := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _) 2]
    congr 1
    push_cast
    ring
  simpa only [hrpow] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_sign_randomization_lower {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {m : ℕ} (z : Fin m → α → ℂ) {p : ℝ} (hp : 2 ≤ p)
    (hz : ∀ i, AEStronglyMeasurable (z i) μ)
    (hints : ∀ ε : Fin m → Bool,
      Integrable (fun x ↦ ‖signedSum (fun i ↦ z i x) ε‖ ^ p) μ) :
    Integrable (fun x ↦ (∑ i, ‖z i x‖ ^ 2) ^ (p / 2)) μ ∧
    (∫ x, (∑ i, ‖z i x‖ ^ 2) ^ (p / 2) ∂μ) ≤
      (∑ ε : Fin m → Bool, ∫ x, ‖signedSum (fun i ↦ z i x) ε‖ ^ p ∂μ) / (2 : ℝ) ^ m := by
  have hmean : Integrable
      (fun x ↦ (∑ ε : Fin m → Bool, ‖signedSum (fun i ↦ z i x) ε‖ ^ p) / (2 : ℝ) ^ m) μ :=
    (integrable_finsetSum Finset.univ (fun ε _ ↦ hints ε)).div_const _
  have hmeas : AEStronglyMeasurable (fun x ↦ (∑ i, ‖z i x‖ ^ 2) ^ (p / 2)) μ := by
    have hsum : AEStronglyMeasurable (fun x ↦ ∑ i, ‖z i x‖ ^ 2) μ := by fun_prop
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ p / 2)).comp_aestronglyMeasurable hsum
  have hbound (x : α) : (∑ i, ‖z i x‖ ^ 2) ^ (p / 2) ≤
      (∑ ε : Fin m → Bool, ‖signedSum (fun i ↦ z i x) ε‖ ^ p) / (2 : ℝ) ^ m :=
    sign_randomization_lower (fun i ↦ z i x) hp
  have hi : Integrable (fun x ↦ (∑ i, ‖z i x‖ ^ 2) ^ (p / 2)) μ := by
    apply hmean.mono' hmeas
    exact Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact hbound x
  refine ⟨hi, ?_⟩
  calc
    (∫ x, (∑ i, ‖z i x‖ ^ 2) ^ (p / 2) ∂μ) ≤
      ∫ x, (∑ ε : Fin m → Bool, ‖signedSum (fun i ↦ z i x) ε‖ ^ p) / (2 : ℝ) ^ m ∂μ :=
        integral_mono hi hmean hbound
    _ = _ := by
      rw [integral_div, integral_finsetSum Finset.univ (fun ε _ ↦ hints ε)]

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0152

noncomputable section WrapFile0142
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphereMeasure_packetCap {n : ℕ} (δ : ℝ) (v : Space n) :
    OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.OMeasureTheory.Kakeya.packetCap δ v) =
      (n : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • OAI.OMeasureTheory.Kakeya.packetCap δ v) := by
  have himage : (Subtype.val : sphere (0 : Space n) 1 → Space n) ''
      ((Subtype.val : sphere (0 : Space n) 1 → Space n) ⁻¹' OAI.OMeasureTheory.Kakeya.packetCap δ v) =
      OAI.OMeasureTheory.Kakeya.packetCap δ v := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hy
    · intro x hx
      refine ⟨⟨x, ?_⟩, hx, rfl⟩
      simpa only [mem_sphere, dist_zero_right] using hx.1
  rw [OAI.Analysis.Fourier.Restriction.sphereMeasure, Measure.map_apply measurable_subtype_coe (OAI.OMeasureTheory.Kakeya.measurableSet_packetCap δ v),
    Measure.toSphere_apply' _ ((OAI.OMeasureTheory.Kakeya.measurableSet_packetCap δ v).preimage measurable_subtype_coe),
    himage]
  simp [Space]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_normalize_sub_unit_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : E} (hx : x ≠ 0) (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) :
    r * ‖‖x‖⁻¹ • x - v‖ ≤ 2 * ‖x - r • v‖ := by
  let u : E := ‖x‖⁻¹ • x
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hxnorm]
  have hux : ‖x‖ • u = x := by simp [u, smul_smul, hxnorm]
  have hid : r • (u - v) = (r - ‖x‖) • u + (x - r • v) := by
    rw [sub_smul, hux, smul_sub]
    abel
  have hnormrv : ‖r • v‖ = r := by simp [norm_smul, hv, abs_of_pos hr]
  have hrev : |r - ‖x‖| ≤ ‖x - r • v‖ := by
    simpa only [hnormrv, norm_sub_rev] using abs_norm_sub_norm_le (r • v) x
  calc
    r * ‖‖x‖⁻¹ • x - v‖ = ‖r • (u - v)‖ := by simp [norm_smul, abs_of_pos hr, u]
    _ = ‖(r - ‖x‖) • u + (x - r • v)‖ := by rw [hid]
    _ ≤ ‖(r - ‖x‖) • u‖ + ‖x - r • v‖ := norm_add_le _ _
    _ = |r - ‖x‖| + ‖x - r • v‖ := by simp [norm_smul, hu]
    _ ≤ 2 * ‖x - r • v‖ := by linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ball_subset_packetCap_cone {n : ℕ} {δ r : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1)
    (hrlo : 1 / 2 ≤ r) (hrhi : r ≤ 3 / 4) :
    ball (r • v) (δ / 512) ⊆ Ioo (0 : ℝ) 1 • OAI.OMeasureTheory.Kakeya.packetCap δ v := by
  intro x hx
  have hdist : ‖x - r • v‖ < δ / 512 := hx
  have hr : 0 < r := by linarith
  have hnormrv : ‖r • v‖ = r := by simp [norm_smul, hv, abs_of_pos hr]
  have hx0 : x ≠ 0 := by
    intro hx0
    simp only [hx0, zero_sub, norm_neg, hnormrv] at hdist
    linarith
  have hx1 : ‖x‖ < 1 := by
    have ht := norm_add_le (x - r • v) (r • v)
    rw [sub_add_cancel, hnormrv] at ht
    linarith
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, norm_ne_zero_iff.mpr hx0]
  have hcap : ‖‖x‖⁻¹ • x - v‖ ≤ δ / 32 := by
    have ht := norm_normalize_sub_unit_mul hx0 hv hr
    have hn := norm_nonneg (‖x‖⁻¹ • x - v)
    nlinarith
  refine ⟨‖x‖, ⟨norm_pos_iff.mpr hx0, hx1⟩, ‖x‖⁻¹ • x, ⟨hunit, hcap⟩, ?_⟩
  simp [smul_smul, norm_ne_zero_iff.mpr hx0]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def capPackingCenter {n : ℕ} (δ : ℝ) (v : Space n) (j : ℕ) : Space n :=
  (1 / 2 + (j : ℝ) * δ / 4) • v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem capPacking_count_lower {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    1 / (2 * δ) ≤ (⌊1 / δ⌋₊ : ℝ) := by
  have hge : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa)
  have hfloor : 1 ≤ ⌊1 / δ⌋₊ := Nat.le_floor (by simpa using hge)
  have hfloor' : (1 : ℝ) ≤ (⌊1 / δ⌋₊ : ℝ) := by exact_mod_cast hfloor
  have hlt := Nat.lt_floor_add_one (1 / δ)
  have heq : 1 / (2 * δ) = (1 / δ) / 2 := by ring
  rw [heq]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem capPacking_ball_subset {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1)
    {j : ℕ} (hj : j < ⌊1 / δ⌋₊) :
    ball (capPackingCenter δ v j) (δ / 512) ⊆ Ioo (0 : ℝ) 1 • OAI.OMeasureTheory.Kakeya.packetCap δ v := by
  have hjle : (j : ℝ) ≤ 1 / δ :=
    (Nat.cast_le.mpr hj.le).trans (Nat.floor_le (by positivity))
  have hjmul : (j : ℝ) * δ ≤ 1 := (le_div_iff₀ hδ).mp hjle
  apply ball_subset_packetCap_cone hδ hδone hv
  · have hnonneg : 0 ≤ (j : ℝ) * δ / 4 := by positivity
    linarith
  · linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem capPacking_balls_disjoint {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (ball (capPackingCenter δ v i) (δ / 512))
      (ball (capPackingCenter δ v j) (δ / 512)) := by
  have hdiff : 1 ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
      have hlt : (i : ℝ) < j := by exact_mod_cast h
      rw [abs_of_neg (sub_neg.mpr hlt)]
      linarith
    · have hcast : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
      have hlt : (j : ℝ) < i := by exact_mod_cast h
      rw [abs_of_pos (sub_pos.mpr hlt)]
      linarith
  have hsep : δ / 4 ≤ dist (capPackingCenter δ v i) (capPackingCenter δ v j) := by
    rw [capPackingCenter, capPackingCenter, dist_eq_norm, ← sub_smul, norm_smul, hv,
      mul_one, Real.norm_eq_abs]
    have heq : (1 / 2 + (i : ℝ) * δ / 4) - (1 / 2 + (j : ℝ) * δ / 4) =
        ((i : ℝ) - j) * (δ / 4) := by ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < δ / 4)]
    nlinarith
  apply Metric.ball_disjoint_ball
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem capPacking_measure_le {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (∑ j ∈ Finset.range ⌊1 / δ⌋₊,
      volume (ball (capPackingCenter δ v j) (δ / 512))) ≤
      volume (Ioo (0 : ℝ) 1 • OAI.OMeasureTheory.Kakeya.packetCap δ v) := by
  rw [← measure_biUnion_finset (fun i _ j _ hij ↦ capPacking_balls_disjoint hδ hv hij)
    (fun _ _ ↦ measurableSet_ball)]
  apply measure_mono
  intro x hx
  obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
  exact capPacking_ball_subset hδ hδone hv (Finset.mem_range.mp hj) hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCap_measure_lower_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (n : ℝ≥0∞) * (⌊1 / δ⌋₊ : ℝ≥0∞) * ENNReal.ofReal ((δ / 512) ^ n) *
      volume (ball (0 : Space n) 1) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.OMeasureTheory.Kakeya.packetCap δ v) := by
  rw [sphereMeasure_packetCap]
  have h := capPacking_measure_le hδ hδone hv
  simp_rw [(volume : Measure (Space n)).addHaar_ball_of_pos _
    (show 0 < δ / 512 by positivity)] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ≥0∞) by positivity)
  simpa [Space, nsmul_eq_mul, mul_assoc] using hm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCap_real_lower_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (n : ℝ) * (⌊1 / δ⌋₊ : ℝ) * ((δ / 512) ^ n) *
      volume.real (ball (0 : Space n) 1) ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.OMeasureTheory.Kakeya.packetCap δ v) := by
  have h := ENNReal.toReal_mono (measure_ne_top (OAI.Analysis.Fourier.Restriction.sphereMeasure n) _)
    (packetCap_measure_lower_floor hδ hδone hv)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ (δ / 512) ^ n by positivity), Measure.real] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCap_real_lower {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    ((n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) ≤
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.OMeasureTheory.Kakeya.packetCap δ v) := by
  have hfloor := capPacking_count_lower hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : Space n) 1) := ENNReal.toReal_nonneg
  have hmono : (n : ℝ) * (1 / (2 * δ)) * ((δ / 512) ^ n) *
      volume.real (ball (0 : Space n) 1) ≤
      (n : ℝ) * (⌊1 / δ⌋₊ : ℝ) * ((δ / 512) ^ n) * volume.real (ball (0 : Space n) 1) := by
    gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (n : ℝ) * (1 / (2 * δ)) * ((δ / 512) ^ n) *
      volume.real (ball (0 : Space n) 1) =
      ((n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) := by
    rw [div_pow, hp]
    field_simp
  rw [heq] at hmono
  exact hmono.trans (packetCap_real_lower_floor hδ hδone hv)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCap_lower_coefficient_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv : 0 < volume.real (ball (0 : Space n) 1) :=
    ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one))
      measure_ball_lt_top.ne
  positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCap_cone_subset_cover {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) :
    Ioo (0 : ℝ) 1 • OAI.OMeasureTheory.Kakeya.packetCap δ v ⊆
      ⋃ j ∈ Finset.range (⌊1 / δ⌋₊ + 1), ball (((j : ℝ) * δ) • v) (2 * δ) := by
  rintro x ⟨r, hr, ω, hω, rfl⟩
  let j : ℕ := ⌊r / δ⌋₊
  have hj : j < ⌊1 / δ⌋₊ + 1 := by
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right hr.2.le hδ.le)
  have hjlo : (j : ℝ) * δ ≤ r := by
    exact (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hr.1.le hδ.le))
  have hjhi : r < (j : ℝ) * δ + δ := by
    have ht := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (r / δ))
    dsimp [j]
    linarith
  apply mem_iUnion₂.mpr
  refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
  rw [mem_ball, dist_eq_norm]
  have hid : r • ω - ((j : ℝ) * δ) • v =
      r • (ω - v) + (r - (j : ℝ) * δ) • v := by
    rw [smul_sub, sub_smul]
    abel
  rw [hid]
  have hnorm : ‖r • (ω - v)‖ ≤ δ / 32 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    calc r * ‖ω - v‖ ≤ 1 * (δ / 32) := mul_le_mul hr.2.le hω.2 (norm_nonneg _) (by norm_num)
         _ = δ / 32 := one_mul _
  have hnorm' : ‖(r - (j : ℝ) * δ) • v‖ < δ := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hjlo)]
    linarith
  exact (norm_add_le _ _).trans_lt (by linarith)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem capCover_count_upper {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    (⌊1 / δ⌋₊ + 1 : ℝ) ≤ 2 / δ := by
  have hfloor := Nat.floor_le (by positivity : 0 ≤ 1 / δ)
  have hge : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa)
  have heq : 2 / δ = 2 * (1 / δ) := by ring
  rw [heq]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCap_measure_upper_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) :
    OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.OMeasureTheory.Kakeya.packetCap δ v) ≤
      (n : ℝ≥0∞) * ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * δ) ^ n) *
        volume (ball (0 : Space n) 1) := by
  rw [sphereMeasure_packetCap]
  have h := (measure_mono (packetCap_cone_subset_cover hδ hv)).trans
    (measure_biUnion_finset_le (μ := (volume : Measure (Space n))) _ _)
  simp_rw [(volume : Measure (Space n)).addHaar_ball_of_pos _
    (show 0 < 2 * δ by positivity)] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ≥0∞) by positivity)
  simpa [Space, nsmul_eq_mul, mul_assoc] using hm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCap_real_upper_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) :
    (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.OMeasureTheory.Kakeya.packetCap δ v) ≤
      (n : ℝ) * (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) *
        volume.real (ball (0 : Space n) 1) := by
  have h := packetCap_measure_upper_floor hδ hv
  have hfin : (n : ℝ≥0∞) * ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((2 * δ) ^ n) * volume (ball (0 : Space n) 1) ≠ ⊤ := by
    finiteness
  have ht := ENNReal.toReal_mono hfin h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add,
    ENNReal.toReal_ofReal (show 0 ≤ (2 * δ) ^ n by positivity), Measure.real] using ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCap_real_upper {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.OMeasureTheory.Kakeya.packetCap δ v) ≤
      ((n : ℝ) * 2 ^ (n + 1) * volume.real (ball (0 : Space n) 1)) * δ ^ (n - 1) := by
  have hfloor := capCover_count_upper hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : Space n) 1) := ENNReal.toReal_nonneg
  have hmono : (n : ℝ) * (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) *
      volume.real (ball (0 : Space n) 1) ≤
      (n : ℝ) * (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) := by
    gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (n : ℝ) * (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) =
      ((n : ℝ) * 2 ^ (n + 1) * volume.real (ball (0 : Space n) 1)) * δ ^ (n - 1) := by
    rw [mul_pow, hp, pow_succ]
    field_simp
  exact (packetCap_real_upper_floor hδ hv).trans (hmono.trans_eq heq)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCap_real_comparable {n : ℕ} (hn : 1 ≤ n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (δ : ℝ) (v : Space n), 0 < δ → δ ≤ 1 → ‖v‖ = 1 →
      c * δ ^ (n - 1) ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.OMeasureTheory.Kakeya.packetCap δ v) ∧
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.OMeasureTheory.Kakeya.packetCap δ v) ≤ C * δ ^ (n - 1) := by
  refine ⟨(n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n),
    (n : ℝ) * 2 ^ (n + 1) * volume.real (ball (0 : Space n) 1),
    packetCap_lower_coefficient_pos hn, ?_, ?_⟩
  · have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hv : 0 < volume.real (ball (0 : Space n) 1) :=
      ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one))
        measure_ball_lt_top.ne
    positivity
  · intro δ v hδ hδone hv
    exact ⟨packetCap_real_lower hn hδ hδone hv, packetCap_real_upper hn hδ hδone hv⟩

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0142

noncomputable section WrapFile0191
open OAI.Analysis.Fourier.Wave

open MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def unitBallVolume (n : ℕ) : Measure (Space n) :=
  volume.restrict (closedBall 0 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_unitBallVolume {n : ℕ} {w : Space n → ℝ} (hw : Continuous w) :
    Integrable w (unitBallVolume n) :=
  hw.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ae_unitBall_inner_bound {n : ℕ} (v : Space n) :
    ∀ᵐ ξ ∂unitBallVolume n, |inner ℝ v ξ| ≤ ‖v‖ := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Space n)))
    measurableSet_closedBall] with ξ hξ
  have hnorm : ‖ξ‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hξ
  exact (abs_real_inner_le_norm v ξ).trans (by nlinarith [norm_nonneg v])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurePreserving_unitBall_orthogonal {n : ℕ}
    (e : Space n ≃ₗᵢ[ℝ] Space n) :
    MeasurePreserving e (unitBallVolume n) (unitBallVolume n) := by
  have he : e ⁻¹' closedBall (0 : Space n) 1 = closedBall 0 1 := by
    ext x
    simp only [mem_preimage, mem_closedBall, dist_zero_right, e.norm_map]
  simpa only [unitBallVolume, he] using e.measurePreserving.restrict_preimage
    (s := closedBall 0 1) measurableSet_closedBall

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ballCosineKernel {n : ℕ} (w : Space n → ℝ) (x : Space n) : ℝ :=
  ∫ ξ, w ξ * Real.cos (inner ℝ x ξ) ∂unitBallVolume n

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ballCosineLineDeriv {n : ℕ} (w : Space n → ℝ) (x v : Space n) (t : ℝ) : ℝ :=
  ∫ ξ, -(w ξ * inner ℝ v ξ) * Real.sin (inner ℝ (x + t • v) ξ) ∂unitBallVolume n

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ballCosineLineSecond {n : ℕ} (w : Space n → ℝ) (x v : Space n) (t : ℝ) : ℝ :=
  ∫ ξ, -(w ξ * (inner ℝ v ξ) ^ 2) * Real.cos (inner ℝ (x + t • v) ξ) ∂unitBallVolume n

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballCosineKernel_orthogonal {n : ℕ} {w : Space n → ℝ}
    (hw : ∀ (e : Space n ≃ₗᵢ[ℝ] Space n) ξ, w (e ξ) = w ξ)
    (e : Space n ≃ₗᵢ[ℝ] Space n) (x : Space n) :
    ballCosineKernel w (e x) = ballCosineKernel w x := by
  have H := (measurePreserving_unitBall_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ξ => w ξ * Real.cos (inner ℝ (e x) ξ))
  simpa only [ballCosineKernel, e.inner_map_map, hw] using H.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballCosineKernel_radial {n : ℕ} {w : Space n → ℝ}
    (hw : ∀ (e : Space n ≃ₗᵢ[ℝ] Space n) ξ, w (e ξ) = w ξ)
    {v : Space n} (hv : ‖v‖ = 1) (x : Space n) :
    ballCosineKernel w x = ballCosineKernel w (‖x‖ • v) := by
  have hn : ‖x‖ = ‖‖x‖ • v‖ := by simp only [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg x), hv, mul_one]
  let e : Space n ≃ₗᵢ[ℝ] Space n := (ℝ ∙ (x - ‖x‖ • v))ᗮ.reflection
  have he : e x = ‖x‖ • v := Submodule.reflection_sub hn
  rw [← he]
  exact (ballCosineKernel_orthogonal hw e x).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_ballCosineLine {n : ℕ} {w : Space n → ℝ}
    (hw : Continuous w) (x v : Space n) (t : ℝ) :
    HasDerivAt (fun s => ballCosineKernel w (x + s • v))
      (ballCosineLineDeriv w x v t) t := by
  have H := hasDerivAt_cosineIntegral (integrable_unitBallVolume hw)
    (a := fun ξ => inner ℝ x ξ) (b := fun ξ => inner ℝ v ξ)
    (by fun_prop) (by fun_prop) (ae_unitBall_inner_bound v) t
  simpa only [ballCosineKernel, ballCosineLineDeriv, inner_add_left, neg_mul,
    real_inner_smul_left] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_ballCosineLineDeriv {n : ℕ} {w : Space n → ℝ}
    (hw : Continuous w) (x v : Space n) (t : ℝ) :
    HasDerivAt (ballCosineLineDeriv w x v) (ballCosineLineSecond w x v t) t := by
  have hi : Integrable (fun ξ => -(w ξ * inner ℝ v ξ)) (unitBallVolume n) :=
    integrable_unitBallVolume (by fun_prop)
  have H := hasDerivAt_sineIntegral hi
    (a := fun ξ => inner ℝ x ξ) (b := fun ξ => inner ℝ v ξ)
    (by fun_prop) (by fun_prop) (ae_unitBall_inner_bound v) t
  convert H using 1
  · funext s
    simp only [ballCosineLineDeriv, inner_add_left, real_inner_smul_left]
  · apply integral_congr_ae
    filter_upwards [] with ξ
    simp only [inner_add_left, real_inner_smul_left]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballCosine_transverse_deriv {n : ℕ} {w : Space n → ℝ}
    (hw : Continuous w) (hrot : ∀ (e : Space n ≃ₗᵢ[ℝ] Space n) ξ, w (e ξ) = w ξ)
    {v z : Space n} (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) (hvz : inner ℝ v z = 0)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ballCosineLineDeriv w (r • v) z t =
      ballCosineLineDeriv w 0 v (radialTransverseCurve r t) * (t / radialTransverseCurve r t) := by
  have ha : HasDerivAt (fun s => ballCosineKernel w (s • v))
      (ballCosineLineDeriv w 0 v (radialTransverseCurve r t)) (radialTransverseCurve r t) := by
    simpa only [zero_add] using hasDerivAt_ballCosineLine hw 0 v (radialTransverseCurve r t)
  have H := ha.comp t (hasDerivAt_radialTransverseCurve hr t)
  apply (hasDerivAt_ballCosineLine hw (r • v) z t).unique
  convert H using 1
  funext s
  rw [ballCosineKernel_radial hrot hv, norm_orthogonal_line hv hz hvz]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballCosine_transverse_second {n : ℕ} {w : Space n → ℝ}
    (hw : Continuous w) (hrot : ∀ (e : Space n ≃ₗᵢ[ℝ] Space n) ξ, w (e ξ) = w ξ)
    {v z : Space n} (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) (hvz : inner ℝ v z = 0)
    {r : ℝ} (hr : 0 < r) :
    ballCosineLineSecond w (r • v) z 0 = ballCosineLineDeriv w 0 v r / r := by
  have H := hasDerivAt_radialTransverseSecond hr (hasDerivAt_ballCosineLineDeriv hw 0 v r)
  apply (hasDerivAt_ballCosineLineDeriv hw (r • v) z 0).unique
  have he : ballCosineLineDeriv w (r • v) z =
      (fun t => ballCosineLineDeriv w 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t)) := by
    funext t
    exact ballCosine_transverse_deriv hw hrot hv hz hvz hr t
  rw [he]
  exact H

end OAI.Analysis.Fourier.Radial
end
end WrapFile0191

noncomputable section WrapFile0153
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restriction_implies_packet_square_estimate
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {r q : ℝ} (hr : 1 < r) (hq : 2 ≤ q)
    (hcrit : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < q)
    (hdiag : ((n : ℝ) + 1) / ((n : ℝ) - 1) *
      OAI.Analysis.Fourier.Restriction.conjugateExponent (ENNReal.ofReal r) < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ (v x : Fin m → Space n) (c : Fin m → ℂ),
      (∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) →
      Integrable (fun y ↦ (∑ i, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension
        (fun ω ↦ c i * capPacket δ (v i) (x i) ω) y‖ ^ 2) ^ (q / 2)) volume ∧
      (∫ y, (∑ i, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension
        (fun ω ↦ c i * capPacket δ (v i) (x i) ω) y‖ ^ 2) ^ (q / 2)) ≤
        C ^ q * (∑ i, ‖c i‖ ^ r * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) ^ (q / r) := by
  obtain ⟨C, hC, hbound⟩ := hR n hn (ENNReal.ofReal r) (ENNReal.one_lt_ofReal.mpr hr)
    q hcrit hdiag
  refine ⟨C, hC, ?_⟩
  intro m δ hδ v x c hsep
  let g : Fin m → Space n → ℂ := fun i ω ↦ c i * capPacket δ (v i) (x i) ω
  let z : Fin m → Space n → ℂ := fun i y ↦ OAI.Analysis.Fourier.Restriction.sphericalExtension (g i) y
  let f : (Fin m → Bool) → Space n → ℂ := fun ε ω ↦ signedSum (fun i ↦ g i ω) ε
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hg (i : Fin m) : Integrable (g i) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    (integrable_capPacket δ (v i) (x i)).const_mul (c i)
  have hf (ε : Fin m → Bool) : MemLp (f ε) (ENNReal.ofReal r) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    memLp_signedPackets hδ v x c ε hsep hr0
  have hE (ε : Fin m → Bool) : OAI.Analysis.Fourier.Restriction.sphericalExtension (f ε) =
      fun y ↦ signedSum (fun i ↦ z i y) ε := by
    funext y
    exact sphericalExtension_signedSum g hg ε y
  have hi (ε : Fin m → Bool) :
      Integrable (fun y ↦ ‖signedSum (fun i ↦ z i y) ε‖ ^ q) volume := by
    have h := (hbound (f ε) (hf ε)).1.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hq0.le, hE ε] using h
  have hpow (ε : Fin m → Bool) :
      (∫ y, ‖signedSum (fun i ↦ z i y) ε‖ ^ q) ≤
        C ^ q * (∑ i, ‖c i‖ ^ r * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) ^ (q / r) := by
    have h := OAI.Analysis.Fourier.Restriction.integral_norm_rpow_le_of_eLpNorm_le hr0 hq0 hC.le (hf ε)
      (hbound (f ε) (hf ε)).1 (hbound (f ε) (hf ε)).2
    rw [hE ε] at h
    change (∫ y, ‖signedSum (fun i ↦ z i y) ε‖ ^ q) ≤
      C ^ q * (∫ ω, ‖signedSum (fun i ↦ c i * capPacket δ (v i) (x i) ω) ε‖ ^ r
        ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ^ (q / r) at h
    rw [integral_norm_signedPackets_rpow hδ v x c ε hsep hr0] at h
    exact h
  have hJ := integral_sign_randomization_lower z hq
    (fun i ↦ (OAI.Analysis.Fourier.Restriction.continuous_sphericalExtension (hg i)).aestronglyMeasurable) hi
  refine ⟨hJ.1, hJ.2.trans ?_⟩
  calc
    (∑ ε : Fin m → Bool, ∫ y, ‖signedSum (fun i ↦ z i y) ε‖ ^ q) / (2 : ℝ) ^ m ≤
      (∑ _ε : Fin m → Bool,
        C ^ q * (∑ i, ‖c i‖ ^ r * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) ^ (q / r)) /
          (2 : ℝ) ^ m :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun ε _ ↦ hpow ε) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0153

noncomputable section WrapFile0143
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem preimage_add_tube_center {n : ℕ} (δ : ℝ) (v x : Space n) :
    (fun y ↦ x + y) ⁻¹' OAI.OMeasureTheory.Kakeya.tube δ v x = OAI.OMeasureTheory.Kakeya.tube δ v 0 := by
  ext y
  simp only [mem_preimage, mem_tube_iff, zero_add, dist_add_left]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_tube_center_eq {n : ℕ} (δ : ℝ) (v x : Space n) :
    volume (OAI.OMeasureTheory.Kakeya.tube δ v x) = volume (OAI.OMeasureTheory.Kakeya.tube δ v 0) := by
  have h := measure_preimage_add (volume : Measure (Space n)) x (OAI.OMeasureTheory.Kakeya.tube δ v x)
  rw [preimage_add_tube_center] at h
  exact h.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_real_tube_center_eq {n : ℕ} (δ : ℝ) (v x : Space n) :
    volume.real (OAI.OMeasureTheory.Kakeya.tube δ v x) = volume.real (OAI.OMeasureTheory.Kakeya.tube δ v 0) := by
  exact congrArg ENNReal.toReal (volume_tube_center_eq δ v x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCap_cone_volume_le_tube {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (v x : Space n) :
    volume (Ioo (0 : ℝ) 1 • packetCap δ v) ≤ volume (OAI.OMeasureTheory.Kakeya.tube δ v x) := by
  have hsub : Ioo (0 : ℝ) 1 • packetCap δ v ⊆
      (fun y ↦ (x - (1 / 2 : ℝ) • v) + y) ⁻¹' OAI.OMeasureTheory.Kakeya.tube δ v x := by
    rintro y ⟨r, hr, ω, hω, rfl⟩
    apply mem_tube_iff.mpr
    refine ⟨r - 1 / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
    rw [dist_eq_norm]
    have hid : x - (1 / 2 : ℝ) • v + r • ω - (x + (r - 1 / 2) • v) =
        r • (ω - v) := by
      rw [smul_sub, sub_smul]
      abel
    rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    have hle : r * ‖ω - v‖ ≤ δ / 32 := by
      calc r * ‖ω - v‖ ≤ 1 * (δ / 32) :=
             mul_le_mul hr.2.le hω.2 (norm_nonneg _) (by norm_num)
           _ = δ / 32 := one_mul _
    linarith
  have h := measure_mono (μ := (volume : Measure (Space n))) hsub
  rwa [measure_preimage_add] at h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_tube_real_lower {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) (x : Space n) :
    (volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) ≤
      volume.real (OAI.OMeasureTheory.Kakeya.tube δ v x) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm := ENNReal.toReal_mono (volume_tube_lt_top δ v x).ne
    (packetCap_cone_volume_le_tube hδ v x)
  change volume.real (Ioo (0 : ℝ) 1 • packetCap δ v) ≤ volume.real (OAI.OMeasureTheory.Kakeya.tube δ v x) at hm
  have heq : (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ v) =
      (n : ℝ) * volume.real (Ioo (0 : ℝ) 1 • packetCap δ v) := by
    simp only [Measure.real, OAI.Analysis.Fourier.Restriction.sphereMeasure_packetCap, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hl := OAI.Analysis.Fourier.Restriction.packetCap_real_lower hn hδ hδone hv
  rw [heq] at hl
  apply (mul_le_mul_iff_right₀ hn').mp
  calc
    (n : ℝ) * (volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n) * δ ^ (n - 1)) =
        ((n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) := by ring
    _ ≤ (n : ℝ) * volume.real (Ioo (0 : ℝ) 1 • packetCap δ v) := hl
    _ ≤ (n : ℝ) * volume.real (OAI.OMeasureTheory.Kakeya.tube δ v x) := mul_le_mul_of_nonneg_left hm hn'.le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_volume_tube_real_lower {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (δ : ℝ) (v x : Space n), 0 < δ → δ ≤ 1 → ‖v‖ = 1 →
      c * δ ^ (n - 1) ≤ volume.real (OAI.OMeasureTheory.Kakeya.tube δ v x) := by
  refine ⟨volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n), ?_, ?_⟩
  · have hv : 0 < volume.real (ball (0 : Space n) 1) :=
      ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one))
        measure_ball_lt_top.ne
    positivity
  · intro δ v x hδ hδone hv
    exact volume_tube_real_lower hn hδ hδone hv x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tube_subset_ball_cover {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : Space n) :
    OAI.OMeasureTheory.Kakeya.tube δ v x ⊆ ⋃ j ∈ Finset.range (⌊1 / δ⌋₊ + 1),
      ball (x + ((j : ℝ) * δ - 1 / 2) • v) (2 * δ) := by
  intro y hy
  obtain ⟨t, ht, hyt⟩ := mem_tube_iff.mp hy
  let r : ℝ := t + 1 / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [ht.1]
  have hr1 : r ≤ 1 := by dsimp [r]; linarith [ht.2]
  let j : ℕ := ⌊r / δ⌋₊
  have hj : j < ⌊1 / δ⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hr1 hδ.le))
  have hjlo : (j : ℝ) * δ ≤ r :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hr0 hδ.le))
  have hjhi : r < (j : ℝ) * δ + δ := by
    have h := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (r / δ))
    dsimp [j]
    linarith
  have hdist : dist (x + t • v) (x + ((j : ℝ) * δ - 1 / 2) • v) < δ := by
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
    have hlo : 0 ≤ t - ((j : ℝ) * δ - 1 / 2) := by dsimp [r] at hjlo; linarith
    rw [abs_of_nonneg hlo]
    dsimp [r] at hjhi
    linarith
  exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj,
    Metric.mem_ball.mpr ((dist_triangle y (x + t • v) _).trans_lt (by linarith))⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_tube_upper_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : Space n) :
    volume (OAI.OMeasureTheory.Kakeya.tube δ v x) ≤ ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((2 * δ) ^ n) * volume (ball (0 : Space n) 1) := by
  have h := (measure_mono (tube_subset_ball_cover hδ hv x)).trans
    (measure_biUnion_finset_le (μ := (volume : Measure (Space n))) _ _)
  simp_rw [(volume : Measure (Space n)).addHaar_ball_of_pos _
    (show 0 < 2 * δ by positivity)] at h
  simpa [Space, nsmul_eq_mul, mul_assoc] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_tube_real_upper_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : Space n) :
    volume.real (OAI.OMeasureTheory.Kakeya.tube δ v x) ≤ (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) *
      volume.real (ball (0 : Space n) 1) := by
  have hfin : ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * δ) ^ n) *
      volume (ball (0 : Space n) 1) ≠ ⊤ := by finiteness
  have h := ENNReal.toReal_mono hfin (volume_tube_upper_floor hδ hv x)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add,
    ENNReal.toReal_ofReal (show 0 ≤ (2 * δ) ^ n by positivity), Measure.real] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_tube_real_upper {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) (x : Space n) :
    volume.real (OAI.OMeasureTheory.Kakeya.tube δ v x) ≤
      (2 ^ (n + 1) * volume.real (ball (0 : Space n) 1)) * δ ^ (n - 1) := by
  have hfloor := OAI.Analysis.Fourier.Restriction.capCover_count_upper hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : Space n) 1) := ENNReal.toReal_nonneg
  have hmono : (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) ≤
      (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) := by gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) =
      (2 ^ (n + 1) * volume.real (ball (0 : Space n) 1)) * δ ^ (n - 1) := by
    rw [mul_pow, hp, pow_succ]
    field_simp
  exact (volume_tube_real_upper_floor hδ hv x).trans (hmono.trans_eq heq)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_volume_tube_real_upper {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (v x : Space n), 0 < δ → δ ≤ 1 → ‖v‖ = 1 →
      volume.real (OAI.OMeasureTheory.Kakeya.tube δ v x) ≤ C * δ ^ (n - 1) := by
  refine ⟨2 ^ (n + 1) * volume.real (ball (0 : Space n) 1), ?_, ?_⟩
  · have hv : 0 < volume.real (ball (0 : Space n) 1) :=
      ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one)) measure_ball_lt_top.ne
    positivity
  · intro δ v x hδ hδone hv
    exact volume_tube_real_upper hn hδ hδone hv x

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0143

noncomputable section WrapFile0164
open OAI.Analysis.Fourier.Wave

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_sphere_sine_eq_zero {n : ℕ} (x : Space n) :
    (∫ ω, Real.sin (inner ℝ x ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0 := by
  let e : Space n ≃ₗᵢ[ℝ] Space n := LinearIsometryEquiv.neg ℝ
  have H := (measurePreserving_sphere_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ω => Real.sin (inner ℝ x ω))
  have He (ω : Space n) : e ω = -ω := rfl
  simp only [He, inner_neg_right, Real.sin_neg, integral_neg] at H
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_one_eq_cosine {n : ℕ} (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun _ : Space n => (1 : ℂ)) x =
      (sphereCosineKernel x : ℂ) := by
  have hi : Integrable (fun ω : Space n => Complex.exp (Complex.I *
      (inner ℝ x ω : ℂ))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (1 : ℝ)).mono'
      (by fun_prop)
    filter_upwards [] with ω
    simp [Complex.norm_exp]
  simp only [OAI.Analysis.Fourier.Restriction.sphericalExtension, mul_one]
  apply Complex.ext
  · change RCLike.re (∫ ω : Space n, Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ)) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = sphereCosineKernel x
    rw [← integral_re hi]
    change (∫ ω : Space n, (Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ))).re ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = sphereCosineKernel x
    simp only [Complex.exp_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, Real.exp_zero,
      Complex.mul_im, zero_add, sphereCosineKernel]
  · change RCLike.im (∫ ω : Space n, Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ)) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0
    rw [← integral_im hi]
    change (∫ ω : Space n, (Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ))).im ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0
    simpa [Complex.exp_im] using integral_sphere_sine_eq_zero x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_sphereCosineKernel_le_mass {n : ℕ} (x : Space n) :
    |sphereCosineKernel x| ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ := by
  have H := OAI.Analysis.Fourier.Restriction.norm_sphericalExtension_le (fun _ : Space n => (1 : ℂ)) x
  rw [sphericalExtension_one_eq_cosine] at H
  simpa only [Complex.norm_real, Real.norm_eq_abs, norm_one, integral_const,
    smul_eq_mul, mul_one] using H

end OAI.Analysis.Fourier.Radial
end
end WrapFile0164
