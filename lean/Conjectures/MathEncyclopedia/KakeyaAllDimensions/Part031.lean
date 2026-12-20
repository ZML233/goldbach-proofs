import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part020
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part021
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part022
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part023
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part024
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part025

noncomputable section WrapFile1570
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric InnerProductSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_flat_boundary_holder_constant
    {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup Y] {ν : E} (hν : ‖ν‖ = 1)
    {a b c κ A B C V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V) :
    ∃ γ D : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < D ∧ ∀ f : E → Y,
      (∀ x ∈ closedHalfBall ν, ‖f x‖ ≤ V) →
      (∀ z, ‖z‖ ≤ 1 / 8 → inner ℝ ν z = 0 → ∀ h : ℝ,
        0 < h → h ≤ 1 / 8 → ‖f (z + h • ν) - f z‖ ≤ A * h ^ a) →
      (∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 →
        inner ℝ ν z = 0 → inner ℝ ν z' = 0 →
        ‖f z - f z'‖ ≤ C * ‖z - z'‖ ^ c) →
      (∀ x, ‖x‖ ≤ 1 / 4 → 0 < inner ℝ ν x →
        ∀ y ∈ closedBall x (κ * inner ℝ ν x / 2),
        ‖f y - f x‖ ≤ B * (‖y - x‖ / inner ℝ ν x) ^ b) →
      ∀ x y, ‖x‖ ≤ 1 / 8 → ‖y‖ ≤ 1 / 8 → 0 ≤ inner ℝ ν x →
        0 ≤ inner ℝ ν y → ‖f x - f y‖ ≤ D * ‖x - y‖ ^ γ := by
  let K := {x : E | ‖x‖ ≤ 1 / 8 ∧ 0 ≤ inner ℝ ν x}
  let height := fun x : E => inner ℝ ν x
  let proj := fun x : E => x - height x • ν
  have hheight (x : E) : |height x| ≤ ‖x‖ := by
    simpa [height, hν] using abs_real_inner_le_norm ν x
  have hproj (x : E) : ‖proj x‖ ≤ ‖x‖ := norm_tangential_part_le ν x hν
  have hproj0 (x : E) : inner ℝ ν (proj x) = 0 := by
    simp [proj, height, inner_sub_right, real_inner_smul_right, hν]
  have hhlip (x y : E) : height y ≤ height x + dist x y := by
    have ht := abs_real_inner_le_norm ν (y - x)
    rw [hν, one_mul, inner_sub_right] at ht
    rw [dist_eq_norm, norm_sub_rev x y]
    dsimp [height]
    linarith [(abs_le.mp ht).2]
  have hplip (x y : E) : ‖proj x - proj y‖ ≤ ‖x - y‖ := by
    have he : proj x - proj y = (x - y) - (inner ℝ ν (x - y)) • ν := by
      simp only [proj, height, inner_sub_right, sub_smul]
      abel
    rw [he]
    exact norm_tangential_part_le ν (x - y) hν
  obtain ⟨γ, D, hγ, hγ1, hD, hglue⟩ :=
    exists_holder_constant_of_boundary_projection (Y := Y) (K := K)
      (height := height) (proj := proj) ha hb hb1 hc hκ hA hB hC hV
      (fun x hx => ⟨hx.2, (le_abs_self _).trans ((hheight x).trans (by linarith [hx.1]))⟩)
      (fun x _ y _ => hhlip x y)
      (fun x hx y hy => by
        rw [dist_eq_norm]
        exact (norm_sub_le x y).trans (by linarith [hx.1, hy.1]))
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro f hbound happ htrace hint
  have hresult := hglue f
    (fun x hx => hbound x ⟨by linarith [hx.1], hx.2⟩)
    (fun x hx => ?_)
    (fun x hx y hy => ?_)
    (fun x hx y hy hh hxy => ?_)
  · intro x y hx hy hxν hyν
    simpa only [dist_eq_norm] using hresult x ⟨hx, hxν⟩ y ⟨hy, hyν⟩
  · by_cases hh : height x = 0
    · have he : proj x = x := by simp [proj, hh]
      rw [he, sub_self, norm_zero]
      positivity
    · have hhpos : 0 < height x := lt_of_le_of_ne hx.2 (Ne.symm hh)
      have hh8 : height x ≤ 1 / 8 := (le_abs_self _).trans ((hheight x).trans hx.1)
      have he : proj x + height x • ν = x := sub_add_cancel _ _
      have ht := happ (proj x) ((hproj x).trans hx.1) (hproj0 x) (height x) hhpos hh8
      rwa [he] at ht
  · have ht := htrace (proj x) (proj y) ((hproj x).trans hx.1)
      ((hproj y).trans hy.1) (hproj0 x) (hproj0 y)
    exact ht.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) ((hplip x y).trans_eq (dist_eq_norm x y).symm) hc.le) hC)
  · rw [norm_sub_rev (f x) (f y)]
    have hyball : y ∈ closedBall x (κ * inner ℝ ν x / 2) := by
      rw [mem_closedBall, dist_comm y x]
      exact hxy
    have ht := hint x (by linarith [hx.1]) hh y hyball
    simpa only [norm_sub_rev y x, dist_eq_norm] using ht

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1570

noncomputable section WrapFile0096
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_ofReal_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x) (p : ℝ≥0∞) :
    eLpNorm (fun x => ENNReal.ofReal (f x)) p μ = eLpNorm f p μ := by
  apply eLpNorm_congr_enorm_ae hf.ennreal_ofReal.aestronglyMeasurable hf.aestronglyMeasurable
  filter_upwards [] with x
  rw [enorm_eq_self, Real.enorm_eq_ofReal (hfn x)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_square_maximal_le {n : ℕ} {W : Space n → ℝ}
    (hW : Measurable W) (hWn : ∀ x, 0 ≤ W x) {p : ℝ} (hp : 2 < p) :
    eLpNorm (fun x => ballMaximal volume (fun y => ENNReal.ofReal ((W y) ^ 2)) x ^ (1 / 2 : ℝ))
      (ENNReal.ofReal p) volume ≤
      (((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) ^ (1 / p)) *
        eLpNorm W (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have h := eLpNorm_maximal_squares_envelope_le ({()} : Finset Unit) (fun _ => W)
    (fun _ _ => hW) (fun _ _ => hWn) hp
  have he1 : p / 2 * (1 / p) = (1 / 2 : ℝ) := by field_simp
  have he2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  simp only [Finset.sum_singleton, ← ENNReal.rpow_mul, he1, he2, ENNReal.rpow_one] at h
  rwa [eLpNorm_ofReal_eq volume hW hWn] at h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ofReal_vectorNorm {I H : Type*} [Fintype I] [NormedAddCommGroup H]
    (v : I → H) : ENNReal.ofReal (vectorNorm v) =
      (∑ i, ‖v i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [← enorm_vectorNorm_sq, ← ENNReal.rpow_mul]
  norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bounded_vectorNorm {X I H : Type*} [Fintype I] [NormedAddCommGroup H]
    (f : I → X → H) (hf : ∀ i, BddAbove (Set.range fun x => ‖f i x‖)) :
    BddAbove (Set.range fun x => vectorNorm (fun i => f i x)) := by
  choose b hb using hf
  refine ⟨∑ i, b i, ?_⟩
  rintro _ ⟨x, rfl⟩
  apply (vectorNorm_le_sum_norm (fun i => f i x)).trans
  exact Finset.sum_le_sum (fun i _ => hb i ⟨x, rfl⟩)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballMaximal_ofReal_ne_top_of_bounded {n : ℕ} {f : Space n → ℝ}
    (hf : BddAbove (Set.range f)) (z : Space n) :
    ballMaximal volume (fun x => ENNReal.ofReal (f x)) z ≠ ∞ := by
  obtain ⟨b, hb⟩ := hf
  exact ballMaximal_ne_top_of_bounded ENNReal.ofReal_ne_top
    (fun x => ENNReal.ofReal_le_ofReal (hb ⟨x, rfl⟩)) z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ballMaximal_enorm_sq_ne_top {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    {f : Space n → H} (hf : BddAbove (Set.range fun x => ‖f x‖)) (z : Space n) :
    ballMaximal volume (fun x => ‖f x‖ₑ ^ (2 : ℝ)) z ≠ ∞ := by
  obtain ⟨b, hb⟩ := hf
  apply ballMaximal_ne_top_of_bounded (C := ENNReal.ofReal (max b 0) ^ (2 : ℝ))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) _ z
  intro x
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((hb ⟨x, rfl⟩).trans (le_max_left _ _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_ennreal_const_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ≥0∞} (hf : Measurable f) (C : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x => C * f x) (ENNReal.ofReal p) μ = C * eLpNorm f (ENNReal.ofReal p) μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
      (hf.const_mul C).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hp.le, enorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul _ (hf.pow_const p), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_ennreal_four_add_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a b c d : X → ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => a x + b x + c x + d x) p μ ≤
      eLpNorm a p μ + eLpNorm b p μ + eLpNorm c p μ + eLpNorm d p μ := by
  have h₁ := eLpNorm_add_le (f := a) (g := b) (μ := μ) hp
  have h₂ := eLpNorm_add_le (f := fun x => a x + b x) (g := c) (μ := μ) hp
  have h₃ := eLpNorm_add_le (f := fun x => a x + b x + c x) (g := d) (μ := μ) hp
  exact h₃.trans (add_le_add (h₂.trans (add_le_add h₁ le_rfl)) le_rfl)

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0096

noncomputable section WrapFile0054
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def scaledWeightedTimeFunction {n : ℕ} (M R : ℝ) (F : Space n × ℝ → ℂ)
    (z : Space n × ℝ) : ℂ := (1 + |z.2 / R|) ^ (-M) • F z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_scaledWeightedTimeFunction {n : ℕ} (M R : ℝ) {F : Space n × ℝ → ℂ}
    (hF : Continuous F) : Continuous (scaledWeightedTimeFunction M R F) := by
  change Continuous ((fun z : Space n × ℝ ↦ (1 + |z.2 / R|) ^ (-M)) • F)
  apply Continuous.smul _ hF
  apply Continuous.rpow_const (by fun_prop)
  intro z
  exact Or.inl (by positivity)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_weighted_time_scale (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h R : ℝ, 0 < h → h ≤ R →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      MemLp (scaledWeightedTimeFunction M R (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (volume.prod volume) ∧
      eLpNorm (scaledWeightedTimeFunction M R (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal (C * R ^ (1 / p) * (h / R) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := localSmoothing_weighted_all_time hls hn hχ hc hzero hp hε hM
  refine ⟨C, hC, ?_⟩
  intro h R hh hhr f hcut
  have hR : 0 < R := lt_of_lt_of_le hh hhr
  let g := schwartzDilate R hR.ne' f
  have hcutg : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ ≠ 0 → χ ((h / R) • ξ) = 1 := by
    intro ξ hξ
    have hnz : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (R⁻¹ • ξ) ≠ 0 := by
      intro hz
      apply hξ
      change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (R • x)) ξ = 0
      rw [angularFourier_dilate f hR, hz, smul_zero]
    simpa only [smul_smul, div_eq_mul_inv] using hcut (R⁻¹ • ξ) hnz
  have hg := (hb (h / R) (div_pos hh hR) ((div_le_one hR).mpr hhr) g hcutg).2
  let F : Space n × ℝ → ℂ := scaledWeightedTimeFunction M R
    (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
  have hF : Continuous F := continuous_scaledWeightedTimeFunction M R (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f)
  have heq : weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 g z.1) =
      (fun z : Space n × ℝ ↦ F (R • z.1, R * z.2)) := by
    funext z
    change (1 + |z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (fun x ↦ f (R • x)) z.1 = _
    rw [halfWaveIntegral_dilate f hR]
    simp [F, scaledWeightedTimeFunction, mul_div_cancel_left₀ _ hR.ne']
  rw [heq, eLpNorm_spacetime_dilate_univ F hF.measurable _ hR,
    eLpNorm_schwartzDilate f _ hR] at hg
  simp only [ENNReal.toReal_ofReal (show 0 ≤ p by linarith)] at hg
  let D : ℝ≥0∞ := ENNReal.ofReal ((R ^ (n + 1))⁻¹) ^ (1 / p)
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hDt : D ≠ ⊤ := by dsimp [D]; finiteness
  have H : eLpNorm F (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal (C * R ^ (1 / p) * (h / R) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
    apply (ENNReal.mul_le_mul_iff_right hD hDt).mp
    calc
      _ ≤ ENNReal.ofReal (C * (h / R) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
          (ENNReal.ofReal ((R ^ n)⁻¹) ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume) := hg
      _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg hR.le _)),
          ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hC.le]
        rw [← spacetime_dilation_factor hR (1 / p)]
        dsimp [D]
        ac_rfl
  refine ⟨?_, H⟩
  exact H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0054

noncomputable section WrapFile0055
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_shell_time (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ ξ = 1) →
      MemLp (fun z : Space n × ℝ ↦ (1 + |δ * z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (volume.prod volume) ∧
      eLpNorm (fun z : Space n × ℝ ↦ (1 + |δ * z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal (C * δ ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) - 1 / p)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := localSmoothing_weighted_time_scale hls hn hχ hc hzero hp hε hM
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδone f hcut
  have hR : (1 : ℝ) ≤ δ⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hδ).mpr (by simpa using hδone)
  have H := hb 1 δ⁻¹ zero_lt_one hR f (by simpa only [one_smul] using hcut)
  have heq : scaledWeightedTimeFunction M δ⁻¹ (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) =
      (fun z : Space n × ℝ ↦ (1 + |δ * z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) := by
    funext z
    simp [scaledWeightedTimeFunction, div_inv_eq_mul, mul_comm]
  have hpow : C * (δ⁻¹) ^ (1 / p) * (1 / δ⁻¹) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) =
      C * δ ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) - 1 / p) := by
    rw [one_div (δ⁻¹), inv_inv, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
    rw [mul_assoc, ← Real.rpow_add hδ]
    congr 2
    ring
  simpa only [heq, hpow] using H

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0055

noncomputable section WrapFile0053
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_of_weighted_time_square_domination {n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {κ : ℝ → ℝ≥0∞} (hκ : Measurable κ) (hκone : ∀ t, κ t ≤ 1)
    {F : Space n × ℝ → ℂ} (hF : Measurable F) {T : Space n → ℝ}
    (hT : AEStronglyMeasurable T volume) {A : ℝ≥0∞}
    (hdom : ∀ x, ‖T x‖ₑ ^ (2 : ℝ) ≤ A ^ (2 : ℝ) * ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ (2 : ℝ)) :
    eLpNorm T (ENNReal.ofReal p) volume ≤
      A * (∫⁻ t : ℝ, κ t) ^ (1 / 2 - 1 / p) *
        eLpNorm F (ENNReal.ofReal p) (volume.prod volume) := by
  have hp0 : 0 < p := by linarith
  have hhalf : 0 ≤ p / 2 := by positivity
  have hp2 : (2 : ℝ) * (p / 2) = p := by ring
  have hpoint (x : Space n) : ‖T x‖ₑ ^ p ≤
      (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
        ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := by
    calc
      _ = (‖T x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by rw [← ENNReal.rpow_mul, hp2]
      _ ≤ (A ^ (2 : ℝ) * ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ (2 : ℝ)) ^ (p / 2) :=
        ENNReal.rpow_le_rpow (hdom x) hhalf
      _ = A ^ p * (∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf, ← ENNReal.rpow_mul, hp2]
      _ ≤ A ^ p * ((∫⁻ t : ℝ, κ t) ^ (p / 2 - 1) *
          ∫⁻ t : ℝ, κ t * (‖F (x, t)‖ₑ ^ (2 : ℝ)) ^ (p / 2)) := by
        apply mul_le_mul' le_rfl
        exact OAI.Analysis.Fourier.WavePackets.lintegral_weighted_rpow_le hκ
          ((hF.comp (measurable_const.prodMk measurable_id)).enorm.pow_const 2) (by linarith)
      _ = _ := by simp only [← ENNReal.rpow_mul, hp2, mul_assoc]
  have hi : (∫⁻ x : Space n, ‖T x‖ₑ ^ p) ≤
      (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
        ∫⁻ z : Space n × ℝ, ‖F z‖ₑ ^ p ∂volume.prod volume := by
    calc
      _ ≤ ∫⁻ x : Space n, (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
          ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := lintegral_mono hpoint
      _ = (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
          ∫⁻ x : Space n, ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := by
        apply lintegral_const_mul''
        exact ((hκ.comp measurable_snd).mul (hF.enorm.pow_const p)).lintegral_prod_right.aemeasurable
      _ ≤ (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
          ∫⁻ x : Space n, ∫⁻ t : ℝ, ‖F (x, t)‖ₑ ^ p := by
        apply mul_le_mul' le_rfl
        apply lintegral_mono
        intro x
        apply lintegral_mono
        intro t
        simpa only [one_mul] using mul_le_mul' (hκone t) (le_refl (‖F (x, t)‖ₑ ^ p))
      _ = _ := by rw [lintegral_prod _ (hF.enorm.pow_const p).aemeasurable]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hT,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  calc
    _ ≤ ((A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
        ∫⁻ z : Space n × ℝ, ‖F z‖ₑ ^ p ∂volume.prod volume) ^ (1 / p) :=
      ENNReal.rpow_le_rpow hi (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul]
      congr 2
      field_simp

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0053

noncomputable section WrapFile0056
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory FourierTransform
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def thinShellSquareNorm {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℝ :=
  (eLpNorm (thinShellCycles φ δ f x) 2 volume).toReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_thinShellSquareNorm {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    ‖thinShellSquareNorm φ δ f x‖ₑ = eLpNorm (thinShellCycles φ δ f x) 2 volume := by
  rw [thinShellSquareNorm, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (memLp_thinShellCycles φ hδ f x).eLpNorm_ne_top]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_two_rpow {g : ℝ → ℂ} (hg : Measurable g) :
    eLpNorm g 2 volume ^ (2 : ℝ) = ∫⁻ t : ℝ, ‖g t‖ₑ ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  change ((∫⁻ t : ℝ, ‖g t‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = _
  rw [← ENNReal.rpow_mul]
  norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_slice_eLpNorm_two {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Measurable F) :
    Measurable (fun x => eLpNorm (fun t => F (x, t)) 2 volume) := by
  have he : (fun x => eLpNorm (fun t => F (x, t)) 2 volume) =
      fun x => (∫⁻ t : ℝ, ‖F (x, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    funext x
    have hs : Measurable (fun t : ℝ => F (x, t)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hs.aestronglyMeasurable]
    norm_num
  rw [he]
  exact (hF.enorm.pow_const (2 : ℝ)).lintegral_prod_right.pow_const _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_thinShellSquareNorm {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) :
    Measurable (thinShellSquareNorm φ δ f) := by
  have hF : Measurable (fun z : Space n × ℝ =>
      (𝓕 φ : SchwartzMap ℝ ℂ) (δ * z.2) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) :=
    ((𝓕 φ : SchwartzMap ℝ ℂ).continuous.measurable.comp
      (measurable_const.mul measurable_snd)).mul (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable
  have he : thinShellSquareNorm φ δ f = fun x => (ENNReal.ofReal δ *
      eLpNorm (fun t : ℝ => (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) 2 volume).toReal := by
    funext x
    rw [thinShellSquareNorm, thinShellCycles_radius_L2_identity φ hδ f x]
  rw [he]
  exact ((measurable_slice_eLpNorm_two hF).const_mul _).ennreal_toReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_timeDensity_dilate {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ t : ℝ, OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t)) =
      ENNReal.ofReal δ⁻¹ * ∫⁻ t : ℝ, OAI.Analysis.Fourier.BochnerRiesz.timeDensity t := by
  have hm : Measure.map (fun t : ℝ => δ * t) volume = ENNReal.ofReal δ⁻¹ • volume := by
    simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hδ)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hδ.ne'
  have hd : Measurable (fun t : ℝ => δ * t) := measurable_const.mul measurable_id
  have hh := lintegral_map' (μ := (volume : Measure ℝ))
    OAI.Analysis.Fourier.BochnerRiesz.measurable_timeDensity.aemeasurable hd.aemeasurable
  rw [hm, lintegral_smul_measure] at hh
  exact hh.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem thinShellSquareNorm_sq {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    ‖thinShellSquareNorm φ δ f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal δ ^ (2 : ℝ) *
      ∫⁻ t : ℝ, ‖(𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) := by
  rw [enorm_thinShellSquareNorm φ hδ f x, thinShellCycles_radius_L2_identity φ hδ f x,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), eLpNorm_two_rpow]
  exact ((𝓕 φ : SchwartzMap ℝ ℂ).continuous.measurable.comp
    (measurable_const.mul measurable_id)).mul (OAI.Analysis.Fourier.BochnerRiesz.continuous_time_halfWave f x).measurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem thinShell_square_decay_domination {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ A M : ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A)
    (hφ : ∀ t : ℝ, ‖(𝓕 φ : SchwartzMap ℝ ℂ) t‖ ≤
      A * (1 + |t|) ^ (-2 : ℝ) * (1 + |t|) ^ (-M))
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    ‖thinShellSquareNorm φ δ f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (δ * A) ^ (2 : ℝ) * ∫⁻ t : ℝ, OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t) *
        ‖(1 + |δ * t|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) := by
  let F := fun t : ℝ => (1 + |δ * t|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x
  have hFm : Measurable F := by
    have hw : Continuous (fun t : ℝ => (1 + |δ * t|) ^ (-M)) := by
      apply Continuous.rpow_const (by fun_prop)
      intro t
      left
      positivity
    exact hw.measurable.smul (OAI.Analysis.Fourier.BochnerRiesz.continuous_time_halfWave f x).measurable
  have hk : Measurable (fun t : ℝ => OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t)) :=
    OAI.Analysis.Fourier.BochnerRiesz.measurable_timeDensity.comp (measurable_const.mul measurable_id)
  have hpoint (t : ℝ) : ‖(𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal A ^ (2 : ℝ) * (OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t) * ‖F t‖ₑ ^ (2 : ℝ)) := by
    let κ := OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t)
    let w := (1 + |δ * t|) ^ (-M)
    have hw : 0 ≤ w := Real.rpow_nonneg (by positivity) _
    have hcoeff : ‖(𝓕 φ) (δ * t)‖ₑ ≤ ENNReal.ofReal A * κ * ENNReal.ofReal w := by
      have h := ENNReal.ofReal_le_ofReal (hφ (δ * t))
      rw [ofReal_norm, ENNReal.ofReal_mul (mul_nonneg hA (by positivity)), ENNReal.ofReal_mul hA] at h
      exact h
    have hκ : κ ^ (2 : ℝ) ≤ κ := by
      rw [ENNReal.rpow_two, pow_two]
      simpa only [κ, mul_one] using mul_le_mul_right (OAI.Analysis.Fourier.BochnerRiesz.timeDensity_le_one (δ * t)) κ
    have hFsq : ‖F t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal w ^ (2 : ℝ) *
        ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) := by
      rw [show F t = w • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x from rfl, enorm_smul,
        Real.enorm_eq_ofReal hw, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = ‖(𝓕 φ) (δ * t)‖ₑ ^ (2 : ℝ) * ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) := by
        rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (ENNReal.ofReal A * κ * ENNReal.ofReal w) ^ (2 : ℝ) *
          ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) :=
        mul_le_mul_left (ENNReal.rpow_le_rpow hcoeff (by norm_num)) _
      _ = ENNReal.ofReal A ^ (2 : ℝ) * (κ ^ (2 : ℝ) * (ENNReal.ofReal w ^ (2 : ℝ) *
          ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ))) := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        ac_rfl
      _ ≤ ENNReal.ofReal A ^ (2 : ℝ) * (κ * (ENNReal.ofReal w ^ (2 : ℝ) *
          ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ))) :=
        mul_le_mul_right (mul_le_mul_left hκ _) _
      _ = _ := by rw [hFsq]
  rw [thinShellSquareNorm_sq φ hδ f x, ENNReal.ofReal_mul hδ.le,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  have hi := lintegral_mono (μ := (volume : Measure ℝ)) hpoint
  have hconst : (∫⁻ t : ℝ, ENNReal.ofReal A ^ (2 : ℝ) *
      (OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t) * ‖F t‖ₑ ^ (2 : ℝ))) =
      ENNReal.ofReal A ^ (2 : ℝ) * ∫⁻ t : ℝ,
        OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t) * ‖F t‖ₑ ^ (2 : ℝ) :=
    lintegral_const_mul _ (hk.mul (hFm.enorm.pow_const (2 : ℝ)))
  rw [hconst] at hi
  simpa only [F, mul_assoc] using mul_le_mul_right hi (ENNReal.ofReal δ ^ (2 : ℝ))

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0056

noncomputable section WrapFile0057
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory FourierTransform
open scoped ENNReal ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem shell_time_factor {δ A C p σ : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hp : 2 ≤ p) (D : ℝ≥0∞) :
    (ENNReal.ofReal (δ * A) * (ENNReal.ofReal δ⁻¹ * D) ^ (1 / 2 - 1 / p)) *
        ENNReal.ofReal (C * δ ^ (-σ - 1 / p)) =
      (ENNReal.ofReal (A * C) * D ^ (1 / 2 - 1 / p)) *
        ENNReal.ofReal (δ ^ (1 / 2 - σ)) := by
  let θ : ℝ := 1 / 2 - 1 / p
  have hθ : 0 ≤ θ := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
    dsimp only [θ]
    linarith
  have he : δ * A * δ ^ (-θ) * (C * δ ^ (-σ - 1 / p)) = (A * C) * δ ^ (1 / 2 - σ) := by
    calc
      _ = (A * C) * (δ ^ (1 : ℝ) * δ ^ (-θ) * δ ^ (-σ - 1 / p)) := by rw [Real.rpow_one]; ring
      _ = (A * C) * δ ^ ((1 : ℝ) + (-θ) + (-σ - 1 / p)) := by rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
      _ = _ := by congr 2; dsimp only [θ]; ring
  change (ENNReal.ofReal (δ * A) * (ENNReal.ofReal δ⁻¹ * D) ^ θ) *
    ENNReal.ofReal (C * δ ^ (-σ - 1 / p)) = _
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ,
    ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hδ), Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
  calc
    _ = (ENNReal.ofReal (δ * A) * ENNReal.ofReal (δ ^ (-θ)) *
        ENNReal.ofReal (C * δ ^ (-σ - 1 / p))) * D ^ θ := by ac_rfl
    _ = ENNReal.ofReal (δ * A * δ ^ (-θ) * (C * δ ^ (-σ - 1 / p))) * D ^ θ := by
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hδ.le hA) (Real.rpow_nonneg hδ.le _)),
        ENNReal.ofReal_mul (mul_nonneg hδ.le hA)]
    _ = _ := by rw [he, ENNReal.ofReal_mul (mul_nonneg hA hC)]; ac_rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_thinShell_mixed (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ ξ = 1) →
      MemLp (thinShellSquareNorm φ δ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (thinShellSquareNorm φ δ f) (ENNReal.ofReal p) volume ≤
        (C * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  let σ := OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε
  let M := 1 / p + σ + 1
  have hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M := by dsimp only [M, σ]; linarith
  obtain ⟨C₀, hC₀, htime⟩ := OAI.Analysis.Fourier.BochnerRiesz.localSmoothing_shell_time hls hn hχ hc hzero hp hε hM
  obtain ⟨A, hA, hdec⟩ := OAI.Analysis.Fourier.BochnerRiesz.schwartz_time_decay (𝓕 φ : SchwartzMap ℝ ℂ) M
  let D := ∫⁻ t : ℝ, OAI.Analysis.Fourier.BochnerRiesz.timeDensity t
  let C := ENNReal.ofReal (A * C₀) * D ^ (1 / 2 - 1 / p)
  have hθ : 0 ≤ 1 / 2 - 1 / p := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
    linarith
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hθ OAI.Analysis.Fourier.BochnerRiesz.lintegral_timeDensity_lt_top.ne)
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδone f hcut
  let F := fun z : Space n × ℝ => (1 + |δ * z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1
  have hF : Measurable F := by
    have hw : Continuous (fun z : Space n × ℝ => (1 + |δ * z.2|) ^ (-M)) := by
      apply Continuous.rpow_const (by fun_prop)
      intro z
      left
      positivity
    exact hw.measurable.smul (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable
  have hk : Measurable (fun t : ℝ => OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t)) :=
    OAI.Analysis.Fourier.BochnerRiesz.measurable_timeDensity.comp (measurable_const.mul measurable_id)
  have hs := eLpNorm_of_weighted_time_square_domination hp hk
    (fun t => OAI.Analysis.Fourier.BochnerRiesz.timeDensity_le_one (δ * t)) hF
    (measurable_thinShellSquareNorm φ hδ f).aestronglyMeasurable
    (thinShell_square_decay_domination φ hδ hA.le hdec f)
  rw [lintegral_timeDensity_dilate hδ] at hs
  have ht := (htime δ hδ hδone f hcut).2
  have hnorm : eLpNorm (thinShellSquareNorm φ δ f) (ENNReal.ofReal p) volume ≤
      (C * ENNReal.ofReal (δ ^ (1 / 2 - σ))) * eLpNorm f (ENNReal.ofReal p) volume := by
    calc
      _ ≤ (ENNReal.ofReal (δ * A) * (ENNReal.ofReal δ⁻¹ * D) ^ (1 / 2 - 1 / p)) *
          eLpNorm F (ENNReal.ofReal p) (volume.prod volume) := hs
      _ ≤ (ENNReal.ofReal (δ * A) * (ENNReal.ofReal δ⁻¹ * D) ^ (1 / 2 - 1 / p)) *
          (ENNReal.ofReal (C₀ * δ ^ (-σ - 1 / p)) * eLpNorm f (ENNReal.ofReal p) volume) :=
        mul_le_mul_right ht _
      _ = _ := by rw [← mul_assoc, shell_time_factor hδ hA.le hC₀.le hp D]
  refine ⟨?_, hnorm⟩
  exact hnorm.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) ENNReal.ofReal_lt_top)
    (f.memLp (ENNReal.ofReal p)).eLpNorm_lt_top)

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0057

noncomputable section WrapFile0059
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory FourierTransform
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_two_rpow_general {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] (μ : Measure X) {g : X → H}
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg]
  change ((∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = _
  rw [← ENNReal.rpow_mul]
  norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_dilate_real (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ t : ℝ, g (δ * t)) = ENNReal.ofReal δ⁻¹ * ∫⁻ t : ℝ, g t := by
  have hm : Measure.map (fun t : ℝ => δ * t) volume = ENNReal.ofReal δ⁻¹ • volume := by
    simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hδ)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hδ.ne'
  have hd : Measurable (fun t : ℝ => δ * t) := measurable_const.mul measurable_id
  have hh := lintegral_map' (μ := (volume : Measure ℝ)) hg.aemeasurable hd.aemeasurable
  rw [hm, lintegral_smul_measure] at hh
  exact hh.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_enorm_two_eq_ofReal_integral {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] {μ : Measure X} {g : X → H} (hg : MemLp g 2 μ) :
    (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => sq_nonneg ‖g x‖)]
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfWaveIntegral_lintegral_two {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ)) =
      eLpNorm f 2 volume ^ (2 : ℝ) := by
  rw [lintegral_enorm_two_eq_ofReal_integral (OAI.Analysis.Fourier.Wave.memLp_halfWaveIntegral_two t f),
    OAI.Analysis.Fourier.Wave.halfWaveIntegral_energy t f, eLpNorm_two_rpow_general volume f.continuous.aestronglyMeasurable]
  exact (lintegral_enorm_two_eq_ofReal_integral (μ := volume) (f.memLp 2)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_energy_of_slice_energy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (w : ℝ → ℂ) (hw : Measurable w)
    (F : X × ℝ → ℂ) (hF : Measurable F) (B : ℝ≥0∞)
    (hB : ∀ t, (∫⁻ x, ‖F (x, t)‖ₑ ^ (2 : ℝ) ∂μ) = B) :
    (∫⁻ x, (∫⁻ t : ℝ, ‖w t * F (x, t)‖ₑ ^ (2 : ℝ)) ∂μ) =
      (∫⁻ t : ℝ, ‖w t‖ₑ ^ (2 : ℝ)) * B := by
  have hm : Measurable (fun z : X × ℝ => w z.2 * F z) :=
    (hw.comp measurable_snd).mul hF
  rw [lintegral_lintegral_swap (hm.enorm.pow_const (2 : ℝ)).aemeasurable]
  simp_rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  have hi (t : ℝ) : (∫⁻ x, ‖w t‖ₑ ^ (2 : ℝ) * ‖F (x, t)‖ₑ ^ (2 : ℝ) ∂μ) =
      ‖w t‖ₑ ^ (2 : ℝ) * B := by
    have ht : Measurable (fun x : X => F (x, t)) := hF.comp (measurable_id.prodMk measurable_const)
    exact (lintegral_const_mul _ (ht.enorm.pow_const (2 : ℝ))).trans
      (congrArg (fun z => ‖w t‖ₑ ^ (2 : ℝ) * z) (hB t))
  simp_rw [hi]
  exact lintegral_mul_const _ (hw.enorm.pow_const (2 : ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_halfWave_energy {n : ℕ} (w : ℝ → ℂ) (hw : Measurable w)
    (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ∫⁻ t : ℝ, ‖w t * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ)) =
      (∫⁻ t : ℝ, ‖w t‖ₑ ^ (2 : ℝ)) * eLpNorm f 2 volume ^ (2 : ℝ) :=
  weighted_energy_of_slice_energy volume w hw (fun z => OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
    (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable _ (fun t => halfWaveIntegral_lintegral_two t f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem thinShellSquareNorm_energy {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ‖thinShellSquareNorm φ δ f x‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal δ * eLpNorm φ 2 volume ^ (2 : ℝ) * eLpNorm f 2 volume ^ (2 : ℝ) := by
  let w : ℝ → ℂ := fun t => (𝓕 φ : SchwartzMap ℝ ℂ) (δ * t)
  have hw : Measurable w := (𝓕 φ : SchwartzMap ℝ ℂ).continuous.measurable.comp
    (measurable_const.mul measurable_id)
  have hm : Measurable (fun z : Space n × ℝ => w z.2 * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) :=
    (hw.comp measurable_snd).mul (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable
  simp_rw [thinShellSquareNorm_sq φ hδ f]
  rw [lintegral_const_mul _ (hm.enorm.pow_const (2 : ℝ)).lintegral_prod_right]
  rw [weighted_halfWave_energy w hw f]
  have hwt : (∫⁻ t : ℝ, ‖w t‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal δ⁻¹ * eLpNorm φ 2 volume ^ (2 : ℝ) := by
    rw [show (fun t => ‖w t‖ₑ ^ (2 : ℝ)) =
      (fun t => ‖(𝓕 φ : SchwartzMap ℝ ℂ) (δ * t)‖ₑ ^ (2 : ℝ)) from rfl]
    rw [lintegral_dilate_real _ ((𝓕 φ : SchwartzMap ℝ ℂ).continuous.measurable.enorm.pow_const (2 : ℝ)) hδ,
      ← eLpNorm_two_rpow_general volume (𝓕 φ : SchwartzMap ℝ ℂ).continuous.aestronglyMeasurable,
      SchwartzMap.fourier_coe, eLpNorm_fourier_line φ.integrable (φ.memLp 2)]
  rw [hwt]
  have hc : ENNReal.ofReal δ ^ (2 : ℝ) * ENNReal.ofReal δ⁻¹ = ENNReal.ofReal δ := by
    rw [ENNReal.rpow_two, pow_two, ← ENNReal.ofReal_mul hδ.le,
      ← ENNReal.ofReal_mul (mul_nonneg hδ.le hδ.le), mul_inv_cancel_right₀ hδ.ne']
  calc
    _ = (ENNReal.ofReal δ ^ (2 : ℝ) * ENNReal.ofReal δ⁻¹) *
        eLpNorm φ 2 volume ^ (2 : ℝ) * eLpNorm f 2 volume ^ (2 : ℝ) := by ac_rfl
    _ = _ := by rw [hc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_thinShellSquareNorm_two {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (thinShellSquareNorm φ δ f) 2 volume =
      ENNReal.ofReal δ ^ (1 / 2 : ℝ) * eLpNorm φ 2 volume * eLpNorm f 2 volume := by
  have h := congrArg (fun z : ℝ≥0∞ => z ^ (1 / 2 : ℝ)) (thinShellSquareNorm_energy φ hδ f)
  rw [← eLpNorm_two_rpow_general volume (measurable_thinShellSquareNorm φ hδ f).aestronglyMeasurable,
    ← ENNReal.rpow_mul] at h
  have he : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [he, ENNReal.rpow_one] at h
  refine h.trans ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_mul, he, ENNReal.rpow_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_thinShellSquareNorm_two {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) :
    MemLp (thinShellSquareNorm φ δ f) 2 volume := by
  change eLpNorm (thinShellSquareNorm φ δ f) 2 volume < ⊤
  rw [eLpNorm_thinShellSquareNorm_two φ hδ f]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (φ.memLp 2).eLpNorm_lt_top) (f.memLp 2).eLpNorm_lt_top

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0059

noncomputable section WrapFile0110
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_two_eq_energy {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] {μ : Measure X} {f : X → H} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
    (Filter.Eventually.of_forall (fun x ↦ sq_nonneg ‖f x‖))]
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_vectorNorm_two_eq_energy {X I : Type*} [MeasurableSpace X]
    [Fintype I] {μ : Measure X} (v : I → X → ℂ)
    (hv : ∀ i, Measurable (v i)) (hv2 : ∀ i, MemLp (v i) 2 μ) :
    eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i ↦ v i x)) 2 μ =
      ENNReal.ofReal (∫ x, ∑ i, ‖v i x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hm : AEStronglyMeasurable (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i ↦ v i x)) μ :=
    (OAI.Analysis.Fourier.SquareFunction.measurable_vectorNorm v hv).aestronglyMeasurable
  have hi : Integrable (fun x ↦ ‖OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i ↦ v i x)‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs, OAI.Analysis.Fourier.SquareFunction.vectorNorm_sq] using
      (integrable_finsetSum Finset.univ (fun i _ ↦ (hv2 i).norm.integrable_sq))
  have h2 := (memLp_two_iff_integrable_sq_norm hm).mpr hi
  rw [eLpNorm_two_eq_energy h2]
  simp only [Real.norm_eq_abs, sq_abs, OAI.Analysis.Fourier.SquareFunction.vectorNorm_sq]

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0110

noncomputable section WrapFile1618
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_three_locally_uniform_limits
    {E Y Z W : Type*} [PseudoMetricSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup Y] [ProperSpace Y] [SecondCountableTopology Y] [NormedAddCommGroup Z] [ProperSpace Z] [SecondCountableTopology Z]
    [NormedAddCommGroup W] [ProperSpace W] [SecondCountableTopology W]
    (f : ℕ → E → Y) (g : ℕ → E → Z) (h : ℕ → E → W)
    (hf : ∀ k, Continuous (f k)) (hg : ∀ k, Continuous (g k)) (hh : ∀ k, Continuous (h k))
    {A B C : ℝ} (hfB : ∀ k x, ‖f k x‖ ≤ A) (hgB : ∀ k x, ‖g k x‖ ≤ B)
    (hhB : ∀ k x, ‖h k x‖ ≤ C)
    (hfe : Equicontinuous f) (hge : Equicontinuous g) (hhe : Equicontinuous h) :
    ∃ (v : E → Y) (G : E → Z) (H : E → W),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun k ↦ f (φ k)) v atTop ∧
      TendstoLocallyUniformly (fun k ↦ g (φ k)) G atTop ∧
      TendstoLocallyUniformly (fun k ↦ h (φ k)) H atTop := by
  let jet : ℕ → E → Y × Z × W := fun k x ↦ (f k x, g k x, h k x)
  have hc (k) : Continuous (jet k) := (hf k).prodMk ((hg k).prodMk (hh k))
  have hb (k x) : ‖jet k x‖ ≤ max A (max B C) :=
    max_le_max (hfB k x) (max_le_max (hgB k x) (hhB k x))
  have he : Equicontinuous jet := equicontinuous_pair hfe (equicontinuous_pair hge hhe)
  obtain ⟨w, hw, φ, hφ, hlim⟩ := exists_locally_uniform_limit_of_equicontinuous jet hc hb he
  refine ⟨fun x ↦ (w x).1, fun x ↦ (w x).2.1, fun x ↦ (w x).2.2,
    hw.fst, hw.snd.fst, hw.snd.snd, φ, hφ, ?_, ?_, ?_⟩
  · exact uniformContinuous_fst.comp_tendstoLocallyUniformly hlim
  · exact (uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoLocallyUniformly hlim
  · exact (uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoLocallyUniformly hlim

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_jet_locally_uniform_limit_on_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    {M₀ M₁ M₂ : ℝ}
    (h₀ : ∀ k x, x ∈ Ω → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, x ∈ Ω → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, x ∈ Ω → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (hholder : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ α C : ℝ, 0 < α ∧
      ∀ k x, x ∈ K → ∀ y, y ∈ K →
        ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤ C * dist x y ^ α) :
    ∃ (v : Ω → ℝ) (G : Ω → E →L[ℝ] ℝ) (H : Ω → E →L[ℝ] E →L[ℝ] ℝ),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun k (x : Ω) ↦ u (φ k) x) v atTop ∧
      TendstoLocallyUniformly (fun k (x : Ω) ↦ fderiv ℝ (u (φ k)) x) G atTop ∧
      TendstoLocallyUniformly (fun k (x : Ω) ↦ fderiv ℝ (fderiv ℝ (u (φ k))) x) H atTop := by
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  have hd₁ (k) : ContDiff ℝ 1 (fderiv ℝ (u k)) := (hu k).fderiv_right (by norm_num)
  have hd₂ (k) : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (u k))) :=
    (hd₁ k).fderiv_right (by norm_num)
  have he₀ : Equicontinuous (fun k (x : Ω) ↦ u k x) :=
    equicontinuous_restrict_of_open_fderiv_bound hΩ
      (fun k x _ ↦ (hu k).differentiable (by norm_num) x) h₁
  have he₁ : Equicontinuous (fun k (x : Ω) ↦ fderiv ℝ (u k) x) :=
    equicontinuous_restrict_of_open_fderiv_bound hΩ
      (fun k x _ ↦ (hd₁ k).differentiable (by norm_num) x) h₂
  have he₂ : Equicontinuous (fun k (x : Ω) ↦ fderiv ℝ (fderiv ℝ (u k)) x) :=
    equicontinuous_restrict_of_compact_holder
      (u := fun k ↦ fderiv ℝ (fderiv ℝ (u k))) hΩ hholder
  exact exists_three_locally_uniform_limits
    (fun k (x : Ω) ↦ u k x) (fun k (x : Ω) ↦ fderiv ℝ (u k) x)
    (fun k (x : Ω) ↦ fderiv ℝ (fderiv ℝ (u k)) x)
    (fun k ↦ (hu k).continuous.comp continuous_subtype_val)
    (fun k ↦ (hd₁ k).continuous.comp continuous_subtype_val)
    (fun k ↦ (hd₂ k).continuous.comp continuous_subtype_val)
    (fun k x ↦ h₀ k x x.property) (fun k x ↦ h₁ k x x.property)
    (fun k x ↦ h₂ k x x.property) he₀ he₁ he₂

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1618

noncomputable section WrapFile1621
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_fderiv_of_locally_uniform_limit
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 3 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u k))) H atTop Ω)
    (hT : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) T atTop Ω) :
    ∀ x ∈ Ω, fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x = T x := by
  have htwo := second_fderiv_of_locally_uniform_limit hΩ
    (fun k => (hu k).of_le (by norm_num)) hv hG hH
  have hd (x) (hx : x ∈ Ω) : HasFDerivAt H (T x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hT
      (fun k x _ => ((((hu k).fderiv_right (m := 2) (by norm_num)).fderiv_right
        (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt)
      (fun x hx => hH.tendsto_at hx) hx
  intro x hx
  have he : fderiv ℝ (fderiv ℝ v) =ᶠ[𝓝 x] H :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy => (htwo y hy).2)
  exact he.fderiv_eq.trans (hd x hx).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_three_of_locally_uniform_derivatives
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 3 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u k))) H atTop Ω)
    (hT : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) T atTop Ω) :
    ContDiffOn ℝ 3 v Ω := by
  have hv' (x) (hx : x ∈ Ω) : HasFDerivAt v (G x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hG
      (fun k x _ => ((hu k).differentiable (by norm_num) x).hasFDerivAt) hv hx
  have hGtwo : ContDiffOn ℝ 2 G Ω :=
    contDiffOn_two_of_locally_uniform_derivatives hΩ
      (fun k => (hu k).fderiv_right (by norm_num)) (fun x hx => hG.tendsto_at hx) hH hT
  change ContDiffOn ℝ (2+1) v Ω
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨fun x hx => (hv' x hx).differentiableAt.differentiableWithinAt, by simp,
    hGtwo.congr (fun x hx => (hv' x hx).fderiv)⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1621

noncomputable section WrapFile1640
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLimitFirstGroup : NormedAddCommGroup (E →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLimitFirstSpace : NormedSpace ℝ (E →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLimitSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLimitSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLimitThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLimitThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLimitFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLimitFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] Y) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourth_fderiv_of_locally_uniform_limit
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] Y}
    {Q : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 4 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u k))) H atTop Ω)
    (hT : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) T atTop Ω)
    (hQ : TendstoLocallyUniformlyOn
      (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))))) Q atTop Ω) :
    ∀ x ∈ Ω, fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x = Q x := by
  have hthree := third_fderiv_of_locally_uniform_limit hΩ
    (fun k => (hu k).of_le (by norm_num)) hv hG hH hT
  have hd (x) (hx : x ∈ Ω) : HasFDerivAt T (Q x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hQ
      (fun k x _ => (((((hu k).fderiv_right (m := 3) (by norm_num)).fderiv_right
        (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
          (by norm_num) x).hasFDerivAt)
      (fun x hx => hT.tendsto_at hx) hx
  intro x hx
  have he : fderiv ℝ (fderiv ℝ (fderiv ℝ v)) =ᶠ[𝓝 x] T :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy => hthree y hy)
  exact he.fderiv_eq.trans (hd x hx).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_four_of_locally_uniform_derivatives
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] Y}
    {Q : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 4 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u k))) H atTop Ω)
    (hT : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) T atTop Ω)
    (hQ : TendstoLocallyUniformlyOn
      (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))))) Q atTop Ω) :
    ContDiffOn ℝ 4 v Ω := by
  have hv' (x) (hx : x ∈ Ω) : HasFDerivAt v (G x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hG
      (fun k x _ => ((hu k).differentiable (by norm_num) x).hasFDerivAt) hv hx
  have hGthree : ContDiffOn ℝ 3 G Ω :=
    contDiffOn_three_of_locally_uniform_derivatives hΩ
      (fun k => (hu k).fderiv_right (by norm_num)) (fun x hx => hG.tendsto_at hx) hH hT hQ
  change ContDiffOn ℝ (3+1) v Ω
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨fun x hx => (hv' x hx).differentiableAt.differentiableWithinAt, by simp,
    hGthree.congr (fun x hx => (hv' x hx).fderiv)⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1640

noncomputable section WrapFile0269
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable local instance periodicKernelCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicKernelCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicKernelCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_torus_eq_unitCell {n : ℕ} (f : UnitAddTorus (Fin n) → ℝ≥0∞) :
    (∫⁻ x, f x) = ∫⁻ x in unitCell n, f (torusProjection x) := by
  rw [UnitAddTorus.lintegral_preimage f (fun _ => 0)]
  have hbox : (volume : Measure (Fin n → ℝ)).restrict
      {x | ∀ i, x i ∈ Set.Ioc 0 (0 + 1)} =
      volume.restrict {x | ∀ i, x i ∈ Set.Ico 0 1} := by
    have hset (s : Set ℝ) : {x : Fin n → ℝ | ∀ i, x i ∈ s} = Set.univ.pi (fun _ => s) := by
      ext x
      simp
    rw [hset, hset]
    change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ioc 0 (0 + 1)) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ico 0 1)
    simp_rw [Measure.restrict_pi_pi, zero_add, ← restrict_Ico_eq_restrict_Ioc]
  rw [hbox]
  have hpres := (PiLp.volume_preserving_ofLp (Fin n)).setLIntegral_comp_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x => f (fun i => (x i : UnitAddCircle))) {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1}
  convert hpres.symm using 1
  have hcell : unitCell n = WithLp.ofLp ⁻¹'
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1} := by
    ext x
    simp [unitCell, ZSpan.fundamentalDomain]
  rw [hcell]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def torusRepresentative {n : ℕ} (x : UnitAddTorus (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)) x).val

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_torusRepresentative {n : ℕ} : Measurable (@torusRepresentative n) := by
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_subtype_coe.comp
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)).measurable)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem torusProjection_representative {n : ℕ} (x : UnitAddTorus (Fin n)) :
    torusProjection (torusRepresentative x) = x := by
  change (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)).symm
    ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)) x) = x
  exact MeasurableEquiv.symm_apply_apply _ x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def latticePeriodization {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, K (integerVector k + torusRepresentative x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_latticePeriodization {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) : Measurable (latticePeriodization K) := by
  apply Measurable.tsum
  intro k
  exact hK.comp (measurable_const.add measurable_torusRepresentative)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodization_projection {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    latticePeriodization K (torusProjection x) = ∑' k : Fin n → ℤ, K (integerVector k + x) := by
  obtain ⟨k, hk⟩ := torusProjection_fiber (torusProjection_representative (torusProjection x))
  unfold latticePeriodization
  rw [hk, lattice_sum_periodic]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_latticePeriodization_le {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) :
    eLpNorm (latticePeriodization K) 1 volume ≤ eLpNorm K 1 volume := by
  rw [eLpNorm_one_eq_lintegral_enorm (measurable_latticePeriodization hK).aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hK.aestronglyMeasurable, lintegral_torus_eq_unitCell,
    lintegral_eq_tsum_unitCell]
  simp_rw [latticePeriodization_projection]
  calc
    _ ≤ ∫⁻ x in unitCell n, ∑' k : Fin n → ℤ, ‖K (integerVector k + x)‖ₑ :=
      lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = _ := by
      rw [lintegral_tsum]
      intro k
      exact (hK.enorm.comp (measurable_const.add measurable_id)).aemeasurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_latticePeriodization {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) (hi : Integrable K) : Integrable (latticePeriodization K) := by
  apply memLp_one_iff_integrable.mp
  exact (eLpNorm_latticePeriodization_le hK).trans_lt (memLp_one_iff_integrable.mpr hi)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_periodized_convolution_le {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (complexConvolution (latticePeriodization K) f volume) p volume ≤
      eLpNorm K 1 volume * eLpNorm f p volume :=
  (eLpNorm_complexConvolution_le_of_measurable (measurable_latticePeriodization hK) hf hp hp_top).trans
    (mul_le_mul' (eLpNorm_latticePeriodization_le hK) le_rfl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_complexConvolution_le_of_enorm_bound {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
    {k f : G → ℂ} (hk : Measurable k) {B : ℝ≥0∞}
    (hf : ∀ y, ‖f y‖ₑ ≤ B) (x : G) :
    ‖complexConvolution k f μ x‖ₑ ≤ eLpNorm k 1 μ * B := by
  rw [eLpNorm_one_eq_lintegral_enorm hk.aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ y, ‖k y * f (x - y)‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y, ‖k y‖ₑ * B ∂μ := lintegral_mono fun y => by
      rw [enorm_mul]
      exact mul_le_mul' le_rfl (hf (x - y))
    _ = _ := lintegral_mul_const B hk.enorm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_periodized_convolution_top_le {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Measurable K)
    {f : UnitAddTorus (Fin n) → ℂ} (hfm : Measurable f) {B : ℝ≥0∞}
    (hf : ∀ y, ‖f y‖ₑ ≤ B) :
    eLpNorm (complexConvolution (latticePeriodization K) f volume) ∞ volume ≤
      eLpNorm K 1 volume * B := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_complexConvolution
    (measurable_latticePeriodization hK).aestronglyMeasurable hfm.aestronglyMeasurable)]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  exact Filter.Eventually.of_forall fun x =>
    (enorm_complexConvolution_le_of_enorm_bound (measurable_latticePeriodization hK) hf x).trans
      (mul_le_mul' (eLpNorm_latticePeriodization_le hK) le_rfl)

end OAI.Analysis.Fourier.WavePackets
end WrapFile0269

noncomputable section WrapFile0270
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal FourierTransform ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable local instance sectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sectorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sectorTorusNegInvariant (n : ℕ) : (volume : Measure (UnitAddTorus (Fin n))).IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin n => (volume : Measure UnitAddCircle))
    (fun _ : Fin n => (volume : Measure UnitAddCircle)) (fun _ => Measure.measurePreserving_neg volume)).map_eq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def periodicSchwartzKernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  𝓕⁻ (periodicSchwartzSymbol hs hφ hz hh T)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicHalfWave_eq_periodized_convolution {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) :
    periodicHalfWave φ h T f = complexConvolution
      (latticePeriodization (periodicSchwartzKernel hs hφ hz hh T)) f volume := by
  let K : EuclideanSpace ℝ (Fin n) → ℂ := periodicSchwartzKernel hs hφ hz hh T
  have hk (z : UnitAddTorus (Fin n)) : periodicKernel φ h T z =
      ((100 : ℂ) ^ n)⁻¹ * latticePeriodization K z := by
    obtain ⟨y, rfl⟩ := torusProjection_surjective z
    rw [periodicKernel_eq_inverseSymbol_sum hs hφ hz hh, latticePeriodization_projection,
      tsum_mul_left]
    rfl
  funext x
  rw [periodicHalfWave_eq_kernel_integral hs hh T hf]
  simp_rw [hk, mul_assoc]
  rw [integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  change (∫ y, latticePeriodization K (x - y) * f y) =
    ∫ y, latticePeriodization K y * f (x - y)
  simpa only [sub_sub_cancel] using integral_sub_left_eq_self
    (fun y => latticePeriodization K y * f (x - y)) volume x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicSchwartzSymbol_zero_kernel_norm {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) :
    eLpNorm (periodicSchwartzKernel hs hφ hz hh 0) 1 volume =
      eLpNorm (𝓕⁻ φ) 1 volume := by
  let a := h * (2 * Real.pi / 100)
  have ha : a ≠ 0 := by dsimp [a]; positivity
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin n)) (Units.mk0 a ha)
  have he : (periodicSchwartzSymbol hs hφ hz hh 0 : EuclideanSpace ℝ (Fin n) → ℂ) = φ ∘ A := by
    funext ξ
    change waveAmplitude φ h 0 (a • ξ) = φ (a • ξ)
    simp [waveAmplitude]
  have hi : Measurable (𝓕⁻ φ) := by
    have heq : ((𝓕⁻ (hs.toSchwartzMap hφ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
        EuclideanSpace ℝ (Fin n) → ℂ) = 𝓕⁻ φ := by
      rw [SchwartzMap.fourierInv_coe]
      rfl
    rw [← heq]
    exact (𝓕⁻ (hs.toSchwartzMap hφ)).continuous.measurable
  unfold periodicSchwartzKernel
  rw [SchwartzMap.fourierInv_coe, he]
  exact eLpNorm_fourierInv_comp_linearEquiv A φ hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_cutoff_norm_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Measurable f) (hfi : Integrable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (periodicHalfWave φ h 0 f) p volume ≤
      eLpNorm (𝓕⁻ φ) 1 volume * eLpNorm f p volume := by
  rw [periodicHalfWave_eq_periodized_convolution hs hφ hz hh 0 hfi]
  have hb := eLpNorm_periodized_convolution_le
    (periodicSchwartzKernel hs hφ hz hh 0).continuous.measurable hf hp hp_top
  rwa [periodicSchwartzSymbol_zero_kernel_norm hs hφ hz hh] at hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_cutoff_top_norm_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Measurable f) (hfi : Integrable f) {B : ℝ≥0∞}
    (hb : ∀ x, ‖f x‖ₑ ≤ B) :
    eLpNorm (periodicHalfWave φ h 0 f) ⊤ volume ≤ eLpNorm (𝓕⁻ φ) 1 volume * B := by
  rw [periodicHalfWave_eq_periodized_convolution hs hφ hz hh 0 hfi]
  have he := eLpNorm_periodized_convolution_top_le
    (periodicSchwartzKernel hs hφ hz hh 0).continuous.measurable hf hb
  rwa [periodicSchwartzSymbol_zero_kernel_norm hs hφ hz hh] at he

end OAI.Analysis.Fourier.WavePackets
end WrapFile0270

noncomputable section WrapFile0271
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal FourierTransform ContDiff RealInnerProductSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourierInv_eq_normalized_angularInverse {n : ℕ} (φ : Space n → ℂ) (x : Space n) :
    𝓕⁻ φ x = ((2 * Real.pi) ^ n) • OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ ((2 * Real.pi) • x) := by
  rw [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, smul_smul, mul_inv_cancel₀ (pow_ne_zero n (by positivity)), one_smul,
    Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul, Complex.ofReal_mul]
  rw [real_inner_comm ξ x]
  congr 2
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_fourierInv_eq_angularInverse {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) : eLpNorm (𝓕⁻ φ) 1 volume = eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume := by
  let h : ℝ := (2 * Real.pi)⁻¹
  have hh : 0 < h := by dsimp [h]; positivity
  have he : 𝓕⁻ φ = fun x => (h ^ n)⁻¹ • OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ (h⁻¹ • x) := by
    funext x
    rw [fourierInv_eq_normalized_angularInverse]
    simp only [h, inv_pow, inv_inv]
  rw [he]
  exact OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_normalized_dilate_one _
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hφ).measurable hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_linearly_rescaled_inverse_kernel_bound {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
    {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ A : Space n ≃L[ℝ] Space n,
      eLpNorm (𝓕⁻ (fun ξ => a (q, A ξ))) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hc⟩ := OAI.Analysis.Fourier.BochnerRiesz.uniform_angularInverse_L1 hK hS ha hs
  refine ⟨C, hC, ?_⟩
  intro q hq A
  let φ : Space n → ℂ := fun ξ => a (q, ξ)
  have hcont : ContDiff ℝ ∞ φ := ha.comp (contDiff_const.prodMk contDiff_id)
  have hcompact : HasCompactSupport φ := by
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact (hs (tsupport_comp_subset_preimage a (continuous_const.prodMk continuous_id) hξ)).2
  have hφint : Integrable φ := hcont.continuous.integrable_of_hasCompactSupport hcompact
  have hmeas : Measurable (𝓕⁻ φ) := by
    have he : ((𝓕⁻ (hcompact.toSchwartzMap hcont) : SchwartzMap (Space n) ℂ) : Space n → ℂ) =
        𝓕⁻ φ := by rw [SchwartzMap.fourierInv_coe]; rfl
    rw [← he]
    exact (𝓕⁻ (hcompact.toSchwartzMap hcont)).continuous.measurable
  change eLpNorm (𝓕⁻ (φ ∘ A)) 1 volume ≤ ENNReal.ofReal C
  rw [eLpNorm_fourierInv_comp_linearEquiv A φ hmeas, eLpNorm_fourierInv_eq_angularInverse hφint]
  exact (hc q hq).2

section Periodic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable local instance uniformSectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformSectorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformSectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_linearly_rescaled_periodic_cutoff_bound {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
    {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    (hzero : (0 : Space n) ∉ S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ A : Space n ≃L[ℝ] Space n,
      ∀ h : ℝ, 0 < h → ∀ f : UnitAddTorus (Fin n) → ℂ, Measurable f → Integrable f →
        (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
          eLpNorm (periodicHalfWave (fun ξ => a (q, A ξ)) h 0 f) p volume ≤
            ENNReal.ofReal C * eLpNorm f p volume) ∧
        (∀ B : ℝ≥0∞, (∀ x, ‖f x‖ₑ ≤ B) →
          eLpNorm (periodicHalfWave (fun ξ => a (q, A ξ)) h 0 f) ⊤ volume ≤
            ENNReal.ofReal C * B) := by
  obtain ⟨C, hC, hc⟩ := uniform_linearly_rescaled_inverse_kernel_bound hK hS ha hs
  refine ⟨C, hC, ?_⟩
  intro q hq A h hh f hf hfi
  have hcomp : Continuous (fun ξ : Space n => (q, A ξ)) := continuous_const.prodMk A.continuous
  have hdiff : ContDiff ℝ ∞ (fun ξ : Space n => a (q, A ξ)) :=
    ha.comp (contDiff_const.prodMk A.contDiff)
  have hcompact : HasCompactSupport (fun ξ : Space n => a (q, A ξ)) := by
    apply (hS.image A.symm.continuous).of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact ⟨A ξ, (hs (tsupport_comp_subset_preimage a hcomp hξ)).2, A.symm_apply_apply ξ⟩
  have hz : (0 : Space n) ∉ tsupport (fun ξ : Space n => a (q, A ξ)) := by
    intro h0
    have hzS := (hs (tsupport_comp_subset_preimage a hcomp h0)).2
    exact hzero (by simpa using hzS)
  constructor
  · intro p hp hptop
    exact (periodic_cutoff_norm_bound hcompact hdiff hz hh hf hfi hp hptop).trans
      (mul_le_mul' (hc q hq A) le_rfl)
  · intro B hB
    exact (periodic_cutoff_top_norm_bound hcompact hdiff hz hh hf hfi hB).trans
      (mul_le_mul' (hc q hq A) le_rfl)

end Periodic

end OAI.Analysis.Fourier.WavePackets
end WrapFile0271

noncomputable section WrapFile0272
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter
open scoped ContDiff Topology ENNReal FourierTransform

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def angularChartRescale {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.cases (ξ 0) (fun i => γ * ξ i.succ + c i * ξ 0))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem angularChartRescale_zero {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) : angularChartRescale γ c ξ 0 = ξ 0 := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem angularChartRescale_succ {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) (i : Fin d) :
    angularChartRescale γ c ξ i.succ = γ * ξ i.succ + c i * ξ 0 := by
  simp [angularChartRescale]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_angularChartRescale (d : ℕ) :
    ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
      angularChartRescale q.1.1 q.1.2 q.2) := by
  have heval (j : Fin (d + 1)) : ContDiff ℝ ∞ (fun ξ : Space (d + 1) => ξ j) := by
    fun_prop
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [angularChartRescale_zero, Function.comp_def] using
      ((heval 0).comp contDiff_snd :
        ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d + 1) => q.2 0))
  · simp only [angularChartRescale_succ]
    exact (contDiff_fst.fst.mul ((heval j.succ).comp contDiff_snd)).add
      (((contDiff_apply ℝ (fun _ => ℝ) j).comp contDiff_fst.snd).mul
        ((heval 0).comp contDiff_snd))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def angularChartLinearEquiv {d : ℕ} (γ : ℝ) (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    Space (d + 1) ≃L[ℝ] Space (d + 1) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := angularChartRescale γ c
    invFun := angularChartRescale γ⁻¹ (fun i => -γ⁻¹ * c i)
    map_add' := by
      intro x y
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, PiLp.add_apply]
        ring
    map_smul' := by
      intro r x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
    left_inv := by
      intro x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, angularChartRescale_zero]
        field_simp
        ring
    right_inv := by
      intro x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, angularChartRescale_zero]
        field_simp
        ring }

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def angularChartFamily {d : ℕ} (b : Space (d + 1) → ℂ)
    (q : (ℝ × (Fin d → ℝ)) × Space (d + 1)) : ℂ :=
  b (angularChartRescale q.1.1 q.1.2 q.2) *
    (angularGridProduct (fun i => q.2 i.succ / q.2 0) : ℂ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def angularChartSymbol {d : ℕ} (b : Space (d + 1) → ℂ)
    (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d + 1)) : ℂ :=
  b ξ * (angularGridProduct (fun i => (ξ i.succ / ξ 0 - c i) / γ) : ℂ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_angularChartFamily {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) :
    ContDiff ℝ ∞ (angularChartFamily b) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q.2 0 = 0
  · have hnot : angularChartRescale q.1.1 q.1.2 q.2 ∉ tsupport b := by
      intro hm
      have := hs _ hm
      simp only [angularChartRescale_zero, hq] at this
      linarith
    apply (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : (ℝ × (Fin d → ℝ)) × Space (d + 1) => (0 : ℂ)) q).congr_of_eventuallyEq
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      (contDiff_angularChartRescale d).continuous.continuousAt] with p hp
    change b (angularChartRescale p.1.1 p.1.2 p.2) = 0 at hp
    simp only [angularChartFamily, hp, zero_mul]
  · apply (hb.comp (contDiff_angularChartRescale d)).contDiffAt.mul
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp
    apply (contDiff_angularGridProduct d).contDiffAt.comp
    apply contDiffAt_pi.mpr
    intro i
    have hi : ContDiffAt ℝ ∞ (fun p : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
        p.2 i.succ) q := by fun_prop
    have h0 : ContDiffAt ℝ ∞ (fun p : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
        p.2 0) q := by fun_prop
    exact hi.div h0 hq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularChartFamily_common_support {d : ℕ} {b : Space (d + 1) → ℂ}
    {B : ℝ} (hs : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B) :
    tsupport (angularChartFamily b) ⊆ Set.univ ×ˢ
      (WithLp.toLp 2 '' Set.Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)) := by
  have hc : IsClosed (WithLp.toLp 2 ''
      Set.Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)) :=
    (isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ))).isClosed
  apply closure_minimal _ (isClosed_univ.prod hc)
  rintro ⟨q, ξ⟩ hξ
  have hb : b (angularChartRescale q.1 q.2 ξ) ≠ 0 := by
    intro hz
    exact hξ (by simp [angularChartFamily, hz])
  have hg : angularGridProduct (fun i => ξ i.succ / ξ 0) ≠ 0 := by
    intro hz
    exact hξ (by simp [angularChartFamily, hz])
  have hslab : ξ 0 ≠ 0 ∧ |ξ 0| ≤ B := by simpa using hs _ (subset_tsupport b hb)
  have h0 : |ξ 0| ≤ B := hslab.2
  refine ⟨Set.mem_univ _, ξ.ofLp, ?_, by simp⟩
  have hall (i : Fin (d + 1)) : |ξ i| ≤ B := by
    refine Fin.cases h0 (fun j => ?_) i
    have hratio := (angularGridProduct_ne_zero hg j).le
    rw [abs_div] at hratio
    have habs : 0 < |ξ 0| := abs_pos.mpr hslab.1
    exact ((div_le_iff₀ habs).mp hratio).trans (by simpa using h0)
  exact ⟨fun i => (abs_le.mp (hall i)).1, fun i => (abs_le.mp (hall i)).2⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularChartSymbol_eq_rescaled {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0) {γ : ℝ} (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    angularChartSymbol b γ c = fun ξ =>
      angularChartFamily b ((γ, c), (angularChartLinearEquiv γ hγ c).symm ξ) := by
  funext ξ
  let A := angularChartLinearEquiv γ hγ c
  have hA : angularChartRescale γ c (A.symm ξ) = ξ := A.apply_symm_apply ξ
  change b ξ * _ = b (angularChartRescale γ c (A.symm ξ)) * _
  rw [hA]
  by_cases hξ : ξ 0 = 0
  · simp [hb0 ξ hξ]
  · congr 2
    congr 1
    funext i
    change (ξ i.succ / ξ 0 - c i) / γ =
      (γ⁻¹ * ξ i.succ + (-γ⁻¹ * c i) * ξ 0) / ξ 0
    field_simp
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_angularChartSymbol_kernel {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      ∀ c : Fin d → ℝ, (∀ i, |c i| ≤ R) →
      MeasureTheory.eLpNorm (𝓕⁻ (angularChartSymbol b γ c)) 1 MeasureTheory.volume ≤
        ENNReal.ofReal C := by
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  have hslab : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B := by
    intro ξ hξ
    refine ⟨ne_of_gt (ha.trans_le (hs ξ hξ)), ?_⟩
    have hcoord : |ξ 0| ≤ ‖ξ‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0
    exact hcoord.trans (hbound ξ hξ)
  let K : Set (ℝ × (Fin d → ℝ)) := Icc 0 1 ×ˢ Icc (fun _ => -R) (fun _ => R)
  let S : Set (Space (d + 1)) :=
    WithLp.toLp 2 '' Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hS : IsCompact S := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC, hkernel⟩ := uniform_linearly_rescaled_inverse_kernel_bound hK hS
    (contDiff_angularChartFamily hb ha hs) (angularChartFamily_common_support hslab)
  refine ⟨C, hC, ?_⟩
  intro γ hγ hγ1 c hcR
  have hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0 := by
    intro ξ hξ
    by_contra hn
    have hh := hs ξ (subset_tsupport b hn)
    rw [hξ] at hh
    linarith
  rw [angularChartSymbol_eq_rescaled hb0 hγ.ne' c]
  apply hkernel (γ, c)
  exact ⟨⟨hγ.le, hγ1⟩, ⟨fun i => (abs_le.mp (hcR i)).1, fun i => (abs_le.mp (hcR i)).2⟩⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0272

noncomputable section WrapFile0276
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter
open scoped ContDiff Topology ENNReal FourierTransform

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_angularChartSymbol_subset {d : ℕ}
    (b : Space (d + 1) → ℂ) (γ : ℝ) (c : Fin d → ℝ) :
    tsupport (angularChartSymbol b γ c) ⊆ tsupport b := by
  apply closure_minimal _ (isClosed_tsupport b)
  intro ξ hξ
  apply subset_tsupport b
  intro hz
  exact hξ (by simp [angularChartSymbol, hz])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_angularChartSymbol {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) {γ : ℝ} (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    ContDiff ℝ ∞ (angularChartSymbol b γ c) := by
  have hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0 := by
    intro ξ hξ
    by_contra hn
    have h := hs ξ (subset_tsupport b hn)
    rw [hξ] at h
    linarith
  rw [angularChartSymbol_eq_rescaled hb0 hγ c]
  exact (contDiff_angularChartFamily hb ha hs).comp
    (contDiff_const.prodMk (angularChartLinearEquiv γ hγ c).symm.contDiff)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularChartSymbol_narrow {d : ℕ} {b : Space (d + 1) → ℂ}
    {a : ℝ} (ha : 0 < a) (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0)
    {γ : ℝ} (hγ : 0 < γ) (c : Fin d → ℝ) {ξ : Space (d + 1)}
    (hξ : ξ ∈ tsupport (angularChartSymbol b γ c)) (i : Fin d) :
    |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0 := by
  have hclosed : IsClosed {η : Space (d + 1) | |η i.succ - c i * η 0| ≤ γ * η 0} := by
    apply isClosed_le <;> fun_prop
  apply closure_minimal ?_ hclosed hξ
  intro η hη
  have hb : b η ≠ 0 := by intro hz; exact hη (by simp [angularChartSymbol, hz])
  have h0 : 0 < η 0 := ha.trans_le (hs η (subset_tsupport b hb))
  have hg : angularGridProduct (fun j => (η j.succ / η 0 - c j) / γ) ≠ 0 := by
    intro hz
    exact hη (by simp [angularChartSymbol, hz])
  have hi := (angularGridProduct_ne_zero hg i).le
  rw [abs_div, abs_of_pos hγ] at hi
  have hi' : |η i.succ / η 0 - c i| ≤ γ := by
    simpa only [one_mul] using (div_le_iff₀ hγ).mp hi
  have he : η i.succ - c i * η 0 = (η i.succ / η 0 - c i) * η 0 := by
    field_simp
  change |η i.succ - c i * η 0| ≤ γ * η 0
  rw [he, abs_mul, abs_of_pos h0]
  exact mul_le_mul_of_nonneg_right hi' h0.le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_angularChartSymbol {d : ℕ} {b : Space (d + 1) → ℂ}
    {R γ : ℝ} (hγ : 0 < γ)
    (hR : ∀ ξ ∈ tsupport b, ∀ i : Fin d, |ξ i.succ / ξ 0| ≤ R) :
    (fun ξ => ∑ k : Fin d → Fin (2 * angularGridSize R γ + 1),
      angularChartSymbol b γ (angularGridCenter R γ k) ξ) = b := by
  funext ξ
  by_cases hb : b ξ = 0
  · simp [angularChartSymbol, hb]
  · have hp := sum_scaled_angularGridProduct hγ (hR ξ (subset_tsupport b hb))
    simp only [angularChartSymbol, ← Finset.mul_sum, ← Complex.ofReal_sum]
    rw [hp]
    simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angular_chart_partition {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) :
    ∃ R C : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      let I := Fin d → Fin (2 * angularGridSize R γ + 1)
      let φ := fun k : I => angularChartSymbol b γ (angularGridCenter R γ k)
      (Fintype.card I : ℝ) ≤ ((2 * R + 3) / γ) ^ d ∧
      (fun ξ => ∑ k : I, φ k ξ) = b ∧
      ∀ k : I, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k) ∧
        tsupport (φ k) ⊆ tsupport b ∧
        MeasureTheory.eLpNorm (𝓕⁻ (φ k)) 1 MeasureTheory.volume ≤ ENNReal.ofReal C ∧
        ∀ ξ ∈ tsupport (φ k), ∀ i : Fin d,
          |ξ i.succ - angularGridCenter R γ k i * ξ 0| ≤ γ * ξ 0 := by
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  let R := B / a
  have hR : 0 ≤ R := div_nonneg hB.le ha.le
  have hratio : ∀ ξ ∈ tsupport b, ∀ i : Fin d, |ξ i.succ / ξ 0| ≤ R := by
    intro ξ hξ i
    have h0 : 0 < ξ 0 := ha.trans_le (hs ξ hξ)
    have hi : |ξ i.succ| ≤ B := by
      have hh : |ξ i.succ| ≤ ‖ξ‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i.succ
      exact hh.trans (hbound ξ hξ)
    rw [abs_div, abs_of_pos h0]
    exact div_le_div₀ hB.le hi ha (hs ξ hξ)
  obtain ⟨C, hC, hk⟩ := uniform_angularChartSymbol_kernel hb hc ha hs (R + 1)
  refine ⟨R, C, hR, hC, ?_⟩
  intro γ hγ hγ1
  dsimp only
  refine ⟨angularGrid_card_bound d hR hγ hγ1, sum_angularChartSymbol hγ hratio, ?_⟩
  intro k
  refine ⟨contDiff_angularChartSymbol hb ha hs hγ.ne' _, ?_,
    tsupport_angularChartSymbol_subset _ _ _, ?_, ?_⟩
  · exact hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_angularChartSymbol_subset _ _ _)
  · exact hk γ hγ hγ1 _ (angularGridCenter_bound hR hγ hγ1 k)
  · exact fun ξ hξ i => angularChartSymbol_narrow ha hs hγ _ hξ i

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0276

noncomputable section WrapFile0277
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set
open scoped ContDiff Manifold

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_positive_axis_rotation {d : ℕ} {ξ : Space (d + 1)} (hξ : ξ ≠ 0) :
    ∃ R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1), 0 < R ξ 0 := by
  let e : Space (d + 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hn : ‖ξ‖ = ‖‖ξ‖ • e‖ := by simp [norm_smul, he]
  let R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) :=
    Submodule.reflection (ℝ ∙ (ξ - ‖ξ‖ • e))ᗮ
  have hR : R ξ = ‖ξ‖ • e := Submodule.reflection_sub hn
  refine ⟨R, ?_⟩
  rw [hR]
  simpa [e] using norm_pos_iff.mpr hξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_positive_axis_lower_bound {d : ℕ} {b : Space (d + 1) → ℂ}
    (hc : HasCompactSupport b) (hp : ∀ ξ ∈ tsupport b, 0 < ξ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ ξ ∈ tsupport b, a ≤ ξ 0 := by
  by_cases hne : (tsupport b).Nonempty
  · have he : ContinuousOn (fun ξ : Space (d + 1) => ξ 0) (tsupport b) := by
      fun_prop
    obtain ⟨ξ, hξ, hmin⟩ := hc.exists_isMinOn hne he
    exact ⟨ξ 0, hp ξ hξ, hmin⟩
  · exact ⟨1, by norm_num, fun ξ hξ => False.elim (hne ⟨ξ, hξ⟩)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_angular_atlas {d : ℕ} {φ : Space (d + 1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ s : Finset (Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)),
      ∃ b : s → Space (d + 1) → ℂ, ∃ a : s → ℝ,
      (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
        0 < a i ∧ (∀ ξ ∈ tsupport (b i), a i ≤ ξ 0) ∧
        tsupport (fun ξ => b i (i.val ξ)) ⊆ tsupport φ) ∧
      (fun ξ => ∑ i : s, b i (i.val ξ)) = φ := by
  classical
  let U := fun R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) =>
    {ξ : Space (d + 1) | 0 < R ξ 0}
  have hU : ∀ R, IsOpen (U R) := by
    intro R
    apply isOpen_lt continuous_const
    fun_prop
  have hcover : tsupport φ ⊆ ⋃ R, U R := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by intro he; subst ξ; exact hz hξ
    obtain ⟨R, hR⟩ := exists_positive_axis_rotation hξ0
    exact mem_iUnion.mpr ⟨R, hR⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U hU hcover
  have hcover' : tsupport φ ⊆ ⋃ i : s, U i.val := by
    intro ξ hξ
    obtain ⟨R, hR⟩ := mem_iUnion.mp (hs hξ)
    obtain ⟨hRs, hξR⟩ := mem_iUnion.mp hR
    exact mem_iUnion.mpr ⟨⟨R, hRs⟩, hξR⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, Space (d + 1))) (isClosed_tsupport φ) (fun i : s => U i.val)
      (fun i => hU i.val) hcover'
  let g : s → Space (d + 1) → ℂ := fun i ξ => (ρ i ξ : ℂ) * φ ξ
  have hg (i : s) : ContDiff ℝ ∞ (g i) := by
    have hr : ContDiff ℝ ∞ (ρ i) := contMDiff_iff_contDiff.mp (ρ i).contMDiff
    exact (Complex.ofRealCLM.contDiff.comp hr).mul hφ
  have hgc (i : s) : HasCompactSupport (g i) := hc.mul_left
  have hgφ (i : s) : tsupport (g i) ⊆ tsupport φ := tsupport_mul_subset_right
  have hgU (i : s) : tsupport (g i) ⊆ U i.val := by
    apply Set.Subset.trans ?_ (hρ i)
    apply closure_minimal _ (isClosed_tsupport (ρ i))
    intro ξ hξ
    apply subset_tsupport (ρ i)
    intro he
    exact hξ (by simp [g, he])
  let b : s → Space (d + 1) → ℂ := fun i ξ => g i (i.val.symm ξ)
  have hbc (i : s) : HasCompactSupport (b i) :=
    (hgc i).comp_homeomorph i.val.symm.toHomeomorph
  have hbp (i : s) : ∀ ξ ∈ tsupport (b i), 0 < ξ 0 := by
    intro ξ hξ
    have hgξ : i.val.symm ξ ∈ tsupport (g i) :=
      tsupport_comp_subset_preimage (g i) i.val.symm.continuous hξ
    have ht := hgU i hgξ
    change 0 < i.val (i.val.symm ξ) 0 at ht
    simpa using ht
  choose a ha hamin using fun i => compact_positive_axis_lower_bound (hbc i) (hbp i)
  refine ⟨s, b, a, ?_, ?_⟩
  · intro i
    refine ⟨(hg i).comp i.val.symm.contDiff, hbc i, ha i, hamin i, ?_⟩
    have he : (fun ξ => b i (i.val ξ)) = g i := by
      funext ξ
      simp [b]
    rw [he]
    exact hgφ i
  · funext ξ
    change (∑ i : s, (ρ i (i.val.symm (i.val ξ)) : ℂ) *
      φ (i.val.symm (i.val ξ))) = φ ξ
    simp only [LinearIsometryEquiv.symm_apply_apply, ← Finset.sum_mul, ← Complex.ofReal_sum]
    by_cases hξ : φ ξ = 0
    · simp [hξ]
    · have hsum := ρ.sum_eq_one (subset_tsupport φ hξ)
      rw [finsum_eq_sum_of_fintype] at hsum
      rw [hsum]
      simp

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0277

noncomputable section WrapFile0273
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def capAxis {d : ℕ} (c : Fin d → ℝ) : Space (d+1) :=
  WithLp.toLp 2 (Fin.cases 1 c)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def capTransverse {d : ℕ} (ξ : Space (d+1)) : Space (d+1) :=
  WithLp.toLp 2 (Fin.cases 0 (fun i => ξ i.succ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem capAxis_zero {d : ℕ} (c : Fin d → ℝ) : capAxis c 0 = 1 := rfl
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem capAxis_succ {d : ℕ} (c : Fin d → ℝ) (i : Fin d) : capAxis c i.succ = c i := by
  simp [capAxis]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem capTransverse_zero {d : ℕ} (ξ : Space (d+1)) : capTransverse ξ 0 = 0 := rfl
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem capTransverse_succ {d : ℕ} (ξ : Space (d+1)) (i : Fin d) :
    capTransverse ξ i.succ = ξ i.succ := by simp [capTransverse]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem capAxis_ne_zero {d : ℕ} (c : Fin d → ℝ) : capAxis c ≠ 0 := by
  intro h
  have := congrArg (fun z : Space (d+1) => z 0) h
  simp at this

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularChartRescale_eq_axis {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d+1)) :
    angularChartRescale γ c ξ = (ξ 0) • capAxis c + γ • capTransverse ξ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [angularChartRescale_succ,PiLp.add_apply,PiLp.smul_apply,
      capAxis_succ,capTransverse_succ,smul_eq_mul]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def capLinearPhase {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d+1)) : ℝ :=
  (ξ 0)*‖capAxis c‖ + γ*(inner ℝ (capAxis c) (capTransverse ξ)/‖capAxis c‖)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def capPhaseRemainder {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d+1)) : ℝ :=
  let r := (ξ 0)*‖capAxis c‖
  let q := inner ℝ (capAxis c) (capTransverse ξ)/‖capAxis c‖
  let D := ‖angularChartRescale γ c ξ‖+r
  ‖capTransverse ξ‖^2/D-q*(2*r*q+γ*‖capTransverse ξ‖^2)/D^2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem quadratic_remainder_identity (N r q b γ : ℝ)
    (hD : N+r ≠ 0) (hsq : N^2 = r^2+2*γ*r*q+γ^2*b) :
    N-r-γ*q = γ^2*(b/(N+r)-q*(2*r*q+γ*b)/(N+r)^2) := by
  field_simp
  linear_combination (N+r-γ*q)*hsq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_angularChartRescale_expansion {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d+1)) :
    ‖angularChartRescale γ c ξ‖^2 = ((ξ 0)*‖capAxis c‖)^2 +
      2*γ*((ξ 0)*‖capAxis c‖)*(inner ℝ (capAxis c) (capTransverse ξ)/‖capAxis c‖) +
      γ^2*‖capTransverse ξ‖^2 := by
  rw [angularChartRescale_eq_axis, norm_add_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,real_inner_smul_left,real_inner_smul_right,
    mul_pow,sq_abs]
  have hc : ‖capAxis c‖ ≠ 0 := norm_ne_zero_iff.mpr (capAxis_ne_zero c)
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem capPhaseRemainder_identity {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d+1)) (hξ : 0 < ξ 0) :
    ‖angularChartRescale γ c ξ‖-capLinearPhase γ c ξ = γ^2*capPhaseRemainder γ c ξ := by
  have hr : 0 < (ξ 0)*‖capAxis c‖ := mul_pos hξ (norm_pos_iff.mpr (capAxis_ne_zero c))
  have hD : ‖angularChartRescale γ c ξ‖+(ξ 0)*‖capAxis c‖ ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hr)
  simpa only [capLinearPhase,capPhaseRemainder,sub_add_eq_sub_sub] using
    quadratic_remainder_identity _ _ _ _ γ hD (norm_angularChartRescale_expansion γ c ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_capAxis (d : ℕ) : ContDiff ℝ ∞ (@capAxis d) := by
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin d → ℝ => (1 : ℝ)))
  · simpa using (contDiff_apply ℝ (fun _ => ℝ) j : ContDiff ℝ ∞ (fun c : Fin d → ℝ => c j))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_capTransverse (d : ℕ) : ContDiff ℝ ∞ (@capTransverse d) := by
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Space (d+1) => (0 : ℝ)))
  · simpa using (show ContDiff ℝ ∞ (fun ξ : Space (d+1) => ξ j.succ) by fun_prop)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0273
