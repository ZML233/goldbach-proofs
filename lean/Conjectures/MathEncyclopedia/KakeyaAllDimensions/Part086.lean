import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part068
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part072
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part074
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part075
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part076

noncomputable section WrapFile0778
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integer_frequency_count {ι J : Type*} [Fintype ι] [Fintype J]
    (m : ι → J → ℤ) (hm : Function.Injective m) {B h : ℝ}
    (hB : 0 ≤ B) (hh : 0 < h) (hh1 : h ≤ 1)
    (hbound : ∀ i j, |(m i j : ℝ)| ≤ B / h) :
    (Fintype.card ι : ℝ) * h ^ Fintype.card J ≤ (2 * B + 3) ^ Fintype.card J := by
  classical
  let N : ℕ := ⌈B / h⌉₊
  have hN (i : ι) (j : J) : -(N : ℤ) ≤ m i j ∧ m i j ≤ N := by
    have hb : |(m i j : ℝ)| ≤ (N : ℝ) := (hbound i j).trans (Nat.le_ceil _)
    obtain ⟨hl, hu⟩ := abs_le.mp hb
    constructor
    · exact_mod_cast hl
    · exact_mod_cast hu
  let enc : ι → J → Fin (2 * N + 1) := fun i j =>
    ⟨(m i j + (N : ℤ)).toNat, by have := hN i j; omega⟩
  have he : Function.Injective enc := by
    intro i k hik
    apply hm
    funext j
    have hhij := congrArg (fun f : J → Fin (2 * N + 1) => (f j).val) hik
    dsimp only [enc] at hhij
    have hi := hN i j
    have hk := hN k j
    omega
  have hc : Fintype.card ι ≤ (2 * N + 1) ^ Fintype.card J := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective enc he
  have hceil : (N : ℝ) ≤ B / h + 1 := (Nat.ceil_lt_add_one (div_nonneg hB hh.le)).le
  have hscalar : ((2 * N + 1 : ℕ) : ℝ) * h ≤ 2 * B + 3 := by
    have hmul := mul_le_mul_of_nonneg_right hceil hh.le
    have hdiv : B / h * h = B := div_mul_cancel₀ B hh.ne'
    push_cast
    nlinarith
  calc
    _ ≤ (((2 * N + 1 : ℕ) : ℝ) ^ Fintype.card J) * h ^ Fintype.card J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hh.le _)
    _ = ((((2 * N + 1 : ℕ) : ℝ) * h) ^ Fintype.card J) := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hh.le) hscalar _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finiteWave_norm_sq_le_card {d : ℕ} {ι : Type*} [Fintype ι]
    (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖finiteWave ξ a x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖a i‖ ^ 2 := by
  have h := norm_finiteWave_le ξ a x
  have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖a i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by simpa only [Finset.card_univ] using hs)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finiteWave_energy_lower {d : ℕ} {ι : Type*} [Fintype ι]
    (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) {h C : ℝ} (hh : 0 < h)
    (hcount : (Fintype.card ι : ℝ) * h ^ (d + 1) ≤ C)
    (hnorm : ∀ b < (1 : ℝ), ∃ x, b < ‖finiteWave ξ a x‖ ^ 2) :
    h ^ (d + 1) ≤ C * ∑ i, ‖a i‖ ^ 2 := by
  have hs : 1 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖a i‖ ^ 2 := by
    by_contra hc
    obtain ⟨x, hx⟩ := hnorm _ (lt_of_not_ge hc)
    exact (not_lt_of_ge (finiteWave_norm_sq_le_card ξ a x)) hx
  have hsum : 0 ≤ ∑ i, ‖a i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hs (pow_nonneg hh.le (d + 1))
  have h2 := mul_le_mul_of_nonneg_right hcount hsum
  nlinarith

end OAI.Analysis.PDE.Concentration
end
end WrapFile0778

noncomputable section WrapFile0779
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current MeasureTheory

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialCell_volume {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    volume.real (physicalSpatialCell R) = |LinearMap.det (spatialCellMap R).toLinearMap| := by
  have h := integral_sq_physicalSpatialCell R (fun _ : Fin 1 => (0 : OAI.Analysis.Calculus.Current.SpatialSpace d))
    (fun _ : Fin 1 => (0 : Option (Fin d) → ℤ))
    (Function.injective_of_subsingleton _) (fun _ => (1 : ℂ)) (by intro j i; simp)
  simpa [finiteWave, planeWave, integral_const, measureReal_restrict_apply_univ] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_angular_frequency_count {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ {ι : Type} [Fintype ι]
      (ω : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (m : ι → Option (Fin d) → ℤ),
      Function.Injective m → (∀ i, h • ω i ∈ K) →
      (∀ i j, inner ℝ (ω i) (R (EuclideanSpace.single j 1)) = (m i j : ℝ) * (2 * Real.pi) / 100) →
      (Fintype.card ι : ℝ) * h ^ (d + 1) ≤ C := by
  obtain ⟨D, hD⟩ := hK.isBounded.exists_norm_le
  let B := max D 0
  have hB : 0 ≤ B := le_max_right D 0
  let P := 100 * B / (2 * Real.pi)
  have hP : 0 ≤ P := div_nonneg (mul_nonneg (by norm_num) hB) (by positivity)
  refine ⟨(2 * P + 3) ^ (d + 1), pow_pos (by positivity) _, ?_⟩
  intro R hR h hh hh1 ι _ ω m hinj hfreq hm
  have hbound (i : ι) (j : Option (Fin d)) : |(m i j : ℝ)| ≤ P / h := by
    have hnorm : ‖h • ω i‖ ≤ B := (hD _ (hfreq i)).trans (le_max_left D 0)
    have hi : |inner ℝ (h • ω i) (R (EuclideanSpace.single j 1))| ≤ B :=
      (abs_real_inner_le_norm _ _).trans (by
        calc
          _ ≤ ‖h • ω i‖ * 1 := mul_le_mul_of_nonneg_left (hR j) (norm_nonneg _)
          _ ≤ B := by simpa using hnorm)
    have hp : 0 < 2 * Real.pi := by positivity
    rw [real_inner_smul_left, hm] at hi
    simp only [abs_mul, abs_div, abs_of_pos hh, abs_of_pos hp,
      abs_of_pos (by norm_num : (0 : ℝ) < 100)] at hi
    apply (le_div_iff₀ hh).mpr
    apply (le_div_iff₀ hp).mpr
    nlinarith
  simpa only [Fintype.card_option, Fintype.card_fin] using
    integer_frequency_count m hinj hP hh hh1 hbound

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_angular_energy_lower {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ {ι : Type} [Fintype ι]
      (ω : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (m : ι → Option (Fin d) → ℤ) (a : ι → ℂ),
      Function.Injective m → (∀ i, h • ω i ∈ K) →
      (∀ i j, inner ℝ (ω i) (R (EuclideanSpace.single j 1)) = (m i j : ℝ) * (2 * Real.pi) / 100) →
      (∀ b < (1 : ℝ), ∃ x, b < ‖finiteWave (fun i => (2 * Real.pi)⁻¹ • ω i) a x‖ ^ 2) →
      volume.real (physicalSpatialCell R) * h ^ (d + 1) ≤
        C * ∫ x in physicalSpatialCell R, ‖finiteWave (fun i => (2 * Real.pi)⁻¹ • ω i) a x‖ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := compact_angular_frequency_count hK
  refine ⟨C, hC, ?_⟩
  intro R hR h hh hh1 ι _ ω m a hinj hfreq hm hnorm
  have he := finiteWave_energy_lower (fun i => (2 * Real.pi)⁻¹ • ω i) a hh
    (hc R hR h hh hh1 ω m hinj hfreq hm) hnorm
  have hcycles (i : ι) (j : Option (Fin d)) :
      inner ℝ ((2 * Real.pi)⁻¹ • ω i) (R (EuclideanSpace.single j 1)) = (m i j : ℝ) / 100 := by
    rw [real_inner_smul_left, hm]
    field_simp
  rw [integral_sq_physicalSpatialCell R _ m hinj a hcycles, physicalSpatialCell_volume]
  convert mul_le_mul_of_nonneg_left he (abs_nonneg (LinearMap.det (spatialCellMap R).toLinearMap)) using 1 ; ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0779

noncomputable section WrapFile0224
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_bochnerRiesz_unit (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p δ : ℝ} (hp : 2 ≤ p) (hδ : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) (ENNReal.ofReal p) volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (le_max_left _ _) hδ
  let ε : ℝ := (δ - OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hgap : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε < δ := by dsimp [ε]; linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  obtain ⟨χ, hχ, hc, hzero, hone, _⟩ := exists_annular_cutoff (n := n)
    (a := 1 / 4) (b := 1 / 2) (c := 2) (d := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, L, hL, hmax⟩ := localSmoothing_maximalShellCycles hls hn
    (dyadicPowerProfile δ) (hasCompactSupport_dyadicPowerProfile δ) hp hε
  obtain ⟨J₀, hJ₀⟩ := pow_unbounded_of_one_lt L (by norm_num : (1 : ℝ) < 2)
  let J : ℕ := J₀ + 2
  have hJ : 2 ≤ J := by dsimp [J]; omega
  have hlarge (j : ℕ) : L ≤ (2 : ℝ) ^ (J + j) := by
    exact hJ₀.le.trans (pow_le_pow_right₀ (by norm_num) (by dsimp [J]; omega))
  obtain ⟨K, hK, hkernel⟩ := exists_angularInverse_kernel_bound
    (contDiff_brExteriorSymbol δ hχ hzero) (hasCompactSupport_brExteriorSymbol δ hc)
  obtain ⟨B, hB, hinterior⟩ := exists_angularInverse_kernel_bound
    (contDiff_brInteriorSymbol hδ0 hJ) (hasCompactSupport_brInteriorSymbol hδ0 J)
  let G : ℝ := (1 - (2 : ℝ) ^ ((OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) - δ))⁻¹
  have hG : 0 < G := dyadic_rpow_sum_constant_pos hgap
  refine ⟨B + (K * C₀) * G, by positivity, ?_⟩
  intro f
  have hfinite (N : ℕ) : eLpNorm (brInteriorCycles δ (J + N) f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (B + (K * C₀) * G) * eLpNorm f (ENNReal.ofReal p) volume := by
    rw [brInteriorCycles_finite_partition hδ0 hJ hχ hc hzero hone N f]
    apply finite_dyadic_eLpNorm_bound volume (brInteriorCycles δ J f)
      (fun j x ↦ Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brShellPacket δ χ (J + j) f x)
      hp1 (mul_nonneg hK.le hC₀.le) hB.le hgap J N (eLpNorm f (ENNReal.ofReal p) volume)
    · exact (eLpNorm_brInteriorCycles_le hδ0 hJ f hp1 ENNReal.ofReal_ne_top).trans
        (mul_le_mul' hinterior le_rfl)
    · intro j
      exact eLpNorm_weighted_brShellPacket_le hχ hc hzero hK.le hC₀.le hkernel
        (J + j) f hp1 ENNReal.ofReal_ne_top (hmax _ (hlarge j) f).2
  have H : eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (B + (K * C₀) * G) * eLpNorm f (ENNReal.ofReal p) volume :=
    eLpNorm_le_of_tendsto_pointwise volume
      (fun N ↦ (continuous_brInteriorCycles hδ0 (show 2 ≤ J + N by omega) f).aestronglyMeasurable)
      (continuous_bochnerRiesz_schwartz hδ0.le 1 f).aestronglyMeasurable
      (tendsto_brInteriorCycles hδ0 hJ f) (by linarith) hfinite
  exact ⟨H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top), H⟩

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0224

noncomputable section WrapFile0225
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_bochnerRiesz_ge_two (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p δ : ℝ} (hp : 2 ≤ p) (hδ : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hunit⟩ := localSmoothing_bochnerRiesz_unit hls hn hp hδ
  refine ⟨C, hC, ?_⟩
  intro R hR f
  have H := bochnerRiesz_uniform_radius_of_unit (fun g ↦ (hunit g).2) hR f
  exact ⟨H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top), H⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszIndex_ofReal_ge_two (n : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p) = OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p := by
  have hp0 : 0 ≤ p := by linarith
  have hi : p⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0, abs_of_nonpos (by linarith), max_comm 0]
  congr 1
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_bochnerRiesz_strict_ge_two (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ⊤) {δ : ℝ}
    (hδ : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  have hpR : 2 ≤ p.toReal := by
    have H := ENNReal.toReal_mono hpt hp
    norm_num at H
    exact H
  have he : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpt
  have hδR : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p.toReal < δ := by
    rw [← bochnerRieszIndex_ofReal_ge_two n hpR, he]
    exact hδ
  simpa only [he] using localSmoothing_bochnerRiesz_ge_two hls hn hpR hδR

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0225

noncomputable section WrapFile1643
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthRegFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthRegFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthRegSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthRegSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthRegThirdGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthRegThirdSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthRegFourthGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthRegFourthSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem BanachPathLimit.contDiffOn_four_closed
    (hn : 1 ≤ n) {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β t : ℝ}
    {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩD β s t)
    (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {α C₃ C₄ M₀ M₁ M₂ M₃ M₄ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (h₀ : ∀ j x, r x ≤ 0 → ‖B₀ x+(s j).u x‖ ≤ M₀)
    (h₁ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fun y => B₀ y+(s j).u y) x‖ ≤ M₁)
    (h₂ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)) x‖ ≤ M₂)
    (h₃ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y))) x‖ ≤ M₃)
    (h₄ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)))) x‖ ≤ M₄)
    (hholder₃ : ∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z))) y‖ ≤ C₃*dist x y^α)
    (hholder₄ : ∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z)))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z)))) y‖ ≤ C₄*dist x y^α) :
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0} := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨T, _, hT⟩ := L.exists_closed_third_derivative hn hr
    (hB₀.of_le (by norm_num)) hreg hα hM₁ hM₂ hM₃ h₀ h₁ h₂ h₃ hholder₃
  obtain ⟨hv, Q, _, hQ⟩ := L.exists_closed_fourth_derivative hn hr hB₀ hreg
    hα hM₁ hM₂ hM₃ hM₄ h₀ h₁ h₂ h₃ h₄ hholder₄
  exact OAI.Analysis.PDE.Dirichlet.C2Holder.contDiffOn_four_closed_of_traces hr hreg L.value hv
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) (OAI.Analysis.Normed.Function.Holder.HolderMap.value Q) hT hQ

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1643

noncomputable section WrapFile0223
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_brInteriorCycles_uniform (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p δ : ℝ} (hp : 2 ≤ p) (hδ : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < δ) :
    ∃ J : ℕ, 2 ≤ J ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (brInteriorCycles δ (J + N) f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (le_max_left _ _) hδ
  let ε : ℝ := (δ - OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hgap : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε < δ := by dsimp [ε]; linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  obtain ⟨χ, hχ, hc, hzero, hone, _⟩ := exists_annular_cutoff (n := n)
    (a := 1 / 4) (b := 1 / 2) (c := 2) (d := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, L, hL, hmax⟩ := localSmoothing_maximalShellCycles hls hn
    (dyadicPowerProfile δ) (hasCompactSupport_dyadicPowerProfile δ) hp hε
  obtain ⟨J₀, hJ₀⟩ := pow_unbounded_of_one_lt L (by norm_num : (1 : ℝ) < 2)
  let J : ℕ := J₀ + 2
  have hJ : 2 ≤ J := by dsimp [J]; omega
  have hlarge (j : ℕ) : L ≤ (2 : ℝ) ^ (J + j) := by
    exact hJ₀.le.trans (pow_le_pow_right₀ (by norm_num) (by dsimp [J]; omega))
  obtain ⟨K, hK, hkernel⟩ := exists_angularInverse_kernel_bound
    (contDiff_brExteriorSymbol δ hχ hzero) (hasCompactSupport_brExteriorSymbol δ hc)
  obtain ⟨B, hB, hinterior⟩ := exists_angularInverse_kernel_bound
    (contDiff_brInteriorSymbol hδ0 hJ) (hasCompactSupport_brInteriorSymbol hδ0 J)
  let G : ℝ := (1 - (2 : ℝ) ^ ((OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) - δ))⁻¹
  have hG : 0 < G := dyadic_rpow_sum_constant_pos hgap
  refine ⟨J, hJ, B + (K * C₀) * G, by positivity, ?_⟩
  intro N f
  rw [brInteriorCycles_finite_partition hδ0 hJ hχ hc hzero hone N f]
  apply finite_dyadic_eLpNorm_bound volume (brInteriorCycles δ J f)
    (fun j x ↦ Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brShellPacket δ χ (J + j) f x)
    hp1 (mul_nonneg hK.le hC₀.le) hB.le hgap J N (eLpNorm f (ENNReal.ofReal p) volume)
  · exact (eLpNorm_brInteriorCycles_le hδ0 hJ f hp1 ENNReal.ofReal_ne_top).trans
      (mul_le_mul' hinterior le_rfl)
  · intro j
    exact eLpNorm_weighted_brShellPacket_le hχ hc hzero hK.le hC₀.le hkernel
      (J + j) f hp1 ENNReal.ofReal_ne_top (hmax _ (hlarge j) f).2

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0223

noncomputable section WrapFile1917
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_slice_right_at {f : Z × E → F} {t : Z} {x : E}
    (hf : DifferentiableAt ℝ f (t, x)) :
    fderiv ℝ (fun y ↦ f (t, y)) x =
      (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ Z E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact (hf.hasFDerivAt.comp x hi).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_slice_fderiv {f : Z × E → F} {I : Set Z}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (fun p : Z × E ↦ fderiv ℝ (fun y ↦ f (p.1, y)) p.2)
      {p | p.1 ∈ I} := by
  have hopen : IsOpen {p : Z × E | p.1 ∈ I} := hI.preimage continuous_fst
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) {p | p.1 ∈ I} :=
    hf.fderiv_of_isOpen hopen (by simp)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact ParameterDeformation.fderiv_slice_right_at ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by simp))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def inverseFamily (Φ : Z × E → E) (t : Z) (x : E) : E :=
  Function.invFun (fun y ↦ Φ (t, y)) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def inverseJacobian (Φ : Z × E → E) (p : Z × E) : E →L[ℝ] E :=
  fderiv ℝ (ParameterDeformation.inverseFamily Φ p.1) (Φ p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def inverseHessian (Φ : Z × E → E) (p : Z × E) : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ (ParameterDeformation.inverseFamily Φ p.1)) (Φ p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_inverseJacobian {Φ : Z × E → E} {I : Set Z}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : Z × E ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (ParameterDeformation.inverseJacobian Φ) {p | p.1 ∈ I} := by
  exact (ParameterDeformation.contDiffOn_slice_fderiv hI hi).comp (contDiff_fst.prodMk hΦ).contDiffOn
    (fun p hp ↦ hp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_inverseHessian {Φ : Z × E → E} {I : Set Z}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : Z × E ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (ParameterDeformation.inverseHessian Φ) {p | p.1 ∈ I} := by
  exact (ParameterDeformation.contDiffOn_slice_fderiv hI (ParameterDeformation.contDiffOn_slice_fderiv hI hi)).comp
    (contDiff_fst.prodMk hΦ).contDiffOn (fun p hp ↦ hp)

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseFamily_equivariant {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.inverseFamily Φ t (x + v) = ParameterDeformation.inverseFamily Φ t x + v := by
  apply hb.injective
  change Φ (t, ParameterDeformation.inverseFamily Φ t (x + v)) = Φ (t, ParameterDeformation.inverseFamily Φ t x + v)
  rw [hp]
  exact (Function.invFun_eq (hb.surjective (x + v))).trans
    (congrArg (fun y ↦ y + v) (Function.invFun_eq (hb.surjective x))).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_equivariant {f : E → F} (v : E) (w : F)
    (hp : ∀ x, f (x + v) = f x + w) (x : E) :
    fderiv ℝ f (x + v) = fderiv ℝ f x := by
  have he : (fun y ↦ f (y + v)) = fun y ↦ f y + w := funext hp
  calc
    _ = fderiv ℝ (fun y ↦ f (y + v)) x := (fderiv_comp_add_right v).symm
    _ = fderiv ℝ (fun y ↦ f y + w) x := by rw [he]
    _ = _ := fderiv_add_const w

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseJacobian_periodic {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.inverseJacobian Φ (t, x + v) = ParameterDeformation.inverseJacobian Φ (t, x) := by
  change fderiv ℝ (ParameterDeformation.inverseFamily Φ t) (Φ (t, x + v)) = _
  rw [hp]
  exact ParameterDeformation.fderiv_equivariant v v (ParameterDeformation.inverseFamily_equivariant t hb v hp) _

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseHessian_periodic {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.inverseHessian Φ (t, x + v) = ParameterDeformation.inverseHessian Φ (t, x) := by
  change fderiv ℝ (fderiv ℝ (ParameterDeformation.inverseFamily Φ t)) (Φ (t, x + v)) = _
  rw [hp]
  apply ParameterDeformation.fderiv_equivariant v 0
  intro y
  rw [add_zero]
  exact ParameterDeformation.fderiv_equivariant v v (ParameterDeformation.inverseFamily_equivariant t hb v hp) y

omit [NormedSpace ℝ Z] [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseFamily_zero {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) :
    ParameterDeformation.inverseFamily Φ 0 = id := by
  funext x
  change ParameterDeformation.inverseFamily Φ 0 x = x
  have he : Φ (0, ParameterDeformation.inverseFamily Φ 0 x) = x :=
    Function.invFun_eq (show ∃ y, Φ (0, y) = x from ⟨x, hzero x⟩)
  exact (hzero (ParameterDeformation.inverseFamily Φ 0 x)).symm.trans he

omit [NormedSpace ℝ Z] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseJacobian_zero {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    ParameterDeformation.inverseJacobian Φ (0, x) = ContinuousLinearMap.id ℝ E := by
  change fderiv ℝ (ParameterDeformation.inverseFamily Φ 0) (Φ (0, x)) = _
  rw [ParameterDeformation.inverseFamily_zero hzero, fderiv_id]

omit [NormedSpace ℝ Z] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseHessian_zero {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    ParameterDeformation.inverseHessian Φ (0, x) = 0 := by
  change fderiv ℝ (fderiv ℝ (ParameterDeformation.inverseFamily Φ 0)) (Φ (0, x)) = 0
  rw [ParameterDeformation.inverseFamily_zero hzero]
  have he : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E := by
    funext y
    exact fderiv_id
  rw [he, fderiv_const_apply]

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseFamily_preserves_level {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (r : E → ℝ)
    (hr : ∀ x, r (Φ (t, x)) = r x) (x : E) :
    r (ParameterDeformation.inverseFamily Φ t x) = r x := by
  have he := Function.invFun_eq (hb.surjective x)
  calc
    r (ParameterDeformation.inverseFamily Φ t x) = r (Φ (t, ParameterDeformation.inverseFamily Φ t x)) := (hr _).symm
    _ = r x := congrArg r he

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1917

noncomputable section WrapFile2015
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set
open scoped ContDiff

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def composeInverseCurvature
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E)
    (J : E →L[ℝ] E) (K : E →L[ℝ] E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E E E).flip J).comp (B.comp J) +
    ((ContinuousLinearMap.compL ℝ E E E) A).comp K

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem composeInverseCurvature_apply
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E)
    (J : E →L[ℝ] E) (K : E →L[ℝ] E →L[ℝ] E) (v w : E) :
    composeInverseCurvature A B J K v w = B (J v) (J w) + A (K v w) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_composeInverseCurvature {S : Set Y} {q : ℕ∞ω}
    {A J : Y → E →L[ℝ] E} {B K : Y → E →L[ℝ] E →L[ℝ] E}
    (hA : ContDiffOn ℝ q A S) (hB : ContDiffOn ℝ q B S)
    (hJ : ContDiffOn ℝ q J S) (hK : ContDiffOn ℝ q K S) :
    ContDiffOn ℝ q (fun p => composeInverseCurvature (A p) (B p) (J p) (K p)) S := by
  have hleft := (ContinuousLinearMap.compL ℝ E E E).flip.contDiff.comp_contDiffOn hJ
  have hright := hB.clm_comp hJ
  have hpost := (ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn hA
  exact (hleft.clm_comp hright).add (hpost.clm_comp hK)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_comp_eq_composeInverseCurvature
    {f g : E → E} {x : E} (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (fun y => f (g y))) x =
      composeInverseCurvature (fderiv ℝ f (g x)) (fderiv ℝ (fderiv ℝ f) (g x))
        (fderiv ℝ g x) (fderiv ℝ (fderiv ℝ g) x) := by
  ext v w
  exact OAI.Analysis.PDE.Elliptic.second_fderiv_comp hf hg v w

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2015

noncomputable section WrapFile0527
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set MeasureTheory OAI.Analysis.PDE.Concentration
open scoped ComplexConjugate

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance finiteFourierCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance finiteFourierCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance finiteFourierCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mFourierCoeff_torusIndexedWave {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (a : ι → ℂ) (k : D → ℤ) :
    UnitAddTorus.mFourierCoeff (OAI.Analysis.PDE.Concentration.torusIndexedWave m a) k =
      ∑ i, if m i = k then a i else 0 := by
  classical
  have hi : UnitAddTorus.mFourierCoeff (OAI.Analysis.PDE.Concentration.torusIndexedWave m a) k =
      inner ℂ (UnitAddTorus.mFourierLp 2 k)
        (ContinuousMap.toLp 2 volume ℂ (OAI.Analysis.PDE.Concentration.torusIndexedWave m a)) := by
    rw [ContinuousMap.inner_toLp]
    simp only [UnitAddTorus.mFourierCoeff, ← UnitAddTorus.mFourier_neg, smul_eq_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [hi]
  simp only [OAI.Analysis.PDE.Concentration.torusIndexedWave, map_sum, map_smul, inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier]
  by_cases he : m i = k
  · simp [he]
  · simp [he, Ne.symm he]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mFourierCoeff_torusIndexedWave_at {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (hm : Function.Injective m) (a : ι → ℂ) (i : ι) :
    UnitAddTorus.mFourierCoeff (OAI.Analysis.PDE.Concentration.torusIndexedWave m a) (m i) = a i := by
  classical
  rw [mFourierCoeff_torusIndexedWave]
  simp [hm.eq_iff]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mFourierCoeff_torusIndexedWave_off {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (a : ι → ℂ) (k : D → ℤ) (hk : k ∉ Set.range m) :
    UnitAddTorus.mFourierCoeff (OAI.Analysis.PDE.Concentration.torusIndexedWave m a) k = 0 := by
  rw [mFourierCoeff_torusIndexedWave]
  apply Finset.sum_eq_zero
  intro i hi
  exact ite_eq_right (fun h => hk ⟨i, h⟩)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicHalfWave_torusIndexedWave {n : ℕ} {ι : Type*} [Fintype ι]
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h t : ℝ)
    (m : ι → Fin n → ℤ) (hm : Function.Injective m) (a : ι → ℂ)
    (x : UnitAddTorus (Fin n)) :
    periodicHalfWave φ h t (OAI.Analysis.PDE.Concentration.torusIndexedWave m a) x =
      ∑ i, periodicSymbol φ h t (m i) * a i * UnitAddTorus.mFourier (m i) x := by
  classical
  unfold periodicHalfWave
  rw [tsum_eq_sum (s := Finset.univ.image m)]
  · rw [Finset.sum_image (fun i _ j _ hij => hm hij)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mFourierCoeff_torusIndexedWave_at m hm]
  · intro k hk
    have hoff : k ∉ Set.range m := by simpa using hk
    rw [mFourierCoeff_torusIndexedWave_off m a k hoff]
    simp

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0527

noncomputable section WrapFile0823
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set MeasureTheory OAI.Analysis.PDE.Concentration

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance spectralPolynomialCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance spectralPolynomialCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance spectralPolynomialCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spectralTorusPolynomial {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    C(UnitAddTorus (Fin n), ℂ) :=
  OAI.Analysis.PDE.Concentration.torusIndexedWave (fun k : s => k.val)
    (fun k => φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicHalfWave_eq_finite_sum {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) (t : ℝ) (x : UnitAddTorus (Fin n)) :
    periodicHalfWave φ h t f x =
      ∑ k : s, Complex.exp (-Complex.I * ((t * ‖periodicFrequency k.val‖ : ℝ) : ℂ)) *
        (φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val) *
          UnitAddTorus.mFourier k.val x := by
  rw [Finset.sum_coe_sort s (fun k : Fin n → ℤ =>
    Complex.exp (-Complex.I * ((t * ‖periodicFrequency k‖ : ℝ) : ℂ)) *
      (φ (h • periodicFrequency k) * UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourier k x)]
  unfold periodicHalfWave
  rw [tsum_eq_sum (s := s)]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [periodicSymbol]
    ring
  · intro k hk
    simp [periodicSymbol, hs k hk]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicHalfWave_zero_eq_spectralTorusPolynomial {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • periodicFrequency k) = 0) (f : UnitAddTorus (Fin n) → ℂ) :
    periodicHalfWave φ h 0 f = spectralTorusPolynomial s φ h f := by
  funext x
  rw [periodicHalfWave_eq_finite_sum s φ h hs]
  simp [spectralTorusPolynomial, OAI.Analysis.PDE.Concentration.torusIndexedWave]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicHalfWave_eq_evolve_spectralTorusPolynomial {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) (t : ℝ) (x : UnitAddTorus (Fin n)) :
    periodicHalfWave φ h t f x =
      periodicHalfWave (fun _ => 1) h t (spectralTorusPolynomial s φ h f) x := by
  rw [periodicHalfWave_eq_finite_sum s φ h hs]
  unfold spectralTorusPolynomial
  rw [periodicHalfWave_torusIndexedWave _ h t _ Subtype.val_injective]
  simp only [periodicSymbol, mul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option maxRecDepth 8000 in
theorem exists_spectral_index_set {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) :
    ∃ s : Finset (Fin n → ℤ),
      (∀ k ∈ s, φ (h • periodicFrequency k) ≠ 0) ∧
      (∀ k ∉ s, φ (h • periodicFrequency k) = 0) := by
  classical
  have hf : (Function.support (fun k => φ (h • periodicFrequency k))).Finite := by
    simpa only [periodicFrequency, smul_smul] using
      finite_support_lattice_sample hφ (show 0 < h * (2 * Real.pi / 100) by positivity)
  refine ⟨hf.toFinset, ?_, ?_⟩
  · intro k hk
    exact hf.mem_toFinset.mp hk
  · intro k hk
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0823
