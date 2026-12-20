import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LeftRightNhds
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part033
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part034
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part035
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part036
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part037
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part038
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part039
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part040

noncomputable section WrapFile0362
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory
open scoped ComplexConjugate ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def torusFiniteWave {D : Type*} [Fintype D] (s : Finset (D → ℤ)) (a : (D → ℤ) → ℂ) :
    C(UnitAddTorus D, ℂ) := ∑ k ∈ s, a k • UnitAddTorus.mFourier k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_sq_torusFiniteWave {D : Type*} [Fintype D]
    (s : Finset (D → ℤ)) (a : (D → ℤ) → ℂ) :
    (∫ x, ‖torusFiniteWave s a x‖ ^ 2) = ∑ k ∈ s, ‖a k‖ ^ 2 := by
  let f := torusFiniteWave s a
  have hf : Integrable (fun x => f x * conj (f x)) := by
    exact (f.continuous.mul f.continuous.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : inner ℂ (ContinuousMap.toLp 2 volume ℂ f) (ContinuousMap.toLp 2 volume ℂ f) =
      ∑ k ∈ s, conj (a k) * a k := by
    simpa only [f, torusFiniteWave, map_sum, map_smul] using
      UnitAddTorus.orthonormal_mFourier.inner_sum a a s
  rw [ContinuousMap.inner_toLp] at he
  have hr := congrArg (RCLike.re : ℂ → ℝ) he
  rw [← integral_re hf] at hr
  have hre (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa only [Complex.mul_conj, Complex.ofReal_re, RCLike.re_to_complex, map_sum,
    Complex.normSq_eq_norm_sq, hre] using hr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem torusFiniteMultiplier_L2 {D : Type*} [Fintype D]
    (s : Finset (D → ℤ)) (a b : (D → ℤ) → ℂ) {B : ℝ} (_ : 0 ≤ B)
    (hb : ∀ k ∈ s, ‖b k‖ ≤ B) :
    (∫ x, ‖torusFiniteWave s (fun k => b k * a k) x‖ ^ 2) ≤
      B ^ 2 * ∫ x, ‖torusFiniteWave s a x‖ ^ 2 := by
  rw [integral_sq_torusFiniteWave, integral_sq_torusFiniteWave, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb k hk) 2) (sq_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianForwardSymbol_sup {d : ℕ} (j : Fin 2)
    {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {χ : TransverseSpace d → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → ∀ η,
        ‖gaussianForwardSymbol j ρ χ h L W η‖ ≤
          C * (h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2) := by
  obtain ⟨C, hC, hc⟩ := gaussianForwardSymbol_jets j hρ hcρ hχ hcχ hpos w₀ 0
  refine ⟨C, hC, ?_⟩
  intro W hW h hh L hL η
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, zero_sub] using
    hc W hW h hh L hL 0 (le_refl 0) η

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianTorus_L2 {d : ℕ} (j : Fin 2)
    {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {χ : TransverseSpace d → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L →
      ∀ (s : Finset (Option (Fin d) → ℤ)) (a : (Option (Fin d) → ℤ) → ℂ)
        (η : (Option (Fin d) → ℤ) → OAI.Analysis.Calculus.Current.SpatialSpace d),
      (∫ x, ‖torusFiniteWave s (fun k => gaussianForwardSymbol j ρ χ h L W (η k) * a k) x‖ ^ 2) ≤
        (C * (h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) ^ 2 *
          ∫ x, ‖torusFiniteWave s a x‖ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := gaussianForwardSymbol_sup j hρ hcρ hχ hcχ hpos w₀
  refine ⟨C, hC, ?_⟩
  intro W hW h hh L hL s a η
  exact torusFiniteMultiplier_L2 s a _ (by positivity) (fun k _ => hc W hW h hh L hL (η k))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0362

noncomputable section WrapFile1040
open Set Filter
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_deriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    deriv (deriv (fun t : ℝ ↦ f (x + t • v))) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    intro t
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using (hline 0).continuousAt.tendsto
  have hnear := ht.eventually (hf.eventually (by norm_num))
  have heq : deriv (fun t : ℝ ↦ f (x + t • v)) =ᶠ[𝓝 0]
      fun t ↦ fderiv ℝ f (x + t • v) v := by
    filter_upwards [hnear] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  rw [heq.deriv_eq]
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := hline 0
  have hD' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hD.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • v))
      (fderiv ℝ (fderiv ℝ f) x v) 0 := by
    exact hD'.comp_hasDerivAt 0 hl
  simpa only [zero_smul, add_zero, add_zero, map_zero] using
    (hcomp.clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_log_second_directional_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    {K : Set E} (hK : IsCompact K) (hpos : ∀ x ∈ K, 0 < F x) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ K, ∀ v : E,
      -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 := by
  have hloc : ∀ x ∈ K, ContDiffAt ℝ 2 (fun z ↦ Real.log (F z)) x := by
    intro x hx
    exact hF.contDiffAt.log (hpos x hx).ne'
  have hc : ContinuousOn (fun x ↦ ‖fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x‖) K := by
    intro x hx
    exact (((hloc x hx).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.norm.continuousWithinAt
  obtain ⟨D, hD⟩ := hK.bddAbove_image hc
  let L := max D 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro x hx v
  rw [second_deriv_line (hloc x hx)]
  have hb : ‖fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x‖ ≤ L :=
    (hD (mem_image_of_mem _ hx)).trans (by dsimp [L]; linarith [le_max_left D 0])
  have h := (bilinear_abs_le (fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x) v v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg v)) (norm_nonneg v))
  have hlow := (neg_abs_le (fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x v v))
  nlinarith

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1040

noncomputable section WrapFile1041
open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_log_first_derivative_bound_lattice
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) (hFper : LatticePeriodic e lat F)
    (hpos : ∀ x, r x ≤ 0 → 0 < F x) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, r x ≤ 0 → ‖fderiv ℝ (fun z ↦ Real.log (F z)) x‖ ≤ L := by
  have hc : ContinuousOn (fun x ↦ fderiv ℝ (fun z ↦ Real.log (F z)) x)
      {x | r x ≤ 0} := by
    intro x hx
    exact ((hF.contDiffAt.log (hpos x hx).ne').fderiv_right
      (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  exact exists_lattice_norm_bound e lat hC hr hrper hbounded hc
    (hFper.comp Real.log).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_log_second_directional_bound_lattice
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) (hFper : LatticePeriodic e lat F)
    (hpos : ∀ x, r x ≤ 0 → 0 < F x) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, r x ≤ 0 → ∀ v : E,
      -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 := by
  have hloc : ∀ x, r x ≤ 0 → ContDiffAt ℝ 2 (fun z ↦ Real.log (F z)) x :=
    fun x hx ↦ hF.contDiffAt.log (hpos x hx).ne'
  have hc : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x)
      {x | r x ≤ 0} := by
    intro x hx
    exact (((hloc x hx).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨L, hL, hbound⟩ := exists_lattice_norm_bound e lat hC hr hrper hbounded hc
    (hFper.comp Real.log).fderiv.fderiv
  refine ⟨L, hL, ?_⟩
  intro x hx v
  rw [second_deriv_line (hloc x hx)]
  have h := (bilinear_abs_le (fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x) v v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound x hx)
      (norm_nonneg v)) (norm_nonneg v))
  have hlow := neg_abs_le (fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x v v)
  nlinarith

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1041

noncomputable section WrapFile1043
open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def densityPath (F₀ F₁ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (1 - t) * F₀ x + t * F₁ x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_densityPath {F₀ F₁ : E → ℝ}
    (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁) (t : ℝ) :
    ContDiff ℝ 2 (densityPath F₀ F₁ t) :=
  (contDiff_const.mul h₀).add (contDiff_const.mul h₁)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_densityPath_joint {F₀ F₁ : E → ℝ}
    (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁) :
    ContDiff ℝ 2 (fun p : ℝ × E ↦ densityPath F₀ F₁ p.1 p.2) :=
  ((contDiff_const.sub contDiff_fst).mul (h₀.comp contDiff_snd)).add
    (contDiff_fst.mul (h₁.comp contDiff_snd))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem densityPath_pos {F₀ F₁ : E → ℝ} {x : E} {t : ℝ}
    (h₀ : 0 < F₀ x) (h₁ : 0 < F₁ x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < densityPath F₀ F₁ t x := by
  dsimp [densityPath]
  by_cases h : t = 1
  · simpa [h] using h₁
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 h)) h₀) (mul_nonneg ht.1 h₁.le)

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem densityPath_periodic (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {F₀ F₁ : E → ℝ} (h₀ : LatticePeriodic e lat F₀) (h₁ : LatticePeriodic e lat F₁)
    (t : ℝ) : LatticePeriodic e lat (densityPath F₀ F₁ t) := by
  unfold densityPath
  exact (h₀.smul (1 - t)).add (h₁.smul t)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem densityPath_uniform_bounds_lattice
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    {F₀ F₁ : E → ℝ} (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ m U L : ℝ, 0 < m ∧ 0 < U ∧ 0 < L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, r x ≤ 0 →
      m ≤ densityPath F₀ F₁ t x ∧ densityPath F₀ F₁ t x ≤ U ∧
      ‖fderiv ℝ (densityPath F₀ F₁ t) x‖ ≤ L := by
  obtain ⟨m₀, hm₀, hmin₀⟩ := exists_lattice_positive_lower e lat hK hr hrper hbounded hne
    h₀.continuous.continuousOn hp₀ hpos₀
  obtain ⟨m₁, hm₁, hmin₁⟩ := exists_lattice_positive_lower e lat hK hr hrper hbounded hne
    h₁.continuous.continuousOn hp₁ hpos₁
  obtain ⟨U₀, hU₀, hmax₀⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    h₀.continuous.continuousOn hp₀
  obtain ⟨U₁, hU₁, hmax₁⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    h₁.continuous.continuousOn hp₁
  obtain ⟨L₀, hL₀, hD₀⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    (h₀.fderiv_right (m := 1) (by norm_num)).continuous.continuousOn hp₀.fderiv
  obtain ⟨L₁, hL₁, hD₁⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    (h₁.fderiv_right (m := 1) (by norm_num)).continuous.continuousOn hp₁.fderiv
  refine ⟨min m₀ m₁, U₀ + U₁, L₀ + L₁, lt_min hm₀ hm₁, by positivity, by positivity, ?_⟩
  intro t ht x hx
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hl₀ := (min_le_left m₀ m₁).trans (hmin₀ x hx)
  have hl₁ := (min_le_right m₀ m₁).trans (hmin₁ x hx)
  have hu₀ : F₀ x ≤ U₀ := (le_abs_self _).trans (hmax₀ x hx)
  have hu₁ : F₁ x ≤ U₁ := (le_abs_self _).trans (hmax₁ x hx)
  refine ⟨?_, ?_, ?_⟩
  · dsimp [densityPath]
    nlinarith [mul_le_mul_of_nonneg_left hl₀ ht', mul_le_mul_of_nonneg_left hl₁ ht.1]
  · dsimp [densityPath]
    nlinarith [mul_le_mul_of_nonneg_left hu₀ ht', mul_le_mul_of_nonneg_left hu₁ ht.1,
      mul_nonneg ht.1 hU₀.le, mul_nonneg ht' hU₁.le]
  · have hd := (((h₀.differentiable (by norm_num) x).hasFDerivAt.const_smul (1 - t)).add
        ((h₁.differentiable (by norm_num) x).hasFDerivAt.const_smul t)).fderiv
    change fderiv ℝ (densityPath F₀ F₁ t) x = _ at hd
    rw [hd]
    calc
      _ ≤ ‖(1 - t) • fderiv ℝ F₀ x‖ + ‖t • fderiv ℝ F₁ x‖ := norm_add_le _ _
      _ = (1 - t) * ‖fderiv ℝ F₀ x‖ + t * ‖fderiv ℝ F₁ x‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht', abs_of_nonneg ht.1]
      _ ≤ (1 - t) * L₀ + t * L₁ := add_le_add
        (mul_le_mul_of_nonneg_left (hD₀ x hx) ht') (mul_le_mul_of_nonneg_left (hD₁ x hx) ht.1)
      _ ≤ L₀ + L₁ := by nlinarith [mul_nonneg ht.1 hL₀.le, mul_nonneg ht' hL₁.le]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem densityPath_uniform_log_second_lattice
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {F₀ F₁ : E → ℝ} (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, r x ≤ 0 → ∀ v : E,
      -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun s : ℝ ↦
        Real.log (densityPath F₀ F₁ t (x + s • v)))) 0 := by
  let C := latticeSublevelCell e lat K r
  have hC : IsCompact C := isCompact_latticeSublevelCell e lat hK hr
  let G : ℝ × E → ℝ := fun p ↦ densityPath F₀ F₁ p.1 p.2
  have hG : ContDiff ℝ 2 G := contDiff_densityPath_joint h₀ h₁
  obtain ⟨L, hL, hbound⟩ := exists_log_second_directional_bound hG
    (isCompact_Icc.prod hC : IsCompact (Icc (0 : ℝ) 1 ×ˢ C))
    (fun p hp ↦ densityPath_pos (hpos₀ p.2 hp.2.2) (hpos₁ p.2 hp.2.2) hp.1)
  refine ⟨L, hL, ?_⟩
  intro t ht x hx v
  let y := latticeRepresentative e lat x
  have hy : y ∈ C := latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hraw := hbound (t, y) ⟨ht, hy⟩ (0, v)
  have hres : -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun s : ℝ ↦
      Real.log (densityPath F₀ F₁ t (y + s • v)))) 0 := by
    simpa [G, Prod.norm_def, max_eq_right (norm_nonneg v)] using hraw
  have hp := densityPath_periodic e lat hp₀ hp₁ t
  have hloc (z) (hz : r z ≤ 0) :
      ContDiffAt ℝ 2 (fun w ↦ Real.log (densityPath F₀ F₁ t w)) z :=
    (contDiff_densityPath h₀ h₁ t).contDiffAt.log
      (densityPath_pos (hpos₀ z hz) (hpos₁ z hz) ht).ne'
  rw [second_deriv_line (hloc x hx)]
  rw [second_deriv_line (hloc y hy.2)] at hres
  have heq := ((hp.comp Real.log).fderiv.fderiv).representative x
  change fderiv ℝ (fderiv ℝ (fun w ↦ Real.log (densityPath F₀ F₁ t w))) y = _ at heq
  rwa [heq] at hres

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1043

noncomputable section WrapFile1542
open Set Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem densityPath_uniform_log_lipschitz_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsCompact S) {F₀ F₁ : E → ℝ}
    (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁)
    (hpos₀ : ∀ x ∈ S, 0 < F₀ x) (hpos₁ : ∀ x ∈ S, 0 < F₁ x) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, ∀ y ∈ S,
      |Real.log (densityPath F₀ F₁ t x) - Real.log (densityPath F₀ F₁ t y)| ≤
        L * dist x y := by
  let G : ℝ × E → ℝ := fun p ↦ Real.log (densityPath F₀ F₁ p.1 p.2)
  have hlocal : LocallyLipschitzOn (Icc (0 : ℝ) 1 ×ˢ S) G := by
    intro p hp
    have hg : ContDiffAt ℝ 1 G p :=
      ((contDiff_densityPath_joint h₀ h₁).contDiffAt.log
        (densityPath_pos (hpos₀ p.2 hp.2) (hpos₁ p.2 hp.2) hp.1).ne').of_le (by norm_num)
    obtain ⟨K, U, hU, hKU⟩ := hg.exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hKU⟩
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod hS) hlocal
  refine ⟨(L : ℝ) + 1, by positivity, ?_⟩
  intro t ht x hx y hy
  have hb := hL.dist_le_mul (t, x) ⟨ht, hx⟩ (t, y) ⟨ht, hy⟩
  have hb' : |Real.log (densityPath F₀ F₁ t x) - Real.log (densityPath F₀ F₁ t y)| ≤
      (L : ℝ) * dist x y := by simpa [G, Real.dist_eq, Prod.dist_eq, max_eq_right (dist_nonneg)] using hb
  exact hb'.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1542

noncomputable section WrapFile1304
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def zeroValueBump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def valueCutoff (c t : ℝ) : ℝ := (1-zeroValueBump (c*t))*t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def valueCutoffSlope (s : ℝ) : ℝ := 1-zeroValueBump s-s*deriv zeroValueBump s

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem valueCutoff_zero (c : ℝ) : valueCutoff c 0=0 := by simp [valueCutoff]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_valueCutoff (c : ℝ) : ContDiff ℝ ∞ (valueCutoff c) :=
  (contDiff_const.sub (zeroValueBump.contDiff.comp (contDiff_const.mul contDiff_id))).mul contDiff_id

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_valueCutoff (c t : ℝ) :
    HasDerivAt (valueCutoff c) (valueCutoffSlope (c*t)) t := by
  have hb := ((zeroValueBump.contDiff : ContDiff ℝ 1 (zeroValueBump : ℝ→ℝ)).differentiable one_ne_zero (c*t)).hasDerivAt
  convert ((hasDerivAt_const t (1:ℝ)).sub (hb.comp t ((hasDerivAt_id t).const_mul c))).mul
    (hasDerivAt_id t) using 1 <;>
    (try funext x) <;>
    (try simp only [valueCutoff, valueCutoffSlope, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, id_eq]) ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_valueCutoff_le (c t : ℝ) : |valueCutoff c t|≤|t| := by
  rw [valueCutoff,abs_mul,abs_of_nonneg (sub_nonneg.mpr zeroValueBump.le_one)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [zeroValueBump.nonneg (x:=c*t)])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem valueCutoff_eq_zero_of_small (c t : ℝ) (h : |c*t|≤1) : valueCutoff c t=0 := by
  have hb : zeroValueBump (c*t)=1 := zeroValueBump.one_of_mem_closedBall (by
    simpa [zeroValueBump,mem_closedBall,Real.dist_eq] using h)
  simp [valueCutoff,hb]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem zeroValueBump_deriv_zero {s : ℝ} (hs : 2 < |s|) : deriv zeroValueBump s=0 := by
  apply deriv_of_notMem_tsupport
  rw [zeroValueBump.tsupport_eq]
  simpa [zeroValueBump,mem_closedBall,Real.dist_eq] using not_le.mpr hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem valueCutoff_eq_self_of_large (c t : ℝ) (h : 2≤|c*t|) : valueCutoff c t=t := by
  have hb : zeroValueBump (c*t)=0 := zeroValueBump.zero_of_le_dist (by
    simpa [zeroValueBump,Real.dist_eq] using h)
  simp [valueCutoff,hb]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem valueCutoffSlope_eq_one_of_large {s : ℝ} (hs : 2 < |s|) : valueCutoffSlope s=1 := by
  have hb : zeroValueBump s=0 := zeroValueBump.zero_of_le_dist (by
    simpa [zeroValueBump,Real.dist_eq] using hs.le)
  simp [valueCutoffSlope,hb,zeroValueBump_deriv_zero hs]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem valueCutoffSlope_bounded : ∃C:ℝ, 0≤C ∧ ∀s, |valueCutoffSlope s|≤C := by
  have hc : Continuous (deriv zeroValueBump) :=
    (zeroValueBump.contDiff : ContDiff ℝ 1 (zeroValueBump : ℝ→ℝ)).continuous_deriv le_rfl
  obtain ⟨D,hD⟩ := (zeroValueBump.hasCompactSupport.deriv.isCompact_range hc).isBounded.exists_norm_le
  have hD0 : 0≤D := (norm_nonneg _).trans (hD _ (mem_range_self 0))
  refine ⟨2+2*D,by positivity,fun s ↦ ?_⟩
  by_cases hs : 2 < |s|
  · rw [valueCutoffSlope_eq_one_of_large hs,abs_one]
    linarith
  · have hs' : |s|≤2 := le_of_not_gt hs
    have hb : |1-zeroValueBump s|≤1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr zeroValueBump.le_one)]
      linarith [zeroValueBump.nonneg (x:=s)]
    have hd : |deriv zeroValueBump s|≤D := hD _ (mem_range_self s)
    calc
      _ ≤ |1-zeroValueBump s|+|s*deriv zeroValueBump s| := by
        simpa only [valueCutoffSlope,sub_zero,zero_sub,abs_neg] using
          (abs_sub_le (1-zeroValueBump s) 0 (s*deriv zeroValueBump s))
      _ ≤ 1+2*D := by rw [abs_mul]; gcongr
      _ ≤ 2+2*D := by linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_large_nat_mul {t : ℝ} (ht : t≠0) :
    ∀ᶠ n:ℕ in atTop, 2 < |((n:ℝ)+1)*t| := by
  have hp : 0 < |t| := abs_pos.mpr ht
  obtain ⟨N,hN⟩ := exists_nat_gt (2/|t|)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hN' : 2<(N:ℝ)*|t| := (div_lt_iff₀ hp).mp hN
  have hn' : (N:ℝ)≤n := by exact_mod_cast hn
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
  nlinarith

end OAI.Analysis.PDE.Variational
end
end WrapFile1304

noncomputable section WrapFile1305
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem countable_regular_zeros {f : ℝ→ℝ} (hf : Differentiable ℝ f) :
    {x | f x=0 ∧ deriv f x≠0}.Countable := by
  apply (countable_setOfPred_isolated_right_within (s:={x | f x=0})).mono
  intro x hx
  refine ⟨hx.1, ?_⟩
  rw [← Filter.eventually_false_iff_eq_bot]
  have hn := (hf x).hasDerivAt.eventually_ne (c:=f x) hx.2
  have hn' : ∀ᶠ y in 𝓝[{y | f y=0}∩Ioi x] x, f y≠f x :=
    hn.filter_mono (nhdsWithin_mono _ (fun y (hy : y ∈ {y | f y = 0} ∩ Ioi x) ↦ show y ∈ ({x}ᶜ : Set ℝ) from ne_of_gt hy.2))
  filter_upwards [hn', self_mem_nhdsWithin] with y hy hz
  exact hy (hz.1.trans hx.1.symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem deriv_zero_ae_on_level {f : ℝ→ℝ} (hf : Differentiable ℝ f) :
    ∀ᵐ x ∂volume, f x=0 → deriv f x=0 := by
  have hzero : volume {x | f x=0 ∧ deriv f x≠0}=0 :=
    (countable_regular_zeros hf).measure_zero volume
  have ha : ∀ᵐ x ∂volume, x∉{x | f x=0 ∧ deriv f x≠0} :=
    ae_iff.mpr (by simpa using hzero)
  filter_upwards [ha] with x hx hfx
  by_contra hd
  exact hx ⟨hfx,hd⟩

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_insertNth (j : Fin (m+1)) (y : Fin m→ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (j.insertNth s y : CellCoordinates m)) (Pi.single j 1) t := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i=j
  · subst i
    simp only [Fin.insertNth_apply_same, Pi.single_eq_same]
    exact hasDerivAt_id' t
  · obtain ⟨l,rfl⟩ := i.exists_succAbove_eq hi
    simpa using hasDerivAt_const t (y l)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_zero_ae_on_level {u : CellCoordinates m→ℝ} (hu : ContDiff ℝ 1 u) :
    ∀ᵐ x ∂volume, u x=0 → cellGradient u x=0 := by
  have hj (j : Fin (m+1)) : ∀ᵐ x ∂volume, u x=0 → cellGradient u x j=0 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) j
    have hp : MeasurableSet {x : CellCoordinates m | u x=0 → cellGradient u x j=0} := by
      simp only [imp_iff_not_or]
      exact (isClosed_eq hu.continuous continuous_const).measurableSet.compl.union
        (isClosed_eq (OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single j 1)) continuous_const).measurableSet
    have hpe : MeasurableSet {z : ℝ×(Fin m→ℝ) | u (e.symm z)=0 → cellGradient u (e.symm z) j=0} :=
      hp.preimage e.symm.measurable
    have hs (y : Fin m→ℝ) : ∀ᵐ t ∂volume,
        u (e.symm (t,y))=0 → cellGradient u (e.symm (t,y)) j=0 := by
      have hd (t : ℝ) := (hu.differentiable one_ne_zero (j.insertNth t y)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_insertNth j y t)
      have hdiff : Differentiable ℝ (fun t ↦ u (j.insertNth t y)) :=
        fun t ↦ (hd t).differentiableAt
      have h := deriv_zero_ae_on_level hdiff
      filter_upwards [h] with t ht
      change u (j.insertNth t y)=0 → fderiv ℝ u (j.insertNth t y) (Pi.single j 1)=0
      rw [← (hd t).deriv]
      exact ht
    have hprod : ∀ᵐ z ∂(volume.prod volume : Measure (ℝ×(Fin m→ℝ))),
        u (e.symm z)=0 → cellGradient u (e.symm z) j=0 :=
      (Measure.ae_prod_iff_ae_ae hpe).mpr ((Measure.ae_ae_comm hpe).mpr (Eventually.of_forall hs))
    have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) j).quasiMeasurePreserving.ae hprod
    simpa only [e, MeasurableEquiv.symm_apply_apply] using h
  filter_upwards [ae_all_iff.mpr hj] with x hx hzero
  ext j
  exact hx j hzero

end OAI.Analysis.PDE.Variational
end
end WrapFile1305

noncomputable section WrapFile1306
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Variational

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_toL2_of_dominated
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure X} (f : ℕ→X→H) (g : X→H)
    (hf : ∀n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (B : X→ℝ) (hB : MemLp B 2 μ)
    (hbound : ∀n, ∀x, ‖f n x‖≤B x) (hboundg : ∀x, ‖g x‖≤B x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  have hi : Integrable (fun x ↦ (2*B x)^2) μ := by
    have h := (memLp_two_iff_integrable_sq_norm (hB.const_mul 2).aestronglyMeasurable).mp (hB.const_mul 2)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hnorm : ∀n, ‖(hf n).toLp (f n)-hg.toLp g‖^2 = ∫x, ‖f n x-g x‖^2 ∂μ := by
    intro n
    rw [← MemLp.toLp_sub, norm_sq_toLp_eq_integral]
    rfl
  have ht : Tendsto (fun n ↦ ∫x, ‖f n x-g x‖^2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F:=fun n x ↦ ‖f n x-g x‖^2) (f:=fun _ ↦ (0:ℝ)) (fun x ↦ (2*B x)^2)
      (fun n ↦ by
        have hm : AEStronglyMeasurable (fun x ↦ ‖f n x-g x‖) μ :=
          ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).norm
        have hh : AEStronglyMeasurable (fun x ↦ ‖f n x-g x‖*‖f n x-g x‖) μ := hm.mul hm
        simpa only [pow_two] using hh) hi
      (fun n ↦ Eventually.of_forall (fun x ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        have hB0 : 0≤B x := (norm_nonneg _).trans (hboundg x)
        have hb : ‖f n x-g x‖≤2*B x := (norm_sub_le _ _).trans (by linarith [hbound n x,hboundg x])
        exact pow_le_pow_left₀ (norm_nonneg _) hb 2))
      (hlim.mono fun x hx ↦ by
        have ht : Tendsto (fun n ↦ f n x-g x) atTop (𝓝 (0:H)) := by
          simpa only [sub_self] using hx.sub (tendsto_const_nhds (x:=g x))
        simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using
          ht.norm.pow 2)
    simpa only [integral_zero] using h
  have ht' : Tendsto (fun n ↦ ‖(hf n).toLp (f n)-hg.toLp g‖^2) atTop (𝓝 0) := by
    simpa only [hnorm] using ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := (Real.continuous_sqrt.tendsto 0).comp ht'
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hs

end OAI.Analysis.PDE.Variational
end
end WrapFile1306

noncomputable section WrapFile1817
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smallMatrixSolutionOperator_norm_le {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hB : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0)
    (hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (hhalf : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ ≤ 1 / 2) :
    ‖smallMatrixSolutionOperator hm hα hα1 B hB hsmall‖ ≤
      2 * ‖poissonHolderOperator hm hα hα1 R‖ := by
  let a := matrixCoefficientField B
  have ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0 :=
    fun x hx => matrixCoefficientField_zero B x (hB x hx)
  let K := coefficientFeedback hm hα hα1 a ha
  have hK : ‖K‖ ≤ 1 / 2 := by
    apply (norm_coefficientFeedback_le hm hα hα1 a ha).trans
    apply le_trans _ hhalf
    gcongr
    exact norm_matrixCoefficientField_le B
  have hgap : 0 < 1 - ‖K‖ := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  have hb := smallCoefficientSolutionOperator_bound hm hα hα1 a ha
    (matrixCoefficient_small hm hα hα1 B hsmall) f
  change ‖smallMatrixSolutionOperator hm hα hα1 B hB hsmall f‖ ≤
    ‖poissonHolderOperator hm hα hα1 R‖ * (‖f‖ / (1 - ‖K‖)) at hb
  have hd : ‖f‖ / (1 - ‖K‖) ≤ 2 * ‖f‖ := by
    apply (div_le_iff₀ hgap).mpr
    nlinarith [norm_nonneg f]
  calc
    _ ≤ ‖poissonHolderOperator hm hα hα1 R‖ * (‖f‖ / (1 - ‖K‖)) := hb
    _ ≤ ‖poissonHolderOperator hm hα hα1 R‖ * (2 * ‖f‖) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile1817

noncomputable section WrapFile1816
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance limitFirstNG {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance limitFirstNS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance limitSecondNG {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance limitSecondNS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_of_uniform_schauder_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    {α C M₀ M₁ M₂ : ℝ} (hα : 0 < α)
    (h₀ : ∀ k x, x ∈ K → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, x ∈ K → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (hholder : ∀ k x, x ∈ K → ∀ y, y ∈ K →
      ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤ C * (dist x y) ^ α)
    (v : E → ℝ) (hv : ∀ x ∈ interior K, Tendsto (fun k => u k x) atTop (𝓝 (v x))) :
    ContDiffOn ℝ 2 v (interior K) ∧
      ∀ x ∈ interior K, ∀ y ∈ interior K,
        ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤ C * (dist x y) ^ α := by
  classical
  obtain ⟨v₀, G₀, H₀, _, _, _, φ, hφ, _, hG₀, hH₀⟩ :=
    OAI.Analysis.PDE.Dirichlet.exists_jet_uniform_limit_on_compact_convex hK hconv u hu hα h₀ h₁ h₂ hholder
  let G : E → E →L[ℝ] ℝ := fun x => if hx : x ∈ K then G₀ ⟨x, hx⟩ else 0
  let H : E → E →L[ℝ] E →L[ℝ] ℝ := fun x => if hx : x ∈ K then H₀ ⟨x, hx⟩ else 0
  have hG : TendstoUniformlyOn (fun k => fderiv ℝ (u (φ k))) G atTop (interior K) := by
    intro U hU
    filter_upwards [hG₀ U hU] with k hk
    intro x hx
    simpa only [G, dite_eq_left (interior_subset hx)] using hk ⟨x, interior_subset hx⟩
  have hH : TendstoUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u (φ k)))) H atTop (interior K) := by
    intro U hU
    filter_upwards [hH₀ U hU] with k hk
    intro x hx
    simpa only [H, dite_eq_left (interior_subset hx)] using hk ⟨x, interior_subset hx⟩
  have hvs (x) (hx : x ∈ interior K) := (hv x hx).comp hφ.tendsto_atTop
  have hd := OAI.Analysis.PDE.Dirichlet.second_fderiv_of_locally_uniform_limit isOpen_interior
    (fun k => hu (φ k)) hvs hG.tendstoLocallyUniformlyOn hH.tendstoLocallyUniformlyOn
  refine ⟨OAI.Analysis.PDE.Dirichlet.contDiffOn_two_of_locally_uniform_derivatives isOpen_interior
    (fun k => hu (φ k)) hvs hG.tendstoLocallyUniformlyOn hH.tendstoLocallyUniformlyOn, ?_⟩
  intro x hx y hy
  rw [(hd x hx).2, (hd y hy).2]
  have hxlim : Tendsto (fun k => fderiv ℝ (fderiv ℝ (u (φ k))) x) atTop (𝓝 (H x)) := hH.tendsto_at hx
  have hylim : Tendsto (fun k => fderiv ℝ (fderiv ℝ (u (φ k))) y) atTop (𝓝 (H y)) := hH.tendsto_at hy
  have hn : Tendsto (fun k => ‖fderiv ℝ (fderiv ℝ (u (φ k))) x -
      fderiv ℝ (fderiv ℝ (u (φ k))) y‖) atTop (𝓝 ‖H x - H y‖) := by
    simpa using! (hxlim.sub hylim).norm
  exact le_of_tendsto hn
    (Eventually.of_forall (fun k => hholder (φ k) x (interior_subset hx) y (interior_subset hy)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_globalC2Value_le {m : ℕ} {α : ℝ} (u : GlobalC2Holder m α)
    (x : EuclideanSpace ℝ (Fin m)) : ‖globalC2Value u x‖ ≤ ‖u‖ :=
  ((OAI.Analysis.Normed.Function.Holder.C2Holder.value u).norm_coe_le_norm ⟨x, mem_univ x⟩).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le u)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_fderiv_globalC2Value_le {m : ℕ} {α : ℝ} (u : GlobalC2Holder m α)
    (x : EuclideanSpace ℝ (Fin m)) : ‖fderiv ℝ (globalC2Value u) x‖ ≤ ‖u‖ := by
  rw [globalC2Value_eq_extension, (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives isOpen_univ u (mem_univ x)).1]
  exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative u).norm_coe_le_norm ⟨x, mem_univ x⟩).trans
    (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le u)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem globalC2Holder_pointwise_limit {m : ℕ} {α M : ℝ} (hα : 0 < α)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (u : ℕ → GlobalC2Holder m α) (hbound : ∀ k, ‖u k‖ ≤ M)
    (v : EuclideanSpace ℝ (Fin m) → ℝ)
    (hv : ∀ x ∈ interior K, Tendsto (fun k => globalC2Value (u k) x) atTop (𝓝 (v x))) :
    ContDiffOn ℝ 2 v (interior K) ∧
      ∀ x ∈ interior K, ∀ y ∈ interior K,
        ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤ M * (dist x y) ^ α := by
  apply contDiffOn_of_uniform_schauder_bound hK hconv (fun k => globalC2Value (u k))
    (fun k => contDiff_globalC2Value (u k)) hα (M₀ := M) (M₁ := M) (M₂ := M)
  · exact fun k x _ => (norm_globalC2Value_le (u k) x).trans (hbound k)
  · exact fun k x _ => (norm_fderiv_globalC2Value_le (u k) x).trans (hbound k)
  · intro k x _
    rw [← globalHessianHolder_apply hα.le]
    exact ((OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le _ _).trans (norm_globalHessianHolder_le hα.le (u k))).trans (hbound k)
  · intro k x _ y _
    rw [← globalHessianHolder_apply hα.le, ← globalHessianHolder_apply hα.le]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le _ _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_globalHessianHolder_le hα.le (u k)).trans (hbound k))
        (Real.rpow_nonneg dist_nonneg _))
  · exact hv

end OAI.Analysis.PDE.Schauder
end
end WrapFile1816

noncomputable section WrapFile1004
open Set
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_posDef_on_regular_sublevel {n : ℕ}
    {r ψ F : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hF : Continuous F)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x)
    (hpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) :
    ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef := by
  have hpsd := quaternionHessian_posSemidef_on_regular_sublevel hr hreg hψ
    (fun x hx ↦ hpos x (neg_of_mem_interior_regular_sublevel hreg hx))
  have hclosed := equality_on_regular_sublevel_of_interior hr hreg
    (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ) hF
    (fun x hx ↦ heq x (neg_of_mem_interior_regular_sublevel hreg hx))
  intro x hx
  apply complexify_posDef_of_posSemidef_mooreDet_pos _ (hpsd x hx)
  rw [hclosed x hx]
  exact hFpos x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logRealOperator_norm_le_of_symbol {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h : ∀ v : CoordinateSpace n 4,
      c * ‖v‖ ^ 2 ≤ logPrincipalSymbol A v ∧ logPrincipalSymbol A v ≤ C * ‖v‖ ^ 2) :
    ‖logRealOperator A‖ ≤ C := by
  apply OAI.Analysis.PDE.Elliptic.norm_le_of_nonneg_quadratic _ (logRealOperator_isSymmetric A) hC
  · intro v
    rw [logRealOperator_symbol]
    exact (mul_nonneg hc (sq_nonneg _)).trans (h v).1
  · intro v
    rw [logRealOperator_symbol]
    exact (h v).2

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1004

noncomputable section WrapFile1046
open Set Module
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure SmoothPathSolution {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ) where
  t : ℝ
  parameter : t ∈ Icc (0 : ℝ) 1
  u : CoordinateSpace n 4 → ℝ
  smooth : ContDiff ℝ 4 u
  periodic : LatticePeriodic e lat u
  zero : ∀ x, r x = 0 → u x = 0
  positive : ∀ x, r x < 0 →
    (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef
  equation : ∀ x, r x < 0 →
    OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = densityPath F₀ F₁ t x

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1046

noncomputable section WrapFile1315
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedAddCommGroup (E →L[ℝ] F) :=
  OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedSpace ℝ (E →L[ℝ] F) :=
  OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder (F := F) hΩK (α / 2) :=
  ⟨(u.val.1, u.val.2.1, OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα u.val.2.2),
    ⟨fun _ hx => C2Holder.hasFDerivAt_value u hx, fun x hx => by
      have h := C2Holder.hasFDerivAt_firstDerivative u hx
      have hv : OAI.Analysis.Normed.Function.Holder.HolderMap.value
          (OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα u.val.2.2) ⟨x, hΩK hx⟩ =
          C2Holder.secondDerivative u ⟨x, hΩK hx⟩ :=
        congrFun (congrArg DFunLike.coe
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf hα u.val.2.2)) ⟨x, hΩK hx⟩
      rwa [← hv] at h⟩⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder.value (C2Holder.lowerHalf hα u) = C2Holder.value u := by
  rcases u with ⟨⟨v, G, H⟩, hu⟩
  exact Eq.refl v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem firstDerivative_lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder.firstDerivative (C2Holder.lowerHalf hα u) = C2Holder.firstDerivative u := by
  rcases u with ⟨⟨v, G, H⟩, hu⟩
  exact Eq.refl G

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem secondDerivative_lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder.secondDerivative (C2Holder.lowerHalf hα u) = C2Holder.secondDerivative u :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf hα u.val.2.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_lowerHalf_le_twice (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    ‖C2Holder.lowerHalf hα u‖ ≤ 2 * ‖u‖ := by
  change max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα u.val.2.2‖) ≤ _
  refine max_le ?_ (max_le ?_ ?_)
  · exact (C2Holder.norm_value_le u).trans (by linarith [norm_nonneg u])
  · exact (C2Holder.norm_firstDerivative_le u).trans (by linarith [norm_nonneg u])
  · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_lowerHalf_le_twice hα u.val.2.2).trans
      (mul_le_mul_of_nonneg_left (C2Holder.norm_hessianCLM_apply_le u) (by norm_num))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_lowerHalf_limit_le (hα : 0 ≤ α)
    {f : ℕ → C2Holder (F := F) hΩK α} {g : C2Holder (F := F) hΩK (α / 2)}
    {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M)
    (hlim : Tendsto (fun n ↦ C2Holder.lowerHalf hα (f n)) atTop (𝓝 g)) : ‖g‖ ≤ 2 * M := by
  exact le_of_tendsto hlim.norm (Eventually.of_forall (fun n ↦
    (C2Holder.norm_lowerHalf_le_twice hα (f n)).trans
      (mul_le_mul_of_nonneg_left (hf n) (by norm_num))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_lowerHalf_limit [CompleteSpace F]
    (hΩ : IsOpen Ω) (hα : 0 ≤ α) (f : ℕ → C2Holder (F := F) hΩK α)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M)
    (hv : CauchySeq (fun n ↦ C2Holder.value (f n)))
    (hG : CauchySeq (fun n ↦ C2Holder.firstDerivative (f n)))
    (hH : CauchySeq (fun n ↦ C2Holder.secondDerivative (f n))) :
    ∃ g : C2Holder (F := F) hΩK (α / 2),
      Tendsto (fun n ↦ C2Holder.lowerHalf hα (f n)) atTop (𝓝 g) := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hv
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hG
  have hH' : CauchySeq (fun n ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα (f n).val.2.2) :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.cauchySeq_lowerHalf hα (fun n ↦ (f n).val.2.2) hM
      (fun n ↦ (C2Holder.norm_hessianCLM_apply_le (f n)).trans (hf n)) hH
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hH'
  have ht : Tendsto (fun n ↦ (C2Holder.lowerHalf hα (f n)).val) atTop
      (𝓝 (v, G, H)) := hv.prodMk_nhds (hG.prodMk_nhds hH)
  have hg : (v, G, H) ∈ secondJetGraph (F := F) hΩK (α / 2) :=
    (isClosed_secondJetGraph hΩ hΩK (α / 2)).mem_of_tendsto ht
      (Eventually.of_forall (fun n ↦ (C2Holder.lowerHalf hα (f n)).property))
  refine ⟨⟨(v, G, H), hg⟩, ?_⟩
  exact tendsto_subtype_rng.mpr ht

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1315

noncomputable section WrapFile1415
noncomputable section
open Filter Set
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_hessian_component_path
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u)
    (x v e₁ e₂ : EuclideanSpace ℝ I) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (fderiv ℝ u) (x+s • v) e₁ e₂)
      (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) (x+t • v) e₁ e₂) t := by
  have h₁ := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) e₂
  have h₂ := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative h₁ (m := 1) (by norm_num) e₁
  have hd := OAI.Analysis.PDE.Dirichlet.hasDerivAt_directional_path (h₂.differentiable one_ne_zero) x v t
  rw [OAI.Analysis.PDE.Dirichlet.directionalDerivative_triple_comm hu] at hd
  simpa only [OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (hu.of_le (by norm_num)),
    OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) v)] using hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_indexedOperator_path
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (ha : ∀ i j, Differentiable ℝ (fun x => a x i j))
    (x v : EuclideanSpace ℝ I) (t : ℝ) :
    HasDerivAt (fun s : ℝ => OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a u (x+s • v))
      (OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) (x+t • v) +
        ∑ i, ∑ j, fderiv ℝ (fun z => a z i j) (x+t • v) v *
          fderiv ℝ (fderiv ℝ u) (x+t • v)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) t := by
  have hd := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.sum (u := Finset.univ) (fun j _ =>
      (OAI.Analysis.PDE.Dirichlet.hasDerivAt_directional_path (ha i j) x v t).mul
        (hasDerivAt_hessian_component_path hu x v
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) t)))
  convert hd using 1
  · ext s
    simp only [OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator, Finset.sum_apply, Pi.mul_apply]
  · simp only [OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator, OAI.Analysis.PDE.Dirichlet.directionalDerivative, Finset.sum_add_distrib]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexed_equation_directional
    {u f : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (ha : ∀ i j, Differentiable ℝ (fun x => a x i j))
    (x v : EuclideanSpace ℝ I) (hf : DifferentiableAt ℝ f x)
    (heq : OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a u =ᶠ[𝓝 x] f) :
    OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) x =
      fderiv ℝ f x v - ∑ i, ∑ j, fderiv ℝ (fun z => a z i j) x v *
        fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hp : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd := hasDerivAt_indexedOperator_path hu a ha x v 0
  have hF : HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have he : (fun t : ℝ => OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a u (x+t • v)) =ᶠ[𝓝 0]
      (fun t : ℝ => f (x+t • v)) := by
    exact heq.comp_tendsto (by simpa using hp.continuousAt.tendsto)
  have hv := hd.unique (hF.congr_of_eventuallyEq he)
  simp only [zero_smul, add_zero] at hv
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexed_equation_directional_local_coefficient
    {u f : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (x v : EuclideanSpace ℝ I)
    (ha : ∀ i j, DifferentiableAt ℝ (fun z => a z i j) x)
    (hf : DifferentiableAt ℝ f x)
    (heq : OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a u =ᶠ[𝓝 x] f) :
    OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) x =
      fderiv ℝ f x v - ∑ i, ∑ j, fderiv ℝ (fun z => a z i j) x v *
        fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hp : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hdA (i j : I) : HasDerivAt (fun t : ℝ => a (x+t • v) i j)
      (fderiv ℝ (fun z => a z i j) x v) 0 :=
    (ha i j).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have hd := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.sum (u := Finset.univ) (fun j _ => (hdA i j).mul
      (hasDerivAt_hessian_component_path hu x v
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) 0)))
  have hd' : HasDerivAt (fun t : ℝ => OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a u (x+t • v))
      (OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) x +
        ∑ i, ∑ j, fderiv ℝ (fun z => a z i j) x v *
          fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) 0 := by
    convert hd using 1
    · ext t
      simp only [OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator, Finset.sum_apply, Pi.mul_apply]
    · simp only [OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator, Finset.sum_add_distrib, zero_smul, add_zero]
      ring
  have hF : HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have he : (fun t : ℝ => OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a u (x+t • v)) =ᶠ[𝓝 0]
      (fun t : ℝ => f (x+t • v)) :=
    heq.comp_tendsto (by simpa using hp.continuousAt.tendsto)
  have hv := hd'.unique (hF.congr_of_eventuallyEq he)
  linarith

omit [DecidableEq I] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem directionalDerivative_zero_on_hyperplane
    {u : EuclideanSpace ℝ I → ℝ} {U : Set (EuclideanSpace ℝ I)}
    (hU : IsOpen U) (ell : EuclideanSpace ℝ I →L[ℝ] ℝ) (c : ℝ)
    (hz : ∀ z ∈ U, ell z = c → u z = 0)
    {x v : EuclideanSpace ℝ I} (hx : x ∈ U) (hxc : ell x = c)
    (hv : ell v = 0) (hu : DifferentiableAt ℝ u x) : OAI.Analysis.PDE.Dirichlet.directionalDerivative u v x = 0 := by
  have hp : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun t : ℝ => u (x+t • v)) (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v x) 0 :=
    hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have he : (fun t : ℝ => u (x+t • v)) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
    have hpn : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
      simpa using hp.continuousAt.tendsto
    filter_upwards [hpn.eventually (hU.mem_nhds hx)] with t ht
    exact hz _ ht (by simp only [map_add, map_smul, hv, smul_zero, add_zero, hxc])
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he)

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_tangential_derivative_zero_on_hyperplane
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 2 u)
    {U : Set (EuclideanSpace ℝ I)} (hU : IsOpen U)
    (ell : EuclideanSpace ℝ I →L[ℝ] ℝ) (c : ℝ)
    (hz : ∀ z ∈ U, ell z = c → u z = 0)
    {x v w : EuclideanSpace ℝ I} (hx : x ∈ U) (hxc : ell x = c)
    (hv : ell v = 0) (hw : ell w = 0) :
    OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) w x = 0 := by
  apply directionalDerivative_zero_on_hyperplane hU ell c
    (fun z hzU hzc => directionalDerivative_zero_on_hyperplane hU ell c hz hzU hzc hv
      (hu.differentiable (by norm_num) z)) hx hxc hw
  exact (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 1) (by norm_num) v).differentiable one_ne_zero x

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1415

noncomputable section WrapFile1737
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {X Y E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem deriv_clm_curve (L : X →L[ℝ] Y) {u : ℝ → X} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    deriv (fun s ↦ L (u s)) t = L (deriv u t) :=
  (L.hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt).deriv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_deriv_clm_curve (L : X →L[ℝ] Y) {u : ℝ → X} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) :
    deriv (deriv (fun s ↦ L (u s))) t = L (deriv (deriv u) t) := by
  have he : deriv (fun s ↦ L (u s)) =ᶠ[𝓝 t] fun s ↦ L (deriv u s) := by
    filter_upwards [hu.eventually (by norm_num)] with s hs
    exact deriv_clm_curve L (hs.differentiableAt (by norm_num))
  rw [he.deriv_eq]
  exact deriv_clm_curve L ((hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem deriv_affine_line {f : E → F} {x : E} (v : E)
    (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ ↦ f (x + t • v)) 0 = fderiv ℝ f x v := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hp : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact (hp.comp_hasDerivAt 0 hl).deriv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_deriv_affine_line {f : E → F} {x : E} (v : E)
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun t : ℝ ↦ f (x + t • v))) 0 =
      fderiv ℝ (fderiv ℝ f) x v v := by
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
  have hcont : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ ↦ x + t • v) from by fun_prop).tendsto 0
  have he : deriv (fun t : ℝ ↦ f (x + t • v)) =ᶠ[𝓝 0]
      fun t ↦ fderiv ℝ f (x + t • v) v := by
    filter_upwards [hcont.eventually (hf.eventually (by norm_num))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  rw [he.deriv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x hd.hasFDerivAt
  rw [deriv_affine_line v hv.differentiableAt, hv.fderiv]
  rfl

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}


set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def jetValueEvaluation (x : K) : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α →L[ℝ] F :=
  (BoundedContinuousFunction.evalCLM ℝ x : (K →ᵇ F) →L[ℝ] F).comp
    (OAI.Analysis.Normed.Function.Holder.C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_deriv_curve {U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α} {t : ℝ}
    (hU : DifferentiableAt ℝ U t) (x : K) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value (deriv U t) x = deriv (fun s ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U s) x) t := by
  let L : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α →L[ℝ] F :=
    jetValueEvaluation (F := F) (hΩK := hΩK) (α := α) x
  have hd : HasDerivAt (fun s ↦ L (U s)) (L (deriv U t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hU.hasDerivAt
  exact hd.deriv.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_second_deriv_curve {U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α} {t : ℝ}
    (hU : ContDiffAt ℝ 2 U t) (x : K) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value (deriv (deriv U) t) x =
      deriv (deriv (fun s ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U s) x)) t := by
  let L : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α →L[ℝ] F :=
    jetValueEvaluation (F := F) (hΩK := hΩK) (α := α) x
  exact (second_deriv_clm_curve (X := OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) (Y := F) L hU).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_parameter_jet_matches_tangent
    {U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α} (hU : ContDiffAt ℝ 2 U 0)
    (x : K) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → F} {z : V} (v : V) (hf : ContDiffAt ℝ 2 f z)
    (he : (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) x) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value (deriv (deriv U) 0) x = fderiv ℝ (fderiv ℝ f) z v v := by
  rw [value_second_deriv_curve hU x, he.deriv.deriv_eq]
  exact second_deriv_affine_line v hf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem first_parameter_jet_matches_tangent
    {U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α} (hU : DifferentiableAt ℝ U 0)
    (x : K) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → F} {z : V} (v : V) (hf : DifferentiableAt ℝ f z)
    (he : (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) x) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value (deriv U 0) x = fderiv ℝ f z v := by
  rw [value_deriv_curve hU x, he.deriv_eq]
  exact deriv_affine_line v hf

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1737

noncomputable section WrapFile1739
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_succ_of_fderiv_field {f : E → F} {x : E} {k : ℕ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hD : ContDiffAt ℝ k (fderiv ℝ f) x) : ContDiffAt ℝ (k+1) f x := by
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  exact ⟨fderiv ℝ f, ⟨{y | DifferentiableAt ℝ f y}, hf, fun y hy ↦ hy.hasFDerivAt⟩, hD⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_of_hessian_field {f : E → F} {x : E} {k : ℕ}
    (hf : ContDiffAt ℝ 2 f x)
    (hD : ContDiffAt ℝ k (fderiv ℝ (fderiv ℝ f)) x) :
    ContDiffAt ℝ (k+2) f x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hD1 : ContDiffAt ℝ (k+1) (fderiv ℝ f) x := contDiffAt_succ_of_fderiv_field
    ((hd.eventually (by norm_num)).mono (fun y hy ↦ hy.differentiableAt (by norm_num))) hD
  exact contDiffAt_succ_of_fderiv_field
    ((hf.eventually (by norm_num)).mono (fun y hy ↦ hy.differentiableAt (by norm_num))) hD1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def constantDirectional (f : E → ℝ) (v : E) (x : E) : ℝ := fderiv ℝ f x v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_constantDirectional_apply {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (constantDirectional f v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv ℝ (constantDirectional f v) x =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [he]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalJetRemainder (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → ℝ) (x : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) x - (fderiv ℝ (fderiv ℝ f) x ν ν) • ℓ.smulRight ℓ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalJetRemainder_apply (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → ℝ) (x v w : E) :
    normalJetRemainder ℓ ν f x v w =
      fderiv ℝ (fderiv ℝ f) x (v - ℓ v • ν) w +
        ℓ v * fderiv ℝ (fderiv ℝ f) x ν (w - ℓ w • ν) := by
  simp only [normalJetRemainder, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_sub, map_smul, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_normalJetRemainder [FiniteDimensional ℝ E]
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {f : E → ℝ} {x : E} {k : ℕ} (hf : ContDiffAt ℝ 2 f x)
    (ht : ∀ v, ℓ v = 0 → ContDiffAt ℝ (k+1) (constantDirectional f v) x) :
    ContDiffAt ℝ k (normalJetRemainder ℓ ν f) x := by
  rw [← contDiffWithinAt_univ]
  apply contDiffWithinAt_clm_apply.mpr
  intro v
  apply contDiffWithinAt_clm_apply.mpr
  intro w
  have hv : ℓ (v - ℓ v • ν) = 0 := by simp [hν]
  have hw : ℓ (w - ℓ w • ν) = 0 := by simp [hν]
  have ha : ContDiffAt ℝ k (fun y ↦ fderiv ℝ (constantDirectional f (v - ℓ v • ν)) y w) x :=
    ((ht _ hv).fderiv_right (by simp)).clm_apply contDiffAt_const
  have hb : ContDiffAt ℝ k (fun y ↦ fderiv ℝ (constantDirectional f (w - ℓ w • ν)) y ν) x :=
    ((ht _ hw).fderiv_right (by simp)).clm_apply contDiffAt_const
  have he : (fun y ↦ normalJetRemainder ℓ ν f y v w) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ (constantDirectional f (v - ℓ v • ν)) y w +
        ℓ v * fderiv ℝ (constantDirectional f (w - ℓ w • ν)) y ν) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    rw [normalJetRemainder_apply, fderiv_constantDirectional_apply hy,
      fderiv_constantDirectional_apply hy, (hy.isSymmSndFDerivAt (by norm_num)).eq (v - ℓ v • ν) w]
  exact (ha.add (contDiffAt_const.mul hb)).congr_of_eventuallyEq he

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1739

noncomputable section WrapFile1738
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extractionFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extractionFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extractionSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extractionSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_second_tangent_jet_of_parameter_curve
    {U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α} (hU : ContDiffAt ℝ 2 U 0)
    {S : Set V} (G : V → E) (hG : MapsTo G S K) (f : V → ℝ) (v : V)
    (hf : ∀ z ∈ S, ContDiffAt ℝ 2 f z)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨G z, hG hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    ∃ W : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ∀ z (hz : z ∈ S),
      OAI.Analysis.Normed.Function.Holder.C2Holder.value W ⟨G z, hG hz⟩ = fderiv ℝ (fderiv ℝ f) z v v := by
  refine ⟨deriv (deriv U) 0, ?_⟩
  intro z hz
  exact second_parameter_jet_matches_tangent hU _ v (hf z hz) (he z hz)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def polarizedSecondJet (A B C : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α :=
  (1/2 : ℝ) • (C - A - B)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem polarizedSecondJet_matches
    {A B C : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α} (x : K)
    {f : V → ℝ} {z : V} (hf : ContDiffAt ℝ 2 f z) (v w : V)
    (hA : OAI.Analysis.Normed.Function.Holder.C2Holder.value A x = fderiv ℝ (fderiv ℝ f) z v v)
    (hB : OAI.Analysis.Normed.Function.Holder.C2Holder.value B x = fderiv ℝ (fderiv ℝ f) z w w)
    (hC : OAI.Analysis.Normed.Function.Holder.C2Holder.value C x = fderiv ℝ (fderiv ℝ f) z (v+w) (v+w)) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value (polarizedSecondJet A B C) x = fderiv ℝ (fderiv ℝ f) z v w := by
  change (1/2 : ℝ) * (OAI.Analysis.Normed.Function.Holder.C2Holder.value C x - OAI.Analysis.Normed.Function.Holder.C2Holder.value A x - OAI.Analysis.Normed.Function.Holder.C2Holder.value B x) = _
  rw [hA, hB, hC]
  have hsym := (hf.isSymmSndFDerivAt (by norm_num)).eq v w
  simp only [map_add, add_apply]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_tangent_contDiffOn_of_jet
    (hΩ : IsOpen Ω) {O : Set V} (_ : IsOpen O)
    {G : V → E} (hG : ContDiffOn ℝ 2 G O) (hGO : MapsTo G O Ω)
    {f : V → ℝ} (v w : V) (W : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (he : ∀ z (hz : z ∈ O), OAI.Analysis.Normed.Function.Holder.C2Holder.value W ⟨G z, hΩK (hGO hz)⟩ =
      fderiv ℝ (fderiv ℝ f) z v w) :
    ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (fderiv ℝ f) z v w) O := by
  apply ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ W).comp hG hGO).congr
  intro z hz
  rw [Function.comp_apply, OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK (hGO hz))]
  exact (he z hz).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_parameter_jet_zeroTrace
    {U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α} (hU : ContDiffAt ℝ 2 U 0)
    (hz : ∀ᶠ t in 𝓝 (0 : ℝ), U t ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.zeroTrace) :
    deriv (deriv U) 0 ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.zeroTrace := by
  intro x hx
  rw [value_second_deriv_curve hU x]
  have he : (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) x) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hz] with t ht
    exact ht x hx
  rw [he.deriv.deriv_eq]
  simp

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1738

noncomputable section WrapFile0112
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_schwartz_angularInverse {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ K : SchwartzMap (Space n) ℂ, (K : Space n → ℂ) = OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let g : SchwartzMap (Space n) ℂ := schwartzDilate (2 * Real.pi) hp (hc.toSchwartzMap hχ)
  refine ⟨𝓕⁻ g, ?_⟩
  funext x
  rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled, SchwartzMap.fourierInv_coe]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularInverse_kernel_decay {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ Differentiable ℝ (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) ∧ ∀ x : Space n,
      ‖OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ x‖ ≤ C * (‖x‖ + 1) ^ (-q) ∧
      ‖fderiv ℝ (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) x‖ ≤ C * (‖x‖ + 1) ^ (-q) := by
  obtain ⟨K, hK⟩ := exists_schwartz_angularInverse hχ hc
  obtain ⟨C, hC, hb⟩ := schwartz_kernel_decay K q
  refine ⟨C, hC, ?_, ?_⟩
  · rw [← hK]
    exact K.differentiable
  · simpa only [hK] using hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadicAnnularKernel_eq_dilatedKernel {n : ℕ} (χ : Space n → ℂ) (k : ℤ) :
    dyadicAnnularKernel χ k = OAI.Analysis.Fourier.SquareFunction.dilatedKernel (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) ((2 : ℝ) ^ k) := by
  funext x
  have h := angularInverse_dilate χ (r := (2 : ℝ) ^ (-k)) (zpow_pos (by norm_num) _) x
  simpa only [dyadicAnnularKernel, OAI.Analysis.Fourier.SquareFunction.dilatedKernel, zpow_neg, inv_pow, inv_inv,
    Complex.real_smul, smul_eq_mul] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolveKernel_dyadicAnnularKernel {n : ℕ} (χ f : Space n → ℂ) (k : ℤ) :
    OAI.Analysis.Fourier.SquareFunction.convolveKernel (dyadicAnnularKernel χ k) f = dyadicAnnularConvolution χ k f := by
  funext x
  simp only [OAI.Analysis.Fourier.SquareFunction.convolveKernel, dyadicAnnularConvolution, OAI.Analysis.Fourier.WavePackets.complexConvolution,
    smul_eq_mul]
  have h := integral_sub_left_eq_self
    (fun y : Space n ↦ dyadicAnnularKernel χ k y * f (x - y)) volume x
  simpa only [sub_sub_cancel, mul_comm] using h

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0112

noncomputable section WrapFile0116
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform Set
open scoped ContDiff ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem littlewoodPaley_annular_convolution {n N : ℕ} [NeZero n] {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : Finset ℤ, ∀ f : Space n → ℂ,
      Measurable f → Integrable f → BddAbove (range (fun x ↦ ‖f x‖)) → MemLp f 2 →
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ dyadicAnnularConvolution χ i.val f x))
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨M, hM, hm⟩ := schwartz_kernel_decay (hc.toSchwartzMap hχ) 0
  have hb (ξ : Space n) : ‖χ ξ‖ ≤ M := by
    change ‖(hc.toSchwartzMap hχ) ξ‖ ≤ M
    simpa only [neg_zero, Real.rpow_zero, mul_one] using (hm ξ).1
  let q : ℝ := n + 2
  have hq : (n : ℝ) + 1 < q := by dsimp [q]; linarith
  obtain ⟨C, hC, hKd, hK⟩ := angularInverse_kernel_decay hχ hc q
  let B : ℝ≥0∞ := ENNReal.ofReal ((2 * (N : ℝ) + 1) * M ^ 2) ^ (1 / 2 : ℝ)
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  let D := OAI.Analysis.Fourier.SquareFunction.commonInputLpConstant n p q C B
  have hD : D ≠ ⊤ := OAI.Analysis.Fourier.SquareFunction.commonInputLpConstant_ne_top hp hB
  have hd : D ≤ ENNReal.ofReal (D.toReal + 1) := by
    calc
      D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  intro s f hfm hfi hfb hf2
  have hkD (i : s) : Differentiable ℝ (dyadicAnnularKernel χ i.val) := by
    rw [dyadicAnnularKernel_eq_dilatedKernel]
    exact OAI.Analysis.Fourier.SquareFunction.differentiable_dilatedKernel hKd _
  have hk (i : s) (x : Space n) : ‖dyadicAnnularKernel χ i.val x‖ ≤
      C * ((2 : ℝ) ^ i.val) ^ n * ((2 : ℝ) ^ i.val * ‖x‖ + 1) ^ (-q) := by
    rw [dyadicAnnularKernel_eq_dilatedKernel]
    exact OAI.Analysis.Fourier.SquareFunction.dilatedKernel_decay (by positivity) (fun y ↦ (hK y).1) x
  have hk' (i : s) (x : Space n) : ‖fderiv ℝ (dyadicAnnularKernel χ i.val) x‖ ≤
      C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
        ((2 : ℝ) ^ i.val * ‖x‖ + 1) ^ (-q) := by
    rw [dyadicAnnularKernel_eq_dilatedKernel]
    exact OAI.Analysis.Fourier.SquareFunction.dilatedKernel_derivative_decay (by positivity) hKd (fun y ↦ (hK y).2) x
  have h2 (g : Space n → ℂ) (hg : Integrable g) (hg2 : MemLp g 2) :
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        OAI.Analysis.Fourier.SquareFunction.convolveKernel (dyadicAnnularKernel χ i.val) g x)) 2 volume ≤ B * eLpNorm g 2 volume := by
    simp only [convolveKernel_dyadicAnnularKernel]
    exact eLpNorm_dyadicAnnularConvolution_vector_two hχ.continuous hc hband hM.le hb hg hg2 s
  have H := OAI.Analysis.Fourier.SquareFunction.littlewoodPaley_kernel_family s (fun i ↦ dyadicAnnularKernel χ i.val) f
    hp hq hC.le hkD hk hk' hfm hfi hfb hf2 hB h2
  simp only [convolveKernel_dyadicAnnularKernel] at H
  exact H.trans (mul_le_mul' hd le_rfl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularProject_eq_dyadicAnnularConvolution {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (k : ℤ) (f : SchwartzMap (Space n) ℂ) :
    (annularProject χ ((2 : ℝ) ^ (-k)) f : Space n → ℂ) =
      dyadicAnnularConvolution χ k f := by
  funext x
  rw [annularProject_eq_frequencyHalfWave hχ hc (by positivity)]
  exact frequencyHalfWave_zero_eq_convolution hχ.continuous hc (by positivity) f.integrable x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem littlewoodPaley_annular_projection {n N : ℕ} [NeZero n] {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : Finset ℤ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ ((2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, h⟩ := littlewoodPaley_annular_convolution hχ hc hband hp
  refine ⟨A, hA, ?_⟩
  intro s f
  obtain ⟨M, hM, hm⟩ := schwartz_kernel_decay f 0
  have hfb : BddAbove (range (fun x : Space n ↦ ‖f x‖)) := by
    refine ⟨M, ?_⟩
    rintro y ⟨x, rfl⟩
    simpa only [neg_zero, Real.rpow_zero, mul_one] using (hm x).1
  simpa only [← annularProject_eq_dyadicAnnularConvolution hχ hc] using
    h s f f.continuous.measurable f.integrable hfb (f.memLp 2 volume)

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0116

noncomputable section WrapFile0199
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyHalfWave_zero_dilate {n : ℕ} (χ f : Space n → ℂ) (h : ℝ)
    {r : ℝ} (hr : 0 < r) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 (fun y ↦ f (r • y)) x =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ (h * r) 0 f (r • x) := by
  simp only [OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  let g : Space n → ℂ := fun ξ ↦ χ ((h * r) • ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ
  have he : (fun ξ ↦ χ (h • ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun y ↦ f (r • y)) ξ) =
      fun ξ ↦ (r ^ n)⁻¹ • g (r⁻¹ • ξ) := by
    funext ξ
    rw [angularFourier_dilate f hr ξ]
    have hs : (h * r) • (r⁻¹ • ξ) = h • ξ := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    dsimp only [g]
    rw [hs, mul_smul_comm]
  rw [he, angularInverse_smul_real, angularInverse_dilate g (inv_pos.mpr hr)]
  simp only [inv_pow, inv_inv, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularProject_schwartzDilate {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (f : SchwartzMap (Space n) ℂ) :
    annularProject χ h (schwartzDilate r hr.ne' f) =
      schwartzDilate r hr.ne' (annularProject χ (h * r) f) := by
  ext x
  rw [annularProject_eq_frequencyHalfWave hχ hc hh, schwartzDilate_apply,
    annularProject_eq_frequencyHalfWave hχ hc (mul_pos hh hr)]
  exact frequencyHalfWave_zero_dilate χ f h hr x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_dilate_enormed {n : ℕ} {H : Type*} [TopologicalSpace H] [ContinuousENorm H]
    (f : Space n → H) (p : ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    eLpNorm (fun x ↦ f (a • x)) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p volume := by
  have hm : MeasurableEmbedding (fun x : Space n ↦ a • x) :=
    (realDilationEquiv n a ha.ne').toHomeomorph.measurableEmbedding
  have hh := (hm.eLpNorm_map_measure (g := f) (p := p) (μ := volume)).symm
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) ha.ne'] at hh
  simp only [Space, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos ha n))] at hh
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at hh
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem littlewoodPaley_annular_projection_uniform_dilation {n N : ℕ} [NeZero n] {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → ∀ s : Finset ℤ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ (r * (2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, hLP⟩ := littlewoodPaley_annular_projection hχ hc hband hp
  refine ⟨A, hA, ?_⟩
  intro r hr s f
  have H := hLP s (schwartzDilate r hr.ne' f)
  have he : (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
      annularProject χ ((2 : ℝ) ^ (-i.val)) (schwartzDilate r hr.ne' f) x)) =
      fun x ↦ (fun y ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ (r * (2 : ℝ) ^ (-i.val)) f y)) (r • x) := by
    funext x
    apply congrArg OAI.Analysis.Fourier.SquareFunction.vectorNorm
    funext i
    rw [annularProject_schwartzDilate hχ hc (by positivity) hr, schwartzDilate_apply, mul_comm r]
  have hd := eLpNorm_dilate_enormed (fun y ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
    annularProject χ (r * (2 : ℝ) ^ (-i.val)) f y)) (ENNReal.ofReal p) hr
  rw [he, hd, eLpNorm_schwartzDilate f _ hr] at H
  let D : ℝ≥0∞ := ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / (ENNReal.ofReal p).toReal)
  have hD0 : D ≠ 0 := by dsimp [D]; positivity
  have hDtop : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have H' : D * eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
      annularProject χ (r * (2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      D * (ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume) := by
    simpa only [D, mul_left_comm, mul_assoc] using H
  have HH := mul_le_mul' (le_refl D⁻¹) H'
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDtop, one_mul] using HH

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0199

noncomputable section WrapFile0206
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dilatedShellCycles_eq_frequencyHalfWave {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (Λ ρ : ℝ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dilatedShellCycles φ Λ ρ f x =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ : Space n ↦ φ (Λ - ρ / (2 * Real.pi) * ‖ξ‖)) 1 0 f x := by
  rw [frequencyHalfWave_zero_eq_fourierInv]
  unfold dilatedShellCycles
  apply Real.fourierInv_congr_ae
  filter_upwards [] with ξ
  simp only [one_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), SchwartzMap.fourier_coe]
  congr 1
  congr 1
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dilatedShellCycles_schwartzDilate {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (Λ ρ : ℝ) {r : ℝ} (hr : 0 < r) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dilatedShellCycles φ Λ ρ (schwartzDilate r hr.ne' f) x =
      dilatedShellCycles φ Λ (ρ * r) f (r • x) := by
  rw [dilatedShellCycles_eq_frequencyHalfWave, dilatedShellCycles_eq_frequencyHalfWave]
  change OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave _ 1 0 (fun y ↦ f (r • y)) x = _
  rw [frequencyHalfWave_zero_dilate _ _ _ hr, one_mul]
  simp only [OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave, zero_mul, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, one_smul]
  apply congrArg (fun g : Space n → ℂ ↦ OAI.Analysis.Fourier.LocalSmoothing.angularInverse g (r • x))
  funext ξ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  congr 1
  congr 1
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def shellBlockMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ r : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℝ≥0∞ :=
  ⨆ ρ : Icc (1 : ℝ) 2, ‖dilatedShellCycles φ Λ (ρ.val * r) f x‖ₑ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadicShellMax_schwartzDilate {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (Λ : ℝ) {r : ℝ} (hr : 0 < r) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dyadicShellMax φ Λ (schwartzDilate r hr.ne' f) x = shellBlockMax φ Λ r f (r • x) := by
  unfold dyadicShellMax shellBlockMax
  apply iSup_congr
  intro ρ
  rw [dilatedShellCycles_schwartzDilate φ Λ ρ.val hr]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_shellBlockMax_bound {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    {p B : ℝ≥0∞}
    (hlocal : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (dyadicShellMax φ Λ g) p volume ≤ B * eLpNorm g p volume)
    {r : ℝ} (hr : 0 < r) (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (shellBlockMax φ Λ r f) p volume ≤ B * eLpNorm f p volume := by
  have H := hlocal (schwartzDilate r hr.ne' f)
  have he : dyadicShellMax φ Λ (schwartzDilate r hr.ne' f) =
      fun x ↦ shellBlockMax φ Λ r f (r • x) := funext (dyadicShellMax_schwartzDilate φ Λ hr f)
  rw [he, eLpNorm_dilate_enormed (shellBlockMax φ Λ r f) p hr, eLpNorm_schwartzDilate f p hr] at H
  let D : ℝ≥0∞ := ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p.toReal)
  have hD0 : D ≠ 0 := by dsimp [D]; positivity
  have hDtop : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have H' : D * eLpNorm (shellBlockMax φ Λ r f) p volume ≤ D * (B * eLpNorm f p volume) := by
    simpa only [D, mul_left_comm, mul_assoc] using H
  have HH := mul_le_mul' (le_refl D⁻¹) H'
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDtop, one_mul] using HH

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0206

noncomputable section WrapFile0117
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_rpow_eq_lintegral {X E : Type*} [MeasurableSpace X]
    [TopologicalSpace E] [ContinuousENorm E] {μ : Measure X} {f : X → E}
    {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul]
  have h : (1 / p) * p = 1 := by field_simp
  rw [h, ENNReal.rpow_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_rpow_le_vectorNorm_rpow {I : Type*} [Fintype I] (v : I → ℂ)
    {p : ℝ} (hp : 2 ≤ p) :
    ∑ i, ‖v i‖ₑ ^ p ≤ ‖OAI.Analysis.Fourier.SquareFunction.vectorNorm v‖ₑ ^ p := by
  have h := OAI.Analysis.Fourier.SquareFunction.sum_rpow_le_rpow_sum Finset.univ (fun i ↦ ‖v i‖ₑ ^ (2 : ℝ))
    (by linarith : 1 ≤ p / 2)
  rw [← OAI.Analysis.Fourier.SquareFunction.enorm_vectorNorm_sq, ← ENNReal.rpow_mul] at h
  rw [Real.enorm_eq_ofReal (OAI.Analysis.Fourier.SquareFunction.vectorNorm_nonneg v)]
  simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_eLpNorm_rpow_le_vectorNorm {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : I → X → ℂ) (hQ : ∀ i, Measurable (Q i))
    (s : Finset I) {p : ℝ} (hp : 2 ≤ p) :
    ∑ i ∈ s, eLpNorm (Q i) (ENNReal.ofReal p) μ ^ p ≤
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) (ENNReal.ofReal p) μ ^ p := by
  have hp0 : 0 < p := by linarith
  have hv : Measurable (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) :=
    OAI.Analysis.Fourier.SquareFunction.measurable_vectorNorm _ (fun i ↦ hQ i.val)
  have he (i : I) := eLpNorm_rpow_eq_lintegral hp0 (hQ i).aestronglyMeasurable (μ := μ)
  simp_rw [he]
  rw [← lintegral_finsetSum s (fun i _ ↦ (hQ i).enorm.pow_const p),
    eLpNorm_rpow_eq_lintegral hp0 hv.aestronglyMeasurable]
  apply lintegral_mono
  intro x
  have h := sum_rpow_le_vectorNorm_rpow (fun i : s ↦ Q i.val x) hp
  rw [Finset.sum_coe_sort s (fun i ↦ ‖Q i x‖ₑ ^ p)] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsum_eLpNorm_rpow_le_of_square_function {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : I → X → ℂ) (hQ : ∀ i, Measurable (Q i))
    {p : ℝ} (hp : 2 ≤ p) {A : ℝ≥0∞}
    (hbound : ∀ s : Finset I,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) (ENNReal.ofReal p) μ ≤ A) :
    ∑' i, eLpNorm (Q i) (ENNReal.ofReal p) μ ^ p ≤ A ^ p := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  exact (sum_eLpNorm_rpow_le_vectorNorm μ Q hQ s hp).trans
    (ENNReal.rpow_le_rpow (hbound s) (by linarith))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_iSup_rpow_le_tsum {X I : Type*} [MeasurableSpace X] [Countable I]
    (μ : Measure X) (T : I → X → ℝ≥0∞) (hT : ∀ i, Measurable (T i))
    {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x ↦ ⨆ i, T i x) (ENNReal.ofReal p) μ ^ p ≤
      ∑' i, eLpNorm (T i) (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_rpow_eq_lintegral hp (Measurable.iSup hT).aestronglyMeasurable]
  simp only [enorm_eq_self]
  calc
    _ ≤ ∫⁻ x, ∑' i, T i x ^ p ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      have he : (⨆ i, T i x) ^ p = ⨆ i, T i x ^ p :=
        (ENNReal.orderIsoRpow p hp).map_iSup (fun i ↦ T i x)
      rw [he]
      exact iSup_le (fun i ↦ ENNReal.le_tsum (f := fun j ↦ T j x ^ p) i)
    _ = ∑' i, ∫⁻ x, T i x ^ p ∂μ := lintegral_tsum (fun i ↦ ((hT i).pow_const p).aemeasurable)
    _ = _ := by
      apply tsum_congr
      intro i
      simpa only [enorm_eq_self] using (eLpNorm_rpow_eq_lintegral hp (hT i).aestronglyMeasurable (μ := μ)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_iSup_le_from_square_function {X I : Type*} [MeasurableSpace X] [Countable I]
    (μ : Measure X) (T : I → X → ℝ≥0∞) (Q : I → X → ℂ)
    (hT : ∀ i, Measurable (T i)) (hQ : ∀ i, Measurable (Q i))
    {p : ℝ} (hp : 2 ≤ p) {A C : ℝ≥0∞}
    (hlocal : ∀ i, eLpNorm (T i) (ENNReal.ofReal p) μ ≤ C * eLpNorm (Q i) (ENNReal.ofReal p) μ)
    (hsquare : ∀ s : Finset I,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) (ENNReal.ofReal p) μ ≤ A) :
    eLpNorm (fun x ↦ ⨆ i, T i x) (ENNReal.ofReal p) μ ≤ C * A := by
  have hp0 : 0 < p := by linarith
  have hs := tsum_eLpNorm_rpow_le_of_square_function μ Q hQ hp hsquare
  have H : eLpNorm (fun x ↦ ⨆ i, T i x) (ENNReal.ofReal p) μ ^ p ≤ (C * A) ^ p := by
    calc
      _ ≤ ∑' i, eLpNorm (T i) (ENNReal.ofReal p) μ ^ p := eLpNorm_iSup_rpow_le_tsum μ T hT hp0
      _ ≤ ∑' i, C ^ p * eLpNorm (Q i) (ENNReal.ofReal p) μ ^ p := by
        apply ENNReal.tsum_le_tsum
        intro i
        simpa only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] using ENNReal.rpow_le_rpow (hlocal i) hp0.le
      _ = C ^ p * ∑' i, eLpNorm (Q i) (ENNReal.ofReal p) μ ^ p := ENNReal.tsum_mul_left
      _ ≤ C ^ p * A ^ p := mul_le_mul' le_rfl hs
      _ = _ := (ENNReal.mul_rpow_of_nonneg _ _ hp0.le).symm
  have HH := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp0))
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] using HH

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0117

noncomputable section WrapFile0208
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem littlewoodPaley_annular_projection_ge_two {n N : ℕ} [NeZero n] {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : Finset ℤ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ ((2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  rcases lt_or_eq_of_le hp with hp | hp
  · exact littlewoodPaley_annular_projection hχ hc hband hp
  subst p
  obtain ⟨M, hM, hm⟩ := schwartz_kernel_decay (hc.toSchwartzMap hχ) 0
  have hb (ξ : Space n) : ‖χ ξ‖ ≤ M := by
    change ‖(hc.toSchwartzMap hχ) ξ‖ ≤ M
    simpa only [neg_zero, Real.rpow_zero, mul_one] using (hm ξ).1
  let B : ℝ≥0∞ := ENNReal.ofReal ((2 * (N : ℝ) + 1) * M ^ 2) ^ (1 / 2 : ℝ)
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hBA : B ≤ ENNReal.ofReal (B.toReal + 1) := by
    calc
      B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨B.toReal + 1, by positivity, ?_⟩
  intro s f
  have H := eLpNorm_dyadicAnnularConvolution_vector_two hχ.continuous hc hband hM.le hb
    f.integrable (f.memLp 2 volume) s
  have H' := H.trans (mul_le_mul' hBA (le_refl (eLpNorm f 2 volume)))
  simpa only [← annularProject_eq_dyadicAnnularConvolution hχ hc, ENNReal.ofReal_ofNat] using H'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem littlewoodPaley_annular_projection_uniform_dilation_ge_two {n N : ℕ} [NeZero n] {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → ∀ s : Finset ℤ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ (r * (2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, hLP⟩ := littlewoodPaley_annular_projection_ge_two hχ hc hband hp
  refine ⟨A, hA, ?_⟩
  intro r hr s f
  have H := hLP s (schwartzDilate r hr.ne' f)
  have he : (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
      annularProject χ ((2 : ℝ) ^ (-i.val)) (schwartzDilate r hr.ne' f) x)) =
      fun x ↦ (fun y ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ (r * (2 : ℝ) ^ (-i.val)) f y)) (r • x) := by
    funext x
    apply congrArg OAI.Analysis.Fourier.SquareFunction.vectorNorm
    funext i
    rw [annularProject_schwartzDilate hχ hc (by positivity) hr, schwartzDilate_apply, mul_comm r]
  have hd := eLpNorm_dilate_enormed (fun y ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
    annularProject χ (r * (2 : ℝ) ^ (-i.val)) f y)) (ENNReal.ofReal p) hr
  rw [he, hd, eLpNorm_schwartzDilate f _ hr] at H
  let D : ℝ≥0∞ := ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / (ENNReal.ofReal p).toReal)
  have hD0 : D ≠ 0 := by dsimp [D]; positivity
  have hDtop : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have H' : D * eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
      annularProject χ (r * (2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      D * (ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume) := by
    simpa only [D, mul_left_comm, mul_assoc] using H
  have HH := mul_le_mul' (le_refl D⁻¹) H'
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDtop, one_mul] using HH

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0208
