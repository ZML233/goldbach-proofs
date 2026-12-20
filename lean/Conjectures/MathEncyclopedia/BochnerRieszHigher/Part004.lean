import Mathlib
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.CompleteSeparated

noncomputable section WrapFile0311
namespace OAI.Analysis.Calculus.Quaternion

noncomputable section

section Trilinear
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem trilinear_six_term (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W)
    (hB : ∀ x, B x x x = 0) (x y z : V) :
    B x y z + B x z y + B y x z + B y z x + B z x y + B z y x = 0 := by
  have hpoly :
      B x y z + B x z y + B y x z + B y z x + B z x y + B z y x =
      B (x + y + z) (x + y + z) (x + y + z) - B (x + y) (x + y) (x + y) -
        B (x + z) (x + z) (x + z) - B (y + z) (y + z) (y + z) +
        B x x x + B y y y + B z z z := by
    simp only [map_add, LinearMap.add_apply]
    abel
  simpa only [hB, sub_zero, add_zero] using hpoly

end Trilinear

section Contraction
variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cubicContraction (T : ι → ι → ι → ℝ) (C : ι → ι → ι → W) : W :=
  ∑ i, ∑ j, ∑ k, T i j k • C i j k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cubicContraction_swap12 (T : ι → ι → ι → ℝ)
    (hT : ∀ i j k, T i j k = T j i k) (C : ι → ι → ι → W) :
    cubicContraction T (fun i j k => C j i k) = cubicContraction T C := by
  unfold cubicContraction
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hT j i k]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cubicContraction_swap23 (T : ι → ι → ι → ℝ)
    (hT : ∀ i j k, T i j k = T i k j) (C : ι → ι → ι → W) :
    cubicContraction T (fun i j k => C i k j) = cubicContraction T C := by
  unfold cubicContraction
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hT i k j]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem trilinear_symmetric_contraction_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W) (hB : ∀ x, B x x x = 0)
    (e : ι → V) (T : ι → ι → ι → ℝ)
    (h12 : ∀ i j k, T i j k = T j i k) (h23 : ∀ i j k, T i j k = T i k j) :
    cubicContraction T (fun i j k => B (e i) (e j) (e k)) = 0 := by
  let C := fun i j k => B (e i) (e j) (e k)
  have hz : cubicContraction T (fun i j k =>
      C i j k + C i k j + C j i k + C j k i + C k i j + C k j i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    dsimp only
    rw [show C i j k + C i k j + C j i k + C j k i + C k i j + C k j i = 0 from
      trilinear_six_term B hB (e i) (e j) (e k), smul_zero]
  have hcycle : cubicContraction T (fun i j k => C j k i) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C i k j) := cubicContraction_swap12 T h12 _
      _ = _ := cubicContraction_swap23 T h23 C
  have hcycle' : cubicContraction T (fun i j k => C k i j) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C j i k) := cubicContraction_swap23 T h23 _
      _ = _ := cubicContraction_swap12 T h12 C
  have hreverse : cubicContraction T (fun i j k => C k j i) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C j k i) := cubicContraction_swap23 T h23 _
      _ = _ := hcycle
  simp only [cubicContraction, smul_add, Finset.sum_add_distrib] at hz
  change cubicContraction T C + cubicContraction T (fun i j k => C i k j) +
    cubicContraction T (fun i j k => C j i k) + cubicContraction T (fun i j k => C j k i) +
    cubicContraction T (fun i j k => C k i j) + cubicContraction T (fun i j k => C k j i) = 0 at hz
  rw [cubicContraction_swap23 T h23 C, cubicContraction_swap12 T h12 C,
    hcycle, hcycle', hreverse] at hz
  have h6 : (6 : ℝ) • cubicContraction T C = 0 := by
    calc
      _ = cubicContraction T C + cubicContraction T C + cubicContraction T C +
          cubicContraction T C + cubicContraction T C + cubicContraction T C := by module
      _ = 0 := hz
  exact (smul_eq_zero_iff_right (by norm_num : (6 : ℝ) ≠ 0)).mp h6

end Contraction
end
end OAI.Analysis.Calculus.Quaternion
end WrapFile0311

noncomputable section WrapFile0312
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coefficientTrilinear (C : ι → ι → ι → W) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] W :=
  ∑ i, ∑ j, ∑ k, (LinearMap.proj i).smulRight
    ((LinearMap.proj j).smulRight ((LinearMap.proj k).smulRight (C i j k)))

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coefficientTrilinear_apply (C : ι → ι → ι → W) (x y z : ι → ℝ) :
    coefficientTrilinear C x y z = ∑ i, ∑ j, ∑ k, (x i * y j * z k) • C i j k := by
  simp [coefficientTrilinear, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_smul, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coefficientTrilinear_single (C : ι → ι → ι → W) (i j k : ι) :
    coefficientTrilinear C (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) = C i j k := by
  simp [coefficientTrilinear_apply, Pi.single_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linearMap_matrix_expansion (L : Matrix ι ι ℝ →ₗ[ℝ] W) (A : Matrix ι ι ℝ) :
    L A = ∑ i, ∑ j, A i j • L (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum]
  congr 1
  ext i
  congr 1
  ext j
  rw [← map_smul]
  congr 1
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coefficientTrilinear_diagonal (L : ι → Matrix ι ι ℝ →ₗ[ℝ] W)
    (x : ι → ℝ) :
    coefficientTrilinear (fun i j k => L i (Matrix.single j k 1)) x x x =
      ∑ i, x i • L i (fun j k => x j * x k) := by
  rw [coefficientTrilinear_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [linearMap_matrix_expansion (L i) (fun j k => x j * x k)]
  simp only [Finset.smul_sum, smul_smul, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem symmetric_third_tensor_cancellation
    (L : ι → Matrix ι ι ℝ →ₗ[ℝ] W)
    (hL : ∀ x : ι → ℝ, ∑ i, x i • L i (fun j k => x j * x k) = 0)
    (T : ι → ι → ι → ℝ)
    (h12 : ∀ i j k, T i j k = T j i k)
    (h23 : ∀ i j k, T i j k = T i k j) :
    ∑ i, L i (T i) = 0 := by
  have hB (x : ι → ℝ) :
      coefficientTrilinear (fun i j k => L i (Matrix.single j k 1)) x x x = 0 := by
    rw [coefficientTrilinear_diagonal, hL]
  have h := trilinear_symmetric_contraction_zero
    (coefficientTrilinear (fun i j k => L i (Matrix.single j k 1))) hB
    (fun i => Pi.single i 1) T h12 h23
  simp only [coefficientTrilinear_single, cubicContraction] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  exact linearMap_matrix_expansion (L i) (T i)

end OAI.Analysis.Calculus.Quaternion
end
end WrapFile0312

noncomputable section WrapFile0347
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_fderiv_linear_zero
    {E F Z α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [MeasurableSpace α]
    {μ : Measure α} (A : E → α → F) {x : E} {s : Set E} (hs : s ∈ 𝓝 x)
    (bound : α → ℝ) (hbound : Integrable bound μ)
    (hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (A y) μ) (hA : Integrable (A x) μ)
    (hDmeas : AEStronglyMeasurable (fun t => fderiv ℝ (fun y => A y t) x) μ)
    (hD : ∀ᵐ t ∂μ, ∀ y ∈ s, DifferentiableAt ℝ (fun z => A z t) y)
    (hDbound : ∀ᵐ t ∂μ, ∀ y ∈ s, ‖fderiv ℝ (fun z => A z t) y‖ ≤ bound t)
    (L : (E →L[ℝ] F) →L[ℝ] Z)
    (hzero : ∀ᵐ t ∂μ, L (fderiv ℝ (fun y => A y t) x) = 0) :
    L (fderiv ℝ (fun y => ∫ t, A y t ∂μ) x) = 0 := by
  have hDiff := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hmeas hA hDmeas
    hDbound hbound (hD.mono fun _ ht y hy => (ht y hy).hasFDerivAt)
  have hDint : Integrable (fun t => fderiv ℝ (fun y => A y t) x) μ :=
    hbound.mono' hDmeas (hDbound.mono fun _ ht => ht x (mem_of_mem_nhds hs))
  rw [hDiff.fderiv, ← L.integral_comp_comm hDint]
  simpa using integral_congr_ae hzero

end OAI.Analysis.Calculus.Quaternion
end
end WrapFile0347

noncomputable section WrapFile0350
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open MeasureTheory
open scoped Topology

variable {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} [IsFiniteMeasure μ]

omit [NormedSpace ℝ E] [ProperSpace E] [NormedSpace ℝ F] [CompleteSpace F] [CompactSpace α] [T2Space α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_section_of_continuousOn {O : Set E} (A : E → α → F)
    (hA : ContinuousOn (Function.uncurry A) (O ×ˢ Set.univ)) {x : E} (hx : x ∈ O) :
    Continuous (A x) := by
  rw [← continuousOn_univ]
  exact hA.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hx, Set.mem_univ _⟩)

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_integral_compact {O : Set E} (ho : IsOpen O)
    (A : E → α → F) {x : E} (hx : x ∈ O)
    (hA : ContinuousOn (Function.uncurry A) (O ×ˢ Set.univ))
    (hDf : ContinuousOn (fun p : E × α => fderiv ℝ (fun y => A y p.2) p.1)
      (O ×ˢ Set.univ))
    (hD : ∀ y ∈ O, ∀ t, DifferentiableAt ℝ (fun z => A z t) y) :
    HasFDerivAt (fun y => ∫ t, A y t ∂μ) (∫ t, fderiv ℝ (fun y => A y t) x ∂μ) x := by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hK : IsCompact (Metric.closedBall x ε ×ˢ (Set.univ : Set α)) :=
    (isCompact_closedBall x ε).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hDf.mono (fun p hp => ⟨hsub hp.1, hp.2⟩))
  have hAc (y : E) (hy : y ∈ O) : Continuous (A y) :=
    continuous_section_of_continuousOn A hA hy
  have hDc : Continuous (fun t => fderiv ℝ (fun y => A y t) x) :=
    continuous_section_of_continuousOn (fun y t => fderiv ℝ (fun z => A z t) y) hDf hx
  have hAi : Integrable (A x) μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (hAc x hx).continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y t => fderiv ℝ (fun z => A z t) y)
    (Metric.closedBall_mem_nhds x hε) ?_ hAi hDc.aestronglyMeasurable
      (bound := fun _ => C) ?_ (integrable_const C) ?_
  · filter_upwards [ho.mem_nhds hx] with y hy
    exact (hAc y hy).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t y hy => hC (y, t) ⟨hy, Set.mem_univ _⟩
  · exact Filter.Eventually.of_forall fun t y hy => (hD y (hsub hy) t).hasFDerivAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_fderiv_linear_zero_compact {O : Set E} (ho : IsOpen O)
    (A : E → α → F) {x : E} (hx : x ∈ O)
    (hA : ContinuousOn (Function.uncurry A) (O ×ˢ Set.univ))
    (hDf : ContinuousOn (fun p : E × α => fderiv ℝ (fun y => A y p.2) p.1)
      (O ×ˢ Set.univ))
    (hD : ∀ y ∈ O, ∀ t, DifferentiableAt ℝ (fun z => A z t) y)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (L : (E →L[ℝ] F) →L[ℝ] Z)
    (hzero : ∀ᵐ t ∂μ, L (fderiv ℝ (fun y => A y t) x) = 0) :
    L (fderiv ℝ (fun y => ∫ t, A y t ∂μ) x) = 0 := by
  have hDiff := hasFDerivAt_integral_compact ho A hx hA hDf hD (μ := μ)
  have hDc : Continuous (fun t => fderiv ℝ (fun y => A y t) x) :=
    continuous_section_of_continuousOn (fun y t => fderiv ℝ (fun z => A z t) y) hDf hx
  have hDi : Integrable (fun t => fderiv ℝ (fun y => A y t) x) μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      hDc.continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  rw [hDiff.fderiv, ← L.integral_comp_comm hDi]
  simpa using integral_congr_ae hzero

end OAI.Analysis.Calculus.Quaternion
end
end WrapFile0350

noncomputable section WrapFile0353
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open MeasureTheory
open scoped ContDiff Topology
universe u v
variable {E F : Type u} {α : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_integral_translate {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O)
    {x : E} (hx : x ∈ O) :
    HasFDerivAt (fun y => ∫ t, f (y + s t) ∂μ)
      (∫ t, fderiv ℝ f (x + s t) ∂μ) x := by
  have hft (y : E) (hy : y ∈ O) (t : α) :
      HasFDerivAt (fun z => f (z + s t)) (fderiv ℝ f (y + s t)) y := by
    have hd := (hf.differentiableOn (by simp) _ (hO y hy t)).differentiableAt
      (ho.mem_nhds (hO y hy t))
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
      hd.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (s t))
  have hcont : ContinuousOn (fun p : E × α => f (p.1 + s p.2)) (O ×ˢ Set.univ) :=
    hf.continuousOn.comp (continuous_fst.add (hs.comp continuous_snd)).continuousOn
      (fun p hp => hO p.1 hp.1 p.2)
  have hdcont : ContinuousOn (fun p : E × α =>
      fderiv ℝ (fun z => f (z + s p.2)) p.1) (O ×ˢ Set.univ) := by
    apply ((hf.continuousOn_fderiv_of_isOpen ho (by simp)).comp
      (continuous_fst.add (hs.comp continuous_snd)).continuousOn
      (fun (p : E × α) (hp : p ∈ O ×ˢ Set.univ) => hO p.1 hp.1 p.2)).congr
    intro p hp
    exact (hft p.1 hp.1 p.2).fderiv
  have h := hasFDerivAt_integral_compact ho (fun y t => f (y + s t)) hx hcont hdcont
    (fun y hy t => (hft y hy t).differentiableAt) (μ := μ)
  have he : (fun t => fderiv ℝ (fun y => f (y + s t)) x) =
      (fun t => fderiv ℝ f (x + s t)) := funext fun t => (hft x hx t).fderiv
  rw [he] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_integral_translate_nat (n : ℕ) {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O) :
    ContDiffOn ℝ n (fun y => ∫ t, f (y + s t) ∂μ) O := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_integral_translate ho f hf s hs hO hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t, f (y + s t) ∂μ) O :=
      fun x hx => (hasFDerivAt_integral_translate ho f hf s hs hO hx).differentiableAt.differentiableWithinAt
    have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) O :=
      (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hf |>.2
    have hid := ih (fderiv ℝ f) hdf
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨hd, by simp, ?_⟩
    apply hid.congr
    intro x hx
    exact (hasFDerivAt_integral_translate ho f hf s hs hO hx).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_integral_translate {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O) :
    ContDiffOn ℝ ∞ (fun y => ∫ t, f (y + s t) ∂μ) O := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_integral_translate_nat n ho f hf s hs hO

end OAI.Analysis.Calculus.Quaternion
end
end WrapFile0353

noncomputable section WrapFile0446
noncomputable section
namespace OAI.Analysis.PDE.Green

open MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped ContDiff Topology

universe u v
variable {E A F : Type u} {α : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def partialFirstDerivative (f : E × A → F) (p : E × A) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E A)

omit [ProperSpace E] [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_partialFirstDerivative {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    {f : E × A → F} (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (partialFirstDerivative f) Ω := by
  exact ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hf).2.clm_comp contDiffOn_const

omit [ProperSpace E] [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_first_section {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    {f : E × A → F} (hf : ContDiffOn ℝ ∞ f Ω)
    (x : E) (a : A) (hxa : (x, a) ∈ Ω) :
    HasFDerivAt (fun y => f (y, a)) (partialFirstDerivative f (x, a)) x := by
  have hpair : HasFDerivAt (fun y : E => (y, a)) (ContinuousLinearMap.inl ℝ E A) x := by
    simpa using ((ContinuousLinearMap.inl ℝ E A).hasFDerivAt (x := x)).add_const ((0 : E), a)
  exact ((hf.differentiableOn (by simp) _ hxa).differentiableAt
    (hΩ.mem_nhds hxa)).hasFDerivAt.comp x hpair

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_compact_parametric_integral {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (f : E × A → F)
    (hf : ContDiffOn ℝ ∞ f Ω) (s : α → A) (hs : Continuous s)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t, f (y, s t) ∂μ)
      (∫ t, partialFirstDerivative f (x, s t) ∂μ) x := by
  have hmap : Continuous (fun p : E × α => (p.1, s p.2)) :=
    continuous_fst.prodMk (hs.comp continuous_snd)
  have hmaps : Set.MapsTo (fun p : E × α => (p.1, s p.2)) (U ×ˢ Set.univ) Ω :=
    fun p hp => hdom p.1 hp.1 p.2
  have hcont : ContinuousOn (fun p : E × α => f (p.1, s p.2)) (U ×ˢ Set.univ) :=
    hf.continuousOn.comp hmap.continuousOn hmaps
  have hdcont : ContinuousOn (fun p : E × α =>
      fderiv ℝ (fun y => f (y, s p.2)) p.1) (U ×ˢ Set.univ) := by
    apply ((contDiffOn_partialFirstDerivative hΩ hf).continuousOn.comp
      hmap.continuousOn hmaps).congr
    intro p hp
    exact (hasFDerivAt_first_section hΩ hf p.1 (s p.2) (hdom p.1 hp.1 p.2)).fderiv
  have h := OAI.Analysis.Calculus.Quaternion.hasFDerivAt_integral_compact hU (fun y t => f (y, s t)) hx hcont hdcont
    (fun y hy t => (hasFDerivAt_first_section hΩ hf y (s t) (hdom y hy t)).differentiableAt)
    (μ := μ)
  have he : (fun t => fderiv ℝ (fun y => f (y, s t)) x) =
      (fun t => partialFirstDerivative f (x, s t)) := funext fun t =>
    (hasFDerivAt_first_section hΩ hf x (s t) (hdom x hx t)).fderiv
  rw [he] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_compact_parametric_integral_nat (n : ℕ)
    {U : Set E} (hU : IsOpen U) {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    (f : E × A → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (s : α → A) (hs : Continuous s) (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ n (fun y => ∫ t, f (y, s t) ∂μ) U := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_compact_parametric_integral hU hΩ f hf s hs hdom hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t, f (y, s t) ∂μ) U := fun x hx =>
      (hasFDerivAt_compact_parametric_integral hU hΩ f hf s hs hdom hx).differentiableAt.differentiableWithinAt
    have hid := ih (partialFirstDerivative f) (contDiffOn_partialFirstDerivative hΩ hf)
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hd, by simp, ?_⟩
    apply hid.congr
    intro x hx
    exact (hasFDerivAt_compact_parametric_integral hU hΩ f hf s hs hdom hx).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_compact_parametric_integral
    {U : Set E} (hU : IsOpen U) {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    (f : E × A → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (s : α → A) (hs : Continuous s) (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ ∞ (fun y => ∫ t, f (y, s t) ∂μ) U := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_compact_parametric_integral_nat n hU hΩ f hf s hs hdom

end OAI.Analysis.PDE.Green
end
end WrapFile0446

noncomputable section WrapFile0447
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set MeasureTheory
open scoped ContDiff Topology

universe u
variable {E A F : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_compact_setIntegral (μ : Measure A) {K S : Set A}
    (hK : IsCompact K) (_ : MeasurableSet S) (hSK : S ⊆ K) (hμK : μ K < ⊤)
    {U : Set E} (hU : IsOpen U) {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    (f : E × A → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (hdom : ∀ x ∈ U, ∀ t ∈ K, (x, t) ∈ Ω) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in S, f (x, t) ∂μ) U := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (μ.restrict S) := ⟨by
    simpa only [Measure.restrict_apply_univ] using (measure_mono hSK).trans_lt hμK⟩
  let ν : Measure K := (μ.restrict S).comap Subtype.val
  have hh := contDiffOn_compact_parametric_integral (μ := ν) hU hΩ f hf
    (fun t : K => (t : A)) continuous_subtype_val (fun x hx t => hdom x hx t t.property)
  have he : (fun x => ∫ t : K, f (x, (t : A)) ∂ν) =
      (fun x => ∫ t in S, f (x, t) ∂μ) := by
    funext x
    have h := integral_subtype_comap (μ := μ.restrict S) hK.isClosed.measurableSet
      (fun t : A => f (x, t))
    simpa only [ν, Measure.restrict_restrict hK.isClosed.measurableSet,
      inter_eq_right.mpr hSK] using! h
  rw [he] at hh
  exact hh

end OAI.Analysis.PDE.Green
end
end WrapFile0447

noncomputable section WrapFile1484
noncomputable section
open MeasureTheory Set
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green

universe u v
variable {E A F : Type u} {T : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsFiniteMeasure μ]

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_weighted_kernel_integral {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t, w t • K (y, s t) ∂μ)
      (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (x, s t) ∂μ) x := by
  have hmap : Continuous (fun p : E × T => (p.1, s p.2)) :=
    continuous_fst.prodMk (hs.comp continuous_snd)
  have hmaps : MapsTo (fun p : E × T => (p.1, s p.2)) (U ×ˢ univ) Ω :=
    fun p hp => hdom p.1 hp.1 p.2
  have hcont : ContinuousOn (fun p : E × T => w p.2 • K (p.1, s p.2)) (U ×ˢ univ) :=
    (hw.comp continuous_snd).continuousOn.smul (hK.continuousOn.comp hmap.continuousOn hmaps)
  have hd (y : E) (hy : y ∈ U) (t : T) :
      HasFDerivAt (fun z => w t • K (z, s t)) (w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (y, s t)) y :=
    (OAI.Analysis.PDE.Green.hasFDerivAt_first_section hΩ hK y (s t) (hdom y hy t)).const_smul (w t)
  have hdcont : ContinuousOn (fun p : E × T =>
      fderiv ℝ (fun z => w p.2 • K (z, s p.2)) p.1) (U ×ˢ univ) := by
    apply ((hw.comp continuous_snd).continuousOn.smul
      ((OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK).continuousOn.comp hmap.continuousOn hmaps)).congr
    intro p hp
    exact (hd p.1 hp.1 p.2).fderiv
  have h := OAI.Analysis.Calculus.Quaternion.hasFDerivAt_integral_compact hU (fun y t => w t • K (y, s t)) hx hcont hdcont
    (fun y hy t => (hd y hy t).differentiableAt) (μ := μ)
  have he : (fun t => fderiv ℝ (fun y => w t • K (y, s t)) x) =
      (fun t => w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (x, s t)) := funext fun t => (hd x hx t).fderiv
  rw [he] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_weighted_kernel_integral_nat (n : ℕ) {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ n (fun y => ∫ t, w t • K (y, s t) ∂μ) U := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t, w t • K (y, s t) ∂μ) U := fun x hx =>
      (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).differentiableAt.differentiableWithinAt
    have hid := ih (OAI.Analysis.PDE.Green.partialFirstDerivative K) (OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK)
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hd, by simp, ?_⟩
    apply hid.congr
    intro x hx
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_weighted_kernel_integral {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ ∞ (fun y => ∫ t, w t • K (y, s t) ∂μ) U := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_weighted_kernel_integral_nat n hU hΩ K hK s hs w hw hdom

end OAI.Analysis.PDE.Schauder
end
end WrapFile1484

noncomputable section WrapFile1487
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green

universe u v
variable {E A F : Type u} {T : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsFiniteMeasure μ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance kernelJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance kernelJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance kernelJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance kernelJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance kernelJetThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance kernelJetThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance kernelJetFirstComplete : CompleteSpace (E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance kernelJetSecondComplete : CompleteSpace (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance kernelJetThirdComplete : CompleteSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_kernel_integral_three_derivatives {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    let I := fun y => ∫ t, w t • K (y, s t) ∂μ
    fderiv ℝ I x = (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (x, s t) ∂μ) ∧
    fderiv ℝ (fderiv ℝ I) x =
      (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative (OAI.Analysis.PDE.Green.partialFirstDerivative K) (x, s t) ∂μ) ∧
    fderiv ℝ (fderiv ℝ (fderiv ℝ I)) x =
      (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative (OAI.Analysis.PDE.Green.partialFirstDerivative (OAI.Analysis.PDE.Green.partialFirstDerivative K)) (x, s t) ∂μ) := by
  dsimp only
  let K₁ := OAI.Analysis.PDE.Green.partialFirstDerivative K
  let K₂ := OAI.Analysis.PDE.Green.partialFirstDerivative K₁
  have hK₁ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK
  have hK₂ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK₁
  have h₁ (y : E) (hy : y ∈ U) :=
    (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hy (μ := μ)).fderiv
  have h₂ (y : E) (hy : y ∈ U) :
      fderiv ℝ (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ)) y =
        ∫ t, w t • K₂ (y, s t) ∂μ := by
    have he : (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ)) =ᶠ[𝓝 y]
        (fun z => ∫ t, w t • K₁ (z, s t) ∂μ) := by
      filter_upwards [hU.mem_nhds hy] with z hz using h₁ z hz
    rw [he.fderiv_eq]
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K₁ hK₁ s hs w hw hdom hy (μ := μ)).fderiv
  refine ⟨h₁ x hx, h₂ x hx, ?_⟩
  have he : (fderiv ℝ (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ))) =ᶠ[𝓝 x]
      (fun z => ∫ t, w t • K₂ (z, s t) ∂μ) := by
    filter_upwards [hU.mem_nhds hx] with z hz using h₂ z hz
  rw [he.fderiv_eq]
  exact (hasFDerivAt_weighted_kernel_integral hU hΩ K₂ hK₂ s hs w hw hdom hx (μ := μ)).fderiv

omit [CompleteSpace F] [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T] [BorelSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_weighted_integral_le (f : T → F) (w : T → ℝ) {M W : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ M) (hw : ∀ t, |w t| ≤ W) (hM : 0 ≤ M) :
    ‖∫ t, w t • f t ∂μ‖ ≤ μ.real univ * (W * M) := by
  have hb : ∀ᵐ t ∂μ, ‖w t • f t‖ ≤ W * M := by
    filter_upwards with t
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hf t) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hw t) hM)
  have hi := norm_integral_le_of_norm_le (integrable_const (W * M) (μ := μ)) hb
  simpa only [integral_const, smul_eq_mul] using hi

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_weighted_kernel_three_bound {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    ∃ C > 0, ∀ (w : T → ℝ), Continuous w → ∀ W, 0 ≤ W → (∀ t, |w t| ≤ W) →
      let I := fun y => ∫ t, w t • K (y, s t) ∂μ
      ‖fderiv ℝ I x‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ I) x‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ I)) x‖ ≤ C * W := by
  have hsect {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (g : E × A → G) (hg : ContinuousOn g Ω) : Continuous (fun t => g (x, s t)) := by
    rw [← continuousOn_univ]
    exact hg.comp (continuous_const.prodMk hs).continuousOn (fun t _ => hdom x hx t)
  let K₁ := OAI.Analysis.PDE.Green.partialFirstDerivative K
  let K₂ := OAI.Analysis.PDE.Green.partialFirstDerivative K₁
  let K₃ := OAI.Analysis.PDE.Green.partialFirstDerivative K₂
  have hK₁ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK
  have hK₂ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK₁
  have hK₃ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK₂
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₁ hK₁.continuousOn).continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₂ hK₂.continuousOn).continuousOn
  obtain ⟨M₃, hM₃⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₃ hK₃.continuousOn).continuousOn
  let M := |M₁| + |M₂| + |M₃| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hm₁ : ∀ t, ‖K₁ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₁ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₁, abs_nonneg M₂, abs_nonneg M₃]
  have hm₂ : ∀ t, ‖K₂ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₂ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₂, abs_nonneg M₁, abs_nonneg M₃]
  have hm₃ : ∀ t, ‖K₃ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₃ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₃, abs_nonneg M₁, abs_nonneg M₂]
  refine ⟨(μ.real univ + 1) * M, mul_pos (by positivity) hM, ?_⟩
  intro w hw W hW hsup
  dsimp only
  obtain ⟨h₁, h₂, h₃⟩ := weighted_kernel_integral_three_derivatives hU hΩ K hK s hs w hw hdom hx (μ := μ)
  rw [h₁, h₂, h₃]
  have hbound : μ.real univ * (W * M) ≤ (μ.real univ + 1) * M * W := by
    nlinarith [mul_nonneg hW hM.le]
  exact ⟨(norm_weighted_integral_le _ w hm₁ hsup hM.le).trans hbound,
    (norm_weighted_integral_le _ w hm₂ hsup hM.le).trans hbound,
    (norm_weighted_integral_le _ w hm₃ hsup hM.le).trans hbound⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1487

noncomputable section WrapFile1489
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem iteratedFDeriv_affine_scalar (f : E → F) {t : ℝ} (ht : t ≠ 0)
    (z x : E) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y => f (t • y + z)) x =
      t ^ n • iteratedFDeriv ℝ n f (t • x + z) := by
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse
    (t • ContinuousLinearMap.id ℝ E) (t⁻¹ • ContinuousLinearMap.id ℝ E)
    (fun y => by simp [smul_smul, ht]) (fun y => by simp [smul_smul, ht])
  have hi := L.iteratedFDerivWithin_comp_right (fun y => f (y + z))
    uniqueDiffOn_univ (mem_univ (L x)) n
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hi
  change iteratedFDeriv ℝ n ((fun y => f (y + z)) ∘ L) x = _
  rw [hi, iteratedFDeriv_comp_add_right]
  ext v
  change iteratedFDeriv ℝ n f (t • x + z) (fun i => t • v i) =
    (t ^ n) • iteratedFDeriv ℝ n f (t • x + z) v
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (t • x + z)).map_smul_univ (fun _ => t) v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_iteratedFDeriv_affine_scalar (f : E → F) {t : ℝ} (ht : t ≠ 0)
    (z x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f (t • y + z)) x‖ =
      |t| ^ n * ‖iteratedFDeriv ℝ n f (t • x + z)‖ := by
  rw [iteratedFDeriv_affine_scalar f ht z x n, norm_smul, Real.norm_eq_abs, abs_pow]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_iteratedFDeriv_sub_const (f : E → F) (c : F) (x : E) {n : ℕ} (hn : n ≠ 0) :
    ‖iteratedFDeriv ℝ n (fun y => f y - c) x‖ = ‖iteratedFDeriv ℝ n f x‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
  congr 2
  funext y
  exact fderiv_sub_const c

end OAI.Analysis.PDE.Schauder
end
end WrapFile1489

noncomputable section WrapFile0729
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set OAI.Analysis.PDE.Green
open scoped ContDiff Topology

section Smooth
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_intervalAverage {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..b, f (x, t)) := by
  have hh := OAI.Analysis.PDE.Green.contDiffOn_compact_setIntegral volume (K := Icc a b) (S := Ioc a b)
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self (by simp)
    isOpen_univ isOpen_univ f hf.contDiffOn (fun _ _ _ _ => mem_univ _)
  simp only [← intervalIntegral.integral_of_le hab] at hh
  exact contDiffOn_univ.mp hh

end Smooth

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem deriv_intervalAverage {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (fun x => ∫ t in a..b, f (x, t)) x =
      ∫ t in a..b, deriv (fun y => f (y, t)) x := by
  let K := Icc a b
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let ν : Measure K := (volume.restrict (Ioc a b)).comap Subtype.val
  have hh := OAI.Analysis.PDE.Green.hasFDerivAt_compact_parametric_integral (μ := ν) isOpen_univ isOpen_univ
    f hf.contDiffOn (fun t : K => (t : ℝ)) continuous_subtype_val
    (fun _ _ _ => mem_univ _) (mem_univ x)
  have hint (g : ℝ → ℝ) : (∫ t : K, g t ∂ν) = ∫ t in a..b, g t := by
    have h := integral_subtype_comap (s := Icc a b) (μ := volume.restrict (Ioc a b))
      measurableSet_Icc g
    simpa only [ν, K, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_right.mpr Ioc_subset_Icc_self, intervalIntegral.integral_of_le hab] using! h
  have he : (fun y => ∫ t : K, f (y, t) ∂ν) = (fun y => ∫ t in a..b, f (y, t)) := by
    funext y
    exact hint (fun t => f (y, t))
  rw [he] at hh
  rw [hh.hasDerivAt.deriv]
  have hd : Continuous (fun t : K => OAI.Analysis.PDE.Green.partialFirstDerivative f (x, t)) := by
    exact ((contDiffOn_univ.mp (OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative isOpen_univ hf.contDiffOn)).continuous).comp
      (continuous_const.prodMk continuous_subtype_val)
  rw [ContinuousLinearMap.integral_apply
    (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  rw [← hint]
  apply integral_congr_ae
  filter_upwards [] with t
  exact (OAI.Analysis.PDE.Green.hasFDerivAt_first_section isOpen_univ hf.contDiffOn x t (mem_univ _)).hasDerivAt.deriv.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_firstPartial {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) := by
  have he : (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) =
      (fun p => OAI.Analysis.PDE.Green.partialFirstDerivative f p 1) := by
    funext p
    exact (OAI.Analysis.PDE.Green.hasFDerivAt_first_section isOpen_univ hf.contDiffOn p.1 p.2 (mem_univ _)).hasDerivAt.deriv
  rw [he]
  exact (contDiffOn_univ.mp (OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative isOpen_univ hf.contDiffOn)).clm_apply contDiff_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_firstPartial_slice {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    Continuous (fun t => deriv (fun y => f (y, t)) x) :=
  (contDiff_firstPartial hf).continuous.comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_secondPartial_slice {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    Continuous (fun t => deriv (deriv (fun y => f (y, t))) x) :=
  (contDiff_firstPartial (contDiff_firstPartial hf)).continuous.comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_deriv_intervalAverage {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (deriv (fun x => ∫ t in a..b, f (x, t))) x =
      ∫ t in a..b, deriv (deriv (fun y => f (y, t))) x := by
  have he : deriv (fun x => ∫ t in a..b, f (x, t)) =
      (fun x => ∫ t in a..b, deriv (fun y => f (y, t)) x) := by
    funext x
    exact deriv_intervalAverage hf hab x
  rw [he, deriv_intervalAverage (contDiff_firstPartial hf) hab]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem deriv_weighted_intervalAverage {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (fun x => ∫ t in a..b, w t * f (x, t)) x =
      ∫ t in a..b, w t * deriv (fun y => f (y, t)) x := by
  have hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => w p.2 * f p) :=
    (hw.comp contDiff_snd).mul hf
  rw [deriv_intervalAverage hF hab]
  apply intervalIntegral.integral_congr
  intro t _
  exact deriv_const_mul (w t)
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_deriv_weighted_intervalAverage {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (deriv (fun x => ∫ t in a..b, w t * f (x, t))) x =
      ∫ t in a..b, w t * deriv (deriv (fun y => f (y, t))) x := by
  have he : deriv (fun x => ∫ t in a..b, w t * f (x, t)) =
      (fun x => ∫ t in a..b, w t * deriv (fun y => f (y, t)) x) := by
    funext x
    exact deriv_weighted_intervalAverage hf hw hab x
  rw [he, deriv_weighted_intervalAverage (contDiff_firstPartial hf) hw hab]

end OAI.Analysis.PDE.Concentration
end WrapFile0729

noncomputable section WrapFile0862
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem equicontinuous_of_uniform_holder
    {E Y ι : Type*} [PseudoMetricSpace E] [NormedAddCommGroup Y]
    {u : ι → E → Y} {α C : ℝ} (hα : 0 < α)
    (hu : ∀ i x y, ‖u i x - u i y‖ ≤ C * (dist x y) ^ α) : Equicontinuous u := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  have ht : Tendsto (fun d : ℝ ↦ C * d ^ α) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      (show Continuous (fun d : ℝ ↦ C * d ^ α) from
        continuous_const.mul (Real.continuous_rpow_const hα.le)).tendsto 0
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (ht (Iio_mem_nhds hε))
  refine ⟨δ, hδ, ?_⟩
  intro x hx i
  have hd : dist x₀ x ∈ ball (0 : ℝ) δ := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
      dist_comm x₀ x] using hx
  have hb : dist (u i x₀) (u i x) ≤ C * (dist x₀ x) ^ α := by
    simpa only [dist_eq_norm] using hu i x₀ x
  exact hb.trans_lt (hsmall hd)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_limit_of_equicontinuous
    {E Y : Type*} [MetricSpace E] [CompactSpace E]
    [NormedAddCommGroup Y] [ProperSpace Y]
    (u : ℕ → E → Y) (hu : ∀ k, Continuous (u k))
    {M : ℝ}
    (hbound : ∀ k x, ‖u k x‖ ≤ M)
    (heq : Equicontinuous u) :
    ∃ v : E → Y, Continuous v ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k ↦ u (φ k)) v atTop := by
  classical
  let f : ℕ → BoundedContinuousFunction E Y :=
    fun k ↦ BoundedContinuousFunction.mkOfCompact ⟨u k, hu k⟩
  have hrange : ∀ g : Set.range f, ∃ k, g.val = f k := fun g ↦
    let ⟨k, hk⟩ := g.property
    ⟨k, hk.symm⟩
  choose j hj using hrange
  have heq' : Equicontinuous ((↑) : Set.range f → E → Y) := by
    convert heq.comp j using 1
    funext g x
    change g.val x = u (j g) x
    rw [hj g]
    rfl
  have hc : IsCompact (closure (range f)) := BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : Y) M) (isCompact_closedBall _ _) (range f)
    (by
      intro g x hg
      obtain ⟨k, rfl⟩ := hg
      rw [mem_closedBall, dist_zero_right]
      exact hbound k x) heq'
  obtain ⟨v, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
  refine ⟨v, v.continuous, φ, hφ, ?_⟩
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_limit_of_holder
    {E Y : Type*} [MetricSpace E] [CompactSpace E]
    [NormedAddCommGroup Y] [ProperSpace Y]
    (u : ℕ → E → Y) (hu : ∀ k, Continuous (u k))
    {α C M : ℝ} (hα : 0 < α)
    (hbound : ∀ k x, ‖u k x‖ ≤ M)
    (hholder : ∀ k x y, ‖u k x - u k y‖ ≤ C * (dist x y) ^ α) :
    ∃ v : E → Y, Continuous v ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k ↦ u (φ k)) v atTop :=
  exists_uniform_limit_of_equicontinuous u hu hbound
    (equicontinuous_of_uniform_holder hα hholder)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0862

noncomputable section WrapFile1616
open Set Metric Filter Topology
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_locally_uniform_limit_of_equicontinuous
    {E Y : Type*} [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup Y] [ProperSpace Y] [SecondCountableTopology Y]
    (u : ℕ → E → Y) (hu : ∀ k, Continuous (u k))
    {M : ℝ} (hbound : ∀ k x, ‖u k x‖ ≤ M) (heq : Equicontinuous u) :
    ∃ v : E → Y, Continuous v ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun k ↦ u (φ k)) v atTop := by
  classical
  let f : ℕ → C(E, Y) := fun k ↦ ⟨u k, hu k⟩
  have hrange : ∀ g : Set.range f, ∃ k, g.val = f k := fun g ↦
    let ⟨k, hk⟩ := g.property
    ⟨k, hk.symm⟩
  choose j hj using hrange
  have heq' : Equicontinuous ((↑) : Set.range f → E → Y) := by
    convert heq.comp j using 1
    funext g x
    change g.val x = u (j g) x
    rw [hj g]
    rfl
  let : T2Space (UniformOnFun E Y {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (by
      apply eq_univ_iff_forall.mpr
      intro x
      exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hclosed : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
      C(E, Y) → UniformOnFun E Y {K | IsCompact K}) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hc : IsCompact (closure (range f)) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := ((↑) : C(E, Y) → E → Y)) (fun K hK ↦ hK) hclosed
      (fun K _ ↦ heq'.equicontinuousOn K) (by
        intro K hK x hx
        refine ⟨closedBall (0 : Y) M, isCompact_closedBall _ _, ?_⟩
        intro g hg
        obtain ⟨k, rfl⟩ := hg
        rw [mem_closedBall, dist_zero_right]
        exact hbound k x)
  obtain ⟨v, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
  exact ⟨v, v.continuous, φ, hφ, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1616

noncomputable section WrapFile0859
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev DistinctPairs (X : Type*) := {p : X × X // p.1 ≠ p.2}

variable (X F : Type*) [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderGraph (α : ℝ) : Submodule ℝ ((X →ᵇ F) × (DistinctPairs X →ᵇ F)) :=
  { carrier := {p | ∀ q : DistinctPairs X,
      (dist q.val.1 q.val.2) ^ α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
    zero_mem' := by simp
    , add_mem' := by
      intro p r hp hr q
      change (dist q.val.1 q.val.2) ^ α • (p.2 q + r.2 q) =
        (p.1 q.val.1 + r.1 q.val.1) - (p.1 q.val.2 + r.1 q.val.2)
      rw [smul_add, hp q, hr q]
      abel
    smul_mem' := by
      intro c p hp q
      change (dist q.val.1 q.val.2) ^ α • (c • p.2 q) =
        c • p.1 q.val.1 - c • p.1 q.val.2
      rw [smul_comm, hp q, smul_sub] }

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev HolderMap (α : ℝ) : Type _ := ↥(holderGraph X F α)

variable {X F}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundedEvaluation (x : X) : (X →ᵇ F) →L[ℝ] F :=
  BoundedContinuousFunction.evalCLM ℝ x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isClosed_holderGraph (α : ℝ) :
    IsClosed (holderGraph X F α : Set ((X →ᵇ F) × (DistinctPairs X →ᵇ F))) := by
  change IsClosed {p : (X →ᵇ F) × (DistinctPairs X →ᵇ F) | ∀ q : DistinctPairs X,
    (dist q.val.1 q.val.2) ^ α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro q
  exact isClosed_eq
    (((boundedEvaluation q).continuous.comp continuous_snd).const_smul _)
    (((boundedEvaluation q.val.1).continuous.comp continuous_fst).sub
      ((boundedEvaluation q.val.2).continuous.comp continuous_fst))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance {α : ℝ} [CompleteSpace F] : CompleteSpace (HolderMap X F α) :=
  (isClosed_holderGraph (X := X) (F := F) α).isComplete.completeSpace_coe

namespace HolderMap

variable {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def value (f : HolderMap X F α) : X →ᵇ F := f.val.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_norm_le (f : HolderMap X F α) : ‖HolderMap.value f‖ ≤ ‖f‖ :=
  le_max_left _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_value_le (f : HolderMap X F α) (x : X) : ‖HolderMap.value f x‖ ≤ ‖f‖ :=
  ((HolderMap.value f).norm_coe_le_norm x).trans (HolderMap.value_norm_le f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_sub_le (f : HolderMap X F α) (x y : X) :
    ‖HolderMap.value f x - HolderMap.value f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  let q : DistinctPairs X := ⟨(x, y), hxy⟩
  have hq : (dist x y) ^ α • f.val.2 q = f.val.1 x - f.val.1 y := f.property q
  have hweight : 0 ≤ (dist x y) ^ α := Real.rpow_nonneg dist_nonneg _
  change ‖f.val.1 x - f.val.1 y‖ ≤ _
  rw [← hq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight]
  have hbound : ‖f.val.2 q‖ ≤ ‖f‖ :=
    (f.val.2.norm_coe_le_norm q).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_left hbound hweight).trans_eq (mul_comm _ _)

end HolderMap
end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0859

noncomputable section WrapFile0860
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def differenceQuotient (α : ℝ) (f : X → F) (q : DistinctPairs X) : F :=
  ((dist q.val.1 q.val.2) ^ α)⁻¹ • (f q.val.1 - f q.val.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_differenceQuotient {α : ℝ} (hα : 0 ≤ α) {f : X → F}
    (hf : Continuous f) : Continuous (differenceQuotient α f) := by
  have hd : Continuous (fun q : DistinctPairs X ↦ dist q.val.1 q.val.2) :=
    continuous_subtype_val.fst.dist continuous_subtype_val.snd
  have hw : Continuous (fun q : DistinctPairs X ↦ ((dist q.val.1 q.val.2) ^ α)⁻¹) :=
    ((Real.continuous_rpow_const hα).comp hd).inv₀
      (fun q ↦ (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne')
  exact hw.smul ((hf.comp continuous_subtype_val.fst).sub
    (hf.comp continuous_subtype_val.snd))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_differenceQuotient_le {α C : ℝ} {f : X → F}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) (q : DistinctPairs X) :
    ‖differenceQuotient α f q‖ ≤ C := by
  have hw : 0 < (dist q.val.1 q.val.2) ^ α :=
    Real.rpow_pos_of_pos (dist_pos.mpr q.property) α
  unfold differenceQuotient
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
  calc
    _ ≤ ((dist q.val.1 q.val.2) ^ α)⁻¹ * (C * (dist q.val.1 q.val.2) ^ α) :=
      mul_le_mul_of_nonneg_left (hf _ _) (inv_nonneg.mpr hw.le)
    _ = C := by field_simp

namespace HolderMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ofBounded {α : ℝ} (hα : 0 ≤ α) (f : X →ᵇ F) {C : ℝ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) : HolderMap X F α := by
  let q : DistinctPairs X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (differenceQuotient α f) (continuous_differenceQuotient hα f.continuous) C
    (norm_differenceQuotient_le hf)
  refine ⟨(f, q), ?_⟩
  intro p
  change (dist p.val.1 p.val.2) ^ α •
      (((dist p.val.1 p.val.2) ^ α)⁻¹ • (f p.val.1 - f p.val.2)) = _
  rw [smul_smul, mul_inv_cancel₀ (Real.rpow_pos_of_pos (dist_pos.mpr p.property) α).ne', one_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_ofBounded {α : ℝ} (hα : 0 ≤ α) (f : X →ᵇ F) {C : ℝ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) :
    HolderMap.value (HolderMap.ofBounded hα f hf) = f := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_ofBounded_le {α : ℝ} (hα : 0 ≤ α) (f : X →ᵇ F) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) :
    ‖HolderMap.ofBounded hα f hf‖ ≤ max ‖f‖ C := by
  change max ‖f‖ ‖BoundedContinuousFunction.ofNormedAddCommGroup
    (differenceQuotient α f) (continuous_differenceQuotient hα f.continuous) C
    (norm_differenceQuotient_le hf)‖ ≤ max ‖f‖ C
  apply max_le_max le_rfl
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC
    (norm_differenceQuotient_le hf)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_injective {α : ℝ} : Function.Injective (HolderMap.value (X := X) (F := F) (α := α)) := by
  intro f g hfg
  apply Subtype.ext
  apply Prod.ext
  · exact hfg
  · apply BoundedContinuousFunction.ext
    intro q
    have heval (x) : f.val.1 x = g.val.1 x := congrArg (fun h : X →ᵇ F ↦ h x) hfg
    have h : (dist q.val.1 q.val.2) ^ α • f.val.2 q =
        (dist q.val.1 q.val.2) ^ α • g.val.2 q := by
      rw [f.property q, g.property q, heval, heval]
    have hw : (dist q.val.1 q.val.2) ^ α ≠ 0 :=
      (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne'
    have hi := congrArg (fun z : F ↦ ((dist q.val.1 q.val.2) ^ α)⁻¹ • z) h
    simpa only [smul_smul, inv_mul_cancel₀ hw, one_smul] using hi

end HolderMap
end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0860

noncomputable section WrapFile0861
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_zero : HolderMap.value (0 : HolderMap X F α) = 0 := rfl
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_add (f g : HolderMap X F α) : HolderMap.value (f + g) = HolderMap.value f + HolderMap.value g := rfl
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_smul (c : ℝ) (f : HolderMap X F α) : HolderMap.value (c • f) = c • HolderMap.value f := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def valueLinear : HolderMap X F α →ₗ[ℝ] (X →ᵇ F) where
  toFun := HolderMap.value
  map_add' := HolderMap.value_add
  map_smul' := HolderMap.value_smul

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def valueCLM : HolderMap X F α →L[ℝ] (X →ᵇ F) :=
  (HolderMap.valueLinear (X := X) (F := F) (α := α)).mkContinuous 1 (by
    intro f
    change ‖HolderMap.value f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using HolderMap.value_norm_le f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem valueCLM_apply (f : HolderMap X F α) : HolderMap.valueCLM f = HolderMap.value f := rfl

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end WrapFile0861

noncomputable section WrapFile0880
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_le_of_bounds {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (f : HolderMap X F α)
    (hv : ∀ x, ‖HolderMap.value f x‖ ≤ C)
    (hh : ∀ x y, ‖HolderMap.value f x - HolderMap.value f y‖ ≤ C * (dist x y) ^ α) : ‖f‖ ≤ C := by
  have heq : f = HolderMap.ofBounded hα (HolderMap.value f) hh := HolderMap.value_injective rfl
  have hb := HolderMap.norm_ofBounded_le hα (HolderMap.value f) hC hh
  rw [← heq] at hb
  exact hb.trans (max_le ((BoundedContinuousFunction.norm_le hC).mpr hv) le_rfl)

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end WrapFile0880

noncomputable section WrapFile0883
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F G : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance operatorNormedGroup : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance operatorNormedSpace : NormedSpace ℝ (F →L[ℝ] G) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def actionValue (a : HolderMap X (F →L[ℝ] G) α) (f : HolderMap X F α) : X →ᵇ G :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ HolderMap.value a x (HolderMap.value f x))
    ((HolderMap.value a).continuous.clm_apply (HolderMap.value f).continuous) (‖a‖ * ‖f‖)
    (fun x ↦ ((HolderMap.value a x).le_opNorm (HolderMap.value f x)).trans
      (mul_le_mul (HolderMap.norm_value_le a x) (HolderMap.norm_value_le f x)
        (norm_nonneg _) (norm_nonneg _)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem action_holder (a : HolderMap X (F →L[ℝ] G) α) (f : HolderMap X F α) (x y : X) :
    ‖HolderMap.actionValue a f x - HolderMap.actionValue a f y‖ ≤ (2 * ‖a‖ * ‖f‖) * (dist x y) ^ α := by
  have heq : HolderMap.value a x (HolderMap.value f x) - HolderMap.value a y (HolderMap.value f y) =
      (HolderMap.value a x - HolderMap.value a y) (HolderMap.value f x) + HolderMap.value a y (HolderMap.value f x - HolderMap.value f y) := by
    simp only [sub_apply, map_sub]
    abel
  change ‖HolderMap.value a x (HolderMap.value f x) - HolderMap.value a y (HolderMap.value f y)‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖(HolderMap.value a x - HolderMap.value a y) (HolderMap.value f x)‖ +
        ‖HolderMap.value a y (HolderMap.value f x - HolderMap.value f y)‖ := norm_add_le _ _
    _ ≤ ‖HolderMap.value a x - HolderMap.value a y‖ * ‖HolderMap.value f x‖ +
        ‖HolderMap.value a y‖ * ‖HolderMap.value f x - HolderMap.value f y‖ := add_le_add ((HolderMap.value a x - HolderMap.value a y).le_opNorm _) ((HolderMap.value a y).le_opNorm _)
    _ ≤ (‖a‖ * (dist x y) ^ α) * ‖f‖ + ‖a‖ * (‖f‖ * (dist x y) ^ α) := by
      apply add_le_add
      · exact mul_le_mul (HolderMap.norm_sub_le a x y) (HolderMap.norm_value_le f x)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))
      · exact mul_le_mul (HolderMap.norm_value_le a y) (HolderMap.norm_sub_le f x y)
          (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def action (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α) (f : HolderMap X F α) :
    HolderMap X G α := HolderMap.ofBounded hα (HolderMap.actionValue a f) (HolderMap.action_holder a f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_action (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α)
    (f : HolderMap X F α) (x : X) : HolderMap.value (HolderMap.action hα a f) x = HolderMap.value a x (HolderMap.value f x) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_action_le (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α)
    (f : HolderMap X F α) : ‖HolderMap.action hα a f‖ ≤ 2 * ‖a‖ * ‖f‖ := by
  apply HolderMap.norm_le_of_bounds hα (by positivity)
  · intro x
    change ‖HolderMap.value a x (HolderMap.value f x)‖ ≤ _
    calc
      _ ≤ ‖HolderMap.value a x‖ * ‖HolderMap.value f x‖ := (HolderMap.value a x).le_opNorm _
      _ ≤ ‖a‖ * ‖f‖ := mul_le_mul (HolderMap.norm_value_le a x) (HolderMap.norm_value_le f x)
        (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := by nlinarith [norm_nonneg a, norm_nonneg f, mul_nonneg (norm_nonneg a) (norm_nonneg f)]
  · exact HolderMap.action_holder a f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def actionLinear (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α) :
    HolderMap X F α →ₗ[ℝ] HolderMap X G α where
  toFun := HolderMap.action hα a
  map_add' f g := by
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change HolderMap.value a x (HolderMap.value f x + HolderMap.value g x) = HolderMap.value a x (HolderMap.value f x) + HolderMap.value a x (HolderMap.value g x)
    exact map_add _ _ _
  map_smul' c f := by
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change HolderMap.value a x (c • HolderMap.value f x) = c • HolderMap.value a x (HolderMap.value f x)
    exact map_smul _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def actionCLM (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α) :
    HolderMap X F α →L[ℝ] HolderMap X G α :=
  (HolderMap.actionLinear hα a).mkContinuous (2 * ‖a‖) (HolderMap.norm_action_le hα a)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_actionCLM (hα : 0 ≤ α) (a : HolderMap X (F →L[ℝ] G) α)
    (f : HolderMap X F α) (x : X) : HolderMap.value (HolderMap.actionCLM hα a f) x = HolderMap.value a x (HolderMap.value f x) := rfl

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end WrapFile0883

noncomputable section WrapFile1095
noncomputable section
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X Y F : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderIsometricPullbackValue (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap Y F α) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα ((OAI.Analysis.Normed.Function.Holder.HolderMap.value f).compContinuous ⟨g, hg.continuous⟩)
    (fun x y => by
      change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g y)‖ ≤ ‖f‖ * (dist x y) ^ α
      rw [← hg.dist_eq x y]
      exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderIsometricPullback (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g) :
    OAI.Analysis.Normed.Function.Holder.HolderMap Y F α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  LinearMap.mkContinuous {
    toFun := holderIsometricPullbackValue hα g hg
    map_add' := by
      intro f f'
      apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
      ext x
      rfl
    map_smul' := by
      intro c f
      apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
      ext x
      rfl } 1 (by
    intro f
    simp only [one_mul]
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg f)
    · intro x
      exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (g x)
    · intro x y
      change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g y)‖ ≤ _
      simpa only [hg.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem holderIsometricPullback_apply (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap Y F α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderIsometricPullback hα g hg f) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_holderIsometricPullback_le (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap Y F α) : ‖holderIsometricPullback hα g hg f‖ ≤ ‖f‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg f)
  · intro x
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (g x)
  · intro x y
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g y)‖ ≤ _
    simpa only [hg.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1095

noncomputable section WrapFile0885
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F G : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def map (L : F →L[ℝ] G) (f : HolderMap X F α) : HolderMap X G α := by
  refine ⟨(L.compLeftContinuousBounded X f.val.1,
    L.compLeftContinuousBounded (DistinctPairs X) f.val.2), ?_⟩
  intro q
  change (dist q.val.1 q.val.2) ^ α • L (f.val.2 q) =
    L (f.val.1 q.val.1) - L (f.val.1 q.val.2)
  rw [← map_smul, f.property q, map_sub]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_map (L : F →L[ℝ] G) (f : HolderMap X F α) (x : X) :
    HolderMap.value (HolderMap.map L f) x = L (HolderMap.value f x) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_map_le (L : F →L[ℝ] G) (f : HolderMap X F α) : ‖HolderMap.map L f‖ ≤ ‖L‖ * ‖f‖ := by
  change max ‖L.compLeftContinuousBounded X f.val.1‖
    ‖L.compLeftContinuousBounded (DistinctPairs X) f.val.2‖ ≤ _
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg f))).mpr
    intro x
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (HolderMap.norm_value_le f x) (norm_nonneg L))
  · apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg f))).mpr
    intro q
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((f.val.2.norm_coe_le_norm q).trans (le_max_right _ _)) (norm_nonneg L))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mapLinear (L : F →L[ℝ] G) : HolderMap X F α →ₗ[ℝ] HolderMap X G α where
  toFun := HolderMap.map L
  map_add' f g := by
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    exact map_add L _ _
  map_smul' c f := by
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    exact map_smul L _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mapCLM (L : F →L[ℝ] G) : HolderMap X F α →L[ℝ] HolderMap X G α :=
  (HolderMap.mapLinear L).mkContinuous ‖L‖ (HolderMap.norm_map_le L)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_mapCLM (L : F →L[ℝ] G) (f : HolderMap X F α) (x : X) :
    HolderMap.value (HolderMap.mapCLM L f) x = L (HolderMap.value f x) := rfl

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end WrapFile0885

noncomputable section WrapFile0964
open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F G H : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance bilinearOperatorNormedGroup : NormedAddCommGroup (G →L[ℝ] H) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance bilinearOperatorNormedSpace : NormedSpace ℝ (G →L[ℝ] H) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def bilinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : HolderMap X F α) (g : HolderMap X G α) : HolderMap X H α :=
  HolderMap.action hα (HolderMap.map L f) g

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_bilinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : HolderMap X F α) (g : HolderMap X G α) (x : X) :
    HolderMap.value (HolderMap.bilinear hα L f g) x = L (HolderMap.value f x) (HolderMap.value g x) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_bilinear_le (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : HolderMap X F α) (g : HolderMap X G α) :
    ‖HolderMap.bilinear hα L f g‖ ≤ (2 * ‖L‖) * ‖f‖ * ‖g‖ := by
  calc
    _ ≤ 2 * ‖HolderMap.map L f‖ * ‖g‖ := HolderMap.norm_action_le hα _ _
    _ ≤ 2 * (‖L‖ * ‖f‖) * ‖g‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (HolderMap.norm_map_le L f) (by norm_num))
        (norm_nonneg g)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def bilinearLinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) :
    HolderMap X F α →ₗ[ℝ] HolderMap X G α →ₗ[ℝ] HolderMap X H α where
  toFun f := HolderMap.actionLinear hα (HolderMap.map L f)
  map_add' f g := by
    apply LinearMap.ext
    intro h
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change L (HolderMap.value f x + HolderMap.value g x) (HolderMap.value h x) =
      L (HolderMap.value f x) (HolderMap.value h x) + L (HolderMap.value g x) (HolderMap.value h x)
    rw [map_add]
    rfl
  map_smul' c f := by
    apply LinearMap.ext
    intro h
    apply HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change L (c • HolderMap.value f x) (HolderMap.value h x) = c • L (HolderMap.value f x) (HolderMap.value h x)
    rw [map_smul]
    rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def bilinearCLM (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) :
    HolderMap X F α →L[ℝ] HolderMap X G α →L[ℝ] HolderMap X H α :=
  (HolderMap.bilinearLinear hα L).mkContinuous₂ (2 * ‖L‖) (HolderMap.norm_bilinear_le hα L)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_bilinearCLM (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : HolderMap X F α) (g : HolderMap X G α) (x : X) :
    HolderMap.value (HolderMap.bilinearCLM hα L f g) x = L (HolderMap.value f x) (HolderMap.value g x) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_bilinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) (n : ℕ∞ω) :
    ContDiff ℝ n (fun p : HolderMap X F α × HolderMap X G α ↦ HolderMap.bilinear hα L p.1 p.2) :=
  (HolderMap.bilinearCLM hα L).isBoundedBilinearMap.contDiff

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end WrapFile0964

noncomputable section WrapFile0965
open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def constant (c : F) : HolderMap X F α := by
  refine ⟨(BoundedContinuousFunction.const X c, 0), ?_⟩
  intro q
  change (dist q.val.1 q.val.2) ^ α • (0 : F) = c - c
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_constant (c : F) (x : X) :
    HolderMap.value (HolderMap.constant (α := α) c) x = c := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_sum {ι : Type*} (s : Finset ι) (f : ι → HolderMap X F α) (x : X) :
    HolderMap.value (∑ i ∈ s, f i) x = ∑ i ∈ s, HolderMap.value (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, HolderMap.value_add, BoundedContinuousFunction.add_apply, ih,
      Finset.sum_insert hi]

section ComplexProducts

variable {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def listProduct (hα : 0 ≤ α) (l : List ι) (f : ι → HolderMap X ℂ α) : HolderMap X ℂ α :=
  l.foldr (fun i g ↦ HolderMap.bilinear hα (ContinuousLinearMap.mul ℝ ℂ) (f i) g) (HolderMap.constant 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_listProduct (hα : 0 ≤ α) (l : List ι)
    (f : ι → HolderMap X ℂ α) (x : X) :
    HolderMap.value (HolderMap.listProduct hα l f) x = (l.map (fun i ↦ HolderMap.value (f i) x)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change HolderMap.value (f i) x * HolderMap.value (HolderMap.listProduct hα l f) x = _
    rw [ih]
    rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_listProduct (hα : 0 ≤ α) (l : List ι) (n : ℕ∞ω)
    {f : ι → Y → HolderMap X ℂ α} (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun y ↦ HolderMap.listProduct hα l (fun i ↦ f i y)) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih =>
    have hp : ContDiff ℝ n (fun y : Y ↦ (f i y, HolderMap.listProduct hα l (fun j ↦ f j y))) :=
      (hf i).prodMk ih
    change ContDiff ℝ n ((fun p : HolderMap X ℂ α × HolderMap X ℂ α ↦
      HolderMap.bilinear hα (ContinuousLinearMap.mul ℝ ℂ) p.1 p.2) ∘
      (fun y : Y ↦ (f i y, HolderMap.listProduct hα l (fun j ↦ f j y))))
    exact (HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.mul ℝ ℂ) n).comp hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def finiteProduct (hα : 0 ≤ α) (s : Finset ι) (f : ι → HolderMap X ℂ α) : HolderMap X ℂ α :=
  HolderMap.listProduct hα s.toList f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_finiteProduct (hα : 0 ≤ α) (s : Finset ι)
    (f : ι → HolderMap X ℂ α) (x : X) :
    HolderMap.value (HolderMap.finiteProduct hα s f) x = ∏ i ∈ s, HolderMap.value (f i) x := by
  rw [HolderMap.finiteProduct, HolderMap.value_listProduct, Finset.prod_map_toList]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_finiteProduct (hα : 0 ≤ α) (s : Finset ι) (n : ℕ∞ω)
    {f : ι → Y → HolderMap X ℂ α} (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun y ↦ HolderMap.finiteProduct hα s (fun i ↦ f i y)) :=
  HolderMap.contDiff_listProduct hα s.toList n hf

end ComplexProducts
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end WrapFile0965

noncomputable section WrapFile0898
open Set
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {X : Type*} [MetricSpace X] {K : Set X}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderInfExtension (f : K → ℝ) (H α : ℝ) (x : X) : ℝ :=
  ⨅ y : K, f y + H * dist x y ^ α

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderInfExtension_bddBelow (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (x : X) :
    BddBelow (range fun y : K ↦ f y + H * dist x y ^ α) := by
  refine ⟨-B, ?_⟩
  rintro z ⟨y, rfl⟩
  exact (abs_le.mp (hf y)).1.trans (le_add_of_nonneg_right (by positivity))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dist_rpow_triangle {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y z : X) :
    dist x z ^ α ≤ dist x y ^ α + dist y z ^ α := by
  exact (Real.rpow_le_rpow dist_nonneg (dist_triangle x y z) hα).trans
    (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hα hα1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderInfExtension_eq [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ y z : K, |f y - f z| ≤ H * dist (y : X) z ^ α) (y : K) :
    holderInfExtension f H α y = f y := by
  apply le_antisymm
  · have h := ciInf_le (holderInfExtension_bddBelow f (α := α) hf hH y) y
    simpa [holderInfExtension, Real.zero_rpow hα.ne'] using h
  · apply le_ciInf
    intro z
    have h := (le_abs_self (f y - f z)).trans (hh y z)
    linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderInfExtension_lower [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (x : X) :
    -B ≤ holderInfExtension f H α x := by
  apply le_ciInf
  intro y
  exact (abs_le.mp (hf y)).1.trans (le_add_of_nonneg_right (by positivity))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderInfExtension_one_sided [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (x y : X) : holderInfExtension f H α x ≤ holderInfExtension f H α y + H * dist x y ^ α := by
  have hb : holderInfExtension f H α x - H * dist x y ^ α ≤ holderInfExtension f H α y := by
    apply le_ciInf
    intro z
    have hbase := ciInf_le (holderInfExtension_bddBelow f (α := α) hf hH x) z
    have htri := mul_le_mul_of_nonneg_left (dist_rpow_triangle hα hα1 x y z) hH
    change holderInfExtension f H α x ≤ f z + H * dist x z ^ α at hbase
    nlinarith
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderInfExtension_holder [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y : X) :
    |holderInfExtension f H α x - holderInfExtension f H α y| ≤ H * dist x y ^ α := by
  have hxy := holderInfExtension_one_sided f hf hH hα hα1 x y
  have hyx := holderInfExtension_one_sided f hf hH hα hα1 y x
  rw [dist_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_min_const_sub_le (B a b : ℝ) : |min B a - min B b| ≤ |a - b| := by
  rcases le_total a B with ha | ha <;> rcases le_total b B with hb | hb
  · simp only [min_eq_right ha, min_eq_right hb, le_refl]
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (sub_nonpos.mpr ha),
      abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
    linarith
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.mpr hb),
      abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
    linarith
  · simp only [min_eq_left ha, min_eq_left hb, sub_self, abs_zero, abs_nonneg]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundedHolderExtension (f : K → ℝ) (B H α : ℝ) (x : X) : ℝ :=
  min B (holderInfExtension f H α x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundedHolderExtension_bound [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hB : 0 ≤ B) (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (x : X) :
    |boundedHolderExtension f B H α x| ≤ B := by
  apply abs_le.mpr
  exact ⟨le_min (by linarith) (holderInfExtension_lower f hf hH x), min_le_left _ _⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundedHolderExtension_eq [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ y z : K, |f y - f z| ≤ H * dist (y : X) z ^ α) (y : K) :
    boundedHolderExtension f B H α y = f y := by
  rw [boundedHolderExtension, holderInfExtension_eq f hf hH hα hh]
  exact min_eq_right (abs_le.mp (hf y)).2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundedHolderExtension_holder [Nonempty K] (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y : X) :
    |boundedHolderExtension f B H α x - boundedHolderExtension f B H α y| ≤ H * dist x y ^ α :=
  (abs_min_const_sub_le B _ _).trans (holderInfExtension_holder f hf hH hα hα1 x y)

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0898

noncomputable section WrapFile0899
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {X : Type*} [MetricSpace X] {K : Set X} [Nonempty K]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_boundedHolderExtension (f : K → ℝ) {B H α : ℝ}
    (hf : ∀ y, |f y| ≤ B) (hH : 0 ≤ H) (hα : 0 < α) (hα1 : α ≤ 1) :
    Continuous (boundedHolderExtension f B H α) := by
  have he := OAI.Analysis.PDE.Dirichlet.equicontinuous_of_uniform_holder
    (u := fun _ : Unit ↦ boundedHolderExtension f B H α) (C := H) hα (fun _ x y ↦ ?_)
  · exact he.continuous ()
  · simpa only [Real.norm_eq_abs] using boundedHolderExtension_holder f hf hH hα.le hα1 x y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_scalar_holder_extension {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (f : HolderMap K ℝ α) :
    ∃ g : HolderMap X ℝ α, ‖g‖ ≤ ‖f‖ ∧
      (∀ x : X, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x =
        boundedHolderExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) ‖f‖ ‖f‖ α x) ∧
      (∀ y : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value g y = OAI.Analysis.Normed.Function.Holder.HolderMap.value f y) := by
  have hf (y : K) : |OAI.Analysis.Normed.Function.Holder.HolderMap.value f y| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f y
  let u : X → ℝ := boundedHolderExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) ‖f‖ ‖f‖ α
  have hu : Continuous u := continuous_boundedHolderExtension _ hf (norm_nonneg f) hα hα1
  have hb (x : X) : ‖u x‖ ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using
      boundedHolderExtension_bound _ (norm_nonneg f) hf (norm_nonneg f) x
  let v : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup u hu ‖f‖ hb
  have hh (x y : X) : ‖v x - v y‖ ≤ ‖f‖ * dist x y ^ α := by
    simpa only [v, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.norm_eq_abs] using
      boundedHolderExtension_holder (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) hf (norm_nonneg f) hα.le hα1 x y
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le v hh, ?_, fun _ ↦ rfl, ?_⟩
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα.le v (norm_nonneg f) hh).trans
    apply max_le _ le_rfl
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hu (norm_nonneg f) hb
  · intro y
    apply boundedHolderExtension_eq (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) hf (norm_nonneg f) hα
    intro a b
    simpa only [Real.norm_eq_abs, Subtype.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f a b

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0899

noncomputable section WrapFile0900
open Set
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {X : Type*} [MetricSpace X] {K : Set X}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderInfExtension_isometry (f : K → ℝ) (H α : ℝ)
    (e : X ≃ᵢ X) (σ : K ≃ K) (hσ : ∀ y : K, (σ y : X) = e y)
    (hf : ∀ y : K, f (σ y) = f y) (x : X) :
    holderInfExtension f H α (e x) = holderInfExtension f H α x := by
  have ht (y : K) : f (σ y) + H * dist (e x) (σ y) ^ α = f y + H * dist x y ^ α := by
    rw [hf y, hσ y, e.dist_eq]
  change sInf (range (fun y : K ↦ f y + H * dist (e x) y ^ α)) =
    sInf (range (fun y : K ↦ f y + H * dist x y ^ α))
  congr 1
  ext z
  constructor
  · rintro ⟨y, hy⟩
    have ht' := ht (σ.symm y)
    rw [σ.apply_symm_apply] at ht'
    exact ⟨σ.symm y, ht'.symm.trans hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨σ y, (ht y).trans hy⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundedHolderExtension_isometry (f : K → ℝ) (B H α : ℝ)
    (e : X ≃ᵢ X) (σ : K ≃ K) (hσ : ∀ y : K, (σ y : X) = e y)
    (hf : ∀ y : K, f (σ y) = f y) (x : X) :
    boundedHolderExtension f B H α (e x) = boundedHolderExtension f B H α x := by
  unfold boundedHolderExtension
  rw [holderInfExtension_isometry f H α e σ hσ hf x]

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0900

noncomputable section WrapFile0954
open Set Metric
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F G : Type*} [MetricSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_compose_contDiff_bound {f : F → G} (hf : ContDiff ℝ 1 f)
    (hα : 0 ≤ α) {R : ℝ} (_ : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : HolderMap X F α, ‖a‖ ≤ R →
      ∃ b : HolderMap X G α,
        (∀ x, HolderMap.value b x = f (HolderMap.value a x)) ∧ ‖b‖ ≤ C * (1 + ‖a‖) := by
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : F) R) (isCompact_closedBall (0 : F) R)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : F) R).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  let C : ℝ := max M 0 + L
  have hC : 0 ≤ C := add_nonneg (le_max_right _ _) L.coe_nonneg
  refine ⟨C, hC, ?_⟩
  intro a ha
  have haR (x : X) : HolderMap.value a x ∈ closedBall (0 : F) R := by
    rw [mem_closedBall, dist_zero_right]
    exact (HolderMap.norm_value_le a x).trans ha
  let v : X →ᵇ G := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ f (HolderMap.value a x)) (hf.continuous.comp (HolderMap.value a).continuous) (max M 0)
    (fun x ↦ (hM _ (haR x)).trans (le_max_left _ _))
  have hv (x y : X) : ‖v x - v y‖ ≤ ((L : ℝ) * ‖a‖) * (dist x y) ^ α := by
    calc
      ‖v x - v y‖ = dist (f (HolderMap.value a x)) (f (HolderMap.value a y)) := (dist_eq_norm _ _).symm
      _ ≤ L * dist (HolderMap.value a x) (HolderMap.value a y) := hL.dist_le_mul _ (haR x) _ (haR y)
      _ ≤ L * (‖a‖ * (dist x y) ^ α) := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (HolderMap.norm_sub_le a x y) L.coe_nonneg
      _ = _ := by ring
  let b : HolderMap X G α := HolderMap.ofBounded hα v hv
  refine ⟨b, fun _ ↦ rfl, ?_⟩
  apply HolderMap.norm_le_of_bounds hα (mul_nonneg hC (by positivity))
  · intro x
    have hx : ‖HolderMap.value b x‖ ≤ max M 0 := (hM _ (haR x)).trans (le_max_left _ _)
    have hMC : max M 0 ≤ C := le_add_of_nonneg_right L.coe_nonneg
    exact hx.trans (hMC.trans (le_mul_of_one_le_right hC (by linarith [norm_nonneg a])))
  · intro x y
    have hLC : (L : ℝ) ≤ C := le_add_of_nonneg_left (le_max_right _ _)
    have hnorm : (L : ℝ) * ‖a‖ ≤ C * (1 + ‖a‖) :=
      (mul_le_mul_of_nonneg_right hLC (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hC)
    exact (hv x y).trans (mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg dist_nonneg _))

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end WrapFile0954

noncomputable section WrapFile1434
noncomputable section
open Set Metric MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def segmentPoint {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) (t : ℝ) : E :=
  (1 - t) • a + t • b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def segmentAverage {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (a b : E) : F :=
  ∫ t in (0 : ℝ)..1, g (segmentPoint a b t)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem segmentPoint_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} {t R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖segmentPoint a b t‖ ≤ R := by
  have h₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  calc
    _ ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
    _ = (1 - t) * ‖a‖ + t * ‖b‖ := by simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg ht.1]
    _ ≤ (1 - t) * R + t * R := add_le_add (mul_le_mul_of_nonneg_left ha h₁) (mul_le_mul_of_nonneg_left hb ht.1)
    _ = R := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem segmentPoint_sub_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c d : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖segmentPoint a b t - segmentPoint c d t‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  have he : segmentPoint a b t - segmentPoint c d t = (1 - t) • (a - c) + t • (b - d) := by
    simp only [segmentPoint, smul_sub]
    abel
  have h₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [he]
  calc
    _ ≤ ‖(1 - t) • (a - c)‖ + ‖t • (b - d)‖ := norm_add_le _ _
    _ = (1 - t) * ‖a - c‖ + t * ‖b - d‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg ht.1]
    _ ≤ 1 * ‖a - c‖ + 1 * ‖b - d‖ := add_le_add
      (mul_le_mul_of_nonneg_right (by linarith only [ht.1]) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_segmentPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : Continuous (segmentPoint a b) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem segmentAverage_norm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) {R M : ℝ} (hg : ∀ x, ‖x‖ ≤ R → ‖g x‖ ≤ M)
    {a b : E} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) : ‖segmentAverage g a b‖ ≤ M := by
  have hi : ∀ t ∈ uIoc (0 : ℝ) 1, ‖g (segmentPoint a b t)‖ ≤ M := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simp only [uIoc_of_le zero_le_one, mem_Ioc] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact hg _ (segmentPoint_norm_le ha hb ht')
  simpa only [segmentAverage, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem segmentAverage_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (hg : Continuous g) {R L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R → ‖g x - g y‖ ≤ L * ‖x - y‖)
    {a b c d : E} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hc : ‖c‖ ≤ R) (hd : ‖d‖ ≤ R) :
    ‖segmentAverage g a b - segmentAverage g c d‖ ≤ L * (‖a - c‖ + ‖b - d‖) := by
  unfold segmentAverage
  have hab : IntervalIntegrable (fun t => g (segmentPoint a b t)) volume 0 1 :=
    (hg.comp (continuous_segmentPoint a b)).intervalIntegrable 0 1
  have hcd : IntervalIntegrable (fun t => g (segmentPoint c d t)) volume 0 1 :=
    (hg.comp (continuous_segmentPoint c d)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hab hcd]
  have hi : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖g (segmentPoint a b t) - g (segmentPoint c d t)‖ ≤ L * (‖a - c‖ + ‖b - d‖) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simp only [uIoc_of_le zero_le_one, mem_Ioc] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact (hLip _ (segmentPoint_norm_le ha hb ht') _ (segmentPoint_norm_le hc hd ht')).trans
      (mul_le_mul_of_nonneg_left (segmentPoint_sub_bound a b c d ht') hL)
  simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_of_holder_bound {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    {f : X → F} {α C : ℝ} (hα : 0 < α)
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) : Continuous f := by
  have he := OAI.Analysis.PDE.Dirichlet.equicontinuous_of_uniform_holder (u := fun _ : Unit => f) hα (fun _ => hf)
  exact he.continuous ()

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1434

noncomputable section WrapFile1403
noncomputable section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_nonexpansive_convex_retraction {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K) :
    ∃ p : E → K, LipschitzWith 1 p ∧ ∀ x : K, p x = x := by
  choose p hp hmin using exists_norm_eq_iInf_of_complete_convex hne hc hconv
  have hchar (x : E) : ∀ y ∈ K, inner ℝ (x-p x) (y-p x) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv (hp x)).mp (hmin x)
  have hdist (x y : E) : ‖p x-p y‖ ≤ ‖x-y‖ := by
    let d := p x-p y
    have hx := hchar x (p y) (hp y)
    have hy := hchar y (p x) (hp x)
    have hx' : 0 ≤ inner ℝ (x-p x) d := by
      have hd : p y-p x = -d := by dsimp only [d]; abel
      rw [hd, inner_neg_right] at hx
      linarith
    have hy' : inner ℝ (y-p y) d ≤ 0 := hy
    have hid : (x-p x)-(y-p y) = (x-y)-d := by dsimp only [d]; abel
    have hh : ‖d‖^2 ≤ inner ℝ (x-y) d := by
      have hh : 0 ≤ inner ℝ ((x-p x)-(y-p y)) d := by
        rw [inner_sub_left]
        linarith
      rw [hid, inner_sub_left, real_inner_self_eq_norm_sq] at hh
      linarith
    have hCS := real_inner_le_norm (x-y) d
    by_cases hd : ‖d‖ = 0
    · simpa only [d, hd] using norm_nonneg (x-y)
    · have hdp : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
      apply (mul_le_mul_iff_right₀ hdp).mp
      nlinarith
  have hfix (x : K) : p x = (x : E) := by
    have h := hchar x x x.property
    rw [real_inner_self_eq_norm_sq] at h
    have hn : ‖(x:E)-p x‖ = 0 := by nlinarith [norm_nonneg ((x:E)-p x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  refine ⟨fun x => ⟨p x, hp x⟩, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using hdist x y
  · intro x
    exact Subtype.ext (hfix x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_convex_holder_extension {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K)
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap K F α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f x) ∧ ‖g‖ ≤ ‖f‖ := by
  obtain ⟨p, hp, hfix⟩ := exists_nonexpansive_convex_retraction hne hc hconv
  let v : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.value f (p x)) ((OAI.Analysis.Normed.Function.Holder.HolderMap.value f).continuous.comp hp.continuous)
    ‖f‖ (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (p x))
  have hv : ∀ x y, ‖v x-v y‖ ≤ ‖f‖*(dist x y)^α := by
    intro x y
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (p x) (p y)).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.rpow_le_rpow dist_nonneg (by simpa using hp.dist_le_mul x y) hα
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hv, ?_, ?_⟩
  · intro x
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value f (p x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f x
    rw [hfix]
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα v (norm_nonneg f) hv).trans
    apply max_le
    · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg f) _
    · exact le_rfl

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1403
