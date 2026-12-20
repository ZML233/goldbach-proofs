import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part056
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part063
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part064
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part065

noncomputable section WrapFile1902
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic

variable {E P V ι : Type*} {m : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_fourth_boundary_chart
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (e₀ : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r)
    (a : E) (hreg : fderiv ℝ r a ≠ 0) :
    ∃ (c : ℝ) (G Q : E → E) (δ : ℝ) (T : Fin m → E → E),
      0 < c ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ Q ∧ G 0 = a ∧
      (∀ z ∈ closedBall 0 2,
        ((fun y => Q (G y)) =ᶠ[𝓝 z] id) ∧ r (G z)-r a = -c*(e₀.symm z) k) ∧
      0 < δ ∧ (∀ i, ContDiff ℝ ∞ (T i)) ∧ (∀ i, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (T i)) ∧
      (∀ i, i ≠ k → ∀ x, r x=0 → fderiv ℝ r x (T i x)=0) ∧
      (∀ i z, z ∈ closedBall 0 δ →
        T i =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G Q (e₀ (EuclideanSpace.single i 1))) := by
  obtain ⟨c,G,Q,hc,hG,hQ,hG0,hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_physical_smooth_coordinate_chart e₀ k hr a hreg
  have h0 : (0 : E) ∈ closedBall 0 2 := mem_closedBall_self (by norm_num)
  let ℓ : E →L[ℝ] ℝ := (-c) •
    ((EuclideanSpace.proj k).comp e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = ℓ z := fun z hz => (hchart z hz).2
  have hv (i : Fin m) (hi : i ≠ k) : ℓ (e₀ (EuclideanSpace.single i 1)) = 0 := by
    simp [ℓ,Ne.symm hi]
  obtain ⟨δ,hδ,_,T,hT,hTp,htan,hTg⟩ := exists_latticePeriodic_chart_frame e lat hr hrp
    hG hQ hG0 (hchart 0 h0).1 ℓ hlevel k (fun i => e₀ (EuclideanSpace.single i 1)) hv
  exact ⟨c,G,Q,δ,T,hc,hG,hQ,hG0,hchart,hδ,hT,hTp,htan,hTg⟩

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourth_positive_chart_properties (e₀ : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m)
    {r : E → ℝ} {a : E} (hra : r a = 0) {c : ℝ} (hc : 0 < c) (G : E → E)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e₀.symm z) k) :
    (closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k) ⊆ closedBall 0 2) ∧
    MapsTo G (closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) {x | r x ≤ 0} ∧
    MapsTo G (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k) {x | r x < 0} := by
  have hclosed (z : E) (hz : z ∈ closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) :
      e₀.symm z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2) := by
    rw [OAI.Analysis.PDE.Elliptic.closure_positiveIsometryHalfPatch] at hz
    exact hz
  have hball (z : E) (hz : z ∈ closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) :
      z ∈ closedBall 0 2 := by
    have hnz : ‖z‖ ≤ (1/2 : ℝ) := by
      simpa only [mem_closedBall,dist_zero_right,e₀.symm.norm_map] using (hclosed z hz).1
    simpa only [mem_closedBall,dist_zero_right] using hnz.trans (by norm_num)
  refine ⟨fun z hz => hball z hz,?_,?_⟩
  · intro z hz
    have he := hlevel z (hball z hz)
    have hp : 0 ≤ e₀.symm z k := (hclosed z hz).2
    change r (G z) ≤ 0
    rw [hra,sub_zero] at he
    nlinarith
  · intro z hz
    have hp : 0 < e₀.symm z k := hz.2
    have he := hlevel z (hball z (subset_closure hz))
    change r (G z) < 0
    rw [hra,sub_zero] at he
    nlinarith

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1902

noncomputable section WrapFile1999
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set Z} {r : E → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedJointFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedJointFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedJointSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedJointSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

omit [Nontrivial E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_joint_value_closed (hU : IsOpen U) (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 2 (fun p : Z × E => boundedZeroExtension (C2Holder.value (u p.1)) p.2)
      (U ×ˢ {x | r x ≤ 0}) := by
  exact joint_linear_bcf_contDiff_two_within hU (Subset.rfl)
    (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))
    (C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := α))
    (C2Holder.secondDerivativeCLM (F := F) (hΩK := hΩK) (α := α))
    (fun v x hx => (OAI.Analysis.PDE.Dirichlet.c2Holder_closed_derivative_fields hr hreg v hx).1)
    (fun v x hx => (OAI.Analysis.PDE.Dirichlet.c2Holder_closed_derivative_fields hr hreg v hx).2) u hu

omit [Nontrivial E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivWithinAt_joint_value_closed (hU : IsOpen U) (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ 1 u U)
    (p : Z × E) (hp : p ∈ U ×ˢ {x | r x ≤ 0}) :
    HasFDerivWithinAt (fun q : Z × E => boundedZeroExtension (C2Holder.value (u q.1)) q.2)
      (jointJetDerivative (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))
        (C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := α)) u p)
      (U ×ˢ {x | r x ≤ 0}) p :=
  (joint_linear_bcf_contDiff_one_within hU Subset.rfl
    (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))
    (C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := α))
    (fun v _ hx => (OAI.Analysis.PDE.Dirichlet.c2Holder_closed_derivative_fields hr hreg v hx).1) u hu).2 p hp

omit [Nontrivial E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_joint_value_parameterDirections_closed
    (hU : IsOpen U) (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ ∞ u U) (ws : List Z) :
    ContDiffOn ℝ 2 (fun p : Z × E =>
      boundedZeroExtension (C2Holder.value (parameterDirections u ws p.1)) p.2)
      (U ×ˢ {x | r x ≤ 0}) :=
  C2Holder.contDiffOn_joint_value_closed hU hr hreg (parameterDirections u ws)
    ((contDiffOn_parameterDirections hU u hu ws).of_le (by simp))

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1999

noncomputable section WrapFile2000
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {Z E F X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set Z} {S : Set X} {r : E → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

omit [Nontrivial E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_joint_value_closed_chart
    (hU : IsOpen U) (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ 2 u U)
    (G : X → E) (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0}) :
    ContDiffOn ℝ 2 (fun p : Z × X => boundedZeroExtension (C2Holder.value (u p.1)) (G p.2))
      (U ×ˢ S) := by
  have hmap : ContDiffOn ℝ 2 (fun p : Z × X => (p.1,G p.2)) (U ×ˢ S) :=
    contDiffOn_fst.prodMk (hG.comp contDiffOn_snd (fun p hp => hp.2))
  exact (C2Holder.contDiffOn_joint_value_closed hU hr hreg u hu).comp hmap
    (fun p hp => ⟨hp.1,hGS hp.2⟩)

omit [Nontrivial E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_joint_value_parameterDirections_closed_chart
    (hU : IsOpen U) (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ ∞ u U) (ws : List Z)
    (G : X → E) (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0}) :
    ContDiffOn ℝ 2 (fun p : Z × X =>
      boundedZeroExtension (C2Holder.value (parameterDirections u ws p.1)) (G p.2)) (U ×ˢ S) :=
  C2Holder.contDiffOn_joint_value_closed_chart hU hr hreg (parameterDirections u ws)
    ((contDiffOn_parameterDirections hU u hu ws).of_le (by simp)) G hG hGS

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile2000

noncomputable section WrapFile2007
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set Z} {r : E → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extensionFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extensionFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extensionSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extensionSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_joint_C2_extension_near_parameter
    (hU : IsOpen U) (hr : ContDiff ℝ ∞ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ 2 u U)
    (z₀ : Z) (hz₀ : z₀ ∈ U) :
    ∃ V : Set Z, IsOpen V ∧ z₀ ∈ V ∧ V ⊆ U ∧
      ∃ g : Z × E → F, ContDiff ℝ 2 g ∧
        ∀ z ∈ V, ∀ x, r x ≤ 0 → g (z,x) = boundedZeroExtension (C2Holder.value (u z)) x := by
  have huz : ContDiffAt ℝ 2 u z₀ := (hu z₀ hz₀).contDiffAt (hU.mem_nhds hz₀)
  obtain ⟨a,ha,haeq⟩ := OAI.Analysis.PDE.Elliptic.exists_contDiff_extension_near_compact
    (K := {z₀}) isCompact_singleton (fun z hz => by
      have hzz : z = z₀ := mem_singleton_iff.mp hz
      subst z
      exact huz)
  obtain ⟨V,hV,hVopen,hzV⟩ := mem_nhds_iff.mp (haeq z₀ (mem_singleton z₀))
  let R : Z × E → ℝ := fun p => r p.2
  have hR : ContDiff ℝ ∞ R := hr.comp contDiff_snd
  have hRreg : ∀ p, R p = 0 → fderiv ℝ R p ≠ 0 := by
    intro p hp hz
    have hD : fderiv ℝ R p = (fderiv ℝ r p.2).comp (ContinuousLinearMap.snd ℝ Z E) :=
      ((hr.differentiable (by simp) p.2).hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ Z E).hasFDerivAt).fderiv
    apply hreg p.2 hp
    ext v
    have hv := congrArg (fun L : Z × E →L[ℝ] ℝ => L (0,v)) hz
    rw [hD] at hv
    change fderiv ℝ r p.2 v = 0 at hv
    exact hv
  have hS : (univ : Set Z) ×ˢ {x | r x ≤ 0} = {p | R p ≤ 0} := by
    ext p
    simp [R]
  have hj : ContDiffOn ℝ 2
      (fun p : Z × E => boundedZeroExtension (C2Holder.value (a p.1)) p.2) {p | R p ≤ 0} := by
    rw [← hS]
    exact C2Holder.contDiffOn_joint_value_closed isOpen_univ (hr.of_le (by simp)) hreg a ha.contDiffOn
  obtain ⟨g,hg,hga⟩ := OAI.Analysis.Calculus.FiniteExtension.exists_contDiff_extension_regular_sublevel_normed
    R hR hRreg (fun p : Z × E => boundedZeroExtension (C2Holder.value (a p.1)) p.2) hj
  refine ⟨V ∩ U,hVopen.inter hU,⟨hzV,hz₀⟩,inter_subset_right,g,hg,?_⟩
  intro z hz x hx
  have he : a z = u z := hV hz.1
  simpa only [he] using hga (z,x) hx

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile2007

noncomputable section WrapFile0262
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem operator_half_moment_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x ↦ g x + h x) y = T g y + T h y)
    {A B : ℝ≥0∞}
    (h1 : ∀ g, Integrable g μ → (∫⁻ y, ‖T g y‖ₑ ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ)
    (h2 : ∀ g, Integrable g μ → MemLp g 2 μ →
      (∫⁻ y, ‖T g y‖ₑ ^ (2 : ℝ) ∂ν) ≤ B * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ)
    {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ y, ENNReal.ofReal (‖T f y‖ / 2) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have H := power_moment_le_of_two_truncations μ ν hf.norm
    ((hTm f hf1).norm.div_const 2) (fun x ↦ norm_nonneg _) (fun y ↦ by positivity) hp hp2
      (A := A) (B := B)
  simp only [ofReal_norm] at H
  apply H
  intro t ht
  have hhi := integrable_amplitudeHigh hf hf1 t
  have hlo := integrable_amplitudeLow hf hf1 t
  have hlo2 := memLp_amplitudeLow_two hf hf1 ht.le
  have htriangle (y : Y) : ‖T f y‖ ≤
      ‖T (amplitudeHigh f t) y‖ + ‖T (amplitudeLow f t) y‖ := by
    have heq := hadd (amplitudeHigh f t) (amplitudeLow f t) hhi hlo y
    rw [amplitudeHigh_add_low] at heq
    rw [heq]
    exact norm_add_le _ _
  have hhigh : ν {y | t < ‖T (amplitudeHigh f t) y‖} ≤
      A / ENNReal.ofReal t * ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ∂μ := by
    have HM := measure_norm_gt_le_moment ν (hTm _ hhi) (by norm_num : (0 : ℝ) < 1) ht
    simp only [ENNReal.rpow_one] at HM
    calc
      _ ≤ (∫⁻ y, ‖T (amplitudeHigh f t) y‖ₑ ∂ν) / ENNReal.ofReal t := HM
      _ ≤ (A * ∫⁻ x, ‖amplitudeHigh f t x‖ₑ ∂μ) / ENNReal.ofReal t := by gcongr; exact h1 _ hhi
      _ = _ := by rw [lintegral_amplitudeHigh μ hf]; simp only [div_eq_mul_inv]; ring
  have hlow : ν {y | t < ‖T (amplitudeLow f t) y‖} ≤
      B / ENNReal.ofReal t ^ (2 : ℝ) *
        ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    calc
      _ ≤ (∫⁻ y, ‖T (amplitudeLow f t) y‖ₑ ^ (2 : ℝ) ∂ν) / ENNReal.ofReal t ^ (2 : ℝ) :=
        measure_norm_gt_le_moment ν (hTm _ hlo) (by norm_num) ht
      _ ≤ (B * ∫⁻ x, ‖amplitudeLow f t x‖ₑ ^ (2 : ℝ) ∂μ) /
          ENNReal.ofReal t ^ (2 : ℝ) := by gcongr; exact h2 _ hlo hlo2
      _ = _ := by rw [lintegral_amplitudeLow_sq μ hf]; simp only [div_eq_mul_inv]; ring
  calc
    _ ≤ ν ({y | t < ‖T (amplitudeHigh f t) y‖} ∪ {y | t < ‖T (amplitudeLow f t) y‖}) := by
      apply measure_mono
      intro y hy
      change t < ‖T f y‖ / 2 at hy
      by_contra hc
      have hc' := not_or.mp hc
      have hh : ‖T (amplitudeHigh f t) y‖ ≤ t := le_of_not_gt hc'.1
      have hl : ‖T (amplitudeLow f t) y‖ ≤ t := le_of_not_gt hc'.2
      have := htriangle y
      linarith
    _ ≤ ν {y | t < ‖T (amplitudeHigh f t) y‖} + ν {y | t < ‖T (amplitudeLow f t) y‖} :=
      measure_union_le _ _
    _ ≤ _ := add_le_add hhigh hlow

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_le_of_half_moment
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    {f : X → ℂ} {u : Y → ℂ} (hf : AEStronglyMeasurable f μ) (hu : Measurable u)
    {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞}
    (h : (∫⁻ y, ENNReal.ofReal (‖u y‖ / 2) ^ p ∂ν) ≤
      C * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) :
    eLpNorm u (ENNReal.ofReal p) ν ≤
      2 * C ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (‖u y‖ / 2) ^ p) :=
    (hu.norm.div_const 2).ennreal_ofReal.pow_const p
  have H : eLpNorm u (ENNReal.ofReal p) ν ^ p ≤
      ((2 : ℝ≥0∞) ^ p * C) * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hu.aestronglyMeasurable,
      OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hf]
    calc
      _ = ∫⁻ y, (2 : ℝ≥0∞) ^ p * ENNReal.ofReal (‖u y‖ / 2) ^ p ∂ν := by
        apply lintegral_congr
        intro y
        have hx : ENNReal.ofReal ‖u y‖ = ENNReal.ofReal (2 : ℝ) *
            ENNReal.ofReal (‖u y‖ / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
        rw [ofReal_norm, ENNReal.ofReal_ofNat] at hx
        rw [hx, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      _ = (2 : ℝ≥0∞) ^ p * ∫⁻ y, ENNReal.ofReal (‖u y‖ / 2) ^ p ∂ν :=
        lintegral_const_mul _ hm
      _ ≤ (2 : ℝ≥0∞) ^ p * (C * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) := by gcongr
      _ = _ := by ring
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp))
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hp)),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_operator_le_of_L1_L2
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x ↦ g x + h x) y = T g y + T h y)
    {A B : ℝ≥0∞}
    (h1 : ∀ g, Integrable g μ → (∫⁻ y, ‖T g y‖ₑ ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ)
    (h2 : ∀ g, Integrable g μ → MemLp g 2 μ →
      (∫⁻ y, ‖T g y‖ₑ ^ (2 : ℝ) ∂ν) ≤ B * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ)
    {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    eLpNorm (T f) (ENNReal.ofReal p) ν ≤
      2 * (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) ^ (1 / p) *
        eLpNorm f (ENNReal.ofReal p) μ :=
  eLpNorm_le_of_half_moment μ ν hf.aestronglyMeasurable (hTm f hf1) (by linarith)
    (operator_half_moment_le μ ν T hTm hadd h1 h2 hf hf1 hp hp2)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0262

noncomputable section WrapFile0263
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moment_amplitudeHigh {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeHigh f t x‖ₑ ^ q ∂μ) =
      ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q ∂μ := by
  rw [← lintegral_indicator (measurableSet_lt measurable_const hf.norm)]
  congr 1
  funext x
  by_cases hx : t < ‖f x‖ <;> simp [OAI.Analysis.Fourier.Restriction.amplitudeHigh,hx,hq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moment_amplitudeLow {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeLow f t x‖ₑ ^ q ∂μ) =
      ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q ∂μ := by
  rw [← lintegral_indicator (measurableSet_le hf.norm measurable_const)]
  congr 1
  funext x
  by_cases hx : ‖f x‖ ≤ t <;> simp [OAI.Analysis.Fourier.Restriction.amplitudeLow,hx,hq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem operator_two_moment_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {p q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (h₀p : q₀ < p) (hp₁ : p < q₁)
    {A B : ℝ≥0∞}
    (h0 : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ → MemLp g (.ofReal q₁) μ →
      (∫⁻ y, ‖T g y‖ₑ ^ q₀ ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ^ q₀ ∂μ)
    (h1 : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ → MemLp g (.ofReal q₁) μ →
      (∫⁻ y, ‖T g y‖ₑ ^ q₁ ∂ν) ≤ B * ∫⁻ x, ‖g x‖ₑ ^ q₁ ∂μ)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ)
    (hf0 : MemLp f (.ofReal q₀) μ) (hf1 : MemLp f (.ofReal q₁) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤
      2 * (A * .ofReal (p / (p - q₀)) + B * .ofReal (p / (q₁ - p))) ^ (1 / p) *
        eLpNorm f (.ofReal p) μ := by
  have hp : 0 < p := hq₀.trans h₀p
  have hq₁ : 0 < q₁ := hp.trans hp₁
  apply OAI.Analysis.Fourier.Restriction.eLpNorm_le_of_half_moment μ ν hf.aestronglyMeasurable (hTm f hf hfi) hp
  have H := power_moment_le_of_two_tails μ ν hf.norm ((hTm f hf hfi).norm.div_const 2)
    (fun x => norm_nonneg _) (fun y => by positivity) hq₀ h₀p hp₁ (A := A) (B := B)
  simp only [ofReal_norm] at H
  apply H
  intro t ht
  have hsH : MeasurableSet {x | t < ‖f x‖} := measurableSet_lt measurable_const hf.norm
  have hsL : MeasurableSet {x | ‖f x‖ ≤ t} := measurableSet_le hf.norm measurable_const
  have hmH : Measurable (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) := hf.indicator hsH
  have hmL : Measurable (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) := hf.indicator hsL
  have hiH := OAI.Analysis.Fourier.Restriction.integrable_amplitudeHigh hf hfi t
  have hiL := OAI.Analysis.Fourier.Restriction.integrable_amplitudeLow hf hfi t
  have hH := h0 _ hmH hiH (hf0.indicator hsH.nullMeasurableSet) (hf1.indicator hsH.nullMeasurableSet)
  have hL := h1 _ hmL hiL (hf0.indicator hsL.nullMeasurableSet) (hf1.indicator hsL.nullMeasurableSet)
  have high : ν {y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖} ≤
      A / .ofReal t ^ q₀ * ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ := by
    calc
      _ ≤ (∫⁻ y, ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖ₑ ^ q₀ ∂ν) / .ofReal t ^ q₀ :=
        OAI.Analysis.Fourier.Restriction.measure_norm_gt_le_moment ν (hTm _ hmH hiH) hq₀ ht
      _ ≤ (A * ∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeHigh f t x‖ₑ ^ q₀ ∂μ) / .ofReal t ^ q₀ := by gcongr
      _ = _ := by rw [moment_amplitudeHigh μ hf t hq₀]; simp only [div_eq_mul_inv]; ring
  have low : ν {y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y‖} ≤
      B / .ofReal t ^ q₁ * ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ := by
    calc
      _ ≤ (∫⁻ y, ‖T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y‖ₑ ^ q₁ ∂ν) / .ofReal t ^ q₁ :=
        OAI.Analysis.Fourier.Restriction.measure_norm_gt_le_moment ν (hTm _ hmL hiL) hq₁ ht
      _ ≤ (B * ∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeLow f t x‖ₑ ^ q₁ ∂μ) / .ofReal t ^ q₁ := by gcongr
      _ = _ := by rw [moment_amplitudeLow μ hf t hq₁]; simp only [div_eq_mul_inv]; ring
  calc
    _ ≤ ν ({y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖} ∪ {y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y‖}) := by
      apply measure_mono
      intro y hy
      have he := hadd (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) hiH hiL y
      rw [OAI.Analysis.Fourier.Restriction.amplitudeHigh_add_low] at he
      have hn := norm_add_le (T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y) (T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y)
      rw [← he] at hn
      by_contra hc
      have hc' := not_or.mp hc
      have hh : ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖ ≤ t := le_of_not_gt hc'.1
      have hl : ‖T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y‖ ≤ t := le_of_not_gt hc'.2
      change t < ‖T f y‖ / 2 at hy
      linarith
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add high low)

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0263

noncomputable section WrapFile0264
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem operator_infinity_moment_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {p q : ℝ} (hq : 0 < q) (hqp : q < p) {A : ℝ≥0∞}
    (hqbound : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q) μ →
      (∫⁻ y, ‖T g y‖ₑ ^ q ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ)
    (hinf : ∀ g, Measurable g → Integrable g μ → ∀ t : ℝ, 0 < t →
      (∀ x, ‖g x‖ ≤ t) → ∀ᵐ y ∂ν, ‖T g y‖ ≤ t)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ) (hfq : MemLp f (.ofReal q) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤
      2 * (A * .ofReal (p / (p - q))) ^ (1 / p) * eLpNorm f (.ofReal p) μ := by
  have hp : 0 < p := hq.trans hqp
  apply OAI.Analysis.Fourier.Restriction.eLpNorm_le_of_half_moment μ ν hf.aestronglyMeasurable (hTm f hf hfi) hp
  have H := power_moment_le_of_tail μ ν hf.norm ((hTm f hf hfi).norm.div_const 2)
    (fun x => norm_nonneg _) (fun y => by positivity) hq hqp (A := A)
  simp only [ofReal_norm] at H
  apply H
  intro t ht
  have hsH : MeasurableSet {x | t < ‖f x‖} := measurableSet_lt measurable_const hf.norm
  have hsL : MeasurableSet {x | ‖f x‖ ≤ t} := measurableSet_le hf.norm measurable_const
  have hmH : Measurable (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) := hf.indicator hsH
  have hmL : Measurable (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) := hf.indicator hsL
  have hiH := OAI.Analysis.Fourier.Restriction.integrable_amplitudeHigh hf hfi t
  have hiL := OAI.Analysis.Fourier.Restriction.integrable_amplitudeLow hf hfi t
  have hH := hqbound _ hmH hiH (hfq.indicator hsH.nullMeasurableSet)
  have hL := hinf _ hmL hiL t ht (fun x => by
    by_cases hx : ‖f x‖ ≤ t
    · simp [OAI.Analysis.Fourier.Restriction.amplitudeLow, hx]
    · simpa [OAI.Analysis.Fourier.Restriction.amplitudeLow, hx] using ht.le)
  calc
    _ ≤ ν {y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖} := by
      apply measure_mono_ae
      filter_upwards [hL] with y hlow
      intro hy
      have he := hadd (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) hiH hiL y
      rw [OAI.Analysis.Fourier.Restriction.amplitudeHigh_add_low] at he
      have hn := norm_add_le (T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y) (T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y)
      rw [← he] at hn
      change t < ‖T f y‖ / 2 at hy
      change t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖
      linarith
    _ ≤ (∫⁻ y, ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖ₑ ^ q ∂ν) / .ofReal t ^ q :=
      OAI.Analysis.Fourier.Restriction.measure_norm_gt_le_moment ν (hTm _ hmH hiH) hq ht
    _ ≤ (A * ∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeHigh f t x‖ₑ ^ q ∂μ) / .ofReal t ^ q := by gcongr
    _ = _ := by rw [moment_amplitudeHigh μ hf t hq]; simp only [div_eq_mul_inv]; ring

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0264

noncomputable section WrapFile0265
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moment_le_of_norm_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {f : X → ℂ} {g : Y → ℂ}
    (hf : Measurable f) (hg : Measurable g) {q : ℝ} (hq : 0 < q) {A : ℝ≥0∞}
    (hb : eLpNorm g (.ofReal q) ν ≤ A * eLpNorm f (.ofReal q) μ) :
    (∫⁻ y, ‖g y‖ₑ ^ q ∂ν) ≤ A ^ q * ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
  have H := ENNReal.rpow_le_rpow hb hq.le
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq hf.aestronglyMeasurable,
    OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq hg.aestronglyMeasurable] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_real_normalized_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) (p : ℝ≥0∞) {M : ℝ} (hM : 0 < M)
    {A N : ℝ≥0∞} (hf : eLpNorm f p μ ≤ A * N) :
    eLpNorm (M⁻¹ • f) p μ ≤ (.ofReal M)⁻¹ * A * N := by
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hM.le),
    ENNReal.ofReal_inv_of_pos hM]
  exact (mul_le_mul' le_rfl hf).trans_eq (mul_assoc _ _ _).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_restore_real_scale {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) (p : ℝ≥0∞) {M : ℝ} (hM : 0 < M) :
    eLpNorm f p μ = .ofReal M * eLpNorm (M⁻¹ • f) p μ := by
  have he : f = M • (M⁻¹ • f) := by simp [smul_smul, hM.ne']
  conv_lhs => rw [he]
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hM.le]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def finiteInterpolationConstant (q₀ p q₁ : ℝ) : ℝ≥0∞ :=
  2 * (.ofReal (p / (p - q₀)) + .ofReal (p / (q₁ - p))) ^ (1 / p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finiteInterpolationConstant_ne_top {q₀ p q₁ : ℝ} (hp : 0 < p) :
    finiteInterpolationConstant q₀ p q₁ ≠ ⊤ := by
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg
    (by positivity) (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem operator_common_endpoint_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {q₀ p q₁ M : ℝ} (hq₀ : 0 < q₀) (h0p : q₀ < p) (hp1 : p < q₁) (hM : 0 < M)
    (hbound₀ : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ →
      MemLp g (.ofReal q₁) μ → eLpNorm (T g) (.ofReal q₀) ν ≤ .ofReal M * eLpNorm g (.ofReal q₀) μ)
    (hbound₁ : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ →
      MemLp g (.ofReal q₁) μ → eLpNorm (T g) (.ofReal q₁) ν ≤ .ofReal M * eLpNorm g (.ofReal q₁) μ)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ)
    (hf₀ : MemLp f (.ofReal q₀) μ) (hf₁ : MemLp f (.ofReal q₁) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤
      finiteInterpolationConstant q₀ p q₁ * .ofReal M * eLpNorm f (.ofReal p) μ := by
  let S : (X → ℂ) → Y → ℂ := fun g => M⁻¹ • T g
  have hSm : ∀ g, Measurable g → Integrable g μ → Measurable (S g) :=
    fun g hg hi => (hTm g hg hi).const_smul _
  have hSa : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      S (fun x => g x + h x) y = S g y + S h y := by
    intro g h hg hh y
    change M⁻¹ • T (fun x => g x + h x) y = M⁻¹ • T g y + M⁻¹ • T h y
    rw [hadd g h hg hh, smul_add]
  have hn {q : ℝ} {g : X → ℂ}
      (hb : eLpNorm (T g) (.ofReal q) ν ≤ .ofReal M * eLpNorm g (.ofReal q) μ) :
      eLpNorm (S g) (.ofReal q) ν ≤ 1 * eLpNorm g (.ofReal q) μ := by
    exact (norm_real_normalized_le ν (T g) (.ofReal q) hM hb).trans_eq (by
      rw [ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top])
  have H := operator_two_moment_bound μ ν S hSm hSa hq₀ h0p hp1
    (A := 1) (B := 1)
    (fun g hg hi h0 h1 => by
      simpa only [ENNReal.one_rpow] using (moment_le_of_norm_le μ ν hg (hSm g hg hi)
        hq₀ (hn (hbound₀ g hg hi h0 h1))))
    (fun g hg hi h0 h1 => by
      simpa only [ENNReal.one_rpow] using (moment_le_of_norm_le μ ν hg (hSm g hg hi)
        (hq₀.trans (h0p.trans hp1)) (hn (hbound₁ g hg hi h0 h1))))
    hf hfi hf₀ hf₁
  rw [norm_restore_real_scale ν (T f) (.ofReal p) hM]
  have H' := mul_le_mul' (le_refl (.ofReal M)) H
  simpa only [S, one_mul, finiteInterpolationConstant] using H'.trans_eq (by ring_nf)

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0265

noncomputable section WrapFile0266
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem observation_norm_le_of_slices {n : ℕ} {u : Space n × ℝ → ℂ}
    (hu : Measurable u) {p : ℝ} (hp : 0 < p) {A : ℝ≥0∞}
    (hbound : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (fun x => u (x,t)) (.ofReal p) volume ≤ A) :
    eLpNorm u (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A := by
  have H : (∫⁻ z, ‖u z‖ₑ ^ p ∂OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A ^ p := by
    rw [OAI.Analysis.Fourier.LocalSmoothing.observationMeasure, lintegral_prod_symm' _ (hu.enorm.pow_const p)]
    calc
      _ ≤ ∫⁻ t in Icc (1 : ℝ) 2, A ^ p := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have h := ENNReal.rpow_le_rpow (hbound t ht) hp.le
        have hm : Measurable (fun x : Space n => u (x,t)) :=
          hu.comp (measurable_id.prodMk measurable_const)
        rwa [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hm.aestronglyMeasurable] at h
      _ = _ := by norm_num [Real.volume_Icc]
  have H' := ENNReal.rpow_le_rpow H (show 0 ≤ 1 / p by positivity)
  simpa only [← OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hu.aestronglyMeasurable,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem observation_ae_time {n : ℕ} :
    ∀ᵐ z : Space n × ℝ ∂OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n, z.2 ∈ Icc (1 : ℝ) 2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).mpr
  exact Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Icc

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0266

noncomputable section WrapFile0540
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def infinityInterpolationConstant (q p : ℝ) : ℝ≥0∞ :=
  2 * (.ofReal (p / (p - q))) ^ (1 / p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem infinityInterpolationConstant_ne_top {q p : ℝ} (hp : 0 < p) :
    infinityInterpolationConstant q p ≠ ⊤ := by
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg
    (by positivity) ENNReal.ofReal_ne_top)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem operator_finite_infinity_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {q p A B : ℝ} (hq : 0 < q) (hqp : q < p) (hA : 0 < A) (hB : 0 < B)
    (hbound : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q) μ →
      eLpNorm (T g) (.ofReal q) ν ≤ .ofReal A * eLpNorm g (.ofReal q) μ)
    (hinf : ∀ g, Measurable g → Integrable g μ → ∀ t : ℝ, 0 < t →
      (∀ x, ‖g x‖ ≤ t) → ∀ᵐ y ∂ν, ‖T g y‖ ≤ B * t)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ) (hfq : MemLp f (.ofReal q) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤ infinityInterpolationConstant q p *
      .ofReal (A ^ (q / p) * B ^ (1 - q / p)) * eLpNorm f (.ofReal p) μ := by
  let S : (X → ℂ) → Y → ℂ := fun g => B⁻¹ • T g
  have hSm : ∀ g, Measurable g → Integrable g μ → Measurable (S g) :=
    fun g hg hi => (hTm g hg hi).const_smul _
  have hSa : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      S (fun x => g x + h x) y = S g y + S h y := by
    intro g h hg hh y
    change B⁻¹ • T (fun x => g x + h x) y = B⁻¹ • T g y + B⁻¹ • T h y
    rw [hadd g h hg hh, smul_add]
  have hSb : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q) μ →
      (∫⁻ y, ‖S g y‖ₑ ^ q ∂ν) ≤ (.ofReal (B⁻¹ * A)) ^ q * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := by
    intro g hg hi hqg
    apply moment_le_of_norm_le μ ν hg (hSm g hg hi) hq
    have H := norm_real_normalized_le ν (T g) (.ofReal q) hB (hbound g hg hi hqg)
    simpa only [S, ENNReal.ofReal_mul (inv_nonneg.mpr hB.le),
      ENNReal.ofReal_inv_of_pos hB] using H
  have hSi : ∀ g, Measurable g → Integrable g μ → ∀ t : ℝ, 0 < t →
      (∀ x, ‖g x‖ ≤ t) → ∀ᵐ y ∂ν, ‖S g y‖ ≤ t := by
    intro g hg hi t ht hb
    filter_upwards [hinf g hg hi t ht hb] with y hy
    change ‖B⁻¹ • T g y‖ ≤ t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB)]
    calc
      _ ≤ B⁻¹ * (B * t) := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hB.le)
      _ = t := by field_simp
  have H := operator_infinity_moment_bound μ ν S hSm hSa hq hqp hSb hSi hf hfi hfq
  rw [norm_restore_real_scale ν (T f) (.ofReal p) hB]
  refine (mul_le_mul' (le_refl (.ofReal B)) H).trans_eq ?_
  have hp : 0 < p := hq.trans hqp
  have hc : B * (B⁻¹ * A) ^ (q / p) = A ^ (q / p) * B ^ (1 - q / p) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hB.le) hA.le, Real.inv_rpow hB.le,
      Real.rpow_sub hB]
    simp only [Real.rpow_one]
    ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p by positivity),
    ← ENNReal.rpow_mul]
  rw [show q * (1 / p) = q / p by ring]
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.mpr hB.le) hA.le)
    (div_nonneg hq.le hp.le)]
  unfold infinityInterpolationConstant
  rw [show .ofReal B * (2 * (.ofReal ((B⁻¹ * A) ^ (q / p)) *
      (.ofReal (p / (p - q))) ^ (1 / p)) * eLpNorm f (.ofReal p) μ) =
      (2 * (.ofReal (p / (p - q))) ^ (1 / p)) *
        (.ofReal B * .ofReal ((B⁻¹ * A) ^ (q / p))) * eLpNorm f (.ofReal p) μ by ring]
  rw [← ENNReal.ofReal_mul hB.le, hc]

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0540
