import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part033
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part036
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part037
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part039
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part040

noncomputable section WrapFile0889
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_lattice_vector_extension_near
    {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {U : Set E} (hU : IsOpen U)
    (hCU : ∀ x, (e x).2 ∈ C → x ∈ U)
    (u : E → F) (hu : ContDiffOn ℝ ∞ u U) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      ∀ x, (e x).2 ∈ C → g =ᶠ[𝓝 x] u := by
  let A : F ≃L[ℝ] (Fin (finrank ℝ F) → ℝ) :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  have hc (i : Fin (finrank ℝ F)) : ContDiffOn ℝ ∞ (fun x => A (u x) i) U := by
    let ev : (Fin (finrank ℝ F) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact ev.contDiff.comp_contDiffOn (A.contDiff.comp_contDiffOn hu)
  have hp (i : Fin (finrank ℝ F)) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => A (u x) i) :=
    huper.comp (fun v => A v i)
  choose g hg hgp hgu using fun i =>
    exists_smooth_lattice_extension_near e b hC hU hCU (fun x => A (u x) i) (hc i) (hp i)
  refine ⟨fun x => A.symm (fun i => g i x), A.symm.contDiff.comp (contDiff_pi.mpr hg), ?_, ?_⟩
  · intro x l
    apply congrArg A.symm
    funext i
    exact hgp i x l
  · intro x hx
    have he : ∀ᶠ y in 𝓝 x, ∀ i, g i y = A (u y) i :=
      Filter.eventually_all.mpr (fun i => hgu i x hx)
    filter_upwards [he] with y hy
    exact A.symm_apply_eq.mpr (funext hy)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0889

noncomputable section WrapFile0890
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

variable {Z E P V F ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def parameterLatticeSplit (e : E ≃L[ℝ] P × V) : (Z × E) ≃L[ℝ] P × (Z × V) where
  toFun p := ((e p.2).1, p.1, (e p.2).2)
  invFun p := (p.2.1, e.symm (p.1,p.2.2))
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [Prod.mk_add_mk]
  map_smul' c p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterLatticeSplit_apply (e : E ≃L[ℝ] P × V) (p : Z × E) :
    parameterLatticeSplit e p = ((e p.2).1, p.1, (e p.2).2) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterLatticeSplit_symm (e : E ≃L[ℝ] P × V) (p : P × (Z × V)) :
    (parameterLatticeSplit e).symm p = (p.2.1, e.symm (p.1,p.2.2)) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameter_latticePeriodic_iff (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : Z × E → F) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (parameterLatticeSplit e) b f ↔
      ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (z,x)) := by
  constructor
  · intro hf z x l
    exact hf (z,x) l
  · intro hf p l
    exact hf p.1 p.2 l

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_parameter_lattice_extension
    [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {T : Set Z} (hT : IsCompact T) {C : Set V} (hC : IsCompact C)
    {U : Set (Z × E)} (hU : IsOpen U)
    (hCU : ∀ z ∈ T, ∀ x, (e x).2 ∈ C → (z,x) ∈ U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f U)
    (hfp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (z,x))) :
    ∃ g : Z × E → F, ContDiff ℝ ∞ g ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => g (z,x))) ∧
      ∀ z ∈ T, ∀ x, (e x).2 ∈ C → g =ᶠ[𝓝 (z,x)] f := by
  obtain ⟨g, hg, hgp, hgf⟩ := OAI.Analysis.PDE.Concentration.exists_smooth_lattice_vector_extension_near
    (parameterLatticeSplit e) b (hT.prod hC) hU
    (fun p hp => hCU p.1 hp.1 p.2 hp.2) f hf
    ((parameter_latticePeriodic_iff e b f).mpr hfp)
  exact ⟨g, hg, (parameter_latticePeriodic_iff e b g).mp hgp,
    fun z hz x hx => hgf (z,x) ⟨hz,hx⟩⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0890

noncomputable section WrapFile1992
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def zeroEvalCLM (K : Set E) (x : E) : (K →ᵇ F) →L[ℝ] F := by
  classical
  exact if hx : x ∈ K then BoundedContinuousFunction.evalCLM ℝ ⟨x,hx⟩ else 0

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem zeroEvalCLM_apply (K : Set E) (x : E) (f : K →ᵇ F) :
    zeroEvalCLM K x f = boundedZeroExtension f x := by
  classical
  by_cases hx : x ∈ K
  · simp only [zeroEvalCLM,dite_eq_left hx]
    exact (boundedZeroExtension_apply f hx).symm
  · simp [zeroEvalCLM,boundedZeroExtension,OAI.Analysis.PDE.Dirichlet.zeroExtend,hx]

omit [NormedSpace ℝ Z] [NormedSpace ℝ E] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousOn_joint_bcf {U : Set Z} {Ω K : Set E} (hΩK : Ω ⊆ K)
    (a : Z → K →ᵇ F) (ha : ContinuousOn a U) :
    ContinuousOn (fun p : Z × E => boundedZeroExtension (a p.1) p.2) (U ×ˢ Ω) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hz : Continuous (fun p : U ×ˢ Ω => (⟨p.val.1,p.property.1⟩ : U)) :=
    continuous_subtype_val.fst.subtype_mk _
  have hx : Continuous (fun p : U ×ˢ Ω => (⟨p.val.2,hΩK p.property.2⟩ : K)) :=
    continuous_subtype_val.snd.subtype_mk _
  have harest := continuousOn_iff_continuous_domRestrict.mp ha
  have he := continuous_eval.comp ((harest.comp hz).prodMk hx)
  convert he using 1
  funext p
  exact boundedZeroExtension_apply (a p.val.1) (hΩK p.property.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def jointBCFDerivative {K : Set E} (a : Z → K →ᵇ F)
    (b : Z → K →ᵇ (E →L[ℝ] F)) (p : Z × E) : Z × E →L[ℝ] F :=
  ((zeroEvalCLM K p.2).comp (fderiv ℝ a p.1)).coprod
    (boundedZeroExtension (b p.1) p.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem jointBCFDerivative_apply {K : Set E} (a : Z → K →ᵇ F)
    (b : Z → K →ᵇ (E →L[ℝ] F)) (p w : Z × E) :
    jointBCFDerivative a b p w =
      boundedZeroExtension (fderiv ℝ a p.1 w.1) p.2 +
        boundedZeroExtension (b p.1) p.2 w.2 := by
  simp only [jointBCFDerivative,ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.comp_apply,zeroEvalCLM_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem joint_bcf_contDiff_one [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E]
    {U : Set Z} {Ω K : Set E} (hU : IsOpen U) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (a : Z → K →ᵇ F) (b : Z → K →ᵇ (E →L[ℝ] F))
    (ha : ContDiffOn ℝ 1 a U) (hb : ContinuousOn b U)
    (hder : ∀ z ∈ U, ∀ x ∈ Ω,
      HasFDerivAt (boundedZeroExtension (a z)) (boundedZeroExtension (b z) x) x) :
    ContDiffOn ℝ 1 (fun p : Z × E => boundedZeroExtension (a p.1) p.2) (U ×ˢ Ω) ∧
      ∀ p ∈ U ×ˢ Ω, HasFDerivAt
        (fun p : Z × E => boundedZeroExtension (a p.1) p.2) (jointBCFDerivative a b p) p := by
  have ha' : ContinuousOn (fderiv ℝ a) U := ha.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hpart : ContinuousOn (fun p : Z × E => (zeroEvalCLM K p.2).comp (fderiv ℝ a p.1)) (U ×ˢ Ω) := by
    apply continuousOn_clm_apply.mpr
    intro w
    simpa only [ContinuousLinearMap.comp_apply,zeroEvalCLM_apply] using
      continuousOn_joint_bcf hΩK (fun z => fderiv ℝ a z w) (ha'.clm_apply continuousOn_const)
  have hb' := continuousOn_joint_bcf hΩK b hb
  have hd : ∀ p ∈ U ×ˢ Ω, HasFDerivAt
      (fun p : Z × E => boundedZeroExtension (a p.1) p.2) (jointBCFDerivative a b p) p := by
    intro p hp
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod
      (f := fun z x => boundedZeroExtension (a z) x)
      (f₁ := fun z x => (zeroEvalCLM K x).comp (fderiv ℝ a z))
      (f₂ := fun z x => boundedZeroExtension (b z) x)
    · filter_upwards [(hU.prod hΩ).mem_nhds hp] with q hq
      have hda : HasFDerivAt a (fderiv ℝ a q.1) q.1 :=
        (((ha q.1 hq.1).contDiffAt (hU.mem_nhds hq.1)).differentiableAt (by norm_num)).hasFDerivAt
      have h := (zeroEvalCLM K q.2).hasFDerivAt.comp q.1 hda
      simpa only [Function.comp_def,zeroEvalCLM_apply] using! h
    · filter_upwards [(hU.prod hΩ).mem_nhds hp] with q hq
      exact hder q.1 hq.1 q.2 hq.2
    · exact hpart.continuousAt ((hU.prod hΩ).mem_nhds hp)
    · exact hb'.continuousAt ((hU.prod hΩ).mem_nhds hp)
  refine ⟨?_,hd⟩
  change ContDiffOn ℝ (0+1) _ _
  rw [contDiffOn_succ_iff_fderiv_of_isOpen (hU.prod hΩ)]
  refine ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  have hc : ContinuousOn (jointBCFDerivative a b) (U ×ˢ Ω) := by
    apply continuousOn_clm_apply.mpr
    intro w
    simpa only [jointBCFDerivative_apply,Pi.add_apply] using!
      (continuousOn_joint_bcf hΩK (fun z => fderiv ℝ a z w.1)
        (ha'.clm_apply continuousOn_const)).add (hb'.clm_apply continuousOn_const)
  exact hc.congr (fun p hp => (hd p hp).fderiv)

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile1992

noncomputable section WrapFile1993
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {Z E F H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance firstJetGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance firstJetSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance secondJetGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance secondJetSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def jointJetDerivative {K : Set E} (L₀ : H →L[ℝ] (K →ᵇ F))
    (L₁ : H →L[ℝ] (K →ᵇ (E →L[ℝ] F))) (u : Z → H) (p : Z × E) :
    Z × E →L[ℝ] F :=
  ((zeroEvalCLM K p.2).comp (L₀.comp (fderiv ℝ u p.1))).coprod
    (boundedZeroExtension (L₁ (u p.1)) p.2)

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem jointJetDerivative_apply {K : Set E} (L₀ : H →L[ℝ] (K →ᵇ F))
    (L₁ : H →L[ℝ] (K →ᵇ (E →L[ℝ] F))) (u : Z → H) (p w : Z × E) :
    jointJetDerivative L₀ L₁ u p w =
      boundedZeroExtension (L₀ (fderiv ℝ u p.1 w.1)) p.2 +
        boundedZeroExtension (L₁ (u p.1)) p.2 w.2 := by
  simp only [jointJetDerivative,ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.comp_apply,zeroEvalCLM_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem joint_linear_bcf_contDiff_one {U : Set Z} {Ω K : Set E}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (L₀ : H →L[ℝ] (K →ᵇ F)) (L₁ : H →L[ℝ] (K →ᵇ (E →L[ℝ] F)))
    (hjet : ∀ v : H, ∀ x ∈ Ω, HasFDerivAt
      (boundedZeroExtension (L₀ v)) (boundedZeroExtension (L₁ v) x) x)
    (u : Z → H) (hu : ContDiffOn ℝ 1 u U) :
    ContDiffOn ℝ 1 (fun p : Z × E => boundedZeroExtension (L₀ (u p.1)) p.2) (U ×ˢ Ω) ∧
      ∀ p ∈ U ×ˢ Ω, HasFDerivAt
        (fun p : Z × E => boundedZeroExtension (L₀ (u p.1)) p.2) (jointJetDerivative L₀ L₁ u p) p := by
  have h := joint_bcf_contDiff_one hU hΩ hΩK
    (fun z => L₀ (u z)) (fun z => L₁ (u z))
    (L₀.contDiff.comp_contDiffOn hu) (L₁.continuous.comp_continuousOn hu.continuousOn)
    (fun z hz x hx => hjet (u z) x hx)
  refine ⟨h.1,?_⟩
  intro p hp
  have hu' := ((hu p.1 hp.1).contDiffAt (hU.mem_nhds hp.1)).differentiableAt (by norm_num)
  have he : fderiv ℝ (fun z => L₀ (u z)) p.1 = L₀.comp (fderiv ℝ u p.1) :=
    (L₀.hasFDerivAt.comp p.1 hu'.hasFDerivAt).fderiv
  have hd := h.2 p hp
  simpa only [jointBCFDerivative,he,jointJetDerivative] using hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem joint_linear_bcf_contDiff_two {U : Set Z} {Ω K : Set E}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (L₀ : H →L[ℝ] (K →ᵇ F)) (L₁ : H →L[ℝ] (K →ᵇ (E →L[ℝ] F)))
    (L₂ : H →L[ℝ] (K →ᵇ (E →L[ℝ] E →L[ℝ] F)))
    (hjet₀ : ∀ v : H, ∀ x ∈ Ω, HasFDerivAt
      (boundedZeroExtension (L₀ v)) (boundedZeroExtension (L₁ v) x) x)
    (hjet₁ : ∀ v : H, ∀ x ∈ Ω, HasFDerivAt
      (boundedZeroExtension (L₁ v)) (boundedZeroExtension (L₂ v) x) x)
    (u : Z → H) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 2 (fun p : Z × E => boundedZeroExtension (L₀ (u p.1)) p.2) (U ×ˢ Ω) := by
  have hu₁ : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hd := (joint_linear_bcf_contDiff_one hU hΩ hΩK L₀ L₁ hjet₀ u hu₁).2
  change ContDiffOn ℝ (1+1) _ _
  apply contDiffOn_succ_of_fderiv_apply
  · exact fun p hp => (hd p hp).differentiableAt.differentiableWithinAt
  · norm_num
  · intro w
    have hparam : ContDiffOn ℝ 1 (fun z => fderiv ℝ u z w.1) U :=
      (hu.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
    have hA := (joint_linear_bcf_contDiff_one hU hΩ hΩK L₀ L₁ hjet₀
      (fun z => fderiv ℝ u z w.1) hparam).1
    have hB := (joint_linear_bcf_contDiff_one hU hΩ hΩK L₁ L₂ hjet₁ u hu₁).1
    have hsum : ContDiffOn ℝ 1 (fun p : Z × E =>
        boundedZeroExtension (L₀ (fderiv ℝ u p.1 w.1)) p.2 +
        boundedZeroExtension (L₁ (u p.1)) p.2 w.2) (U ×ˢ Ω) :=
      hA.add (hB.clm_apply contDiffOn_const)
    apply hsum.congr
    intro p hp
    rw [(hd p hp).hasFDerivWithinAt.fderivWithin ((hU.prod hΩ).uniqueDiffOn p hp),
      jointJetDerivative_apply]

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile1993

noncomputable section WrapFile1994
noncomputable section
open Set
open scoped Topology ContDiff BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set Z} {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance storedFirstJetGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance storedFirstJetSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance storedSecondJetGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance storedSecondJetSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

namespace C2Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_joint_value (hU : IsOpen U) (hΩ : IsOpen Ω)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 2 (fun p : Z × E => boundedZeroExtension (C2Holder.value (u p.1)) p.2) (U ×ˢ Ω) := by
  exact joint_linear_bcf_contDiff_two hU hΩ hΩK
    (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))
    (C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := α))
    (C2Holder.secondDerivativeCLM (F := F) (hΩK := hΩK) (α := α))
    (fun v x hx => C2Holder.hasFDerivAt_value_extension v hx)
    (fun v x hx => C2Holder.hasFDerivAt_first_extension v hx) u hu

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_joint_value (hU : IsOpen U) (hΩ : IsOpen Ω)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ 1 u U)
    (p : Z × E) (hp : p ∈ U ×ˢ Ω) :
    HasFDerivAt (fun p : Z × E => boundedZeroExtension (C2Holder.value (u p.1)) p.2)
      (jointJetDerivative (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))
        (C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := α)) u p) p :=
  (joint_linear_bcf_contDiff_one hU hΩ hΩK
    (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))
    (C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := α))
    (fun v _ hx => C2Holder.hasFDerivAt_value_extension v hx) u hu).2 p hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_joint_value_apply (hU : IsOpen U) (hΩ : IsOpen Ω)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ 1 u U)
    (p : Z × E) (hp : p ∈ U ×ˢ Ω) (w : Z × E) :
    fderiv ℝ (fun p : Z × E => boundedZeroExtension (C2Holder.value (u p.1)) p.2) p w =
      boundedZeroExtension (C2Holder.value (fderiv ℝ u p.1 w.1)) p.2 +
        boundedZeroExtension (C2Holder.firstDerivative (u p.1)) p.2 w.2 := by
  rw [(C2Holder.hasFDerivAt_joint_value hU hΩ u hu p hp).fderiv,jointJetDerivative_apply]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_joint_value_smooth (hU : IsOpen U) (hΩ : IsOpen Ω)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ 2 (fun p : Z × E => boundedZeroExtension (C2Holder.value (u p.1)) p.2) (U ×ˢ Ω) :=
  C2Holder.contDiffOn_joint_value hU hΩ u (hu.of_le (by simp))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_joint_value_parameter_derivative (hU : IsOpen U) (hΩ : IsOpen Ω)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ ∞ u U) (w : Z) :
    ContDiffOn ℝ 2 (fun p : Z × E => boundedZeroExtension (C2Holder.value (fderiv ℝ u p.1 w)) p.2)
      (U ×ˢ Ω) := by
  exact C2Holder.contDiffOn_joint_value_smooth hU hΩ (fun z => fderiv ℝ u z w)
    ((hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end WrapFile1994

noncomputable section WrapFile1995
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder

variable {Z H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def parameterDirections (u : Z → H) : List Z → Z → H
  | [] => u
  | w :: ws => fun z => fderiv ℝ (parameterDirections u ws) z w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_parameterDirections {U : Set Z} (hU : IsOpen U)
    (u : Z → H) (hu : ContDiffOn ℝ ∞ u U) (ws : List Z) :
    ContDiffOn ℝ ∞ (parameterDirections u ws) U := by
  induction ws with
  | nil => exact hu
  | cons w ws ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

variable {E F : Type*} [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace C2Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_joint_value_parameterDirections
    {U : Set Z} {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ ∞ u U) (ws : List Z) :
    ContDiffOn ℝ 2 (fun p : Z × E =>
      boundedZeroExtension (C2Holder.value (parameterDirections u ws p.1)) p.2) (U ×ˢ Ω) :=
  C2Holder.contDiffOn_joint_value_smooth hU hΩ (parameterDirections u ws)
    (contDiffOn_parameterDirections hU u hu ws)

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end WrapFile1995

noncomputable section WrapFile1950
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.Calculus.FiniteExtension OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_compact_finite_halfspace_extension {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ N f {x | 0 ≤ ℓ x}) (hc : HasCompactSupport f) :
    ∃ g : E → F, ContDiff ℝ N g ∧ HasCompactSupport g ∧ EqOn g f {x | 0 ≤ ℓ x} := by
  obtain ⟨g,hg,heq⟩ := OAI.Analysis.Calculus.FiniteExtension.exists_contDiff_extension_of_contDiffOn_halfspace ℓ ν hν f hf
  obtain ⟨R,hR,hbound⟩ := hc.isBounded.exists_pos_norm_le
  let θ : ContDiffBump (0:E) := ⟨R,R+1,hR,by linarith⟩
  refine ⟨fun x => θ x • g x, θ.contDiff.smul hg, θ.hasCompactSupport.smul_right, ?_⟩
  intro x hx
  dsimp only
  rw [heq hx]
  by_cases hfx : f x = 0
  · simp [hfx]
  · rw [θ.one_of_mem_closedBall]
    · simp
    · change dist x 0 ≤ R
      rw [dist_zero_right]
      exact hbound x (subset_tsupport _ (Function.mem_support.mpr hfx))

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem seeleyExtension_congr_on_halfspace (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (f g : E → F) (heq : EqOn f g {x | 0 ≤ ℓ x}) :
    OAI.Analysis.PDE.Schauder.levelGlue ℓ f (seeleyReflection ℓ ν f) = OAI.Analysis.PDE.Schauder.levelGlue ℓ g (seeleyReflection ℓ ν g) := by
  funext x
  by_cases hx : 0 ≤ ℓ x
  · simp only [OAI.Analysis.PDE.Schauder.levelGlue,ite_eq_left hx,heq hx]
  · simp only [OAI.Analysis.PDE.Schauder.levelGlue,ite_eq_right hx,seeleyReflection]
    apply tsum_congr
    intro i
    rw [heq]
    rw [Set.mem_ofPred_eq,OAI.Analysis.Calculus.FiniteExtension.reflectionLinear_normal ℓ ν hν]
    exact mul_nonneg_of_nonpos_of_nonpos ((seeleyNode_le_neg_one i).trans (by norm_num))
      (le_of_not_ge hx)

omit [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem seeleyExtension_contDiff_infty_of_finite_extensions
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ∀ N : ℕ, ∃ g : E → F,
      ContDiff ℝ N g ∧ HasCompactSupport g ∧ EqOn g f {x | 0 ≤ ℓ x}) :
    ContDiff ℝ ∞ (OAI.Analysis.PDE.Schauder.levelGlue ℓ f (seeleyReflection ℓ ν f)) := by
  rw [contDiff_infty]
  intro N
  obtain ⟨g,hg,hgc,hgf⟩ := hf N
  rw [seeleyExtension_congr_on_halfspace ℓ ν hν f g hgf.symm]
  exact seeleyExtension_contDiff_of_compact ℓ ν hg hgc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_compact_data_halfspace_extension
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ ∞ f {x | 0 ≤ ℓ x}) (hc : HasCompactSupport f) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f {x | 0 ≤ ℓ x} := by
  refine ⟨OAI.Analysis.PDE.Schauder.levelGlue ℓ f (seeleyReflection ℓ ν f), ?_, ?_⟩
  · apply seeleyExtension_contDiff_infty_of_finite_extensions ℓ ν hν f
    intro N
    exact exists_compact_finite_halfspace_extension ℓ ν hν f
      (hf.of_le (by exact_mod_cast (show (N:ℕ∞) ≤ ⊤ from le_top))) hc
  · intro x hx
    exact ite_eq_left hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_extension_of_halfball
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (R : ℝ) (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (ball 0 R ∩ {x | 0 ≤ ℓ x})) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      EqOn g f (ball 0 (R/4) ∩ {x | 0 ≤ ℓ x}) := by
  let η : ContDiffBump (0:E) := ⟨R/4,R/2,by positivity,by linarith⟩
  have hs : tsupport (η : E → ℝ) ⊆ ball 0 R := by
    rw [η.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [η]; linarith)
  have hlocal : ContDiffOn ℝ ∞ (fun x => η x • f x) {x | 0 ≤ ℓ x} := by
    rw [contDiffOn_infty]
    intro N
    have hfn : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ ball 0 R) := by
      simpa only [inter_comm] using
        (hf.of_le (show (N:ℕ∞ω) ≤ ∞ by exact_mod_cast (show (N:ℕ∞) ≤ ⊤ from le_top)))
    exact OAI.Analysis.Calculus.FiniteExtension.contDiffOn_cutoff_smul isOpen_ball f hfn (η : E → ℝ) η.contDiff hs
  obtain ⟨g,hg,heq⟩ := exists_smooth_compact_data_halfspace_extension ℓ ν hν
    (fun x => η x • f x) hlocal η.hasCompactSupport.smul_right
  refine ⟨g,hg,?_⟩
  intro x hx
  rw [heq hx.2]
  dsimp only
  rw [η.one_of_mem_closedBall (ball_subset_closedBall hx.1),one_smul]

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1950

noncomputable section WrapFile1987
noncomputable section
open Set Metric
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_extension_halfpatch
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {O : Set E} (hO : IsOpen O) {x₀ : E} (hx₀ : x₀ ∈ O) (hxℓ : ℓ x₀ = 0)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O)) :
    ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ O ∧
      ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f ({x | 0 ≤ ℓ x} ∩ V) := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO x₀ hx₀
  have hm : MapsTo (fun z : E ↦ x₀+z) (ball 0 ε ∩ {x | 0 ≤ ℓ x})
      ({x | 0 ≤ ℓ x} ∩ O) := by
    intro z hz
    constructor
    · simpa only [Set.mem_ofPred_eq,map_add,hxℓ,zero_add] using hz.2
    · apply hball
      simpa only [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz.1
  have hft : ContDiffOn ℝ ∞ (fun z : E ↦ f (x₀+z))
      (ball 0 ε ∩ {x | 0 ≤ ℓ x}) :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn hm
  obtain ⟨g,hg,hgeq⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_smooth_extension_of_halfball ℓ ν hν
    (fun z : E ↦ f (x₀+z)) ε hε hft
  refine ⟨ball x₀ (ε/4),isOpen_ball,mem_ball_self (by positivity),?_,
    fun x ↦ g (x-x₀),hg.comp (contDiff_id.sub contDiff_const),?_⟩
  · exact (ball_subset_ball (by linarith)).trans hball
  · intro x hx
    have hxt : x-x₀ ∈ ball 0 (ε/4) ∩ {x | 0 ≤ ℓ x} := by
      constructor
      · simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hx.2
      · simpa only [Set.mem_ofPred_eq,map_sub,hxℓ,sub_zero] using hx.1
    simpa only [← add_sub_assoc,add_sub_cancel_left] using hgeq hxt

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1987

noncomputable section WrapFile1806
noncomputable section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise RealInnerProductSpace
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gradientMap_fourSlots_surjective {n : ℕ} :
    Function.Surjective (fun v : CoordinateSpace n 4 => OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v) := by
  intro z
  refine ⟨WithLp.toLp 2 (fun i : Fin n × Fin 4 =>
    ![(z i.1).re, (z i.1).imI, (z i.1).imJ, (z i.1).imK] i.2), ?_⟩
  funext i
  dsimp only
  rw [OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots]
  ext <;> rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionForm_one_gradient {n : ℕ} (v : CoordinateSpace n 4) :
    (quaternionForm (1 : Matrix (Fin n) (Fin n) Q) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)).re =
      ‖v‖ ^ 2 := by
  rw [OAI.OLinearAlgebra.Moore.quaternionForm_eq_dotProduct, Matrix.one_mulVec]
  change (quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)).re = _
  rw [quaternionPairing_gradient_re, real_inner_self_eq_norm_sq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_positive_quaternion_shift
    {X : Type*} [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n)
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    (A : X → Matrix (Fin n) (Fin n) Q) (hA : Continuous A)
    (hpos : ∀ x ∈ K, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
      (OAI.OLinearAlgebra.Moore.complexify (A x - c • (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef := by
  obtain ⟨c,hc,hlower⟩ := inversePrincipalSymbol_uniform_bound hn hK hne A hA hpos
  refine ⟨c,hc,fun x hx => ?_⟩
  have hH : (A x - c • (1 : Matrix (Fin n) (Fin n) Q)).IsHermitian :=
    (OAI.OLinearAlgebra.Moore.isHermitian_of_complexify (hpos x hx).isHermitian).sub
      (by
        change (c • (1 : Matrix (Fin n) (Fin n) Q))ᴴ = c • 1
        rw [OAI.OLinearAlgebra.Moore.quaternionMatrix_conjTranspose_real_smul, Matrix.conjTranspose_one])
  apply (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff hH).mpr
  intro z
  obtain ⟨v,rfl⟩ := gradientMap_fourSlots_surjective z
  have h := hlower x hx v
  rw [quaternionForm_sub, quaternionForm_smul_matrix]
  change 0 ≤ (quaternionForm (A x) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)).re -
    c * (quaternionForm (1 : Matrix (Fin n) (Fin n) Q) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)).re
  rw [quaternionForm_one_gradient]
  exact sub_nonneg.mpr h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_defining_hessian_shift
    {n : ℕ} (hn : 1 ≤ n) {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x -
        c • (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef := by
  have hcell : (latticeSublevelCell e lat K r).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨latticeRepresentative e lat x,
      latticeRepresentative_mem_sublevelCell e lat hrp hbounded hx⟩
  obtain ⟨c,hc,hshift⟩ := compact_positive_quaternion_shift hn
    (isCompact_latticeSublevelCell e lat hK hr.continuous) hcell
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r) (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hr)
    (fun x hx => hpos x hx.2)
  refine ⟨c,hc,fun x hx => ?_⟩
  have hy := latticeRepresentative_mem_sublevelCell e lat hrp hbounded hx
  have h := hshift (latticeRepresentative e lat x) hy
  rwa [(hrp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative x] at h

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1806

noncomputable section WrapFile0250
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyHalfWave_annularProject {n : ℕ} {φ χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (heq : ∀ ξ, φ ξ ≠ 0 → χ ξ = 1) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) (x : Space n) :
    frequencyHalfWave φ h t (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) x =
      frequencyHalfWave φ h t f x := by
  unfold frequencyHalfWave
  congr 1
  funext ξ
  rw [OAI.Analysis.Fourier.BochnerRiesz.angularFourier_annularProject hχ hc hh f]
  by_cases hz : φ (h • ξ) = 0
  · simp only [hz, mul_zero, zero_mul]
  · rw [heq (h • ξ) hz, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothing_dyadic_sobolev_estimate {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (s : ℝ) (A : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfreq : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff h z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C * h^(-s) * (1+Real.log (1/h))^A) * eLpNorm f p volume)
    (ε : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
        p (observationMeasure n) ≤
      ENNReal.ofReal (D * (smoothingDyadicScale j ^ ε * smoothingDyadicLog j ^ A)) *
        eLpNorm (besselPotential (s+ε) f) p volume := by
  obtain ⟨χ,hχ,hc,hzero,heq,hsmall⟩ := exists_smoothing_enlarged_cutoff n
  obtain ⟨B,hB,hb⟩ := OAI.Analysis.Fourier.BesselPotential.annularProject_inverse_bessel_bound hχ hc hzero (s+ε)
  refine ⟨C*B, mul_nonneg hC hB, ?_⟩
  intro j f
  let h := smoothingDyadicScale j
  have hh : 0 < h := smoothingDyadicScale_pos j
  have hone : h ≤ 1 := smoothingDyadicScale_le_one j
  have hL : 0 < 1+Real.log (1/h) := smoothingDyadicLog_pos j
  have hF := hfreq h hh hone (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f)
  simp only [frequencyHalfWave_annularProject hχ hc heq hh f] at hF
  have hI := hb h hh hone f p hp hpt
  have hnon : 0 ≤ C * h^(-s) * (1+Real.log (1/h))^A := by positivity
  have hpow : h^(-s) * h^(s+ε) = h^ε := by
    rw [← Real.rpow_add hh]
    congr 1
    ring
  calc
    _ ≤ ENNReal.ofReal (C*h^(-s)*(1+Real.log (1/h))^A) * eLpNorm
        (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) p volume := hF
    _ ≤ ENNReal.ofReal (C*h^(-s)*(1+Real.log (1/h))^A) *
        (ENNReal.ofReal (B*h^(s+ε)) * eLpNorm (besselPotential (s+ε) f) p volume) :=
      mul_le_mul' le_rfl hI
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hnon]
      congr 2
      change C*h^(-s)*(1+Real.log (1/h))^A*(B*h^(s+ε)) =
        C*B*(h^ε*(1+Real.log (1/h))^A)
      calc
        _ = C*B*(h^(-s)*h^(s+ε))*(1+Real.log (1/h))^A := by ring
        _ = _ := by rw [hpow]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothing_dyadic_log_estimate {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (s : ℝ) (A : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfreq : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff h z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C * h^(-s) * (1+Real.log (1/h))^A) * eLpNorm f p volume)
    (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
        p (observationMeasure n) ≤
      ENNReal.ofReal (D * (smoothingDyadicLog j ^ A * smoothingDyadicLog j ^ (-B))) *
        eLpNorm (logBesselPotential s B f) p volume := by
  obtain ⟨χ,hχ,hc,hzero,heq,hsmall⟩ := exists_smoothing_enlarged_cutoff n
  have hsmall' : ∀ ξ, ‖ξ‖ ≤ 2 → χ ξ = 0 := fun ξ hξ ↦ hsmall ξ (by linarith)
  obtain ⟨D,hD,hd⟩ :=
    OAI.Analysis.Fourier.BesselPotential.annularProject_inverse_log_bessel_bound_of_vanishing hχ hc hsmall' s B
  refine ⟨C*D, mul_nonneg hC hD, ?_⟩
  intro j f
  let h := smoothingDyadicScale j
  have hh : 0 < h := smoothingDyadicScale_pos j
  have hone : h ≤ 1 := smoothingDyadicScale_le_one j
  have hL : 0 < 1+Real.log (1/h) := smoothingDyadicLog_pos j
  have hF := hfreq h hh hone (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f)
  simp only [frequencyHalfWave_annularProject hχ hc heq hh f] at hF
  have hI := hd h hh hone f p hp hpt
  have hnon : 0 ≤ C * h^(-s) * (1+Real.log (1/h))^A := by positivity
  have hpow : h^(-s) * h^s = 1 := by rw [← Real.rpow_add hh, neg_add_cancel, Real.rpow_zero]
  calc
    _ ≤ ENNReal.ofReal (C*h^(-s)*(1+Real.log (1/h))^A) * eLpNorm
        (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) p volume := hF
    _ ≤ ENNReal.ofReal (C*h^(-s)*(1+Real.log (1/h))^A) *
        (ENNReal.ofReal (D*h^s*(1+Real.log (1/h))^(-B)) *
          eLpNorm (logBesselPotential s B f) p volume) := mul_le_mul' le_rfl hI
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hnon]
      congr 2
      change C*h^(-s)*(1+Real.log (1/h))^A*(D*h^s*(1+Real.log (1/h))^(-B)) =
        C*D*((1+Real.log (1/h))^A*(1+Real.log (1/h))^(-B))
      calc
        _ = C*D*(h^(-s)*h^s)*((1+Real.log (1/h))^A*(1+Real.log (1/h))^(-B)) := by ring
        _ = _ := by rw [hpow, mul_one]

end OAI.Analysis.Fourier.LocalSmoothing
end
end WrapFile0250
