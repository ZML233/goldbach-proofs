import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part045
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part047
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part051
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part052
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part053

noncomputable section WrapFile1664
open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessianField_latticePeriodic {n s : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {Ω K : Set (CoordinateSpace n s)} {hΩK : Ω ⊆ K} {α : ℝ}
    {e : CoordinateSpace n s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (slots : Fin s → Q) (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f))) :
    LatticePeriodic e b
      (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α slots f))) := by
  apply OAI.Analysis.Normed.Function.Holder.latticePeriodic_boundary_field hΩK hKΩ hΩper hKper (hf.quaternionHessian slots)
  intro x hx
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK hx)]
  exact quaternionHessianField_eq hΩ hΩK α slots f hx

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1664

noncomputable section WrapFile1997
noncomputable section
open Set Filter Asymptotics
open scoped Topology ContDiff BoundedContinuousFunction Convex
namespace OAI.Analysis.Normed.Function.Holder

variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ Z] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem joint_parameter_mean_value {A : Type*} {u : Z} {v w : A → Z} {l : Filter A}
    (hv : Tendsto v l (𝓝 u)) (hw : Tendsto w l (𝓝 u))
    {f : A → Z → F} {f' : A → Z → Z →L[ℝ] F}
    (hd : ∀ᶠ p in l ×ˢ 𝓝 u, HasFDerivAt (f p.1) (f' p.1 p.2) p.2)
    {φ : Z →L[ℝ] F} (hc : Tendsto (Function.uncurry f') (l ×ˢ 𝓝 u) (𝓝 φ)) :
    (fun a => f a (v a) - f a (w a) - φ (v a-w a)) =o[l] (fun a => v a-w a) := by
  rw [isLittleO_iff]
  intro ε hε
  have hd' : ∀ᶠ a in l, ∀ z ∈ [w a -[ℝ] v a], HasFDerivAt (f a) (f' a z) z := by
    have hh : ∀ᶠ p in l ×ˢ 𝓝[univ] u, HasFDerivAt (f p.1) (f' p.1 p.2) p.2 := by
      simpa only [nhdsWithin_univ] using hd
    exact hh.segment_of_prod_nhdsWithin hw hv (by simp)
  have hc' : ∀ᶠ a in l, ∀ z ∈ [w a -[ℝ] v a], ‖f' a z-φ‖ < ε := by
    have hh := (Metric.tendsto_nhds.mp hc) ε hε
    simp only [dist_eq_norm] at hh
    have hh' : ∀ᶠ p in l ×ˢ 𝓝[univ] u, ‖f' p.1 p.2-φ‖ < ε := by
      simpa only [nhdsWithin_univ,Function.uncurry] using! hh
    exact hh'.segment_of_prod_nhdsWithin hw hv (by simp)
  filter_upwards [hd',hc'] with a ha hb
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (ha z hz).hasFDerivWithinAt) (fun z hz => (hb z hz).le)
    (convex_segment ..) (left_mem_segment ..) (right_mem_segment ..)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivWithinAt_joint_bcf
    {U : Set Z} {S K : Set E} (hU : IsOpen U) (hSK : S ⊆ K)
    (a : Z → K →ᵇ F) (b : Z → K →ᵇ (E →L[ℝ] F))
    (ha : ContDiffOn ℝ 1 a U)
    (p : Z × E) (hp : p ∈ U ×ˢ S)
    (hsp : HasFDerivWithinAt (boundedZeroExtension (a p.1))
      (boundedZeroExtension (b p.1) p.2) S p.2) :
    HasFDerivWithinAt (fun q : Z × E => boundedZeroExtension (a q.1) q.2)
      (jointBCFDerivative a b p) (U ×ˢ S) p := by
  have ha' : ContinuousOn (fderiv ℝ a) U :=
    ha.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hpart : ContinuousOn
      (fun q : Z × E => (zeroEvalCLM K q.2).comp (fderiv ℝ a q.1)) (U ×ˢ S) := by
    apply continuousOn_clm_apply.mpr
    intro v
    simpa only [ContinuousLinearMap.comp_apply,zeroEvalCLM_apply] using
      continuousOn_joint_bcf hSK (fun z => fderiv ℝ a z v) (ha'.clm_apply continuousOn_const)
  let l : Filter (Z × E) := 𝓝 p.1 ×ˢ 𝓝[S] p.2
  have hl : 𝓝[U ×ˢ S] p = l := by
    rw [nhdsWithin_prod_eq, hU.nhdsWithin_eq hp.1]
  have hmap : Tendsto (fun t : (Z × E) × Z => (t.2,t.1.2))
      (l ×ˢ 𝓝 p.1) l :=
    tendsto_snd.prodMk (tendsto_snd.comp tendsto_fst)
  have hc : Tendsto
      (fun t : (Z × E) × Z => (zeroEvalCLM K t.1.2).comp (fderiv ℝ a t.2))
      (l ×ˢ 𝓝 p.1) (𝓝 ((zeroEvalCLM K p.2).comp (fderiv ℝ a p.1))) := by
    have ht := hpart p hp
    rw [ContinuousWithinAt,hl] at ht
    exact ht.comp hmap
  have hparam :
      (fun q : Z × E => boundedZeroExtension (a q.1) q.2 -
        boundedZeroExtension (a p.1) q.2 -
          ((zeroEvalCLM K p.2).comp (fderiv ℝ a p.1)) (q.1-p.1))
        =o[l] (fun q : Z × E => q.1-p.1) := by
    apply joint_parameter_mean_value
      (f := fun q z => boundedZeroExtension (a z) q.2)
      (f' := fun q z => (zeroEvalCLM K q.2).comp (fderiv ℝ a z))
      tendsto_fst tendsto_const_nhds
    · filter_upwards [tendsto_snd.eventually (hU.mem_nhds hp.1)] with t ht
      have hd := (((ha t.2 ht).contDiffAt (hU.mem_nhds ht)).differentiableAt
        (by norm_num)).hasFDerivAt
      have hv := (zeroEvalCLM K t.1.2).hasFDerivAt.comp t.2 hd
      simpa only [Function.comp_def,zeroEvalCLM_apply] using! hv
    · exact hc
  have hspace := hsp.isLittleO.comp_tendsto
    (tendsto_snd : Tendsto (Prod.snd : Z × E → E) l (𝓝[S] p.2))
  have hb₁ : (fun q : Z × E => q.1-p.1) =O[l] (fun q : Z × E => q-p) := by
    apply IsBigO.of_bound 1
    exact Eventually.of_forall (fun q => by
      simpa only [one_mul,Prod.fst_sub] using! norm_fst_le (q-p))
  have hb₂ : (fun q : Z × E => q.2-p.2) =O[l] (fun q : Z × E => q-p) := by
    apply IsBigO.of_bound 1
    exact Eventually.of_forall (fun q => by
      simpa only [one_mul,Prod.snd_sub] using! norm_snd_le (q-p))
  rw [hasFDerivWithinAt_iff_isLittleO,hl]
  have hs := (hparam.trans_isBigO hb₁).add (hspace.trans_isBigO hb₂)
  convert hs using 1
  funext q
  simp only [jointBCFDerivative,ContinuousLinearMap.coprod_apply,
    Prod.fst_sub,Prod.snd_sub,ContinuousLinearMap.comp_apply,zeroEvalCLM_apply,
    Function.comp_def]
  abel

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem joint_bcf_contDiff_one_within [FiniteDimensional ℝ E]
    {U : Set Z} {S K : Set E} (hU : IsOpen U) (hSK : S ⊆ K)
    (a : Z → K →ᵇ F) (b : Z → K →ᵇ (E →L[ℝ] F))
    (ha : ContDiffOn ℝ 1 a U) (hb : ContinuousOn b U)
    (hsp : ∀ z ∈ U, ∀ x ∈ S, HasFDerivWithinAt (boundedZeroExtension (a z))
      (boundedZeroExtension (b z) x) S x) :
    ContDiffOn ℝ 1 (fun q : Z × E => boundedZeroExtension (a q.1) q.2) (U ×ˢ S) := by
  apply OAI.Analysis.PDE.Dirichlet.contDiffOn_succ_of_derivative_field 0 (G := jointBCFDerivative a b)
  · apply contDiffOn_zero.mpr
    apply continuousOn_clm_apply.mpr
    intro v
    have ha' := ha.continuousOn_fderiv_of_isOpen hU (by norm_num)
    have h₁ := continuousOn_joint_bcf hSK (fun z => fderiv ℝ a z v.1)
      (ha'.clm_apply continuousOn_const)
    have h₂ := (continuousOn_joint_bcf hSK b hb).clm_apply (g := fun _ : Z × E => v.2)
      continuousOn_const
    simpa only [jointBCFDerivative_apply,Pi.add_apply] using! h₁.add h₂
  · intro p hp
    exact hasFDerivWithinAt_joint_bcf hU hSK a b ha p hp (hsp p.1 hp.1 p.2 hp.2)

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile1997

noncomputable section WrapFile1998
noncomputable section
open Set
open scoped ContDiff BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {Z E F H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance withinFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance withinFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance withinSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance withinSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem joint_linear_bcf_contDiff_one_within {U : Set Z} {S K : Set E}
    (hU : IsOpen U) (hSK : S ⊆ K)
    (L₀ : H →L[ℝ] (K →ᵇ F)) (L₁ : H →L[ℝ] (K →ᵇ (E →L[ℝ] F)))
    (hjet : ∀ v : H, ∀ x ∈ S, HasFDerivWithinAt
      (boundedZeroExtension (L₀ v)) (boundedZeroExtension (L₁ v) x) S x)
    (u : Z → H) (hu : ContDiffOn ℝ 1 u U) :
    ContDiffOn ℝ 1 (fun p : Z × E => boundedZeroExtension (L₀ (u p.1)) p.2) (U ×ˢ S) ∧
      ∀ p ∈ U ×ˢ S, HasFDerivWithinAt
        (fun p : Z × E => boundedZeroExtension (L₀ (u p.1)) p.2)
        (jointJetDerivative L₀ L₁ u p) (U ×ˢ S) p := by
  have ha := L₀.contDiff.comp_contDiffOn hu
  refine ⟨joint_bcf_contDiff_one_within hU hSK _ _ ha
    (L₁.continuous.comp_continuousOn hu.continuousOn)
    (fun z hz x hx => hjet (u z) x hx),?_⟩
  intro p hp
  have he : fderiv ℝ (fun z => L₀ (u z)) p.1 = L₀.comp (fderiv ℝ u p.1) :=
    (L₀.hasFDerivAt.comp p.1
      (((hu p.1 hp.1).contDiffAt (hU.mem_nhds hp.1)).differentiableAt
        (by norm_num)).hasFDerivAt).fderiv
  have hd := hasFDerivWithinAt_joint_bcf hU hSK
    (fun z => L₀ (u z)) (fun z => L₁ (u z)) ha p hp (hjet (u p.1) p.2 hp.2)
  simpa only [jointBCFDerivative,he,jointJetDerivative] using hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem joint_linear_bcf_contDiff_two_within {U : Set Z} {S K : Set E}
    (hU : IsOpen U) (hSK : S ⊆ K)
    (L₀ : H →L[ℝ] (K →ᵇ F)) (L₁ : H →L[ℝ] (K →ᵇ (E →L[ℝ] F)))
    (L₂ : H →L[ℝ] (K →ᵇ (E →L[ℝ] E →L[ℝ] F)))
    (hjet₀ : ∀ v : H, ∀ x ∈ S, HasFDerivWithinAt
      (boundedZeroExtension (L₀ v)) (boundedZeroExtension (L₁ v) x) S x)
    (hjet₁ : ∀ v : H, ∀ x ∈ S, HasFDerivWithinAt
      (boundedZeroExtension (L₁ v)) (boundedZeroExtension (L₂ v) x) S x)
    (u : Z → H) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 2 (fun p : Z × E => boundedZeroExtension (L₀ (u p.1)) p.2) (U ×ˢ S) := by
  have hu₁ : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  apply OAI.Analysis.PDE.Dirichlet.contDiffOn_succ_of_derivative_field 1
    (G := jointJetDerivative L₀ L₁ u)
  · apply contDiffOn_clm_apply.mpr
    intro w
    have hparam : ContDiffOn ℝ 1 (fun z => fderiv ℝ u z w.1) U :=
      (hu.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
    have hA := (joint_linear_bcf_contDiff_one_within hU hSK L₀ L₁ hjet₀
      (fun z => fderiv ℝ u z w.1) hparam).1
    have hB := (joint_linear_bcf_contDiff_one_within hU hSK L₁ L₂ hjet₁ u hu₁).1
    have hsum : ContDiffOn ℝ 1 (fun p : Z × E =>
        boundedZeroExtension (L₀ (fderiv ℝ u p.1 w.1)) p.2 +
        boundedZeroExtension (L₁ (u p.1)) p.2 w.2) (U ×ˢ S) :=
      hA.add (hB.clm_apply contDiffOn_const)
    simpa only [Nat.cast_one,jointJetDerivative_apply] using! hsum
  · exact (joint_linear_bcf_contDiff_one_within hU hSK L₀ L₁ hjet₀ u hu₁).2

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile1998

noncomputable section WrapFile1724
noncomputable section
open Set Filter Module
open scoped Topology
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem continuityDensityAdd (X : Type*) [NormedAddCommGroup X] :
    ContinuousAdd X := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem continuityDensitySMul (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ContinuousSMul ℝ X := inferInstance

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance densityLatticeAdd {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} :
    ContinuousAdd (OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) :=
  continuityDensityAdd (OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance densityLatticeSMul {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} :
    ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) :=
  continuityDensitySMul (OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_lattice_holder_field
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hfp : LatticePeriodic e lat f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T.val x = f x := by
  obtain ⟨T,hT⟩ := exists_periodic_holder_field e lat hK hr hrp hbounded f hf hfp hα hα1
  refine ⟨⟨T,?_⟩,hT⟩
  intro x l
  let y := e.symm ((e x).1+(l : P),(e x).2)
  have hy : r y = r x := hrp x l
  by_cases hx : r x ≤ 0
  · have hy' : r y ≤ 0 := hy ▸ hx
    change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) y = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) x
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.HolderMap.value T)
      (show y ∈ {x | r x ≤ 0} from hy'),OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.HolderMap.value T)
      (show x ∈ {x | r x ≤ 0} from hx),hT,hT]
    exact hfp x l
  · have hy' : ¬ r y ≤ 0 := hy ▸ hx
    change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension _ y = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension _ x
    simp only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension,zeroExtend,Set.mem_ofPred_eq,dite_eq_right hx,dite_eq_right hy']

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def densityPathLattice {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    (F₀ F₁ : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) (t : ℝ) :
    OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat :=
  (1-t) • F₀+t • F₁

omit [ProperSpace E] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_densityPathLattice {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    (F₀ F₁ : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) :
    Continuous (densityPathLattice F₀ F₁) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

omit [ProperSpace E] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem densityPathLattice_value {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    (F₀ F₁ : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)
    {f₀ f₁ : E → ℝ} (h₀ : ∀ x : D, OAI.Analysis.Normed.Function.Holder.HolderMap.value F₀.val x = f₀ x)
    (h₁ : ∀ x : D, OAI.Analysis.Normed.Function.Holder.HolderMap.value F₁.val x = f₁ x) (t : ℝ) (x : D) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (densityPathLattice F₀ F₁ t).val x = densityPath f₀ f₁ t x := by
  change (1-t)*OAI.Analysis.Normed.Function.Holder.HolderMap.value F₀.val x+t*OAI.Analysis.Normed.Function.Holder.HolderMap.value F₁.val x = _
  rw [h₀,h₁]
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1724
