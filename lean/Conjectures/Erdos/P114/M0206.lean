import Conjectures.Erdos.P114.M0136
import Conjectures.Erdos.P114.M0194
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
noncomputable section
open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology
namespace EHP
def inverseSpeed (p : ℂ[X]) (w : ℂ) : ℝ≥0∞ :=
  ∑' z : p.eval ⁻¹' {w}, (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹
section Branches
variable {I : Type*} [TopologicalSpace I] (p : ℂ[X]) (e : Bundle.Trivialization I p.eval)
def inverseBranch (i : I) (w : ℂ) : ℂ := e.toOpenPartialHomeomorph.symm (w, i)
theorem eval_inverseBranch (i : I) (w : ℂ) (hw : w ∈ e.baseSet) :
    p.eval (inverseBranch p e i w) = w := e.proj_symm_apply' hw
theorem inverseBranch_injOn (i : I) : Set.InjOn (inverseBranch p e i) e.baseSet := by
  intro w hw v hv heq
  simpa only [eval_inverseBranch p e i w hw, eval_inverseBranch p e i v hv]
    using congrArg p.eval heq
theorem inverseBranch_hasStrictDerivAt (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt (inverseBranch p e i)
      (p.derivative.eval (inverseBranch p e i w))⁻¹ w := by
  apply (p.hasStrictDerivAt (inverseBranch p e i w)).of_local_left_inverse
    (e.continuousAt_symm_prodMk_left hw)
  · intro hzero
    exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
  · filter_upwards [e.open_baseSet.mem_nhds hw] with v hv
    exact eval_inverseBranch p e i v hv
theorem inverseBranch_derivative_ne_zero (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    (p.derivative.eval (inverseBranch p e i w))⁻¹ ≠ 0 := by
  apply inv_ne_zero
  intro hzero
  exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
theorem preimage_eq_iUnion_inverseBranch (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    p.eval ⁻¹' S = ⋃ i : I, inverseBranch p e i '' S := by
  ext z
  constructor
  · intro hz
    refine Set.mem_iUnion.mpr ⟨(e z).2, p.eval z, hz, ?_⟩
    exact e.symm_apply_mk_proj (e.mem_source.mpr (hS hz))
  · intro hz
    obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
    simpa only [Set.mem_preimage, eval_inverseBranch p e i w (hS hw)] using hw
theorem inverseBranch_images_pairwiseDisjoint (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    Pairwise (fun i j : I => Disjoint (inverseBranch p e i '' S) (inverseBranch p e j '' S)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨w, hw, rfl⟩ ⟨v, hv, heq⟩
  have h := congrArg e heq
  change e (e.toOpenPartialHomeomorph.symm (v, j)) =
    e (e.toOpenPartialHomeomorph.symm (w, i)) at h
  rw [e.apply_symm_apply' (hS hv), e.apply_symm_apply' (hS hw)] at h
  exact hij (congrArg Prod.snd h).symm
theorem inverseSpeed_eq_tsum_branches (w : ℂ) (hw : w ∈ e.baseSet) :
    inverseSpeed p w =
      ∑' i : I, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹ := by
  exact ((e.preimageSingletonHomeomorph hw).toEquiv.symm.tsum_eq
    (fun z : p.eval ⁻¹' {w} => (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹)).symm
end Branches
theorem measurableSet_image_inter_compact (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) : MeasurableSet (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  have himage : (fun z : S => f z) '' (Subtype.val ⁻¹' A) = f '' (A ∩ S) := by
    ext z
    constructor
    · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
      exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
    · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
      exact ⟨⟨w, hwS⟩, hwA, rfl⟩
  rw [← himage]
  exact hemb.measurableSet_image' (measurable_subtype_coe hA)
theorem inverse_length_inter_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ S)) =
      ∫⁻ w in A ∩ S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' (A ∩ S)) =
      ∫⁻ w in A ∩ S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_inter_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw)) A hA]
    apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw.2 ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw.2)⟩
    dsimp only
    rw [nnNorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e (A ∩ S) (Set.inter_subset_right.trans hbase),
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e (A ∩ S)
      (Set.inter_subset_right.trans hbase))
      (fun i => measurableSet_image_inter_compact _ S hS (hcont i)
        ((inverseBranch_injOn p e i).mono hbase) A hA)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw.2)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) (A ∩ S) :=
      p.derivative.continuous.comp_continuousOn ((hcont i).mono Set.inter_subset_right)
    exact hc.eNorm.inv.aemeasurable (hA.inter hS.measurableSet)
theorem inverse_length_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) :
    μH[1] (p.eval ⁻¹' S) = ∫⁻ w in S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' S) =
      ∫⁻ w in S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw))]
    apply setLIntegral_congr_fun hS.measurableSet
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw)⟩
    dsimp only
    rw [nnNorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e S hbase,
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e S hbase)
      (fun i => (hS.image_of_continuousOn (hcont i)).measurableSet)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun hS.measurableSet
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) S :=
      p.derivative.continuous.comp_continuousOn (hcont i)
    exact hc.eNorm.inv.aemeasurable hS.measurableSet
end EHP
