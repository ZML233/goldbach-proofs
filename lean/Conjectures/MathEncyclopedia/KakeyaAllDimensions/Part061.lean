import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part042
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part043
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part045
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part046
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part047
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part050
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part051

noncomputable section WrapFile1307
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def truncateValue (u : CellCoordinates m→ℝ) (c : ℝ) : CellCoordinates m→ℝ :=
  fun x ↦ valueCutoff c (u x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_truncateValue {u : CellCoordinates m→ℝ} (hu : ContDiff ℝ ∞ u) (c : ℝ) :
    ContDiff ℝ ∞ (truncateValue u c) := (contDiff_valueCutoff c).comp hu

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_truncateValue_subset (u : CellCoordinates m→ℝ) (c : ℝ) :
    tsupport (truncateValue u c)⊆tsupport u := by
  apply closure_mono
  intro x hx hzero
  exact hx (by simp only [truncateValue,hzero,valueCutoff_zero])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_truncateValue {u : CellCoordinates m→ℝ}
    (hc : HasCompactSupport u) (c : ℝ) : HasCompactSupport (truncateValue u c) :=
  hc.of_isClosed_subset isClosed_closure (tsupport_truncateValue_subset u c)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_truncateValue_inside {u : CellCoordinates m→ℝ} (hu : Continuous u)
    {Ω : Set (CellCoordinates m)} (hz : ∀x∉Ω,u x=0) (c : ℝ) :
    tsupport (truncateValue u c)⊆Ω := by
  have hsub : tsupport (truncateValue u c)⊆{x | 1≤|c*u x|} := by
    apply closure_minimal _ (isClosed_le (continuous_const : Continuous fun _ => (1 : ℝ)) ((continuous_const.mul hu).abs))
    intro x hx
    exact (lt_of_not_ge (fun h ↦ hx (valueCutoff_eq_zero_of_small c (u x) h))).le
  intro x hx
  by_contra hxo
  have h := hsub hx
  change 1≤|c*u x| at h
  simp only [hz x hxo,mul_zero,abs_zero] at h
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_truncateValue {u : CellCoordinates m→ℝ} (hu : ContDiff ℝ 1 u)
    (c : ℝ) (x : CellCoordinates m) :
    cellGradient (truncateValue u c) x=valueCutoffSlope (c*u x) • cellGradient u x := by
  have h := (hasDerivAt_valueCutoff c (u x)).comp_hasFDerivAt x
    (hu.differentiable one_ne_zero x).hasFDerivAt
  change HasFDerivAt (truncateValue u c) (valueCutoffSlope (c*u x) • fderiv ℝ u x) x at h
  ext j
  change fderiv ℝ (truncateValue u c) x (Pi.single j 1)=_
  rw [h.fderiv]
  simp [cellGradient_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem truncateValue_tendsto (u : CellCoordinates m→ℝ) (x : CellCoordinates m) :
    Tendsto (fun n:ℕ ↦ truncateValue u ((n:ℝ)+1) x) atTop (𝓝 (u x)) := by
  by_cases hx : u x=0
  · simpa only [truncateValue,hx,valueCutoff_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_large_nat_mul hx] with n hn
    exact (valueCutoff_eq_self_of_large _ _ hn.le).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_truncateValue_tendsto {u : CellCoordinates m→ℝ}
    (hu : ContDiff ℝ 1 u) :
    ∀ᵐ x ∂volume, Tendsto (fun n:ℕ ↦ cellGradient (truncateValue u ((n:ℝ)+1)) x)
      atTop (𝓝 (cellGradient u x)) := by
  filter_upwards [cellGradient_zero_ae_on_level hu] with x hx
  by_cases hzero : u x=0
  · simpa only [cellGradient_truncateValue hu,hx hzero,smul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:CellVectors m)) atTop (𝓝 0))
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_large_nat_mul hzero] with n hn
    rw [cellGradient_truncateValue hu,valueCutoffSlope_eq_one_of_large hn,one_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_zero_extension_mem_H1Zero
    (u : CellCoordinates m→ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    {Ω : Set (CellCoordinates m)} (hz : ∀x∉Ω,u x=0) :
    OAI.Analysis.PDE.Weak.smoothH1Pair u hu hc∈OAI.Analysis.PDE.Weak.H1Zero Ω := by
  let v (n:ℕ) := truncateValue u ((n:ℝ)+1)
  have hv (n:ℕ) : ContDiff ℝ ∞ (v n) := contDiff_truncateValue hu _
  have hvc (n:ℕ) : HasCompactSupport (v n) := hasCompactSupport_truncateValue hc _
  have hm (n:ℕ) : OAI.Analysis.PDE.Weak.smoothH1Pair (v n) (hv n) (hvc n)∈OAI.Analysis.PDE.Weak.H1Zero Ω :=
    OAI.Analysis.PDE.Weak.smoothH1Pair_mem_H1Zero _ _ _ (tsupport_truncateValue_inside hu.continuous hz _)
  suffices hconv : Tendsto (fun n ↦ OAI.Analysis.PDE.Weak.smoothH1Pair (v n) (hv n) (hvc n)) atTop
      (𝓝 (OAI.Analysis.PDE.Weak.smoothH1Pair u hu hc)) from
    isClosed_closure.mem_of_tendsto hconv (Eventually.of_forall hm)
  apply Tendsto.prodMk_nhds
  · apply tendsto_toL2_of_dominated (fun n ↦ v n) u
      (fun n ↦ (hv n).continuous.memLp_of_hasCompactSupport (hvc n))
      (hu.continuous.memLp_of_hasCompactSupport hc) (fun x ↦ |u x|)
      (hu.continuous.memLp_of_hasCompactSupport hc).norm
    · exact fun n x ↦ abs_valueCutoff_le _ _
    · exact fun x ↦ le_rfl
    · exact Eventually.of_forall (truncateValue_tendsto u)
  · obtain ⟨C,hC,hbound⟩ := valueCutoffSlope_bounded
    let B := max C 1
    have hB : 0≤B := le_trans hC (le_max_left _ _)
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
    have hgu : MemLp (cellGradient u) 2 volume :=
      (continuous_cellGradient hu1).memLp_of_hasCompactSupport (OAI.Analysis.PDE.Weak.hasCompactSupport_cellGradient hc)
    apply tendsto_toL2_of_dominated (fun n ↦ cellGradient (v n)) (cellGradient u)
      (fun n ↦ (continuous_cellGradient ((hv n).of_le (by simp))).memLp_of_hasCompactSupport
        (OAI.Analysis.PDE.Weak.hasCompactSupport_cellGradient (hvc n))) hgu
      (fun x ↦ B*‖cellGradient u x‖) (hgu.norm.const_mul B)
    · intro n x
      rw [cellGradient_truncateValue hu1,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hbound _).trans (le_max_left _ _)) (norm_nonneg _)
    · intro x
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
    · exact cellGradient_truncateValue_tendsto hu1

end OAI.Analysis.PDE.Variational
end
end WrapFile1307

noncomputable section WrapFile1397
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceFieldGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceFieldSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceFieldSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceFieldSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_commutator_holder_interior (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hΩ : IsOpen Ω) (hS : IsOpen S) (hconv : Convex ℝ S)
    {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (A J : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E) α)
    (T₂ : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E →L[ℝ] E) α)
    (a : E → E →L[ℝ] E) (T : E → E)
    (hA : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A ⟨x, subset_closure hx⟩ = a (G x))
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ T (G x))
    (hT₂ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T₂ x = fderiv ℝ (fderiv ℝ T) (G x)) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x : E, ∀ hx : x ∈ S,
        OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩ =
          fieldCommutator a (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) T (G x)) ∧
      ‖R‖ ≤ Module.finrank ℝ E *
        (8 * (max 1 (L^α) * ‖U‖) * ‖A‖ * ‖J‖ +
          4 * (max 1 L * ‖U‖) * ‖A‖ * ‖T₂‖) := by
  obtain ⟨D, hD, hnD⟩ := U.exists_chart_first_holder hS hconv hG hGK hGΩ
    hL hDG hα hα1 hdiam
  have hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable one_ne_zero z) hDG hconv.closure hy hx
  obtain ⟨H, hH, hnH⟩ := U.exists_chart_second_holder hG.continuous hGK hL hLip hα
  refine ⟨holderFieldCommutator hα D H A J T₂, ?_, ?_⟩
  · intro x hx
    rw [value_holderFieldCommutator]
    have hj := U.genuine_derivatives hΩ (hGΩ hx)
    simp only [hD, hH, hA x hx, hJ, hT₂, fieldCommutator, hj.1, hj.2]
  · apply (holderFieldCommutator_norm_le hα D H A J T₂).trans
    gcongr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_commutator_holder (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hΩ : IsOpen Ω) (hS : IsOpen S) (hconv : Convex ℝ S)
    {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (A J : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E) α)
    (T₂ : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E →L[ℝ] E) α)
    (a : E → E →L[ℝ] E) (T : E → E)
    (hA : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = a (G x))
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ T (G x))
    (hT₂ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T₂ x = fderiv ℝ (fderiv ℝ T) (G x)) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x : E, ∀ hx : x ∈ S,
        OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩ =
          fieldCommutator a (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) T (G x)) ∧
      ‖R‖ ≤ Module.finrank ℝ E *
        (8 * (max 1 (L^α) * ‖U‖) * ‖A‖ * ‖J‖ +
          4 * (max 1 L * ‖U‖) * ‖A‖ * ‖T₂‖) :=
  exists_chart_commutator_holder_interior U hΩ hS hconv hG hGK hGΩ hL hDG
    hα hα1 hdiam A J T₂ a T (fun x hx => hA ⟨x, subset_closure hx⟩) hJ hT₂

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1397

noncomputable section WrapFile1398
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartDriftSourceFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartDriftSourceFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartDriftSourceSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartDriftSourceSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartDriftSourceEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartDriftSourceEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartDriftSourceEndSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartDriftSourceEndSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderChartDirectionalDrift (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (e : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα J V)) (holderEvaluate J e) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα K V) e)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_holderChartDirectionalDrift (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (e : E) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderChartDirectionalDrift hα D H J K V e) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (OAI.Analysis.Normed.Function.Holder.HolderMap.value V x)) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x e) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value D x (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x (OAI.Analysis.Normed.Function.Holder.HolderMap.value V x) e) := rfl

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderChartDirectionalDrift_norm_le (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {e : E} (he : ‖e‖ ≤ 1) :
    ‖holderChartDirectionalDrift hα D H J K V e‖ ≤
      8 * ‖H‖ * ‖J‖^2 * ‖V‖ + 4 * ‖D‖ * ‖K‖ * ‖V‖ := by
  unfold holderChartDirectionalDrift
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    calc
      _ ≤ 2 * (2 * ‖H‖ * (2 * ‖J‖ * ‖V‖)) * ‖J‖ := by
        gcongr
        · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
            (mul_le_mul_of_nonneg_left (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα J V) (by positivity))
        · exact holderEvaluate_norm_le J he
      _ = _ := by ring
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    calc
      _ ≤ 2 * ‖D‖ * (2 * ‖K‖ * ‖V‖) := by
        gcongr
        exact (holderEvaluate_norm_le _ he).trans (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα K V)
      _ = _ := by ring

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_directional_drift_formula {u : E → ℝ} {G : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (G x)) (hG : ContDiffAt ℝ 2 G x) (e v : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun y => u (G y)) z e) x v =
      fderiv ℝ (fderiv ℝ u) (G x) (fderiv ℝ G x v) (fderiv ℝ G x e) +
      fderiv ℝ u (G x) (fderiv ℝ (fderiv ℝ G) x v e) := by
  have hh : ContDiffAt ℝ 2 (fun y => u (G y)) x := hu.comp x hG
  have hd := ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const e x)
  rw [hd.fderiv]
  simpa using
    second_fderiv_comp hu hG v e

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_directional_drift_holder_interior {Ω K₀ S : Set E} {hΩK : Ω ⊆ K₀}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (hS : IsOpen S) (hconv : Convex ℝ S)
    {G : E → E} (hG : ContDiff ℝ 2 G)
    (hGK : MapsTo G (closure S) K₀) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) E α) (v : E → E)
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ G x)
    (hK : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hV : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V ⟨x, subset_closure hx⟩ = v x)
    {e : E} (he : ‖e‖ ≤ 1) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x : E, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩ =
        fderiv ℝ (fun z => fderiv ℝ (fun y => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G y)) z e) x (v x)) ∧
      ‖R‖ ≤ 8 * (max 1 (L^α) * ‖U‖) * ‖J‖^2 * ‖V‖ +
        4 * (max 1 L * ‖U‖) * ‖K‖ * ‖V‖ := by
  obtain ⟨D, hD, hnD⟩ := U.exists_chart_first_holder hS hconv (hG.of_le (by norm_num))
    hGK hGΩ hL hDG hα hα1 hdiam
  have hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable (by norm_num) z) hDG hconv.closure hy hx
  obtain ⟨H, hH, hnH⟩ := U.exists_chart_second_holder hG.continuous hGK hL hLip hα
  refine ⟨holderChartDirectionalDrift hα D H J K V e, ?_, ?_⟩
  · intro x hx
    have hu := (OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ U).contDiffAt (hΩ.mem_nhds (hGΩ hx))
    rw [value_holderChartDirectionalDrift, chart_directional_drift_formula hu hG.contDiffAt]
    have hj := U.genuine_derivatives hΩ (hGΩ hx)
    simp only [hD, hH, hJ, hK, hV x hx, hj.1, hj.2]
  · apply (holderChartDirectionalDrift_norm_le hα D H J K V he).trans
    gcongr

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_directional_drift_holder {Ω K₀ S : Set E} {hΩK : Ω ⊆ K₀}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (hS : IsOpen S) (hconv : Convex ℝ S)
    {G : E → E} (hG : ContDiff ℝ 2 G)
    (hGK : MapsTo G (closure S) K₀) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) E α) (v : E → E)
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ G x)
    (hK : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hV : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = v x)
    {e : E} (he : ‖e‖ ≤ 1) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x : E, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩ =
        fderiv ℝ (fun z => fderiv ℝ (fun y => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G y)) z e) x (v x)) ∧
      ‖R‖ ≤ 8 * (max 1 (L^α) * ‖U‖) * ‖J‖^2 * ‖V‖ +
        4 * (max 1 L * ‖U‖) * ‖K‖ * ‖V‖ :=
  exists_chart_directional_drift_holder_interior U hΩ hS hconv hG hGK hGΩ hL hDG
    hα hα1 hdiam J K V v hJ hK (fun x hx => hV ⟨x, subset_closure hx⟩) he

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1398

noncomputable section WrapFile0559
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def euclideanLatticeCell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) : Set (EuclideanSpace ℝ ι) :=
  OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' (L '' Icc a b)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeCoordinateField {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) (F : ι → EuclideanSpace ℝ ι → ℝ)
    (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  F (c.symm i) ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def CompatibleLatticeFaces {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (r : EuclideanSpace ℝ ι → ℝ)
    (F : ι → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) =
        r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y))) ∧
      linearPiola L (latticeCoordinateField c F) (i.insertNth (b i) y) i =
        linearPiola L (latticeCoordinateField c F) (i.insertNth (a i) y) i) ∨
    (0 ≤ r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) ∧
      0 ≤ r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y)))) ∨
    (linearPiola L (latticeCoordinateField c F) (i.insertNth (b i) y) i = 0 ∧
      linearPiola L (latticeCoordinateField c F) (i.insertNth (a i) y) i = 0)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurableSet_euclideanLatticeCell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) : MeasurableSet (euclideanLatticeCell c L a b) :=
  ((isCompact_Icc.image L.continuous).isClosed.preimage
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).continuous).measurableSet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isBounded_euclideanLatticeCell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) : Bornology.IsBounded (euclideanLatticeCell c L a b) := by
  apply ((isCompact_Icc.image L.continuous).image
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.continuous).isBounded.subset
  intro x hx
  exact ⟨OAI.Analysis.PDE.Green.euclideanCoordinates c x, hx, (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm_apply_apply x⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_euclidean_lattice_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 →
      ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x = 0)
    (hface : CompatibleLatticeFaces c L a b r F) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) = 0 := by
  let e := OAI.Analysis.PDE.Green.euclideanCoordinates c
  let G := latticeCoordinateField c F
  have hG : ContDiff ℝ 1 G := contDiff_pi.mpr (fun i => (hF (c.symm i)).comp e.symm.contDiff)
  have hdr (y v : Fin (m + 1) → ℝ) :
      fderiv ℝ (r ∘ e.symm) y v = fderiv ℝ r (e.symm y) (e.symm v) := by
    exact OAI.Analysis.PDE.Green.fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hr.of_le (by norm_num)) y v
  have hdf (y : Fin (m + 1) → ℝ) : coordinateDivergence G y =
      ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1) := by
    rw [coordinateDivergence_eq_components (hG.differentiable (by norm_num) y)]
    have hi (i : Fin (m + 1)) : fderiv ℝ (fun z => G z i) y (Pi.single i 1) =
        fderiv ℝ (F (c.symm i)) (e.symm y) (EuclideanSpace.single (c.symm i) 1) := by
      change fderiv ℝ (fun z => F (c.symm i) (e.symm z)) y (Pi.single i 1) = _
      have heq : fderiv ℝ (fun z => F (c.symm i) (e.symm z)) y (Pi.single i 1) =
          fderiv ℝ (F (c.symm i)) (e.symm y) (e.symm (Pi.single i 1)) :=
        OAI.Analysis.PDE.Green.fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hF (c.symm i)) y _
      rw [heq]
      exact congrArg (fderiv ℝ (F (c.symm i)) (e.symm y)) (OAI.Analysis.PDE.Green.euclideanCoordinates_symm_single c i)
    simp_rw [hi]
    exact c.symm.sum_comp (fun i => fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1))
  have hz := integral_divergence_parallelepiped_sublevel_zero L a b hab G hG
    (hr.comp e.symm.contDiff) (by
      intro y hy hyr heq
      apply hrne (e.symm y) (by simpa [euclideanLatticeCell, e] using hy) hyr
      ext v
      have hh := congrArg (fun D : (Fin (m + 1) → ℝ) →L[ℝ] ℝ => D (e v)) heq
      simpa only [hdr, e.symm_apply_apply, zero_apply] using hh)
    (by
      intro y hy
      change fderiv ℝ (r ∘ e.symm) y (G y) = 0
      rw [← sum_fderiv_coordinate_mul]
      simp_rw [hdr]
      have hs (i) : e.symm (Pi.single i 1) = EuclideanSpace.single (c.symm i) 1 :=
        OAI.Analysis.PDE.Green.euclideanCoordinates_symm_single c i
      simp_rw [hs]
      change (∑ i, fderiv ℝ r (e.symm y) (EuclideanSpace.single (c.symm i) 1) *
        F (c.symm i) (e.symm y)) = 0
      rw [c.symm.sum_comp (fun i => fderiv ℝ r (e.symm y) (EuclideanSpace.single i 1) *
        F i (e.symm y))]
      exact hzero _ hy) hface
  simp_rw [hdf] at hz
  have hz' : (∫ y in L '' Icc a b ∩ {y | r (e.symm y) < 0},
      ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1)) = 0 := by
    simpa only [Function.comp_def] using hz
  have hme : MeasurePreserving e := OAI.Analysis.PDE.Green.measurePreserving_euclideanCoordinates c
  have hm := hme.setIntegral_preimage_emb
    e.toHomeomorph.measurableEmbedding
    (fun y => ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1))
    (L '' Icc a b ∩ {y | r (e.symm y) < 0})
  have hfin := hm.trans hz'
  simpa only [euclideanLatticeCell, Set.preimage_inter, Set.preimage_ofPred_eq,
    e.symm_apply_apply] using hfin

end OAI.Analysis.PDE.Concentration
end
end WrapFile0559

noncomputable section WrapFile0682
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem real_operator_first_green_lattice
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r
      (fun i x => u x * OAI.Analysis.PDE.Green.realFlux (fun j => EuclideanSpace.single j 1) K v i x)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
    -(∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, ∑ j, K i j x * fderiv ℝ u x (EuclideanSpace.single i 1) *
        fderiv ℝ v x (EuclideanSpace.single j 1)) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : (euclideanLatticeCell c L a b ∩ {x | r x < 0}) ⊆ _)
  have hF := OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hv
  have hQ : IntegrableOn (fun x => ∑ i, fderiv ℝ u x (d i) * OAI.Analysis.PDE.Green.realFlux d K v i x)
      (euclideanLatticeCell c L a b ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (continuous_finsetSum _
      (fun i _ => (OAI.Analysis.PDE.Green.continuous_directional hu (d i)).mul (hF i).continuous))
  have hO : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K v i) x (d i))
      (euclideanLatticeCell c L a b ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (hF i) (d i))))
  have he := integral_divergence_euclidean_lattice_zero c L a b hab
    (fun i x => u x * OAI.Analysis.PDE.Green.realFlux d K v i x) (fun i => hu.mul (hF i)) hr hrne
    (fun x hx => by simp only [huz x hx, zero_mul, mul_zero, Finset.sum_const_zero]) hface
  change (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (fun y => u y * OAI.Analysis.PDE.Green.realFlux d K v i y) x (d i)) = 0 at he
  simp_rw [OAI.Analysis.PDE.Green.weightedFlux_divergence d _ hF hu] at he
  rw [integral_add hQ hO] at he
  have hquad (x : EuclideanSpace ℝ ι) :
      (∑ i, fderiv ℝ u x (d i) * OAI.Analysis.PDE.Green.realFlux d K v i x) =
        ∑ i, ∑ j, K i j x * fderiv ℝ u x (d i) * fderiv ℝ v x (d j) := by
    simp only [OAI.Analysis.PDE.Green.realFlux, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hquad, OAI.Analysis.PDE.Green.realFlux_divergence d K hK hv hdiv] at he
  exact eq_neg_of_add_eq_zero_right he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_current_first_green_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x *
      OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) v p x)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    -(∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (OAI.Analysis.PDE.Green.realCoefficientCLM e p q).contDiff.comp hA
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have h := real_operator_first_green_lattice c L a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hd hrne huz hface
  have hform (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian v x p q :=
    OAI.Analysis.PDE.Green.realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian v x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hv.contDiffAt)
  simpa only [hform, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.realGradient, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem real_operator_second_green_lattice
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 →
      (∑ i, ∑ j, K i j x * (fderiv ℝ r x (EuclideanSpace.single i 1) *
        fderiv ℝ r x (EuclideanSpace.single j 1))) = 0)
    (hface : CompatibleLatticeFaces c L a b r
      (OAI.Analysis.PDE.Green.secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
    ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : (euclideanLatticeCell c L a b ∩ {x | r x < 0}) ⊆ _)
  have hvF := OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hv
  have huF := OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hu
  have hvi : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K v i) x (d i))
      (euclideanLatticeCell c L a b ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (hvF i) (d i))))
  have hui : IntegrableOn (fun x => v x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K u i) x (d i))
      (euclideanLatticeCell c L a b ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (huF i) (d i))))
  have he := integral_divergence_euclidean_lattice_zero c L a b hab (OAI.Analysis.PDE.Green.secondGreenFlux d K u v)
    (OAI.Analysis.PDE.Green.contDiff_secondGreenFlux d K hK hu hv) hr hrne
    (OAI.Analysis.PDE.Green.secondGreenFlux_tangent d K hr hu huz hnormal) hface
  change (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.secondGreenFlux d K u v i) x (d i)) = 0 at he
  simp_rw [OAI.Analysis.PDE.Green.secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have heq := sub_eq_zero.mp he
  simpa only [OAI.Analysis.PDE.Green.realFlux_divergence d K hK hv hdiv,
    OAI.Analysis.PDE.Green.realFlux_divergence d K hK hu hdiv] using heq

end OAI.Analysis.PDE.Concentration
end
end WrapFile0682

noncomputable section WrapFile0683
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_current_second_green_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 → (OAI.Analysis.PDE.Dirichlet.quaternionForm (A x) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0)
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      v x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (OAI.Analysis.PDE.Green.realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have hn (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : r x = 0) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q *
        (fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) * fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector q))) = 0 := by
    rw [OAI.Analysis.PDE.Green.realCoefficients_quadratic]
    exact hnormal x hx
  have h := real_operator_second_green_lattice c L a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd hrne huz hn hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    OAI.Analysis.PDE.Green.realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_first_green_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) v p x)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, u x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    -(∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_first_green_lattice e c L a b hab hA
    (fun x j => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt j)
    hu hv hr hrne huz hface
  simpa only [OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt)] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_energy_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u p x)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, (-u x) *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)) =
    ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
  have h := moore_cofactor_first_green_lattice e c L a b hab hψ (hu.of_le (by norm_num))
    hu hr hrne huz hface
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient u x q) =
      (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
    simp_rw [mul_assoc]
    exact OAI.Analysis.PDE.Green.realCoefficients_quadratic _ e (OAI.Analysis.PDE.Dirichlet.realGradient u x)
  simp_rw [he] at h
  simp_rw [neg_mul]
  rw [integral_neg, h, neg_neg]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_second_green_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 → (OAI.Analysis.PDE.Dirichlet.quaternionForm
      (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0)
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u v)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, u x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, v x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_second_green_lattice e c L a b hab hA
    (fun _ => OAI.OLinearAlgebra.Moore.mooreCofactor_isHermitian n _)
    (fun x j => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt j)
    hu hv hr hrne huz hnormal hface
  simpa only [OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt),
    OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hu.contDiffAt)] using h

end OAI.Analysis.PDE.Concentration
end
end WrapFile0683

noncomputable section WrapFile0684
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_energy_lattice_nonneg {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u p x))
    (hpos : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)).PosSemidef) :
    0 ≤ ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, (-u x) *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  rw [moore_cofactor_energy_lattice e c L a b hab hψ hu hr hrne huz hface]
  apply setIntegral_nonneg ((measurableSet_euclideanLatticeCell c L a b).inter
    (isOpen_lt hr.continuous continuous_const).measurableSet)
  intro x hx
  exact (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff (OAI.OLinearAlgebra.Moore.mooreCofactor_isHermitian n _)).mp
    (OAI.OLinearAlgebra.Moore.mooreCofactor_posSemidef _ (hpos x hx)) _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cofactor_background_bound_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {B r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)) p q) u p x))
    (hpos : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)).PosSemidef) :
    OAI.Analysis.PDE.Energy.cofactorBackgroundMass e (euclideanLatticeCell c L a b ∩ {x | r x < 0}) B u ≤
      (n : ℝ) * OAI.Analysis.PDE.Energy.determinantMass e (euclideanLatticeCell c L a b ∩ {x | r x < 0})
        (fun y => B y + u y) u := by
  let A := OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y)
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : (euclideanLatticeCell c L a b ∩ {x | r x < 0}) ⊆ _)
  have hXi := OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (OAI.Analysis.PDE.Energy.continuous_mass_integrand e (hB.add hu) hu.continuous)
  have hYi := OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (OAI.Analysis.PDE.Energy.continuous_background_integrand e hB hu)
  have hp (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) =
        (n : ℝ) * ((-u x) * OAI.OLinearAlgebra.Moore.mooreDet n (A x)) -
          (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) := by
    have he : OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) +
        OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) = (n : ℝ) * OAI.OLinearAlgebra.Moore.mooreDet n (A x) := by
      rw [← OAI.OLinearAlgebra.Moore.mooreDifferential_add,
        ← OAI.Analysis.PDE.Energy.hessian_sum e (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) x]
      exact OAI.OLinearAlgebra.Moore.mooreDifferential_self n (A x)
    linear_combination (-u x) * he
  have hg := moore_cofactor_energy_lattice_nonneg e c L a b hab (hB.add hu)
    (hu.of_le (by norm_num)) hr hrne huz hface hpos
  change 0 ≤ ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
    (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) at hg
  simp_rw [hp] at hg
  rw [integral_sub (hXi.const_mul _) hYi, integral_const_mul] at hg
  exact sub_nonneg.mp hg

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_determinant_energy_comparison_lattice {n s m : ℕ}
    (e : Fin s → Quaternion ℝ)
    (c : (Fin (n + 2) × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {B r u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)) p q) u p x))
    (hu0 : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0}, u x ≤ 0)
    (hpos : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)).PosSemidef)
    (hrank : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∃ w : Fin (n + 2) → Quaternion ℝ, OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w)
    {lam : ℝ} (hlam : 0 < lam)
    (heq : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) = lam * μ x) :
    let S := euclideanLatticeCell c L a b ∩ {x | r x < 0}
    let X₀ := ∫ x in S, (-u x) * μ x
    let E := OAI.Analysis.PDE.Energy.determinantSegmentEnergy e S B u / lam
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ X₀ + E ∧ X₀ + E ≤ X₀ := by
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : (euclideanLatticeCell c L a b ∩ {x | r x < 0}) ⊆ _)
  have hS : MeasurableSet (euclideanLatticeCell c L a b ∩ {x | r x < 0}) :=
    (measurableSet_euclideanLatticeCell c L a b).inter
      (isOpen_lt hr.continuous continuous_const).measurableSet
  have hbound := cofactor_background_bound_lattice e c L a b hab hB hu hr hrne huz hface hpos
  have h := OAI.Analysis.PDE.Energy.determinant_energy_comparison_of_background_bound e hS hb hB hu hu0 hpos hrank
    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hbound)
  rw [OAI.Analysis.PDE.Energy.determinantMass_of_equation e hS _ _ _ lam heq] at h
  exact OAI.Analysis.PDE.Energy.scaled_energy_comparison hlam h

end OAI.Analysis.PDE.Concentration
end
end WrapFile0684

noncomputable section WrapFile1399
noncomputable section
open Filter Set
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fieldDerivative_congr_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} {T R : E → E} {x : E}
    (hu : u =ᶠ[𝓝 x] v) (hT : T =ᶠ[𝓝 x] R) :
    fieldDerivative u T =ᶠ[𝓝 x] fieldDerivative v R := by
  filter_upwards [hu.fderiv (𝕜 := ℝ), hT] with y hy hz
  simp only [fieldDerivative, hy, hz]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_fieldDerivative_eq_at {n : ℕ}
    {u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} (hu : ContDiffAt ℝ 3 u x) (hT : ContDiffAt ℝ 2 T x)
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 x] f) :
    ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (fieldDerivative u T) x = fderiv ℝ f x (T x) / f x +
        fieldCommutator (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) u T x := by
  obtain ⟨v, hv, hvu⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hu
  obtain ⟨R, hR, hRT⟩ := exists_contDiff_extension_near_compact
    (K := {x}) isCompact_singleton (fun y hy => by simpa using (mem_singleton_iff.mp hy) ▸ hT)
  have hRT := hRT x (mem_singleton x)
  have hHv := OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hvu
  have hveq : (fun y => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v y)) =ᶠ[𝓝 x] f := by
    filter_upwards [hvu.eventuallyEq_nhds, heq] with y hy hz
    rwa [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hy]
  have h := log_equation_fieldDerivative_eq hv hR hf hveq
  rw [ellipticTrace_congr_germ _ (fieldDerivative_congr_germ hvu hRT)] at h
  have hD := hvu.fderiv_eq (𝕜 := ℝ)
  have hDD := (hvu.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  have hDT := hRT.fderiv_eq (𝕜 := ℝ)
  have hDDT := (hRT.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simpa only [ellipticTrace, fieldCommutator, hHv, hD, hDD, hDT, hDDT, hRT.eq_of_nhds] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_field_comp_germ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {G P : E → E} {u : E → ℝ} {y : E} (e : E)
    (hG : Differentiable ℝ G) (hu : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u (G z))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id) :
    (fun z => fieldDerivative u (chartTangentField G P e) (G z)) =ᶠ[𝓝 y]
      (fun z => fderiv ℝ (fun q => u (G q)) z e) := by
  filter_upwards [hu, hinv] with z hz hi
  have hd : fderiv ℝ (fun q => u (G q)) z =
      (fderiv ℝ u (G z)).comp (fderiv ℝ G z) :=
    (hz.hasFDerivAt.comp z (hG z).hasFDerivAt).fderiv
  simp only [hd, fieldDerivative, chartTangentField, hi, id_eq, ContinuousLinearMap.comp_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_chart_tangent {n : ℕ}
    {u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {G P : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P) (e y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hu : ContDiffAt ℝ 3 u (G y)) (hf : DifferentiableAt ℝ f (G y))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id)
    (heq : (fun z => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G y)] f) :
    let A := fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)
    let w := fun z => fderiv ℝ (fun q => u (G q)) z e
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) w y =
      fderiv ℝ f (G y) (fderiv ℝ G y e) / f (G y) +
      fieldCommutator A u (chartTangentField G P e) (G y) +
      fderiv ℝ w y (inverseChartDrift A G P y) := by
  dsimp only
  let T := chartTangentField G P e
  let A := fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)
  have hT : ContDiff ℝ 2 T := contDiff_chartTangentField hG hP e
  have hW : ContDiffAt ℝ 2 (fieldDerivative u T) (G y) :=
    (hu.fderiv_right (by norm_num)).clm_apply hT.contDiffAt
  have hUn : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u (G z) := by
    have hn : ∀ᶠ z in 𝓝 (G y), ContDiffAt ℝ 3 u z := hu.eventually (by norm_num)
    filter_upwards [hG.continuous.continuousAt.tendsto.eventually hn] with z hz
    exact hz.differentiableAt (by norm_num)
  have hw := chart_field_comp_germ e (hG.differentiable (by norm_num)) hUn hinv
  have hchange := ellipticTrace_inverse_chart_with_drift A
    (hP.differentiable (by norm_num) (G y)) (hG.of_le (by norm_num)).contDiffAt hW hinv
  rw [ellipticTrace_congr_germ _ hw, hw.fderiv_eq (𝕜 := ℝ)] at hchange
  rw [log_equation_fieldDerivative_eq_at hu hT.contDiffAt hf heq] at hchange
  have hTy : T (G y) = fderiv ℝ G y e := by
    simp only [T, chartTangentField, hinv.eq_of_nhds, id_eq]
  simpa only [hTy, T, A] using hchange

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1399

noncomputable section WrapFile1400
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_log_chart_tangent_source {n : ℕ}
    {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) {G P : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (he : ‖e‖ ≤ 1)
    (A J B : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α)
    (C D : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S)
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α) (Q : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hA : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A ⟨x, subset_closure hx⟩ = OAI.Analysis.PDE.Dirichlet.logRealOperator
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) (G x)))
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ (chartTangentField G P e) (G x))
    (hC : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value C x =
      fderiv ℝ (fderiv ℝ (chartTangentField G P e)) (G x))
    (hB : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ G x)
    (hD : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ (fderiv ℝ G) x)
    (hV : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V ⟨x, subset_closure hx⟩ = inverseChartDrift
      (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) z)) G P x)
    (hQ : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x, subset_closure hx⟩ =
      fderiv ℝ f (G x) (fderiv ℝ G x e) / f (G x))
    (hu : ∀ x ∈ S, ContDiffAt ℝ 3 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) (G x))
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f (G x))
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (heq : ∀ x ∈ S,
      (fun z => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
        (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) z)) =ᶠ[𝓝 (G x)] f) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x, ∀ hx : x ∈ S, ellipticTrace
        (fun z => pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) (G z))))
        (fun z => fderiv ℝ (fun y => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G y)) z e) x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩) ∧
      ‖R‖ ≤ ‖Q‖ + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) *
        (8 * (max 1 (L^α) * ‖U‖) * ‖A‖ * ‖J‖ + 4 * (max 1 L * ‖U‖) * ‖A‖ * ‖C‖) +
        (8 * (max 1 (L^α) * ‖U‖) * ‖B‖^2 * ‖V‖ + 4 * (max 1 L * ‖U‖) * ‖D‖ * ‖V‖) := by
  obtain ⟨R₁, hR₁, hn₁⟩ := exists_chart_commutator_holder_interior U hΩ hS hconv
    (hG.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam A J C
      (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) z))
      (chartTangentField G P e) hA hJ hC
  obtain ⟨R₂, hR₂, hn₂⟩ := exists_chart_directional_drift_holder_interior U hΩ hS hconv
    (hG.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam B D V
    (inverseChartDrift (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) z)) G P) hB hD hV he
  refine ⟨Q + R₁ + R₂, ?_, ?_⟩
  · intro x hx
    have hh := log_equation_chart_tangent hG hP e x (hu x hx) (hf x hx) (hinv x hx) (heq x hx)
    dsimp only at hh
    change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x, subset_closure hx⟩ +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value R₁ ⟨x, subset_closure hx⟩ + OAI.Analysis.Normed.Function.Holder.HolderMap.value R₂ ⟨x, subset_closure hx⟩
    rw [hQ x hx, hR₁ x hx, hR₂ x hx]
    exact hh
  · exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl hn₁)) hn₂)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1400

noncomputable section WrapFile1401
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryTraceHolderFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryTraceHolderFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryTraceHolderSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryTraceHolderSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryTraceHolderEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryTraceHolderEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderEllipticTrace (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  ∑ i, holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H
    (holderEvaluate A (stdOrthonormalBasis ℝ E i))) (stdOrthonormalBasis ℝ E i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_holderEllipticTrace (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderEllipticTrace hα A H) x =
      ∑ i, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x (stdOrthonormalBasis ℝ E i))
        (stdOrthonormalBasis ℝ E i) := by
  change OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM (holderEllipticTrace hα A H) x = _
  simp [holderEllipticTrace, map_sum]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderEllipticTrace_norm_le (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) :
    ‖holderEllipticTrace hα A H‖ ≤ (Module.finrank ℝ E : ℝ) * (2 * ‖H‖ * ‖A‖) := by
  unfold holderEllipticTrace
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), 2 * ‖H‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hi : ‖stdOrthonormalBasis ℝ E i‖ ≤ 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i |>.le
      exact (holderEvaluate_norm_le _ hi).trans ((OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
        (mul_le_mul_of_nonneg_left (holderEvaluate_norm_le A hi) (by positivity)))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticTrace_sub_at (A : E → E →L[ℝ] E) {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ellipticTrace A (fun y => u y-v y) x = ellipticTrace A u x-ellipticTrace A v x := by
  obtain ⟨u', hu', heu⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hu
  obtain ⟨v', hv', hev⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hv
  have hsub : (fun y => u' y-v' y) =ᶠ[nhds x] (fun y => u y-v y) := heu.sub hev
  have hs := ellipticTrace_sub A hu' hv' x
  rw [ellipticTrace_congr_germ A hsub, ellipticTrace_congr_germ A heu,
    ellipticTrace_congr_germ A hev] at hs
  exact hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_subtracted_holder_source {S : Set E} (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (a : E → E →L[ℝ] E) (u v : E → ℝ)
    (hA : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = a x)
    (hH : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ v) x)
    (hu : ∀ x : S, ContDiffAt ℝ 2 u x) (hv : ∀ x : S, ContDiffAt ℝ 2 v x)
    (heq : ∀ x : S, ellipticTrace a u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α,
      (∀ x : S, ellipticTrace a (fun y => u y-v y) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x) ∧
      ‖Q‖ ≤ ‖R‖ + (Module.finrank ℝ E : ℝ) * (2 * ‖H‖ * ‖A‖) := by
  refine ⟨R-holderEllipticTrace hα A H, ?_, ?_⟩
  · intro x
    rw [ellipticTrace_sub_at a (hu x) (hv x), heq x, ellipticTrace_eq_hessian_sum a (hv x)]
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value R x - _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x - OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderEllipticTrace hα A H) x
    rw [value_holderEllipticTrace]
    simp only [hA, hH]
  · exact (norm_sub_le _ _).trans (add_le_add le_rfl (holderEllipticTrace_norm_le hα A H))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1401

noncomputable section WrapFile1402
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_remainder_source {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {α : ℝ} (hα : 0 ≤ α) (A : E → E →L[ℝ] E)
    (G : E → E) (f g : E → ℝ) (hf : ContDiff ℝ 3 f)
    (hg : ContDiff ℝ 3 g) (hG : ContDiff ℝ 3 G) (v : E)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (ha : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x)
    (hH : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (g ∘ G) v)) x)
    (x : S) (heq : ellipticTrace A (OAI.Analysis.PDE.Dirichlet.directionalDerivative (f ∘ G) v) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    ellipticTrace A (OAI.Analysis.PDE.Dirichlet.directionalDerivative ((fun y => f y-g y) ∘ G) v) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (R-holderEllipticTrace hα a H) x := by
  have he : OAI.Analysis.PDE.Dirichlet.directionalDerivative ((fun y => f y-g y) ∘ G) v =
      fun y => OAI.Analysis.PDE.Dirichlet.directionalDerivative (f ∘ G) v y-OAI.Analysis.PDE.Dirichlet.directionalDerivative (g ∘ G) v y := by
    funext y
    exact congrArg (fun L : E →L[ℝ] ℝ => L v)
      (fderiv_sub ((hf.comp hG).differentiable (by norm_num) y)
        ((hg.comp hG).differentiable (by norm_num) y))
  have hdf : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative (f ∘ G) v) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative (hf.comp hG) (by norm_num) v
  have hdg : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative (g ∘ G) v) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative (hg.comp hG) (by norm_num) v
  rw [he, ellipticTrace_sub_at _ hdf.contDiffAt hdg.contDiffAt, heq]
  change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x-OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderEllipticTrace hα a H) x
  rw [ellipticTrace_eq_hessian_sum _ hdg.contDiffAt,value_holderEllipticTrace]
  simp only [ha,hH]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem actual_value_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (u : E → ℝ)
    (hU : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) {x : E} (hx : x ∈ Ω) :
    OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) =ᶠ[𝓝 x] u := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK hy), hU]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_actual_log_chart_tangent_source {n : ℕ}
    {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) {G P : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (he : ‖e‖ ≤ 1)
    (A J B : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α)
    (C D : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S)
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α) (Q : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α)
    (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 3 u)
    (hU : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x)
    (hA : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A ⟨x, subset_closure hx⟩ =
      OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G x)))
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ (chartTangentField G P e) (G x))
    (hC : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value C x =
      fderiv ℝ (fderiv ℝ (chartTangentField G P e)) (G x))
    (hB : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ G x)
    (hD : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ (fderiv ℝ G) x)
    (hV : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V ⟨x, subset_closure hx⟩ = inverseChartDrift
      (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) G P x)
    (hQ : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x, subset_closure hx⟩ =
      fderiv ℝ f (G x) (fderiv ℝ G x e) / f (G x))
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f (G x))
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (heq : ∀ x ∈ S,
      (fun z => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G x)] f) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x, ∀ hx : x ∈ S, ellipticTrace
        (fun z => pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))))
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) e) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩) ∧
      ‖R‖ ≤ ‖Q‖ + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) *
        (8 * (max 1 (L^α) * ‖U‖) * ‖A‖ * ‖J‖ + 4 * (max 1 L * ‖U‖) * ‖A‖ * ‖C‖) +
        (8 * (max 1 (L^α) * ‖U‖) * ‖B‖^2 * ‖V‖ + 4 * (max 1 L * ‖U‖) * ‖D‖ * ‖V‖) := by
  obtain ⟨R₁,hR₁,hn₁⟩ := exists_chart_commutator_holder_interior U hΩ hS hconv
    (hG.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam A J C
    (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z))
    (chartTangentField G P e) hA hJ hC
  obtain ⟨R₂,hR₂,hn₂⟩ := exists_chart_directional_drift_holder_interior U hΩ hS hconv
    (hG.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam B D V
    (inverseChartDrift (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) G P) hB hD hV he
  refine ⟨Q+R₁+R₂, ?_, ?_⟩
  · intro x hx
    have hw := actual_value_germ U hΩ u hU (hGΩ hx)
    have hc : (fun y => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G y)) =ᶠ[𝓝 x] u ∘ G :=
      hG.continuous.continuousAt.tendsto.eventually hw
    have hd : (fun z => fderiv ℝ (fun y => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G y)) z e)
        =ᶠ[𝓝 x] OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) e := by
      filter_upwards [hc.fderiv (𝕜 := ℝ)] with z hz
      exact congrArg (fun T => T e) hz
    have hr₁ := hR₁ x hx
    simp only [fieldCommutator, hw.fderiv_eq (𝕜 := ℝ), (hw.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)] at hr₁
    have hr₂ := hR₂ x hx
    rw [hd.fderiv_eq (𝕜 := ℝ)] at hr₂
    change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x, subset_closure hx⟩ +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value R₁ ⟨x, subset_closure hx⟩ + OAI.Analysis.Normed.Function.Holder.HolderMap.value R₂ ⟨x, subset_closure hx⟩
    rw [hQ x hx, hr₁, hr₂]
    exact log_equation_chart_tangent hG hP e x hu.contDiffAt (hf x hx) (hinv x hx) (heq x hx)
  · exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl hn₁)) hn₂)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1402

noncomputable section WrapFile0655
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regular_or_locally_zero_compact_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) {r q : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hreg : ∀ x ∈ K, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ q =ᶠ[𝓝 x] (fun _ => 0))
    (hz : ∀ x, r x = 0 → q x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ C * ‖r y‖ := by
  apply compact_local_bound hK
  intro x hx
  by_cases hrx : r x = 0
  · rcases hreg x hx hrx with h | h
    · exact regular_zero_local_bound hr hq h hrx hz
    · refine ⟨0, le_rfl, ?_⟩
      filter_upwards [h] with y hy
      simp only [hy, norm_zero, zero_mul, le_refl]
  · exact nonzero_local_bound hr.continuous hq.continuous hrx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_cell_of_normal_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 2 r)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ Icc a b,
      ‖∑ i, fderiv ℝ r x (Pi.single i 1) * F i x‖ ≤ C * ‖r x‖)
    (hzero : ∀ x, r x = 0 → ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x = 0)
    (hface : CompatibleBoxFaces a b r F) :
    (∫ x in Icc a b ∩ {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 0 := by
  let q := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let β := fun x => q x / r x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hq : ContDiff ℝ 1 q := ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul (hF i))
  have hβ : IntegrableOn β (Icc a b) := by
    change Integrable (q / r) (volume.restrict (Icc a b))
    apply (show IntegrableOn (fun _ : Fin (m + 1) → ℝ => C) (Icc a b) volume from
      continuous_const.integrableOn_Icc).mono'
      (hq.continuous.measurable.div hr.continuous.measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    change ‖q x / r x‖ ≤ C
    by_cases hrx : r x = 0
    · simpa [hrx] using hC0
    · rw [norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hrx)).mpr (hC x hx)
  have hfactor (x) : q x = r x * β x := by
    dsimp [β]
    by_cases hx : r x = 0
    · simpa only [hx, zero_mul] using hzero x hx
    · field_simp
  have hdc : Continuous divF := continuous_finsetSum _
    (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have hpath (k : ℕ) : (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) =
      -(∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * β x) := by
    have hg := integral_product_divergence_box a b hab F hF
      (contDiff_boundaryCutoff (hr.of_le (by norm_num)) k) (by
        intro i y hy
        rcases hface i y hy with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
        · rw [h1,h2]
        · rw [boundaryCutoff_zero h1, boundaryCutoff_zero h2]
          simp
        · rw [h1,h2]
          simp)
    have hflux (x : Fin (m + 1) → ℝ) :
        (∑ i, fderiv ℝ (fun y => boundaryCutoff (r y) k) x (Pi.single i 1) * F i x) =
          transitionSlope (-((k : ℝ) + 1) * r x) * β x := by
      simp_rw [fderiv_boundaryCutoff (hr.of_le (by norm_num))]
      calc
        _ = (-((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r x)) * q x := by
          dsimp [q]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [hfactor]; unfold transitionSlope; ring
    simpa only [hflux] using hg
  have ht := integral_boundaryCutoff_inter_tendsto (μ := volume) (K := Icc a b)
    hr.continuous hdc hdc.integrableOn_Icc
  have hz := (integral_transitionSlope_tendsto_zero hr.continuous hβ).neg
  have hz' : Tendsto (fun k : ℕ => ∫ x in Icc a b, boundaryCutoff (r x) k * divF x)
      atTop (𝓝 0) := by
    simpa only [hpath, neg_zero] using hz
  exact tendsto_nhds_unique ht hz'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_cell_localized {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ Icc a b, r x = 0 → fderiv ℝ r x ≠ 0 ∨
      ∀ᶠ y in 𝓝 x, ∀ i, F i y = 0)
    (hzero : ∀ x, r x = 0 → ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x = 0)
    (hface : CompatibleBoxFaces a b r F) :
    (∫ x in Icc a b ∩ {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 0 := by
  let q := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  have hq : ContDiff ℝ 1 q := ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul (hF i))
  have hregq : ∀ x ∈ Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ q =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx hz
    rcases hreg x hx hz with h | h
    · exact Or.inl h
    · apply Or.inr
      filter_upwards [h] with y hy
      simp only [q, hy, mul_zero, Finset.sum_const_zero]
  obtain ⟨C, hC0, hC⟩ := regular_or_locally_zero_compact_bound isCompact_Icc
    (hr.of_le (by norm_num)) hq hregq hzero
  exact integral_divergence_cell_of_normal_bound a b hab F hF hr hC0 hC hzero hface

end OAI.Analysis.PDE.Green
end
end WrapFile0655

noncomputable section WrapFile0656
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_coordinate_cell_localized
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] {m : ℕ}
    (e : E ≃L[ℝ] (Fin (m + 1) → ℝ)) (he : MeasurePreserving e)
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → E → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : E → ℝ} (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ e ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0 ∨
      ∀ᶠ y in 𝓝 x, ∀ i, F i y = 0)
    (hzero : ∀ x, r x = 0 →
      ∑ i, fderiv ℝ r x (e.symm (Pi.single i 1)) * F i x = 0)
    (hface : CompatibleBoxFaces a b (fun y => r (e.symm y)) (fun i y => F i (e.symm y))) :
    (∫ x in (e ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (e.symm (Pi.single i 1))) = 0 := by
  have hc : ContDiff ℝ 2 (fun y => r (e.symm y)) := hr.comp e.symm.contDiff
  have hfc : ∀ i, ContDiff ℝ 1 (fun y => F i (e.symm y)) :=
    fun i => (hF i).comp e.symm.contDiff
  have hdr (y v : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun z => r (e.symm z)) y v = fderiv ℝ r (e.symm y) (e.symm v) := by
    simpa only using! fderiv_comp_linear_apply e.symm.toContinuousLinearMap
      (hr.of_le (by norm_num)) y v
  have hdf (i) (y v : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun z => F i (e.symm z)) y v =
        fderiv ℝ (F i) (e.symm y) (e.symm v) := by
    simpa only using! fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hF i) y v
  have hreg' : ∀ y ∈ Icc a b, r (e.symm y) = 0 →
      fderiv ℝ (fun z => r (e.symm z)) y ≠ 0 ∨
      ∀ᶠ z in 𝓝 y, ∀ i, F i (e.symm z) = 0 := by
    intro y hy hyr
    rcases hreg (e.symm y) (by simpa using hy) hyr with h | h
    · apply Or.inl
      intro hz
      apply h
      ext v
      have hh := congrArg (fun Q : (Fin (m + 1) → ℝ) →L[ℝ] ℝ => Q (e v)) hz
      simpa only [hdr, e.symm_apply_apply, zero_apply] using hh
    · exact Or.inr ((e.symm.continuous.tendsto y).eventually h)
  have htang : ∀ y, r (e.symm y) = 0 →
      ∑ i, fderiv ℝ (fun z => r (e.symm z)) y (Pi.single i 1) * F i (e.symm y) = 0 := by
    intro y hy
    simpa only [hdr] using hzero (e.symm y) hy
  have hz := integral_divergence_cell_localized a b hab
    (fun i y => F i (e.symm y)) hfc hc hreg' htang hface
  simp_rw [hdf] at hz
  have hm := he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y => ∑ i, fderiv ℝ (F i) (e.symm y) (e.symm (Pi.single i 1)))
    (Icc a b ∩ {y | r (e.symm y) < 0})
  simpa only [Set.preimage_inter, Set.preimage_ofPred_eq, e.symm_apply_apply, hz] using hm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_euclidean_cell_localized
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, ∀ i, F i y = 0)
    (hzero : ∀ x, r x = 0 →
      ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x = 0)
    (hface : CompatibleCellFaces c a b r F) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) = 0 := by
  have hzero' : ∀ x, r x = 0 → ∑ i : Fin (m + 1),
      fderiv ℝ r x ((euclideanCoordinates c).symm (Pi.single i 1)) * F (c.symm i) x = 0 := by
    intro x hx
    simp only [euclideanCoordinates_symm_single]
    rw [c.symm.sum_comp (fun j => fderiv ℝ r x (EuclideanSpace.single j 1) * F j x)]
    exact hzero x hx
  have hreg' : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, ∀ i, F (c.symm i) y = 0 := by
    intro x hx hrx
    rcases hreg x hx hrx with h | h
    · exact Or.inl h
    · exact Or.inr (h.mono (fun y hy i => hy (c.symm i)))
  have hz := integral_divergence_coordinate_cell_localized (euclideanCoordinates c)
    (measurePreserving_euclideanCoordinates c) a b hab (fun i => F (c.symm i))
    (fun i => hF (c.symm i)) hr hreg' hzero' hface
  have hsum (x : EuclideanSpace ℝ ι) :=
    c.symm.sum_comp (fun j => fderiv ℝ (F j) x (EuclideanSpace.single j 1))
  simpa only [euclideanCoordinates_symm_single, hsum] using hz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondGreenFlux_eventually_zero
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) (u v : E → ℝ) (x : E)
    (hv : v =ᶠ[𝓝 x] (fun _ => 0)) :
    ∀ᶠ y in 𝓝 x, ∀ i, secondGreenFlux d K u v i y = 0 := by
  have hloc : ∀ᶠ y in 𝓝 x, v =ᶠ[𝓝 y] (fun _ => 0) := eventually_eventually_nhds.mpr hv
  filter_upwards [hloc] with y hy i
  apply secondGreenFlux_zero_of_test_jet d K u v y hy.eq_of_nhds
  rw [hy.fderiv_eq]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem real_operator_second_green_cell_localized
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) *
      secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v i x = 0)
    (hface : CompatibleCellFaces c a b r
      (secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hvF := contDiff_realFlux d K hK hv
  have huF := contDiff_realFlux d K hK hu
  have hvi : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (realFlux d K v i) x (d i))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (hvF i) (d i))))
  have hui : IntegrableOn (fun x => v x * ∑ i, fderiv ℝ (realFlux d K u i) x (d i))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (huF i) (d i))))
  have hreg' : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, ∀ i, secondGreenFlux d K u v i y = 0 := by
    intro x hx hrx
    rcases hreg x hx hrx with h | h
    · exact Or.inl h
    · exact Or.inr (secondGreenFlux_eventually_zero d K u v x h)
  have he := integral_divergence_euclidean_cell_localized c a b hab
    (secondGreenFlux d K u v) (contDiff_secondGreenFlux d K hK hu hv) hr hreg' hzero hface
  change (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (secondGreenFlux d K u v i) x (d i)) = 0 at he
  simp_rw [secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have heq := sub_eq_zero.mp he
  simpa only [realFlux_divergence d K hK hv hdiv,
    realFlux_divergence d K hK hu hdiv] using heq

end OAI.Analysis.PDE.Green
end
end WrapFile0656

noncomputable section WrapFile1661
open Set
open scoped Matrix Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessianField_isHermitian {n s : ℕ}
    {Ω K : Set (CoordinateSpace n s)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω) (e : Fin s → Q)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (x : K) :
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α e f) x).IsHermitian := by
  let a := OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α e f)
  have hc := OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension a
  have hstar : Continuous (fun A : Matrix (Fin n) (Fin n) Q ↦ Aᴴ) := by fun_prop
  have hi : EqOn (fun y ↦ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension a y)ᴴ) (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension a) Ω := by
    intro y hy
    change (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension a y)ᴴ = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension a y
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply a (hΩK hy)]
    have hH := quaternionHessian_isHermitian e
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ f).contDiffAt (hΩ.mem_nhds hy))
    simpa only [a, quaternionHessianField_eq hΩ hΩK α e f hy, Matrix.IsHermitian] using hH
  have hk := hi.of_subset_closure (hstar.comp_continuousOn hc) hc hΩK hKΩ
  change (a x)ᴴ = a x
  simpa only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply a x.property] using hk x.property

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1661
