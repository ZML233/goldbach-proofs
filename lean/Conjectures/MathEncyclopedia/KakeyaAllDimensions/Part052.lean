import Mathlib.Analysis.Calculus.FDeriv.Extend
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part031
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part033
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part036
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part037
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part038

noncomputable section WrapFile1619
open Set Metric Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem locally_uniform_limit_zeroExtend {E Y : Type*} [TopologicalSpace E]
    [UniformSpace Y] [Zero Y] {Ω : Set E} {u : ℕ → E → Y} {v : Ω → Y}
    (h : TendstoLocallyUniformly (fun k (x : Ω) ↦ u k x) v atTop) :
    TendstoLocallyUniformlyOn u (zeroExtend v) atTop Ω := by
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  have heq : (zeroExtend v) ∘ ((↑) : Ω → E) = v := by
    funext x
    exact zeroExtend_apply v x.property
  rw [heq]
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_solution_limit_on_open {n : ℕ}
    {Ω : Set (CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (u : ℕ → CoordinateSpace n 4 → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    {M₀ M₁ M₂ : ℝ}
    (h₀ : ∀ k x, x ∈ Ω → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, x ∈ Ω → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, x ∈ Ω → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (hholder : ∀ K : Set (CoordinateSpace n 4), IsCompact K → K ⊆ Ω →
      ∃ α C : ℝ, 0 < α ∧ ∀ k x, x ∈ K → ∀ y, y ∈ K →
        ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤ C * dist x y ^ α)
    {F : ℕ → CoordinateSpace n 4 → ℝ} {g : CoordinateSpace n 4 → ℝ}
    (hF : ∀ x ∈ Ω, Tendsto (fun k ↦ F k x) atTop (𝓝 (g x)))
    (hg : ∀ x ∈ Ω, 0 < g x)
    (heq : ∀ k x, x ∈ Ω → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u k) x) = F k x)
    (hpos : ∀ k x, x ∈ Ω → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u k) x)).PosDef) :
    ∃ v : CoordinateSpace n 4 → ℝ, ContDiffOn ℝ 2 v Ω ∧
      (∀ x ∈ Ω, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x) = g x ∧
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x)).PosDef) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformlyOn (fun k ↦ u (φ k)) v atTop Ω ∧
        TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (u (φ k))) (fderiv ℝ v) atTop Ω ∧
        TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k))))
          (fderiv ℝ (fderiv ℝ v)) atTop Ω := by
  obtain ⟨v₀, G₀, H₀, _, _, _, φ, hφ, hv₀, hG₀, hH₀⟩ :=
    exists_jet_locally_uniform_limit_on_open hΩ u hu h₀ h₁ h₂ hholder
  let v := zeroExtend v₀
  let G := zeroExtend G₀
  let H := zeroExtend H₀
  have hv : TendstoLocallyUniformlyOn (fun k ↦ u (φ k)) v atTop Ω :=
    locally_uniform_limit_zeroExtend hv₀
  have hG : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (u (φ k))) G atTop Ω :=
    locally_uniform_limit_zeroExtend hG₀
  have hH : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k)))) H atTop Ω :=
    locally_uniform_limit_zeroExtend hH₀
  have hvpoint : ∀ x ∈ Ω, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (v x)) :=
    fun x hx ↦ hv.tendsto_at hx
  have hder := second_fderiv_of_locally_uniform_limit hΩ (fun k ↦ hu (φ k)) hvpoint hG hH
  refine ⟨v, contDiffOn_two_of_locally_uniform_derivatives hΩ
    (fun k ↦ hu (φ k)) hvpoint hG hH, ?_, φ, hφ, hv, ?_, ?_⟩
  · exact local_moore_equation_limit hΩ (fun k ↦ hu (φ k)) hvpoint hG hH
      (fun x hx ↦ (hF x hx).comp hφ.tendsto_atTop) hg
      (fun k x hx ↦ heq (φ k) x hx) (fun k x hx ↦ hpos (φ k) x hx)
  · rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe] at hG ⊢
    have heq : (fderiv ℝ v) ∘ ((↑) : Ω → CoordinateSpace n 4) = G ∘ (↑) := by
      funext x
      exact (hder x x.property).1
    rwa [heq]
  · rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe] at hH ⊢
    have heq : (fderiv ℝ (fderiv ℝ v)) ∘ ((↑) : Ω → CoordinateSpace n 4) = H ∘ (↑) := by
      funext x
      exact (hder x x.property).2
    rwa [heq]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1619

noncomputable section WrapFile1624
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedTraceFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedTraceFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedTraceSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedTraceSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedTraceThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedTraceThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedTraceFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedTraceFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivWithinAt_closure_of_continuous_trace
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    {f : E → F} {G : E → E →L[ℝ] F}
    (hf : ContinuousOn f (closure Ω)) (hG : ContinuousOn G (closure Ω))
    (hd : ∀ x ∈ Ω, HasFDerivAt f (G x) x)
    {x : E} (hx : x ∈ closure Ω) :
    HasFDerivWithinAt f (G x) (closure Ω) x := by
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hc hΩ
    (fun y hy => (hf y hy).mono subset_closure)
  have he : G =ᶠ[𝓝[Ω] x] fderiv ℝ f := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hd y hy).fderiv.symm
  exact ((hG x hx).mono subset_closure).congr' he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_succ_of_derivative_field (n : ℕ) {S : Set E}
    {f : E → F} {G : E → E →L[ℝ] F}
    (hG : ContDiffOn ℝ n G S)
    (hd : ∀ x ∈ S, HasFDerivWithinAt f (G x) S x) :
    ContDiffOn ℝ (n+1) f S := by
  apply (contDiffOn_succ_iff_hasFDerivWithinAt (n := (n : ℕ∞ω)) (by simp)).mpr
  intro x hx
  rw [insert_eq_of_mem hx]
  exact ⟨S, self_mem_nhdsWithin, by simp, G, hd, hG⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_three_closure_of_continuous_traces
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    {f : E → F} {G : E → E →L[ℝ] F}
    {H : E → E →L[ℝ] E →L[ℝ] F}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    (hf : ContinuousOn f (closure Ω)) (hG : ContinuousOn G (closure Ω))
    (hH : ContinuousOn H (closure Ω)) (hT : ContinuousOn T (closure Ω))
    (hd₀ : ∀ x ∈ Ω, HasFDerivAt f (G x) x)
    (hd₁ : ∀ x ∈ Ω, HasFDerivAt G (H x) x)
    (hd₂ : ∀ x ∈ Ω, HasFDerivAt H (T x) x) :
    ContDiffOn ℝ 3 f (closure Ω) := by
  have hH₁ : ContDiffOn ℝ 1 H (closure Ω) :=
    contDiffOn_succ_of_derivative_field 0 (contDiffOn_zero.mpr hT)
      (fun x hx => hasFDerivWithinAt_closure_of_continuous_trace hΩ hc hH hT hd₂ hx)
  have hG₂ : ContDiffOn ℝ 2 G (closure Ω) :=
    contDiffOn_succ_of_derivative_field 1 hH₁
      (fun x hx => hasFDerivWithinAt_closure_of_continuous_trace hΩ hc hG hH hd₁ hx)
  exact contDiffOn_succ_of_derivative_field 2 hG₂
    (fun x hx => hasFDerivWithinAt_closure_of_continuous_trace hΩ hc hf hG hd₀ hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_four_closure_of_continuous_traces
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    {f : E → F} {G : E → E →L[ℝ] F}
    {H : E → E →L[ℝ] E →L[ℝ] F}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    {Q : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    (hf : ContinuousOn f (closure Ω)) (hG : ContinuousOn G (closure Ω))
    (hH : ContinuousOn H (closure Ω)) (hT : ContinuousOn T (closure Ω))
    (hQ : ContinuousOn Q (closure Ω))
    (hd₀ : ∀ x ∈ Ω, HasFDerivAt f (G x) x)
    (hd₁ : ∀ x ∈ Ω, HasFDerivAt G (H x) x)
    (hd₂ : ∀ x ∈ Ω, HasFDerivAt H (T x) x)
    (hd₃ : ∀ x ∈ Ω, HasFDerivAt T (Q x) x) :
    ContDiffOn ℝ 4 f (closure Ω) := by
  have hG₃ : ContDiffOn ℝ 3 G (closure Ω) :=
    contDiffOn_three_closure_of_continuous_traces hΩ hc hG hH hT hQ hd₁ hd₂ hd₃
  exact contDiffOn_succ_of_derivative_field 3 hG₃
    (fun x hx => hasFDerivWithinAt_closure_of_continuous_trace hΩ hc hf hG hd₀ hx)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1624

noncomputable section WrapFile1625
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivWithinAt_of_chart_trace
    {Ω D S K : Set E} (hS : IsOpen S) (hc : Convex ℝ S)
    {G P : E → E} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hGD : MapsTo G (closure S) D) (hGΩ : MapsTo G S Ω)
    (hPK : MapsTo P K (closure S))
    {a : E} (hPa : P a ∈ closure S) (hK : K ∈ 𝓝[D] a)
    (hinv : (fun x => G (P x)) =ᶠ[𝓝 a] id)
    {f : E → F} {A : E → E →L[ℝ] F}
    (hf : ContinuousOn f D) (hA : ContinuousOn A D)
    (hd : ∀ x ∈ Ω, HasFDerivAt f (A x) x) :
    HasFDerivWithinAt f (A a) D a := by
  let B := fun z => (A (G z)).comp (fderiv ℝ G z)
  have hfG : ContinuousOn (fun z => f (G z)) (closure S) :=
    hf.comp hG.continuous.continuousOn hGD
  have hB : ContinuousOn B (closure S) :=
    (hA.comp hG.continuous.continuousOn hGD).clm_comp
      (hG.continuous_fderiv (by norm_num)).continuousOn
  have hdG : ∀ z ∈ S, HasFDerivAt (fun y => f (G y)) (B z) z := by
    intro z hz
    exact (hd (G z) (hGΩ hz)).comp z
      ((hG.differentiable (by norm_num) z).hasFDerivAt)
  have hclosed := hasFDerivWithinAt_closure_of_continuous_trace hS hc hfG hB hdG hPa
  have hcomposed := hclosed.comp a
    ((hP.differentiable (by norm_num) a).hasFDerivAt.hasFDerivWithinAt) hPK
  have hGP : G (P a) = a := hinv.eq_of_nhds
  have hlinear : (fderiv ℝ G (P a)).comp (fderiv ℝ P a) =
      ContinuousLinearMap.id ℝ E := by
    have hh := hinv.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (G ∘ P) a = fderiv ℝ id a at hh
    rw [((hG.differentiable (by norm_num) (P a)).hasFDerivAt.comp a
      ((hP.differentiable (by norm_num) a).hasFDerivAt)).fderiv, fderiv_id] at hh
    exact hh
  have hder : (B (P a)).comp (fderiv ℝ P a) = A a := by
    dsimp [B]
    rw [ContinuousLinearMap.comp_assoc, hlinear, ContinuousLinearMap.comp_id, hGP]
  rw [hder] at hcomposed
  have he : (fun x => f (G (P x))) =ᶠ[𝓝 a] f := hinv.fun_comp f
  exact (hcomposed.congr_of_eventuallyEq
    (he.symm.filter_mono nhdsWithin_le_nhds) he.symm.eq_of_nhds).mono_of_mem_nhdsWithin hK

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1625

noncomputable section WrapFile1603
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_holder_restriction {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K S : Set X} (hSK : S ⊆ K)
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap K F α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap S F α, ‖g‖ ≤ ‖f‖ ∧
      ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f ⟨x,hSK x.property⟩ := by
  let ι : S → K := fun x => ⟨x,hSK x.property⟩
  have hι : Continuous ι := by fun_prop
  let v := BoundedContinuousFunction.ofNormedAddCommGroup (fun x : S => OAI.Analysis.Normed.Function.Holder.HolderMap.value f (ι x))
    ((OAI.Analysis.Normed.Function.Holder.HolderMap.value f).continuous.comp hι) ‖f‖ (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (ι x))
  have hh (x y : S) : ‖v x-v y‖ ≤ ‖f‖*dist x y^α := by
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (ι x) (ι y)
  let g := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh
  refine ⟨g, ?_, fun _ => rfl⟩
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg _) g
    (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (ι x)) hh

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance restrictionFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance restrictionFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance restrictionSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance restrictionSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_actual_C2Holder_restriction {Γ K S : Set E} {hΓK : Γ ⊆ K}
    (hSK : S ⊆ K) {α : ℝ} (hα : 0 ≤ α) (u : E → F) (hu : ContDiff ℝ 2 u)
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΓK α)
    (hU₀ : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x)
    (hU₁ : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (hU₂ : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) :
    ∃ V : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) (empty_subset S) α, ‖V‖ ≤ ‖U‖ ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.C2Holder.value V x = u x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative V x = fderiv ℝ u x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative V x = fderiv ℝ (fderiv ℝ u) x) := by
  have h₀ x (hx : x ∈ S) : ‖u x‖ ≤ ‖U‖ := by
    rw [← hU₀ ⟨x,hSK hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le U)
  have h₁ x (hx : x ∈ S) : ‖fderiv ℝ u x‖ ≤ ‖U‖ := by
    rw [← hU₁ ⟨x,hSK hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le U)
  have h₂ x (hx : x ∈ S) : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ‖U‖ := by
    rw [← hU₂ ⟨x,hSK hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le U.val.2.2 _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hh x (hx : x ∈ S) y (hy : y ∈ S) :
      ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ ‖U‖*dist x y^α := by
    rw [← hU₂ ⟨x,hSK hx⟩, ← hU₂ ⟨y,hSK hy⟩]
    exact OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder U _ _
  let V := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff isOpen_empty (empty_subset S) hα u hu h₀ h₁ h₂ hh
  refine ⟨V, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  exact OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (norm_nonneg _) V
    (fun x => h₀ x x.property) (fun x => h₁ x x.property) (fun x => h₂ x x.property)
    (fun x y => hh x x.property y y.property)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1603

noncomputable section WrapFile1714
open Set Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_congr_germ {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (h : f =ᶠ[𝓝 x] g) : mooreLinearization A f x = mooreLinearization A g x := by
  simp only [mooreLinearization, quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots h]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_add_smul_at {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (c : ℝ) :
    mooreLinearization A (fun y ↦ f y + c • g y) x =
      mooreLinearization A f x + c * mooreLinearization A g x := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_extension_near_point hf
  obtain ⟨g', hg', hgeq⟩ := exists_contDiff_extension_near_point hg
  have heq : (fun y ↦ f' y + c • g' y) =ᶠ[𝓝 x] (fun y ↦ f y + c • g y) := by
    filter_upwards [hfeq, hgeq] with y hfy hgy
    rw [hfy, hgy]
  rw [← mooreLinearization_congr_germ A heq, mooreLinearization_add_smul A hf' hg',
    mooreLinearization_congr_germ A hfeq, mooreLinearization_congr_germ A hgeq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_nonpos_of_localMax_at {n : ℕ}
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hA : (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef) (hf : ContDiffAt ℝ 2 f x)
    (hmax : IsLocalMax f x) : mooreLinearization A f x ≤ 0 := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_extension_near_point hf
  have hm : IsLocalMax f' x := by
    filter_upwards [hmax, hfeq] with y hy hfy
    rw [hfy, hfeq.self_of_nhds]
    exact hy
  obtain ⟨C, hAC, hCA⟩ := OAI.OLinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef (A x) hA
  have hn := mooreLinearization_nonpos_of_localMax C hA hAC hCA
    (OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef (A x) hA).le hf' hm
  rwa [mooreLinearization_congr_germ A hfeq] at hn

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_smul_at {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    mooreLinearization A (fun y ↦ c • f y) x = c * mooreLinearization A f x := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_extension_near_point hf
  have heq : (fun y ↦ c • f' y) =ᶠ[𝓝 x] (fun y ↦ c • f y) := by
    filter_upwards [hfeq] with y hy
    rw [hy]
  rw [← mooreLinearization_congr_germ A heq, mooreLinearization_smul A hf',
    mooreLinearization_congr_germ A hfeq]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1714

noncomputable section WrapFile1715
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_strict_maximum_continuous_representatives {n : ℕ}
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (p : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0}) (hr : Continuous r)
    (hf : ContDiffOn ℝ 2 f {x | r x < 0})
    (hfc : ContinuousOn f {x | r x ≤ 0})
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hA : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 < mooreLinearization A f x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ (hfc.mono hKD)
  by_cases hyz : r y = 0
  · rw [← hfp x hx]
    exact (hmax (hrep x hx)).trans (hbd y hyz)
  · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
    have hlocal := localMax_of_compact_representatives p hr hrep hfp hyneg hmax
    have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
    have hnonpos := mooreLinearization_nonpos_of_localMax_at (hA y hyneg)
      (hf.contDiffAt (hΩ.mem_nhds hyneg)) hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyneg))

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_maximum_continuous_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {M : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiffOn ℝ 2 f {x | r x < 0})
    (hfc : ContinuousOn f {x | r x ≤ 0})
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 ≤ mooreLinearization A f x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x + ε * r x ≤ M := by
    apply moore_strict_maximum_continuous_representatives (A := A)
      (latticeRepresentative e lat)
      (isCompact_latticeSublevelCell e lat hC hr.continuous) inter_subset_right hr.continuous
      (hf.add (hr.contDiffOn.const_smul ε))
      (hfc.add (hr.continuous.continuousOn.const_smul ε))
      (fun z hz ↦ latticeRepresentative_mem_sublevelCell e lat hrper hbounded hz)
      (fun z _ ↦ (hfper.add (hrper.smul ε)).representative z) hA _ _ x hx
    · intro z hz
      rw [mooreLinearization_add_smul_at A (hf.contDiffAt (hΩ.mem_nhds hz)) hr.contDiffAt]
      exact add_pos_of_nonneg_of_pos (hL z hz) (mul_pos hε (hrL z hz))
    · intro z hz
      simpa only [hz, smul_zero, add_zero] using hbd z hz
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * r x) (𝓝[>] 0) (𝓝 (f x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_linearized_zero_continuous_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiffOn ℝ 2 f {x | r x < 0})
    (hfc : ContinuousOn f {x | r x ≤ 0})
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → mooreLinearization A f x = 0)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → f x = 0) : ∀ x, r x ≤ 0 → f x = 0 := by
  have hp := moore_maximum_continuous_lattice e lat hC hr hf hfc hrper hfper hbounded hA
    (fun x hx ↦ (hL x hx).ge) hrL (fun x hx ↦ (hbd x hx).le)
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hm := moore_maximum_continuous_lattice (M := 0) e lat hC hr (hf.const_smul (-1 : ℝ))
    (hfc.const_smul (-1 : ℝ)) hrper (hfper.smul (-1)) hbounded hA
    (by
      intro x hx
      rw [mooreLinearization_smul_at A (hf.contDiffAt (hΩ.mem_nhds hx)), hL x hx]
      simp)
    hrL (by intro x hx; simp only [hbd x hx, smul_zero, le_refl])
  intro x hx
  have h₁ := hp x hx
  have h₂ := hm x hx
  change -1 * f x ≤ 0 at h₂
  linarith

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1715

noncomputable section WrapFile1068
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_doubled_boundary_chart {r : E → ℝ} (hr : ContDiff ℝ ∞ r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧
      ∀ z ∈ closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z)-r x = -c*inner ℝ v z := by
  let g := fderiv ℝ r x
  obtain ⟨v,c₀,hv,hc₀,hnormal⟩ := exists_inward_unit_normal g hg
  obtain ⟨w,hw⟩ := LinearMap.range_eq_top.mp (OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top g hg) 1
  let P₀ := flatteningMap r x g w
  have hP₀ : ContDiff ℝ ∞ P₀ := contDiff_flatteningMap hr x g w
  have hP₀x : P₀ x = 0 := flatteningMap_base r x g w
  have hdP₀ : HasFDerivAt P₀ (ContinuousLinearMap.id ℝ E) x :=
    hasFDerivAt_flatteningMap (hr.differentiable (by simp) x).hasFDerivAt w
  obtain ⟨G₀,R,W,hG₀,hR,hW,hWb,hxW,hG₀0,hG₀W,hP₀W,hPG,hGP⟩ :=
    exists_smooth_inverse_chart P₀ hP₀ x hP₀x hdP₀
  have hGU : ∀ᶠ y in 𝓝 (0:E), G₀ y ∈ U :=
    hG₀.continuous.continuousAt.tendsto.eventually (hU.mem_nhds (by simpa only [hG₀0] using hxU))
  have hgood : ∀ᶠ y in 𝓝 (0:E), y ∈ ball 0 R ∧ G₀ y ∈ U :=
    Filter.Eventually.and (ball_mem_nhds (0:E) hR) hGU
  obtain ⟨ε,hε,hεgood⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ := ε/8
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let G : E → E := fun z => G₀ (ρ • z)
  let P : E → E := fun y => ρ⁻¹ • P₀ y
  have hscaled z (hz : ‖z‖ ≤ 4) : ρ • z ∈ ball (0:E) ε := by
    simp only [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    dsimp only [ρ]
    nlinarith
  have hin z (hz : ‖z‖ ≤ 4) : ρ • z ∈ ball (0:E) R := (hεgood (hscaled z hz)).1
  refine ⟨v,ρ*c₀,G,P,hv,mul_pos hρ hc₀,
    hG₀.comp (contDiff_const.smul contDiff_id),contDiff_const.smul hP₀,?_,?_⟩
  · simpa only [G,smul_zero] using hG₀0
  · intro z hz
    have hz2 : ‖z‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hz
    refine ⟨(hεgood (hscaled z (by linarith))).2,?_,?_⟩
    · filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0:E) 4 by
        simpa only [mem_ball,dist_zero_right] using (show ‖z‖ < 4 by linarith))] with y hy
      have hyn : ‖y‖ ≤ 4 := (show ‖y‖ < 4 by simpa only [mem_ball,dist_zero_right] using hy).le
      change ρ⁻¹ • P₀ (G₀ (ρ • y)) = y
      rw [hPG _ (hin y hyn),smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
    · have he := flatteningMap_level r x g w hw (G₀ (ρ • z))
      change g (P₀ (G₀ (ρ • z))) = r (G z)-r x at he
      rw [hPG _ (hin z (by linarith)),map_smul,hnormal] at he
      change ρ * (-c₀ * inner ℝ v z) = _ at he
      rw [← he]
      ring

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1068

noncomputable section WrapFile1089
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeShiftHom (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule.span ℤ (Set.range b) →+ E where
  toFun l := e.symm ((l : P),0)
  map_zero' := by simp
  map_add' l m := by
    change e.symm ((l : P) + (m : P),0) = _
    rw [← map_add]
    simp

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_latticeShiftHom_norm (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (R : ℝ) :
    {z | ‖latticeShiftHom e b z‖ ≤ R}.Finite := by
  let : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
  have hf := ZSpan.setFinite_inter b (Metric.isBounded_closedBall
    (x := (0 : P)) (r := ‖e.toContinuousLinearMap‖ * R))
  have hsub : (fun z : Submodule.span ℤ (Set.range b) ↦ (z : P)) ''
      {z | ‖latticeShiftHom e b z‖ ≤ R} ⊆
      Metric.closedBall (0 : P) (‖e.toContinuousLinearMap‖ * R) ∩ Submodule.span ℤ (Set.range b) := by
    rintro y ⟨z,hz,rfl⟩
    refine ⟨?_,z.property⟩
    simp only [Metric.mem_closedBall,dist_zero_right]
    have h0 : ‖(z : P)‖ ≤ ‖e (latticeShiftHom e b z)‖ := by
      simp [latticeShiftHom]
    exact h0.trans ((e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  exact (hf.subset hsub).of_finite_image Subtype.val_injective.injOn

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticePeriodic_contDiff_extension_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ K))
    (hrep : ∀x ∈ K, OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiff ℝ q g ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧ ∀x ∈ K, g x = u x := by
  have hshift (x : E) (z : Submodule.span ℤ (Set.range b)) :
      x + latticeShiftHom e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using
      (OAI.Analysis.PDE.Dirichlet.lattice_translate_eq e x (z : P)).symm
  have hcover : ∀x ∈ K, ∃z, x + latticeShiftHom e b z ∈ C := by
    intro x hx
    refine ⟨-ZSpan.floor b (e x).1,?_⟩
    rw [hshift]
    simpa only [OAI.Analysis.PDE.Dirichlet.latticeRepresentative,ZSpan.fract_apply,Submodule.coe_neg,sub_eq_add_neg]
      using hrep x hx
  obtain ⟨g,hg,hgp,hgK⟩ := exists_periodic_contDiff_extension_of_local
    (latticeShiftHom e b) (finite_latticeShiftHom_norm e b) hK hC
    (fun x hx z ↦ by rw [hshift]; exact Eq.mpr (hKper x z) hx)
    hcover q u (fun x _ z ↦ by rw [hshift]; exact huper x z) hl
  refine ⟨g,hg,?_,hgK⟩
  intro x z
  rw [← hshift]
  exact hgp x z

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1089

noncomputable section WrapFile1090
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticePeriodic_contDiff_sublevel_extension
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀x, r x ≤ 0 → (e x).2 ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u)
    (hl : ∀x, r x ≤ 0 → ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiff ℝ q g ∧ ∀y ∈ U, r y ≤ 0 → g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      ∀x, r x ≤ 0 → g x = u x := by
  apply exists_latticePeriodic_contDiff_extension_of_local e b
    (isClosed_le hr continuous_const) (OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hC hr)
    (hrper.comp (fun t ↦ t ≤ 0))
    (fun x hx ↦ OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrper hbounded hx) q u huper
  intro x hx
  obtain ⟨U,hU,hxU,g,hg,hgu⟩ := hl x hx
  exact ⟨U,hU,hxU,g,hg,fun y hy ↦ hgu y hy.2 hy.1⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticePeriodic_contDiff_sublevel_extension_on
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀x, r x ≤ 0 → (e x).2 ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u)
    (hl : ∀x, r x ≤ 0 → ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiffOn ℝ q g U ∧ ∀y ∈ U, r y ≤ 0 → g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      ∀x, r x ≤ 0 → g x = u x := by
  obtain ⟨g,hg,hgu⟩ := exists_contDiff_extension_of_local_on
    (isClosed_le hr continuous_const) q u (by
      intro x hx
      obtain ⟨U,hU,hxU,g,hg,hgu⟩ := hl x hx
      exact ⟨U,hU,hxU,g,hg,fun y hy ↦ hgu y hy.2 hy.1⟩)
  apply exists_latticePeriodic_contDiff_sublevel_extension e b hC hr hrper hbounded q u huper
  intro x hx
  exact ⟨univ,isOpen_univ,mem_univ x,g,hg,fun y _ hy ↦ hgu y hy⟩

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1090

noncomputable section WrapFile1728
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

variable {E F T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def vectorPeriodization (L : T →+ E) (f : E → F) (x : E) : F :=
  ∑' z, f (x + L z)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem locallyFinite_vector_translates (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {f : E → F} (hc : HasCompactSupport f) :
    LocallyFinite (fun z : T ↦ Function.support (fun x ↦ f (x + L z))) := by
  obtain ⟨R, hR, hb⟩ := hc.isBounded.exists_pos_norm_le
  intro x
  refine ⟨ball x 1, ball_mem_nhds x (by norm_num), ?_⟩
  apply (hL (R + (‖x‖ + 1))).subset
  rintro z ⟨y, hy, hyx⟩
  have hn := hb (y + L z) (subset_tsupport _ hy)
  have hd : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hyx
  have hny : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  have hz : ‖L z‖ ≤ ‖y + L z‖ + ‖y‖ := by simpa using norm_sub_le (y + L z) y
  change ‖L z‖ ≤ R + (‖x‖ + 1)
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_vectorPeriodization (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {f : E → F} {q : ℕ∞} (hf : ContDiff ℝ q f) (hc : HasCompactSupport f) :
    ContDiff ℝ q (vectorPeriodization L f) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨U, hU, hfin⟩ := locallyFinite_vector_translates L hL hc x
  have heq : vectorPeriodization L f =ᶠ[𝓝 x]
      (fun y ↦ ∑ z ∈ hfin.toFinset, f (y + L z)) := by
    filter_upwards [hU] with y hy
    apply tsum_eq_sum
    intro z hz
    by_contra hne
    exact hz (hfin.mem_toFinset.mpr ⟨y, hne, hy⟩)
  have hs : ContDiff ℝ q (fun y ↦ ∑ z ∈ hfin.toFinset, f (y + L z)) :=
    ContDiff.sum (fun z _ ↦ hf.comp (contDiff_id.add contDiff_const))
  exact hs.contDiffAt.congr_of_eventuallyEq heq

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorPeriodization_add (L : T →+ E) (f : E → F) (k : T) (x : E) :
    vectorPeriodization L f (x + L k) = vectorPeriodization L f x := by
  classical
  simpa only [vectorPeriodization, Equiv.coe_addRight, map_add, add_assoc, add_comm, add_left_comm] using (Equiv.addRight k).tsum_eq (fun z ↦ f (x + L z))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorPeriodization_eq_self (L : T →+ E) (f : E → F) (x : E)
    (hoff : ∀ z : T, z ≠ 0 → f (x + L z) = 0) :
    vectorPeriodization L f x = f x := by
  classical
  unfold vectorPeriodization
  rw [tsum_eq_single 0 (fun z hz ↦ hoff z hz)]
  simp

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousLinearMap_vectorPeriodization_eq_zero (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {f : E → F} (hc : HasCompactSupport f) (A : F →L[ℝ] ℝ) (x : E)
    (hz : ∀ z : T, A (f (x + L z)) = 0) : A (vectorPeriodization L f x) = 0 := by
  classical
  have hs := (locallyFinite_vector_translates L hL hc).point_finite x
  have heq : vectorPeriodization L f x = ∑ z ∈ hs.toFinset, f (x + L z) := by
    apply tsum_eq_sum
    intro z hz
    by_contra hn
    exact hz (hs.mem_toFinset.mpr hn)
  rw [heq, map_sum]
  simp only [hz, Finset.sum_const_zero]

omit [NormedSpace ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_positive_period_gap (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : T, z ≠ 0 → d ≤ ‖L z‖ := by
  classical
  have hfinite (s : Finset T) : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ s, z ≠ 0 → d ≤ ‖L z‖ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨d, hd, hs⟩ := ih
      by_cases haz : a = 0
      · refine ⟨d, hd, ?_⟩
        intro z hz hn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (hn haz).elim
        · exact hs z hz hn
      · have hna : 0 < ‖L a‖ := norm_pos_iff.mpr (by
          intro h
          exact haz (hLi (h.trans (map_zero L).symm)))
        refine ⟨min d ‖L a‖, lt_min hd hna, ?_⟩
        intro z hz hn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hs z hz hn)
  obtain ⟨d, hd, hs⟩ := hfinite (hL 1).toFinset
  refine ⟨min d 1, lt_min hd zero_lt_one, ?_⟩
  intro z hz
  by_cases hn : ‖L z‖ ≤ 1
  · exact (min_le_left _ _).trans (hs z ((hL 1).mem_toFinset.mpr hn) hz)
  · exact (min_le_right _ _).trans (le_of_not_ge hn)

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1728

noncomputable section WrapFile1813
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

variable {E F T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_kernel_extension
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (S : Set E) (hS : ∀ x ∈ S, ∀ z : T, x + L z ∈ S)
    (A : E → F →L[ℝ] ℝ) (hAp : ∀ x z, A (x + L z) = A x)
    {U : Set E} (hU : IsOpen U) {a : E} (ha : a ∈ U)
    (f : E → F) (hf : ContDiff ℝ ∞ f)
    (hAf : ∀ x ∈ U ∩ S, A x (f x) = 0) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      (∀ x z, g (x + L z) = g x) ∧ (∀ x ∈ S, A x (g x) = 0) ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ O ⊆ U ∧ EqOn g f O := by
  obtain ⟨d, hd, hgap⟩ := exists_positive_period_gap L hLi hL
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU a ha
  let R : ℝ := min (ε/2) (d/4)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hRε : R < ε := (min_le_left _ _).trans_lt (by linarith)
  have hRd : R ≤ d/4 := min_le_right _ _
  let b : ContDiffBump a := ⟨R/2, R, by positivity, by linarith⟩
  let φ : E → F := fun x ↦ b x • f x
  have hφ : ContDiff ℝ ∞ φ := b.contDiff.smul hf
  have hφzero (x : E) (hx : R ≤ dist x a) : φ x = 0 := by
    simp only [φ, b.zero_of_le_dist hx, zero_smul]
  have hφc : HasCompactSupport φ := by
    apply HasCompactSupport.intro (isCompact_closedBall a R)
    intro x hx
    exact hφzero x (le_of_not_ge hx)
  have hφA (x : E) (hx : x ∈ S) : A x (φ x) = 0 := by
    by_cases hdist : dist x a < R
    · have hxU : x ∈ U := hεU (hdist.trans hRε)
      simp only [φ, map_smul, hAf x ⟨hxU, hx⟩, smul_zero]
    · rw [hφzero x (le_of_not_gt hdist), map_zero]
  refine ⟨vectorPeriodization L φ, contDiff_vectorPeriodization L hL hφ hφc,
    fun x z ↦ vectorPeriodization_add L φ z x, ?_, ball a (R/2), isOpen_ball,
    mem_ball_self (by positivity), ?_, ?_⟩
  · intro x hx
    apply continuousLinearMap_vectorPeriodization_eq_zero L hL hφc (A x) x
    intro z
    rw [← hAp x z]
    exact hφA (x + L z) (hS x hx z)
  · intro x hx
    apply hεU
    change dist x a < ε
    have hxR : dist x a < R/2 := hx
    linarith
  · intro x hx
    have hself : φ x = f x := by
      change b x • f x = f x
      rw [b.one_of_mem_closedBall (show dist x a ≤ R/2 from le_of_lt hx), one_smul]
    rw [← hself]
    apply vectorPeriodization_eq_self
    intro z hz
    apply hφzero
    have htriangle : ‖L z‖ ≤ dist (x + L z) a + dist x a := by
      have ht := dist_triangle (x + L z) a x
      simpa only [dist_eq_norm, add_sub_cancel_left, norm_sub_rev] using ht
    have hzlower := hgap z hz
    have hxR : dist x a < R/2 := hx
    linarith

variable {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticePeriodic_tangent_extension
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r : E → ℝ) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r)
    {U : Set E} (hU : IsOpen U) {a : E} (ha : a ∈ U)
    (f : E → E) (hf : ContDiff ℝ ∞ f)
    (htan : ∀ x ∈ U, r x = 0 → fderiv ℝ r x (f x) = 0) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat g ∧
      (∀ x, r x = 0 → fderiv ℝ r x (g x) = 0) ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ O ⊆ U ∧ EqOn g f O := by
  let L := latticeShiftHom e lat
  have hshift (x : E) (z : Submodule.span ℤ (Set.range lat)) :
      x + L z = e.symm ((e x).1 + (z : P), (e x).2) := by
    change x + e.symm ((z : P), 0) = _
    simpa only [add_comm] using (OAI.Analysis.PDE.Dirichlet.lattice_translate_eq e x (z : P)).symm
  have hLi : Function.Injective L := by
    intro z w h
    apply Subtype.ext
    have he := congrArg (fun x : E ↦ (e x).1) h
    simpa only [L, latticeShiftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      ContinuousLinearEquiv.apply_symm_apply] using he
  obtain ⟨g, hg, hgp, hgt, hlocal⟩ := exists_periodic_kernel_extension L hLi
    (finite_latticeShiftHom_norm e lat) {x | r x = 0}
    (by
      intro x hx z
      change r (x + L z) = 0
      rw [hshift, hrp x z]
      exact hx)
    (fderiv ℝ r) (by intro x z; rw [hshift]; exact hrp.fderiv x z)
    hU ha f hf (fun x hx ↦ htan x hx.1 hx.2)
  refine ⟨g, hg, ?_, hgt, hlocal⟩
  intro x z
  rw [← hshift]
  exact hgp x z

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1813

noncomputable section WrapFile1814
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Dirichlet

variable {E I P V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_interior_periodic_constant_fields
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {r : E → ℝ}
    (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) {a : E} (ha : r a < 0)
    (v : I → E) :
    ∃ ρ > 0, ∃ T : I → E → E,
      closedBall a ρ ⊆ {x | r x < 0} ∧
      (∀ i, ContDiff ℝ ∞ (T i)) ∧ (∀ i, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (T i)) ∧
      (∀ i x, r x = 0 → fderiv ℝ r x (T i x) = 0) ∧
      (∀ i x, x ∈ closedBall a ρ → T i =ᶠ[𝓝 x] fun _ => v i) := by
  classical
  have hU : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  have hex (i : I) := exists_latticePeriodic_tangent_extension e lat r hrp hU ha
    (fun _ => v i) contDiff_const (by
      intro x hx hz
      have hneg : r x < 0 := hx
      exact (ne_of_lt hneg hz).elim)
  choose T hT hTp hTtan O hO haO hOU hTO using hex
  let W := {x | r x < 0} ∩ ⋂ i, O i
  have hW : IsOpen W := hU.inter (isOpen_iInter_of_finite hO)
  have haW : a ∈ W := ⟨ha,mem_iInter.mpr haO⟩
  obtain ⟨δ,hδ,hδW⟩ := Metric.isOpen_iff.mp hW a haW
  have hball : closedBall a (δ/2) ⊆ W := by
    intro x hx
    exact hδW (lt_of_le_of_lt hx (half_lt_self hδ))
  refine ⟨δ/2,half_pos hδ,T,fun x hx => (hball hx).1,hT,hTp,hTtan,?_⟩
  intro i x hx
  have hxi : x ∈ O i := mem_iInter.mp (hball hx).2 i
  filter_upwards [(hO i).mem_nhds hxi] with y hy
  exact hTO i hy

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1814

noncomputable section WrapFile1955
open Set Filter Module
open scoped Topology ContDiff Manifold
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Variational

section Periodic
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_discretePeriodization_infty (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (OAI.Analysis.PDE.Variational.discretePeriodization L φ) := by
  rw [contDiff_infty]
  intro q
  exact contDiff_discretePeriodization_order L hL (hφ.of_le (by simp)) hc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_periodic_extension_of_weight
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : ∀ x ∈ K, ∀ z, x + L z ∈ K)
    (u g ρ : E → ℝ) (hu : ∀ x ∈ K, ∀ z, u (x + L z) = u x)
    (hg : ContDiff ℝ ∞ g) (hgu : ∀ x ∈ K, g x = u x)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∀ x ∈ K, ∃ z, ρ (x + L z) = 1) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x z, f (x + L z) = f x) ∧ ∀ x ∈ K, f x = u x := by
  let D := OAI.Analysis.PDE.Variational.discretePeriodization L ρ
  let B := OAI.Analysis.PDE.Variational.discretePeriodization L (fun x ↦ ρ x * g x)
  have hDc : ContDiff ℝ ∞ D := contDiff_discretePeriodization_infty L hL hρ hρc
  have hBc : ContDiff ℝ ∞ B :=
    contDiff_discretePeriodization_infty L hL (hρ.mul hg) hρc.mul_right
  refine ⟨fun x ↦ smoothReciprocal (D x) * B x,
    (contDiff_smoothReciprocal.comp hDc).mul hBc, ?_, ?_⟩
  · intro x z
    simp only [D,B,OAI.Analysis.PDE.Variational.discretePeriodization_add]
  · intro x hx
    have hD1 : 1 ≤ D x := by
      obtain ⟨z,hz⟩ := hρ1 x hx
      rw [← hz]
      exact (summable_discrete_translates L hL hρc x).le_tsum z (fun j _ ↦ hρ0 _)
    have hB : B x = D x * u x := by
      calc
        B x = ∑' z, ρ (x + L z) * u x := by
          apply tsum_congr
          intro z
          change ρ (x + L z) * g (x + L z) = _
          rw [hgu _ (hK x hx z),hu x hx z]
        _ = D x * u x := by rw [tsum_mul_right]; rfl
    change smoothReciprocal (D x) * B x = u x
    rw [hB,← mul_assoc,smoothReciprocal_mul hD1,one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_periodic_extension_of_local_on [FiniteDimensional ℝ E]
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : ∀ x ∈ K, ∀ z, x + L z ∈ K)
    (hcover : ∀ x ∈ K, ∃ z, x + L z ∈ C)
    (u : E → ℝ) (huper : ∀ x ∈ K, ∀ z, u (x + L z) = u x)
    (hl : ∀ x ∈ K, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ K ∩ U, g y = u y) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x z, g (x + L z) = g x) ∧ ∀ x ∈ K, g x = u x := by
  obtain ⟨g,hg,hgu⟩ := exists_smooth_extension_of_local_on hK u hl
  obtain ⟨ρ,hρ,hρc,hρ0,hρ1⟩ := exists_smooth_compact_one_on_compact hC
  apply exists_smooth_periodic_extension_of_weight L hL hKper u g ρ huper hg hgu
    hρ hρc hρ0
  intro x hx
  obtain ⟨z,hz⟩ := hcover x hx
  exact ⟨z,hρ1 _ hz⟩
end Periodic

section Lattice
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticePeriodic_smooth_extension_of_local_on
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ K))
    (hrep : ∀ x ∈ K, OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x ∈ C)
    (u : E → ℝ) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u)
    (hl : ∀ x ∈ K, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ K ∩ U, g y = u y) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧ ∀ x ∈ K, g x = u x := by
  have hshift (x : E) (z : Submodule.span ℤ (Set.range b)) :
      x + latticeShiftHom e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using (OAI.Analysis.PDE.Dirichlet.lattice_translate_eq e x (z : P)).symm
  have hcover : ∀ x ∈ K, ∃ z, x + latticeShiftHom e b z ∈ C := by
    intro x hx
    refine ⟨-ZSpan.floor b (e x).1,?_⟩
    rw [hshift]
    simpa only [OAI.Analysis.PDE.Dirichlet.latticeRepresentative,ZSpan.fract_apply,Submodule.coe_neg,sub_eq_add_neg]
      using hrep x hx
  obtain ⟨g,hg,hgp,hgK⟩ := exists_smooth_periodic_extension_of_local_on
    (latticeShiftHom e b) (finite_latticeShiftHom_norm e b) hK hC
    (fun x hx z ↦ by rw [hshift]; exact Eq.mpr (hKper x z) hx)
    hcover u (fun x _ z ↦ by rw [hshift]; exact huper x z) hl
  refine ⟨g,hg,?_,hgK⟩
  intro x z
  rw [← hshift]
  exact hgp x z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticePeriodic_smooth_sublevel_extension_on
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (u : E → ℝ) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u)
    (hl : ∀ x, r x ≤ 0 → ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, r y ≤ 0 → g y = u y) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      ∀ x, r x ≤ 0 → g x = u x := by
  apply exists_latticePeriodic_smooth_extension_of_local_on e b
    (isClosed_le hr (continuous_const : Continuous fun _ => (0 : ℝ)))
    (OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hC hr)
    (fun x z ↦ by simp only [Set.mem_ofPred_eq, hrper x z])
    (fun x (hx : x ∈ {y | r y ≤ 0}) ↦ OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrper hbounded hx) u huper
  intro x hx
  obtain ⟨U,hU,hxU,g,hg,hgu⟩ := hl x hx
  exact ⟨U,hU,hxU,g,hg,fun y hy ↦ hgu y hy.2 hy.1⟩
end Lattice
end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1955

noncomputable section WrapFile1967
noncomputable section
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold
namespace OAI.Analysis.Calculus.SmoothExtension

variable {Z E T : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup T]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_smooth_on_parameter_region
    (L : T →+ E) (θ : E → Z) (hθ : ContDiff ℝ ∞ θ)
    (hθper : ∀ x t, θ (x + L t) = θ x)
    {Ω : Set Z} (hΩ : IsOpen Ω) (K : Set E) (u : E → ℝ)
    (hl : ∀ z ∈ Ω, ∃ V : Set Z, IsOpen V ∧ z ∈ V ∧
      ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x t, g (x + L t) = g x) ∧
        ∀ x ∈ K, θ x ∈ Ω ∩ V → g x = u x) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g (θ ⁻¹' Ω) ∧
      (∀ x t, g (x + L t) = g x) ∧ ∀ x ∈ K, θ x ∈ Ω → g x = u x := by
  classical
  let A : Opens Z := ⟨Ω, hΩ⟩
  let B : Opens E := ⟨θ ⁻¹' Ω, hΩ.preimage hθ.continuous⟩
  let : LocallyCompactSpace A := ChartedSpace.locallyCompactSpace Z A
  choose V hV hzV v hv hvper heq using (fun z : A ↦ hl z z.property)
  let W : A → Set A := fun z ↦ Subtype.val ⁻¹' V z
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,Z)) isClosed_univ W
    (fun z ↦ (hV z).preimage continuous_subtype_val)
    (fun z _ ↦ mem_iUnion.mpr ⟨z, hzV z⟩)
  let π : B → A := fun x ↦ ⟨θ x, x.property⟩
  have hπ : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,Z)) ∞ π := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact hθ.contMDiff.comp contMDiff_subtype_val
  let f : B → ℝ := fun x ↦ ∑ᶠ z : A, ρ z (π x) • v z x
  have hf : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ f := by
    apply contMDiff_finsum
    · intro z
      exact ((ρ z).contMDiff.comp hπ).smul ((hv z).contMDiff.comp contMDiff_subtype_val)
    · exact (ρ.locallyFinite.preimage_continuous hπ.continuous).subset
        (fun z x hx ↦ by
          change ρ z (π x) ≠ 0
          exact fun h ↦ hx (by simp [h]))
  let g : E → ℝ := fun x ↦ if hx : θ x ∈ Ω then f ⟨x,hx⟩ else 0
  have hgB (x : B) : g x = f x := by
    have hx : θ (x : E) ∈ Ω := x.property
    simp only [g, dite_eq_left hx]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ (fun y : B ↦ g y) ⟨x,hx⟩ := by
      have he : (fun y : B ↦ g y) = f := funext hgB
      rw [he]
      exact hf.contMDiffAt
    exact (contMDiffAt_subtype_iff.mp hx').contDiffAt.contDiffWithinAt
  · intro x t
    by_cases hx : θ x ∈ Ω
    · have hxt : θ (x + L t) ∈ Ω := by rw [hθper]; exact hx
      simp only [g, dite_eq_left hx, dite_eq_left hxt, f]
      apply finsum_congr
      intro z
      have hp : π ⟨x + L t,hxt⟩ = π ⟨x,hx⟩ := Subtype.ext (hθper x t)
      rw [hp, hvper]
    · have hxt : θ (x + L t) ∉ Ω := by rw [hθper]; exact hx
      simp only [g, dite_eq_right hx, dite_eq_right hxt]
  · intro x hxK hxΩ
    rw [show g x = f ⟨x,hxΩ⟩ from hgB ⟨x,hxΩ⟩]
    change (∑ᶠ z : A, ρ z (π ⟨x,hxΩ⟩) • v z x) = u x
    calc
      _ = ∑ᶠ z : A, ρ z (π ⟨x,hxΩ⟩) • u x := by
        apply finsum_congr
        intro z
        by_cases hz : ρ z (π ⟨x,hxΩ⟩) = 0
        · simp only [hz, zero_smul]
        · rw [heq z x hxK ⟨hxΩ, hρ z (subset_tsupport _ hz)⟩]
      _ = (∑ z ∈ ρ.finsupport (π ⟨x,hxΩ⟩), ρ z (π ⟨x,hxΩ⟩)) • u x := by
        rw [← ρ.sum_finsupport_smul_eq_finsum _ (fun _ _ ↦ u x), Finset.sum_smul]
      _ = u x := by rw [ρ.sum_finsupport _ (mem_univ _), one_smul]

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1967

noncomputable section WrapFile1968
noncomputable section
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold
namespace OAI.Analysis.Calculus.SmoothExtension

variable {Z E T : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup T]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_smooth_on_of_compact_bands
    (L : T →+ E) (θ : E → Z) (hθ : ContDiff ℝ ∞ θ)
    (hθper : ∀ x t, θ (x + L t) = θ x)
    {Ω : Set Z} (hΩ : IsOpen Ω) (K : Set E) (u : E → ℝ)
    (hc : ∀ C : Set Z, IsCompact C → C ⊆ Ω →
      ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x t, g (x + L t) = g x) ∧
        ∀ x ∈ K, θ x ∈ C → g x = u x) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g (θ ⁻¹' Ω) ∧
      (∀ x t, g (x + L t) = g x) ∧ ∀ x ∈ K, θ x ∈ Ω → g x = u x := by
  apply exists_periodic_smooth_on_parameter_region L θ hθ hθper hΩ K u
  intro z hz
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hz)
  have hsub : Metric.closedBall z (r / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrs
  obtain ⟨g, hg, hgp, hge⟩ := hc (Metric.closedBall z (r / 2))
    (isCompact_closedBall _ _) hsub
  exact ⟨Metric.ball z (r / 2), Metric.isOpen_ball,
    Metric.mem_ball_self (by linarith), g, hg, hgp,
    fun x hx ht ↦ hge x hx (Metric.ball_subset_closedBall ht.2)⟩

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1968

noncomputable section WrapFile1969
noncomputable section
open Set Filter Function TopologicalSpace Module
open scoped Topology ContDiff Manifold
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Dirichlet

variable {Z E P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_spatially_periodic_smooth_on_of_compact_bands
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {Ω : Set Z} (hΩ : IsOpen Ω) (K : Set (Z × E)) (u : Z × E → ℝ)
    (hc : ∀ C : Set Z, IsCompact C → C ⊆ Ω →
      ∃ g : Z × E → ℝ, ContDiff ℝ ∞ g ∧
        (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ g (z,x))) ∧
        ∀ p ∈ K, p.1 ∈ C → g p = u p) :
    ∃ g : Z × E → ℝ, ContDiffOn ℝ ∞ g (Ω ×ˢ univ) ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ g (z,x))) ∧
      ∀ p ∈ K, p.1 ∈ Ω → g p = u p := by
  let L : Submodule.span ℤ (Set.range b) →+ Z × E :=
    (0 : Submodule.span ℤ (Set.range b) →+ Z).prod (latticeShiftHom e b)
  have hshift (p : Z × E) (l : Submodule.span ℤ (Set.range b)) :
      p + L l = (p.1, e.symm ((e p.2).1 + (l : P), (e p.2).2)) := by
    apply Prod.ext
    · simp [L]
    · change p.2 + e.symm ((l : P), 0) = _
      simpa only [add_comm] using (OAI.Analysis.PDE.Dirichlet.lattice_translate_eq e p.2 (l : P)).symm
  obtain ⟨g,hg,hgp,hge⟩ := exists_periodic_smooth_on_of_compact_bands
    L Prod.fst contDiff_fst (fun p l ↦ by simp [L]) hΩ K u (by
      intro C hC hCΩ
      obtain ⟨g,hg,hgp,hge⟩ := hc C hC hCΩ
      refine ⟨g,hg,?_,hge⟩
      intro p l
      rw [hshift]
      exact hgp p.1 p.2 l)
  refine ⟨g,?_,?_,hge⟩
  · have hs : (Prod.fst : Z × E → Z) ⁻¹' Ω = Ω ×ˢ univ := by
      ext p
      simp only [mem_preimage, mem_prod, mem_univ, and_true]
    rwa [hs] at hg
  · intro z x l
    simpa only [hshift] using hgp (z,x) l

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1969

noncomputable section WrapFile1610
open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lattice_holder_norm_absorption_of_pointwise
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 < α) {I : Type*}
    (g : I → E → F) (hg : ∀ i, LatticePeriodic e b (g i))
    (v : I → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hv : ∀ i x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (v i) x = g i x)
    (N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ x : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
      ∃ ρ > 0, ∀ ε > 0, ∃ D > 0, ∀ i
      (y : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0})),
      dist y x ≤ ρ → ‖g i y‖ ≤ ε * ‖v i‖ + D * N i ∧
      ∀ z : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
        dist z x ≤ ρ → ‖g i y-g i z‖ ≤
          (ε * ‖v i‖ + D * N i) * dist y z ^ α) :
    ∃ C > 0, ∀ i, ‖v i‖ ≤ C * N i := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hjet : ∀ x : S, ∃ ρ > 0, ∀ ε > 0, ∃ D > 0, ∀ i,
      OAI.Analysis.PDE.Schauder.JetBoundOnBall
        (fun y : S => g i y) (fun y : S => g i y) (fun y : S => g i y)
        α x ρ (ε * ‖v i‖ + D * N i) := by
    intro x
    obtain ⟨ρ, hρ, h⟩ := hlocal x
    refine ⟨ρ, hρ, ?_⟩
    intro ε hε
    obtain ⟨D, hD, hb⟩ := h ε hε
    refine ⟨D, hD, ?_⟩
    intro i y hy
    obtain ⟨hn, hh⟩ := hb i y hy
    exact ⟨hn, hn, hn, hh⟩
  obtain ⟨ρ, hρ, huniform⟩ := OAI.Analysis.PDE.Schauder.compact_pointwise_jet_constants
    (fun i (x : S) => g i x) (fun i (x : S) => g i x) (fun i (x : S) => g i x)
    α (fun i => ‖v i‖) N hN hjet
  apply lattice_holder_norm_absorption e b hK hr hrp hbounded ρ hρ hα g hg v hv N hN
  intro ε hε
  obtain ⟨D, hD, hb⟩ := huniform ε hε
  exact ⟨D, hD, fun i x y hy => (hb i x y hy).2.2⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1610

noncomputable section WrapFile1532
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Elliptic

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def positiveCoordinateHalfPatch (k : Fin m) : Set (EuclideanSpace ℝ (Fin m)) :=
  ball 0 (1/2) ∩ {x | 0 < x k}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_positiveCoordinateHalfPatch (k : Fin m) :
    IsOpen (positiveCoordinateHalfPatch k) :=
  isOpen_ball.inter (isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) (by fun_prop))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convex_positiveCoordinateHalfPatch (k : Fin m) :
    Convex ℝ (positiveCoordinateHalfPatch k) := by
  apply (convex_ball (0 : (EuclideanSpace ℝ (Fin m))) (1/2)).inter
  intro x hx y hy a b ha hb hab
  change 0 < a*x k+b*y k
  have hp : 0 < a ∨ 0 < b := by
    rcases eq_or_lt_of_le ha with h | h
    · right
      linarith
    · exact Or.inl h
  rcases hp with hp | hp
  · exact add_pos_of_pos_of_nonneg (mul_pos hp hx) (mul_nonneg hb hy.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hp hy)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem closure_positiveCoordinateHalfPatch (k : Fin m) :
    closure (positiveCoordinateHalfPatch k) = closedCoordinateHalfPatch k 0 (1/2) := by
  apply Subset.antisymm
  · apply closure_minimal
    · intro x hx
      exact ⟨ball_subset_closedBall hx.1, (show 0 < x k from hx.2).le⟩
    · exact (isCompact_closedCoordinateHalfPatch k 0 (1/2)).isClosed
  · intro x hx
    have hxnorm : ‖x‖ ≤ (1/2 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hx.1
    have hxk : 0 ≤ x k := hx.2
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let t : ℝ := min (ε/2) (1/2)
    have ht : 0 < t := lt_min (by positivity) (by norm_num)
    have ht1 : t ≤ (1/2 : ℝ) := min_le_right _ _
    have hte : t ≤ ε/2 := min_le_left _ _
    have ht0 : 0 ≤ 1-t := by linarith
    let q : (EuclideanSpace ℝ (Fin m)) := (1/4 : ℝ) • EuclideanSpace.single k (1 : ℝ)
    have hq : ‖q‖ = (1/4 : ℝ) := by simp [q, norm_smul]
    have hqk : q k = (1/4 : ℝ) := by simp [q]
    let y : (EuclideanSpace ℝ (Fin m)) := (1-t) • x+t • q
    have hynorm : ‖y‖ < (1/2 : ℝ) := by
      calc
        ‖y‖ ≤ ‖(1-t) • x‖+‖t • q‖ := norm_add_le _ _
        _ = (1-t)*‖x‖+t*(1/4) := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_pos ht, hq]
        _ ≤ (1-t)*(1/2)+t*(1/4) := by gcongr
        _ < 1/2 := by linarith
    have hyk : 0 < y k := by
      change 0 < (1-t)*x k+t*q k
      rw [hqk]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht0 hxk) (mul_pos ht (by norm_num))
    have hdiff : y-x = t • (q-x) := by dsimp only [y]; module
    have hdist : dist x y < ε := by
      rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      calc
        t*‖q-x‖ ≤ t*(‖q‖+‖x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le
        _ ≤ t*((1/4)+(1/2)) := by rw [hq]; gcongr
        _ < ε := by linarith
    exact ⟨y, ⟨by simpa only [mem_ball, dist_zero_right] using hynorm, hyk⟩, hdist⟩

section Isometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def positiveIsometryHalfPatch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) : Set E :=
  e.symm ⁻¹' positiveCoordinateHalfPatch k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_positiveIsometryHalfPatch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    IsOpen (positiveIsometryHalfPatch e k) :=
  (isOpen_positiveCoordinateHalfPatch k).preimage e.symm.continuous

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convex_positiveIsometryHalfPatch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    Convex ℝ (positiveIsometryHalfPatch e k) := by
  intro x hx y hy a b ha hb hab
  change e.symm (a • x+b • y) ∈ positiveCoordinateHalfPatch k
  rw [map_add, map_smul, map_smul]
  exact convex_positiveCoordinateHalfPatch k hx hy ha hb hab

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem closure_positiveIsometryHalfPatch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    closure (positiveIsometryHalfPatch e k) = e.symm ⁻¹' closedCoordinateHalfPatch k 0 (1/2) := by
  have h := e.symm.toHomeomorph.preimage_closure (positiveCoordinateHalfPatch k)
  change e.symm ⁻¹' closure (positiveCoordinateHalfPatch k) =
    closure (e.symm ⁻¹' positiveCoordinateHalfPatch k) at h
  rw [positiveIsometryHalfPatch, ← h, closure_positiveCoordinateHalfPatch]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_closure_positiveIsometryHalfPatch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    IsCompact (closure (positiveIsometryHalfPatch e k)) := by
  rw [closure_positiveIsometryHalfPatch]
  have heq : e.symm ⁻¹' closedCoordinateHalfPatch k 0 (1/2) =
      e '' closedCoordinateHalfPatch k 0 (1/2) := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, e.symm_apply_apply] using hy
  rw [heq]
  exact (isCompact_closedCoordinateHalfPatch k 0 (1/2)).image e.continuous

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem diameter_positiveIsometryHalfPatch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    ∀ x ∈ closure (positiveIsometryHalfPatch e k),
      ∀ y ∈ closure (positiveIsometryHalfPatch e k), ‖x-y‖ ≤ 1 := by
  intro x hx y hy
  rw [closure_positiveIsometryHalfPatch] at hx hy
  have hxnorm : ‖x‖ ≤ (1/2 : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hx.1
  have hynorm : ‖y‖ ≤ (1/2 : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hy.1
  exact (norm_sub_le x y).trans (by linarith)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfPatch_subset_isometry_closure (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) :
    closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure (positiveIsometryHalfPatch e k) := by
  intro x hx
  rw [mem_preimage, closure_positiveIsometryHalfPatch, mem_preimage, e.symm_apply_apply]
  exact hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem positive_halfBall_mem_isometry_patch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m)
    {x : (EuclideanSpace ℝ (Fin m))} (hx : x ∈ ball 0 (1/8)) (hxk : 0 < x k) :
    e x ∈ positiveIsometryHalfPatch e k := by
  change e.symm (e x) ∈ positiveCoordinateHalfPatch k
  rw [e.symm_apply_apply]
  exact ⟨ball_subset_ball (by norm_num) hx, hxk⟩

end Isometry
end OAI.Analysis.PDE.Elliptic
end
end WrapFile1532

noncomputable section WrapFile1092
open Set Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticePeriodic.comp_domain_equiv {W : Type*}
    {e : F ≃L[ℝ] P × V} {b : Basis ι ℝ P} {f : F → W}
    (hf : LatticePeriodic e b f) (L : E ≃L[ℝ] F) :
    LatticePeriodic (L.trans e) b (f ∘ L) := by
  intro x l
  simpa [Function.comp_def] using hf (L x) l

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regular_level_comp_equiv (L : E ≃L[ℝ] F) {r : F → ℝ}
    (hr : Differentiable ℝ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    ∀ x, (r ∘ L) x = 0 → fderiv ℝ (r ∘ L) x ≠ 0 := by
  intro x hx hz
  apply hreg (L x) hx
  have hcomp : fderiv ℝ (r ∘ L) x = (fderiv ℝ r (L x)).comp L.toContinuousLinearMap := by
    rw [fderiv_comp x (hr (L x)) L.differentiableAt, L.fderiv]
  rw [hcomp] at hz
  ext v
  have hv := congrArg (fun A : E →L[ℝ] ℝ => A (L.symm v)) hz
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    L.apply_symm_apply, zero_apply] using hv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sublevel_transverse_bound_comp_equiv
    (L : E ≃L[ℝ] F) (e : F ≃L[ℝ] P × V)
    {K : Set V} {r : F → ℝ}
    (hbound : ∀ x, r x ≤ 0 → (e x).2 ∈ K) :
    ∀ x, (r ∘ L) x ≤ 0 → ((L.trans e) x).2 ∈ K := by
  intro x hx
  exact hbound (L x) hx

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourSlot_schauder_geometry {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hbound : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    ContDiff ℝ 3 (r ∘ (flattenFourSlots n).symm) ∧
    LatticePeriodic ((flattenFourSlots n).symm.toContinuousLinearEquiv.trans e) b
      (r ∘ (flattenFourSlots n).symm) ∧
    (∀ x, (r ∘ (flattenFourSlots n).symm) x ≤ 0 →
      (((flattenFourSlots n).symm.toContinuousLinearEquiv.trans e) x).2 ∈ K) ∧
    (∀ x, (r ∘ (flattenFourSlots n).symm) x = 0 →
      fderiv ℝ (r ∘ (flattenFourSlots n).symm) x ≠ 0) := by
  refine ⟨hr.comp (flattenFourSlots n).symm.contDiff,
    hrp.comp_domain_equiv (flattenFourSlots n).symm.toContinuousLinearEquiv,
    sublevel_transverse_bound_comp_equiv (flattenFourSlots n).symm.toContinuousLinearEquiv e hbound, ?_⟩
  exact regular_level_comp_equiv (flattenFourSlots n).symm.toContinuousLinearEquiv
    (hr.differentiable (by norm_num)) hreg

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1092

noncomputable section WrapFile1673
open Set Metric Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicAbsorbFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicAbsorbFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicAbsorbSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance periodicAbsorbSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lattice_C2Holder_norm_absorption
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (ρ : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}) → ℝ)
    (hρ : ∀ x, 0 < ρ x)
    {α : ℝ} (hα : 0 < α) {I : Type*}
    (u : I → E → F) (hup : ∀ i, LatticePeriodic e b (u i))
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (v : I → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩD α)
    (hv₀ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.value (v i) x = u i x)
    (hv₁ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (v i) x = fderiv ℝ (u i) x)
    (hv₂ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (v i) x = fderiv ℝ (fderiv ℝ (u i)) x)
    (N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ ε > 0, ∃ D > 0, ∀ i
      (x y : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0})),
      dist y x ≤ ρ x →
        ‖u i y‖ ≤ ε * ‖v i‖ + D * N i ∧
        ‖fderiv ℝ (u i) y‖ ≤ ε * ‖v i‖ + D * N i ∧
        ‖fderiv ℝ (fderiv ℝ (u i)) y‖ ≤ ε * ‖v i‖ + D * N i ∧
      ∀ z : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
        dist z x ≤ ρ x →
          ‖fderiv ℝ (fderiv ℝ (u i)) y - fderiv ℝ (fderiv ℝ (u i)) z‖ ≤
            (ε * ‖v i‖ + D * N i) * dist y z ^ α) :
    ∃ C > 0, ∀ i, ‖v i‖ ≤ C * N i := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨A, hA, hcover⟩ := OAI.Analysis.PDE.Schauder.compact_fixed_cover_holder_constant
    (E := E →L[ℝ] E →L[ℝ] F) ρ hρ hα
  let J := 3*A+1
  have hJ : 0 < J := by dsimp [J]; positivity
  obtain ⟨D, hD, hloc⟩ := hlocal (1/(2*J)) (by positivity)
  refine ⟨2*J*D, by positivity, ?_⟩
  intro i
  have hNi := hN i
  let M := (1/(2*J))*‖v i‖+D*N i
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpoint (x : S) := hloc i x x (by simpa using (hρ x).le)
  have hzero := lattice_norm_le_of_thickened_cell e b hrp hbounded (u i) (hup i)
    (fun x hx => (hpoint ⟨x, hx⟩).1)
  have hfirst := lattice_norm_le_of_thickened_cell e b hrp hbounded
    (fderiv ℝ (u i)) (hup i).fderiv (fun x hx => (hpoint ⟨x, hx⟩).2.1)
  obtain ⟨hn, hh⟩ := hcover (fun x : S => fderiv ℝ (fderiv ℝ (u i)) x) M hM
    (fun x y hy => (hloc i x y hy).2.2)
  have htop : ‖(v i).val.2.2‖ ≤ 3*(A*M) :=
    lattice_holder_norm_le_of_thickened_cell e b hrp hbounded hα.le
      (mul_nonneg hA.le hM) (fderiv ℝ (fderiv ℝ (u i))) (hup i).fderiv.fderiv
      (v i).val.2.2 (hv₂ i) (fun x hx => hn ⟨x, hx⟩)
      (fun x hx y hy => hh ⟨x, hx⟩ ⟨y, hy⟩)
  have hzeroN : ‖(v i).val.1‖ ≤ M := (BoundedContinuousFunction.norm_le hM).mpr (by
    intro x
    change ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value (v i) x‖ ≤ M
    rw [hv₀]
    exact hzero x x.property)
  have hfirstN : ‖(v i).val.2.1‖ ≤ M := (BoundedContinuousFunction.norm_le hM).mpr (by
    intro x
    change ‖OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (v i) x‖ ≤ M
    rw [hv₁]
    exact hfirst x x.property)
  have hMJ : M ≤ J*M := by dsimp [J]; nlinarith
  have hAM : 3*(A*M) ≤ J*M := by dsimp [J]; nlinarith
  have hnorm : ‖v i‖ ≤ J*M :=
    max_le (hzeroN.trans hMJ) (max_le (hfirstN.trans hMJ) (htop.trans hAM))
  have hid : J*M = ‖v i‖/2+J*D*N i := by dsimp [M]; field_simp
  rw [hid] at hnorm
  nlinarith only [hnorm]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1673

noncomputable section WrapFile1674
open Set Metric Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pointwiseAbsorbFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pointwiseAbsorbFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pointwiseAbsorbSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pointwiseAbsorbSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lattice_C2Holder_norm_absorption_of_pointwise
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 < α) {I : Type*}
    (u : I → E → F) (hup : ∀ i, LatticePeriodic e b (u i))
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (v : I → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩD α)
    (hv₀ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.value (v i) x = u i x)
    (hv₁ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (v i) x = fderiv ℝ (u i) x)
    (hv₂ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (v i) x = fderiv ℝ (fderiv ℝ (u i)) x)
    (N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ x : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
      ∃ ρ > 0, ∀ ε > 0, ∃ D > 0, ∀ i
      (y : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0})),
      dist y x ≤ ρ →
        ‖u i y‖ ≤ ε * ‖v i‖ + D * N i ∧
        ‖fderiv ℝ (u i) y‖ ≤ ε * ‖v i‖ + D * N i ∧
        ‖fderiv ℝ (fderiv ℝ (u i)) y‖ ≤ ε * ‖v i‖ + D * N i ∧
      ∀ z : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
        dist z x ≤ ρ →
          ‖fderiv ℝ (fderiv ℝ (u i)) y - fderiv ℝ (fderiv ℝ (u i)) z‖ ≤
            (ε * ‖v i‖ + D * N i) * dist y z ^ α) :
    ∃ C > 0, ∀ i, ‖v i‖ ≤ C * N i := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨ρ, hρ, huniform⟩ := OAI.Analysis.PDE.Schauder.compact_pointwise_jet_constants
    (fun i (x : S) => u i x)
    (fun i (x : S) => fderiv ℝ (u i) x)
    (fun i (x : S) => fderiv ℝ (fderiv ℝ (u i)) x)
    α (fun i => ‖v i‖) N hN hlocal
  apply lattice_C2Holder_norm_absorption e b hK hr hrp hbounded ρ hρ hα
    u hup v hv₀ hv₁ hv₂ N hN
  intro ε hε
  obtain ⟨D, hD, hb⟩ := huniform ε hε
  exact ⟨D, hD, fun i x y hy => hb i x y hy⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1674

noncomputable section WrapFile1094
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extensionJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extensionJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extensionJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance extensionJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem classical_extension_derivatives (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (U : C2Holder (F := F) hΩK α) (g : E → F) (hg : ContDiff ℝ 2 g)
    (heq : ∀ x : K, g x = C2Holder.value U x) :
    (∀ x : K, fderiv ℝ g x = C2Holder.firstDerivative U x) ∧
      ∀ x : K, fderiv ℝ (fderiv ℝ g) x = C2Holder.secondDerivative U x := by
  have hfirst : EqOn (boundedZeroExtension (C2Holder.firstDerivative U)) (fderiv ℝ g) Ω := by
    intro x hx
    have he : g =ᶠ[𝓝 x] boundedZeroExtension (C2Holder.value U) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [boundedZeroExtension_apply _ (hΩK hy)]
      exact heq ⟨y, hΩK hy⟩
    exact (C2Holder.hasFDerivAt_value_extension U hx).fderiv.symm.trans he.fderiv_eq.symm
  have hg₁ : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ g)) := hg₁.fderiv_right (by norm_num)
  have hfirstK := hfirst.of_subset_closure
    (continuousOn_boundedZeroExtension (C2Holder.firstDerivative U)) hg₁.continuous.continuousOn
    hΩK hKΩ
  have hsecond : EqOn
      (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative U))
      (fderiv ℝ (fderiv ℝ g)) Ω := by
    intro x hx
    have he : boundedZeroExtension (C2Holder.firstDerivative U) =ᶠ[𝓝 x] fderiv ℝ g := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hfirst hy
    exact (C2Holder.hasFDerivAt_first_extension U hx).fderiv.symm.trans he.fderiv_eq
  have hsecondK := hsecond.of_subset_closure
    (continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative U))
    hg₂.continuous.continuousOn hΩK hKΩ
  constructor
  · intro x
    simpa only [boundedZeroExtension_apply _ x.property] using (hfirstK x.property).symm
  · intro x
    simpa only [boundedZeroExtension_apply _ x.property] using (hsecondK x.property).symm

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1094

noncomputable section WrapFile0767
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_dirichlet_comparison_continuous_representatives {n : ℕ} (hn : 1 ≤ n)
    {f g r : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (p : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0})
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hrp : ∀ x, r x ≤ 0 → r (p x) = r x)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hgp : ∀ x, r x ≤ 0 → g (p x) = g x)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) ≤ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x - g x + ε * r x ≤ 0 := by
    let F : CoordinateSpace n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
    have hF : ContinuousOn F {x | r x ≤ 0} :=
      (hfc.add (hgc.const_smul (-1 : ℝ))).add (hr.continuous.continuousOn.const_smul ε)
    have hFp : ∀ z, r z ≤ 0 → F (p z) = F z := by
      intro z hz
      simp only [F, hfp z hz, hgp z hz, hrp z hz]
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ (hF.mono hKD)
    by_cases hyz : r y = 0
    · have hxy : F (p x) ≤ F y := hmax (hrep x hx)
      rw [hFp x hx] at hxy
      have hby := hbd y hyz
      dsimp only [F, smul_eq_mul] at hxy
      rw [hyz] at hxy
      linarith
    · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
      have hlocal := localMax_of_compact_representatives p hr.continuous hrep hFp hyneg hmax
      have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
      have hgap := quaternionHessian_gap_posDef_of_barrier_at
        (hf.contDiffAt (hΩ.mem_nhds hyneg)) (hg.contDiffAt (hΩ.mem_nhds hyneg))
        hr.contDiffAt hε (hrpos y hyneg) hlocal
      have hne : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y ≠ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y := by
        intro heq
        have hd := hgap.diag_pos (i := ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)))
        have hr := (Complex.pos_iff.mp hd).1
        simp [heq, OAI.OLinearAlgebra.Moore.complexify, OAI.OLinearAlgebra.Moore.quaternionMatrix] at hr
      have hlt := OAI.OLinearAlgebra.Moore.mooreDet_lt_of_posSemidef_difference
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)
        (hfpos y hyneg) hgap.posSemidef hne
      exact False.elim (not_lt_of_ge (hdet y hyneg) hlt)
  have ht : Tendsto (fun ε : ℝ ↦ f x - g x + ε * r x)
      (𝓝[>] 0) (𝓝 (f x - g x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x - g x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : f x - g x ≤ 0 :=
    le_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
  exact sub_nonpos.mp hle

section Lattice
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_dirichlet_comparison_continuous_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hgper : LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) ≤ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  exact quaternionic_dirichlet_comparison_continuous_representatives hn (latticeRepresentative e b)
    (isCompact_latticeSublevelCell e b hC hr.continuous) inter_subset_right hf hg hr hfc hgc
    (fun x hx ↦ latticeRepresentative_mem_sublevelCell e b hrper hbounded hx)
    (fun x _ ↦ hrper.representative x) (fun x _ ↦ hfper.representative x)
    (fun x _ ↦ hgper.representative x) hrpos hfpos hdet hbd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_dirichlet_uniqueness_continuous_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hgper : LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) = OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x))
    (hbd : ∀ x, r x = 0 → f x = g x) : ∀ x, r x ≤ 0 → f x = g x := by
  intro x hx
  apply le_antisymm
  · exact quaternionic_dirichlet_comparison_continuous_lattice hn e b hC hf hg hr hfc hgc hbounded
      hrper hfper hgper hrpos hfpos (fun z hz ↦ (hdet z hz).ge)
      (fun z hz ↦ (hbd z hz).le) x hx
  · exact quaternionic_dirichlet_comparison_continuous_lattice hn e b hC hg hf hr hgc hfc hbounded
      hrper hgper hfper hrpos hgpos (fun z hz ↦ (hdet z hz).le)
      (fun z hz ↦ (hbd z hz).ge) x hx

end Lattice
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0767

noncomputable section WrapFile1645
open Set Metric Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_holder_field_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : E → F) (hg : Continuous g) (hgp : LatticePeriodic e b g)
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x, r x ≤ 0 → ∃ δ > 0, ∃ C ≥ 0,
      ∀ y ∈ closedBall x δ, r y ≤ 0 → ∀ z ∈ closedBall x δ, r z ≤ 0 →
        ‖g y-g z‖ ≤ C*dist y z^α) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α,
      ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = g x := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
  have hloc : ∀ x ∈ S, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (_ : Unit) y, y ∈ S → dist y x ≤ δ →
        ‖g y‖ ≤ C*1 ∧ ∀ z, z ∈ S → dist z x ≤ δ →
          ‖g y-g z‖ ≤ C*1*dist y z^α := by
    intro x hx
    obtain ⟨δ,hδ,C,hC,hloc⟩ := hlocal x hx.2
    refine ⟨δ,1+max M C,hδ,by have := le_max_right M C; linarith,?_⟩
    intro _ y hy hyx
    constructor
    · have hMy := hM y hy
      have hMC := le_max_left M C
      simpa only [mul_one] using (show ‖g y‖ ≤ 1+max M C by linarith)
    · intro z hz hzx
      have hh := hloc y hyx hy.2 z hzx hz.2
      apply hh.trans
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
      have hMC := le_max_right M C
      simpa only [mul_one] using (show C ≤ 1+max M C by linarith)
  obtain ⟨C,hC,hn,hh⟩ := OAI.Analysis.PDE.Elliptic.compact_family_fixed_holder_of_local hS
    (fun _ : Unit => g) (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hα hloc
  have hnorm : ∀ x, r x ≤ 0 → ‖g x‖ ≤ C :=
    lattice_norm_le_of_thickened_cell e b hrp hbounded g hgp
      (fun x hx => by simpa only [mul_one] using hn () x hx)
  have hholder := lattice_holder_of_thickened_cell e b hrp hbounded
    (fun _ : Unit => g) (fun _ => hgp) hα.le hC.le hC.le
    (fun _ => hnorm) (fun _ x hx y hy => by
      simpa only [mul_one] using hh () x hx y hy)
  let g₀ : {x | r x ≤ 0} →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => g x) (hg.comp continuous_subtype_val) C (fun x => hnorm x x.property)
  have hg₀ : ∀ x y, ‖g₀ x-g₀ y‖ ≤ (C+2*C)*dist x y^α :=
    fun x y => hholder () x x.property y y.property
  exact ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le g₀ hg₀, fun _ => rfl⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1645

noncomputable section WrapFile1904
open Set Metric Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V F ι A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_periodic_holder_fields_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : A → E → F) (hg : ∀ a, Continuous (g a)) (hgp : ∀ a, LatticePeriodic e b (g a))
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x, r x ≤ 0 → ∃ δ > 0, ∃ C > 0,
      ∀ a y, y ∈ closedBall x δ → r y ≤ 0 →
        ‖g a y‖ ≤ C ∧ ∀ z, z ∈ closedBall x δ → r z ≤ 0 →
          ‖g a y-g a z‖ ≤ C*dist y z^α) :
    ∃ M > 0, ∀ a, ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = g a x) ∧ ‖T‖ ≤ M := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  have hloc : ∀ x ∈ S, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ a y, y ∈ S → dist y x ≤ δ →
        ‖g a y‖ ≤ C*1 ∧ ∀ z, z ∈ S → dist z x ≤ δ →
          ‖g a y-g a z‖ ≤ C*1*dist y z^α := by
    intro x hx
    obtain ⟨δ,hδ,C,hC,hloc⟩ := hlocal x hx.2
    refine ⟨δ,C,hδ,hC,?_⟩
    intro a y hy hyx
    obtain ⟨hn,hh⟩ := hloc a y hyx hy.2
    refine ⟨by simpa only [mul_one] using hn,?_⟩
    intro z hz hzx
    simpa only [mul_one] using hh z hzx hz.2
  obtain ⟨C,hC,hn,hh⟩ := OAI.Analysis.PDE.Elliptic.compact_family_fixed_holder_of_local hS
    g (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hα hloc
  have hnorm (a) : ∀ x, r x ≤ 0 → ‖g a x‖ ≤ C :=
    lattice_norm_le_of_thickened_cell e b hrp hbounded (g a) (hgp a)
      (fun x hx => by simpa only [mul_one] using hn a x hx)
  have hholder := lattice_holder_of_thickened_cell e b hrp hbounded g hgp hα.le hC.le hC.le
    hnorm (fun a x hx y hy => by simpa only [mul_one] using hh a x hx y hy)
  refine ⟨3*C,by positivity,?_⟩
  intro a
  let g₀ : {x | r x ≤ 0} →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => g a x) ((hg a).comp continuous_subtype_val) C (fun x => hnorm a x x.property)
  have hg₀ : ∀ x y, ‖g₀ x-g₀ y‖ ≤ (C+2*C)*dist x y^α :=
    fun x y => hholder a x x.property y y.property
  let T := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le g₀ hg₀
  refine ⟨T,fun _ => rfl,?_⟩
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα.le (by positivity)
  · intro x
    exact (hnorm a x x.property).trans (by linarith)
  · intro x y
    change ‖g₀ x-g₀ y‖ ≤ 3*C*dist x y^α
    calc
      _ ≤ (C+2*C)*dist x y^α := hg₀ x y
      _ = _ := by ring

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1904
