import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part045
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part047
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part048
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part049
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part051
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part052

noncomputable section WrapFile1830
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_cutoff_holder_field
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : E → ℝ) (g : E → F) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hg : Continuous g) (x₀ : E) {r R α C : ℝ}
    (hrR : r < R) (hR : 0 ≤ R) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hs : ∀ x, x ∉ closedBall x₀ r → χ x = 0)
    (hh : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖g x - g y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap E F α, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = χ x • g x := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (mem_closedBall_self hR))
  obtain ⟨K, hK, _, hKh⟩ := OAI.Analysis.PDE.Schauder.compact_C1_holder χ hχ hχc hα hα1
  have hprod : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖χ x • g x - χ y • g y‖ ≤ (C + K * M) * ‖x - y‖ ^ α := by
    intro x hx y hy
    have he : χ x • g x - χ y • g y = χ y • (g x - g y) + (χ x - χ y) • g x := by
      simp only [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖χ y • (g x - g y)‖ + ‖(χ x - χ y) • g x‖ := norm_add_le _ _
      _ = |χ y| * ‖g x - g y‖ + |χ x - χ y| * ‖g x‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (C * ‖x - y‖ ^ α) + (K * ‖x - y‖ ^ α) * M := by
        apply add_le_add
        · apply mul_le_mul _ (hh x hx y hy) (norm_nonneg _) (by norm_num)
          rw [abs_of_nonneg (hχ01 y).1]
          exact (hχ01 y).2
        · exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hKh x y) (hM x hx)
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  exact exists_holder_of_support_separated (fun x => χ x • g x) (hχ.continuous.smul hg)
    hχc.smul_right x₀ hrR hα (by positivity) (by intro x hx; rw [hs x hx, zero_smul]) hprod

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1830

noncomputable section WrapFile1831
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance firstJetScalarGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance firstJetScalarSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance firstJetGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance firstJetSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_C1_holder_extension [FiniteDimensional ℝ E] [ProperSpace E] [HasContDiffBump E]
    (f : E → F) (x₀ : E) (hf : ContDiffAt ℝ 1 f x₀) {R α C : ℝ}
    (hR : 0 < R) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hh : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R,
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ g : E → F, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 x₀] f ∧
      ∃ (V : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = g x) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ g x) := by
  obtain ⟨g₀, hg₀, heqall⟩ := OAI.Analysis.PDE.Elliptic.exists_contDiff_extension_near_compact
    (K := {x₀}) (k := 1) isCompact_singleton (fun x hx => by
      have hx' : x = x₀ := mem_singleton_iff.mp hx
      subst x
      convert! hf using 1)
  have heq : g₀ =ᶠ[𝓝 x₀] f := heqall x₀ (mem_singleton x₀)
  have hg₀' : ContDiff ℝ 1 g₀ := by convert! hg₀ using 1
  have hevent : ∀ᶠ x in 𝓝 x₀, g₀ x = f x ∧ x ∈ ball x₀ R := heq.and (ball_mem_nhds x₀ hR)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hevent
  let χ : ContDiffBump x₀ := ⟨ε / 8, ε / 4, by positivity, by linarith only [hε]⟩
  let g : E → F := fun x => χ x • g₀ x
  have hg : ContDiff ℝ 1 g := χ.contDiff.smul hg₀'
  have hgc : HasCompactSupport g := χ.hasCompactSupport.smul_right
  have hgf : g =ᶠ[𝓝 x₀] f := by
    filter_upwards [χ.eventuallyEq_one, heq] with x hx hx'
    change χ x • g₀ x = f x
    simpa only [Pi.one_apply, hx, one_smul] using hx'
  have hsmall (x) (hx : x ∈ closedBall x₀ (ε / 2)) : x ∈ ball x₀ ε := by
    change dist x x₀ < ε
    exact lt_of_le_of_lt (show dist x x₀ ≤ ε / 2 from hx) (by linarith only [hε])
  have hD (x) (hx : x ∈ ball x₀ ε) : fderiv ℝ g₀ x = fderiv ℝ f x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (he hy).1
  have hcD : Continuous (fderiv ℝ g₀) := (hg₀'.fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨H, hH⟩ := exists_cutoff_holder_field (χ : E → ℝ) (fderiv ℝ g₀) χ.contDiff
    χ.hasCompactSupport hcD x₀ (r := ε / 4) (R := ε / 2) (by linarith only [hε])
    (by positivity) hα hα1 hC (fun x => ⟨χ.nonneg, χ.le_one⟩)
    (by
      intro x hx
      apply image_eq_zero_of_notMem_tsupport
      simpa only [χ.tsupport_eq] using hx)
    (by
      intro x hx y hy
      rw [hD x (hsmall x hx), hD y (hsmall y hy)]
      exact hh x (he (hsmall x hx)).2 y (he (hsmall y hy)).2)
  let T := fun x => (fderiv ℝ (χ : E → ℝ) x).smulRight (g₀ x)
  have hT : ContDiff ℝ 1 T :=
    ((χ.contDiff : ContDiff ℝ 2 (χ : E → ℝ)).fderiv_right (by norm_num)).smulRight hg₀'
  have hTc : HasCompactSupport T := by
    apply χ.hasCompactSupport.mono'
    intro x hx
    by_contra hnot
    apply hx
    change (fderiv ℝ (χ : E → ℝ) x).smulRight (g₀ x) = 0
    rw [fderiv_of_notMem_tsupport ℝ hnot]
    ext v
    simp
  let D := H + OAI.Analysis.PDE.Schauder.compactC1Holder T hT hTc hα hα1
  refine ⟨g, hg, hgc, hgf, OAI.Analysis.PDE.Schauder.compactC1Holder g hg hgc hα hα1, D, fun _ => rfl, ?_⟩
  intro x
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value H x + T x = fderiv ℝ g x
  rw [hH x]
  exact (fderiv_fun_smul (χ.contDiff.differentiable one_ne_zero x) (hg₀'.differentiable one_ne_zero x)).symm

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1831

noncomputable section WrapFile1835
noncomputable section
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Normed.Function.Holder

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetCompEFGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetCompEFSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetCompFGGroup : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetCompFGSpace : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetCompEGGroup : NormedAddCommGroup (E →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetCompEGSpace : NormedSpace ℝ (E →L[ℝ] G) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_C1_holder_composition {α : ℝ} (hα : 0 ≤ α)
    (f : E → F) (hf : ContDiff ℝ 1 f) (g : F → G) (hg : ContDiff ℝ 2 g)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α)
    (hV : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = f x) (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ f x) :
    ∃ (W : OAI.Analysis.Normed.Function.Holder.HolderMap E G α) (DW : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] G) α),
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x = g (f x)) ∧
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DW x = fderiv ℝ (g ∘ f) x) := by
  obtain ⟨C, hC, hcomp⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound
    (X := E) (f := g) (hg.of_le (by norm_num)) hα (norm_nonneg V)
  obtain ⟨W, hW, _⟩ := hcomp V le_rfl
  obtain ⟨B, hB, hcompD⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound
    (X := E) (f := fderiv ℝ g) (hg.fderiv_right (m := 1) (by norm_num)) hα (norm_nonneg V)
  obtain ⟨DG, hDG, _⟩ := hcompD V le_rfl
  let DW := OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα (ContinuousLinearMap.compL ℝ E F G) DG D
  refine ⟨W, DW, ?_, ?_⟩
  · intro x
    rw [hW x, hV x]
  · intro x
    change (OAI.Analysis.Normed.Function.Holder.HolderMap.value DG x).comp (OAI.Analysis.Normed.Function.Holder.HolderMap.value D x) = _
    rw [hDG x, hV x, hD x]
    exact (fderiv_comp x (hg.differentiable (by norm_num) (f x))
      (hf.differentiable one_ne_zero x)).symm

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1835

noncomputable section WrapFile1533
noncomputable section
open Set Module
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_densityPath (f g : E → ℝ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (t : ℝ) (x : E) :
    fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath f g t) x = (1-t) • fderiv ℝ f x+t • fderiv ℝ g x := by
  exact (((hf x).hasFDerivAt.const_smul (1-t)).add
    ((hg x).hasFDerivAt.const_smul t)).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_affine_segment_le_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : F} {C D t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D) : ‖(1-t) • x+t • y‖ ≤ C+D := by
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  calc
    _ ≤ ‖(1-t) • x‖+‖t • y‖ := norm_add_le _ _
    _ = (1-t)*‖x‖+t*‖y‖ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht',abs_of_nonneg ht.1]
    _ ≤ (1-t)*C+t*D := add_le_add
      (mul_le_mul_of_nonneg_left hx ht') (mul_le_mul_of_nonneg_left hy ht.1)
    _ ≤ C+D := by nlinarith [mul_nonneg ht.1 hC,mul_nonneg ht' hD]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem densityPath_uniform_gradient_holder_lattice [ProperSpace E]
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) (hgp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B > 0, ∀ t ∈ Icc (0:ℝ) 1,
      (∀ x, r x ≤ 0 → ‖fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath f g t) x‖ ≤ B) ∧
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath f g t) x-fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath f g t) y‖ ≤ B*dist x y^α) := by
  obtain ⟨C,hC,hCn,hCh⟩ := OAI.Analysis.PDE.Dirichlet.periodic_smooth_jet_holder_bound e b hK hr hrp hbounded
    (fderiv ℝ f) (hf.fderiv_right (by norm_num)) hfp.fderiv hα hα1
  obtain ⟨D,hD,hDn,hDh⟩ := OAI.Analysis.PDE.Dirichlet.periodic_smooth_jet_holder_bound e b hK hr hrp hbounded
    (fderiv ℝ g) (hg.fderiv_right (by norm_num)) hgp.fderiv hα hα1
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro t ht
  constructor
  · intro x hx
    rw [fderiv_densityPath f g (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
    exact norm_affine_segment_le_sum ht hC.le hD.le (hCn x hx) (hDn x hx)
  · intro x hx y hy
    rw [fderiv_densityPath f g (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)),
      fderiv_densityPath f g (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
    have heq : (1-t) • fderiv ℝ f x+t • fderiv ℝ g x-
        ((1-t) • fderiv ℝ f y+t • fderiv ℝ g y) =
        (1-t) • (fderiv ℝ f x-fderiv ℝ f y)+t • (fderiv ℝ g x-fderiv ℝ g y) := by module
    rw [heq]
    have hp := Real.rpow_nonneg (show 0 ≤ dist x y from dist_nonneg) α
    exact (norm_affine_segment_le_sum ht (mul_nonneg hC.le hp) (mul_nonneg hD.le hp)
      (hCh x hx y hy) (hDh x hx y hy)).trans_eq (by ring)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1533

noncomputable section WrapFile1849
noncomputable section
open Set Module
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance densityFourthFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance densityFourthFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance densityFourthSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance densityFourthSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_densityPath (f g : E → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (densityPath f g t)) x =
      (1-t) • fderiv ℝ (fderiv ℝ f) x+t • fderiv ℝ (fderiv ℝ g) x := by
  have heq : fderiv ℝ (densityPath f g t) =
      fun y => (1-t) • fderiv ℝ f y+t • fderiv ℝ g y :=
    funext (OAI.Analysis.PDE.Schauder.fderiv_densityPath f g (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) t)
  rw [heq]
  exact ((((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.const_smul
    (1-t)).add (((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.const_smul t)).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_densityPath_hessian_holder [ProperSpace E]
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f g : E → ℝ) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (hfp : LatticePeriodic e b f) (hgp : LatticePeriodic e b g)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ (densityPath f g t)) x) ∧ ‖H‖ ≤ C := by
  obtain ⟨H0,hH0⟩ := exists_periodic_holder_field e b hK hr hrp hbounded
    (fderiv ℝ (fderiv ℝ f)) ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num))
    hfp.fderiv.fderiv hα hα1
  obtain ⟨H1,hH1⟩ := exists_periodic_holder_field e b hK hr hrp hbounded
    (fderiv ℝ (fderiv ℝ g)) ((hg.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num))
    hgp.fderiv.fderiv hα hα1
  refine ⟨1+‖H0‖+‖H1‖,by positivity,?_⟩
  intro t ht
  refine ⟨(1-t) • H0+t • H1,?_,?_⟩
  · intro x
    simp only [OAI.Analysis.Normed.Function.Holder.HolderMap.value_add,OAI.Analysis.Normed.Function.Holder.HolderMap.value_smul,BoundedContinuousFunction.add_apply,
      BoundedContinuousFunction.smul_apply,hH0,hH1]
    exact (second_fderiv_densityPath f g (hf.of_le (by norm_num))
      (hg.of_le (by norm_num)) t x).symm
  · exact (OAI.Analysis.PDE.Schauder.norm_affine_segment_le_sum ht (norm_nonneg H0) (norm_nonneg H1) le_rfl le_rfl).trans
      (by linarith)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1849

noncomputable section WrapFile1620
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdCompactFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdCompactFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdCompactSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdCompactSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdCompactThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdCompactThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_third_jet_locally_uniform_limit_on_closed_domain
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 3 (u k))
    {α C M₀ M₁ M₂ M₃ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (h₃ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x‖ ≤ M₃)
    (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) y‖ ≤ C*dist x y^α) :
    ∃ (v : {x | r x ≤ 0} → ℝ)
      (G : {x | r x ≤ 0} → E →L[ℝ] ℝ)
      (H : {x | r x ≤ 0} → E →L[ℝ] E →L[ℝ] ℝ)
      (T : {x | r x ≤ 0} → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ Continuous T ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => u (φ k) x) v atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (u (φ k)) x) G atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (fderiv ℝ (u (φ k))) x) H atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k)))) x) T atTop ∧
        (∀ x, ‖T x‖ ≤ M₃) ∧ (∀ x y, ‖T x-T y‖ ≤ C*dist x y^α) := by
  let D := {x | r x ≤ 0}
  let : LocallyCompactSpace D := (isClosed_le hr.continuous continuous_const).locallyCompactSpace
  have hD₁ (k) : ContDiff ℝ 2 (fderiv ℝ (u k)) := (hu k).fderiv_right (by norm_num)
  have hD₂ (k) : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (u k))) := (hD₁ k).fderiv_right (by norm_num)
  have hD₃ (k) : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) :=
    (hD₂ k).fderiv_right (by norm_num)
  have he₀ := equicontinuous_regular_sublevel hr hreg u
    (fun k => (hu k).of_le (by norm_num)) hM₁ h₁
  have he₁ := equicontinuous_regular_sublevel hr hreg (fun k => fderiv ℝ (u k))
    (fun k => (hD₁ k).of_le (by norm_num)) hM₂ h₂
  have he₂ := equicontinuous_regular_sublevel hr hreg (fun k => fderiv ℝ (fderiv ℝ (u k)))
    hD₂ hM₃ h₃
  have he₃ : Equicontinuous (fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x) :=
    equicontinuous_of_uniform_holder
      (u := fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x) hα
      (fun k (x : D) (y : D) => hholder k x x.property y y.property)
  obtain ⟨vG, H, T, hvG, hH, hT, φ, hφ, hvGlim, hHlim, hTlim⟩ :=
    exists_three_locally_uniform_limits
      (fun k (x : D) => (u k x, fderiv ℝ (u k) x))
      (fun k (x : D) => fderiv ℝ (fderiv ℝ (u k)) x)
      (fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x)
      (fun k => ((hu k).continuous.comp continuous_subtype_val).prodMk
        ((hD₁ k).continuous.comp continuous_subtype_val))
      (fun k => (hD₂ k).continuous.comp continuous_subtype_val)
      (fun k => (hD₃ k).continuous.comp continuous_subtype_val)
      (fun k x => max_le_max (h₀ k x x.property) (h₁ k x x.property))
      (fun k x => h₂ k x x.property) (fun k x => h₃ k x x.property)
      (equicontinuous_pair he₀ he₁) he₂ he₃
  have hTpoint (x : D) :
      Tendsto (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k)))) x)
        atTop (𝓝 (T x)) := by
    have h := (locally_uniform_limit_zeroExtend hTlim).tendsto_at x.property
    simpa only [zeroExtend_apply T x.property] using h
  refine ⟨fun x => (vG x).1, fun x => (vG x).2, H, T,
    hvG.fst, hvG.snd, hH, hT, φ, hφ,
    uniformContinuous_fst.comp_tendstoLocallyUniformly hvGlim,
    uniformContinuous_snd.comp_tendstoLocallyUniformly hvGlim, hHlim, hTlim, ?_, ?_⟩
  · intro x
    exact le_of_tendsto ((hTpoint x).norm)
      (Eventually.of_forall (fun k => h₃ (φ k) x x.property))
  · intro x y
    exact le_of_tendsto (((hTpoint x).sub (hTpoint y)).norm)
      (Eventually.of_forall (fun k => hholder (φ k) x x.property y y.property))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1620

noncomputable section WrapFile1622
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedThirdFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedThirdFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedThirdSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedThirdThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_closed_third_derivative_of_uniform_bound
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 3 (u k))
    (v : E → ℝ)
    (hv : ∀ x, r x < 0 → Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    {α C M₀ M₁ M₂ M₃ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (h₃ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x‖ ≤ M₃)
    (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) y‖ ≤ C*dist x y^α) :
    ContDiffOn ℝ 3 v {x | r x < 0} ∧
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
        ‖T‖ ≤ max M₃ C ∧ ∀ x (hx : r x < 0),
          OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨x, hx.le⟩ = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x := by
  obtain ⟨_, G, H, T, _, _, _, hT, φ, hφ, _, hGlim, hHlim, hTlim, hTn, hTh⟩ :=
    exists_third_jet_locally_uniform_limit_on_closed_domain hr hreg u hu hα
      hM₁ hM₂ hM₃ h₀ h₁ h₂ h₃ hholder
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := by
    intro x hx
    change r x < 0 at hx
    change r x ≤ 0
    exact hx.le
  have hGΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u (φ k)))
      (zeroExtend G) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hGlim).mono hΩD
  have hHΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u (φ k))))
      (zeroExtend H) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hHlim).mono hΩD
  have hTΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k)))))
      (zeroExtend T) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hTlim).mono hΩD
  have hvφ : ∀ x ∈ {x | r x < 0}, Tendsto (fun k => u (φ k) x) atTop (𝓝 (v x)) :=
    fun x hx => (hv x hx).comp hφ.tendsto_atTop
  have hd := third_fderiv_of_locally_uniform_limit hΩ (fun k => hu (φ k)) hvφ hGΩ hHΩ hTΩ
  refine ⟨contDiffOn_three_of_locally_uniform_derivatives hΩ (fun k => hu (φ k)) hvφ hGΩ hHΩ hTΩ, ?_⟩
  let Q := max M₃ C
  have hQ : 0 ≤ Q := hM₃.trans (le_max_left _ _)
  let T₀ : {x | r x ≤ 0} →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup T hT M₃ hTn
  have hh : ∀ x y, ‖T₀ x-T₀ y‖ ≤ Q*dist x y^α := by
    intro x y
    exact (hTh x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg dist_nonneg _))
  let W := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le T₀ hh
  have hWn : ‖W‖ ≤ Q := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα.le T₀ hQ hh).trans
    apply max_le _ le_rfl
    exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hT hM₃ hTn).trans
      (le_max_left _ _)
  refine ⟨W, hWn, ?_⟩
  intro x hx
  change T ⟨x, hx.le⟩ = _
  exact (zeroExtend_apply T hx.le).symm.trans (hd x hx).symm

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1622

noncomputable section WrapFile1081
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_C4_derivative_bounds {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 4 f) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 4 f x‖ ≤ C := by
  obtain ⟨A,hA,hAjet⟩ := compact_C3_derivative_bounds (hf.of_le (by norm_num)) hK
  have hc : Continuous (iteratedFDeriv ℝ 4 f) := continuous_iff_continuousAt.mpr
    (fun x => hf.contDiffAt.continuousAt_iteratedFDeriv (by norm_num))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := hAjet x hx
  exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _),
    (hB x hx).trans (le_max_right _ _)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_bounded_coordinate_chart {m : ℕ} (k : Fin m)
    {r : EuclideanSpace ℝ (Fin m) → ℝ} (hr : ContDiff ℝ ∞ r)
    (x : EuclideanSpace ℝ (Fin m)) (hg : fderiv ℝ r x ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (c C : ℝ) (G P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      0 < c ∧ 1 ≤ C ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧
      ∀ z ∈ closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z)-r x = -c*z k ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 4 G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 P (G z)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 P (G z)‖ ≤ C ∧ ‖iteratedFDeriv ℝ 4 P (G z)‖ ≤ C := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨v,c,G₀,P₀,hv,hc,hG₀,hP₀,hGzero,hchart⟩ :=
    exists_smooth_doubled_boundary_chart hr x hg hU hxU
  let e : E := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by
    change ‖(EuclideanSpace.single k (1:ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1
    simp
  let Q := Submodule.reflection (ℝ ∙ (e-v))ᗮ
  have hQ : Q e = v := Submodule.reflection_sub (he.trans hv.symm)
  let G := fun y : E => G₀ (Q y)
  let P := fun y : E => Q.symm (P₀ y)
  have hG : ContDiff ℝ ∞ G := hG₀.comp Q.contDiff
  have hP : ContDiff ℝ ∞ P := Q.symm.contDiff.comp hP₀
  obtain ⟨C₁,hC₁,hB₁⟩ := compact_C4_derivative_bounds (hG.of_le (by simp))
    (isCompact_closedBall (0:E) 2)
  obtain ⟨C₂,hC₂,hB₂⟩ := compact_C4_derivative_bounds (hP.of_le (by simp))
    ((isCompact_closedBall (0:E) 2).image hG.continuous)
  refine ⟨c,max C₁ C₂,G,P,hc,hC₁.trans (le_max_left _ _),hG,hP,?_,?_⟩
  · simpa only [G,map_zero] using hGzero
  · intro z hz
    have hzQ : Q z ∈ closedBall 0 2 := by
      simpa only [mem_closedBall,dist_zero_right,Q.norm_map] using hz
    have hch := hchart (Q z) hzQ
    have hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id := by
      have hh := hch.2.1.comp_tendsto (Q.continuous.tendsto z)
      filter_upwards [hh] with y hy
      change Q.symm (P₀ (G₀ (Q y))) = y
      change P₀ (G₀ (Q y)) = Q y at hy
      rw [hy,Q.symm_apply_apply]
    have hnormal : inner ℝ v (Q z) = z k := by
      rw [← hQ,Q.inner_map_map]
      change inner ℝ (EuclideanSpace.single k (1:ℝ)) z = z k
      simp only [EuclideanSpace.inner_single_left,map_one,one_mul]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hB₁ z hz
    obtain ⟨hP₁,hP₂,hP₃,hP₄⟩ := hB₂ (G z) ⟨z,hz,rfl⟩
    exact ⟨hch.1,hinv,hch.2.2.trans (congrArg (fun t : ℝ => -c*t) hnormal),
      h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _),
      hP₁.trans (le_max_right _ _),h₄.trans (le_max_left _ _),hP₂.trans (le_max_right _ _),
      hP₃.trans (le_max_right _ _),hP₄.trans (le_max_right _ _)⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1081

noncomputable section WrapFile1531
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_physical_smooth_coordinate_chart (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m)
    {r : E → ℝ} (hr : ContDiff ℝ ∞ r) (a : E) (hg : fderiv ℝ r a ≠ 0) :
    ∃ (c : ℝ) (G P : E → E), 0 < c ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧
      G 0 = a ∧ ∀ z ∈ closedBall 0 2,
        (fun y => P (G y)) =ᶠ[𝓝 z] id ∧ r (G z)-r a = -c*(e.symm z) k := by
  have hd : fderiv ℝ (r ∘ e) (e.symm a) =
      (fderiv ℝ r a).comp e.toContinuousLinearEquiv.toContinuousLinearMap := by
    have h := ((hr.differentiable (by simp) (e (e.symm a))).hasFDerivAt.comp
      (e.symm a) e.toContinuousLinearEquiv.hasFDerivAt).fderiv
    simpa only [e.apply_symm_apply] using h
  have hne : fderiv ℝ (r ∘ e) (e.symm a) ≠ 0 := by
    intro hz
    apply hg
    ext v
    have heq := congrArg (fun L : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ => L (e.symm v)) hz
    rw [hd] at heq
    change (fderiv ℝ r a) (e (e.symm v)) = 0 at heq
    change (fderiv ℝ r a) v = 0
    simpa only [e.apply_symm_apply] using heq
  obtain ⟨c, _, G₀, P₀, hc, _, hG₀, hP₀, hGzero, hchart⟩ :=
    exists_smooth_bounded_coordinate_chart k (hr.comp e.contDiff) (e.symm a) hne
      isOpen_univ (mem_univ _)
  let G : E → E := fun z => e (G₀ (e.symm z))
  let P : E → E := fun z => e (P₀ (e.symm z))
  refine ⟨c, G, P, hc, e.contDiff.comp (hG₀.comp e.symm.contDiff),
    e.contDiff.comp (hP₀.comp e.symm.contDiff), ?_, ?_⟩
  · simp only [G, map_zero, hGzero, e.apply_symm_apply]
  · intro z hz
    have hb : e.symm z ∈ closedBall 0 2 := by
      simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hz
    have hch := hchart (e.symm z) hb
    constructor
    · have h := hch.2.1.comp_tendsto (e.symm.continuous.tendsto z)
      filter_upwards [h] with y hy
      change e (P₀ (e.symm (e (G₀ (e.symm y))))) = y
      change P₀ (G₀ (e.symm y)) = e.symm y at hy
      rw [e.symm_apply_apply, hy, e.apply_symm_apply]
    · simpa only [G, Function.comp_apply, e.apply_symm_apply] using hch.2.2.1

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1531

noncomputable section WrapFile1085
noncomputable section
open Set Metric
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension

open OAI.Analysis.PDE.Elliptic

variable {m N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_local_extension_regular_sublevel (hm : 0 < m)
    (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (hr : ContDiff ℝ ∞ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : (EuclideanSpace ℝ (Fin m)) → F) (hf : ContDiffOn ℝ N f {x | r x ≤ 0})
    (a : (EuclideanSpace ℝ (Fin m))) (ha : r a ≤ 0) :
    ∃ W : Set (EuclideanSpace ℝ (Fin m)), IsOpen W ∧ a ∈ W ∧
      ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiffOn ℝ N g W ∧ ∀ x ∈ W, r x ≤ 0 → g x = f x := by
  by_cases hlt : r a < 0
  · refine ⟨{x | r x < 0}, isOpen_lt hr.continuous continuous_const, hlt,
      f, hf.mono (fun x hx => (show r x ≤ 0 from le_of_lt hx)), ?_⟩
    intro x hx hxr
    rfl
  · have hra : r a = 0 := le_antisymm ha (le_of_not_gt hlt)
    let k : Fin m := ⟨0, hm⟩
    obtain ⟨c, C, G, P, hc, hC, hG, hP, hG0, hchart⟩ :=
      OAI.Analysis.PDE.Elliptic.exists_smooth_bounded_coordinate_chart k hr a (hreg a hra) isOpen_univ (mem_univ a)
    have hinv := (hchart 0 (mem_closedBall_self (by norm_num))).2.1
    obtain ⟨hPa, R, hR, V, hV, haV, hRV, hGP, hPV⟩ :=
      OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood (hP.of_le (by simp)) (hG.of_le (by simp))
        hG0 hinv (show (0 : ℝ) < 1 by norm_num)
    have hside : ∀ z ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) 2, r (G z) ≤ 0 ↔ 0 ≤ z k := by
      intro z hz
      have he := (hchart z (ball_subset_closedBall hz)).2.2.1
      rw [hra, sub_zero] at he
      rw [he]
      constructor <;> intro h <;> nlinarith
    obtain ⟨W, hW, haW, g, hg, hgf⟩ := exists_contDiff_extension_in_chart k r f hf
      G P (hG.of_le (by simp)) (hP.of_le (by simp)) hPa isOpen_ball
      (mem_ball_self (by norm_num)) hV haV hGP hside
    exact ⟨W, hW, haW, g, hg.contDiffOn, hgf⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_extension_regular_sublevel (hm : 0 < m)
    (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (hr : ContDiff ℝ ∞ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : (EuclideanSpace ℝ (Fin m)) → F) (hf : ContDiffOn ℝ N f {x | r x ≤ 0}) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiff ℝ N g ∧ ∀ x, r x ≤ 0 → g x = f x := by
  apply OAI.Analysis.Calculus.SmoothExtension.exists_contDiff_extension_of_local_on
    (isClosed_le hr.continuous continuous_const) N f
  intro x hx
  obtain ⟨W, hW, hxW, g, hg, hgf⟩ :=
    exists_local_extension_regular_sublevel hm r hr hreg f hf x hx
  exact ⟨W, hW, hxW, g, hg, fun y hy => hgf y hy.2 hy.1⟩

end OAI.Analysis.Calculus.FiniteExtension
end
end WrapFile1085

noncomputable section WrapFile1093
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.FiniteExtension

variable {m N : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticePeriodic_extension_regular_sublevel (hm : 0 < m)
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    (r : EuclideanSpace ℝ (Fin m) → ℝ) (hr : ContDiff ℝ ∞ r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (hf : ContDiffOn ℝ N f {x | r x ≤ 0}) :
    ∃ g : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ N g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧ ∀ x, r x ≤ 0 → g x = f x := by
  apply exists_latticePeriodic_contDiff_sublevel_extension_on e b hC hr.continuous
    hrp hbounded N f hfp
  exact OAI.Analysis.Calculus.FiniteExtension.exists_local_extension_regular_sublevel hm r hr hreg f hf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticePeriodic_extension_regular_sublevel_equiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hm : 0 < m) (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : E → ℝ) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (hf : ContDiffOn ℝ N f {x | r x ≤ 0}) :
    ∃ g : E → ℝ, ContDiff ℝ N g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      ∀ x, r x ≤ 0 → g x = f x := by
  obtain ⟨g, hg, hgp, hgf⟩ := exists_latticePeriodic_extension_regular_sublevel hm
    (L.trans e) b hC (r ∘ L) (hr.comp L.contDiff) (hrp.comp_domain_equiv L)
    (OAI.Analysis.PDE.Dirichlet.sublevel_transverse_bound_comp_equiv L e hbounded)
    (OAI.Analysis.PDE.Dirichlet.regular_level_comp_equiv L (hr.differentiable (by simp)) hreg)
    (f ∘ L) (hfp.comp_domain_equiv L) (hf.comp L.contDiff.contDiffOn (fun _ hx => hx))
  refine ⟨g ∘ L.symm, hg.comp L.symm.contDiff, ?_, ?_⟩
  · have he : L.symm.trans (L.trans e) = e := by
      apply ContinuousLinearEquiv.ext
      funext x
      change e (L (L.symm x)) = e x
      rw [L.apply_symm_apply]
    have hp := hgp.comp_domain_equiv L.symm
    rw [he] at hp
    exact hp
  · intro x hx
    have hx' : (r ∘ L) (L.symm x) ≤ 0 := by
      simpa only [Function.comp_apply, L.apply_symm_apply] using hx
    simpa only [Function.comp_apply, L.apply_symm_apply] using hgf (L.symm x) hx'

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1093

noncomputable section WrapFile2006
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [Nontrivial X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_extension_regular_sublevel_normed
    {N : ℕ} (r : X → ℝ) (hr : ContDiff ℝ ∞ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : X → F) (hf : ContDiffOn ℝ N f {x | r x ≤ 0}) :
    ∃ g : X → F, ContDiff ℝ N g ∧ ∀ x, r x ≤ 0 → g x = f x := by
  let d := Module.finrank ℝ X
  have hd : 0 < d := Module.finrank_pos (R := ℝ) (M := X)
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] X :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  have hr' : ContDiff ℝ ∞ (fun y => r (e y)) := hr.comp e.contDiff
  have hreg' : ∀ y, r (e y) = 0 → fderiv ℝ (fun y => r (e y)) y ≠ 0 := by
    intro y hy hz
    have he : fderiv ℝ (fun y => r (e y)) y =
        (fderiv ℝ r (e y)).comp e.toContinuousLinearMap :=
      ((hr.differentiable (by simp) (e y)).hasFDerivAt.comp y
        e.toContinuousLinearMap.hasFDerivAt).fderiv
    apply hreg (e y) hy
    ext v
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => L (e.symm v)) hz
    rw [he] at hv
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,zero_apply] using hv
  have hf' : ContDiffOn ℝ N (fun y => f (e y)) {y | r (e y) ≤ 0} :=
    hf.comp e.contDiff.contDiffOn (fun y hy => hy)
  obtain ⟨g,hg,hgf⟩ := exists_contDiff_extension_regular_sublevel hd
    (fun y => r (e y)) hr' hreg' (fun y => f (e y)) hf'
  refine ⟨fun x => g (e.symm x),hg.comp e.symm.contDiff,?_⟩
  intro x hx
  have hh := hgf (e.symm x) (by simpa only [e.apply_symm_apply] using hx)
  simpa only [e.apply_symm_apply] using hh

end OAI.Analysis.Calculus.FiniteExtension
end
end WrapFile2006

noncomputable section WrapFile2014
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_joint_boundary_chart (j : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m)
    {r : E → ℝ} (hr : ContDiff ℝ ∞ r) (a : E)
    (hra : r a = 0) (hreg : fderiv ℝ r a ≠ 0) :
    ∃ (c : ℝ) (G : (EuclideanSpace ℝ (Fin m)) → E) (P : E → (EuclideanSpace ℝ (Fin m))),
      0 < c ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = a ∧ P a = 0 ∧
      (∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) 1,
        (fun y => P (G y)) =ᶠ[𝓝 x] id ∧
        (fun y => G (P y)) =ᶠ[𝓝 (G x)] id ∧ r (G x) = -c * x k) ∧
      ∃ V : Set E, IsOpen V ∧ a ∈ V ∧
        (∀ y ∈ V, G (P y) = y) ∧ MapsTo P V (ball (0 : (EuclideanSpace ℝ (Fin m))) 1) := by
  obtain ⟨c,G₀,P₀,hc,hG₀,hP₀,hGzero,hchart⟩ :=
    exists_physical_smooth_coordinate_chart j k hr a hreg
  have hG3 : ContDiff ℝ 3 G₀ := hG₀.of_le (by simp)
  have hP3 : ContDiff ℝ 3 P₀ := hP₀.of_le (by simp)
  have hzero : (0 : E) ∈ closedBall 0 2 := by simp
  obtain ⟨hPa,R,hR,V,hV,haV,hRV,hGPV,hPV⟩ :=
    exists_inverse_chart_neighborhood hP3 hG3 hGzero (hchart 0 hzero).1
      (δ := 1) zero_lt_one
  let G : (EuclideanSpace ℝ (Fin m)) → E := fun x => G₀ (j x)
  let P : E → (EuclideanSpace ℝ (Fin m)) := fun y => j.symm (P₀ y)
  have hG : ContDiff ℝ ∞ G := hG₀.comp j.contDiff
  have hP : ContDiff ℝ ∞ P := j.symm.contDiff.comp hP₀
  refine ⟨c,G,P,hc,hG,hP,?_,?_,?_,V,hV,haV,?_,?_⟩
  · simpa only [G,map_zero] using hGzero
  · simp only [P,hPa,map_zero]
  · intro x hx
    have hx' : j x ∈ closedBall (0 : E) 2 := by
      have hnorm : ‖x‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hx
      simpa only [mem_closedBall,dist_zero_right,j.norm_map] using
        (show ‖x‖ ≤ (2 : ℝ) by linarith)
    obtain ⟨hleft,hlevel⟩ := hchart (j x) hx'
    have hright := chart_local_left_inverse
      (hP₀.differentiable (by simp) (G₀ (j x))) hG3 hleft
    refine ⟨?_,?_,?_⟩
    · have hh := hleft.comp_tendsto (j.continuous.tendsto x)
      filter_upwards [hh] with y hy
      change j.symm (P₀ (G₀ (j y))) = y
      change P₀ (G₀ (j y)) = j y at hy
      rw [hy,j.symm_apply_apply]
    · filter_upwards [hright] with y hy
      change G₀ (j (j.symm (P₀ y))) = y
      rw [j.apply_symm_apply]
      exact hy
    · simpa only [G,hra,sub_zero,j.symm_apply_apply] using hlevel
  · intro y hy
    change G₀ (j (j.symm (P₀ y))) = y
    rw [j.apply_symm_apply]
    exact hGPV y hy
  · intro y hy
    have hp := hPV hy
    simpa only [P,mem_ball,dist_zero_right,j.symm.norm_map] using hp

end OAI.Analysis.PDE.Elliptic
end
end WrapFile2014

noncomputable section WrapFile1716
open Set Module
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_linearized_banach_eq_zero
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hu : u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (hLu : ∀ x : {x | r x ≤ 0}, OAI.OLinearAlgebra.Moore.mooreDifferential n (A x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots u) x) = 0) :
    u = 0 := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hL (x) (hx : r x < 0) :
      mooreLinearization A (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u)) x = 0 := by
    unfold mooreLinearization
    rw [← quaternionHessianField_eq hΩ hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots u hx]
    exact hLu ⟨x, hΩK hx⟩
  have hb (x) (hx : r x = 0) : OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u) x = 0 := by
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value u) hx.le]
    exact hu.1 ⟨x, hx.le⟩ (by simp only [Set.mem_ofPred_eq, hx, lt_self_iff_false, not_false_eq_true])
  have hz := moore_linearized_zero_continuous_lattice e lat hC hr
    (OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ u) (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension _) hrper hu.2
    hbounded hA hL hrL hb
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.value_injective hclosure
  apply BoundedContinuousFunction.ext
  intro x
  change OAI.Analysis.Normed.Function.Holder.C2Holder.value u x = 0
  have h := hz x x.property
  simpa only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] using h

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1716

noncomputable section WrapFile1866
noncomputable section
open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_classical_eq_banach_value
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hU : U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (w : CoordinateSpace n 4 → ℝ)
    (hw : ContDiffOn ℝ 2 w {x | r x < 0})
    (hwc : ContinuousOn w {x | r x ≤ 0}) (hwp : LatticePeriodic e lat w)
    (hwzero : ∀ x, r x = 0 → w x = 0)
    (heq : ∀ x (hx : r x < 0), mooreLinearization A w x =
      OAI.OLinearAlgebra.Moore.mooreDifferential n (A x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots U) ⟨x, hΩD hx⟩)) :
    ∀ x : {x | r x ≤ 0}, w x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x := by
  let v := OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hv : ContDiffOn ℝ 2 v {x | r x < 0} := OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ U
  have hL (x) (hx : r x < 0) : mooreLinearization A w x =
      mooreLinearization A v x := by
    dsimp [v]
    simp only [mooreLinearization]
    rw [← quaternionHessianField_eq hΩ hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots U hx]
    exact heq x hx
  have hzero := moore_linearized_zero_continuous_lattice e lat hC hr
    (hw.add (hv.const_smul (-1 : ℝ)))
    (hwc.add ((OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)).const_smul (-1 : ℝ)))
    hrp (hwp.add (hU.2.smul (-1))) hbounded hA
    (by
      intro x hx
      rw [mooreLinearization_add_smul_at A (hw.contDiffAt (hΩ.mem_nhds hx))
        (hv.contDiffAt (hΩ.mem_nhds hx)), hL x hx]
      ring)
    hrL (by
      intro x hx
      have hb : v x = 0 := by
        dsimp [v]
        rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) hx.le]
        exact hU.1 ⟨x, hx.le⟩ (by simp only [Set.mem_ofPred_eq, hx, lt_self_iff_false,
          not_false_eq_true])
      simp only [hwzero x hx, hb, smul_zero, add_zero])
  intro x
  have hz := hzero x x.property
  change w x + (-1 : ℝ) * v x = 0 at hz
  dsimp [v] at hz
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] at hz
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_classical_eq_banach_jets
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hU : U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (w : CoordinateSpace n 4 → ℝ) (hw : ContDiff ℝ 2 w)
    (hwp : LatticePeriodic e lat w) (hwzero : ∀ x, r x = 0 → w x = 0)
    (heq : ∀ x (hx : r x < 0), mooreLinearization A w x =
      OAI.OLinearAlgebra.Moore.mooreDifferential n (A x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots U) ⟨x, hΩD hx⟩)) :
    (∀ x : {x | r x ≤ 0}, w x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
    (∀ x : {x | r x ≤ 0}, fderiv ℝ w x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
    (∀ x : {x | r x ≤ 0}, fderiv ℝ (fderiv ℝ w) x = OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x) := by
  have hvalue := moore_classical_eq_banach_value e lat hC hr hrp hbounded A hA hrL
    U hU w hw.contDiffOn hw.continuous.continuousOn hwp hwzero heq
  exact ⟨hvalue, OAI.Analysis.Normed.Function.Holder.C2Holder.classical_extension_derivatives
    (isOpen_lt hr.continuous continuous_const) hclosure U w hw hvalue⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1866

noncomputable section WrapFile0207
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def maximalShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℝ≥0∞ :=
  ⨆ ρ : Ioi (0 : ℝ), ‖dilatedShellCycles φ Λ ρ.val f x‖ₑ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_shellBlockMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    {r : ℝ} (hr : 0 < r) (f : SchwartzMap (Space n) ℂ) : Measurable (shellBlockMax φ Λ r f) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro ρ
  have hρ : 0 < ρ.val * r := mul_pos (by linarith [ρ.property.1]) hr
  have he : dilatedShellCycles φ Λ (ρ.val * r) f =
      fun x ↦ OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ (1 / (ρ.val * r)) f x (Λ / (ρ.val * r)) :=
    funext (dilatedShellCycles_eq_thinShellCycles φ Λ hρ.ne' f)
  rw [he]
  exact (continuous_thinShellCycles_space φ (1 / (ρ.val * r)) f (Λ / (ρ.val * r))).enorm.lowerSemicontinuous

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximalShellCycles_eq_iSup_blocks {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    maximalShellCycles φ Λ f x = ⨆ k : ℤ, shellBlockMax φ Λ ((2 : ℝ) ^ (-k)) f x := by
  apply le_antisymm
  · apply iSup_le
    intro ρ
    obtain ⟨j, hjlo, hjhi⟩ := exists_mem_Ico_zpow ρ.property (by norm_num : (1 : ℝ) < 2)
    have hjpos : 0 < (2 : ℝ) ^ j := by positivity
    have hq : ρ.val / (2 : ℝ) ^ j ∈ Icc (1 : ℝ) 2 := by
      constructor
      · apply (le_div_iff₀ hjpos).mpr
        simpa only [one_mul] using hjlo
      · apply (div_le_iff₀ hjpos).mpr
        have he : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
          rw [zpow_add₀ (by norm_num), zpow_one]
          ring
        exact (hjhi.trans_eq he).le
    have he : ρ.val = (ρ.val / (2 : ℝ) ^ j) * (2 : ℝ) ^ (-(-j)) := by
      simp only [neg_neg]
      exact (div_mul_cancel₀ _ hjpos.ne').symm
    conv_lhs => rw [he]
    exact le_iSup_of_le (-j) (le_iSup_of_le ⟨ρ.val / (2 : ℝ) ^ j, hq⟩ le_rfl)
  · apply iSup_le
    intro k
    apply iSup_le
    intro ρ
    have hp : 0 < ρ.val * (2 : ℝ) ^ (-k) := mul_pos (by linarith [ρ.property.1]) (by positivity)
    exact le_iSup_of_le ⟨ρ.val * (2 : ℝ) ^ (-k), hp⟩ le_rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_maximalShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) : Measurable (maximalShellCycles φ Λ f) := by
  have he : maximalShellCycles φ Λ f =
      fun x ↦ ⨆ k : ℤ, shellBlockMax φ Λ ((2 : ℝ) ^ (-k)) f x :=
    funext (maximalShellCycles_eq_iSup_blocks φ Λ f)
  rw [he]
  exact Measurable.iSup (fun k ↦ measurable_shellBlockMax φ Λ (by positivity) f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem shellBlockMax_annularProject {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (φ : SchwartzMap ℝ ℂ) (Λ r : ℝ) (f : SchwartzMap (Space n) ℂ)
    (hcut : ∀ ρ ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
      φ (Λ - (ρ * r) * ‖ξ‖) ≠ 0 → χ (h • ((2 * Real.pi) • ξ)) = 1) :
    shellBlockMax φ Λ r (annularProject χ h f) = shellBlockMax φ Λ r f := by
  funext x
  unfold shellBlockMax
  apply iSup_congr
  intro ρ
  rw [dilatedShellCycles_annularProject hχ hc hh φ Λ (ρ.val * r) f (hcut ρ.val ρ.property)]

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0207

noncomputable section WrapFile0209
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem shell_support_scaled_annulus {n : ℕ} (φ : SchwartzMap ℝ ℂ) (R : ℝ)
    (hR : ∀ t, φ t ≠ 0 → |t| ≤ R) {Λ r ρ : ℝ} (hΛ : 1 ≤ Λ) (hΛR : 2 * R ≤ Λ)
    (hr : 0 < r) (hρ : ρ ∈ Icc (1 : ℝ) 2) (ξ : Space n)
    (hξ : φ (Λ - (ρ * r) * ‖ξ‖) ≠ 0) :
    Real.pi / 2 ≤ ‖(Λ⁻¹ * r) • ((2 * Real.pi) • ξ)‖ ∧
      ‖(Λ⁻¹ * r) • ((2 * Real.pi) • ξ)‖ ≤ 4 * Real.pi := by
  have hΛ0 : 0 < Λ := by linarith
  have hphase : -R ≤ Λ - ρ * (r * ‖ξ‖) ∧ Λ - ρ * (r * ‖ξ‖) ≤ R := by
    simpa only [mul_assoc] using abs_le.mp (hR (Λ - (ρ * r) * ‖ξ‖) hξ)
  have hu : 0 ≤ r * ‖ξ‖ := mul_nonneg hr.le (norm_nonneg ξ)
  have hlo : Λ / 4 ≤ r * ‖ξ‖ := by
    nlinarith [mul_le_mul_of_nonneg_right hρ.2 hu]
  have hhi : r * ‖ξ‖ ≤ 2 * Λ := by
    nlinarith [mul_le_mul_of_nonneg_right hρ.1 hu]
  have he : ‖(Λ⁻¹ * r) • ((2 * Real.pi) • ξ)‖ = (2 * Real.pi * (r * ‖ξ‖)) / Λ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos (inv_pos.mpr hΛ0) hr), abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    ring
  rw [he]
  constructor
  · apply (le_div_iff₀ hΛ0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * Real.pi)]
  · apply (div_le_iff₀ hΛ0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 2 * Real.pi)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_maximalShellCycles (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) (φ : SchwartzMap ℝ ℂ) (hc : HasCompactSupport (φ : ℝ → ℂ))
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ Λ : ℝ, L ≤ Λ → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (maximalShellCycles φ Λ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (maximalShellCycles φ Λ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * Λ ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℝ)
  have hradius : ∀ t, φ t ≠ 0 → |t| ≤ R := by
    intro t ht
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR (subset_closure ht)
  obtain ⟨C₀, hC₀, hlocal⟩ := localSmoothing_dyadicShellMax_of_support hls hn φ R hradius hp hε
  obtain ⟨χ, hχ, hcχ, hzeroχ, honeχ, hbandχ⟩ := exists_annular_cutoff (n := n)
    (a := Real.pi / 4) (b := Real.pi / 2) (c := 4 * Real.pi) (d := 8 * Real.pi)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(5 : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (5 : ℤ) := by
    intro ξ hξ
    obtain ⟨hlo, hhi⟩ := hbandχ ξ hξ
    norm_num
    constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]
  obtain ⟨A, hA, hLP⟩ := littlewoodPaley_annular_projection_uniform_dilation_ge_two hχ hcχ (N := 5) hband hp
  refine ⟨C₀ * A, mul_pos hC₀ hA, max 1 (2 * R), le_max_left _ _, ?_⟩
  intro Λ hΛ f
  have hΛ1 : 1 ≤ Λ := (le_max_left _ _).trans hΛ
  have hΛR : 2 * R ≤ Λ := (le_max_right _ _).trans hΛ
  have hΛ0 : 0 < Λ := by linarith
  let Q (k : ℤ) : SchwartzMap (Space n) ℂ := annularProject χ (Λ⁻¹ * (2 : ℝ) ^ (-k)) f
  let T (k : ℤ) : Space n → ℝ≥0∞ := shellBlockMax φ Λ ((2 : ℝ) ^ (-k)) f
  have hQm (k : ℤ) : Measurable (Q k : Space n → ℂ) := (Q k).continuous.measurable
  have hTm (k : ℤ) : Measurable (T k) := measurable_shellBlockMax φ Λ (by positivity) f
  have hblock (k : ℤ) : eLpNorm (T k) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C₀ * Λ ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm (Q k) (ENNReal.ofReal p) volume := by
    have hk : 0 < (2 : ℝ) ^ (-k) := by positivity
    have hh : 0 < Λ⁻¹ * (2 : ℝ) ^ (-k) := mul_pos (inv_pos.mpr hΛ0) hk
    have hcut : ∀ ρ ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
        φ (Λ - (ρ * (2 : ℝ) ^ (-k)) * ‖ξ‖) ≠ 0 → χ ((Λ⁻¹ * (2 : ℝ) ^ (-k)) • ((2 * Real.pi) • ξ)) = 1 := by
      intro ρ hρ ξ hξ
      obtain ⟨hlo, hhi⟩ := shell_support_scaled_annulus φ R hradius hΛ1 hΛR hk hρ ξ hξ
      exact honeχ _ hlo hhi
    have he := shellBlockMax_annularProject hχ hcχ hh φ Λ ((2 : ℝ) ^ (-k)) f hcut
    have H := eLpNorm_shellBlockMax_bound φ Λ (fun g ↦ (hlocal Λ hΛ1 hΛR g).2) hk (Q k)
    change eLpNorm (shellBlockMax φ Λ ((2 : ℝ) ^ (-k)) (annularProject χ (Λ⁻¹ * (2 : ℝ) ^ (-k)) f)) _ _ ≤ _ at H
    rw [he] at H
    exact H
  have hsquare (s : Finset ℤ) :
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := hLP Λ⁻¹ (inv_pos.mpr hΛ0) s f
  have H := eLpNorm_iSup_le_from_square_function volume T (fun k ↦ (Q k : Space n → ℂ)) hTm hQm hp hblock hsquare
  have he : maximalShellCycles φ Λ f = fun x ↦ ⨆ k : ℤ, T k x :=
    funext (maximalShellCycles_eq_iSup_blocks φ Λ f)
  have Hfinal : eLpNorm (maximalShellCycles φ Λ f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C₀ * A * Λ ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
    rw [he]
    refine H.trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  exact ⟨Hfinal.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top), Hfinal⟩

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0209

noncomputable section WrapFile0213
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def radialPartitionCutoff : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def positiveDyadicPower (δ s : ℝ) : ℝ :=
  if 0 < s then s ^ δ * (radialPartitionCutoff s - radialPartitionCutoff (2 * s)) else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem positiveDyadicPower_zero_near (δ : ℝ) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    positiveDyadicPower δ s = 0 := by
  have h1 : radialPartitionCutoff s = 1 := radialPartitionCutoff.one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff] using
      hs.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have h2 : radialPartitionCutoff (2 * s) = 1 := radialPartitionCutoff.one_of_mem_closedBall (by
    simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  simp [positiveDyadicPower, h1, h2]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem positiveDyadicPower_zero_far (δ : ℝ) {s : ℝ} (hs : 2 ≤ |s|) :
    positiveDyadicPower δ s = 0 := by
  have h1 : radialPartitionCutoff s = 0 := radialPartitionCutoff.zero_of_le_dist (by
    simpa only [dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff] using hs)
  have h2 : radialPartitionCutoff (2 * s) = 0 := radialPartitionCutoff.zero_of_le_dist (by
    simp only [dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  simp [positiveDyadicPower, h1, h2]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_positiveDyadicPower (δ : ℝ) : ContDiff ℝ ∞ (positiveDyadicPower δ) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : 0 < s
  · have h : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ δ *
        (radialPartitionCutoff t - radialPartitionCutoff (2 * t))) s :=
      (Real.contDiffAt_rpow_const_of_ne hs.ne').mul
        (radialPartitionCutoff.contDiff.contDiffAt.sub
          (radialPartitionCutoff.contDiff.comp (contDiff_const.mul contDiff_id)).contDiffAt)
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with t ht
    change 0 < t at ht
    simp only [positiveDyadicPower, ite_eq_left ht]
  · have h : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)) s := contDiffAt_const
    apply h.congr_of_eventuallyEq
    by_cases hs' : s < 0
    · filter_upwards [Iio_mem_nhds hs'] with t ht
      change t < 0 at ht
      simp only [positiveDyadicPower, ite_eq_right (not_lt.mpr ht.le)]
    · have he : s = 0 := by linarith
      subst s
      filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      apply positiveDyadicPower_zero_near
      exact le_of_lt (by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using ht)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_positiveDyadicPower (δ : ℝ) : HasCompactSupport (positiveDyadicPower δ) := by
  apply (isCompact_closedBall (0 : ℝ) 2).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro s hs
  simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  by_contra h
  exact hs (positiveDyadicPower_zero_far δ (le_of_lt (lt_of_not_ge h)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_complexDyadicPower (δ : ℝ) :
    HasCompactSupport (fun s ↦ (positiveDyadicPower δ s : ℂ)) := by
  change IsCompact (tsupport (fun s ↦ (positiveDyadicPower δ s : ℂ)))
  have he : (Function.support (fun s ↦ (positiveDyadicPower δ s : ℂ))) =
      Function.support (positiveDyadicPower δ) := by
    ext s
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero]
  change IsCompact (closure (Function.support (fun s ↦ (positiveDyadicPower δ s : ℂ))))
  rw [he]
  exact hasCompactSupport_positiveDyadicPower δ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def dyadicPowerProfile (δ : ℝ) : SchwartzMap ℝ ℂ :=
  (hasCompactSupport_complexDyadicPower δ).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_positiveDyadicPower δ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadicPowerProfile_apply (δ s : ℝ) :
    dyadicPowerProfile δ s = (positiveDyadicPower δ s : ℂ) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_dyadicPowerProfile (δ : ℝ) :
    HasCompactSupport (dyadicPowerProfile δ : ℝ → ℂ) := by
  change HasCompactSupport (fun s ↦ (positiveDyadicPower δ s : ℂ))
  exact hasCompactSupport_complexDyadicPower δ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem positiveDyadicPower_support {δ s : ℝ} (hs : positiveDyadicPower δ s ≠ 0) :
    1 / 2 < s ∧ s < 2 := by
  have hpos : 0 < s := by
    by_contra h
    exact hs (by simp [positiveDyadicPower, h])
  constructor
  · by_contra h
    exact hs (positiveDyadicPower_zero_near δ (by rw [abs_of_pos hpos]; linarith))
  · by_contra h
    exact hs (positiveDyadicPower_zero_far δ (by rw [abs_of_pos hpos]; linarith))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadicPower_term (δ : ℝ) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    ((2 : ℝ) ^ j) ^ (-δ) * positiveDyadicPower δ ((2 : ℝ) ^ j * s) =
      s ^ δ * (radialPartitionCutoff ((2 : ℝ) ^ j * s) -
        radialPartitionCutoff ((2 : ℝ) ^ (j + 1) * s)) := by
  have hj : 0 < (2 : ℝ) ^ j := by positivity
  rw [positiveDyadicPower, ite_eq_left (mul_pos hj hs), Real.mul_rpow hj.le hs.le]
  have he : 2 * ((2 : ℝ) ^ j * s) = (2 : ℝ) ^ (j + 1) * s := by rw [pow_succ]; ring
  rw [he]
  calc
    _ = (((2 : ℝ) ^ j) ^ (-δ) * ((2 : ℝ) ^ j) ^ δ) *
        (s ^ δ * (radialPartitionCutoff ((2 : ℝ) ^ j * s) -
          radialPartitionCutoff ((2 : ℝ) ^ (j + 1) * s))) := by ring
    _ = _ := by rw [← Real.rpow_add hj, neg_add_cancel, Real.rpow_zero, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadicPower_partial_sum (δ : ℝ) {s : ℝ} (hs : 0 < s) (J N : ℕ) :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) * positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s) =
      s ^ δ * (radialPartitionCutoff ((2 : ℝ) ^ J * s) -
        radialPartitionCutoff ((2 : ℝ) ^ (J + N) * s)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, dyadicPower_term δ hs]
    rw [show J + (N + 1) = J + N + 1 by omega]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasSum_dyadicPower_positive (δ : ℝ) {s : ℝ} (hs : 0 < s) (J : ℕ) :
    HasSum (fun j : ℕ ↦ ((2 : ℝ) ^ (J + j)) ^ (-δ) *
      positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s))
      (s ^ δ * radialPartitionCutoff ((2 : ℝ) ^ J * s)) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / s) (by norm_num : (1 : ℝ) < 2)
  have hlarge (j : ℕ) (hj : N ≤ j) : 2 ≤ (2 : ℝ) ^ (J + j) * s := by
    have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (J + j) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hNs : 2 < (2 : ℝ) ^ N * s := (div_lt_iff₀ hs).mp hN
    exact le_of_lt (lt_of_lt_of_le hNs (mul_le_mul_of_nonneg_right hpow hs.le))
  have htail (j : ℕ) (hj : j ∉ Finset.range N) :
      ((2 : ℝ) ^ (J + j)) ^ (-δ) * positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s) = 0 := by
    have hpos : 0 < (2 : ℝ) ^ (J + j) * s := mul_pos (by positivity) hs
    rw [positiveDyadicPower_zero_far δ (by
      rw [abs_of_pos hpos]
      exact hlarge j (by simpa only [Finset.mem_range, not_lt] using hj)), mul_zero]
  have H : HasSum (fun j : ℕ ↦ ((2 : ℝ) ^ (J + j)) ^ (-δ) *
      positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s))
      (∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) *
        positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s)) :=
    hasSum_sum_of_ne_finset_zero htail
  rw [dyadicPower_partial_sum δ hs J N] at H
  have hz : radialPartitionCutoff ((2 : ℝ) ^ (J + N) * s) = 0 :=
    radialPartitionCutoff.zero_of_le_dist (by
      simpa only [dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff] using
        (hlarge N le_rfl).trans (le_abs_self _))
  simpa only [hz, sub_zero] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasSum_dyadicPower {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (J : ℕ) :
    HasSum (fun j : ℕ ↦ ((2 : ℝ) ^ (J + j)) ^ (-δ) *
      positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s))
      ((max s 0) ^ δ * radialPartitionCutoff ((2 : ℝ) ^ J * s)) := by
  by_cases hs : 0 < s
  · simpa only [max_eq_left hs.le] using hasSum_dyadicPower_positive δ hs J
  · have hs' : s ≤ 0 := le_of_not_gt hs
    have he (j : ℕ) : positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s) = 0 := by
      have hn : (2 : ℝ) ^ (J + j) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs'
      simp only [positiveDyadicPower, ite_eq_right (not_lt.mpr hn)]
    simp only [he, mul_zero, max_eq_right hs', Real.zero_rpow hδ.ne', zero_mul]
    exact hasSum_zero

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadicPower_partial_sum_all {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (J N : ℕ) :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) * positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s) =
      (max s 0) ^ δ * (radialPartitionCutoff ((2 : ℝ) ^ J * s) -
        radialPartitionCutoff ((2 : ℝ) ^ (J + N) * s)) := by
  by_cases hs : 0 < s
  · simpa only [max_eq_left hs.le] using dyadicPower_partial_sum δ hs J N
  · have hs' : s ≤ 0 := le_of_not_gt hs
    have he (j : ℕ) : positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s) = 0 := by
      have hn : (2 : ℝ) ^ (J + j) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs'
      simp only [positiveDyadicPower, ite_eq_right (not_lt.mpr hn)]
    simp only [he, mul_zero, Finset.sum_const_zero, max_eq_right hs', Real.zero_rpow hδ.ne', zero_mul]

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0213

noncomputable section WrapFile0214
open OAI.Analysis.Fourier.Wave

open Set Metric Filter MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_bochnerRieszSymbol_unit {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {ξ : Space n} (hξ : ‖ξ‖ ≠ 1) :
    ContDiffAt ℝ ∞ (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1) ξ := by
  rcases lt_or_gt_of_ne hξ with hin | hout
  · have hbase : (1 : ℝ) - ‖ξ‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg ξ]
    have H : ContDiffAt ℝ ∞ (fun y : Space n ↦ (1 - ‖y‖ ^ 2) ^ δ) ξ :=
      (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).rpow_const_of_ne hbase
    apply H.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hin] with y hy
    change ‖y‖ < 1 at hy
    have hb : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, max_eq_left hb]
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ => (1 : ℝ)) continuous_norm).mem_nhds hout] with y hy
    change 1 < ‖y‖ at hy
    have hb : 1 - ‖y‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg y]
    simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, max_eq_right hb, Real.zero_rpow hδ.ne']

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def brInteriorReal {n : ℕ} (δ : ℝ) (J : ℕ) (ξ : Space n) : ℝ :=
  OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ * (1 - radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem two_pow_ge_four {J : ℕ} (hJ : 2 ≤ J) : (4 : ℝ) ≤ 2 ^ J := by
  calc
    (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hJ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_brInteriorReal {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) : ContDiff ℝ ∞ (brInteriorReal (n := n) δ J) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hzero : ξ = 0
  · subst ξ
    have H := contDiffAt_bochnerRieszSymbol_unit (n := n) hδ (ξ := 0) (by simp)
    apply H.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : Space n) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    have hy' : ‖y‖ < 1 / 2 := by simpa only [mem_ball, dist_zero_right] using hy
    have harg : 2 ≤ (2 : ℝ) ^ J * (1 - ‖y‖) := by
      nlinarith [two_pow_ge_four hJ, norm_nonneg y]
    have hz : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖y‖)) = 0 :=
      radialPartitionCutoff.zero_of_le_dist (by
        simpa only [radialPartitionCutoff, dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ J * (1 - ‖y‖))] using harg)
    simp only [brInteriorReal, hz, sub_zero, mul_one]
  · by_cases hunit : ‖ξ‖ = 1
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hcont : Continuous (fun y : Space n ↦ |(2 : ℝ) ^ J * (1 - ‖y‖)|) := by fun_prop
      have hlt : |(2 : ℝ) ^ J * (1 - ‖ξ‖)| < 1 := by simp [hunit]
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hlt] with y hy
      change |(2 : ℝ) ^ J * (1 - ‖y‖)| < 1 at hy
      have ho : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖y‖)) = 1 :=
        radialPartitionCutoff.one_of_mem_closedBall (by
          simpa only [radialPartitionCutoff, mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hy.le)
      simp only [brInteriorReal, ho, sub_self, mul_zero]
    · exact (contDiffAt_bochnerRieszSymbol_unit hδ hunit).mul
        (contDiffAt_const.sub (radialPartitionCutoff.contDiff.contDiffAt.comp ξ
          (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_norm ℝ hzero)))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_brInteriorReal {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (J : ℕ) :
    HasCompactSupport (brInteriorReal (n := n) δ J) := by
  apply (isCompact_closedBall (0 : Space n) 1).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro ξ hξ
  simp only [mem_closedBall, dist_zero_right]
  by_contra h
  have hn : 1 < ‖ξ‖ := lt_of_not_ge h
  have hb : 1 - ‖ξ‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg ξ]
  exact hξ (by simp only [brInteriorReal, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, max_eq_right hb,
    Real.zero_rpow hδ.ne', zero_mul])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def brExteriorSymbol {n : ℕ} (δ : ℝ) (χ : Space n → ℂ) (ξ : Space n) : ℂ :=
  χ ξ * ((1 + ‖ξ‖) ^ δ : ℝ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_brExteriorSymbol {n : ℕ} (δ : ℝ) {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hzero : (0 : Space n) ∉ tsupport χ) :
    ContDiff ℝ ∞ (brExteriorSymbol δ χ) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hs : ξ ∈ tsupport χ
  · have hξ : ξ ≠ 0 := by intro h; subst ξ; exact hzero hs
    have hpos : 0 < 1 + ‖ξ‖ := by positivity
    exact hχ.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((contDiffAt_const.add (contDiffAt_norm ℝ hξ)).rpow_const_of_ne hpos.ne'))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
    simp only [brExteriorSymbol, hy, Pi.zero_apply, zero_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_brExteriorSymbol {n : ℕ} (δ : ℝ) {χ : Space n → ℂ}
    (hc : HasCompactSupport χ) : HasCompactSupport (brExteriorSymbol δ χ) := hc.mul_right

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialCutoff_support_annulus {n : ℕ} {J : ℕ} (hJ : 2 ≤ J) {ξ : Space n}
    (hξ : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)) ≠ 0) :
    1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 := by
  have hm : (2 : ℝ) ^ J * (1 - ‖ξ‖) ∈ Function.support radialPartitionCutoff := hξ
  rw [radialPartitionCutoff.support_eq] at hm
  have ha : |(2 : ℝ) ^ J * (1 - ‖ξ‖)| < 2 := by
    simpa only [radialPartitionCutoff, mem_ball, dist_zero_right, Real.norm_eq_abs] using hm
  have hs := abs_lt.mp ha
  have hpow := two_pow_ge_four hJ
  constructor <;> nlinarith [norm_nonneg ξ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszSymbol_unit_factor {n : ℕ} (δ : ℝ) (ξ : Space n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ = (1 + ‖ξ‖) ^ δ * (max (1 - ‖ξ‖) 0) ^ δ := by
  have hbase : max (1 - ‖ξ‖ ^ 2) 0 = (1 + ‖ξ‖) * max (1 - ‖ξ‖) 0 := by
    by_cases h : ‖ξ‖ ≤ 1
    · rw [max_eq_left (by nlinarith [norm_nonneg ξ]), max_eq_left (by linarith)]
      ring
    · have hn : 1 < ‖ξ‖ := lt_of_not_ge h
      rw [max_eq_right (by nlinarith [norm_nonneg ξ]), max_eq_right (by linarith), mul_zero]
  simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, hbase]
  exact Real.mul_rpow (by positivity) (le_max_right _ _)

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0214

noncomputable section WrapFile0216
open OAI.Analysis.Fourier.Wave

open Set Metric Filter MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exterior_times_radial_cutoff {n : ℕ} (δ : ℝ) {J : ℕ} (hJ : 2 ≤ J)
    {χ : Space n → ℂ} (hχ : ∀ ξ, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 → χ ξ = 1) (ξ : Space n) :
    brExteriorSymbol δ χ ξ * (((max (1 - ‖ξ‖) 0) ^ δ *
      radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖))) : ℝ) =
      ((OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ * radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖))) : ℝ) := by
  by_cases hz : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)) = 0
  · simp only [hz, mul_zero, Complex.ofReal_zero]
  · obtain ⟨hlo, hhi⟩ := radialCutoff_support_annulus hJ hz
    rw [brExteriorSymbol, hχ ξ hlo hhi, one_mul, bochnerRieszSymbol_unit_factor]
    simp only [Complex.ofReal_mul]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasSum_bochnerRiesz_symbol_shells {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {J : ℕ} (hJ : 2 ≤ J)
    {χ : Space n → ℂ} (hχ : ∀ ξ, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 → χ ξ = 1) (ξ : Space n) :
    HasSum (fun j : ℕ ↦ Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brExteriorSymbol δ χ ξ *
      dyadicPowerProfile δ ((2 : ℝ) ^ (J + j) * (1 - ‖ξ‖)))
      ((OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ) - (brInteriorReal δ J ξ : ℂ)) := by
  have H := (Complex.hasSum_ofReal.mpr (hasSum_dyadicPower hδ (1 - ‖ξ‖) J)).mul_left
    (brExteriorSymbol δ χ ξ)
  have he : brExteriorSymbol δ χ ξ *
      (((max (1 - ‖ξ‖) 0) ^ δ * radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖))) : ℝ) =
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ) - (brInteriorReal δ J ξ : ℂ) := by
    rw [exterior_times_radial_cutoff δ hJ hχ, brInteriorReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [he] at H
  convert H using 1
  ext j
  rw [dyadicPowerProfile_apply, Complex.ofReal_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_symbol_finite_partition {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) {χ : Space n → ℂ}
    (hχ : ∀ ξ, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 → χ ξ = 1) (N : ℕ) (ξ : Space n) :
    (brInteriorReal δ J ξ : ℂ) +
      ∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brExteriorSymbol δ χ ξ *
        dyadicPowerProfile δ ((2 : ℝ) ^ (J + j) * (1 - ‖ξ‖)) =
      (brInteriorReal δ (J + N) ξ : ℂ) := by
  have hs : (∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brExteriorSymbol δ χ ξ *
        dyadicPowerProfile δ ((2 : ℝ) ^ (J + j) * (1 - ‖ξ‖))) =
      brExteriorSymbol δ χ ξ *
        ((∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) *
          positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * (1 - ‖ξ‖))) : ℝ) := by
    simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_mul, dyadicPowerProfile_apply]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hs, dyadicPower_partial_sum_all hδ]
  rw [mul_sub, Complex.ofReal_sub, mul_sub]
  rw [exterior_times_radial_cutoff δ hJ hχ,
    exterior_times_radial_cutoff δ (show 2 ≤ J + N by omega) hχ]
  simp only [brInteriorReal, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0216

noncomputable section WrapFile0215
open OAI.Analysis.Fourier.Wave

open Set Metric Filter MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszSymbol_unit_mem_Icc {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (ξ : Space n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ ∈ Icc (0 : ℝ) 1 := by
  simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, mem_Icc]
  have h0 : 0 ≤ max (1 - ‖ξ‖ ^ 2) 0 := le_max_right _ _
  have h1 : max (1 - ‖ξ‖ ^ 2) 0 ≤ 1 := max_le (by nlinarith [sq_nonneg ‖ξ‖]) (by norm_num)
  exact ⟨Real.rpow_nonneg h0 _, Real.rpow_le_one h0 h1 hδ⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem brInteriorReal_mem_Icc {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (J : ℕ) (ξ : Space n) :
    brInteriorReal δ J ξ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := bochnerRieszSymbol_unit_mem_Icc hδ ξ
  have hc0 : 0 ≤ radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)) := radialPartitionCutoff.nonneg
  have hc1 : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)) ≤ 1 := radialPartitionCutoff.le_one
  constructor
  · exact mul_nonneg h0 (sub_nonneg.mpr hc1)
  · dsimp only [brInteriorReal]
    nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_brInteriorReal_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (J : ℕ) (ξ : Space n) :
    ∀ᶠ N : ℕ in atTop, brInteriorReal δ (J + N) ξ = OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ := by
  by_cases hunit : ‖ξ‖ = 1
  · exact Eventually.of_forall (fun N ↦ by
      simp only [brInteriorReal, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, hunit, one_pow, sub_self,
        max_self, Real.zero_rpow hδ.ne', zero_mul])
  · have hs : 0 < |1 - ‖ξ‖| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hunit))
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 / |1 - ‖ξ‖|) (by norm_num : (1 : ℝ) < 2)
    filter_upwards [eventually_ge_atTop M] with N hN
    have hpow : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (J + N) := pow_le_pow_right₀ (by norm_num) (by omega)
    have harg : 2 ≤ |(2 : ℝ) ^ (J + N) * (1 - ‖ξ‖)| := by
      rw [abs_mul, abs_of_pos (pow_pos (by norm_num) _)]
      exact ((div_lt_iff₀ hs).mp hM).le.trans (mul_le_mul_of_nonneg_right hpow hs.le)
    have hz : radialPartitionCutoff ((2 : ℝ) ^ (J + N) * (1 - ‖ξ‖)) = 0 :=
      radialPartitionCutoff.zero_of_le_dist (by
        simpa only [radialPartitionCutoff, dist_zero_right, Real.norm_eq_abs] using harg)
    simp only [brInteriorReal, hz, sub_zero, mul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_brInteriorReal {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (J : ℕ) (ξ : Space n) :
    Tendsto (fun N : ℕ ↦ brInteriorReal δ (J + N) ξ) atTop (𝓝 (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_brInteriorReal_eq hδ J ξ] with N hN
  exact hN.symm

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0215

noncomputable section WrapFile0219
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_geometric_shift_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (J N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ (J + j) ≤ (1 - q)⁻¹ := by
  have hpow : ∀ j : ℕ, q ^ j ≤ 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      nlinarith [pow_nonneg hq0 j]
  have hgeom : ∀ k : ℕ, (1 - q) * (∑ j ∈ Finset.range k, q ^ j) = 1 - q ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith
  have hb : (∑ j ∈ Finset.range N, q ^ j) ≤ (1 - q)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
    nlinarith [hgeom N, pow_nonneg hq0 N]
  apply le_trans _ hb
  apply Finset.sum_le_sum
  intro j hj
  rw [pow_add]
  nlinarith [pow_nonneg hq0 j, hpow J]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadic_rpow_product {δ σ : ℝ} (j : ℕ) :
    ((2 : ℝ) ^ j) ^ (-δ) * ((2 : ℝ) ^ j) ^ σ = ((2 : ℝ) ^ (σ - δ)) ^ j := by
  rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast_mul (by norm_num),
    show (j : ℝ) * (-δ + σ) = (σ - δ) * j by ring,
    Real.rpow_mul_natCast (by norm_num)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_dyadic_rpow_product_le {δ σ : ℝ} (h : σ < δ) (J N : ℕ) :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) * ((2 : ℝ) ^ (J + j)) ^ σ ≤
      (1 - (2 : ℝ) ^ (σ - δ))⁻¹ := by
  simp_rw [dyadic_rpow_product]
  exact sum_geometric_shift_le (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)) J N

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadic_rpow_sum_constant_pos {δ σ : ℝ} (h : σ < δ) :
    0 < (1 - (2 : ℝ) ^ (σ - δ))⁻¹ :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0219

noncomputable section WrapFile0118
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_fourierInv_bounded_symbols {n : ℕ} {m : ℕ → Space n → ℂ} {mlimit g : Space n → ℂ}
    (hm : ∀ j, AEStronglyMeasurable (m j) volume) {C : ℝ}
    (hb : ∀ j ξ, ‖m j ξ‖ ≤ C) (hg : Integrable g)
    (hl : ∀ ξ, Tendsto (fun j ↦ m j ξ) atTop (𝓝 (mlimit ξ))) (x : Space n) :
    Tendsto (fun j ↦ 𝓕⁻ (fun ξ ↦ m j ξ * g ξ) x) atTop
      (𝓝 (𝓕⁻ (fun ξ ↦ mlimit ξ * g ξ) x)) := by
  simp only [OAI.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul]
  apply tendsto_integral_of_dominated_convergence (fun ξ ↦ C * ‖g ξ‖)
  · intro j
    exact (OAI.Analysis.Fourier.SquareFunction.continuous_spatialPhase x).aestronglyMeasurable.smul ((hm j).mul hg.aestronglyMeasurable)
  · exact hg.norm.const_mul C
  · intro j
    exact Eventually.of_forall (fun ξ ↦ by
      simpa only [norm_smul, OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase, one_mul, norm_mul] using
        mul_le_mul_of_nonneg_right (hb j ξ) (norm_nonneg (g ξ)))
  · exact Eventually.of_forall (fun ξ ↦ tendsto_const_nhds.smul ((hl ξ).mul tendsto_const_nhds))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_le_of_tendsto_pointwise {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : ℕ → X → ℂ} {g : X → ℂ} (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hg : AEStronglyMeasurable g μ) (hlim : ∀ x, Tendsto (fun j ↦ f j x) atTop (𝓝 (g x)))
    {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (hb : ∀ j, eLpNorm (f j) (ENNReal.ofReal p) μ ≤ B) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ B := by
  have he (j : ℕ) : (∫⁻ x, ‖f j x‖ₑ ^ p ∂μ) ≤ B ^ p := by
    rw [← eLpNorm_rpow_eq_lintegral hp (hf j)]
    exact ENNReal.rpow_le_rpow (hb j) hp.le
  have H : (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ≤ B ^ p := by
    calc
      _ = ∫⁻ x, liminf (fun j ↦ ‖f j x‖ₑ ^ p) atTop ∂μ := by
        apply lintegral_congr
        intro x
        have ht : Tendsto (fun j ↦ ‖f j x‖ₑ ^ p) atTop (𝓝 (‖g x‖ₑ ^ p)) :=
          ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
            (continuous_enorm.continuousAt.tendsto.comp (hlim x))
        exact ht.liminf_eq.symm
      _ ≤ liminf (fun j ↦ ∫⁻ x, ‖f j x‖ₑ ^ p ∂μ) atTop :=
        lintegral_liminf_le' (fun j ↦ (hf j).enorm.pow_const p)
      _ ≤ B ^ p := liminf_le_of_frequently_le (Frequently.of_forall he)
  rw [← eLpNorm_rpow_eq_lintegral hp hg] at H
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp))
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0118

noncomputable section WrapFile0124
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_le_of_enorm_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {B : ℝ≥0∞} (hB : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ B) :
    eLpNorm f (ENNReal.ofReal q) μ ≤
      B ^ ((q - p) / q) * eLpNorm f (ENNReal.ofReal p) μ ^ (p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have hdiff : 0 ≤ q - p := sub_nonneg.mpr hpq
  have H : eLpNorm f (ENNReal.ofReal q) μ ^ q ≤
      B ^ (q - p) * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq hf, OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hf,
      ← lintegral_const_mul'' _ (hf.enorm.pow_const p)]
    apply lintegral_mono_ae
    filter_upwards [hB] with x hx
    calc
      ‖f x‖ₑ ^ q = ‖f x‖ₑ ^ (q - p) * ‖f x‖ₑ ^ p := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hdiff hp.le]
        congr 1
        ring
      _ ≤ B ^ (q - p) * ‖f x‖ₑ ^ p := by
        exact mul_le_mul (ENNReal.rpow_le_rpow hx hdiff) le_rfl zero_le zero_le
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hq))
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hq)),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at H'
  simpa only [div_eq_mul_inv, one_mul] using H'

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0124

noncomputable section WrapFile0125
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def amplitudeLow {X : Type*} (f : X → ℂ) (t : ℝ) : X → ℂ :=
  {x | ‖f x‖ ≤ t}.indicator f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def amplitudeHigh {X : Type*} (f : X → ℂ) (t : ℝ) : X → ℂ :=
  {x | t < ‖f x‖}.indicator f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem amplitudeHigh_add_low {X : Type*} (f : X → ℂ) (t : ℝ) :
    (fun x ↦ amplitudeHigh f t x + amplitudeLow f t x) = f := by
  funext x
  by_cases hx : ‖f x‖ ≤ t
  · simp [amplitudeHigh, amplitudeLow, hx, not_lt.mpr hx]
  · simp [amplitudeHigh, amplitudeLow, hx, lt_of_not_ge hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_amplitudeLow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ) (t : ℝ) :
    Integrable (amplitudeLow f t) μ :=
  hf1.indicator (measurableSet_le hf.norm measurable_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_amplitudeHigh {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ) (t : ℝ) :
    Integrable (amplitudeHigh f t) μ :=
  hf1.indicator (measurableSet_lt measurable_const hf.norm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_amplitudeLow_le {X : Type*} (f : X → ℂ) {t : ℝ} (_ : 0 ≤ t) (x : X) :
    ‖amplitudeLow f t x‖ₑ ≤ ENNReal.ofReal t := by
  by_cases hx : ‖f x‖ ≤ t
  · simpa [amplitudeLow, hx, ← ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  · simp [amplitudeLow, hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_amplitudeLow_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (amplitudeLow f t) 2 μ := by
  have hlow := integrable_amplitudeLow hf hf1 t
  have H := eLpNorm_le_of_enorm_bound μ hlow.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
    (Filter.Eventually.of_forall (enorm_amplitudeLow_le f ht))
  norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at H
  apply H.trans_lt
  apply ENNReal.mul_lt_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (memLp_one_iff_integrable.mpr hlow).eLpNorm_ne_top

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_amplitudeHigh {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) :
    (∫⁻ x, ‖amplitudeHigh f t x‖ₑ ∂μ) = ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ∂μ := by
  rw [← lintegral_indicator (measurableSet_lt measurable_const hf.norm)]
  congr 1
  funext x
  by_cases hx : t < ‖f x‖ <;> simp [amplitudeHigh, hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_amplitudeLow_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) :
    (∫⁻ x, ‖amplitudeLow f t x‖ₑ ^ (2 : ℝ) ∂μ) =
      ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [← lintegral_indicator (measurableSet_le hf.norm measurable_const)]
  congr 1
  funext x
  by_cases hx : ‖f x‖ ≤ t <;> simp [amplitudeLow, hx]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0125

noncomputable section WrapFile0261
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measure_norm_gt_le_moment {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) {g : Y → ℂ} (hg : Measurable g)
    {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    ν {y | t < ‖g y‖} ≤ (∫⁻ y, ‖g y‖ₑ ^ p ∂ν) / ENNReal.ofReal t ^ p := by
  have hsubset : {y | t < ‖g y‖} ⊆ {y | ENNReal.ofReal t ^ p ≤ ‖g y‖ₑ ^ p} := by
    intro y hy
    apply ENNReal.rpow_le_rpow _ hp.le
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hy.le
  exact (measure_mono hsubset).trans (meas_ge_le_lintegral_div
    (hg.enorm.pow_const p).aemeasurable (by positivity)
    (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top))

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0261
