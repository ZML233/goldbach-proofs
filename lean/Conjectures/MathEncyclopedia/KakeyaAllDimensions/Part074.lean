import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part056
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part058
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part061
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part062
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part063
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part065

noncomputable section WrapFile1668
open Set Filter Module Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coefficientFirstNormedGroup : NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coefficientFirstNormedSpace : NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coefficientSecondNormedGroup : NormedAddCommGroup
    (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coefficientSecondNormedSpace : NormedSpace ℝ
    (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_composition_approximation
    (Φ : Matrix (Fin n) (Fin n) (Quaternion ℝ) → G) (hΦ : ContDiff ℝ 1 Φ)
    (u : ℕ → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hf : ContDiff ℝ 2 f) {K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hK : IsCompact K)
    (hc : TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j)))
      (fderiv ℝ (fderiv ℝ f)) atTop K)
    {B α : ℝ} (hB : 0 ≤ B)
    (hu : ∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (u j)) x‖ ≤ B)
    (hh : ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖fderiv ℝ (fderiv ℝ (u j)) x-fderiv ℝ (fderiv ℝ (u j)) y‖ ≤ B*dist x y^α) :
    TendstoUniformlyOn (fun j x ↦ Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
      (fun x ↦ Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop K ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ K → ‖Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
      (∀ j x, x ∈ K → ∀ y, y ∈ K →
        ‖Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖
          ≤ C*dist x y^α) := by
  let J := OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM (m := n) OAI.Analysis.Calculus.Quaternion.fourSlots
  have hfD : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).continuous_fderiv one_ne_zero
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hfD.continuousOn
  have huR j x (hx : x ∈ K) : ‖fderiv ℝ (fderiv ℝ (u j)) x‖ ≤ max B M :=
    (hu j x hx).trans (le_max_left _ _)
  have hfR x (hx : x ∈ K) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ max B M :=
    (hM x hx).trans (le_max_right _ _)
  exact smooth_composition_uniform_holder (Φ ∘ J) (hΦ.comp J.contDiff)
    (fun j ↦ fderiv ℝ (fderiv ℝ (u j))) (fderiv ℝ (fderiv ℝ f)) hc
    (hB.trans (le_max_left _ _)) hB huR hfR hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_quaternionHessian_smooth
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hD₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := hD.fderiv_right (by simp)
  exact (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM (m := n) OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff.comp hD₂

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_smooth_cofactor_approximation
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : ℕ → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ,
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) ∧
      (∀ j, ContDiff ℝ ∞ (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))) ∧
      (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))) ∧
      (∀ j x q, (∑ p, fderiv ℝ (fun y ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0) ∧
      ∀ K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), IsCompact K →
        TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
          (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop K ∧
        TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
          (fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop K ∧
        ∃ C : ℝ, 0 < C ∧
          (∀ j x, x ∈ K → ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
          (∀ j x, x ∈ K → ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
              OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
              OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) := by
  obtain ⟨u,hu,hup,hdata⟩ := exists_fourSlot_periodic_smooth_potential_approximation e b f hf hfp hα hα1
  refine ⟨u,hu,hup,?_,?_,?_,?_⟩
  · intro j
    exact (OAI.Analysis.PDE.Dirichlet.contDiff_mooreRealMatrix n ∞).comp (contDiff_quaternionHessian_smooth (hu j))
  · intro j
    exact ((hup j).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp OAI.Analysis.PDE.Dirichlet.mooreRealMatrix
  · intro j x q
    exact OAI.Analysis.PDE.Dirichlet.mooreRealMatrix_divergence ((hu j).of_le (by simp)) x q
  · intro K hK
    obtain ⟨_,_,hc,B,hB,_,_,hBD,hBH⟩ := hdata K hK
    obtain ⟨hcM,M,hM,hMB,hMH⟩ := quaternionHessian_composition_approximation
      OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.contDiff_mooreRealMatrix n 1) u f (hf.of_le (by norm_num)) hK hc hB.le hBD hBH
    obtain ⟨hcA,A,hA,hAB,hAH⟩ := quaternionHessian_composition_approximation
      OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1) u f (hf.of_le (by norm_num)) hK hc hB.le hBD hBH
    refine ⟨hcM,hcA,M+A,by positivity,?_,?_,?_,?_⟩
    · exact fun j x hx ↦ (hMB j x hx).trans (by linarith)
    · exact fun j x hx ↦ (hAB j x hx).trans (by linarith)
    · intro j x hx y hy
      exact (hMH j x hx y hy).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
    · intro j x hx y hy
      exact (hAH j x hx y hy).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile1668

noncomputable section WrapFile1669
open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_positive_cofactor_lower {n : ℕ} (hn : 1 ≤ n)
    {K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hK : IsCompact K)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f)
    (hpos : ∀ x ∈ K, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ K, ∀ v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4,
      lam*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) v) := by
  by_cases hne : K.Nonempty
  · have hA : Continuous (fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) :=
      (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1).continuous.comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hf).continuous
    apply OAI.Analysis.PDE.Dirichlet.uniform_positive_quadratic_lower hK hne (OAI.Analysis.PDE.Dirichlet.fourSlot_unitSphere_nonempty hn)
      (fun x v ↦ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) v))
    · exact (continuous_snd.inner ((hA.comp continuous_fst).clm_apply continuous_snd)).continuousOn
    · intro x hx v hv
      rw [OAI.Analysis.PDE.Dirichlet.detRealOperator_symbol_eq_log _ (hpos x hx)]
      exact mul_pos (OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef _ (hpos x hx))
        (OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol_pos _ (hpos x hx) v hv)
    · intro x hx t v
      simp only [map_smul,inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial]
      ring
  · exact ⟨1,zero_lt_one,fun x hx ↦ (hne ⟨x,hx⟩).elim⟩

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile1669

noncomputable section WrapFile1671
open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.Calculus.Coefficients

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem toEuclideanCLM_mooreRealMatrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (mooreRealMatrix A) =
      detRealOperator A := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro w
  simpa only [Matrix.inner_toEuclideanCLM,star_trivial] using mooreRealMatrix_bilinear A w v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_toEuclideanCLM_mooreRealMatrix (n : ℕ) (q : ℕ∞ω) :
    ContDiff ℝ q (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
      Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (mooreRealMatrix A)) := by
  simpa only [toEuclideanCLM_mooreRealMatrix] using contDiff_detRealOperator n q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_smooth_mooreCoefficient {n : ℕ}
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun x ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
      (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))) :=
  (contDiff_toEuclideanCLM_mooreRealMatrix n ∞).comp (OAI.Analysis.Calculus.Coefficients.contDiff_quaternionHessian_smooth hψ)

variable {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticePeriodic.mooreCoefficient
    {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : LatticePeriodic e b ψ) :
    LatticePeriodic e b (fun x ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
      (mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))) :=
  (hψ.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp
    (fun A ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (mooreRealMatrix A))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_mooreCoefficient_elliptic_neighborhood
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : CoordinateSpace n 4 → ℝ}
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψp : LatticePeriodic e b ψ)
    (hpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ O : Set (CoordinateSpace n 4), ∃ lam : ℝ,
      IsOpen O ∧ {x | r x ≤ 0} ⊆ O ∧ 0 < lam ∧
      ∀ x ∈ O, ∀ v : CoordinateSpace n 4,
        lam*‖v‖^2 ≤ inner ℝ v
          (Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
            (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) v) := by
  let A := fun x ↦ detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
  let S := latticeSublevelCell e b K r
  have hS : IsCompact S := isCompact_latticeSublevelCell e b hK hr
  have hAc : Continuous A :=
    (contDiff_detRealOperator n ∞).continuous.comp (OAI.Analysis.Calculus.Coefficients.contDiff_quaternionHessian_smooth hψ).continuous
  have hAp : LatticePeriodic e b A := (hψp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp detRealOperator
  obtain ⟨lam,hlam,hell⟩ := OAI.Analysis.Calculus.Coefficients.compact_positive_cofactor_lower hn hS ψ (hψ.of_le (by simp))
    (fun x hx ↦ hpos x hx.2)
  have hc : TendstoUniformlyOn (fun _ : ℕ ↦ A) A atTop (cthickening 1 S) := by
    refine (Metric.tendstoUniformlyOn_iff (α := CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4)).mpr ?_
    intro ε hε
    exact Eventually.of_forall (fun j x hx ↦ by simpa using hε)
  obtain ⟨O,hO,hDO,N,hN⟩ := OAI.Analysis.Calculus.Coefficients.periodic_elliptic_neighborhood e b A hAc (fun _ : ℕ ↦ A)
    (fun _ ↦ hAp) hS (fun x (hx : x ∈ {y | r y ≤ 0}) ↦ latticeRepresentative_mem_sublevelCell e b hrp hbounded hx)
    hc hlam hell
  refine ⟨O,lam/2,hO,hDO,by positivity,?_⟩
  intro x hx v
  simpa only [toEuclideanCLM_mooreRealMatrix] using hN N le_rfl x hx v

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1671

noncomputable section WrapFile1672
open Set Module InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic OAI.OLinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inner_operator_upper_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) {M : ℝ} (hA : ‖A‖ ≤ M) (v : E) :
    inner ℝ v (A v) ≤ M * ‖v‖ ^ 2 := by
  calc
    inner ℝ v (A v) ≤ |inner ℝ v (A v)| := le_abs_self _
    _ ≤ ‖v‖ * ‖A v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (M * ‖v‖) := mul_le_mul_of_nonneg_left
      ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v)))
      (norm_nonneg v)
    _ = M * ‖v‖ ^ 2 := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_moore_schauder_coefficient {n : ℕ}
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    Continuous (fun x => detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) :=
  (contDiff_detRealOperator n 0).continuous.comp
    (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_schauder_coefficient_symmetric {n : ℕ}
    (ψ : CoordinateSpace n 4 → ℝ) (x : CoordinateSpace n 4) :
    (detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).toLinearMap.IsSymmetric :=
  detRealOperator_isSymmetric _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_schauder_coefficient_quadratic_bounds {n : ℕ}
    (ψ : CoordinateSpace n 4 → ℝ) {D : Set (CoordinateSpace n 4)} {lam M : ℝ}
    (hlower : ∀ x ∈ D, ∀ v : CoordinateSpace n 4,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v
        (detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v))
    (hupper : ∀ x ∈ D, ‖detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ ≤ M) :
    ∀ x ∈ D, ∀ v : CoordinateSpace n 4,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v
        (detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v) ∧
      inner ℝ v (detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v) ≤ M * ‖v‖ ^ 2 := by
  intro x hx v
  exact ⟨hlower x hx v, inner_operator_upper_of_norm_le _ (hupper x hx) v⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticTrace_eq_of_moore_jet_equation {n : ℕ}
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (u : CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 2 u)
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hU2 : ∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x)
    (F : CoordinateSpace n 4 → ℝ)
    (heq : ∀ x : D, OAI.OLinearAlgebra.Moore.mooreDifferential n (A x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots U) x) = F x) :
    ∀ x ∈ D, OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y => detRealOperator (A y)) u x = F x := by
  intro x hx
  rw [detRealOperator_linearization A hu x]
  have h := heq ⟨x, hx⟩
  rw [quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots U u ⟨x, hx⟩
    (hU2 ⟨x, hx⟩)] at h
  exact h

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1672

noncomputable section WrapFile1409
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

variable {n : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformSourceFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformSourceFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformSourceSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformSourceSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformSourceEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformSourceEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformSourceEndSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformSourceEndSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem source_budget_le (d p l j t b d₂ h c R N Z : ℝ)
    (hd : 0 ≤ d) (hp : 0 ≤ p) (hl : 0 ≤ l) (hj : 0 ≤ j) (ht : 0 ≤ t)
    (_ : 0 ≤ b) (hd₂ : 0 ≤ d₂) (hh : 0 ≤ h) (_ : 0 ≤ c)
    (hR : 0 ≤ R) (_ : 0 ≤ N) (_ : 0 ≤ Z)
    {u a v bb q : ℝ} (_ : 0 ≤ u) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (_ : 0 ≤ bb) (huR : u ≤ R) (haN : a ≤ p*N) (hvN : v ≤ c*N)
    (hbbN : bb ≤ c*N) (hq : q ≤ 2*(p*Z)*b) :
    q+d*(8*(p*u)*a*j+4*(l*u)*a*t)+
      (8*(p*u)*b^2*v+4*(l*u)*d₂*v)+d*(2*h*bb) ≤
    2*(p*Z)*b+d*(8*(p*R)*(p*N)*j+4*(l*R)*(p*N)*t)+
      (8*(p*R)*b^2*(c*N)+4*(l*R)*d₂*(c*N))+d*(2*h*(c*N)) := by
  gcongr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_log_chart_source
    {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (G P : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀) (v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hv : ‖v‖ ≤ 1)
    {α R N Z : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) :
    ∃ C > 0, ∀ (u f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α),
      ContDiff ℝ 3 u → ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α) (W : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α),
      ‖A‖ ≤ N → ‖W‖ ≤ Z →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x = (f x)⁻¹ • fderiv ℝ f x) →
      (∀ x ∈ S, DifferentiableAt ℝ f (G x)) →
      (∀ x ∈ S, (fun z => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G x)] f) →
      ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α, ‖Q‖ ≤ C ∧
        ∀ x, ∀ hx : x ∈ S, ellipticTrace
          (fun z => pullbackEllipticOperator (fderiv ℝ P (G z))
            (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))))
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative ((fun y => u y-B₀ y) ∘ G) v) x =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x,subset_closure hx⟩ := by
  have hDG₃ : ContDiff ℝ 3 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD₂G : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ G)) := hDG₃.fderiv_right (by norm_num)
  have hT : ContDiff ℝ 3 (chartTangentField G P v) :=
    (hDG₃.comp (hP.of_le (by norm_num))).clm_apply contDiff_const
  have hDT : ContDiff ℝ 2 (fderiv ℝ (chartTangentField G P v)) := hT.fderiv_right (by norm_num)
  have hD₂T : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (chartTangentField G P v))) := hDT.fderiv_right (by norm_num)
  obtain ⟨J,hJ⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    ((hDT.of_le (by norm_num)).comp (hG.of_le (by norm_num))) hα hα1
  obtain ⟨T,hTval⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    (hD₂T.comp (hG.of_le (by norm_num))) hα hα1
  obtain ⟨D,hD⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    (hDG₃.of_le (by norm_num)) hα hα1
  obtain ⟨D₂,hD₂⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    (hD₂G.of_le (by norm_num)) hα hα1
  have hback : ContDiff ℝ 3 (OAI.Analysis.PDE.Dirichlet.directionalDerivative (B₀ ∘ G) v) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative (hB₀.comp hG) (by norm_num) v
  have hHback : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (B₀ ∘ G) v))) :=
    (hback.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨H,hH⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _ hHback hα hα1
  obtain ⟨C₀,hC₀,hfields⟩ := exists_chart_holder_fields_on G P (hG.of_le (by norm_num))
    (hP.of_le (by norm_num)) hcompact hconv.closure hGK hdiam hα hα1
  let L := max 1 ‖D‖
  have hL : 0 ≤ L := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hDG x (hx : x ∈ closure S) : ‖fderiv ℝ G x‖ ≤ L := by
    rw [← hD ⟨x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le D _).trans (le_max_right _ _)
  let g : closure S → K := fun x => ⟨G x,hGK x.property⟩
  have hg : Continuous g := by fun_prop
  have hLip (x y : closure S) : dist (g x) (g y) ≤ L*dist x y := by
    simpa only [g, Subtype.dist_eq, dist_eq_norm] using
      hconv.closure.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hG.differentiable (by norm_num) z) hDG y.property x.property
  let p := max 1 (L^α)
  let C := 2*(p*Z)*‖D‖ + (Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) : ℝ)*
      (8*(p*R)*(p*N)*‖J‖+4*(max 1 L*R)*(p*N)*‖T‖) +
      (8*(p*R)*‖D‖^2*(C₀*N)+4*(max 1 L*R)*‖D₂‖*(C₀*N)) +
      (Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) : ℝ)*(2*‖H‖*(C₀*N)) + 1
  have hp : 0 ≤ p := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro u f U hu hUn hU A W hAn hWn hA hW hf heq
  obtain ⟨a,ha,han⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα A g hg hL hLip
  obtain ⟨w,hw,hwn⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα W g hg hL hLip
  obtain ⟨b,V,hbn,hVn,hb,hV⟩ := hfields
    (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) A hA
  let q := OAI.Analysis.Normed.Function.Holder.HolderMap.action hα w (holderEvaluate D v)
  have hq x (hx : x ∈ S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value q ⟨x,subset_closure hx⟩ =
      fderiv ℝ f (G x) (fderiv ℝ G x v) / f (G x) := by
    simp only [q, OAI.Analysis.Normed.Function.Holder.HolderMap.value_action, value_holderEvaluate, hw, hD, hW,
      smul_apply, smul_eq_mul]
    dsimp only [g]
    ring
  have hqn : ‖q‖ ≤ 2*(p*Z)*‖D‖ := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    have hw' : ‖w‖ ≤ p*Z := hwn.trans (mul_le_mul_of_nonneg_left hWn hp)
    have hd' := holderEvaluate_norm_le D hv
    gcongr
  obtain ⟨q₀,hq₀,hq₀n⟩ := exists_actual_log_chart_tangent_source U hΩ hS hconv
    (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam v hv
    a J D T D₂ V q u f hu hU
    (fun x hx => (ha _).trans (hA _)) hJ hTval hD hD₂
    (fun x hx => hV _) hq hf hinv heq
  refine ⟨q₀-holderEllipticTrace hα b H, ?_, ?_⟩
  · apply (norm_sub_le _ _).trans
    apply (add_le_add hq₀n (holderEllipticTrace_norm_le hα b H)).trans
    have ha' : ‖a‖ ≤ p*N := han.trans (mul_le_mul_of_nonneg_left hAn hp)
    have hb' : ‖b‖ ≤ C₀*N := hbn.trans (mul_le_mul_of_nonneg_left hAn hC₀.le)
    have hv' : ‖V‖ ≤ C₀*N := hVn.trans (mul_le_mul_of_nonneg_left hAn hC₀.le)
    exact (source_budget_le (Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) p (max 1 L) ‖J‖ ‖T‖ ‖D‖ ‖D₂‖ ‖H‖ C₀ R N Z
      (Nat.cast_nonneg _) hp (le_trans zero_le_one (le_max_left _ _))
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hC₀.le hR hN hZ (norm_nonneg U) (norm_nonneg a) (norm_nonneg V) (norm_nonneg b)
      hUn ha' hv' hb' hqn).trans (le_add_of_nonneg_right (by norm_num))
  · intro x hx
    exact chart_remainder_source hα _ G u B₀ hu (hB₀.of_le (by norm_num))
      (hG.of_le (by norm_num)) v b H q₀ hb hH ⟨x,subset_closure hx⟩ (hq₀ x hx)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1409

noncomputable section WrapFile1662
open Set Metric
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_positive_compact_family {Z P : Type*} [TopologicalSpace Z]
    [TopologicalSpace P] [CompactSpace P] (q : Z → P → ℝ)
    (hq : Continuous (fun p : Z × P ↦ q p.1 p.2)) :
    IsOpen {z | ∀ p, 0 < q z p} := by
  classical
  have hc : IsClosed (Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le hq continuous_const)
  have he : {z | ∀ p, 0 < q z p} =
      (Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0})ᶜ := by
    ext z
    change (∀ p, 0 < q z p) ↔ ¬ z ∈ Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0}
    constructor
    · intro hz ⟨⟨z', p⟩, hp, heq⟩
      change z' = z at heq
      subst z'
      exact (not_le_of_gt (hz p)) hp
    · intro hz p
      apply lt_of_not_ge
      intro hp
      exact hz ⟨(z, p), hp, rfl⟩
  rw [he]
  exact hc.isOpen_compl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_posDef_iff_unit_sphere {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) (hA : A.IsHermitian) :
    (OAI.OLinearAlgebra.Moore.complexify A).PosDef ↔
      ∀ z ∈ sphere (0 : Fin n → Q) 1, 0 < (quaternionForm A z).re := by
  rw [OAI.OLinearAlgebra.Moore.complexify_posDef_iff hA]
  constructor
  · intro h z hz
    apply h z
    intro hzero
    simp [hzero] at hz
  · intro h z hz
    let u : Fin n → Q := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hz]
    have hzu : ‖z‖ • u = z := by simp [u, smul_smul, norm_ne_zero_iff.mpr hz]
    have hpos : 0 < (quaternionForm A u).re := h u (by simpa [mem_sphere, dist_zero_right] using hu)
    have hs := congrArg (fun q : Q ↦ q.re) (quaternionForm_smul_vector A ‖z‖ u)
    rw [hzu] at hs
    change (quaternionForm A z).re = ‖z‖ ^ 2 * (quaternionForm A u).re at hs
    rw [hs]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hz) 2) hpos

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_positive_hessian_on_compact {n : ℕ}
    {Ω K S : Set (CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω) (hS : IsCompact S) (hSK : S ⊆ K) :
    IsOpen {f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α | ∀ x : S,
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f)
        ⟨x, hSK x.property⟩)).PosDef} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (sphere (0 : Fin n → Q) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let J := (OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM (X := K) (F := Matrix (Fin n) (Fin n) Q) (α := α)).comp
    (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots)
  let q : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α → (S × sphere (0 : Fin n → Q) 1) → ℝ :=
    fun f p ↦ (quaternionForm (J f ⟨p.1, hSK p.1.property⟩) p.2).re
  have hq : Continuous (fun p : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α ×
      (S × sphere (0 : Fin n → Q) 1) ↦ q p.1 p.2) := by
    have hJ : Continuous (fun p : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α ×
        (S × sphere (0 : Fin n → Q) 1) ↦ J p.1 ⟨p.2.1, hSK p.2.1.property⟩) :=
      continuous_eval.comp ((J.continuous.comp continuous_fst).prodMk (by fun_prop))
    exact continuous_quaternionForm_re hJ (by fun_prop)
  have hopen := isOpen_positive_compact_family q hq
  have he : {f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α | ∀ x : S,
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f)
        ⟨x, hSK x.property⟩)).PosDef} = {f | ∀ p, 0 < q f p} := by
    ext f
    constructor
    · intro hf p
      exact (complexify_posDef_iff_unit_sphere _
        (quaternionHessianField_isHermitian hΩ hKΩ OAI.Analysis.Calculus.Quaternion.fourSlots f _)).mp (hf p.1)
          p.2 p.2.property
    · intro hf x
      apply (complexify_posDef_iff_unit_sphere _
        (quaternionHessianField_isHermitian hΩ hKΩ OAI.Analysis.Calculus.Quaternion.fourSlots f _)).mpr
      intro z hz
      exact hf (x, ⟨z, hz⟩)
  rw [he]
  exact hopen

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1662

noncomputable section WrapFile1705
open Set Filter Module Metric
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_positive_of_compact_uniform_limit
    {X : Type*} [TopologicalSpace X] {n : ℕ} {K : Set X} (hK : IsCompact K)
    (A : ℕ → X → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (B : X → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : ∀ j, ContinuousOn (A j) K) (hB : ContinuousOn B K)
    (hHerm : ∀ j x, x ∈ K → (A j x).IsHermitian)
    (hpos : ∀ x, x ∈ K → (OAI.OLinearAlgebra.Moore.complexify (B x)).PosDef)
    (hc : TendstoUniformlyOn A B atTop K) :
    ∀ᶠ j in atTop, ∀ x, x ∈ K → (OAI.OLinearAlgebra.Moore.complexify (A j x)).PosDef := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace (sphere (0 : Fin n → Quaternion ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let a : ℕ → K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
    fun j ↦ BoundedContinuousFunction.mkOfCompact ⟨_, (hA j).domRestrict⟩
  let b : K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
    BoundedContinuousFunction.mkOfCompact ⟨_, hB.domRestrict⟩
  have hab : Tendsto a atTop (𝓝 b) := by
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc ε hε] with j hj
    intro x
    exact hj x x.property
  let q : (K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ)) →
      (K × sphere (0 : Fin n → Quaternion ℝ) 1) → ℝ :=
    fun f p ↦ (OAI.Analysis.PDE.Dirichlet.quaternionForm (f p.1) p.2).re
  have hq : Continuous (fun p : (K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ)) ×
      (K × sphere (0 : Fin n → Quaternion ℝ) 1) ↦ q p.1 p.2) := by
    have heval : Continuous (fun p : (K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ)) ×
        (K × sphere (0 : Fin n → Quaternion ℝ) 1) ↦ p.1 p.2.1) :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact OAI.Analysis.PDE.Dirichlet.continuous_quaternionForm_re heval (by fun_prop)
  have hopen := OAI.Analysis.PDE.Dirichlet.isOpen_positive_compact_family q hq
  have hb : b ∈ {z | ∀ p, 0 < q z p} := by
    intro p
    exact (OAI.Analysis.PDE.Dirichlet.complexify_posDef_iff_unit_sphere _
      (OAI.OLinearAlgebra.Moore.isHermitian_of_complexify (hpos p.1 p.1.property).isHermitian)).mp
        (hpos p.1 p.1.property) p.2 p.2.property
  filter_upwards [hab (hopen.mem_nhds hb)] with j hj
  intro x hx
  apply (OAI.Analysis.PDE.Dirichlet.complexify_posDef_iff_unit_sphere _ (hHerm j x hx)).mpr
  intro z hz
  exact hj (⟨x, hx⟩, ⟨z, hz⟩)

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile1705

noncomputable section WrapFile1706
open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_smooth_hessian_cofactor_approximation
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : ℕ → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ,
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) ∧
      ∀ K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), IsCompact K →
        TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
          (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) atTop K ∧
        TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
          (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop K ∧
        TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
          (fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop K ∧
        ∃ C : ℝ, 0 < C ∧
          (∀ j x, x ∈ K → ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
          (∀ j x, x ∈ K → ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
              OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
              OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) := by
  obtain ⟨u,hu,hup,hdata⟩ := exists_fourSlot_periodic_smooth_potential_approximation
    e b f hf hfp hα hα1
  refine ⟨u,hu,hup,?_⟩
  intro K hK
  obtain ⟨_,_,hc,B,hB,_,_,hBD,hBH⟩ := hdata K hK
  have hH := (quaternionHessian_composition_approximation
    (fun H : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ H) contDiff_id u f
    (hf.of_le (by norm_num)) hK hc hB.le hBD hBH).1
  obtain ⟨hcM,M,hM,hMB,hMH⟩ := quaternionHessian_composition_approximation
    OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.contDiff_mooreRealMatrix n 1) u f
    (hf.of_le (by norm_num)) hK hc hB.le hBD hBH
  obtain ⟨hcA,A,hA,hAB,hAH⟩ := quaternionHessian_composition_approximation
    OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1) u f
    (hf.of_le (by norm_num)) hK hc hB.le hBD hBH
  refine ⟨hH,hcM,hcA,M+A,by positivity,?_,?_,?_,?_⟩
  · exact fun j x hx ↦ (hMB j x hx).trans (by linarith)
  · exact fun j x hx ↦ (hAB j x hx).trans (by linarith)
  · intro j x hx y hy
    exact (hMH j x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
  · intro j x hx y hy
    exact (hAH j x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile1706

noncomputable section WrapFile1707
open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Green

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_admissible_cofactor_approximation
    (hn : 1 ≤ n) (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
    (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (hpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : ℕ → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ, ∃ O : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ∃ lam C : ℝ,
      IsOpen O ∧ {x | r x ≤ 0} ⊆ O ∧ 0 < lam ∧ 0 < C ∧
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) ∧
      (∀ j x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef) ∧
      (∀ j x q, (∑ p, fderiv ℝ (fun y ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0) ∧
      (∀ j x, x ∈ O → ∀ v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4,
        lam*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) v)) ∧
      (∀ j x, r x ≤ 0 → ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
          OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) ∧
      (∀ j x, r x ≤ 0 → ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
          OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) ∧
      TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) atTop {x | r x ≤ 0} ∧
      TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
        (fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop {x | r x ≤ 0} ∧
      TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
        (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop {x | r x ≤ 0} := by
  obtain ⟨u,hu,hup,hdata⟩ := exists_periodic_smooth_hessian_cofactor_approximation
    e b f hf hfp hα hα1
  let a := fun j x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
  let A := fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)
  have hap j : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (a j) := ((hup j).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp OAI.Analysis.PDE.Dirichlet.detRealOperator
  have hAp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b A := (hfp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp OAI.Analysis.PDE.Dirichlet.detRealOperator
  have hAc : Continuous A :=
    (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1).continuous.comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hf).continuous
  let S := OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r
  have hS : IsCompact S := OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hK hr
  obtain ⟨Npos,hNpos⟩ := eventually_atTop.1
    (eventually_positive_of_compact_uniform_limit hS
      (fun j ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f)
      (fun j ↦ (OAI.Analysis.PDE.Dirichlet.continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ((hu j).of_le (by simp))).continuousOn)
      (OAI.Analysis.PDE.Dirichlet.continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (hf.of_le (by norm_num))).continuousOn
      (fun j x _ ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots ((hu j).of_le (by simp)).contDiffAt)
      (fun x hx ↦ hpos x hx.2) (hdata S hS).1)
  have hpositive j (hj : Npos ≤ j) x (hx : r x ≤ 0) :
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef := by
    have h := hNpos j hj (OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x)
      (OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx)
    rwa [((hup j).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative] at h
  obtain ⟨lam,hlam,hell⟩ := compact_positive_cofactor_lower hn hS f hf
    (fun x hx ↦ hpos x hx.2)
  obtain ⟨O,hO,hDO,Nell,hNell⟩ := periodic_elliptic_neighborhood e b A hAc a hap hS
    (fun x (hx : x ∈ {y | r y ≤ 0}) ↦ OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx)
    (hdata (cthickening 1 S) hS.cthickening).2.2.1 hlam hell
  obtain ⟨C,hC,hCB,hCH⟩ := periodic_global_bound_holder_of_compact_bounds e b hK hr hrp hbounded a hap hα (by
    intro T hT
    obtain ⟨_,_,_,B,hB,_,hB₀,_,hBH⟩ := hdata T hT
    exact ⟨B,hB,hB₀,hBH⟩)
  have hmp j : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)) :=
    ((hup j).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp OAI.Analysis.PDE.Dirichlet.mooreRealMatrix
  obtain ⟨M,hM,hMB,hMH⟩ := periodic_global_bound_holder_of_compact_bounds e b hK hr hrp hbounded
    (fun j x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)) hmp hα (by
      intro T hT
      obtain ⟨_,_,_,B,hB,hB₀,_,hBH,_⟩ := hdata T hT
      exact ⟨B,hB,hB₀,hBH⟩)
  have hcH := periodic_tendstoUniformlyOn_sublevel e b hrp hbounded
    (fun j ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f)
    (fun j ↦ (hup j).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots) (hfp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots) (hdata S hS).1
  have hcA := periodic_tendstoUniformlyOn_sublevel e b hrp hbounded a A hap hAp (hdata S hS).2.2.1
  have hcM := periodic_tendstoUniformlyOn_sublevel e b hrp hbounded
    (fun j x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
    (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) hmp
    ((hfp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp OAI.Analysis.PDE.Dirichlet.mooreRealMatrix) (hdata S hS).2.1
  let N := max Npos Nell
  refine ⟨fun j ↦ u (N+j),O,lam/2,C+M,hO,hDO,by positivity,by positivity,
    fun j ↦ hu (N+j),fun j ↦ hup (N+j),?_,?_,?_,?_,?_,?_,?_,
    tendstoUniformlyOn_nat_add hcH N,tendstoUniformlyOn_nat_add hcA N,
    tendstoUniformlyOn_nat_add hcM N⟩
  · intro j x hx
    exact hpositive (N+j) (by dsimp [N]; omega) x hx
  · intro j x q
    exact OAI.Analysis.PDE.Dirichlet.mooreRealMatrix_divergence ((hu (N+j)).of_le (by simp)) x q
  · intro j x hx v
    exact hNell (N+j) (by dsimp [N]; omega) x hx v
  · intro j x hx
    exact (hCB (N+j) x hx).trans (by linarith)
  · intro j x hx y hy
    exact (hCH (N+j) x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
  · intro j x hx
    exact (hMB (N+j) x hx).trans (by linarith)
  · intro j x hx y hy
    exact (hMH (N+j) x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile1707

noncomputable section WrapFile1781
open Set Metric Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {Z P V ι : Type*} [TopologicalSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_unit_positive_holder_on_compact
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hS : IsCompact S) (hSD : S ⊆ {x | r x ≤ 0}) :
    IsOpen {A : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α |
      ∀ x : S, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
        0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.Normed.Function.Holder.HolderMap.value A ⟨x,hSD x.property⟩) z).re} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (sphere (0 : Fin n → Quaternion ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let q : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α →
      (S × sphere (0 : Fin n → Quaternion ℝ) 1) → ℝ :=
    fun A p => (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.Normed.Function.Holder.HolderMap.value A ⟨p.1,hSD p.1.property⟩) p.2).re
  have hq : Continuous (fun p :
      OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α ×
        (S × sphere (0 : Fin n → Quaternion ℝ) 1) => q p.1 p.2) := by
    apply OAI.Analysis.PDE.Dirichlet.continuous_quaternionForm_re
    · exact continuous_eval.comp
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous.comp continuous_fst).prodMk (by fun_prop))
    · fun_prop
  have he : {A : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α |
      ∀ x : S, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
        0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.Normed.Function.Holder.HolderMap.value A ⟨x,hSD x.property⟩) z).re} =
      {A | ∀ p, 0 < q A p} := by
    ext A
    exact ⟨fun h p => h p.1 p.2 p.2.property,fun h x z hz => h (x,⟨z,hz⟩)⟩
  rw [he]
  exact OAI.Analysis.PDE.Dirichlet.isOpen_positive_compact_family q hq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_unit_positive_periodic_holder
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (A : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)
    {p₀ : Z} (hA : ContinuousAt A p₀)
    (hper : ∀ᶠ p in 𝓝 p₀, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p))))
    (hpos : ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p₀) x) z).re) :
    ∀ᶠ p in 𝓝 p₀, ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x) z).re := by
  have ho := isOpen_unit_positive_holder_on_compact
    (α := α) (OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hK hr) inter_subset_right
  have hn := hA.tendsto (ho.mem_nhds (fun x => hpos ⟨x,x.property.2⟩))
  filter_upwards [hn,hper] with p hp hpp x z hz
  let y := OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x
  have hy : y ∈ OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r :=
    OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrp hbounded x.property
  have he := hpp.representative x
  change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p)) y =
    OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) at he
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ hy.2,OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] at he
  rw [← he]
  exact hp ⟨y,hy⟩ z hz

end OAI.Analysis.PDE.Schauder
end
end WrapFile1781

noncomputable section WrapFile1663
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K S : Set (CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicMooreDirichlet_positive_continuation
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω) (hS : IsCompact S) (hSK : S ⊆ K)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (hu : ∀ x : S, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) ⟨x, hSK x.property⟩)).PosDef)
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b ≃L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u =
      L.toContinuousLinearMap) :
    let F := periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv
    ∀ᶠ g in 𝓝 (F u), ∃ w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b,
      (∀ x : S, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
        (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + w.val)) ⟨x, hSK x.property⟩)).PosDef) ∧
      F w = g := by
  let U : Set (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :=
    {w | ∀ x : S, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + w.val)) ⟨x, hSK x.property⟩)).PosDef}
  have htranslate : Continuous (fun w :
      OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b ↦ v + w.val) :=
    continuous_const.add continuous_subtype_val
  have hopen : IsOpen U := (isOpen_positive_hessian_on_compact
    (hΩK := hΩK) (α := α) hΩ hKΩ hS hSK).preimage htranslate
  exact periodicMooreDirichlet_image_mem_nhds hΩ hKΩ hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv u L hL
    (hopen.mem_nhds hu)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1663

noncomputable section WrapFile1665
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω : Set (CoordinateSpace n 4)} {r : CoordinateSpace n 4 → ℝ}
  {hΩK : Ω ⊆ {x | r x ≤ 0}} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P} {C : Set V}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem positive_hessian_iff_latticeCell
    (hΩ : IsOpen Ω) (hKΩ : {x | r x ≤ 0} ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hrper : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f))) :
    (∀ x : {x | r x ≤ 0},
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f) x)).PosDef) ↔
    (∀ x : latticeSublevelCell e b C r,
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f)
        ⟨x, x.property.2⟩)).PosDef) := by
  constructor
  · exact fun h x ↦ h ⟨x, x.property.2⟩
  · intro h x
    let y := latticeRepresentative e b x
    have hy : y ∈ latticeSublevelCell e b C r :=
      latticeRepresentative_mem_sublevelCell e b hrper hbounded x.property
    have heq := (quaternionHessianField_latticePeriodic hΩ hKΩ hΩper
      (hrper.comp (fun t ↦ t ≤ 0)) OAI.Analysis.Calculus.Quaternion.fourSlots f hf).representative x
    change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension _ y =
      OAI.Analysis.Normed.Function.Holder.boundedZeroExtension _ (x : CoordinateSpace n 4) at heq
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ hy.2, OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] at heq
    rw [← heq]
    exact h ⟨y, hy⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicMooreDirichlet_positive_lattice_continuation
    (hΩ : IsOpen Ω) (hKΩ : {x | r x ≤ 0} ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hr : Continuous r) (hrper : LatticePeriodic e b r)
    (hC : IsCompact C) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (hu : ∀ x : {x | r x ≤ 0}, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) x)).PosDef)
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b ≃L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e b)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper
      (hrper.comp (fun t ↦ t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u = L.toContinuousLinearMap) :
    let F := periodicMooreDirichletOperator hΩ hKΩ hΩper
      (hrper.comp (fun t ↦ t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv
    ∀ᶠ g in 𝓝 (F u), ∃ w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b,
      (∀ x : {x | r x ≤ 0}, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
        (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + w.val)) x)).PosDef) ∧ F w = g := by
  have he := periodicMooreDirichlet_positive_continuation hΩ hKΩ
    (isCompact_latticeSublevelCell e b hC hr) inter_subset_right hΩper
    (hrper.comp (fun t ↦ t ≤ 0)) hα v hv u (fun x ↦ hu ⟨x, x.property.2⟩) L hL
  filter_upwards [he] with g hg
  obtain ⟨w, hw, hFw⟩ := hg
  refine ⟨w, ?_, hFw⟩
  apply (positive_hessian_iff_latticeCell hΩ hKΩ hΩper hrper hbounded (v + w.val) ?_).mpr hw
  change LatticePeriodic e b
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v + OAI.Analysis.Normed.Function.Holder.C2Holder.value w.val))
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_add]
  exact hv.add w.property.2

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1665

noncomputable section WrapFile1686
open Set Module Filter
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α M : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance varyingFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance varyingFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance varyingSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance varyingSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_linear_dirichlet_solution_of_varying_lowerHalf_limit
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) (hα : 0 ≤ α) (hM : 0 ≤ M)
    (A : ℕ → K → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (A₀ : K → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (f : ℕ → K → ℝ) (f₀ : K → ℝ)
    (hf : ∀ x, Tendsto (fun j ↦ f j x) atTop (𝓝 (f₀ x)))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (heq : ∀ j x, A j x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ j) x) = f j x)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (α / 2))
    (hlim : Tendsto (fun j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ j)) atTop (𝓝 g)) :
    ∃ u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ‖u‖ ≤ M ∧
      u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      (∀ x, A₀ x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u x) = f₀ x) ∧
      OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα u = g := by
  obtain ⟨u, hu, hug⟩ :=
    OAI.Analysis.Normed.Function.Holder.C2Holder.exists_original_exponent_of_lowerHalf_limit hα hM Φ g hΦ hlim
  have hmem' : ∀ j, OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ j) ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat :=
    fun j => (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf_mem_latticeDirichlet_iff hα e lat (Φ j)).mpr (hmem j)
  have hg : g ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.isClosed_latticeDirichlet e lat).mem_of_tendsto hlim
      (Eventually.of_forall hmem')
  have humem : u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf_mem_latticeDirichlet_iff hα e lat u).mp (hug.symm ▸ hg)
  refine ⟨u, hu, humem, ?_, hug⟩
  intro x
  have hH : Tendsto (fun j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ j) x) atTop
      (𝓝 (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x)) := by
    simpa only [OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf] using OAI.Analysis.Normed.Function.Holder.C2Holder.jet_second_tendsto hlim x
  have hcont : Continuous (fun p :
      ((E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hprod := (hcont.tendsto (A₀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x)).comp
    ((hA x).prodMk_nhds hH)
  have heqg : A₀ x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x) = f₀ x := by
    apply tendsto_nhds_unique hprod
    simpa only [Function.comp_def, heq] using hf x
  simpa only [← hug, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf] using heqg

end OAI.Analysis.PDE.Dirichlet
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance varyingCompactFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance varyingCompactFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance varyingCompactSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance varyingCompactSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_linear_dirichlet_solution_of_smooth_approximants
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α M : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M)
    (A : ℕ → {x | r x ≤ 0} → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (A₀ : {x | r x ≤ 0} → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (F : ℕ → E → ℝ) (f₀ : {x | r x ≤ 0} → ℝ)
    (hF : ∀ x : {x | r x ≤ 0}, Tendsto (fun j ↦ F j x) atTop (𝓝 (f₀ x)))
    (s : ∀ j, SmoothLinearDirichletSolution e lat hΩD α M (A j) (F j)) :
    ∃ u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖u‖ ≤ M ∧
      u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, A₀ x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u x) = f₀ x := by
  obtain ⟨g, φ, hφ, hlim⟩ := exists_closed_banach_subsequence e lat hK hr hrper hbounded hreg
    hα hM (fun j ↦ (s j).u) (fun j ↦ (s j).smooth) (fun j ↦ (s j).periodic)
    (fun j ↦ (s j).jet) (fun j ↦ (s j).bound) (fun j ↦ (s j).value)
    (fun j ↦ (s j).first) (fun j ↦ (s j).second)
  obtain ⟨u, hu, humem, hueq, _⟩ := exists_linear_dirichlet_solution_of_varying_lowerHalf_limit
    e lat hα.le hM (fun j ↦ A (φ j)) A₀
    (fun x ↦ (hA x).comp hφ.tendsto_atTop)
    (fun j x ↦ F (φ j) x) f₀ (fun x ↦ (hF x).comp hφ.tendsto_atTop)
    (fun j ↦ (s (φ j)).jet) (fun j ↦ (s (φ j)).bound)
    (fun j ↦ (s (φ j)).dirichlet) (fun j ↦ (s (φ j)).equation) g hlim
  exact ⟨u, hu, humem, hueq⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1686

noncomputable section WrapFile1687
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughFirstGroup : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughFirstSpace : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughSecondGroup : NormedAddCommGroup
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughSecondSpace : NormedSpace ℝ
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem quaternionHessianField_apply {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {β : ℝ}
    (w : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD β) (x : D) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩD β OAI.Analysis.Calculus.Quaternion.fourSlots w) x =
    secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots
      (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative w x) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessianField_lowerHalf {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} (hα : 0 ≤ α)
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (x : D) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD (α / 2) OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα u)) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots u) x := by
  rw [quaternionHessianField_apply, quaternionHessianField_apply,
    OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf]

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_moore_dirichlet_solution_of_lowerHalf_limit
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M)
    (A : ℕ → D → Matrix (Fin n) (Fin n) Q)
    (A₀ : D → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (F : ℕ → D → ℝ) (F₀ : D → ℝ)
    (hF : ∀ x, Tendsto (fun j ↦ F j x) atTop (𝓝 (F₀ x)))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (heq : ∀ j x, OAI.OLinearAlgebra.Moore.mooreDifferential n (A j x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (Φ j)) x) = F j x)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD (α / 2))
    (hlim : Tendsto (fun j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ j)) atTop (𝓝 g)) :
    ∃ u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖u‖ ≤ M ∧
      u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      (∀ x, OAI.OLinearAlgebra.Moore.mooreDifferential n (A₀ x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots u) x) = F₀ x) ∧
      OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα u = g := by
  obtain ⟨u, hu, hug⟩ := OAI.Analysis.Normed.Function.Holder.C2Holder.exists_original_exponent_of_lowerHalf_limit hα hM Φ g hΦ hlim
  have hmem' : ∀ j, OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ j) ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat :=
    fun j => (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf_mem_latticeDirichlet_iff hα e lat (Φ j)).mpr (hmem j)
  have hg : g ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.isClosed_latticeDirichlet e lat).mem_of_tendsto hlim
      (Eventually.of_forall hmem')
  have humem : u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf_mem_latticeDirichlet_iff hα e lat u).mp (hug.symm ▸ hg)
  refine ⟨u, hu, humem, ?_, hug⟩
  intro x
  have hH := quaternionHessianField_tendsto OAI.Analysis.Calculus.Quaternion.fourSlots hlim x
  have hprod := ((OAI.OLinearAlgebra.Moore.continuous_mooreDifferential n).tendsto
    (A₀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD (α / 2) OAI.Analysis.Calculus.Quaternion.fourSlots g) x)).comp
    ((hA x).prodMk_nhds hH)
  have heqg : OAI.OLinearAlgebra.Moore.mooreDifferential n (A₀ x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD (α / 2) OAI.Analysis.Calculus.Quaternion.fourSlots g) x) = F₀ x := by
    apply tendsto_nhds_unique hprod
    simpa only [Function.comp_def, quaternionHessianField_lowerHalf, heq] using hF x
  simpa only [← hug, quaternionHessianField_lowerHalf] using heqg

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_moore_dirichlet_solution_of_subsequence
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M)
    (A : ℕ → D → Matrix (Fin n) (Fin n) Q)
    (A₀ : D → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (F : ℕ → D → ℝ) (F₀ : D → ℝ)
    (hF : ∀ x, Tendsto (fun j ↦ F j x) atTop (𝓝 (F₀ x)))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (heq : ∀ j x, OAI.OLinearAlgebra.Moore.mooreDifferential n (A j x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (Φ j)) x) = F j x)
    (hcompact : ∃ g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD (α / 2), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ (φ j))) atTop (𝓝 g)) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ M ∧
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, OAI.OLinearAlgebra.Moore.mooreDifferential n (A₀ x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F₀ x := by
  obtain ⟨g, φ, hφ, hlim⟩ := hcompact
  obtain ⟨v, hvnorm, hvmem, hveq, _⟩ := exists_moore_dirichlet_solution_of_lowerHalf_limit
    e lat hα hM (fun j ↦ A (φ j)) A₀
    (fun x ↦ (hA x).comp hφ.tendsto_atTop)
    (fun j x ↦ F (φ j) x) F₀ (fun x ↦ (hF x).comp hφ.tendsto_atTop)
    (fun j ↦ Φ (φ j)) (fun j ↦ hΦ (φ j)) (fun j ↦ hmem (φ j))
    (fun j ↦ heq (φ j)) g hlim
  exact ⟨v, hvnorm, hvmem, hveq⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_moore_dirichlet_solution_of_smooth_approximants [NeZero n]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α M : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M)
    (A : ℕ → {x | r x ≤ 0} → Matrix (Fin n) (Fin n) Q)
    (A₀ : {x | r x ≤ 0} → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (F : ℕ → CoordinateSpace n 4 → ℝ) (F₀ : {x | r x ≤ 0} → ℝ)
    (hF : ∀ x : {x | r x ≤ 0}, Tendsto (fun j ↦ F j x) atTop (𝓝 (F₀ x)))
    (u : ℕ → CoordinateSpace n 4 → ℝ) (hu : ∀ j, ContDiff ℝ 2 (u j))
    (hup : ∀ j, LatticePeriodic e lat (u j))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (hv : ∀ j (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ j) x = u j x)
    (hD : ∀ j (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ j) x = fderiv ℝ (u j) x)
    (hDD : ∀ j (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ j) x = fderiv ℝ (fderiv ℝ (u j)) x)
    (heq : ∀ j x, OAI.OLinearAlgebra.Moore.mooreDifferential n (A j x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (Φ j)) x) = F j x) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ M ∧
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, OAI.OLinearAlgebra.Moore.mooreDifferential n (A₀ x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F₀ x := by
  apply exists_moore_dirichlet_solution_of_subsequence e lat hα.le hM A A₀ hA
    (fun j x ↦ F j x) F₀ hF Φ hΦ hmem heq
  exact exists_closed_banach_subsequence e lat hK hr hrp hbounded hreg
    hα hM u hu hup Φ hΦ hv hD hDD

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1687

noncomputable section WrapFile1583
noncomputable section
open Set Module
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance logDensityDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance logDensityDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem densityPath_uniform_log_gradient_holder
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) (hgp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g)
    (hfpos : ∀ x, r x ≤ 0 → 0 < f x) (hgpos : ∀ x, r x ≤ 0 → 0 < g x)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ t ∈ Icc (0:ℝ) 1,
      ∃ W : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] ℝ) α, ‖W‖ ≤ C ∧
        ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x =
          (OAI.Analysis.PDE.Dirichlet.densityPath f g t x)⁻¹ • fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath f g t) x := by
  obtain ⟨p₀,hp₀⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded f
    (hf.of_le (by norm_num)) hfp hα hα1
  obtain ⟨p₁,hp₁⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded g
    (hg.of_le (by norm_num)) hgp hα hα1
  obtain ⟨q₀,hq₀⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded (fderiv ℝ f)
    (hf.fderiv_right (by norm_num)) hfp.fderiv hα hα1
  obtain ⟨q₁,hq₁⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded (fderiv ℝ g)
    (hg.fderiv_right (by norm_num)) hgp.fderiv hα hα1
  obtain ⟨μ,_,_,hμ,_,_,hbound⟩ := OAI.Analysis.PDE.Dirichlet.densityPath_uniform_bounds_lattice e b hK hr hrp
    hbounded hne hf hg hfp hgp hfpos hgpos
  let L : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
  let C := 2*‖L‖*(μ⁻¹+(μ*μ)⁻¹*(‖p₀‖+‖p₁‖))*(‖q₀‖+‖q₁‖)+1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro t ht
  let p := (1-t) • p₀+t • p₁
  let q := (1-t) • q₀+t • q₁
  have hp (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value p x = OAI.Analysis.PDE.Dirichlet.densityPath f g t x := by
    change (1-t)*OAI.Analysis.Normed.Function.Holder.HolderMap.value p₀ x+t*OAI.Analysis.Normed.Function.Holder.HolderMap.value p₁ x = _
    rw [hp₀,hp₁]; rfl
  have hq (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value q x = fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath f g t) x := by
    change (1-t) • OAI.Analysis.Normed.Function.Holder.HolderMap.value q₀ x+t • OAI.Analysis.Normed.Function.Holder.HolderMap.value q₁ x = _
    rw [hq₀,hq₁,fderiv_densityPath f g (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
  have hpn : ‖p‖ ≤ ‖p₀‖+‖p₁‖ := norm_affine_segment_le_sum ht
    (norm_nonneg _) (norm_nonneg _) le_rfl le_rfl
  have hqn : ‖q‖ ≤ ‖q₀‖+‖q₁‖ := norm_affine_segment_le_sum ht
    (norm_nonneg _) (norm_nonneg _) le_rfl le_rfl
  obtain ⟨pi,hpi,hpin⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_positive_reciprocal hα p hμ (fun x => by
    rw [hp]; exact (hbound t ht x x.property).1)
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα L pi q, ?_, ?_⟩
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_bilinear_le hα L pi q).trans
    have hin : ‖pi‖ ≤ μ⁻¹+(μ*μ)⁻¹*(‖p₀‖+‖p₁‖) := hpin.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpn (by positivity)))
    dsimp only [C]
    apply le_trans _ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    gcongr
  · intro x
    rw [OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear,hpi,hp,hq]
    rfl

end OAI.Analysis.PDE.Schauder
end
end WrapFile1583

noncomputable section WrapFile1623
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
local instance pathThirdFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathThirdFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathThirdSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathThirdSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathThirdThirdGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathThirdThirdSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem BanachPathLimit.exists_closed_third_derivative
    (hn : 1 ≤ n) {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β t : ℝ}
    {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩD β s t)
    (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 3 B₀)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {α C M₀ M₁ M₂ M₃ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (h₀ : ∀ j x, r x ≤ 0 → ‖B₀ x+(s j).u x‖ ≤ M₀)
    (h₁ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fun y => B₀ y+(s j).u y) x‖ ≤ M₁)
    (h₂ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)) x‖ ≤ M₂)
    (h₃ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y))) x‖ ≤ M₃)
    (hholder : ∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z))) y‖ ≤ C*dist x y^α) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) α,
      ‖T‖ ≤ max M₃ C ∧ ∀ x (hx : r x < 0),
        OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨x, hx.le⟩ =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)))) x := by
  let : NeZero n := ⟨by omega⟩
  have hu (j : ℕ) : ContDiff ℝ 3 (fun x => B₀ x+(s (L.subsequence j)).u x) :=
    hB₀.add ((s (L.subsequence j)).smooth.of_le (by norm_num))
  have hv (x : (CoordinateSpace n 4)) (hx : r x < 0) :
      Tendsto (fun j => B₀ x+(s (L.subsequence j)).u x) atTop
        (𝓝 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value) x)) := by
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value) (x := x) hx.le]
    exact L.converges ⟨x, hx.le⟩
  exact (exists_closed_third_derivative_of_uniform_bound hr hreg _ hu _ hv hα
    hM₁ hM₂ hM₃ (fun j => h₀ (L.subsequence j)) (fun j => h₁ (L.subsequence j))
    (fun j => h₂ (L.subsequence j)) (fun j => h₃ (L.subsequence j))
    (fun j => hholder (L.subsequence j))).2

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1623

noncomputable section WrapFile1746
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedNormalFirstGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedNormalFirstSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedNormalSecondGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedNormalSecondSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_actual_fderiv {S : Set E} (hS : UniqueDiffOn ℝ S)
    {f : E → ℝ} {k : ℕ} (hf : ContDiffOn ℝ (k+1) f S)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ f x) :
    ContDiffOn ℝ k (fderiv ℝ f) S := by
  apply (hf.fderivWithin hS (by simp)).congr
  intro x hx
  exact (fderivWithin_eq_fderiv (hS x hx) (hd x hx)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_normalJetRemainder
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℝ} {k : ℕ}
    (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ (k+1) (constantDirectional f v) S) :
    ContDiffOn ℝ k (normalJetRemainder ℓ ν f) S := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  have hv : ℓ (v - ℓ v • ν) = 0 := by simp [hν]
  have hw : ℓ (w - ℓ w • ν) = 0 := by simp [hν]
  have hd (a : E) (x : E) (hx : x ∈ S) :
      DifferentiableAt ℝ (constantDirectional f a) x :=
    ((hf x hx).fderiv_right (m := 1) (by norm_num) |>.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have ha : ContDiffOn ℝ k (fun y ↦ fderiv ℝ (constantDirectional f (v - ℓ v • ν)) y w) S :=
    (contDiffOn_actual_fderiv hS (ht _ hv) (hd _)).clm_apply contDiffOn_const
  have hb : ContDiffOn ℝ k (fun y ↦ fderiv ℝ (constantDirectional f (w - ℓ w • ν)) y ν) S :=
    (contDiffOn_actual_fderiv hS (ht _ hw) (hd _)).clm_apply contDiffOn_const
  apply (ha.add (contDiffOn_const.mul hb)).congr
  intro y hy
  rw [normalJetRemainder_apply, fderiv_constantDirectional_apply (hf y hy),
    fderiv_constantDirectional_apply (hf y hy),
    ((hf y hy).isSymmSndFDerivAt (by norm_num)).eq (v - ℓ v • ν) w]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_of_nonlinear_equation_and_tangents
    (F : (E × (E →L[ℝ] ℝ)) × (E →L[ℝ] E →L[ℝ] ℝ) → ℝ)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ (k+1) f S) (hf2 : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ (k+1) (constantDirectional f v) S)
    (hF : ∀ x ∈ S, ContDiffAt ℝ k F ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x))
    (he : ∀ x ∈ S, F ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x) = 0)
    (hell : ∀ x ∈ S, fderiv ℝ F ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x)
      (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffOn ℝ (k+2) f S := by
  let R := normalJetRemainder ℓ ν f
  let u : E → ℝ := fun y ↦ fderiv ℝ (fderiv ℝ f) y ν ν
  have hsplit (y : E) : R y + u y • ℓ.smulRight ℓ = fderiv ℝ (fderiv ℝ f) y := by
    dsimp [R,u,normalJetRemainder]
    exact sub_add_cancel _ _
  have hR : ContDiffOn ℝ k R S := contDiffOn_normalJetRemainder ℓ ν hν hS hf2 ht
  have hD : ContDiffOn ℝ k (fderiv ℝ f) S := contDiffOn_actual_fderiv hS hf
    (fun x hx ↦ (hf2 x hx).differentiableAt (by norm_num))
  have hu : ContDiffOn ℝ k u S := by
    intro x hx
    apply contDiffWithinAt_normal_component F (fun y ↦ (y,fderiv ℝ f y)) R (ℓ.smulRight ℓ) u hk
    · simpa only [hsplit] using hF x hx
    · exact contDiffWithinAt_id.prodMk (hD x hx)
    · exact hR x hx
    · exact ((((hf2 x hx).fderiv_right (m := 1) (by norm_num)).fderiv_right
        (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const).clm_apply
          continuousAt_const |>.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [hsplit,he y hy,he x hx]
    · simpa only [hsplit] using hell x hx
  have hH : ContDiffOn ℝ k (fderiv ℝ (fderiv ℝ f)) S :=
    (hR.add (hu.smul contDiffOn_const)).congr (fun y _ ↦ (hsplit y).symm)
  have hD' : ContDiffOn ℝ (k+1) (fderiv ℝ f) S :=
    contDiffOn_succ_of_derivative_field k hH (fun x hx ↦
      ((hf2 x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num) |>.hasFDerivAt.hasFDerivWithinAt)
  exact contDiffOn_succ_of_derivative_field (k+1) hD' (fun x hx ↦
    (hf2 x hx).differentiableAt (by norm_num) |>.hasFDerivAt.hasFDerivWithinAt)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1746
