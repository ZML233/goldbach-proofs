import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part080
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part081
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part082
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part085
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part086

noncomputable section WrapFile0811
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalFullDefining (d : ℕ) (a : ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : physicalNullHeight d x ≠ 0) :
    ContDiffAt ℝ ∞ (OAI.Analysis.PDE.Green.physicalFullDefining d a) x := by
  have hc : ContDiff ℝ ∞ (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 =>
      (physicalToNullCurrentPoint d x).2) := by
    unfold physicalToNullCurrentPoint
    fun_prop
  rw [physicalFullDefining_eq_null]
  have hcomp := ((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a _ hx).of_le (m := ∞) (by simp)).comp x (hc.contDiffAt (x := x))
  exact hcomp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFullDefining_fderiv_ne_zero (d : ℕ) (a : ℝ) (ha : 0 < a)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (ht' : ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ≤ 4)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0) :
    fderiv ℝ (OAI.Analysis.PDE.Green.physicalFullDefining d a) x ≠ 0 := by
  let p := OAI.Analysis.PDE.Green.fullPhysicalProjection d x
  let f : ℂ × (Option (Fin d) → ℂ) → ℝ := fun q =>
    OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a q.1 q.2
  have hp : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2 = 0 := hr
  have hy := (OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a (OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2) ha
    (by simpa only [OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding] using ht) (hp.le.trans (by norm_num))).1
  have hY : OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2 none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  have he : ContDiff ℝ ∞ (fun q : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalEmbedding q.1 q.2) := by
    have ht : ContDiff ℝ ∞ (OAI.Analysis.Calculus.Current.physicalTimeOffset (d := d)) := by
      apply contDiff_pi.mpr
      intro i
      cases i with
      | none => simpa only [OAI.Analysis.Calculus.Current.physicalTimeOffset, id_eq] using contDiff_id.const_smul ((Real.sqrt 2)⁻¹)
      | some i => cases i with
        | none => simpa only [OAI.Analysis.Calculus.Current.physicalTimeOffset, id_eq] using contDiff_id.const_smul (-(Real.sqrt 2)⁻¹)
        | some i => exact contDiff_const
    exact ((OAI.Analysis.Calculus.Current.physicalLift d).contDiff.comp contDiff_snd).add (ht.comp contDiff_fst)
  have hf : DifferentiableAt ℝ f p := by
    have hcomp := ((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a _ hY).of_le (m := ∞) (by simp)).comp p (he.contDiffAt (x := p))
    exact hcomp.differentiableAt (by simp)
  have hn : fderiv ℝ f p ≠ 0 := by
    intro hz
    have hs : fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1) p.2 = 0 := by
      have hd := (hf.hasFDerivAt.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv
      change fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1) p.2 =
        (fderiv ℝ f p).comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ _)) at hd
      rw [hz, ContinuousLinearMap.zero_comp] at hd
      exact hd
    have hl := OAI.Analysis.Calculus.Current.physicalFiberDefining_fderiv_norm_lower a p.1 p.2 ha ht ht' hp.le
      (by rw [hp]; norm_num)
    rw [hs, norm_zero] at hl
    norm_num at hl
  exact OAI.Analysis.PDE.Green.fderiv_comp_surjective_ne_zero (OAI.Analysis.PDE.Green.fullPhysicalProjection d)
    (OAI.Analysis.PDE.Green.fullPhysicalProjection_surjective d) hf hn

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFullDefining_gradient_norm_le (d : ℕ) (a : ℝ) (ha : 0 < a)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
    ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x‖ ≤
      40 * ((d : ℝ) + 1) ^ 2 / a := by
  have hy := physicalNullHeight_on_closed_fiber d a ha x ht hr
  have hY : physicalNullHeight d x ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  rw [physicalFullDefining_gradient d a x hY]
  have hr' : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a (physicalToNullCurrentPoint d x).2 ≤ 0 := by
    rwa [physicalFullDefining_eq_null] at hr
  exact (norm_physicalVector_le _).trans
    ((mul_le_mul_of_nonneg_left (OAI.Analysis.Calculus.Current.fiberGradient_norm_le a ha _ hy hr') (by norm_num)).trans_eq (by ring))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionGradient_factor_of_fderiv {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {u r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s} {b : ℝ}
    (hb : fderiv ℝ u x = b • fderiv ℝ r x) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x = b • OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x := by
  have he : OAI.Analysis.PDE.Dirichlet.realGradient u x = b • OAI.Analysis.PDE.Dirichlet.realGradient r x := by
    funext i
    simp only [OAI.Analysis.PDE.Dirichlet.realGradient, hb, smul_apply, Pi.smul_apply]
  funext i
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionGradient, he, OAI.Analysis.Calculus.Quaternion.gradientMap, Pi.smul_apply, smul_eq_mul,
    mul_smul, Finset.smul_sum]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_boundary_gradient_of_barrier {d : ℕ} {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : Differentiable ℝ u)
    (hbar : ∀ y ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, B * OAI.Analysis.PDE.Green.physicalFullDefining d a y ≤ u y ∧ u y ≤ 0)
    (hzero : ∀ y, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d y).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d y).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a y = 0 → u y = 0)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (ht : a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0) :
    ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x‖ ≤ B * (40 * ((d : ℝ) + 1) ^ 2 / a) := by
  have hy := physicalNullHeight_on_closed_fiber d a ha x ht.1.le hr.le
  have hY : physicalNullHeight d x ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  have hc : Continuous (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 => ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d y).1‖) :=
    (continuous_fst.comp (OAI.Analysis.PDE.Green.fullPhysicalProjection d).continuous).norm
  have hn : ∀ᶠ y in 𝓝 x, OAI.Analysis.PDE.Green.physicalFullDefining d a y < 0 → y ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a := by
    filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)] with y hy
    exact fun hyr => ⟨hy, hyr⟩
  obtain ⟨b, hb0, hbB, hfactor⟩ := OAI.Analysis.PDE.Dirichlet.boundary_gradient_factor_of_barriers (hu x)
    ((contDiffAt_physicalFullDefining d a x hY).differentiableAt (by simp))
    (hzero x ht hr) hr (physicalFullDefining_fderiv_ne_zero d a ha x ht.1.le ht.2.le hr)
    (le_refl (0 : ℝ)) hB (fun y hy => by simpa only [zero_mul] using hbar y hy) hn
  rw [quaternionGradient_factor_of_fderiv OAI.Analysis.Calculus.Quaternion.threeSlots hfactor, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hb0]
  exact mul_le_mul hbB (physicalFullDefining_gradient_norm_le d a ha x ht.1.le hr.le)
    (norm_nonneg _) hB

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_boundary_gradient_of_local_barrier {d : ℕ} {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0 → DifferentiableAt ℝ u x)
    (hbar : ∀ y ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, B * OAI.Analysis.PDE.Green.physicalFullDefining d a y ≤ u y ∧ u y ≤ 0)
    (hzero : ∀ y, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d y).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d y).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a y = 0 → u y = 0)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (ht : a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0) :
    ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x‖ ≤ B * (40 * ((d : ℝ) + 1) ^ 2 / a) := by
  have hy := physicalNullHeight_on_closed_fiber d a ha x ht.1.le hr.le
  have hY : physicalNullHeight d x ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  have hc : Continuous (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 => ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d y).1‖) :=
    (continuous_fst.comp (OAI.Analysis.PDE.Green.fullPhysicalProjection d).continuous).norm
  have hn : ∀ᶠ y in 𝓝 x, OAI.Analysis.PDE.Green.physicalFullDefining d a y < 0 → y ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a := by
    filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)] with y hy
    exact fun hyr => ⟨hy, hyr⟩
  obtain ⟨b, hb0, hbB, hfactor⟩ := OAI.Analysis.PDE.Dirichlet.boundary_gradient_factor_of_barriers (hu x ht hr.le)
    ((contDiffAt_physicalFullDefining d a x hY).differentiableAt (by simp))
    (hzero x ht hr) hr (physicalFullDefining_fderiv_ne_zero d a ha x ht.1.le ht.2.le hr)
    (le_refl (0 : ℝ)) hB (fun y hy => by simpa only [zero_mul] using hbar y hy) hn
  rw [quaternionGradient_factor_of_fderiv OAI.Analysis.Calculus.Quaternion.threeSlots hfactor, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hb0]
  exact mul_le_mul hbB (physicalFullDefining_gradient_norm_le d a ha x ht.1.le hr.le)
    (norm_nonneg _) hB

end OAI.Analysis.PDE.Concentration
end
end WrapFile0811

noncomputable section WrapFile1879
open Set
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private abbrev fourthJetHolderNorm (X Y : Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ) : Norm (OAI.Analysis.Normed.Function.Holder.HolderMap X Y α) :=
  inferInstance

variable {I : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthJetFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthJetFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthJetSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthJetSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthJetThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthJetThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthJetFourthGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthJetFourthSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthJetNorm {S : Set (EuclideanSpace ℝ I)} {α : ℝ} :
    Norm (OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) :=
  fourthJetHolderNorm _ _ α

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_normal_third_holder
    {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ I)) (u : (EuclideanSpace ℝ I) → ℝ), ContDiff ℝ 4 u → ∀ k : I,
      ∀ (a : (EuclideanSpace ℝ I) → Matrix I I ℝ) (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (T : I → OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2) →
      (∀ p, ‖A p‖ ≤ N) →
      (∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T i) x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q → (∀ i, i ≠ k → ‖T i‖ ≤ M) → ‖R‖ ≤ Q →
      (∀ x : S, μ ≤ a x k k) →
      (∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))
          (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) →
      ∃ W : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)))) x) ∧
            ‖W‖ ≤ C*(M+Q) := by
  classical
  obtain ⟨C,hC,hrecover⟩ := exists_uniform_third_holder (I := I) hα hμ hN
  refine ⟨C,hC,?_⟩
  intro S u hu k a A R T hA hAn hT M Q hM hQ hTn hRn hpos heq
  let B (i : I) := holderEvaluate (T i) (EuclideanSpace.single k 1)
  have hB (i : I) (hi : i ≠ k) (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i) x =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) (EuclideanSpace.single i 1))) x := by
    dsimp only [B]
    rw [value_holderEvaluate, hT i hi x,
      OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian _ (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) _)]
    have hc : OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))
        (EuclideanSpace.single k 1) =
        OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))
          (EuclideanSpace.single i 1) := by
      funext y
      exact OAI.Analysis.PDE.Dirichlet.directionalDerivative_comm (hu.of_le (by norm_num)) _ _ y
    rw [hc]
  have hBn (i : I) (hi : i ≠ k) : ‖B i‖ ≤ M :=
    (holderEvaluate_norm_le _ (by simp)).trans (hTn i hi)
  obtain ⟨Tn,hTnval,hTnnorm⟩ := hrecover S (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))
    (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) _) k a A R B hA hAn hB M Q hM hQ hBn hRn hpos heq
  exact ⟨Tn,hTnval,hTnnorm⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_fourth_holder
    {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ I)) (u : (EuclideanSpace ℝ I) → ℝ), ContDiff ℝ 4 u → ∀ k : I,
      ∀ (a : (EuclideanSpace ℝ I) → Matrix I I ℝ) (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (T : I → OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2) →
      (∀ p, ‖A p‖ ≤ N) →
      (∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T i) x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q → (∀ i, i ≠ k → ‖T i‖ ≤ M) → ‖R‖ ≤ Q →
      (∀ x : S, μ ≤ a x k k) →
      (∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))
          (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) →
      HasFourthHolderBound S α u (C*(M+Q)) := by
  classical
  obtain ⟨C,hC,hrecover⟩ := exists_uniform_normal_third_holder (I := I) hα hμ hN
  let d : ℝ := Fintype.card I
  refine ⟨1+d*(1+C), by dsimp only [d]; positivity, ?_⟩
  intro S u hu k a A R T hA hAn hT M Q hM hQ hTn hRn hpos heq
  obtain ⟨Tn,hTnval,hTnnorm⟩ := hrecover S u hu k a A R T hA hAn hT M Q hM hQ hTn hRn hpos heq
  have hT' : ∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T i) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.basisFun I ℝ i)))) x := by
    simpa only [EuclideanSpace.basisFun_apply] using hT
  have hTnval' : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Tn x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.basisFun I ℝ k)))) x := by
    simpa only [EuclideanSpace.basisFun_apply] using hTnval
  have hb : HasFourthHolderBound S α u (d*(M+C*(M+Q))) :=
    exists_fourth_holder_of_tangential_thirds
    (EuclideanSpace.basisFun I ℝ) k hα u hu T Tn hT' hTnval'
    hM (mul_nonneg hC.le (add_nonneg hM hQ)) hTn hTnnorm
  apply hb.mono
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  nlinarith [mul_nonneg hd hQ]

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1879

noncomputable section WrapFile1880
open Set
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private abbrev fourthTanHolderNorm (X Y : Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ) : Norm (OAI.Analysis.Normed.Function.Holder.HolderMap X Y α) :=
  inferInstance

variable {I : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTanFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTanFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTanSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTanSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTanThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTanThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTanFourthGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTanFourthSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTanNorm {S : Set (EuclideanSpace ℝ I)} {α : ℝ} :
    Norm (OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) :=
  fourthTanHolderNorm _ _ α

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_fourth_holder_of_double_tangential
    {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ I)) (u : (EuclideanSpace ℝ I) → ℝ), ContDiff ℝ 4 u → ∀ k : I,
      ∀ (a : (EuclideanSpace ℝ I) → Matrix I I ℝ) (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (R : I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (B : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2) →
      (∀ p, ‖A p‖ ≤ N) →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B (i,j)) x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ‖B (i,j)‖ ≤ M) → (∀ i, ‖R i‖ ≤ Q) →
      (∀ x : S, μ ≤ a x k k) →
      (∀ i (x : S), OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))
          (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i) x) →
      HasFourthHolderBound S α u (C*(M+Q)) := by
  classical
  obtain ⟨C₃,hC₃,hthird⟩ := exists_uniform_third_holder (I := I) hα hμ hN
  obtain ⟨C₄,hC₄,hfourth⟩ := exists_uniform_fourth_holder (I := I) hα hμ hN
  refine ⟨C₄*(C₃+1), mul_pos hC₄ (by linarith), ?_⟩
  intro S u hu k a A R B hA hAn hB M Q hM hQ hBn hRn hpos heq
  have hbound : 0 ≤ C₃*(M+Q) := mul_nonneg hC₃.le (add_nonneg hM hQ)
  have hex (i : I) : ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)))) x) ∧
      ‖T‖ ≤ C₃*(M+Q) := by
    by_cases hi : i = k
    · exact ⟨0, fun h => (h hi).elim, by simpa only [norm_zero] using hbound⟩
    · obtain ⟨T,hT,hTn⟩ := hthird S (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))
        (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) _) k a A (R i) (fun j => B (i,j))
        hA hAn (hB i hi) M Q hM hQ (hBn i hi) (hRn i) hpos (heq i)
      exact ⟨T, fun _ => hT, hTn⟩
  choose T hT hTn using hex
  have hW := hfourth S u hu k a A (R k) T hA hAn hT
    (C₃*(M+Q)) Q hbound hQ (fun i _ => hTn i) (hRn k) hpos (heq k)
  apply hW.mono
  have hinner : C₃*(M+Q)+Q ≤ (C₃+1)*(M+Q) := by nlinarith
  calc
    C₄*(C₃*(M+Q)+Q) ≤ C₄*((C₃+1)*(M+Q)) := mul_le_mul_of_nonneg_left hinner hC₄.le
    _ = (C₄*(C₃+1))*(M+Q) := by ring

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1880

noncomputable section WrapFile1881
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder

variable {m : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthOperator1Group : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthOperator1Space : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthOperator2Group : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthOperator2Space : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthOperatorEndGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthOperatorEndSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_fourth_holder_of_operator
    {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ (Fin m))) (u : (EuclideanSpace ℝ (Fin m)) → ℝ), ContDiff ℝ 4 u → ∀ k : Fin m,
      ∀ (a : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (A : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) α)
        (R : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (B : Fin m × Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = a x) → ‖A‖ ≤ N →
      (∀ x : S, (a x).toLinearMap.IsSymmetric) →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B (i,j)) x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ‖B (i,j)‖ ≤ M) → (∀ i, ‖R i‖ ≤ Q) →
      (∀ x : S, μ ≤ inner ℝ (a x (EuclideanSpace.single k 1)) (EuclideanSpace.single k 1)) →
      (∀ i (x : S), ellipticTrace a
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))
          (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i) x) →
      HasFourthHolderBound S α u (C*(M+Q)) := by
  obtain ⟨C,hC,hrecover⟩ := exists_uniform_fourth_holder_of_double_tangential
    (I := Fin m) hα hμ hN
  refine ⟨C,hC,?_⟩
  intro S u hu k a A R B hA hAn hsym hB M Q hM hQ hBn hRn hpos heq
  let AM := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrixCLM A
  have hAM : ‖AM‖ ≤ N := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrixCLM A).trans
    exact (mul_le_mul_of_nonneg_right OAI.Analysis.PDE.Schauder.norm_euclideanCoefficientMatrixCLM_le
      (norm_nonneg A)).trans (by simpa only [one_mul] using hAn)
  let AC (p : Fin m × Fin m) := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Schauder.matrixEntryCLM p.1 p.2) AM
  have hAC (p : Fin m × Fin m) : ‖AC p‖ ≤ N :=
    (matrix_entry_holder_norm_le hα AM p.1 p.2).trans hAM
  have hACval (p : Fin m × Fin m) (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (AC p) x =
      OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (a x) p.1 p.2 := by
    change OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) p.1 p.2 = _
    rw [hA]
  apply hrecover S u hu k (fun y => OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (a y)) AC R B
    hACval hAC hB M Q hM hQ hBn hRn hpos
  intro i x
  have hq : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) (EuclideanSpace.single k 1)) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative
      (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 3) (by norm_num) _) (m := 2) (by norm_num) _
  exact (OAI.Analysis.PDE.Schauder.ellipticTrace_eq_nondivergenceOperator a _ hq x (hsym x)).symm.trans (heq i x)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1881

noncomputable section WrapFile0775
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_input_solution_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
      (h L : ℝ), 0 < h → h ≤ 1 → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ), (∀ k, 0 < κ k) →
      (∀ k i, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3), z (0, 0) = 0 →
      h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ → ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ (basis : Basis (Fin (n + 2)) ℝ (Fin (n + 2) → ℝ))
        (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ) (lam : ℝ), 0 ≤ lam →
      ContDiffOn ℝ 2 u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0} →
      ContinuousOn u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0} →
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis u →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 → u y = 0) →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun w => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) y) =
        lam * (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) →
      ∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 →
        -u y ≤ C * L ^ (1 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) := by
  obtain ⟨Cs, hCs, hsup⟩ := packet_sector_input_sup hK hpos A hA
  obtain ⟨c, hc, hsolution⟩ := physical_input_solution_bound n
  obtain ⟨C, hC, hcoef⟩ := exists_input_barrier_coefficient (n + 1) (by omega) hCs hc
  refine ⟨C, hC, ?_⟩
  intro R h L hh hh1 hL ι _ κ cR cI v hκ hm hfreq hsector hnorm z hz ht ht'
    basis u lam hlam hu huc huper hubd hPDE y hy
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let b : ℝ := C * L ^ (1 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1))
  have hb : 0 < b := mul_pos hC (Real.rpow_pos_of_pos hL0 _)
  have hdensity (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hw : spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) w < 0) :
      (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) 0 0).re ≤
        (b * (c / (h * L) ^ 2)) ^ (n + 1) := by
    rw [physicalLatticeCurrent_input_density R h (h * L) κ cR cI v z hz]
    have hs' := hsup R h L hh hL κ cR cI v hκ hm hfreq hsector 0 1 hnorm
      (OAI.Analysis.PDE.Green.energyComplexTime z) ht ht' (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) w) hw.le
      (physicalSpatialRealVector (n + 1) w)
    simp only [one_pow, mul_one] at hs'
    exact hs'.trans (by simpa only [b, Nat.cast_add, Nat.cast_one] using hcoef h L hh hh1 hL)
  exact (hsolution (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) (mul_pos hh hL0) ht ht'
    basis u (fun w => (physicalLatticeCurrent R h (h * L) κ cR cI v
      (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) 0 0).re) b lam hb hlam hu huc huper hubd hPDE hdensity y hy).2

end OAI.Analysis.PDE.Concentration
end
end WrapFile0775

noncomputable section WrapFile0777
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_input_X0_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
      (h L : ℝ), 0 < h → h ≤ 1 → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (m : ι → Option (Fin (n + 1)) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3), z (0, 0) = 0 →
      h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ → ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ (basis : Basis (Fin (n + 2)) ℝ (Fin (n + 2) → ℝ))
        (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ) (lam : ℝ), 0 ≤ lam →
      ContDiffOn ℝ 2 u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0} →
      ContinuousOn u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0} →
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis u →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 → u y = 0) →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 → u y ≤ 0) →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun w => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) y) =
        lam * (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) →
      (∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0},
        ∫ y in physicalSpatialCell R,
          (-u (spatialPacketEmbedding (n + 1) y q)) *
            (physicalLatticeCurrent R h (h * L) κ cR cI v
              (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (spatialPacketEmbedding (n + 1) y q)) 0 0).re) ≤
        C * L ^ (1 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
          (h ^ 2 * L ^ (n + 3) * (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) +
            volume.real (physicalSpatialCell R) * h ^ (50 * (n + 2))) := by
  obtain ⟨Cu, hCu, hsol⟩ := packet_input_solution_bound hK hpos A hA
  obtain ⟨Cw, hCw, hweight⟩ := packet_weighted_input_density hK hpos A hA
  refine ⟨Cw * Cu, mul_pos hCw hCu, ?_⟩
  intro R h L hh hh1 hL ι _ κ cR cI v m hinj hκ hm hfreq hsector hnorm z hz ht ht'
    basis u lam hlam hu huc huper hubd hu0 hPDE
  have hb := hsol R h L hh hh1 hL κ cR cI v hκ (fun k i => ⟨m k i, hm k i⟩)
    hfreq hsector hnorm z hz ht ht' basis u lam hlam hu huc huper hubd hPDE
  let B := Cu * L ^ (1 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1))
  have hB : 0 ≤ B := mul_nonneg hCu.le (Real.rpow_nonneg (by linarith) _)
  have hw (q : Option (Fin (n + 1)) → ℂ)
      (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0)
      (y : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) :
      0 ≤ -u (spatialPacketEmbedding (n + 1) y q) ∧ -u (spatialPacketEmbedding (n + 1) y q) ≤ B := by
    have he := spatialPacketEmbedding_defining (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y q
    have hr : spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z)
        (spatialPacketEmbedding (n + 1) y q) < 0 := he ▸ hq
    exact ⟨neg_nonneg.mpr (hu0 _ hr), hb _ hr.le⟩
  have hfinal := hweight R h L hh hL κ cR cI v m hinj hκ hm hfreq hsector 0
    (OAI.Analysis.PDE.Green.energyComplexTime z) ht ht' (fun q y => -u (spatialPacketEmbedding (n + 1) y q)) B hB hw
  simp_rw [physicalLatticeCurrent_input_density_embedding R h (h * L) κ cR cI v z hz]
  convert hfinal using 1 ; dsimp only [B] ; ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0777

noncomputable section WrapFile0780
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem input_regularization_absorb (d : ℕ) {h L V E C : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hL : 1 ≤ L) (hV : 0 ≤ V) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hlower : V * h ^ (d + 1) ≤ C * E) :
    V * h ^ (50 * (d + 1)) ≤ C * (h ^ 2 * L ^ (d + 2) * E) := by
  have hp := pow_le_pow_of_le_one hh.le hh1 (by omega : (d + 1) + 2 ≤ 50 * (d + 1))
  calc
    _ ≤ V * h ^ ((d + 1) + 2) := mul_le_mul_of_nonneg_left hp hV
    _ = h ^ 2 * (V * h ^ (d + 1)) := by rw [pow_add]; ring
    _ ≤ h ^ 2 * (C * E) := mul_le_mul_of_nonneg_left hlower (sq_nonneg h)
    _ ≤ C * (h ^ 2 * L ^ (d + 2) * E) := by
      have hpow : 1 ≤ L ^ (d + 2) := one_le_pow₀ hL
      have := mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg hC (sq_nonneg h)) hE)
      nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_input_X0_normalized {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h L : ℝ), 0 < h → h ≤ 1 → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (m : ι → Option (Fin (n + 1)) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      (∀ b < (1 : ℝ), ∃ y, b < ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) →
      ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3), z (0, 0) = 0 →
      h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ → ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ (basis : Basis (Fin (n + 2)) ℝ (Fin (n + 2) → ℝ))
        (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ) (lam : ℝ), 0 ≤ lam →
      ContDiffOn ℝ 2 u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0} →
      ContinuousOn u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0} →
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis u →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 → u y = 0) →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 → u y ≤ 0) →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun w => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) y) =
        lam * (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) →
      (∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0},
        ∫ y in physicalSpatialCell R,
          (-u (spatialPacketEmbedding (n + 1) y q)) *
            (physicalLatticeCurrent R h (h * L) κ cR cI v
              (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (spatialPacketEmbedding (n + 1) y q)) 0 0).re) ≤
        C * h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
          (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) := by
  obtain ⟨CX, hCX, hX⟩ := packet_input_X0_bound hK hpos A hA
  obtain ⟨CN, hCN, hN⟩ := compact_angular_energy_lower hK
  refine ⟨CX * (1 + CN), by positivity, ?_⟩
  intro R hR h L hh hh1 hL ι _ κ cR cI v m hinj hκ hm hfreq hsector hnorm hnorm'
    z hz ht ht' basis u lam hlam hu huc huper hubd hu0 hPDE
  have hlower := hN R hR h hh hh1 (fun i => packetSpatialFrequency (κ i) (v i)) m
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) 0)
    hinj hfreq hm hnorm'
  change volume.real (physicalSpatialCell R) * h ^ (n + 2) ≤
    CN * ∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2 at hlower
  have herr := input_regularization_absorb (n + 1) hh hh1 hL
    (show 0 ≤ volume.real (physicalSpatialCell R) from ENNReal.toReal_nonneg)
    (show 0 ≤ ∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2 from
      integral_nonneg fun y => sq_nonneg _) hCN.le hlower
  have hx := hX R h L hh hh1 hL κ cR cI v m hinj hκ hm hfreq hsector hnorm
    z hz ht ht' basis u lam hlam hu huc huper hubd hu0 hPDE
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let p : ℝ := 1 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)
  have hpow : L ^ p * L ^ (n + 3) =
      L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
    congr 1
    dsimp only [p]
    push_cast
    ring
  apply hx.trans
  calc
    _ ≤ CX * L ^ p * ((1 + CN) *
        (h ^ 2 * L ^ (n + 3) * (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2))) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCX.le (Real.rpow_nonneg hL0.le _))
      nlinarith
    _ = CX * (1 + CN) * h ^ 2 * (L ^ p * L ^ (n + 3)) *
        (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) := by ring
    _ = _ := by rw [hpow]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0780

noncomputable section WrapFile0803
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialCell_volume_pos {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    0 < volume.real (physicalSpatialCell R) := by
  rw [physicalSpatialCell_volume]
  let e : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d :=
    R.trans ((LinearEquiv.smulOfNeZero ℝ (OAI.Analysis.Calculus.Current.SpatialSpace d) 100 (by norm_num)).toContinuousLinearEquiv)
  exact abs_pos.mpr e.toLinearEquiv.isUnit_det'.ne_zero

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_coefficient_le_one {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hinj : Function.Injective m)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100)
    (hnorm : ∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) (k : ι) :
    ‖(⟨cR k, cI k⟩ : ℂ)‖ ≤ 1 := by
  have hfinite : volume (physicalSpatialCell R) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedPhysicalSpatialCell R).measure_ne_top
      (measure_mono (physicalSpatialCell_subset_closed R))
  have hi : Integrable (fun _ : OAI.Analysis.Calculus.Current.SpatialSpace d => (1 : ℝ)) (volume.restrict (physicalSpatialCell R)) :=
    integrableOn_const hfinite
  have hb := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun y => sq_nonneg ‖packetBaseWave κ cR cI v 0 y‖) hi
    (Filter.Eventually.of_forall fun y => by nlinarith [hnorm y, norm_nonneg (packetBaseWave κ cR cI v 0 y)])
  rw [integral_sq_packetBaseWave R κ cR cI v m hinj hm 0, integral_const] at hb
  simp only [smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at hb
  rw [← physicalSpatialCell_volume] at hb
  have hsum : (∑ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ^ 2) ≤ 1 := by
    nlinarith [physicalSpatialCell_volume_pos R]
  have hk := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖(⟨cR j, cI j⟩ : ℂ)‖)
    (Finset.mem_univ k)
  nlinarith [norm_nonneg (⟨cR k, cI k⟩ : ℂ)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_packet_frequency_bound {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)} (hK : IsCompact K) :
    ∃ F : ℝ, 0 < F ∧ ∀ {h κ : ℝ} (v : Fin d → ℝ), 0 < h → 0 < κ →
      h • packetSpatialFrequency κ v ∈ K → κ ≤ F / h := by
  obtain ⟨D, hD⟩ := (hK.image continuous_gaussianFrequencyK).isBounded.exists_norm_le
  refine ⟨max D 0 + 1, by positivity, ?_⟩
  intro h κ v hh hκ hf
  have hb := hD _ (Set.mem_image_of_mem gaussianFrequencyK hf)
  rw [gaussianFrequencyK_smul hh.le, gaussianFrequencyK_packet hκ.le] at hb
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hh hκ)] at hb
  apply (le_div_iff₀ hh).mpr
  nlinarith [le_max_left D 0]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_velocity_bound {d : ℕ} {h κ : ℝ} (v : Fin d → ℝ)
    (hh : 0 < h) (hκ : 0 < κ)
    (hv : ‖gaussianVelocity (h • packetSpatialFrequency κ v)‖ ≤ 1 / 40) :
    (∑ i, |v i| ^ 2) ≤ 1 / 1600 := by
  rw [gaussianVelocity_smul hh.ne' hh.le] at hv
  have he : ‖gaussianVelocity (packetSpatialFrequency κ v)‖ ^ 2 = ∑ i, |v i| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [gaussianVelocity_packet_apply hκ, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [norm_nonneg (gaussianVelocity (packetSpatialFrequency κ v))]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0803

noncomputable section WrapFile0818
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_zero_of_supNorm_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hinj : Function.Injective m)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100)
    (hP : packetSupNorm κ cR cI v = 0) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    packetBaseWave κ cR cI v x y = 0 := by
  have hz (y : OAI.Analysis.Calculus.Current.SpatialSpace d) : packetBaseWave κ cR cI v 0 y = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm ((norm_packet_le_sup κ cR cI v y).trans_eq hP) (norm_nonneg _)
  have hE : (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) = 0 := by
    simp [hz]
  rw [integral_sq_packetBaseWave R κ cR cI v m hinj hm 0] at hE
  have hJ : 0 < |LinearMap.det (spatialCellMap R).toLinearMap| := by
    rw [← physicalSpatialCell_volume]
    exact physicalSpatialCell_volume_pos R
  have hsum : (∑ i, ‖(⟨cR i, cI i⟩ : ℂ)‖ ^ 2) = 0 :=
    (mul_eq_zero.mp hE).resolve_left hJ.ne'
  have hc (i : ι) : ‖(⟨cR i, cI i⟩ : ℂ)‖ = 0 := by
    have hi := Finset.single_le_sum
      (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖(⟨cR j, cI j⟩ : ℂ)‖) (Finset.mem_univ i)
    rw [hsum] at hi
    nlinarith [norm_nonneg (⟨cR i, cI i⟩ : ℂ)]
  unfold packetBaseWave finiteWave
  apply Finset.sum_eq_zero
  intro i hi
  have hp : OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x = 0 := by
    apply norm_eq_zero.mp
    rw [OAI.Analysis.Calculus.Current.phaseComplex_norm, hc]
  dsimp only
  rw [hp, zero_mul]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0818

noncomputable section WrapFile1886
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthIso1Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthIso1Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthIso2Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthIso2Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthIso3Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthIso3Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthIso4Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthIso4Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quadrilinear_norm_le_of_apply
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ q v w z, ‖T q v w z‖ ≤ C*‖q‖*‖v‖*‖w‖*‖z‖) : ‖T‖ ≤ C := by
  apply T.opNorm_le_bound hC
  intro q
  exact trilinear_norm_le_of_apply (T q) (mul_nonneg hC (norm_nonneg q)) (h q)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quadrilinear_norm_le_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ q v w z, T q v w z = U (e q) (e v) (e w) (e z)) : ‖T‖ ≤ ‖U‖ := by
  apply T.opNorm_le_bound (norm_nonneg U)
  intro q
  calc
    ‖T q‖ ≤ ‖U (e q)‖ := trilinear_norm_le_isometric_pullback e (T q) (U (e q)) (h q)
    _ ≤ ‖U‖*‖e q‖ := U.le_opNorm (e q)
    _ = ‖U‖*‖q‖ := by rw [e.norm_map]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quadrilinear_norm_eq_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ q v w z, T q v w z = U (e q) (e v) (e w) (e z)) : ‖T‖ = ‖U‖ := by
  apply le_antisymm (quadrilinear_norm_le_isometric_pullback e T U h)
  apply quadrilinear_norm_le_isometric_pullback e.symm U T
  intro q v w z
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (h (e.symm q) (e.symm v) (e.symm w) (e.symm z)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourth_fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 4 u) (x q v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) x q v w z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e x) (e q) (e v) (e w) (e z) := by
  rw [OAI.Analysis.PDE.Elliptic.fourth_derivative_directional_third _ (hu.comp e.contDiff),
    directional_isometry_comp e u (hu.differentiable (by norm_num)) q]
  rw [third_fderiv_isometry_comp e _ (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) (e q))]
  rw [OAI.Analysis.PDE.Elliptic.fourth_derivative_directional_third u hu]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_fourth_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 4 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) x‖ =
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e x)‖ :=
  quadrilinear_norm_eq_isometric_pullback e _ _ (fourth_fderiv_isometry_comp e u hu x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_fourth_sub_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 4 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) y‖ =
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e x)-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e y)‖ := by
  apply quadrilinear_norm_eq_isometric_pullback e
  intro q v w z
  simp only [sub_apply,fourth_fderiv_isometry_comp e u hu]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1886

noncomputable section WrapFile1887
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTransport1Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTransport1Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTransport2Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTransport2Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTransport3Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTransport3Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTransport4Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthTransport4Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourth_holder_isometry (e : E ≃ₗᵢ[ℝ] F) {K : Set F} {α M : ℝ}
    (hα : 0 ≤ α) (u : F → ℝ) (hu : ContDiff ℝ 4 u)
    (h : OAI.Analysis.PDE.Elliptic.HasFourthHolderBound K α u M) :
    OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (e ⁻¹' K) α (u ∘ e) M := by
  obtain ⟨T,hT,hTn⟩ := h
  have hM : 0 ≤ M := (norm_nonneg T).trans hTn
  have hu₁ : ContDiff ℝ 3 (fderiv ℝ (u ∘ e)) := (hu.comp e.contDiff).fderiv_right (by norm_num)
  have hu₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (u ∘ e))) := hu₁.fderiv_right (by norm_num)
  have hu₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) := hu₂.fderiv_right (by norm_num)
  apply OAI.Analysis.Normed.Function.Holder.exists_holder_field_of_bounds hα hM _
    (hu₃.continuous_fderiv one_ne_zero).continuousOn
  · intro x hx
    rw [norm_fourth_isometry_comp e u hu,← hT ⟨e x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T _).trans hTn
  · intro x hx y hy
    rw [norm_fourth_sub_isometry_comp e u hu,← hT ⟨e x,hx⟩,← hT ⟨e y,hy⟩]
    have hh := (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T ⟨e x,hx⟩ ⟨e y,hy⟩).trans
      (mul_le_mul_of_nonneg_right hTn (Real.rpow_nonneg dist_nonneg _))
    simpa only [Subtype.dist_eq,e.isometry.dist_eq,dist_eq_norm] using hh

end OAI.Analysis.PDE.Schauder
end
end WrapFile1887

noncomputable section WrapFile1888
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_operator_holder_isometry (e : E ≃ₗᵢ[ℝ] F)
    {S : Set F} {α : ℝ} (hα : 0 ≤ α) (a : F → F →L[ℝ] F)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap S (F →L[ℝ] F) α)
    (hA : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = a x) :
    ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) (E →L[ℝ] E) α, ‖B‖ ≤ ‖A‖ ∧
      ∀ x : e ⁻¹' S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.PDE.Dirichlet.isometryConjugate e (a (e x)) := by
  let ι : (e ⁻¹' S) → S := fun x => ⟨e x,x.property⟩
  have hι : Continuous ι := by fun_prop
  let f : (e ⁻¹' S) → E →L[ℝ] E := fun x => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.Normed.Function.Holder.HolderMap.value A (ι x))
  have hf : Continuous f :=
    continuous_const.clm_comp (((OAI.Analysis.Normed.Function.Holder.HolderMap.value A).continuous.comp hι).clm_comp continuous_const)
  have hn (x : e ⁻¹' S) : ‖f x‖ ≤ ‖A‖ := by
    change ‖OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.Normed.Function.Holder.HolderMap.value A (ι x))‖ ≤ _
    rw [OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le A _
  have hh (x y : e ⁻¹' S) : ‖f x-f y‖ ≤ ‖A‖*dist x y^α := by
    change ‖OAI.Analysis.PDE.Dirichlet.isometryConjugate e _-OAI.Analysis.PDE.Dirichlet.isometryConjugate e _‖ ≤ _
    rw [← OAI.Analysis.PDE.Dirichlet.isometryConjugate_sub,OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate]
    simpa only [ι,Subtype.dist_eq,e.isometry.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le A (ι x) (ι y)
  let v := BoundedContinuousFunction.ofNormedAddCommGroup f hf ‖A‖ hn
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh,?_,?_⟩
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα v (norm_nonneg A) hh).trans
    exact max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf (norm_nonneg A) hn) le_rfl
  · intro x
    change OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.Normed.Function.Holder.HolderMap.value A (ι x)) = _
    rw [hA]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_double_second_holder_isometry (e : E ≃ₗᵢ[ℝ] F)
    (u : F → ℝ) (hu : ContDiff ℝ 4 u) (v w : E) {S : Set F} {α : ℝ}
    (hα : 0 ≤ α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap S (F →L[ℝ] F →L[ℝ] ℝ) α)
    (hB : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) (e w))) x) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) (E →L[ℝ] E →L[ℝ] ℝ) α, ‖H‖ ≤ ‖B‖ ∧
      ∀ x : e ⁻¹' S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v) w)) x := by
  have hq : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) (e w)) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative
      (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 3) (by norm_num) _) (by norm_num) _
  obtain ⟨H,hH,hHn⟩ := OAI.Analysis.PDE.Schauder.exists_second_holder_isometry e _ hq hα B hB
  refine ⟨H,hHn,?_⟩
  intro x
  rw [OAI.Analysis.PDE.Schauder.double_directional_isometry_comp e u (hu.of_le (by norm_num))]
  exact hH x

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_fourth_holder_in_frame
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set E) (u : E → ℝ), ContDiff ℝ 4 u → ∀ k : Fin m,
      ∀ (a : E → E →L[ℝ] E) (A : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
        (R : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (B : Fin m × Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = a x) → ‖A‖ ≤ N →
      (∀ x : S, (a x).toLinearMap.IsSymmetric) →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B (i,j)) x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e (EuclideanSpace.single i 1)))
          (e (EuclideanSpace.single j 1)))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ‖B (i,j)‖ ≤ M) → (∀ i, ‖R i‖ ≤ Q) →
      (∀ x : S, μ ≤ inner ℝ (a x (e (EuclideanSpace.single k 1)))
        (e (EuclideanSpace.single k 1))) →
      (∀ i (x : S), ellipticTrace a
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e (EuclideanSpace.single i 1)))
          (e (EuclideanSpace.single k 1))) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i) x) →
      HasFourthHolderBound S α u (C*(M+Q)) := by
  classical
  obtain ⟨C,hC,hrecover⟩ := exists_uniform_fourth_holder_of_operator (m := m) hα hμ hN
  refine ⟨C,hC,?_⟩
  intro S u hu k a A R B hA hAn hsym hB M Q hM hQ hBn hRn hpos heq
  obtain ⟨A',hA'n,hA'⟩ := exists_operator_holder_isometry e hα a A hA
  have hRex (i : Fin m) := OAI.Analysis.PDE.Schauder.exists_double_equation_isometry e a u hu hα
    (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (R i) (heq i)
  choose R' hR'n hR' using hRex
  have hBex (p : Fin m × Fin m) :
      ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α, ‖H‖ ≤ M ∧
        (p.1 ≠ k → p.2 ≠ k → ∀ x : e ⁻¹' S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
            (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) (EuclideanSpace.single p.1 1))
            (EuclideanSpace.single p.2 1))) x) := by
    by_cases hi : p.1 = k
    · exact ⟨0,by simpa only [norm_zero] using hM,fun hn => (hn hi).elim⟩
    by_cases hj : p.2 = k
    · exact ⟨0,by simpa only [norm_zero] using hM,fun _ hn => (hn hj).elim⟩
    obtain ⟨H,hHn,hH⟩ := exists_double_second_holder_isometry e u hu
      (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1) hα (B p)
      (hB p.1 hi p.2 hj)
    exact ⟨H,hHn.trans (hBn p.1 hi p.2 hj),fun _ _ => hH⟩
  choose B' hB'n hB' using hBex
  have hflat := hrecover (e ⁻¹' S) (u ∘ e) (hu.comp e.contDiff) k
    (fun y => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (a (e y))) A' R' B' hA' (hA'n.trans hAn)
    (fun x => OAI.Analysis.PDE.Dirichlet.isometryConjugate_isSymmetric e _ (hsym ⟨e x,x.property⟩))
    (fun i hi j hj => hB' (i,j) hi hj) M Q hM hQ
    (fun i _ j _ => hB'n (i,j)) (fun i => (hR'n i).trans (hRn i))
    (fun x => by rw [OAI.Analysis.PDE.Dirichlet.inner_isometryConjugate]; exact hpos ⟨e x,x.property⟩) hR'
  have hphys := OAI.Analysis.PDE.Schauder.fourth_holder_isometry e.symm hα (u ∘ e) (hu.comp e.contDiff) hflat
  have hset : e.symm ⁻¹' (e ⁻¹' S) = S := by ext x; simp
  have hfun : (u ∘ e) ∘ e.symm = u := by funext x; simp
  rw [hset,hfun] at hphys
  exact hphys

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1888

noncomputable section WrapFile1890
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.SmoothExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthAssembly1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthAssembly1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthAssembly2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthAssembly2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthAssembly3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthAssembly3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pullback_operator_isSymmetric (J A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    (pullbackEllipticOperator J A).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (J (A (J.adjoint x))) y = inner ℝ x (J (A (J.adjoint y)))
  rw [← J.adjoint_inner_right, ← J.adjoint_inner_left]
  exact hA _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fourth_chart_bound
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 3 P)
    {S Ω K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K} {α μ N : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (u : E → ℝ), ContDiff ℝ 4 u →
      ∀ (T : Fin m → E → E), (∀ i, ContDiff ℝ 3 (T i)) → ∀ k : Fin m,
      (∀ z ∈ S, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      (∀ i z, z ∈ S → T i =ᶠ[𝓝 (G z)] chartTangentField G P (e (EuclideanSpace.single i 1))) →
      ∀ (A : E → E →L[ℝ] E) (Ac : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Ac x =
        pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))) → ‖Ac‖ ≤ N →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x : S, μ ≤ inner ℝ
        (pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))
          (e (EuclideanSpace.single k 1))) (e (EuclideanSpace.single k 1))) →
      ∀ (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap S E α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ G))) x) →
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = inverseChartDrift A G P x) →
      ∀ M Q : ℝ, 0 ≤ M → 0 ≤ Q →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
        ‖U‖ ≤ M ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = fieldDerivative (fieldDerivative u (T i)) (T j) x) ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x =
          fderiv ℝ (fieldDerivative (fieldDerivative u (T i)) (T j)) x) ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
          fderiv ℝ (fderiv ℝ (fieldDerivative (fieldDerivative u (T i)) (T j))) x)) →
      ∀ F : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α,
      (∀ i, ‖F i‖ ≤ Q) →
      (∀ i (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x =
        ellipticTrace A (fieldDerivative (fieldDerivative u (T i)) (T k)) (G x)) →
      HasFourthHolderBound S α (u ∘ G) (C*(M+Q+2*‖D‖*‖V‖)) := by
  classical
  obtain ⟨Ct,hCt,hchart⟩ := exists_double_tangent_chart_holder
    (hG.of_le (by norm_num)) hP hS hSc hGK (hΩK := hΩK) hα hα1
  obtain ⟨Cr,hCr,hrecover⟩ := exists_uniform_fourth_holder_in_frame e hα hμ hN
  refine ⟨Cr*(Ct+1),mul_pos hCr (by linarith),?_⟩
  intro u hu T hT k hinv hTg A Ac hAc hAcn hsym hpos D V hD hV M Q hM hQ hjets F hFn hF
  have hv (i : Fin m) : ‖e (EuclideanSpace.single i 1)‖ ≤ 1 := by simp
  have hRex (i : Fin m) := exists_double_field_chart_source A hG hP hu
    (hT i) ((hT k).of_le (by norm_num)) hα
    (e (EuclideanSpace.single i 1)) (e (EuclideanSpace.single k 1)) (hv i) (hv k)
    hinv (hTg i) (hTg k) (F i) D V (hF i) hD hV
  choose R hR hRn using hRex
  have hBex (p : Fin m × Fin m) :
      ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α, ‖H‖ ≤ Ct*M ∧
        (p.1 ≠ k → p.2 ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
            (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) (e (EuclideanSpace.single p.1 1)))
            (e (EuclideanSpace.single p.2 1)))) x) := by
    by_cases hi : p.1 = k
    · exact ⟨0,by simpa only [norm_zero] using mul_nonneg hCt.le hM,fun hn => (hn hi).elim⟩
    by_cases hj : p.2 = k
    · exact ⟨0,by simpa only [norm_zero] using mul_nonneg hCt.le hM,fun _ hn => (hn hj).elim⟩
    obtain ⟨U,hUn,hU₀,hU₁,hU₂⟩ := hjets p.1 hi p.2 hj
    obtain ⟨H,hH,hHn⟩ := hchart u (T p.1) (T p.2) hu (hT p.1)
      ((hT p.2).of_le (by norm_num))
      (e (EuclideanSpace.single p.1 1)) (e (EuclideanSpace.single p.2 1))
      hinv (hTg p.1) (hTg p.2) U hU₀ hU₁ hU₂
    exact ⟨H,hHn.trans (mul_le_mul_of_nonneg_left hUn hCt.le),fun _ _ => hH⟩
  choose B hBn hB using hBex
  have hQ' : 0 ≤ Q+2*‖D‖*‖V‖ := by positivity
  have hbound := hrecover S (u ∘ G) (hu.comp hG) k
    (fun y => pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y)))
    Ac R B hAc hAcn
    (fun x => pullback_operator_isSymmetric _ _ (hsym (G x) (hGK x.property)))
    (fun i hi j hj => hB (i,j) hi hj) (Ct*M) (Q+2*‖D‖*‖V‖)
    (mul_nonneg hCt.le hM) hQ' (fun i _ j _ => hBn (i,j))
    (fun i => (hRn i).trans (add_le_add (hFn i) le_rfl)) hpos hR
  apply hbound.mono
  calc
    Cr*(Ct*M+(Q+2*‖D‖*‖V‖)) ≤ Cr*((Ct+1)*(M+Q+2*‖D‖*‖V‖)) := by
      apply mul_le_mul_of_nonneg_left _ hCr.le
      nlinarith [mul_nonneg hCt.le hQ']
    _ = Cr*(Ct+1)*(M+Q+2*‖D‖*‖V‖) := by ring

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1890

noncomputable section WrapFile1891
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.SmoothExtension

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fixed_chart_pullback_bound
    (G : E → E) (hG : ContDiff ℝ 1 G) {S K : Set E}
    (hS : IsCompact S) (hSc : Convex ℝ S) (hGK : MapsTo G S K)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ U : OAI.Analysis.Normed.Function.Holder.HolderMap K F α, ∃ V : OAI.Analysis.Normed.Function.Holder.HolderMap S F α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = OAI.Analysis.Normed.Function.Holder.HolderMap.value U ⟨G x,hGK x.property⟩) ∧
      ‖V‖ ≤ C*‖U‖ := by
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn (hG.continuous_fderiv one_ne_zero).continuousOn
  let L := max 1 R
  have hL : 0 ≤ L := le_trans zero_le_one (le_max_left _ _)
  let g : S → K := fun x => ⟨G x,hGK x.property⟩
  have hg : Continuous g := (hG.continuous.comp continuous_subtype_val).subtype_mk _
  have hLip (x y : S) : dist (g x) (g y) ≤ L*dist x y := by
    have he := hSc.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable one_ne_zero z)
      (fun z hz => (hR z hz).trans (le_max_right 1 R)) y.property x.property
    simpa only [g,Subtype.dist_eq,dist_eq_norm] using he
  refine ⟨max 1 (L^α),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro U
  exact OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα U g hg hL hLip

variable {m : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalFourth1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalFourth1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalFourth2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalFourth2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalFourth3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalFourth3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fourth_chart_bound_of_physical_data
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 3 P)
    {S Ω K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K}
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hinv : ∀ z ∈ S, (fun y => P (G y)) =ᶠ[𝓝 z] id)
    {α ell Λ N : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (u : E → ℝ), ContDiff ℝ 4 u →
      ∀ (T : Fin m → E → E), (∀ i, ContDiff ℝ 3 (T i)) → ∀ k : Fin m,
      (∀ i z, z ∈ S → T i =ᶠ[𝓝 (G z)] chartTangentField G P (e (EuclideanSpace.single i 1))) →
      ∀ (A : E → E →L[ℝ] E) (a : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x) → ‖a‖ ≤ N →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ∀ v, ell*‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ K, ∀ v, inner ℝ v (A x v) ≤ Λ*‖v‖^2) →
      ∀ D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ G))) x) →
      ∀ M Q L : ℝ, 0 ≤ M → 0 ≤ Q → 0 ≤ L → ‖D‖ ≤ L →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
        ‖U‖ ≤ M ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = fieldDerivative (fieldDerivative u (T i)) (T j) x) ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x =
          fderiv ℝ (fieldDerivative (fieldDerivative u (T i)) (T j)) x) ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
          fderiv ℝ (fderiv ℝ (fieldDerivative (fieldDerivative u (T i)) (T j))) x)) →
      ∀ R : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α, (∀ i, ‖R i‖ ≤ Q) →
      (∀ i (x : K), OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i) x =
        ellipticTrace A (fieldDerivative (fieldDerivative u (T i)) (T k)) x) →
      HasFourthHolderBound S α (u ∘ G) (C*(M+Q+L)) := by
  obtain ⟨Cc,hCc,hcoeff⟩ := exists_chart_holder_fields_on G P
    (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hS hSc hGK hdiam hα hα1
  obtain ⟨Cp,hCp,hpull⟩ := exists_fixed_chart_pullback_bound (F := ℝ) G
    (hG.of_le (by norm_num)) hS hSc hGK hα
  obtain ⟨J₀,hJ₀⟩ := hS.exists_bound_of_continuousOn
    ((hP.continuous_fderiv (by norm_num)).comp hG.continuous).continuousOn
  obtain ⟨D₀,hD₀⟩ := hS.exists_bound_of_continuousOn (hG.continuous_fderiv (by norm_num)).continuousOn
  let B := max 1 (max J₀ D₀)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hJ z (hz : z ∈ S) : ‖fderiv ℝ P (G z)‖ ≤ B :=
    (hJ₀ z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hDG z (hz : z ∈ S) : ‖fderiv ℝ G z‖ ≤ B :=
    (hD₀ z hz).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hμ : 0 < ell/B^2 := div_pos hell (sq_pos_of_pos hB)
  obtain ⟨Cr,hCr,hchart⟩ := exists_fourth_chart_bound e hG hP hS hSc hGK
    (hΩK := hΩK) hα hα1 hμ (mul_nonneg hCc.le hN)
  refine ⟨Cr*(1+Cp+2*Cc*N),mul_pos hCr (by positivity),?_⟩
  intro u hu T hT k hTg A a ha han hsym hlo hhi D hD M Q L hM hQ hL hDn hjets R hRn hR
  obtain ⟨Ac,V,hAcn,hVn,hAc,hV⟩ := hcoeff A a ha
  have hnormal (x : S) : ell/B^2 ≤ inner ℝ
      (pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))
        (e (EuclideanSpace.single k 1))) (e (EuclideanSpace.single k 1)) := by
    have hi : (fderiv ℝ P (G x)).comp (fderiv ℝ G x) = ContinuousLinearMap.id ℝ E :=
      clm_left_inverse_comm _ _ (inverse_jacobian_of_local_right_inverse
        (hP.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _)
        (hinv x x.property))
    have he := (pullbackEllipticOperator_uniform_bounds _ _ _ hi hB
      (hJ x x.property) (hDG x x.property) hell.le hΛ
      (hlo (G x) (hGK x.property)) (hhi (G x) (hGK x.property))
      (e (EuclideanSpace.single k 1))).1
    rw [real_inner_comm]
    simpa only [e.norm_map,PiLp.norm_single,norm_one,one_pow,mul_one] using he
  have hRex (i : Fin m) := hpull (R i)
  choose R' hR' hR'n using hRex
  have hb := hchart u hu T hT k hinv hTg A Ac hAc
    (hAcn.trans (mul_le_mul_of_nonneg_left han hCc.le)) hsym hnormal
    D V hD hV M (Cp*Q) hM (mul_nonneg hCp.le hQ) hjets R'
    (fun i => (hR'n i).trans (mul_le_mul_of_nonneg_left (hRn i) hCp.le))
    (fun i x => (hR' i x).trans (hR i ⟨G x,hGK x.property⟩))
  have hVbound : ‖V‖ ≤ Cc*N := hVn.trans (mul_le_mul_of_nonneg_left han hCc.le)
  have hCN : 0 ≤ 2*Cc*N := by positivity
  apply hb.mono
  calc
    Cr*(M+Cp*Q+2*‖D‖*‖V‖) ≤ Cr*(M+Cp*Q+(2*Cc*N)*L) := by
      apply mul_le_mul_of_nonneg_left _ hCr.le
      have ht := mul_le_mul (mul_le_mul_of_nonneg_left hDn (by norm_num : (0:ℝ) ≤ 2))
        hVbound (norm_nonneg V) (by positivity : 0 ≤ 2*L)
      nlinarith
    _ ≤ Cr*((1+Cp+2*Cc*N)*(M+Q+L)) := by
      apply mul_le_mul_of_nonneg_left _ hCr.le
      nlinarith [mul_nonneg hCp.le hM,mul_nonneg hCN hM,
        mul_nonneg hCN hQ,mul_nonneg hCp.le hL]
    _ = Cr*(1+Cp+2*Cc*N)*(M+Q+L) := by ring

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1891

noncomputable section WrapFile1811
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeTensor1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeTensor1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeTensor2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeTensor2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeTensor3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeTensor3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeTensor4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeTensor4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem clm_norm_le_card_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] F) (M : ℝ)
    (h : ∀ i, ‖A (b i)‖ ≤ M) : ‖A‖ ≤ (Fintype.card I : ℝ)*M := by
  calc
    _ ≤ ∑ i, ‖A (b i)‖ := OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis b A
    _ ≤ ∑ _i : I, M := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quadrilinear_norm_le_of_coordinates
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (M : ℝ)
    (h : ∀ i j k l, ‖A (b i) (b j) (b k) (b l)‖ ≤ M) :
    ‖A‖ ≤ (Fintype.card I : ℝ)^4*M := by
  calc
    _ ≤ (Fintype.card I : ℝ)*((Fintype.card I : ℝ)*((Fintype.card I : ℝ)*((Fintype.card I : ℝ)*M))) :=
      clm_norm_le_card_mul b A _ (fun i =>
        clm_norm_le_card_mul b (A (b i)) _ (fun j =>
          clm_norm_le_card_mul b (A (b i) (b j)) _ (fun k =>
            clm_norm_le_card_mul b (A (b i) (b j) (b k)) M (h i j k))))
    _ = _ := by ring

omit [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_quadrilinear_holder_of_coordinates
    (b : OrthonormalBasis I ℝ E) {S : Set E} {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (t : S → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (ht : Continuous t)
    (R : I → I → I → I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (hRn : ∀ i j k l, ‖R i j k l‖ ≤ C)
    (hRv : ∀ i j k l (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i j k l) x = t x (b i) (b j) (b k) (b l)) :
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = t x) ∧ ‖Q‖ ≤ (Fintype.card I : ℝ)^4*C := by
  let N := (Fintype.card I : ℝ)^4*C
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hn (x : S) : ‖t x‖ ≤ N := by
    apply quadrilinear_norm_le_of_coordinates b
    intro i j k l
    rw [← hRv i j k l x]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le _ _).trans (hRn i j k l)
  have hh (x y : S) : ‖t x-t y‖ ≤ N*dist x y^α := by
    calc
      _ ≤ (Fintype.card I : ℝ)^4*(C*dist x y^α) := by
        apply quadrilinear_norm_le_of_coordinates b
        intro i j k l
        simp only [sub_apply]
        rw [← hRv i j k l x, ← hRv i j k l y]
        exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le _ _ _).trans
          (mul_le_mul_of_nonneg_right (hRn i j k l) (Real.rpow_nonneg dist_nonneg _))
      _ = N*dist x y^α := by dsimp only [N]; ring
  let Q₀ : S →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup t ht N hn
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα Q₀ hh, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα Q₀ hN hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le ht hN hn) le_rfl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeMap1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeMap1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeMap2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeMap2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeMap3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeMap3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeMap4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeMap4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance

omit [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_composed_fourth_holder
    (b : OrthonormalBasis I ℝ E) {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    {u : E → ℝ} {G : E → E} (hu : ContDiff ℝ 4 u) (hG : ContDiff ℝ 4 G)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (hD : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u (G x))
    (hH : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) (G x))
    (hT : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (G x))
    (hQ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (G x))
    (hJ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ G x)
    (hK : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hL : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x)
    (hV : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) x)
    {R N : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hDn : ‖D‖ ≤ R) (hHn : ‖H‖ ≤ R) (hTn : ‖T‖ ≤ R) (hQn : ‖Q‖ ≤ R)
    (hJn : ‖J‖ ≤ N) (hKn : ‖K‖ ≤ N) (hLn : ‖L‖ ≤ N) (hVn : ‖V‖ ≤ N) :
    HasFourthHolderBound S α (fun y => u (G y)) ((Fintype.card I : ℝ)^4*(15*((2*N)^4*R))) := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ (fun y => u (G y))) := (hu.comp hG).fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y))))) :=
    h₂.fderiv_right (by norm_num)
  apply exists_quadrilinear_holder_of_coordinates b hα (by positivity) _
    ((h₃.continuous_fderiv one_ne_zero).comp continuous_subtype_val)
    (fun i j k l => holderFourthComposeComponent hα D H T Q J K L V (b i) (b j) (b k) (b l))
  · intro i j k l
    exact holderFourthComposeComponent_bound hα D H T Q J K L V hR hN
      hDn hHn hTn hQn hJn hKn hLn hVn
      (b.norm_eq_one i).le (b.norm_eq_one j).le (b.norm_eq_one k).le (b.norm_eq_one l).le
  · intro i j k l x
    rw [value_holderFourthComposeComponent, hD, hH, hT, hQ, hJ, hK, hL, hV]
    exact (fourth_fderiv_comp hu.contDiffAt hG.contDiffAt (b i) (b j) (b k) (b l)).symm

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1811

noncomputable section WrapFile1872
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem exists_add_holder_bound {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ}
    (T B : OAI.Analysis.Normed.Function.Holder.HolderMap X F α) (hT : ‖T‖ ≤ M) :
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap X F α, (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = OAI.Analysis.Normed.Function.Holder.HolderMap.value T x+OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) ∧
      ‖Q‖ ≤ M+‖B‖ :=
  ⟨T+B,fun _ => rfl,(norm_add_le T B).trans (add_le_add hT le_rfl)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSub1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSub1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSub2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSub2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSub3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSub3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSub4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSub4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fixed_fourth_holder [ProperSpace E] {K : Set E} (hK : IsCompact K)
    (u : E → ℝ) (hu : ContDiff ℝ 5 u) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x := by
  have h₁ : ContDiff ℝ 4 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 3 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  have h₄ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u)))) :=
    h₃.fderiv_right (by norm_num)
  exact OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hK _ h₄ hα hα1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourth_fderiv_sub {u v : E → ℝ} (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) (x : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y)))) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x := by
  have hu₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hv₁ : ContDiff ℝ 3 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hu₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := hu₁.fderiv_right (by norm_num)
  have hv₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ v)) := hv₁.fderiv_right (by norm_num)
  have hu₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := hu₂.fderiv_right (by norm_num)
  have hv₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) := hv₂.fderiv_right (by norm_num)
  have heq : fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) =
      fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y := by
    funext y
    exact third_fderiv_sub (hu.of_le (by norm_num)) (hv.of_le (by norm_num)) y
  rw [heq]
  exact fderiv_sub (hu₃.differentiable one_ne_zero x) (hv₃.differentiable one_ne_zero x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restored_fourth_holder {K : Set E} {α M : ℝ} {u v : E → ℝ}
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hT : HasFourthHolderBound K α (fun y => u y-v y) M)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hB : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x) :
    HasFourthHolderBound K α u (M+‖B‖) := by
  obtain ⟨T,hT,hTn⟩ := hT
  obtain ⟨Q,hQ,hQn⟩ := exists_add_holder_bound T B hTn
  refine ⟨Q,?_,hQn⟩
  intro x
  rw [hQ,hT,hB,fourth_fderiv_sub hu hv]
  exact sub_add_cancel _ _

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1872
