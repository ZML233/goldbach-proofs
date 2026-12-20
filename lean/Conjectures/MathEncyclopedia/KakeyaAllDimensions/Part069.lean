import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part047
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part055
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part056
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part057
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part059
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part060

noncomputable section WrapFile1210
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_cellGradient_comm {φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (v x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    fderiv ℝ (OAI.Analysis.PDE.Variational.cellGradient φ) x v =
      OAI.Analysis.PDE.Variational.cellGradient (fun y ↦ fderiv ℝ φ y v) x := by
  ext i
  have hi := ((EuclideanSpace.proj i).hasFDerivAt.comp x
    ((contDiff_cellGradient hφ).differentiable (by simp) x).hasFDerivAt).fderiv
  have he : fderiv ℝ (fun y ↦ OAI.Analysis.PDE.Variational.cellGradient φ y i) x v =
      (fderiv ℝ (OAI.Analysis.PDE.Variational.cellGradient φ) x v) i := by
    exact congrArg (fun L ↦ L v) hi
  rw [← he]
  exact OAI.Analysis.PDE.Dirichlet.directionalDerivative_comm (hφ.of_le (by simp)) v (Pi.single i 1) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_cellGradient_subset (φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :
    tsupport (OAI.Analysis.PDE.Variational.cellGradient φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra hn
  apply hx
  ext i
  simp [OAI.Analysis.PDE.Variational.cellGradient, fderiv_of_notMem_tsupport ℝ hn]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakDivergenceEquation.differentiate
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    {H Hd : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f fd : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f)
    (hH : HasWeakDirectionalDerivativeOn volume Ω v H Hd)
    (hf : HasWeakDirectionalDerivativeOn volume Ω v f fd) :
    WeakDivergenceEquation Ω Hd fd := by
  intro φ hφ hs hsub
  have hψ : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ φ x v) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hψs : HasCompactSupport (fun x ↦ fderiv ℝ φ x v) := hs.fderiv_apply ℝ v
  have hψsub : tsupport (fun x ↦ fderiv ℝ φ x v) ⊆ Ω := by
    apply Subset.trans (b := tsupport φ) _ hsub
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    apply support_fderiv_subset ℝ
    intro hz
    apply hx
    change fderiv ℝ φ x v = 0
    rw [hz, zero_apply]
  have heH := hH (OAI.Analysis.PDE.Variational.cellGradient φ) ((contDiff_cellGradient hφ).of_le (by simp))
    (hasCompactSupport_cellGradient hs) ((tsupport_cellGradient_subset φ).trans hsub)
  have hef := hf φ (hφ.of_le (by simp)) hs hsub
  simp only [RCLike.inner_apply, conj_trivial] at hef
  have hef' : (∫ x, fd x * φ x) = -(∫ x, f x * fderiv ℝ φ x v) := by
    simpa only [mul_comm] using hef
  simp_rw [fderiv_cellGradient_comm hφ] at heH
  rw [hweak _ hψ hψs hψsub] at heH
  exact heH.trans hef'.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakDivergenceEquation.differentiate_coefficient
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A)
    (G Gj : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {f fd : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (G x)) f)
    (hG : HasWeakDirectionalDerivativeOn volume Ω v G Gj)
    (hf : HasWeakDirectionalDerivativeOn volume Ω v f fd) :
    WeakDivergenceEquation Ω
      (fun x ↦ A x (Gj x) + fderiv ℝ A x v (G x)) fd :=
  hweak.differentiate (hG.operator_apply volume A hA G Gj) hf

end OAI.Analysis.PDE.Weak
end
end WrapFile1210

noncomputable section WrapFile1279
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem local_halfspace_tangential_H1_derivative
    (ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam Λ D K L : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < ℓ x})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
     {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hweak : WeakDivergenceEquation ({x | 0 < ℓ x} ∩ U)
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hsub : tsupport η ⊆ U)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hηL : ∀ x, ‖fderiv ℝ η x‖ ≤ L)
    (j : Fin (m + 1)) (htangent : ℓ (Pi.single j 1) = 0) :
    ∃ q : H1Pair m, q ∈ H1Zero {x | 0 < ℓ x} ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by simp)) hηM hηK p).1 q.1 ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by simp)) hηM hηK p).2 q.2 := by
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m)
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
  let v : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  have hv : ‖v‖ = 1 := by simp [v, Pi.norm_single]
  obtain ⟨s, hs0, hsn, hshift⟩ :=
    exists_small_backward_shifts hs.isCompact hU hsub v hv.le
  obtain ⟨J, _, hJ⟩ := exists_cellGradient_derivative_bound hη hs
  have hg : ContDiff ℝ 1 (OAI.Analysis.PDE.Variational.cellGradient η) := (contDiff_cellGradient hη).of_le (by simp)
  let E := ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
    4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam
  have hE : 0 ≤ E := by dsimp [E]; positivity
  apply exists_H1_tangential_derivative_cutoff ℓ p hp η hη hs
    hηM hηK j htangent hs0 hsn (L := L) (J := J) (C := Real.sqrt E)
  · intro n x
    simpa only [hv, mul_one, Real.norm_eq_abs] using
      norm_differenceQuotient_le η (hη.of_le (by simp)) v x (hsn n) (fun t _ => hηL _)
  · intro n x
    simpa only [hv, mul_one] using
      norm_differenceQuotient_le (OAI.Analysis.PDE.Variational.cellGradient η) hg v x (hsn n) (fun t _ => hJ _)
  · intro n
    have hAD : ∀ x, ‖differenceQuotient v (s n) A x‖ ≤ D := by
      intro x
      simpa only [hv, mul_one] using norm_differenceQuotient_le A hA v x (hsn n)
        (fun t _ => hDA _)
    have henergy := local_halfspace_tangential_difference_energy ℓ A hA.continuous hlam hΛ hD hK hAM hell
      p hp f hweak η hη hηM hηK j htangent (hsn n) hAD hsub (hshift n)
    change ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ^ 2 ≤ E at henergy
    nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E,
      norm_nonneg (cutoffL2 η hη.continuous hηM (differenceQuotientL2 volume v (s n) p.2))]

end OAI.Analysis.PDE.Weak
end
end WrapFile1279

noncomputable section WrapFile1500
noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α R : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance liftFinalFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance liftFinalFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance liftFinalSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance liftFinalSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_boundary_jet_lift (k : Fin m) (hα : 0 < α) (hαone : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      (∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0) →
      ∃ W : GlobalC2Holder m α,
        ‖W‖ ≤ C * ‖h‖ ∧ HasCompactSupport (OAI.Analysis.Normed.Function.Holder.fullValue W) ∧
        (∀ x, 2 * R ≤ ‖x‖ → OAI.Analysis.Normed.Function.Holder.fullValue W x = 0) ∧
        (∀ x, x k = 0 → OAI.Analysis.Normed.Function.Holder.fullValue W x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ (OAI.Analysis.Normed.Function.Holder.fullValue W) x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.fullValue W)) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) ∧
        (∀ x, x k = 0 → laplacian (OAI.Analysis.Normed.Function.Holder.fullValue W) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) := by
  let e : (EuclideanSpace ℝ (Fin m)) := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by simp [e]
  let T := boundaryLiftCLM hα hαone e he hR
  refine ⟨‖T‖ + 1, by positivity, ?_⟩
  intro h hs
  have hvalue : OAI.Analysis.Normed.Function.Holder.fullValue (T h) = compactBoundaryLift e R h := by
    funext x
    exact boundaryLiftCLM_value hα hαone e he hR h x
  refine ⟨T h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (T.le_opNorm h).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))
  · rw [hvalue]
    exact hasCompactSupport_compactBoundaryLift e hR h
  · intro x hx
    rw [hvalue]
    simp only [compactBoundaryLift, radialCutoff_zero hR hx, zero_mul]
  · intro x hx
    rw [hvalue]
    exact compactBoundaryLift_zero e R h x (by simpa [e, EuclideanSpace.inner_single_left] using hx)
  · intro x hx
    rw [hvalue]
    exact fderiv_compactBoundaryLift_zero e he R h x
      (by simpa [e, EuclideanSpace.inner_single_left] using hx)
  · intro x hx
    rw [hvalue, hessian_compactBoundaryLift_supported_boundary hα hαone e he hR h hs x
      (by simpa [e, EuclideanSpace.inner_single_left] using hx)]
    simp [e, ContinuousLinearMap.smulRight_apply]
  · intro x hx
    rw [hvalue]
    exact laplacian_compactBoundaryLift_boundary hα hαone k hR h hs x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_boundary_jet_lift_function (k : Fin m) (hα : 0 < α) (hαone : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      (∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0) →
      ∃ W : (EuclideanSpace ℝ (Fin m)) → ℝ,
        ContDiff ℝ 2 W ∧ HasCompactSupport W ∧
        (∀ x, x k = 0 → W x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ W x = 0) ∧
        (∀ x, x k = 0 → laplacian W x = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) ∧
        (∀ x y, ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤
          (C * ‖h‖) * ‖x - y‖ ^ α) := by
  obtain ⟨C, hC, hlift⟩ := exists_boundary_jet_lift k hα hαone hR
  refine ⟨C, hC, ?_⟩
  intro h hs
  obtain ⟨W, hnorm, hc, _, hzero, hfirst, _, hlap⟩ := hlift h hs
  refine ⟨OAI.Analysis.Normed.Function.Holder.fullValue W, OAI.Analysis.Normed.Function.Holder.contDiff_fullValue W, hc, hzero, hfirst, hlap, ?_⟩
  intro x y
  exact (OAI.Analysis.Normed.Function.Holder.fullValue_second_holder W x y).trans (by
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg (norm_nonneg _) _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_boundary_jet_lift_uniform (m : ℕ) {α R : ℝ}
    (hα : 0 < α) (hαone : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ (k : Fin m) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α),
      (∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0) →
      ∃ W : EuclideanSpace ℝ (Fin m) → ℝ,
        ContDiff ℝ 2 W ∧ HasCompactSupport W ∧
        (∀ x, x k = 0 → W x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ W x = 0) ∧
        (∀ x, x k = 0 → laplacian W x = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) ∧
        (∀ x y, ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤
          (C * ‖h‖) * ‖x - y‖ ^ α) := by
  choose c hc hlift using (fun k : Fin m ↦ exists_boundary_jet_lift_function k hα hαone hR)
  have hsum : 0 ≤ ∑ k, c k := Finset.sum_nonneg (fun k _ ↦ (hc k).le)
  refine ⟨(∑ k, c k) + 1, by linarith, ?_⟩
  intro k h hs
  obtain ⟨W, hw, hwc, hz, hf, hl, hholder⟩ := hlift k h hs
  refine ⟨W, hw, hwc, hz, hf, hl, ?_⟩
  have hck : c k ≤ (∑ j, c j) + 1 := by
    have hle := Finset.single_le_sum (f := c) (fun j _ ↦ (hc j).le) (Finset.mem_univ k)
    linarith
  intro x y
  exact (hholder x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hck (norm_nonneg h)) (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1500

noncomputable section WrapFile1501
noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_zero_outside_support {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x) (hx : x ∉ tsupport u) :
    laplacian u x = 0 := by
  simp only [laplacian_coordinate, hessian_zero_outside_support u x hx,
    zero_apply, Finset.sum_const_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_poisson_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → tsupport u ⊆ closedBall 0 R →
      (∀ x, x k = 0 → u x = 0) →
      ∀ H, 0 ≤ H →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          C * H * ‖x - y‖ ^ α := by
  obtain ⟨C₀, hC₀, hbase⟩ := halfspace_schauder_from_lift hm k hα hα1
  obtain ⟨C₁, hC₁, hlift⟩ := exists_boundary_jet_lift_function k hα hα1 hR
  let B := C₁ * (1 + (2 * R + 1) ^ α)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C₀ * (1 + m * B) + B, by positivity, ?_⟩
  intro u hu hs hz H hH hh
  have huc : HasCompactSupport u :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset (isClosed_tsupport u) hs
  have hsLap (x) (hx : R < ‖x‖) : laplacian u x = 0 := by
    apply laplacian_zero_outside_support u x
    intro hxs
    have : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hs hxs
    linarith
  obtain ⟨F, hF, hFs, hFn⟩ := exists_halfspace_holder_extension
    (EuclideanSpace.single k 1) (by simp) (laplacian u)
    (continuous_laplacian_of_two u hu) hR.le hα.le hH hsLap (by
      intro x hx y hy
      exact hh x (by simpa [EuclideanSpace.inner_single_left] using hx)
        y (by simpa [EuclideanSpace.inner_single_left] using hy))
  obtain ⟨W, hW, hWc, hWz, _, hWlap, hWh⟩ := hlift F hFs
  have hbound : C₁ * ‖F‖ ≤ B * H := by
    exact (mul_le_mul_of_nonneg_left hFn hC₁.le).trans_eq (by dsimp [B]; ring)
  have hWmatch (x) (hx : x k = 0) : laplacian W x = laplacian u x := by
    rw [hWlap x hx]
    exact hF x (by simp [EuclideanSpace.inner_single_left, hx])
  have hWH (x) (_hx : 0 ≤ x k) (y) (_hy : 0 ≤ y k) :
      ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤ (B * H) * ‖x-y‖ ^ α :=
    (hWh x y).trans (mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (norm_nonneg _) _))
  intro x hx y hy
  have hb := hbase u W hu hW huc hWc hz hWz hWmatch H (B * H) hH (by positivity)
    hh hWH x hx y hy
  exact hb.trans_eq (by ring)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1501

noncomputable section WrapFile1507
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_cutoff_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : EuclideanSpace ℝ (Fin m) → ℝ)
      (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
      (∀ x, x k = 0 → u x = 0) →
      ∀ (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
        (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) →
      (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
      let G := cutoffJetForcing hα.le hα1.le A χ hχ hχc F U V
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤ 2 * P * ‖G‖ * ‖x - y‖ ^ α := by
  obtain ⟨P, hP, hPoisson⟩ := halfspace_poisson_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR B hsmall u hu hz F U V hU hV heq
  exact halfspace_cutoff_estimate_of_poisson k hα.le hα1.le hR.le hP.le χ hχ hχc hχR
    (fun v hv hs hz => hPoisson v (hv.of_le (by norm_num)) hs hz)
    B hsmall u hu hz F U V hU hV heq

end OAI.Analysis.PDE.Schauder
end
end WrapFile1507

noncomputable section WrapFile1508
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance localCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance localCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_localized_hessian_interpolation (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u → HasCompactSupport u →
      (∀ x, x k = 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_cutoff_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hinterp⟩ := halfspace_cutoff_forcing_interpolation k hα hα1.le
    χ hχ hχc hN (div_pos hε (show 0 < 2 * P by positivity))
  refine ⟨2 * P * D, by positivity, ?_⟩
  intro B hsmall hBN u hu huc hz F H M hH hM hbound hh heq
  let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
  obtain ⟨U, V, hU, hV, hG⟩ := hinterp u (hu.of_le (by norm_num)) huc H M
    hH hM hbound hh A hBN F
  have hloc := hlocal χ hχ hχc hχR B hsmall u hu hz F U V hU hV heq
  intro x hx y hy
  have hmul := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2 * P by positivity)
  have hscale : 2 * P * (ε / (2 * P) * H + D * (‖F‖ + M)) =
      ε * H + (2 * P * D) * (‖F‖ + M) := by
    field_simp

  rw [hscale] at hmul
  exact (hloc x hx y hy).trans
    (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (norm_nonneg _) _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nested_cutoff_germ {χ η u : (EuclideanSpace ℝ (Fin m)) → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1)
    {x : (EuclideanSpace ℝ (Fin m))} (hx : χ x ≠ 0) : (fun y => η y * u y) =ᶠ[𝓝 x] u := by
  have hx' : x ∈ tsupport χ := subset_closure hx
  filter_upwards [hη x hx'] with y hy
  simp only [hy, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nested_cutoff_product {χ η u : (EuclideanSpace ℝ (Fin m)) → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) :
    (fun x => χ x * (η x * u x)) = (fun x => χ x * u x) := by
  funext x
  by_cases hx : χ x = 0
  · simp only [hx, zero_mul]
  · rw [(nested_cutoff_germ hη hx).eq_of_nhds]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nested_cutoff_operator {χ η u : (EuclideanSpace ℝ (Fin m)) → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1)
    (A : (EuclideanSpace ℝ (Fin m)) → Matrix (Fin m) (Fin m) ℝ) {x : (EuclideanSpace ℝ (Fin m))} (hx : χ x ≠ 0) :
    nondivergenceOperator A (fun y => η y * u y) x = nondivergenceOperator A u x := by
  have h := ((nested_cutoff_germ (u := u) hη hx).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simp only [nondivergenceOperator, h]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1508

noncomputable section WrapFile1509
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance nestedCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance nestedCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_nested_cutoff_schauder (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ η : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 η → HasCompactSupport η →
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
      (∀ x, 0 ≤ x k → |η x| ≤ 1) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u →
      (∀ x, x k = 0 → η x ≠ 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x ∈ tsupport η, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => η z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => η z * u z)) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_localized_hessian_interpolation hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hDlocal⟩ := hlocal χ hχ hχc hχR N ε hN hε
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN η hη hηc hηone hηbound u hu hz F H M hH hM hbound hh heq
  have hwzero : ∀ x, x k = 0 → η x * u x = 0 := by
    intro x hx
    by_cases hn : η x = 0
    · simp only [hn, zero_mul]
    · simp only [hz x hx hn, mul_zero]
  have hwbound : ∀ x, 0 ≤ x k → |η x * u x| ≤ M := by
    intro x hx
    by_cases hn : η x = 0
    · simpa only [hn, zero_mul, abs_zero] using hM
    · rw [abs_mul]
      exact (mul_le_mul (hηbound x hx) (hbound x (subset_closure hn) hx)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hweq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y)
        (fun z => η z * u z) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x := by
    intro x hx hn
    rw [nested_cutoff_operator hηone _ hn]
    exact heq x hx hn
  have hout := hDlocal B hsmall hBN (fun z => η z * u z) (hη.mul hu)
    hηc.mul_right hwzero F H M hH hM hwbound hh hweq
  simpa only [nested_cutoff_product hηone] using hout

end OAI.Analysis.PDE.Schauder
end
end WrapFile1509

noncomputable section WrapFile1510
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance driftCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance driftCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_nested_cutoff_schauder_with_drift (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N Nb ε : ℝ, 0 ≤ N → 0 ≤ Nb → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α, ‖b‖ ≤ Nb →
      ∀ η : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 η → HasCompactSupport η →
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
      (∀ x, 0 ≤ x k → |η x| ≤ 1) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u →
      (∀ x, x k = 0 → η x ≠ 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x ∈ tsupport η, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => η z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => η z * u z)) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_nested_cutoff_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N Nb ε hN hNb hε
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal χ hχ hχc hχR N (ε / 2) hN (by positivity)
  let δ := ε / (2 * D₀ * (2 * Nb + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨K, hK, hinterp⟩ := halfspace_lower_jet_holder_extensions k hα hα1.le hδ
  let D := D₀ * (2 * Nb * K + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hDge : D₀ ≤ D := by
    dsimp only [D]
    nlinarith [mul_nonneg hNb hK.le]
  have hscaled : D₀ * (2 * Nb) * δ ≤ ε / 2 := by
    calc
      _ ≤ D₀ * (2 * Nb + 1) * δ := by gcongr; linarith
      _ = ε / 2 := by
        dsimp only [δ]
        field_simp

  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN b hbn η hη hηc hηone hηbound u hu hz F H M hH hM hbound hh heq
  have hwbound : ∀ x, 0 ≤ x k → |η x * u x| ≤ M := by
    intro x hx
    by_cases hn : η x = 0
    · simpa only [hn, zero_mul, abs_zero] using hM
    · rw [abs_mul]
      exact (mul_le_mul (hηbound x hx) (hbound x (subset_closure hn) hx)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  obtain ⟨U, V, _, hV, _, hVnorm⟩ := hinterp (fun z => η z * u z)
    ((hη.mul hu).of_le (by norm_num)) hηc.mul_right H M hH hM hwbound hh
  let F' := F + OAI.Analysis.Normed.Function.Holder.HolderMap.action hα.le V b
  have hF' : ‖F'‖ ≤ ‖F‖ + 2 * Nb * (δ * H + K * M) := by
    calc
      _ ≤ ‖F‖ + ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα.le V b‖ := norm_add_le _ _
      _ ≤ ‖F‖ + 2 * ‖V‖ * ‖b‖ := add_le_add (le_refl ‖F‖) (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα.le V b)
      _ ≤ ‖F‖ + 2 * (δ * H + K * M) * Nb := by gcongr
      _ = _ := by ring
  have hF'eq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F' x := by
    intro x hx hn
    change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)
    rw [hV x hx, (nested_cutoff_germ (u := u) hηone hn).fderiv_eq (𝕜 := ℝ)]
    exact heq x hx hn
  have hout := hestimate B hsmall hBN η hη hηc hηone hηbound u hu hz
    F' H M hH hM hbound hh hF'eq
  have hbudget : ε / 2 * H + D₀ * (‖F'‖ + M) ≤ ε * H + D * (‖F‖ + M) := by
    calc
      _ ≤ ε / 2 * H + D₀ * (‖F‖ + 2 * Nb * (δ * H + K * M) + M) := by gcongr
      _ = (ε / 2 + D₀ * (2 * Nb) * δ) * H + D₀ * ‖F‖ + D * M := by
        dsimp only [D]
        ring
      _ ≤ ε * H + D * ‖F‖ + D * M := by gcongr; linarith
      _ = _ := by ring
  intro x hx y hy
  exact (hout x hx y hy).trans
    (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1510

noncomputable section WrapFile1511
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem boundary_nested_radial_cutoff_data {m : ℕ} :
    let E := EuclideanSpace ℝ (Fin m)
    let χ : E → ℝ := radialCutoff (1/8)
    let η : E → ℝ := radialCutoff (1/2)
    ContDiff ℝ 3 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ closedBall 0 1 ∧
    ContDiff ℝ 3 η ∧ HasCompactSupport η ∧ tsupport η ⊆ closedBall 0 1 ∧
    (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) := by
  let E := EuclideanSpace ℝ (Fin m)
  let χ : E → ℝ := radialCutoff (1/8)
  let η : E → ℝ := radialCutoff (1/2)
  have hχ : ContDiff ℝ 3 χ := (contDiff_radialCutoff _).of_le (by simp)
  have hχc : HasCompactSupport χ := hasCompactSupport_radialCutoff (by norm_num)
  have hχquarter : tsupport χ ⊆ closedBall 0 (1/4) := by
    simpa only [show (2 : ℝ)*(1/8) = 1/4 by norm_num] using
      (tsupport_radialCutoff_subset (E := E) (r := 1/8) (by norm_num))
  have hχR : tsupport χ ⊆ closedBall 0 1 := hχquarter.trans (closedBall_subset_closedBall (by norm_num))
  have hη : ContDiff ℝ 3 η := (contDiff_radialCutoff _).of_le (by simp)
  have hηc : HasCompactSupport η := hasCompactSupport_radialCutoff (by norm_num)
  have hηR : tsupport η ⊆ closedBall 0 1 := by
    simpa only [show (2 : ℝ)*(1/2) = 1 by norm_num] using
      (tsupport_radialCutoff_subset (E := E) (r := 1/2) (by norm_num))
  have hηone (x) (hx : x ∈ tsupport χ) : η =ᶠ[𝓝 x] fun _ => 1 := by
    have hxq : ‖x‖ ≤ 1/4 := by simpa only [mem_closedBall, dist_zero_right] using hχquarter hx
    have hx2 : x ∈ ball (0 : E) (1/2) := Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)
    have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 (1/2) := isOpen_ball.mem_nhds hx2
    filter_upwards [hb] with y hy
    exact radialCutoff_one (by norm_num) (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy))
  exact ⟨hχ, hχc, hχR, hη, hηc, hηR, hηone⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_radial_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ P > 0, ∀ N Nb ε : ℝ, 0 ≤ N → 0 ≤ Nb → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (3 : ℝ)^α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
      ‖b‖ ≤ Nb →
      ∀ u : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 3 u →
      (∀ x, ‖x‖ ≤ 1 → x k = 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x, ‖x‖ ≤ 1 → 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u z)) y‖ ≤ H * ‖x-y‖^α) →
      (∀ x, ‖x‖ ≤ 1 → 0 ≤ x k →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
      ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ∀ y ∈ ball 0 (1/8), 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  let χ : E → ℝ := radialCutoff (1/8)
  let η : E → ℝ := radialCutoff (1/2)
  obtain ⟨hχ, hχc, hχR, hη, hηc, hηR, hηone⟩ := boundary_nested_radial_cutoff_data (m := m)
  obtain ⟨P, hP, hlocal⟩ := halfspace_nested_cutoff_schauder_with_drift hm k hα hα1 (show (0 : ℝ) < 1 by norm_num)
  refine ⟨P, hP, ?_⟩
  intro N Nb ε hN hNb hε
  obtain ⟨D, hD, hestimate⟩ := hlocal χ hχ hχc hχR N Nb ε hN hNb hε
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN b hbn u hu hz F H M hH hM hbound hh heq
  have hout := hestimate B (by simpa only [show (2 : ℝ)*1+1 = 3 by norm_num] using hsmall)
    hBN b hbn η hη hηc hηone
    (fun x _ => by rw [abs_of_nonneg (radialCutoff_nonneg _ _)]; exact radialCutoff_le_one _ _)
    u hu (by
      intro x hx hn
      exact hz x (by simpa only [mem_closedBall, dist_zero_right] using hηR (subset_closure hn)) hx)
    F H M hH hM (by
      intro x hx hxk
      exact hbound x (by simpa only [mem_closedBall, dist_zero_right] using hηR hx) hxk)
    hh (by
      intro x hx hn
      exact heq x (by simpa only [mem_closedBall, dist_zero_right] using hχR (subset_closure hn)) hx)
  intro x hx hxk y hy hyk
  have hxnorm : ‖x‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hx
  have hynorm : ‖y‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hy
  have hxy := hout x hxk y hyk
  rw [hessian_radialCutoff_mul_eq u (by norm_num) x hxnorm,
    hessian_radialCutoff_mul_eq u (by norm_num) y hynorm] at hxy
  exact hxy

end OAI.Analysis.PDE.Schauder
end
end WrapFile1511

noncomputable section WrapFile1387
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_hessian_holder_linear
    {u : E → ℝ} {G : E → E} {S : Set E} {L N α : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L) :
    (∀ x ∈ S, ‖fderiv ℝ (gradient (fun y => u (G y))) x‖ ≤ (L^2+L)*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient (fun y => u (G y))) x -
        fderiv ℝ (gradient (fun y => u (G y))) y‖ ≤
          (L^2*L^α + 3*L^2+L)*N*‖x-y‖^α) := by
  let J := fun x => (fderiv ℝ G x).adjoint
  let A := fderiv ℝ (gradient u)
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := by
    intro x hx
    simpa only [J, ContinuousLinearMap.adjoint.norm_map] using hG1 x hx
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    change ‖(fderiv ℝ G x).adjoint-(fderiv ℝ G y).adjoint‖ ≤ _
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hG.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) z)
      (fun z hz => (second_fderiv_norm_le_iterated z).trans (hG2 z hz)) hS hy hx
  have hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable (by norm_num) z) hG1 hS hy hx
  obtain ⟨hn, hh⟩ := pullback_coefficient_holder_on_unit_diameter A G J hL hN hα hα1
    hdiam hu2 huα hJn hJh hGh
  let B := fun x => pullbackEllipticOperator (J x) (A (G x))
  have he (x : E) : fderiv ℝ (gradient (fun y => u (G y))) x = B x + chartCurvature u G x := by
    simpa only [B, J, A, pullbackEllipticOperator, ContinuousLinearMap.adjoint_adjoint,
      chartCurvature] using hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt
  constructor
  · intro x hx
    rw [he]
    have hc := chartCurvature_norm_linear (hG.of_le (by norm_num)).contDiffAt hN (hu1 x hx) (hG2 x hx)
    exact (norm_add_le _ _).trans ((add_le_add (hn x hx) hc).trans_eq (by ring))
  · intro x hx y hy
    rw [he x, he y]
    have hid : (B x + chartCurvature u G x) - (B y + chartCurvature u G y) =
        (B x-B y) + (chartCurvature u G x-chartCurvature u G y) := by abel
    rw [hid]
    have hc := chartCurvature_lipschitz_linear hu hG hS hL hN hu1 hu2 hG1 hG2 hG3 hx hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α := Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hc' := hc.trans (mul_le_mul_of_nonneg_left hd (show 0 ≤ (L^2+L)*N by positivity))
    exact (norm_add_le _ _).trans ((add_le_add (hh x hx y hy) hc').trans_eq (by ring))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1387

noncomputable section WrapFile1389
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_hessian_holder_bounded
    {u : E → ℝ} {G : E → E} {S : Set E} {L N D α : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N) (hD : 0 ≤ D) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ D*‖x-y‖^α)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L) :
    (∀ x ∈ S, ‖fderiv ℝ (gradient (fun y ↦ u (G y))) x‖ ≤ (L^2+L)*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient (fun z ↦ u (G z))) x-
        fderiv ℝ (gradient (fun z ↦ u (G z))) y‖ ≤
          (L^2*L^α+(3*L^2+L)*D)*N*‖x-y‖^α) := by
  let J := fun x ↦ (fderiv ℝ G x).adjoint
  let A := fderiv ℝ (gradient u)
  let B := fun x ↦ OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (J x) (A (G x))
  have hJn x (hx : x ∈ S) : ‖J x‖ ≤ L := by
    simpa only [J,ContinuousLinearMap.adjoint.norm_map] using hG1 x hx
  have hJh x (hx : x ∈ S) y (hy : y ∈ S) : ‖J x-J y‖ ≤ L*‖x-y‖ := by
    change ‖(fderiv ℝ G x).adjoint-(fderiv ℝ G y).adjoint‖ ≤ _
    rw [← map_sub,ContinuousLinearMap.adjoint.norm_map]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hG.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) z)
      (fun z hz ↦ (OAI.Analysis.PDE.Elliptic.second_fderiv_norm_le_iterated z).trans (hG2 z hz)) hS hy hx
  have hGh x (hx : x ∈ S) y (hy : y ∈ S) : ‖G x-G y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hG.differentiable (by norm_num) z) hG1 hS hy hx
  have hBn x (hx : x ∈ S) : ‖B x‖ ≤ L^2*N := by
    apply (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x),hJn x hx]) (hu2 x hx)
      (norm_nonneg _) (sq_nonneg L)
  have hBh x (hx : x ∈ S) y (hy : y ∈ S) :
      ‖B x-B y‖ ≤ (L^2*L^α+2*L^2*D)*N*‖x-y‖^α := by
    have hJxy : ‖J x-J y‖ ≤ L*D*‖x-y‖^α :=
      (hJh x hx y hy).trans ((mul_le_mul_of_nonneg_left (hscale x hx y hy) hL).trans_eq (by ring))
    have hAxy : ‖A (G x)-A (G y)‖ ≤ N*L^α*‖x-y‖^α := by
      calc
        _ ≤ N*‖G x-G y‖^α := huα x hx y hy
        _ ≤ N*(L*‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hGh x hx y hy) hα) hN
        _ = _ := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2*‖A (G x)-A (G y)‖ + ‖J x-J y‖*‖A (G y)‖*‖J x‖ +
          ‖J y‖*‖A (G y)‖*‖J x-J y‖ := OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2*(N*L^α*‖x-y‖^α) + (L*D*‖x-y‖^α)*N*L +
          L*N*(L*D*‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x hx | exact hJn y hy | exact hu2 y hy
      _ = _ := by ring
  have he x : fderiv ℝ (gradient (fun y ↦ u (G y))) x = B x+OAI.Analysis.PDE.Elliptic.chartCurvature u G x := by
    simpa only [B,J,A,OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator,ContinuousLinearMap.adjoint_adjoint,
      OAI.Analysis.PDE.Elliptic.chartCurvature] using OAI.Analysis.PDE.Elliptic.hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt
  constructor
  · intro x hx
    rw [he]
    have hc := OAI.Analysis.PDE.Elliptic.chartCurvature_norm_linear (hG.of_le (by norm_num)).contDiffAt hN (hu1 x hx) (hG2 x hx)
    exact (norm_add_le _ _).trans ((add_le_add (hBn x hx) hc).trans_eq (by ring))
  · intro x hx y hy
    rw [he x,he y]
    have hid : (B x+OAI.Analysis.PDE.Elliptic.chartCurvature u G x)-(B y+OAI.Analysis.PDE.Elliptic.chartCurvature u G y) =
        (B x-B y)+(OAI.Analysis.PDE.Elliptic.chartCurvature u G x-OAI.Analysis.PDE.Elliptic.chartCurvature u G y) := by abel
    rw [hid]
    have hc := OAI.Analysis.PDE.Elliptic.chartCurvature_lipschitz_linear hu hG hS hL hN hu1 hu2 hG1 hG2 hG3 hx hy
    have hc' := hc.trans (mul_le_mul_of_nonneg_left (hscale x hx y hy)
      (show 0 ≤ (L^2+L)*N by positivity))
    exact (norm_add_le _ _).trans ((add_le_add (hBh x hx y hy) hc').trans_eq (by ring))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1389

noncomputable section WrapFile1388
open Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance localizationFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance localizationFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance localizationSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance localizationSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure C2JetHolderBoundsOn (u : E → ℝ) (S : Set E) (α N : ℝ) : Prop where
  value : ∀ x ∈ S, ‖u x‖ ≤ N
  first : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ N
  second : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ N
  value_sub : ∀ x ∈ S, ∀ y ∈ S, ‖u x-u y‖ ≤ N*‖x-y‖^α
  first_sub : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ N*‖x-y‖^α
  second_sub : ∀ x ∈ S, ∀ y ∈ S,
    ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ N*‖x-y‖^α

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localization_norm_smul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (v w : F) :
    ‖a • v-b • w‖ ≤ ‖a‖*‖v-w‖ + ‖a-b‖*‖w‖ := by
  have he : a • v-b • w = a • (v-w)+(a-b) • w := by module
  rw [he]
  simpa only [norm_smul] using norm_add_le (a • (v-w)) ((a-b) • w)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localization_norm_smulRight_sub (a b v w : E →L[ℝ] ℝ) :
    ‖a.smulRight v-b.smulRight w‖ ≤ ‖a‖*‖v-w‖ + ‖a-b‖*‖w‖ := by
  have he : a.smulRight v-b.smulRight w = a.smulRight (v-w)+(a-b).smulRight w := by
    ext x y
    simp only [add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul]
    ring
  rw [he]
  simpa only [ContinuousLinearMap.norm_smulRight_apply] using
    norm_add_le (a.smulRight (v-w)) ((a-b).smulRight w)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoff_hessian_bounds_on
    (η u : E → ℝ) (hη : ContDiff ℝ 2 η) (hu : ContDiff ℝ 2 u)
    {S : Set E} {α A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hηb : C2JetHolderBoundsOn η S α A) (hub : C2JetHolderBoundsOn u S α B) :
    (∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x‖ ≤ 4*A*B) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x-
        fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) y‖ ≤ 8*A*B*‖x-y‖^α) := by
  let F₁ x := η x • fderiv ℝ (fderiv ℝ u) x
  let F₂ x := u x • fderiv ℝ (fderiv ℝ η) x
  let F₃ x := (fderiv ℝ η x).smulRight (fderiv ℝ u x)
  let F₄ x := (fderiv ℝ u x).smulRight (fderiv ℝ η x)
  have he x : fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x =
      F₁ x + (F₂ x+F₃ x+F₄ x) :=
    OAI.Analysis.PDE.Nonlinear.cutoff_hessian η u hη hu x
  have hnorm x (hx : x ∈ S) :
      ‖F₁ x‖ ≤ A*B ∧ ‖F₂ x‖ ≤ A*B ∧ ‖F₃ x‖ ≤ A*B ∧ ‖F₄ x‖ ≤ A*B := by
    dsimp [F₁,F₂,F₃,F₄]
    simp only [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    refine ⟨mul_le_mul (hηb.value x hx) (hub.second x hx) (norm_nonneg _) hA,
      ?_,mul_le_mul (hηb.first x hx) (hub.first x hx) (norm_nonneg _) hA,?_⟩
    · exact (mul_le_mul (hub.value x hx) (hηb.second x hx) (norm_nonneg _) hB).trans_eq (mul_comm B A)
    · exact (mul_le_mul (hub.first x hx) (hηb.first x hx) (norm_nonneg _) hB).trans_eq (mul_comm B A)
  have hdiff x (hx : x ∈ S) y (hy : y ∈ S) :
      ‖F₁ x-F₁ y‖ ≤ 2*A*B*‖x-y‖^α ∧ ‖F₂ x-F₂ y‖ ≤ 2*A*B*‖x-y‖^α ∧
      ‖F₃ x-F₃ y‖ ≤ 2*A*B*‖x-y‖^α ∧ ‖F₄ x-F₄ y‖ ≤ 2*A*B*‖x-y‖^α := by
    have hd : 0 ≤ ‖x-y‖^α := Real.rpow_nonneg (norm_nonneg _) _
    refine ⟨?_,?_,?_,?_⟩
    · dsimp only [F₁]
      apply (localization_norm_smul_sub _ _ _ _).trans
      have h1 := mul_le_mul (hηb.value x hx) (hub.second_sub x hx y hy) (norm_nonneg _) hA
      have h2 := mul_le_mul (hηb.value_sub x hx y hy) (hub.second y hy) (norm_nonneg _) (mul_nonneg hA hd)
      nlinarith
    · dsimp only [F₂]
      apply (localization_norm_smul_sub _ _ _ _).trans
      have h1 := mul_le_mul (hub.value x hx) (hηb.second_sub x hx y hy) (norm_nonneg _) hB
      have h2 := mul_le_mul (hub.value_sub x hx y hy) (hηb.second y hy) (norm_nonneg _) (mul_nonneg hB hd)
      nlinarith
    · apply (localization_norm_smulRight_sub _ _ _ _).trans
      have h1 := mul_le_mul (hηb.first x hx) (hub.first_sub x hx y hy) (norm_nonneg _) hA
      have h2 := mul_le_mul (hηb.first_sub x hx y hy) (hub.first y hy) (norm_nonneg _) (mul_nonneg hA hd)
      nlinarith
    · apply (localization_norm_smulRight_sub _ _ _ _).trans
      have h1 := mul_le_mul (hub.first x hx) (hηb.first_sub x hx y hy) (norm_nonneg _) hB
      have h2 := mul_le_mul (hub.first_sub x hx y hy) (hηb.first y hy) (norm_nonneg _) (mul_nonneg hB hd)
      nlinarith
  constructor
  · intro x hx
    rw [he]
    have hn := hnorm x hx
    have ht := norm_add_le (F₁ x) (F₂ x+F₃ x+F₄ x)
    have ht' := norm_add_le (F₂ x+F₃ x) (F₄ x)
    have ht'' := norm_add_le (F₂ x) (F₃ x)
    linarith
  · intro x hx y hy
    rw [he,he]
    have hid : F₁ x+(F₂ x+F₃ x+F₄ x)-(F₁ y+(F₂ y+F₃ y+F₄ y)) =
        (F₁ x-F₁ y)+((F₂ x-F₂ y)+(F₃ x-F₃ y)+(F₄ x-F₄ y)) := by abel
    rw [hid]
    have hn := hdiff x hx y hy
    have ht := norm_add_le (F₁ x-F₁ y) ((F₂ x-F₂ y)+(F₃ x-F₃ y)+(F₄ x-F₄ y))
    have ht' := norm_add_le ((F₂ x-F₂ y)+(F₃ x-F₃ y)) (F₄ x-F₄ y)
    have ht'' := norm_add_le (F₂ x-F₂ y) (F₃ x-F₃ y)
    linarith

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1388

noncomputable section WrapFile1390
open Set Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartJetsFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartJetsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartJetsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartJetsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_jet_holder_bounds
    (η : E → ℝ) (hη : ContDiff ℝ 3 η) {S : Set E} (hS : IsCompact S)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ C2JetHolderBoundsOn η S α A := by
  obtain ⟨A₀,hA₀,ha₀,hh₀⟩ := smooth_jet_compact_holder_bound η (hη.of_le (by norm_num)) hS hα hα1
  have hD : ContDiff ℝ 2 (fderiv ℝ η) := hη.fderiv_right (by norm_num)
  obtain ⟨A₁,hA₁,ha₁,hh₁⟩ := smooth_jet_compact_holder_bound (fderiv ℝ η)
    (hD.of_le (by norm_num)) hS hα hα1
  obtain ⟨A₂,hA₂,ha₂,hh₂⟩ := smooth_jet_compact_holder_bound (fderiv ℝ (fderiv ℝ η))
    (hD.fderiv_right (by norm_num)) hS hα hα1
  refine ⟨A₀+A₁+A₂,by positivity,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx ↦ (ha₀ x hx).trans (by linarith)
  · exact fun x hx ↦ (ha₁ x hx).trans (by linarith)
  · exact fun x hx ↦ (ha₂ x hx).trans (by linarith)
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₀
    exact (hh₀ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₁
    exact (hh₁ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₂
    exact (hh₂ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem le_bounded_rpow {d R α : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) (hdR : d ≤ R)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) : d ≤ (1+R)*d^α := by
  have hp := Real.rpow_nonneg hd α
  by_cases hsmall : d ≤ 1
  · have hh := Real.self_le_rpow_of_le_one hd hsmall hα1
    nlinarith
  · have hh : 1 ≤ d^α := Real.one_le_rpow (by linarith) hα
    nlinarith

omit [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_first_derivative_bound {u : E → ℝ} {G : E → E}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) {x : E} {L N : ℝ}
    (hN : 0 ≤ N) (hu1 : ‖fderiv ℝ u (G x)‖ ≤ N)
    (hG1 : ‖fderiv ℝ G x‖ ≤ L) :
    ‖fderiv ℝ (fun z ↦ u (G z)) x‖ ≤ L*N := by
  have heq : fderiv ℝ (fun z ↦ u (G z)) x =
      (fderiv ℝ u (G x)).comp (fderiv ℝ G x) :=
    fderiv_comp x (hu.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _)
  rw [heq]
  exact ((fderiv ℝ u (G x)).opNorm_comp_le (fderiv ℝ G x)).trans
    ((mul_le_mul hu1 hG1 (norm_nonneg _) hN).trans_eq (mul_comm _ _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def chartJetConstant (L D α : ℝ) : ℝ :=
  1+L+(L^2+L)+(L^2*L^α+(3*L^2+L)*D)+L*D+(L^2+L)*D

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartJetConstant_pos {L D α : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) :
    0 < chartJetConstant L D α := by unfold chartJetConstant; positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_jet_holder_bounds_explicit
    {u : E → ℝ} {G : E → E} (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G)
    {S : Set E} (hconv : Convex ℝ S) {L D N α : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hn : 0 ≤ N) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ D*‖x-y‖^α)
    (huv : ∀ x ∈ S, ‖u (G x)‖ ≤ N)
    (hu1 : ∀ x ∈ S, ‖fderiv ℝ u (G x)‖ ≤ N)
    (hu2 : ∀ x ∈ S, ‖fderiv ℝ (gradient u) (G x)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ x ∈ S, ‖fderiv ℝ G x‖ ≤ L)
    (hG2 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 2 G x‖ ≤ L)
    (hG3 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 3 G x‖ ≤ L) :
    C2JetHolderBoundsOn (fun x ↦ u (G x)) S α (chartJetConstant L D α*N) := by
  let T := L^2+L
  let H := L^2*L^α+(3*L^2+L)*D
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let B := 1+L+T+H+L*D+T*D
  have hB : 0 < B := by dsimp [B]; positivity
  have hb₀ : 1 ≤ B := by dsimp [B]; nlinarith
  have hb₁ : L ≤ B := by dsimp [B]; nlinarith
  have hb₂ : T ≤ B := by dsimp [B]; nlinarith
  have hbH : H ≤ B := by dsimp [B]; nlinarith
  have hbD₁ : L*D ≤ B := by dsimp [B]; nlinarith
  have hbD₂ : T*D ≤ B := by dsimp [B]; nlinarith
  obtain ⟨hvn,hvh⟩ := chart_hessian_holder_bounded hu hG hconv hL hn hD hα hscale
    hu1 hu2 huα hG1 hG2 hG3
  let v := fun x ↦ u (G x)
  have hv : ContDiff ℝ 2 v := hu.comp (hG.of_le (by norm_num))
  have hv1 x (hx : x ∈ S) : ‖fderiv ℝ v x‖ ≤ L*N :=
    chart_first_derivative_bound hu hG hn (hu1 x hx) (hG1 x hx)
  have hv2 x (hx : x ∈ S) : ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ T*N := by
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hv]
    exact hvn x hx
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply (huv x hx).trans
    change N ≤ B*N
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb₀ hn
  · exact fun x hx ↦ (hv1 x hx).trans (mul_le_mul_of_nonneg_right hb₁ hn)
  · exact fun x hx ↦ (hv2 x hx).trans (mul_le_mul_of_nonneg_right hb₂ hn)
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hv.differentiable (by norm_num) z) hv1 hconv hy hx
    apply h.trans
    calc
      _ ≤ (L*N)*(D*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hscale x hx y hy) (by positivity)
      _ = (L*D)*N*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbD₁ hn)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z) hv2 hconv hy hx
    apply h.trans
    calc
      _ ≤ (T*N)*(D*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hscale x hx y hy) (by positivity)
      _ = (T*D)*N*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbD₂ hn)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hv]
    exact (hvh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbH hn) (Real.rpow_nonneg (norm_nonneg _) _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_jet_holder_bound
    (G : E → E) (hG : ContDiff ℝ 3 G) {S Ω K : Set E}
    (hS : IsCompact S) (hconv : Convex ℝ S) (himage : MapsTo G S K)
    {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      C2JetHolderBoundsOn (fun x ↦ u (G x)) S α (B*‖U‖) := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  obtain ⟨L₁,hL₁⟩ := hS.exists_bound_of_continuousOn hDG.continuous.continuousOn
  obtain ⟨L₂,hL₂⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (by norm_num : (2 : ℕ∞ω) ≤ 3)).continuousOn
  obtain ⟨L₃,hL₃⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (by norm_num : (3 : ℕ∞ω) ≤ 3)).continuousOn
  let L := max L₁ 0+max L₂ 0+max L₃ 0+1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hG1 x (hx : x ∈ S) : ‖fderiv ℝ G x‖ ≤ L := (hL₁ x hx).trans (by dsimp [L]; linarith [le_max_left L₁ 0,le_max_right L₂ 0,le_max_right L₃ 0])
  have hG2 x (hx : x ∈ S) : ‖iteratedFDeriv ℝ 2 G x‖ ≤ L := (hL₂ x hx).trans (by dsimp [L]; linarith [le_max_right L₁ 0,le_max_left L₂ 0,le_max_right L₃ 0])
  have hG3 x (hx : x ∈ S) : ‖iteratedFDeriv ℝ 3 G x‖ ≤ L := (hL₃ x hx).trans (by dsimp [L]; linarith [le_max_right L₁ 0,le_max_right L₂ 0,le_max_left L₃ 0])
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
  let D := 1+2*max R 0
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hscale x (hx : x ∈ S) y (hy : y ∈ S) : ‖x-y‖ ≤ D*‖x-y‖^α := by
    apply le_bounded_rpow (norm_nonneg _) (by positivity) _ hα hα1
    exact (norm_sub_le x y).trans (by
      have hx' : ‖x‖ ≤ R := hR x hx
      have hy' : ‖y‖ ≤ R := hR y hy
      linarith [le_max_left R 0])
  refine ⟨chartJetConstant L D α,chartJetConstant_pos hL hD,?_⟩
  intro u hu U hU₀ hU₁ hU₂
  apply chart_jet_holder_bounds_explicit hu hG hconv hL hD (norm_nonneg U) hα hscale
  · intro x hx
    rw [← hU₀ ⟨G x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le U)
  · intro x hx
    rw [← hU₁ ⟨G x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le U)
  · intro x hx
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hu,← hU₂ ⟨G x,himage hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM U) _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le U)
  · intro x hx y hy
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hu,← hU₂ ⟨G x,himage hx⟩,← hU₂ ⟨G y,himage hy⟩]
    simpa only [Subtype.dist_eq,dist_eq_norm] using
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder U ⟨G x,himage hx⟩ ⟨G y,himage hy⟩
  · exact hG1
  · exact hG2
  · exact hG3

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1390

noncomputable section WrapFile1519
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartLocalFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartLocalFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartLocalSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartLocalSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_cutoff_chart_hessian_bound
    (G : E → E) (hG : ContDiff ℝ 3 G) (η : E → ℝ) (hη : ContDiff ℝ 3 η)
    (T : Set E) (hTc : IsClosed T) (hTv : Convex ℝ T)
    (x₀ : E) {r R : ℝ} (hrR : r < R) (hs : tsupport η ⊆ closedBall x₀ r)
    {Ω K : Set E} (himage : MapsTo G (T ∩ closedBall x₀ R) K)
    {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x ∈ T, ‖fderiv ℝ (fderiv ℝ (fun z ↦ η z*u (G z))) x‖ ≤ C*‖U‖) ∧
      (∀ x ∈ T, ∀ y ∈ T,
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ η z*u (G z))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ η z*u (G z))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  let S := T ∩ closedBall x₀ R
  have hSc : IsCompact S := (isCompact_closedBall x₀ R).inter_left hTc
  have hSv : Convex ℝ S := hTv.inter (convex_closedBall x₀ R)
  obtain ⟨A,hA,hηA⟩ := exists_smooth_jet_holder_bounds η hη hSc hα hα1
  obtain ⟨B,hB,hGB⟩ := exists_chart_jet_holder_bound G hG hSc hSv himage
    (hΩK := hΩK) hα hα1
  let C := 8*A*B+8*A*B/(R-r)^α
  have hgap : 0 < (R-r)^α := Real.rpow_pos_of_pos (sub_pos.mpr hrR) _
  have hC : 0 < C := by dsimp [C]; positivity
  have hC4 : 4*A*B ≤ C := by
    have hab : 0 ≤ A*B := mul_nonneg hA.le hB.le
    have hq : 0 ≤ 8*A*B/(R-r)^α := by positivity
    dsimp [C]
    nlinarith
  refine ⟨C,hC,?_⟩
  intro u hu U hU₀ hU₁ hU₂
  let v := fun z ↦ u (G z)
  let f := fun z ↦ η z*v z
  let F := fderiv ℝ (fderiv ℝ f)
  have hv : ContDiff ℝ 2 v := hu.comp (hG.of_le (by norm_num))
  have hvB := hGB u hu U hU₀ hU₁ hU₂
  obtain ⟨hFn,hFh⟩ := cutoff_hessian_bounds_on η v (hη.of_le (by norm_num)) hv
    hA.le (mul_nonneg hB.le (norm_nonneg U)) hηA hvB
  have hFzero x (hx : x ∉ closedBall x₀ r) : F x = 0 := by
    apply OAI.Analysis.PDE.Schauder.hessian_zero_outside_support f x
    exact fun h ↦ hx (hs (tsupport_mul_subset_left h))
  have hFnT x (hxT : x ∈ T) : ‖F x‖ ≤ (4*A*B)*‖U‖ := by
    by_cases hx : x ∈ closedBall x₀ R
    · exact (hFn x ⟨hxT,hx⟩).trans_eq (by ring)
    · rw [hFzero x (fun h ↦ hx (closedBall_subset_closedBall hrR.le h)),norm_zero]
      positivity
  have hFhT := holder_on_of_support_separated F T x₀ hrR hα
    (C := (8*A*B)*‖U‖) (M := (4*A*B)*‖U‖) (by positivity) (by positivity)
    (fun x _ hx ↦ hFzero x hx) hFnT (by
      intro x hx y hy
      exact (hFh x hx y hy).trans_eq (by ring))
  constructor
  · intro x hx
    exact (hFnT x hx).trans (mul_le_mul_of_nonneg_right hC4 (norm_nonneg U))
  · intro x hx y hy
    exact (hFhT x hx y hy).trans_eq (by dsimp [C]; ring)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_halfspace_cutoff_chart_hessian_bound {m : ℕ} (k : Fin m)
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (hG : ContDiff ℝ 3 G)
    (η : EuclideanSpace ℝ (Fin m) → ℝ) (hη : ContDiff ℝ 3 η)
    (x₀ : EuclideanSpace ℝ (Fin m)) {r R : ℝ} (hrR : r < R)
    (hs : tsupport η ⊆ closedBall x₀ r)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))}
    (himage : MapsTo G ({x | 0 ≤ x k} ∩ closedBall x₀ R) K)
    {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 2 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ (fun z ↦ η z*u (G z))) x‖ ≤ C*‖U‖) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ η z*u (G z))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ η z*u (G z))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  have hTc : IsClosed ({x : EuclideanSpace ℝ (Fin m) | 0 ≤ x k}) :=
    isClosed_le (continuous_const : Continuous fun _ => (_ : ℝ)) (by fun_prop)
  have hTv : Convex ℝ ({x : EuclideanSpace ℝ (Fin m) | 0 ≤ x k}) := by
    intro x hx y hy a b ha hb _
    change 0 ≤ (a • x+b • y) k
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact exists_cutoff_chart_hessian_bound G hG η hη _ hTc hTv x₀ hrR hs himage hα hα1

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1519

noncomputable section WrapFile1520
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformLinearFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformLinearFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformLinearSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance uniformLinearSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localization_affine_first (v : (EuclideanSpace ℝ (Fin m)) → ℝ) (hv : ContDiff ℝ 2 v)
    (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b x : (EuclideanSpace ℝ (Fin m))) :
    fderiv ℝ (fun z ↦ v (b+A z)) x = (fderiv ℝ v (b+A x)).comp A := by
  have ha : HasFDerivAt (fun z ↦ b+A z) A x := by
    simpa only [zero_add] using A.hasFDerivAt.const_add b
  exact ((hv.differentiable (by norm_num) _).hasFDerivAt.comp x ha).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localization_affine_second_norm (v : (EuclideanSpace ℝ (Fin m)) → ℝ) (hv : ContDiff ℝ 2 v)
    (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b x : (EuclideanSpace ℝ (Fin m))) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ v) (b+A x)‖*‖A‖^2 := by
  apply OAI.Analysis.PDE.Schauder.bilinear_norm_le_pullback
  exact OAI.Analysis.PDE.Schauder.second_fderiv_comp_affine v hv A b x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localization_affine_second_sub_norm (v : (EuclideanSpace ℝ (Fin m)) → ℝ) (hv : ContDiff ℝ 2 v)
    (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b x y : (EuclideanSpace ℝ (Fin m))) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) x-
      fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ v) (b+A x)-fderiv ℝ (fderiv ℝ v) (b+A y)‖*‖A‖^2 := by
  apply OAI.Analysis.PDE.Schauder.bilinear_norm_le_pullback
  intro a c
  simp only [sub_apply, OAI.Analysis.PDE.Schauder.second_fderiv_comp_affine v hv A]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def affineJetConstant (P α : ℝ) : ℝ :=
  1+P+P^2+P^α+P^α*P+P^α*P^2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem affineJetConstant_bounds {P α : ℝ} (hP : 0 ≤ P) :
    0 < affineJetConstant P α ∧ 1 ≤ affineJetConstant P α ∧
    P ≤ affineJetConstant P α ∧ P^2 ≤ affineJetConstant P α ∧
    P^α ≤ affineJetConstant P α ∧ P^α*P ≤ affineJetConstant P α ∧
    P^α*P^2 ≤ affineJetConstant P α := by
  have hpow := Real.rpow_nonneg hP α
  have hsq := sq_nonneg P
  have h1 := mul_nonneg hpow hP
  have h2 := mul_nonneg hpow hsq
  unfold affineJetConstant
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localization_affine_rpow (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b x y : (EuclideanSpace ℝ (Fin m)))
    {P α : ℝ} (hP : 0 ≤ P) (hA : ‖A‖ ≤ P) (hα : 0 ≤ α) :
    ‖(b+A x)-(b+A y)‖^α ≤ P^α*‖x-y‖^α := by
  have he : (b+A x)-(b+A y) = A (x-y) := by rw [map_sub]; abel
  rw [he, ← Real.mul_rpow hP (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) hα

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem C2JetHolderBoundsOn.affine_uniform
    {v : (EuclideanSpace ℝ (Fin m)) → ℝ} (hv : ContDiff ℝ 2 v) {S T : Set (EuclideanSpace ℝ (Fin m))} {α N P : ℝ}
    (hN : 0 ≤ N) (hP : 0 ≤ P) (hα : 0 ≤ α)
    (hb : C2JetHolderBoundsOn v S α N) (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b : (EuclideanSpace ℝ (Fin m)))
    (hA : ‖A‖ ≤ P) (himage : MapsTo (fun z ↦ b+A z) T S) :
    C2JetHolderBoundsOn (fun z ↦ v (b+A z)) T α (affineJetConstant P α*N) := by
  obtain ⟨_,hq0,hq1,hq2,hqa,hqa1,hqa2⟩ := affineJetConstant_bounds (α := α) hP
  have hA2 : ‖A‖^2 ≤ P^2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hd x y := localization_affine_rpow A b x y hP hA hα
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply (hb.value _ (himage hx)).trans
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hq0 hN)
  · intro x hx
    rw [localization_affine_first v hv A]
    calc
      _ ≤ ‖fderiv ℝ v (b+A x)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ N*P := mul_le_mul (hb.first _ (himage hx)) hA (norm_nonneg _) hN
      _ = P*N := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq1 hN
  · intro x hx
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) (b+A x)‖*‖A‖^2 := localization_affine_second_norm v hv A b x
      _ ≤ N*P^2 := mul_le_mul (hb.second _ (himage hx)) hA2 (sq_nonneg _) hN
      _ = P^2*N := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq2 hN
  · intro x hx y hy
    calc
      _ ≤ N*‖(b+A x)-(b+A y)‖^α := hb.value_sub _ (himage hx) _ (himage hy)
      _ ≤ N*(P^α*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hd x y) hN
      _ = (P^α*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa hN)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    rw [localization_affine_first v hv A,localization_affine_first v hv A]
    have he : (fderiv ℝ v (b+A x)).comp A-(fderiv ℝ v (b+A y)).comp A =
        (fderiv ℝ v (b+A x)-fderiv ℝ v (b+A y)).comp A := by ext z; rfl
    rw [he]
    calc
      _ ≤ ‖fderiv ℝ v (b+A x)-fderiv ℝ v (b+A y)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (N*‖(b+A x)-(b+A y)‖^α)*P := mul_le_mul
        (hb.first_sub _ (himage hx) _ (himage hy)) hA (norm_nonneg _)
        (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ (N*(P^α*‖x-y‖^α))*P := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd x y) hN) hP
      _ = (P^α*P*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa1 hN)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) (b+A x)-fderiv ℝ (fderiv ℝ v) (b+A y)‖*‖A‖^2 :=
        localization_affine_second_sub_norm v hv A b x y
      _ ≤ (N*‖(b+A x)-(b+A y)‖^α)*P^2 := mul_le_mul
        (hb.second_sub _ (himage hx) _ (himage hy)) hA2 (sq_nonneg _)
        (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ (N*(P^α*‖x-y‖^α))*P^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd x y) hN) (sq_nonneg _)
      _ = (P^α*P^2*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa2 hN)
        (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1520

noncomputable section WrapFile1597
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorJetFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorJetFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorJetSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorJetSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem jet_bounds_on_ball_of_hessian_holder
    (v : (EuclideanSpace ℝ (Fin m)) → ℝ) (hv : ContDiff ℝ 2 v) {α N : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hN : 0 ≤ N)
    (h0 : ∀ x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2, ‖v x‖ ≤ N)
    (h1 : ∀ x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2, ‖fderiv ℝ v x‖ ≤ N)
    (h2 : ∀ x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2, ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ N)
    (hH : ∀ x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2, ∀ y ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2,
      ‖fderiv ℝ (fderiv ℝ v) x-fderiv ℝ (fderiv ℝ v) y‖ ≤ N*‖x-y‖^α) :
    C2JetHolderBoundsOn v (closedBall 0 2) α (6*N) := by
  have hscale x (hx : x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2) y (hy : y ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2) :
      ‖x-y‖ ≤ 5*‖x-y‖^α := by
    have hx' : ‖x‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hx
    have hy' : ‖y‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hy
    have hd4 : ‖x-y‖ ≤ 4 := (norm_sub_le x y).trans (by linarith)
    simpa only [show (1:ℝ)+4=5 by norm_num] using
      le_bounded_rpow (norm_nonneg _) (by norm_num : (0:ℝ)≤4) hd4 hα hα1
  have hN6 : N ≤ 6*N := by linarith
  refine ⟨fun x hx ↦ (h0 x hx).trans hN6,fun x hx ↦ (h1 x hx).trans hN6,
    fun x hx ↦ (h2 x hx).trans hN6,?_,?_,?_⟩
  · intro x hx y hy
    have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hv.differentiable (by norm_num) z) h1 (convex_closedBall 0 2) hy hx
    have hs := mul_le_mul_of_nonneg_left (hscale x hx y hy) hN
    have hp := Real.rpow_nonneg (norm_nonneg (x-y)) α
    nlinarith
  · intro x hx y hy
    have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)
      h2 (convex_closedBall 0 2) hy hx
    have hs := mul_le_mul_of_nonneg_left (hscale x hx y hy) hN
    have hp := Real.rpow_nonneg (norm_nonneg (x-y)) α
    nlinarith
  · intro x hx y hy
    exact (hH x hx y hy).trans (mul_le_mul_of_nonneg_right hN6
      (Real.rpow_nonneg (norm_nonneg _) _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem stored_jet_affine_uniform
    {Ω Kset : Set (EuclideanSpace ℝ (Fin m))} {hΩK : Ω ⊆ Kset} {α P : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hP : 0 ≤ P)
    (u : (EuclideanSpace ℝ (Fin m)) → ℝ) (hu : ContDiff ℝ 2 u) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hU0 : ∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x)
    (hU1 : ∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (hU2 : ∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x)
    (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b : (EuclideanSpace ℝ (Fin m))) (hA : ‖A‖ ≤ P)
    (himage : MapsTo (fun z ↦ b+A z) (closedBall 0 2) Kset) :
    C2JetHolderBoundsOn (fun z ↦ u (b+A z)) (closedBall 0 2) α
      (6*(affineJetConstant P α*‖U‖)) := by
  obtain ⟨hQ,hq0,hq1,hq2,_,_,hqa2⟩ := affineJetConstant_bounds (α := α) hP
  have hA2 : ‖A‖^2 ≤ P^2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hN := norm_nonneg U
  have h0 x (hx : x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2) : ‖u (b+A x)‖ ≤ ‖U‖ := by
    rw [← hU0 ⟨b+A x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le U)
  have h1 x (hx : x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2) : ‖fderiv ℝ u (b+A x)‖ ≤ ‖U‖ := by
    rw [← hU1 ⟨b+A x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le U)
  have h2 x (hx : x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2) : ‖fderiv ℝ (fderiv ℝ u) (b+A x)‖ ≤ ‖U‖ := by
    rw [← hU2 ⟨b+A x,himage hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM U) _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le U)
  have hH x (hx : x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2) y (hy : y ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2) :
      ‖fderiv ℝ (fderiv ℝ u) (b+A x)-fderiv ℝ (fderiv ℝ u) (b+A y)‖ ≤
        ‖U‖*‖(b+A x)-(b+A y)‖^α := by
    rw [← hU2 ⟨b+A x,himage hx⟩,← hU2 ⟨b+A y,himage hy⟩]
    simpa only [Subtype.dist_eq,dist_eq_norm] using
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder U ⟨b+A x,himage hx⟩ ⟨b+A y,himage hy⟩
  apply jet_bounds_on_ball_of_hessian_holder (fun z ↦ u (b+A z))
    (hu.comp (contDiff_const.add A.contDiff))
    hα hα1 (mul_nonneg hQ.le hN)
  · intro x hx
    apply (h0 x hx).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq0 hN
  · intro x hx
    rw [localization_affine_first u hu A]
    calc
      _ ≤ ‖fderiv ℝ u (b+A x)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖U‖*P := mul_le_mul (h1 x hx) hA (norm_nonneg _) hN
      _ = P*‖U‖ := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq1 hN
  · intro x hx
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ u) (b+A x)‖*‖A‖^2 := localization_affine_second_norm u hu A b x
      _ ≤ ‖U‖*P^2 := mul_le_mul (h2 x hx) hA2 (sq_nonneg _) hN
      _ = P^2*‖U‖ := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq2 hN
  · intro x hx y hy
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ u) (b+A x)-fderiv ℝ (fderiv ℝ u) (b+A y)‖*‖A‖^2 :=
        localization_affine_second_sub_norm u hu A b x y
      _ ≤ (‖U‖*‖(b+A x)-(b+A y)‖^α)*P^2 := mul_le_mul (hH x hx y hy) hA2
        (sq_nonneg _) (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ (‖U‖*(P^α*‖x-y‖^α))*P^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (localization_affine_rpow A b x y hP hA hα) hN) (sq_nonneg _)
      _ = (P^α*P^2*‖U‖)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa2 hN)
        (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1597

noncomputable section WrapFile1426
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance returnFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance returnFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance returnSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance returnSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance returnChartSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance returnChartSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartCurvature_lipschitz_between_sets
    {w : E → ℝ} {P : E → E} {D S : Set E} {L M : ℝ}
    (hw : ContDiff ℝ 2 w) (hP : ContDiff ℝ 3 P)
    (hD : Convex ℝ D) (hS : Convex ℝ S) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hw1 : ∀ z ∈ S, ‖fderiv ℝ w z‖ ≤ M)
    (hw2 : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ M)
    (hP1 : ∀ z ∈ D, ‖fderiv ℝ P z‖ ≤ L)
    (hP2 : ∀ z ∈ D, ‖iteratedFDeriv ℝ 2 P z‖ ≤ L)
    (hP3 : ∀ z ∈ D, ‖iteratedFDeriv ℝ 3 P z‖ ≤ L)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) (hPx : P x ∈ S) (hPy : P y ∈ S) :
    ‖OAI.Analysis.PDE.Elliptic.chartCurvature w P x-OAI.Analysis.PDE.Elliptic.chartCurvature w P y‖ ≤ (L^2+L)*M*‖x-y‖ := by
  have hPxPy : ‖P x-P y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hP.differentiable (by norm_num) z) hP1 hD hy hx
  have ha0 : ‖fderiv ℝ w (P x)-fderiv ℝ w (P y)‖ ≤ M*‖P x-P y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)
      hw2 hS hPy hPx
  have ha : ‖fderiv ℝ w (P x)-fderiv ℝ w (P y)‖ ≤ M*L*‖x-y‖ :=
    ha0.trans ((mul_le_mul_of_nonneg_left hPxPy hM).trans_eq (by ring))
  have hD2P : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ P)) :=
    (hP.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hb : ‖fderiv ℝ (fderiv ℝ P) x-fderiv ℝ (fderiv ℝ P) y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hD2P.differentiable (by norm_num) z)
      (fun z hz ↦ (OAI.Analysis.PDE.Elliptic.third_fderiv_norm_le_iterated z).trans (hP3 z hz)) hD hy hx
  apply (OAI.Analysis.PDE.Elliptic.chartCurvature_difference (hP.of_le (by norm_num)) w x y).trans
  have h1 := mul_le_mul ha ((OAI.Analysis.PDE.Elliptic.second_fderiv_norm_le_iterated x).trans (hP2 x hx))
    (norm_nonneg _) (show 0 ≤ M*L*‖x-y‖ by positivity)
  have h2 := mul_le_mul (hw1 (P y) hPy) hb (norm_nonneg _) hM
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_hessian_holder_between_sets
    {w : E → ℝ} {P : E → E} {D S T : Set E} {L M d α : ℝ}
    (hw : ContDiff ℝ 2 w) (hP : ContDiff ℝ 3 P)
    (hD : Convex ℝ D) (hS : Convex ℝ S) (hTD : T ⊆ D) (hPS : MapsTo P T S)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hd : 0 ≤ d) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ D, ∀ y ∈ D, ‖x-y‖ ≤ d*‖x-y‖^α)
    (hw1 : ∀ z ∈ S, ‖fderiv ℝ w z‖ ≤ M)
    (hw2 : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ M)
    (hwα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (fderiv ℝ w) x-fderiv ℝ (fderiv ℝ w) y‖ ≤ M*‖x-y‖^α)
    (hP1 : ∀ z ∈ D, ‖fderiv ℝ P z‖ ≤ L)
    (hP2 : ∀ z ∈ D, ‖iteratedFDeriv ℝ 2 P z‖ ≤ L)
    (hP3 : ∀ z ∈ D, ‖iteratedFDeriv ℝ 3 P z‖ ≤ L) :
    (∀ x ∈ T, ‖fderiv ℝ (fderiv ℝ (fun z ↦ w (P z))) x‖ ≤ (L^2+L)*M) ∧
    (∀ x ∈ T, ∀ y ∈ T,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ w (P z))) x-
        fderiv ℝ (fderiv ℝ (fun z ↦ w (P z))) y‖ ≤
          (L^2*L^α+(3*L^2+L)*d)*M*‖x-y‖^α) := by
  let J := fun x ↦ (fderiv ℝ P x).adjoint
  let A := fderiv ℝ (gradient w)
  let B := fun x ↦ OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (J x) (A (P x))
  have hwc : ContDiff ℝ 2 (fun z ↦ w (P z)) := hw.comp (hP.of_le (by norm_num))
  have hAn x (hx : x ∈ S) : ‖A x‖ ≤ M := by
    dsimp [A]
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hw]
    exact hw2 x hx
  have hAh x (hx : x ∈ S) y (hy : y ∈ S) : ‖A x-A y‖ ≤ M*‖x-y‖^α := by
    dsimp [A]
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hw]
    exact hwα x hx y hy
  have hJn x (hx : x ∈ D) : ‖J x‖ ≤ L := by
    simpa only [J,ContinuousLinearMap.adjoint.norm_map] using hP1 x hx
  have hJh x (hx : x ∈ D) y (hy : y ∈ D) : ‖J x-J y‖ ≤ L*‖x-y‖ := by
    change ‖(fderiv ℝ P x).adjoint-(fderiv ℝ P y).adjoint‖ ≤ _
    rw [← map_sub,ContinuousLinearMap.adjoint.norm_map]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hP.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) z)
      (fun z hz ↦ (OAI.Analysis.PDE.Elliptic.second_fderiv_norm_le_iterated z).trans (hP2 z hz)) hD hy hx
  have hPh x (hx : x ∈ D) y (hy : y ∈ D) : ‖P x-P y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hP.differentiable (by norm_num) z) hP1 hD hy hx
  have hBn x (hx : x ∈ T) : ‖B x‖ ≤ L^2*M := by
    apply (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x),hJn x (hTD hx)])
      (hAn (P x) (hPS hx)) (norm_nonneg _) (sq_nonneg L)
  have hBh x (hx : x ∈ T) y (hy : y ∈ T) :
      ‖B x-B y‖ ≤ (L^2*L^α+2*L^2*d)*M*‖x-y‖^α := by
    have hJxy : ‖J x-J y‖ ≤ L*d*‖x-y‖^α :=
      (hJh x (hTD hx) y (hTD hy)).trans
        ((mul_le_mul_of_nonneg_left (hscale x (hTD hx) y (hTD hy)) hL).trans_eq (by ring))
    have hAxy : ‖A (P x)-A (P y)‖ ≤ M*L^α*‖x-y‖^α := by
      calc
        _ ≤ M*‖P x-P y‖^α := hAh (P x) (hPS hx) (P y) (hPS hy)
        _ ≤ M*(L*‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hPh x (hTD hx) y (hTD hy)) hα) hM
        _ = _ := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2*‖A (P x)-A (P y)‖ + ‖J x-J y‖*‖A (P y)‖*‖J x‖ +
          ‖J y‖*‖A (P y)‖*‖J x-J y‖ := OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2*(M*L^α*‖x-y‖^α) + (L*d*‖x-y‖^α)*M*L + L*M*(L*d*‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x (hTD hx) | exact hJn y (hTD hy) |
          exact hAn (P y) (hPS hy)
      _ = _ := by ring
  have he x : fderiv ℝ (gradient (fun z ↦ w (P z))) x = B x+OAI.Analysis.PDE.Elliptic.chartCurvature w P x := by
    simpa only [B,J,A,OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator,ContinuousLinearMap.adjoint_adjoint,
      OAI.Analysis.PDE.Elliptic.chartCurvature] using OAI.Analysis.PDE.Elliptic.hessianOperator_comp hw.contDiffAt (hP.of_le (by norm_num)).contDiffAt
  constructor
  · intro x hx
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hwc,he]
    have hc := OAI.Analysis.PDE.Elliptic.chartCurvature_norm_linear (hP.of_le (by norm_num)).contDiffAt hM
      (hw1 (P x) (hPS hx)) (hP2 x (hTD hx))
    exact (norm_add_le _ _).trans ((add_le_add (hBn x hx) hc).trans_eq (by ring))
  · intro x hx y hy
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hwc,he x,he y]
    have hid : (B x+OAI.Analysis.PDE.Elliptic.chartCurvature w P x)-(B y+OAI.Analysis.PDE.Elliptic.chartCurvature w P y) =
        (B x-B y)+(OAI.Analysis.PDE.Elliptic.chartCurvature w P x-OAI.Analysis.PDE.Elliptic.chartCurvature w P y) := by abel
    rw [hid]
    have hc := chartCurvature_lipschitz_between_sets hw hP hD hS hL hM hw1 hw2
      hP1 hP2 hP3 (hTD hx) (hTD hy) (hPS hx) (hPS hy)
    have hc' := hc.trans (mul_le_mul_of_nonneg_left (hscale x (hTD hx) y (hTD hy))
      (show 0 ≤ (L^2+L)*M by positivity))
    exact (norm_add_le _ _).trans ((add_le_add (hBh x hx y hy) hc').trans_eq (by ring))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1426

noncomputable section WrapFile1427
open Set Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance returnBoundsFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance returnBoundsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance returnBoundsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance returnBoundsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure SchauderJetBoundsOn (u : E → ℝ) (S : Set E) (α M : ℝ) : Prop where
  value : ∀ x ∈ S, |u x| ≤ M
  first : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ M
  second : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M
  second_holder : ∀ x ∈ S, ∀ y ∈ S,
    ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ M*‖x-y‖^α

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SchauderJetBoundsOn.congr_germ
    {f g : E → ℝ} {S : Set E} {α M : ℝ} (hf : SchauderJetBoundsOn f S α M)
    (hfg : ∀ x ∈ S, f =ᶠ[𝓝 x] g) : SchauderJetBoundsOn g S α M := by
  constructor
  · intro x hx
    rw [← (hfg x hx).eq_of_nhds]
    exact hf.value x hx
  · intro x hx
    rw [← (hfg x hx).fderiv_eq (𝕜 := ℝ)]
    exact hf.first x hx
  · intro x hx
    rw [← ((hfg x hx).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact hf.second x hx
  · intro x hx y hy
    rw [← ((hfg x hx).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ),
      ← ((hfg y hy).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact hf.second_holder x hx y hy

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_schauder_composition_bound
    (P : E → E) (hP : ContDiff ℝ 3 P) {D S T : Set E}
    (hDc : IsCompact D) (hDv : Convex ℝ D) (hSv : Convex ℝ S)
    (hTD : T ⊆ D) (hPS : MapsTo P T S)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : E → ℝ, ContDiff ℝ 2 w → ∀ M : ℝ, 0 ≤ M →
      SchauderJetBoundsOn w S α M →
      SchauderJetBoundsOn (fun z ↦ w (P z)) T α (C*M) := by
  have hDP : ContDiff ℝ 2 (fderiv ℝ P) := hP.fderiv_right (by norm_num)
  obtain ⟨L₁,hL₁⟩ := hDc.exists_bound_of_continuousOn hDP.continuous.continuousOn
  obtain ⟨L₂,hL₂⟩ := hDc.exists_bound_of_continuousOn
    (hP.continuous_iteratedFDeriv (by norm_num : (2 : ℕ∞ω) ≤ 3)).continuousOn
  obtain ⟨L₃,hL₃⟩ := hDc.exists_bound_of_continuousOn
    (hP.continuous_iteratedFDeriv (by norm_num : (3 : ℕ∞ω) ≤ 3)).continuousOn
  let L := max L₁ 0+max L₂ 0+max L₃ 0+1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hP1 x (hx : x ∈ D) : ‖fderiv ℝ P x‖ ≤ L := (hL₁ x hx).trans (by
    dsimp [L]; linarith [le_max_left L₁ 0,le_max_right L₂ 0,le_max_right L₃ 0])
  have hP2 x (hx : x ∈ D) : ‖iteratedFDeriv ℝ 2 P x‖ ≤ L := (hL₂ x hx).trans (by
    dsimp [L]; linarith [le_max_right L₁ 0,le_max_left L₂ 0,le_max_right L₃ 0])
  have hP3 x (hx : x ∈ D) : ‖iteratedFDeriv ℝ 3 P x‖ ≤ L := (hL₃ x hx).trans (by
    dsimp [L]; linarith [le_max_right L₁ 0,le_max_right L₂ 0,le_max_left L₃ 0])
  obtain ⟨R,hR⟩ := hDc.exists_bound_of_continuousOn continuous_id.continuousOn
  let d := 1+2*max R 0
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hscale x (hx : x ∈ D) y (hy : y ∈ D) : ‖x-y‖ ≤ d*‖x-y‖^α := by
    apply le_bounded_rpow (norm_nonneg _) (by positivity) _ hα hα1
    exact (norm_sub_le x y).trans (by
      have hx' : ‖x‖ ≤ R := hR x hx
      have hy' : ‖y‖ ≤ R := hR y hy
      linarith [le_max_left R 0])
  let A := L^2+L
  let B := L^2*L^α+(3*L^2+L)*d
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C := 1+L+A+B
  have hC : 0 < C := by dsimp [C]; positivity
  have hc0 : 1 ≤ C := by dsimp [C]; linarith
  have hc1 : L ≤ C := by dsimp [C]; linarith
  have hc2 : A ≤ C := by dsimp [C]; linarith
  have hcH : B ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro w hw M hM hb
  obtain ⟨hwn,hwh⟩ := chart_hessian_holder_between_sets hw hP hDv hSv hTD hPS
    hL hM hd hα hscale hb.first hb.second hb.second_holder hP1 hP2 hP3
  constructor
  · intro x hx
    apply (hb.value (P x) (hPS hx)).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc0 hM
  · intro x hx
    exact (chart_first_derivative_bound hw hP hM (hb.first (P x) (hPS hx))
      (hP1 x (hTD hx))).trans (mul_le_mul_of_nonneg_right hc1 hM)
  · intro x hx
    exact (hwn x hx).trans (mul_le_mul_of_nonneg_right hc2 hM)
  · intro x hx y hy
    exact (hwh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcH hM) (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1427
