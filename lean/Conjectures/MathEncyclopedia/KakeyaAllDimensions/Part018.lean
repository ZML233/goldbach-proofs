import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part010
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part012
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part013

noncomputable section WrapFile0400
open scoped ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complex_det_le_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    A.det.re ≤ A.trace.re ^ Fintype.card ι := by
  have hd : A.det.re = ∏ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  have ht : A.trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum]
    rfl
  rw [hd, ht]
  calc
    ∏ i, hA.isHermitian.eigenvalues i ≤ ∏ _i : ι, ∑ j, hA.isHermitian.eigenvalues j :=
      Finset.prod_le_prod₀ (fun i _ ↦ hA.eigenvalues_nonneg i)
        (fun i _ ↦ Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i))
    _ = (∑ i, hA.isHermitian.eigenvalues i) ^ Fintype.card ι := by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complex_inverse_trace_lower {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ) (hA : A.PosDef) (hB : B.PosDef) (hAB : A * B = 1)
    {M : ℝ} (hM : A.det.re ≤ M) : 1 / (M + 1) ≤ B.trace.re := by
  have ha : 0 < A.det.re := (Complex.pos_iff.mp hA.det_pos).1
  have hS : 0 < B.trace.re := (Complex.pos_iff.mp hB.trace_pos).1
  have hm : 0 < M := ha.trans_le hM
  have hdet : A.det.re * B.det.re = 1 := by
    have h := congrArg Complex.re (congrArg Matrix.det hAB)
    have hai : A.det.im = 0 := by
      rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
      rfl
    simpa only [Matrix.det_mul, Matrix.det_one, Complex.mul_re, hai, zero_mul,
      sub_zero, Complex.one_re] using h
  by_contra hnot
  have hlt : B.trace.re < 1 / (M + 1) := lt_of_not_ge hnot
  have hS1 : B.trace.re ≤ 1 := hlt.le.trans ((div_le_iff₀ (by linarith : 0 < M + 1)).mpr (by linarith))
  have hp1 (k : ℕ) : B.trace.re ^ k ≤ 1 := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hk hS.le).trans (by simpa using hS1)
  have hp : B.trace.re ^ Fintype.card ι ≤ B.trace.re := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : Fintype.card ι ≠ 0)
    rw [hk, pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hp1 k) hS.le
  have hdb : B.det.re ≤ B.trace.re := (complex_det_le_trace_pow B hB.posSemidef).trans hp
  have hle : 1 ≤ M * B.trace.re := by
    calc
      1 = A.det.re * B.det.re := hdet.symm
      _ ≤ A.det.re * B.trace.re := mul_le_mul_of_nonneg_left hdb ha.le
      _ ≤ M * B.trace.re := mul_le_mul_of_nonneg_right hM hS.le
  have hlt' := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp hlt
  nlinarith

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0400

noncomputable section WrapFile0401
open Set
open scoped ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_gradient_estimate_of_barrier_coercivity {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hr : ContDiff ℝ 2 r)
    (hF : DifferentiableOn ℝ F (interior K))
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ interior K, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {κ L B : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hcoercive : ∀ x ∈ interior K, κ ≤ mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x)
    (hdata : ∀ x ∈ interior K, |directionalDerivative F v x| ≤ L)
    (hboundary : ∀ x ∈ K, x ∉ interior K → |directionalDerivative ψ v x| ≤ B)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0) :
    ∀ x ∈ K, |directionalDerivative ψ v x| ≤ B - (L / κ) * r x := by
  apply moore_linearized_barrier_estimate hn hK
    (contDiff_directionalDerivative hψ (by norm_num) v) hr hA ?_ hboundary hrbd
  intro x hx
  rw [mooreLinearization_directional_eq_on_open hψ isOpen_interior hF heq v hx]
  calc
    |directionalDerivative F v x| ≤ L := hdata x hx
    _ = (L / κ) * κ := (div_mul_cancel₀ L hκ.ne').symm
    _ ≤ (L / κ) * mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x :=
      mul_le_mul_of_nonneg_left (hcoercive x hx) (div_nonneg hL hκ.le)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0401

noncomputable section WrapFile0935
noncomputable section
open MeasureTheory Set Metric
open scoped BigOperators
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialCutoff_eq_of_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) {x y : E} (h : ‖x‖ = ‖y‖) : radialCutoff r x = radialCutoff r y := by
  simp only [radialCutoff, norm_smul, h]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem truncatedNewtonianEntry_coordinate {m : ℕ} (i j : Fin m) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin m)) :
    truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r y =
      (1 - radialCutoff r y) * ((2 - (m : ℝ)) * ‖y‖ ^ (-(m : ℝ)) * (if i = j then 1 else 0) +
        (m : ℝ) * (m - 2) * ‖y‖ ^ (-(m : ℝ) - 2) * y i * y j) := by
  by_cases hy : y = 0
  · subst y
    simp [truncatedNewtonianEntry,
      radialCutoff_one hr (by simpa using hr.le : ‖(0 : EuclideanSpace ℝ (Fin m))‖ ≤ r)]
  · rw [truncatedNewtonianEntry, newtonianEntry_coordinate i j y hy]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem truncatedNewtonianEntry_ball_offDiagonal {m : ℕ} (i j : Fin m) (hij : i ≠ j)
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) r y) = 0 := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun k =>
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let K := truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r
  have hei (y : EuclideanSpace ℝ (Fin m)) : e y i = -y i := by simp [e]
  have hej (y : EuclideanSpace ℝ (Fin m)) : e y j = y j := by simp [e, Ne.symm hij]
  have hK (y : EuclideanSpace ℝ (Fin m)) : K (e y) = -K y := by
    dsimp [K]
    rw [truncatedNewtonianEntry_coordinate i j hr, truncatedNewtonianEntry_coordinate i j hr,
      radialCutoff_eq_of_norm_eq r (e.norm_map y), e.norm_map, hei, hej, ite_eq_right hij]
    ring
  have he := MeasureTheory.integral_comp e ((ball 0 R).indicator K)
  have heq : (fun y => (ball 0 R).indicator K (e y)) = fun y => -((ball 0 R).indicator K y) := by
    funext y
    by_cases hy : ‖y‖ < R <;> simp [Set.indicator, e.norm_map, hy, hK]
  rw [heq, integral_neg, integral_indicator measurableSet_ball] at he
  change (∫ y in ball 0 R, K y) = 0
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem truncatedNewtonianEntry_ball_diag_eq {m : ℕ} (i j : Fin m) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) r y) =
    ∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) r y := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  let K (i : Fin m) := truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) r
  have hei (y : EuclideanSpace ℝ (Fin m)) : e y i = y j := by
    simp [e, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have hK (y : EuclideanSpace ℝ (Fin m)) : K i (e y) = K j y := by
    dsimp [K]
    rw [truncatedNewtonianEntry_coordinate i i hr, truncatedNewtonianEntry_coordinate j j hr,
      radialCutoff_eq_of_norm_eq r (e.norm_map y), e.norm_map, hei]
    simp only [ite_true]
  have he := MeasureTheory.integral_comp e ((ball 0 R).indicator (K i))
  have heq : (fun y => (ball 0 R).indicator (K i) (e y)) = (ball 0 R).indicator (K j) := by
    funext y
    by_cases hy : ‖y‖ < R <;> simp [Set.indicator, e.norm_map, hy, hK]
  rw [heq, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball] at he
  exact he.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem truncatedNewtonianEntry_ball {m : ℕ} (i j : Fin m) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) r y) = 0 := by
  by_cases hij : i = j
  · subst j
    let K (j : Fin m) := truncatedNewtonianEntry m (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r
    have hi (j : Fin m) : IntegrableOn (K j) (ball 0 R) :=
      integrableOn_continuous_ball _ (contDiff_truncatedNewtonianEntry m _ _ hr).continuous R
    have htrace (y : EuclideanSpace ℝ (Fin m)) : ∑ j, K j y = 0 := by
      by_cases hy : y = 0
      · subst y
        simp [K, truncatedNewtonianEntry,
          radialCutoff_one hr (by simpa using hr.le : ‖(0 : EuclideanSpace ℝ (Fin m))‖ ≤ r)]
      · dsimp [K, truncatedNewtonianEntry]
        rw [← Finset.mul_sum, newtonianEntry_trace hy, mul_zero]
    have hsum : (m : ℝ) * (∫ y in ball 0 R, K i y) = 0 := by
      calc
        _ = ∑ j : Fin m, ∫ y in ball 0 R, K j y := by
          dsimp [K]
          simp_rw [truncatedNewtonianEntry_ball_diag_eq _ i hr R]
          simp
        _ = ∫ y in ball 0 R, ∑ j : Fin m, K j y :=
          (MeasureTheory.integral_finsetSum Finset.univ fun j _ => hi j).symm
        _ = 0 := by simp [htrace]
    exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast (show m ≠ 0 by have := i.isLt; omega))
  · exact truncatedNewtonianEntry_ball_offDiagonal i j hij hr R

end OAI.Analysis.PDE.Schauder
end
end WrapFile0935

noncomputable section WrapFile0939
noncomputable section
open MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compensated_ball_split {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) {r R : ℝ} (hr : 0 < r) (hR : 2 * r ≤ R)
    (hsp : Function.support (fun y => f (x - y)) ⊆ ball 0 R) :
    (∫ y in ball 0 R, compensatedNewtonianEntry f x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) =
      nearSingularPart f (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r x +
      scalarConvolution (truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) r) f x := by
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
  let N := fun y => radialCutoff r y * compensatedNewtonianEntry f x v w y
  let K := truncatedNewtonianEntry m v w r
  let F := fun y => K y * f (x - y)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf one_ne_zero
  have hh : ∀ y, |f (x - y) - f x| ≤ (C : ℝ) * ‖y‖ ^ (1 : ℝ) := by
    intro y
    have he : x - y - x = -y := by abel
    simpa [dist_eq_norm, he] using hC.dist_le_mul (x - y) x
  have hN : Integrable N := integrable_nearSingularPart hm f hf.continuous.measurable x v w hr C.coe_nonneg zero_lt_one hh
  have hK : Continuous K := (contDiff_truncatedNewtonianEntry m v w hr).continuous
  have hFc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have hF : Integrable F := (hK.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hFc.mul_left
  have hKi : IntegrableOn K (ball 0 R) := integrableOn_continuous_ball K hK R
  have he : compensatedNewtonianEntry f x v w = fun y => N y + F y - f x * K y := by
    funext y
    simp only [N, F, K, truncatedNewtonianEntry, compensatedNewtonianEntry,
      finrank_euclideanSpace_fin, newtonianEntry]
    ring
  have hNball : (∫ y in ball 0 R, N y) = nearSingularPart f v w r x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hn : 2 * r ≤ ‖y‖ := hR.trans (le_of_not_gt (by simpa using hy))
    simp only [N, radialCutoff_zero hr hn, zero_mul]
  have hFball : (∫ y in ball 0 R, F y) = scalarConvolution K f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz : f (x - y) = 0 := by contrapose! hy; exact hsp hy
    simp [F, hz]
  change (∫ y in ball 0 R, compensatedNewtonianEntry f x v w y) = _
  have hNF : IntegrableOn (fun y => N y + F y) (ball 0 R) := hN.integrableOn.add hF.integrableOn
  have hconst : IntegrableOn (fun y => f x * K y) (ball 0 R) := hKi.const_mul _
  rw [he, integral_sub hNF hconst,
    integral_add hN.integrableOn hF.integrableOn, integral_const_mul, hNball, hFball]
  have hz : (∫ y in ball 0 R, K y) = 0 := truncatedNewtonianEntry_ball i j hr R
  rw [hz, mul_zero, sub_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_hessian_near_far {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      nearSingularPart f (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r x +
      scalarConvolution (truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) r) f x +
      f x * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  obtain ⟨R, hR, hsp⟩ := hgc.isCompact.isBounded.subset_ball_lt (2 * r) 0
  have hsp' : Function.support (fun y => f (x - y)) ⊆ ball 0 R := subset_closure.trans hsp
  rw [newtonianPotential_hessian hm f hf hfc x (by linarith) hsp',
    compensated_ball_split (show 1 ≤ m by omega) f (hf.of_le (by norm_num)) hfc x i j hr hR.le hsp']

end OAI.Analysis.PDE.Schauder
end
end WrapFile0939

noncomputable section WrapFile0943
noncomputable section
open MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem schauder_scale_identity {r : ℝ} (hr : 0 < r) (α : ℝ) :
    (r / 2) ^ (α - 1) * r = (1 / 2 : ℝ) ^ (α - 1) * r ^ α := by
  rw [show r / 2 = (1 / 2 : ℝ) * r by ring,
    Real.mul_rpow (by positivity) hr.le, mul_assoc,
    ← Real.rpow_add_one hr.ne', sub_add_cancel]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_hessian_entry_holder {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (i j : Fin m) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      |fderiv ℝ (fderiv ℝ (newtonianPotential f)) z
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) -
        fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
        C * H * ‖z - x‖ ^ α := by
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
  obtain ⟨B, hB, hfar⟩ := farConvolution_difference_bound (show 1 ≤ m by omega) v w
  let N : ℝ := newtonianSizeConstant m *
    rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α * (3 : ℝ) ^ α
  let F : ℝ := B * (1 / 2 : ℝ) ^ (α - 1) *
    rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α
  let D : ℝ := if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (newtonianSizeConstant_nonneg m)
    (rieszBallMass_nonneg _ _)) (Real.rpow_nonneg (by norm_num) _)
  have hF : 0 ≤ F := mul_nonneg (mul_nonneg hB.le (Real.rpow_nonneg (by norm_num) _))
    (rieszTailMass_nonneg _ _)
  refine ⟨2 * N + F + |D| + 1, by positivity, ?_⟩
  intro f hf hfc H hH hh x z
  by_cases hxz : z = x
  · simp [hxz, Real.zero_rpow hα.ne']
  have hr : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  let r := ‖z - x‖
  have hinc (a : EuclideanSpace ℝ (Fin m)) : ∀ y, |f (a - y) - f a| ≤ H * ‖y‖ ^ α := by
    intro y
    have he : a - y - a = -y := by abel
    simpa only [he, norm_neg] using hh (a - y) a
  have hnear (a : EuclideanSpace ℝ (Fin m)) : |nearSingularPart f v w r a| ≤ N * H * r ^ α := by
    have hn := nearSingularPart_bound (show 1 ≤ m by omega) f a v w hr hH hα (hinc a)
    have hv : ‖v‖ = 1 := by simp [v]
    have hw : ‖w‖ = 1 := by simp [w]
    rw [hv, hw, mul_one, mul_one, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le] at hn
    simpa only [N, mul_assoc, mul_comm, mul_left_comm] using hn
  have hfd : |scalarConvolution (truncatedNewtonianEntry m v w r) f z -
      scalarConvolution (truncatedNewtonianEntry m v w r) f x| ≤ F * H * r ^ α := by
    have ht := hfar r α H hr hα1 hH f (hf.of_le (by norm_num)) hfc hh x z
    have he : (H * B * (r / 2) ^ (α - 1) * rieszTailMass
        (volume : Measure (EuclideanSpace ℝ (Fin m))) α) * r = F * H * r ^ α := by
      calc
        _ = H * B * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α *
            ((r / 2) ^ (α - 1) * r) := by ring
        _ = _ := by rw [schauder_scale_identity hr]; dsimp [F]; ring
    exact he ▸ ht
  have hd : |(f z - f x) * D| ≤ |D| * H * r ^ α := by
    rw [abs_mul]
    calc
      _ ≤ (H * r ^ α) * |D| := mul_le_mul_of_nonneg_right (hh z x) (abs_nonneg D)
      _ = _ := by ring
  change |fderiv ℝ (fderiv ℝ (newtonianPotential f)) z v w -
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x v w| ≤ _
  rw [newtonianPotential_hessian_near_far hm f hf hfc z i j hr,
    newtonianPotential_hessian_near_far hm f hf hfc x i j hr]
  change |nearSingularPart f v w r z + scalarConvolution (truncatedNewtonianEntry m v w r) f z + f z * D -
    (nearSingularPart f v w r x + scalarConvolution (truncatedNewtonianEntry m v w r) f x + f x * D)| ≤ _
  calc
    _ = |(nearSingularPart f v w r z - nearSingularPart f v w r x) +
        (scalarConvolution (truncatedNewtonianEntry m v w r) f z -
          scalarConvolution (truncatedNewtonianEntry m v w r) f x) + (f z - f x) * D| := by congr 1; ring
    _ ≤ (|nearSingularPart f v w r z| + |nearSingularPart f v w r x|) +
        |scalarConvolution (truncatedNewtonianEntry m v w r) f z -
          scalarConvolution (truncatedNewtonianEntry m v w r) f x| + |(f z - f x) * D| := by
      have h1 := abs_add_le
        (nearSingularPart f v w r z - nearSingularPart f v w r x +
          (scalarConvolution (truncatedNewtonianEntry m v w r) f z -
            scalarConvolution (truncatedNewtonianEntry m v w r) f x)) ((f z - f x) * D)
      have h2 := abs_add_le (nearSingularPart f v w r z - nearSingularPart f v w r x)
        (scalarConvolution (truncatedNewtonianEntry m v w r) f z -
          scalarConvolution (truncatedNewtonianEntry m v w r) f x)
      have h3 := abs_sub (nearSingularPart f v w r z) (nearSingularPart f v w r x)
      linarith only [h1, h2, h3]
    _ ≤ (2 * N + F + |D|) * H * r ^ α := by linarith [hnear z, hnear x]
    _ ≤ (2 * N + F + |D| + 1) * H * ‖z - x‖ ^ α := by
      dsimp [r]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hH)
        (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.PDE.Schauder
end
end WrapFile0943

noncomputable section WrapFile0944
noncomputable section
open MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclidean_bilinear_entry_le_norm {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (i j : Fin m) :
    |A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ ‖A‖ := by
  have h := (A (EuclideanSpace.single i (1 : ℝ))).le_opNorm (EuclideanSpace.single j (1 : ℝ))
  have h' := A.le_opNorm (EuclideanSpace.single i (1 : ℝ))
  simpa using h.trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclidean_bilinear_expansion {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (v w : EuclideanSpace ℝ (Fin m)) :
    A v w = ∑ i : Fin m, ∑ j : Fin m, (v i * w j) *
      A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  have hv : (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v
  have hw : (∑ j : Fin m, w j • EuclideanSpace.single j (1 : ℝ)) = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr w
  calc
    _ = A (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ))
        (∑ j : Fin m, w j • EuclideanSpace.single j (1 : ℝ)) := by rw [hv, hw]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclidean_bilinear_norm_le_sum {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    ‖A‖ ≤ ∑ i : Fin m, ∑ j : Fin m,
      |A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [euclidean_bilinear_expansion, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |(v i * w j) * A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| * ‖v‖ * ‖w‖ := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_mul]
      have hv : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      have hw : |w j| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w j
      nlinarith [mul_le_mul hv hw (abs_nonneg (w j)) (norm_nonneg v),
        abs_nonneg (A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))]
    _ = _ := by simp only [Finset.sum_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_hessian_holder {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) z -
        fderiv ℝ (fderiv ℝ (newtonianPotential f)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  choose C hC hbound using newtonianPotential_hessian_entry_holder hm hα hα1
  have hsum : 0 ≤ ∑ i, ∑ j, C i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hC i j).le
  refine ⟨(∑ i, ∑ j, C i j) + 1, by linarith, ?_⟩
  intro f hf hfc H hH hh x z
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |(fderiv ℝ (fderiv ℝ (newtonianPotential f)) z -
          fderiv ℝ (fderiv ℝ (newtonianPotential f)) x)
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| :=
      euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, C i j * H * ‖z - x‖ ^ α := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      simpa using hbound i j f hf hfc H hH hh x z
    _ = (∑ i, ∑ j, C i j) * H * ‖z - x‖ ^ α := by simp only [Finset.sum_mul]
    _ ≤ ((∑ i, ∑ j, C i j) + 1) * H * ‖z - x‖ ^ α := by
      gcongr
      linarith

end OAI.Analysis.PDE.Schauder
end
end WrapFile0944

noncomputable section WrapFile0945
noncomputable section
open MeasureTheory Set Metric
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  scalarConvolution (φ.normed volume) f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothData φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    φ.contDiff_normed hf.locallyIntegrable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hfc : HasCompactSupport f) :
    HasCompactSupport (smoothData φ f) :=
  φ.hasCompactSupport_normed.convolution (ContinuousLinearMap.mul ℝ ℝ) hfc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothData_holder {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) (x z : EuclideanSpace ℝ (Fin m)) :
    |smoothData φ f x - smoothData φ f z| ≤ H * ‖x - z‖ ^ α := by
  have hi (a : EuclideanSpace ℝ (Fin m)) : Integrable (fun y => φ.normed volume y * f (a - y)) :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
      φ.continuous_normed hf.locallyIntegrable a
  change |(∫ y, φ.normed volume y * f (x - y)) - (∫ y, φ.normed volume y * f (z - y))| ≤ _
  rw [← integral_sub (hi x) (hi z), ← Real.norm_eq_abs]
  have hbound : ∀ᵐ y, ‖φ.normed volume y * f (x - y) - φ.normed volume y * f (z - y)‖ ≤
      φ.normed volume y * (H * ‖x - z‖ ^ α) := by
    filter_upwards with y
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed y), Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed y)
    have he : x - y - (z - y) = x - z := by abel
    simpa only [he] using hh (x - y) (z - y)
  have hb := norm_integral_le_of_norm_le (φ.integrable_normed.mul_const (H * ‖x - z‖ ^ α)) hbound
  simpa only [integral_mul_const, φ.integral_normed, one_mul] using hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothData_error {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) (x : EuclideanSpace ℝ (Fin m)) :
    |smoothData φ f x - f x| ≤ H * φ.rOut ^ α := by
  have h := φ.dist_normed_convolution_le (μ := volume) hf.aestronglyMeasurable
    (x₀ := x) (ε := H * φ.rOut ^ α) (fun y hy => ?_)
  · simpa only [smoothData, scalarConvolution, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, dist_eq_norm, Real.norm_eq_abs] using h
  · rw [dist_eq_norm, Real.norm_eq_abs]
    exact (hh y x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (by simpa only [mem_ball, dist_eq_norm] using hy.le) hα) hH)

end OAI.Analysis.PDE.Schauder
end
end WrapFile0945

noncomputable section WrapFile0946
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology Convolution
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def standardMollifier (m k : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
  ⟨(1 / 2 : ℝ) ^ k / 2, (1 / 2 : ℝ) ^ k,
    half_pos (pow_pos (by norm_num) k), half_lt_self (pow_pos (by norm_num) k)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem standardMollifier_radius_tendsto (m : ℕ) :
    Tendsto (fun k => (standardMollifier m k).rOut) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (smoothData φ f) x v = smoothData φ (fun y => fderiv ℝ f y v) x :=
  fderiv_scalarConvolution_data _ f φ.continuous_normed.locallyIntegrable hf hfc x v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (smoothData φ f)) x v w =
      smoothData φ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 1 (fun y => fderiv ℝ f y w) := hDf.clm_apply contDiff_const
  have hDU : ContDiff ℝ 1 (fderiv ℝ (smoothData φ f)) :=
    (contDiff_smoothData φ f hf.continuous).fderiv_right (by simp)
  have he : (fun y => fderiv ℝ (smoothData φ f) y w) = smoothData φ (fun y => fderiv ℝ f y w) :=
    funext (fun y => fderiv_smoothData φ f hf1 hfc y w)
  rw [← fderiv_apply_const _ x w v (hDU.differentiable one_ne_zero x), he,
    fderiv_smoothData φ _ hg (hfc.fderiv_apply ℝ w)]
  congr 1
  funext y
  exact fderiv_apply_const _ y w v (hDf.differentiable one_ne_zero y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothData_tendsto {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun k => smoothData (standardMollifier m k) f x) atTop (𝓝 (f x)) := by
  exact ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    (standardMollifier_radius_tendsto m) hf x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_smoothData_tendsto {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun k => fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) f)) x v w)
      atTop (𝓝 (fderiv ℝ (fderiv ℝ f) x v w)) := by
  simp_rw [second_fderiv_smoothData _ f hf hfc]
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact smoothData_tendsto _ ((hDf.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const) x

end OAI.Analysis.PDE.Schauder
end
end WrapFile0946

noncomputable section WrapFile1096
noncomputable section
open MeasureTheory Set Metric InnerProductSpace
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem truncatedNewtonianEntry_unit_bound {m : ℕ}
    (v w y : EuclideanSpace ℝ (Fin m)) :
    |truncatedNewtonianEntry m v w 1 y| ≤ newtonianSizeConstant m * ‖v‖ * ‖w‖ := by
  have hD := newtonianSizeConstant_nonneg m
  by_cases hy : ‖y‖ ≤ 1
  · rw [truncatedNewtonianEntry_zero m v w (by norm_num) hy, abs_zero]
    positivity
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  have hb := newtonianEntry_bound m hy0 v w
  have hp : ‖y‖ ^ (-(m : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hy) (neg_nonpos.mpr (Nat.cast_nonneg m))
  have hc : |1 - radialCutoff 1 y| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one 1 y))]
    linarith [radialCutoff_nonneg 1 y]
  change |(1 - radialCutoff 1 y) * newtonianSecond m y v w| ≤ _
  rw [abs_mul]
  calc
    _ ≤ 1 * |newtonianSecond m y v w| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ ≤ newtonianSizeConstant m * ‖y‖ ^ (-(m : ℝ)) * ‖v‖ * ‖w‖ := by simpa using hb
    _ ≤ _ := by
      gcongr
      simpa using mul_le_mul_of_nonneg_left hp hD

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scalarConvolution_bound_of_bounded_kernel {m : ℕ}
    (K f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Integrable f)
    {B : ℝ} (hb : ∀ y, |K y| ≤ B) (x : EuclideanSpace ℝ (Fin m)) :
    |scalarConvolution K f x| ≤ B * ∫ y, |f y| := by
  change ‖∫ y, K y * f (x - y)‖ ≤ _
  have hi : Integrable (fun y => B * |f (x - y)|) := (hf.comp_sub_left x).norm.const_mul B
  have hmajor : ∀ᵐ y, ‖K y * f (x - y)‖ ≤ B * |f (x - y)| := by
    filter_upwards with y
    simpa only [norm_mul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_right (hb y) (abs_nonneg (f (x - y)))
  have h := norm_integral_le_of_norm_le hi hmajor
  have he : (∫ y, |f (x - y)|) = ∫ y, |f y| := integral_sub_left_eq_self (fun y => |f y|) volume x
  rw [integral_const_mul, he] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_hessian_entry_bound {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {H U I : ℝ}
    (hH : 0 ≤ H) (hU : 0 ≤ U) (_ : 0 ≤ I)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (hu : ∀ x, |f x| ≤ U) (hi : (∫ y, |f y|) ≤ I)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
      H * newtonianSizeConstant m * rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α * 3 ^ α +
        newtonianSizeConstant m * I +
        U * |volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m)| := by
  rw [newtonianPotential_hessian_near_far hm f hf hfc x i j (by norm_num : (0 : ℝ) < 1)]
  have hn := nearSingularPart_bound (show 1 ≤ m by omega) f x
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    (by norm_num : (0 : ℝ) < 1) hH hα (fun y => by simpa only [sub_sub_cancel_left, norm_neg] using hh (x - y) x)
  simp only [mul_one, PiLp.norm_single, norm_one] at hn
  have hfar := scalarConvolution_bound_of_bounded_kernel
    (truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) 1)
    f (hf.continuous.integrable_of_hasCompactSupport hfc)
    (fun y => by simpa using (truncatedNewtonianEntry_unit_bound
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y)) x
  have hfar' : |scalarConvolution
      (truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) 1) f x| ≤
      newtonianSizeConstant m * I := hfar.trans (mul_le_mul_of_nonneg_left hi (newtonianSizeConstant_nonneg m))
  have hdelta : |f x * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0)| ≤
      U * |volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m)| := by
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hu x) (abs_nonneg _)
    · simp only [mul_zero, abs_zero]
      positivity
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hn hfar')) hdelta)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_hessian_bound {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 f → HasCompactSupport f →
      ∀ H U I, 0 ≤ H → 0 ≤ U → 0 ≤ I →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) →
      (∀ x, |f x| ≤ U) → (∫ y, |f y|) ≤ I →
      ∀ x, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x‖ ≤ C * (H + U + I) := by
  let a := newtonianSizeConstant m * rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α * 3 ^ α
  let b := newtonianSizeConstant m
  let c := |volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m)|
  have ha : 0 ≤ a := by dsimp [a]; exact mul_nonneg (mul_nonneg (newtonianSizeConstant_nonneg m)
    (rieszBallMass_nonneg volume α)) (Real.rpow_nonneg (by norm_num) _)
  have hb : 0 ≤ b := newtonianSizeConstant_nonneg m
  have hc : 0 ≤ c := abs_nonneg _
  refine ⟨(m : ℝ) * m * (a + b + c) + 1, by positivity, ?_⟩
  intro f hf hfc H U I hH hU hI hh hu hi x
  have he (i j : Fin m) : |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
      (a + b + c) * (H + U + I) := by
    have h := newtonianPotential_hessian_entry_bound hm hα f hf hfc hH hU hI hh hu hi x i j
    have haU := mul_nonneg ha hU
    have haI := mul_nonneg ha hI
    have hbH := mul_nonneg hb hH
    have hbU := mul_nonneg hb hU
    have hcH := mul_nonneg hc hH
    have hcI := mul_nonneg hc hI
    change _ ≤ H * newtonianSizeConstant m * rieszBallMass volume α * 3 ^ α + b * I + U * c at h
    dsimp only [a] at *
    nlinarith
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (a + b + c) * (H + U + I) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => he i j))
    _ = (m : ℝ) * m * (a + b + c) * (H + U + I) := by simp; ring
    _ ≤ _ := by nlinarith

end OAI.Analysis.PDE.Schauder
end
end WrapFile1096

noncomputable section WrapFile1099
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holder_lower_exponent_of_uniform_bound {E : Type*} [NormedAddCommGroup E]
    (g : E → ℝ) {α β ρ H U : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hρ : 0 < ρ)
    (hH : 0 ≤ H) (hU : 0 ≤ U) (hu : ∀ x, |g x| ≤ U)
    (hh : ∀ x y, |g x - g y| ≤ H * ‖x - y‖ ^ α) :
    ∀ x y, |g x - g y| ≤ (H * ρ ^ (α - β) + 2 * U / ρ ^ β) * ‖x - y‖ ^ β := by
  intro x y
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hβ.ne']
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hpow : ‖x - y‖ ^ α = ‖x - y‖ ^ (α - β) * ‖x - y‖ ^ β := by
    rw [← Real.rpow_add hd]
    congr 1
    ring
  by_cases hsmall : ‖x - y‖ ≤ ρ
  · calc
      _ ≤ H * ‖x - y‖ ^ α := hh x y
      _ = H * (‖x - y‖ ^ (α - β) * ‖x - y‖ ^ β) := by rw [hpow]
      _ ≤ H * (ρ ^ (α - β) * ‖x - y‖ ^ β) := by
        gcongr
      _ ≤ _ := by
        have hb : 0 ≤ 2 * U / ρ ^ β := by positivity
        nlinarith [mul_nonneg hb (Real.rpow_nonneg hd.le β)]
  · have hlarge : ρ ^ β ≤ ‖x - y‖ ^ β :=
      Real.rpow_le_rpow hρ.le (le_of_not_ge hsmall) hβ.le
    have hb : |g x - g y| ≤ 2 * U := (abs_sub _ _).trans (by linarith [hu x, hu y])
    have hrpow : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ β
    have hquot : 2 * U ≤ (2 * U / ρ ^ β) * ‖x - y‖ ^ β := by
      calc
        2 * U = (2 * U / ρ ^ β) * ρ ^ β := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (by positivity)
    exact hb.trans (hquot.trans (by
      have : 0 ≤ (H * ρ ^ (α - β)) * ‖x - y‖ ^ β := by positivity
      nlinarith))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothData_lower_holder_error {m : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f)
    {α β H : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∀ x y, |(smoothData φ f x - f x) - (smoothData φ f y - f y)| ≤
      (4 * H * φ.rOut ^ (α - β)) * ‖x - y‖ ^ β := by
  have ha : 0 ≤ α := hβ.le.trans hβα
  have hρ : 0 < φ.rOut := φ.rIn_pos.trans φ.rIn_lt_rOut
  have herror := holder_lower_exponent_of_uniform_bound (fun x => smoothData φ f x - f x)
    hβ hβα hρ (by positivity : 0 ≤ 2 * H) (by positivity : 0 ≤ H * φ.rOut ^ α)
    (smoothData_error φ f hf hH ha hh) (fun x y => ?_)
  · intro x y
    have hp : φ.rOut ^ α = φ.rOut ^ (α - β) * φ.rOut ^ β := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    have he : 2 * H * φ.rOut ^ (α - β) + 2 * (H * φ.rOut ^ α) / φ.rOut ^ β =
        4 * H * φ.rOut ^ (α - β) := by
      rw [hp]
      field_simp
      ; ring
    simpa only [he] using herror x y
  · have hg := smoothData_holder φ f hf hh x y
    have hid : (smoothData φ f x - f x) - (smoothData φ f y - f y) =
        (smoothData φ f x - smoothData φ f y) - (f x - f y) := by ring
    rw [hid]
    exact (abs_sub _ _).trans (by linarith [hh x y])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothData_lower_holder_rate_tendsto (m : ℕ) {α β H : ℝ} (hβα : β < α) :
    Tendsto (fun k => 4 * H * (standardMollifier m k).rOut ^ (α - β)) atTop (𝓝 0) := by
  simpa using (standardMollifier_radius_tendsto m).rpow_const_nhds_zero (sub_pos.mpr hβα) |>.const_mul (4 * H)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1099

noncomputable section WrapFile1097
noncomputable section
open MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gradient_bound_of_function_hessian_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) {U K : ℝ} (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hub : ∀ x, |u x| ≤ U) (hKb : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) :
    ∀ x, ‖fderiv ℝ u x‖ ≤ 2 * U + K := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ u) := (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hLip (x y : E) : ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ K * ‖y - x‖ :=
    (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hD x) (fun x _ => hKb x) (mem_univ x) (mem_univ y)
  intro x
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let g : E → ℝ := fun y => u y - fderiv ℝ u x y
  have hg : Differentiable ℝ g := hu1.sub (fderiv ℝ u x).differentiable
  have hgd (y : E) : fderiv ℝ g y = fderiv ℝ u y - fderiv ℝ u x := by
    exact ((hu1 y).hasFDerivAt.sub (fderiv ℝ u x).hasFDerivAt).fderiv
  have hgb (y : E) (hy : y ∈ closedBall x 1) : ‖fderiv ℝ g y‖ ≤ K := by
    rw [hgd]
    have hn : ‖y - x‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hy
    exact (hLip x y).trans (by nlinarith)
  have hx : x ∈ closedBall x 1 := mem_closedBall_self (by norm_num)
  have hxv : x + v ∈ closedBall x 1 := by
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hv, le_refl]
  have hm := (convex_closedBall x (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hg y) hgb hx hxv
  have he : g (x + v) - g x = (u (x + v) - u x) - fderiv ℝ u x v := by
    dsimp [g]
    rw [map_add]
    ring
  rw [he, add_sub_cancel_left, hv, mul_one, Real.norm_eq_abs] at hm
  have hd : |u (x + v) - u x| ≤ 2 * U := (abs_sub _ _).trans (by linarith [hub (x + v), hub x])
  rw [Real.norm_eq_abs]
  have := abs_sub (u (x + v) - u x) ((u (x + v) - u x) - fderiv ℝ u x v)
  rw [sub_sub_cancel] at this
  linarith

end OAI.Analysis.PDE.Schauder
end
end WrapFile1097

noncomputable section WrapFile1100
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology Convolution Pointwise
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem support_smoothData_subset_ball {m : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {R : ℝ}
    (hf : Function.support f ⊆ ball 0 R) :
    Function.support (smoothData φ f) ⊆ ball 0 (φ.rOut + R) := by
  intro x hx
  have hs := support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ) hx
  change x ∈ Function.support (φ.normed volume) + Function.support f at hs
  obtain ⟨y, hy, z, hz, rfl⟩ := hs
  rw [φ.support_normed_eq] at hy
  have hy' : ‖y‖ < φ.rOut := by simpa using hy
  have hz' : ‖z‖ < R := by simpa using hf hz
  simpa using (norm_add_le y z).trans_lt (add_lt_add hy' hz')

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem standardMollifier_support_uniform {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hfc : HasCompactSupport f) :
    ∃ R > 0, Function.support f ⊆ ball 0 R ∧
      ∀ k, Function.support (smoothData (standardMollifier m k) f) ⊆ ball 0 R := by
  obtain ⟨R, hR, hs⟩ := hfc.isCompact.isBounded.subset_ball_lt 0 0
  have hf : Function.support f ⊆ ball 0 R := subset_closure.trans hs
  refine ⟨1 + R, by linarith, hf.trans (ball_subset_ball (by linarith)), ?_⟩
  intro k
  have hk : (standardMollifier m k).rOut ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact (support_smoothData_subset_ball _ f hf).trans (ball_subset_ball (by linarith))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_abs_le_of_support_ball {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → ℝ) {R U : ℝ}
    (hs : Function.support g ⊆ ball 0 R) (hb : ∀ x, |g x| ≤ U) :
    (∫ x, |g x|) ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) R) * U := by
  have he : (∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, |g x|) = ∫ x, |g x| := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hg : g x = 0 := by
      by_contra hg
      exact hx (hs hg)
    simp [hg]
  have h := norm_setIntegral_le_of_norm_le_const (f := fun x => |g x|) (C := U)
    (measure_ball_lt_top : volume (ball (0 : EuclideanSpace ℝ (Fin m)) R) < ⊤)
    (fun x (_ : x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R) => by simpa using hb x)
  rw [he] at h
  have hi0 : 0 ≤ ∫ x, |g x| := integral_nonneg (fun x => abs_nonneg (g x))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hi0, mul_comm] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem standardMollifier_integral_error {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∃ V ≥ 0, ∀ k, (∫ x, |smoothData (standardMollifier m k) f x - f x|) ≤
      V * (H * (standardMollifier m k).rOut ^ α) := by
  obtain ⟨R, hR, hs, hsk⟩ := standardMollifier_support_uniform f hfc
  refine ⟨volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) R), ENNReal.toReal_nonneg, ?_⟩
  intro k
  apply integral_abs_le_of_support_ball _ _ (smoothData_error _ f hf hH hα hh)
  intro x hx
  by_contra h
  have h1 : smoothData (standardMollifier m k) f x = 0 := by
    by_contra h1
    exact h (hsk k h1)
  have h2 : f x = 0 := by
    by_contra h2
    exact h (hs h2)
  exact hx (by simp [h1, h2])

end OAI.Analysis.PDE.Schauder
end
end WrapFile1100

noncomputable section WrapFile1098
noncomputable section
open MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_bound {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Integrable f) {U I : ℝ}
    (_ : 0 ≤ U) (hub : ∀ y, |f y| ≤ U) (hI : (∫ y, |f y|) ≤ I)
    (x : EuclideanSpace ℝ (Fin m)) :
    |newtonianPotential f x| ≤ U * rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2 + I := by
  let N : EuclideanSpace ℝ (Fin m) → ℝ :=
    (ball 0 1).indicator (fun y => ‖y‖ ^ (2 - (m : ℝ)))
  have hNi : Integrable N := by
    apply IntegrableOn.integrable_indicator _ measurableSet_ball
    simpa only [finrank_euclideanSpace_fin] using
      (integrableOn_riesz_majorant (volume : Measure (EuclideanSpace ℝ (Fin m)))
        (by simpa using (show 1 ≤ m by omega)) (by norm_num : (0 : ℝ) < 2) 1)
  have hmajor : Integrable (fun y => U * N y + |f (x - y)|) :=
    (hNi.const_mul U).add (hf.comp_sub_left x).norm
  have hb : ∀ᵐ y, ‖newtonianKernel m y * f (x - y)‖ ≤ U * N y + |f (x - y)| := by
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, newtonianKernel_eq_norm_rpow,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1
    · have hN : N y = ‖y‖ ^ (2 - (m : ℝ)) := Set.indicator_of_mem hy _
      rw [hN]
      have he := mul_le_mul_of_nonneg_left (hub (x - y)) (Real.rpow_nonneg (norm_nonneg y) (2 - (m : ℝ)))
      nlinarith [abs_nonneg (f (x - y))]
    · have hN : N y = 0 := Set.indicator_of_notMem hy _
      rw [hN, mul_zero, zero_add]
      have hn : 1 ≤ ‖y‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hy
      have he : ‖y‖ ^ (2 - (m : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn (by exact_mod_cast (show (2 : ℤ) - m ≤ 0 by omega))
      simpa using mul_le_mul_of_nonneg_right he (abs_nonneg (f (x - y)))
  have hb' := norm_integral_le_of_norm_le hmajor hb
  have hNint : (∫ y, N y) = rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2 := by
    rw [show N = (ball (0 : EuclideanSpace ℝ (Fin m)) 1).indicator (fun y => ‖y‖ ^ (2 - (m : ℝ))) from rfl,
      integral_indicator measurableSet_ball]
    simpa only [finrank_euclideanSpace_fin, Real.one_rpow, one_mul] using
      (integral_riesz_majorant_ball (volume : Measure (EuclideanSpace ℝ (Fin m))) 2 (by norm_num : (0 : ℝ) < 1))
  have hfint : (∫ y, |f (x - y)|) = ∫ y, |f y| := integral_sub_left_eq_self (fun y => |f y|) volume x
  have hfi : Integrable (fun y => |f (x - y)|) := (hf.comp_sub_left x).norm
  rw [integral_add (hNi.const_mul U) hfi, integral_const_mul, hNint, hfint] at hb'
  change ‖∫ y, newtonianKernel m y * f (x - y)‖ ≤ _
  exact hb'.trans (add_le_add le_rfl hI)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_sub {m : ℕ} (hm : 1 ≤ m)
    (f g : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    newtonianPotential (fun x => f x - g x) = fun x => newtonianPotential f x - newtonianPotential g x := by
  funext x
  unfold newtonianPotential
  simp_rw [mul_sub]
  exact integral_sub (newtonianPotential_integrable hm f hf hfc x)
    (newtonianPotential_integrable hm g hg hgc x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_gradient_bound {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 f → HasCompactSupport f →
      ∀ H U I, 0 ≤ H → 0 ≤ U → 0 ≤ I →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) →
      (∀ x, |f x| ≤ U) → (∫ y, |f y|) ≤ I →
      ∀ x, ‖fderiv ℝ (newtonianPotential f) x‖ ≤ C * (H + U + I) := by
  obtain ⟨C, hC, hc⟩ := newtonianPotential_hessian_bound hm hα
  let B := rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2
  have hB : 0 ≤ B := rieszBallMass_nonneg volume 2
  refine ⟨2 * (B + 1) + C, by positivity, ?_⟩
  intro f hf hfc H U I hH hU hI hh hu hi x
  have hpot := newtonianPotential_bound hm f (hf.continuous.integrable_of_hasCompactSupport hfc) hU hu hi
  have hHess := hc f hf hfc H U I hH hU hI hh hu hi
  have hgrad := gradient_bound_of_function_hessian_bound (newtonianPotential f)
    (contDiff_newtonianPotential (show 1 ≤ m by omega) f hf hfc)
    (by positivity : 0 ≤ U * B + I) (by positivity : 0 ≤ C * (H + U + I)) hpot hHess x
  exact hgrad.trans (by nlinarith [mul_nonneg hB hH, mul_nonneg hB hI])

end OAI.Analysis.PDE.Schauder
end
end WrapFile1098

noncomputable section WrapFile1101
noncomputable section
open MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y - g y) = fun y => fderiv ℝ f y - fderiv ℝ g y := by
    funext y
    exact ((hf.differentiable (by norm_num) y).hasFDerivAt.sub
      (hg.differentiable (by norm_num) y).hasFDerivAt).fderiv
  rw [he]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.sub
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_derivative_sub {m : ℕ} (hm : 1 ≤ m)
    (f g : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (x : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (newtonianPotential (fun y => f y - g y)) x =
      fderiv ℝ (newtonianPotential f) x - fderiv ℝ (newtonianPotential g) x := by
  rw [newtonianPotential_sub hm f g hf.continuous hg.continuous hfc hgc]
  exact (((contDiff_newtonianPotential hm f hf hfc).differentiable (by norm_num) x).hasFDerivAt.sub
    ((contDiff_newtonianPotential hm g hg hgc).differentiable (by norm_num) x).hasFDerivAt).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_second_derivative_sub {m : ℕ} (hm : 1 ≤ m)
    (f g : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (x : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (newtonianPotential (fun y => f y - g y))) x =
      fderiv ℝ (fderiv ℝ (newtonianPotential f)) x - fderiv ℝ (fderiv ℝ (newtonianPotential g)) x := by
  rw [newtonianPotential_sub hm f g hf.continuous hg.continuous hfc hgc]
  exact second_fderiv_sub _ _ (contDiff_newtonianPotential hm f hf hfc) (contDiff_newtonianPotential hm g hg hgc) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonian_solution_stability {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f g : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → ContDiff ℝ 2 g → HasCompactSupport f → HasCompactSupport g →
      ∀ H U I, 0 ≤ H → 0 ≤ U → 0 ≤ I →
      (∀ x y, |(f x - g x) - (f y - g y)| ≤ H * ‖x - y‖ ^ α) →
      (∀ x, |f x - g x| ≤ U) → (∫ y, |f y - g y|) ≤ I →
      (∀ x, |newtonianPotential f x - newtonianPotential g x| ≤ C * (H + U + I)) ∧
      (∀ x, ‖fderiv ℝ (newtonianPotential f) x - fderiv ℝ (newtonianPotential g) x‖ ≤ C * (H + U + I)) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential g)) x‖ ≤ C * (H + U + I)) ∧
      (∀ x y, ‖(fderiv ℝ (fderiv ℝ (newtonianPotential f)) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential g)) x) -
        (fderiv ℝ (fderiv ℝ (newtonianPotential f)) y -
        fderiv ℝ (fderiv ℝ (newtonianPotential g)) y)‖ ≤ C * H * ‖x - y‖ ^ α) := by
  obtain ⟨C₁, hC₁, hc₁⟩ := newtonianPotential_gradient_bound hm hα
  obtain ⟨C₂, hC₂, hc₂⟩ := newtonianPotential_hessian_bound hm hα
  obtain ⟨C₃, hC₃, hc₃⟩ := newtonianPotential_hessian_holder hm hα hα1
  let B := rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2
  have hB : 0 ≤ B := rieszBallMass_nonneg volume 2
  let C := B + 1 + C₁ + C₂ + C₃
  have hC : 0 < C := by dsimp [C]; positivity
  have h1 : C₁ ≤ C := by dsimp [C]; linarith
  have h2 : C₂ ≤ C := by dsimp [C]; linarith
  have h3 : C₃ ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro f g hf hg hfc hgc H U I hH hU hI hh hu hi
  let q := fun y => f y - g y
  have hq : ContDiff ℝ 2 q := hf.sub hg
  have hqc : HasCompactSupport q := hfc.sub hgc
  have hm1 : 1 ≤ m := by omega
  have hpot := newtonianPotential_sub hm1 f g hf.continuous hg.continuous hfc hgc
  have hgrad := newtonianPotential_derivative_sub hm1 f g hf hg hfc hgc
  have hhess := newtonianPotential_second_derivative_sub hm1 f g hf hg hfc hgc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have h := newtonianPotential_bound hm q (hq.continuous.integrable_of_hasCompactSupport hqc) hU hu hi x
    dsimp only [q] at h
    rw [hpot] at h
    apply h.trans
    have hU' := mul_nonneg (show 0 ≤ C - B by dsimp [C]; linarith) hU
    have hI' := mul_nonneg (show 0 ≤ C - 1 by dsimp [C]; linarith) hI
    nlinarith [mul_nonneg hC.le hH]
  · intro x
    have h := hc₁ q hq hqc H U I hH hU hI hh hu hi x
    dsimp only [q] at h
    rw [hgrad] at h
    exact h.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  · intro x
    have h := hc₂ q hq hqc H U I hH hU hI hh hu hi x
    dsimp only [q] at h
    rw [hhess] at h
    exact h.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  · intro x y
    have h := hc₃ q hq hqc H hH hh y x
    dsimp only [q] at h
    rw [hhess, hhess] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hH) (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1101

noncomputable section WrapFile1102
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothData_pairwise_bounds {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α β : ℝ} (hH : 0 ≤ H) (hβ : 0 < β) (hβα : β < α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∃ r : ℕ → ℝ, (∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ k l,
      (∀ x y, |(smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x) -
        (smoothData (standardMollifier m k) f y - smoothData (standardMollifier m l) f y)| ≤
        (r k + r l) * ‖x - y‖ ^ β) ∧
      (∀ x, |smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x| ≤ r k + r l) ∧
      ((∫ x, |smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x|) ≤ r k + r l) := by
  have hα : 0 < α := hβ.trans hβα
  obtain ⟨V, hV, hL1⟩ := standardMollifier_integral_error f hf hfc hH hα.le hh
  let e (k : ℕ) := H * (standardMollifier m k).rOut ^ α
  let a (k : ℕ) := 4 * H * (standardMollifier m k).rOut ^ (α - β)
  let r (k : ℕ) := a k + (1 + V) * e k
  have he0 (k) : 0 ≤ e k := mul_nonneg hH (Real.rpow_nonneg (standardMollifier m k).rOut_pos.le α)
  have ha0 (k) : 0 ≤ a k := mul_nonneg (by positivity) (Real.rpow_nonneg (standardMollifier m k).rOut_pos.le (α - β))
  have he (k) : e k ≤ r k := by dsimp [r]; nlinarith [he0 k, ha0 k, mul_nonneg hV (he0 k)]
  have ha (k) : a k ≤ r k := le_add_of_nonneg_right (mul_nonneg (by linarith) (he0 k))
  have hv (k) : V * e k ≤ r k := by dsimp [r]; nlinarith [he0 k, ha0 k]
  have heT : Tendsto e atTop (𝓝 0) := by
    simpa [e] using ((standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul H
  have haT : Tendsto a atTop (𝓝 0) := smoothData_lower_holder_rate_tendsto m hβα
  have hrT : Tendsto r atTop (𝓝 0) := by
    simpa [r] using haT.add (heT.const_mul (1 + V))
  refine ⟨r, fun k => (he0 k).trans (he k), hrT, ?_⟩
  intro k l
  let d (k : ℕ) (x : EuclideanSpace ℝ (Fin m)) := smoothData (standardMollifier m k) f x - f x
  have hd (k x) : |d k x| ≤ e k := smoothData_error _ f hf hH hα.le hh x
  have hdh (k x y) : |d k x - d k y| ≤ a k * ‖x - y‖ ^ β :=
    smoothData_lower_holder_error _ f hf hβ hβα.le hH hh x y
  have hdiff (x) : smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x = d k x - d l x := by
    dsimp [d]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [hdiff x, hdiff y]
    have hid : (d k x - d l x) - (d k y - d l y) = (d k x - d k y) - (d l x - d l y) := by ring
    rw [hid]
    calc
      _ ≤ |d k x - d k y| + |d l x - d l y| := abs_sub _ _
      _ ≤ a k * ‖x - y‖ ^ β + a l * ‖x - y‖ ^ β := add_le_add (hdh k x y) (hdh l x y)
      _ ≤ (r k + r l) * ‖x - y‖ ^ β := by
        have hn := Real.rpow_nonneg (norm_nonneg (x - y)) β
        nlinarith [mul_le_mul_of_nonneg_right (ha k) hn, mul_le_mul_of_nonneg_right (ha l) hn]
  · intro x
    rw [hdiff x]
    exact (abs_sub _ _).trans ((add_le_add (hd k x) (hd l x)).trans (add_le_add (he k) (he l)))
  · have hdi (k) : Integrable (fun x => |d k x|) :=
      (((contDiff_smoothData _ f hf).continuous.sub hf).integrable_of_hasCompactSupport
        ((hasCompactSupport_smoothData _ f hfc).sub hfc)).norm
    have hdiffi : Integrable (fun x => |d k x - d l x|) :=
      (((contDiff_smoothData (standardMollifier m k) f hf).continuous.sub
        (contDiff_smoothData (standardMollifier m l) f hf).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_smoothData _ f hfc).sub (hasCompactSupport_smoothData _ f hfc))).norm.congr
          (Filter.Eventually.of_forall (fun x => by
            change |smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x| = |d k x - d l x|
            rw [hdiff x]))
    simp_rw [hdiff]
    calc
      _ ≤ ∫ x, |d k x| + |d l x| := integral_mono hdiffi ((hdi k).add (hdi l)) (fun x => abs_sub _ _)
      _ = (∫ x, |d k x|) + ∫ x, |d l x| := integral_add (hdi k) (hdi l)
      _ ≤ V * e k + V * e l := add_le_add (hL1 k) (hL1 l)
      _ ≤ r k + r l := add_le_add (hv k) (hv l)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1102

noncomputable section WrapFile1103
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mollifiedNewtonianPotential {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) (k : ℕ) :=
  newtonianPotential (smoothData (standardMollifier m k) f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_mollifiedNewtonianPotential {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifiedNewtonianPotential f k) :=
  contDiff_newtonianPotential hm _ (contDiff_smoothData _ f hf) (hasCompactSupport_smoothData _ f hfc)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mollifiedNewtonianPotential_cauchy {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α β : ℝ} (hH : 0 ≤ H) (hβ : 0 < β) (hβα : β < α) (hα1 : α < 1)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∃ r : ℕ → ℝ, (∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧ ∀ k l,
      (∀ x, |mollifiedNewtonianPotential f k x - mollifiedNewtonianPotential f l x| ≤ r k + r l) ∧
      (∀ x, ‖fderiv ℝ (mollifiedNewtonianPotential f k) x - fderiv ℝ (mollifiedNewtonianPotential f l) x‖ ≤ r k + r l) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) x -
        fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f l)) x‖ ≤ r k + r l) ∧
      (∀ x y, ‖(fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) x -
        fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f l)) x) -
        (fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) y -
        fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f l)) y)‖ ≤
        (r k + r l) * ‖x - y‖ ^ β) := by
  obtain ⟨s, hs, hsT, hdata⟩ := smoothData_pairwise_bounds f hf hfc hH hβ hβα hh
  obtain ⟨C, hC, hc⟩ := newtonian_solution_stability hm hβ (hβα.trans hα1)
  refine ⟨fun k => 3 * C * s k, fun k => mul_nonneg (by positivity) (hs k), ?_, ?_⟩
  · simpa using hsT.const_mul (3 * C)
  · intro k l
    obtain ⟨hholder, hsup, hL1⟩ := hdata k l
    obtain ⟨hv, hg, hhess, hhessH⟩ := hc
      (smoothData (standardMollifier m k) f) (smoothData (standardMollifier m l) f)
      ((contDiff_smoothData _ f hf).of_le (by simp)) ((contDiff_smoothData _ f hf).of_le (by simp))
      (hasCompactSupport_smoothData _ f hfc) (hasCompactSupport_smoothData _ f hfc)
      (s k + s l) (s k + s l) (s k + s l) (add_nonneg (hs k) (hs l)) (add_nonneg (hs k) (hs l)) (add_nonneg (hs k) (hs l))
      hholder hsup hL1
    have he : C * (s k + s l + (s k + s l) + (s k + s l)) = 3 * C * s k + 3 * C * s l := by ring
    have he' : C * (s k + s l) ≤ 3 * C * s k + 3 * C * s l := by
      nlinarith [mul_nonneg hC.le (hs k), mul_nonneg hC.le (hs l)]
    refine ⟨fun x => (hv x).trans_eq he, fun x => (hg x).trans_eq he,
      fun x => (hhess x).trans_eq he, ?_⟩
    intro x y
    exact (hhessH x y).trans (mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg (norm_nonneg _) _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mollifiedNewtonianPotential_tendsto {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun k => mollifiedNewtonianPotential f k x) atTop (𝓝 (newtonianPotential f x)) := by
  obtain ⟨V, hV, hL1⟩ := standardMollifier_integral_error f hf hfc hH hα.le hh
  let e (k : ℕ) := H * (standardMollifier m k).rOut ^ α
  let B := rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2
  have ht : Tendsto (fun k => (B + V) * e k) atTop (𝓝 0) := by
    simpa [e] using (((standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul H).const_mul (B + V)
  have hb (k : ℕ) : |mollifiedNewtonianPotential f k x - newtonianPotential f x| ≤ (B + V) * e k := by
    let q := fun y => smoothData (standardMollifier m k) f y - f y
    have hq : Continuous q := (contDiff_smoothData _ f hf).continuous.sub hf
    have hqc : HasCompactSupport q := (hasCompactSupport_smoothData _ f hfc).sub hfc
    have hu := smoothData_error (standardMollifier m k) f hf hH hα.le hh
    have he0 : 0 ≤ e k := mul_nonneg hH (Real.rpow_nonneg (standardMollifier m k).rOut_pos.le α)
    have h := newtonianPotential_bound hm q (hq.integrable_of_hasCompactSupport hqc) he0 hu (hL1 k) x
    dsimp only [q] at h
    rw [newtonianPotential_sub (show 1 ≤ m by omega) _ f (contDiff_smoothData _ f hf).continuous hf
      (hasCompactSupport_smoothData _ f hfc) hfc] at h
    exact h.trans_eq (by dsimp [B, e]; ring)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with k hk
  rw [dist_eq_norm, Real.norm_eq_abs]
  exact (hb k).trans_lt hk

end OAI.Analysis.PDE.Schauder
end
end WrapFile1103

noncomputable section WrapFile1104
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem clm_apply_tendsto {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → E →L[ℝ] F} {g : E →L[ℝ] F}
    (hf : Tendsto f atTop (𝓝 g)) (v : E) :
    Tendsto (fun k => f k v) atTop (𝓝 (g v)) :=
  ((ContinuousLinearMap.apply ℝ F v).continuous.tendsto g).comp hf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_sub_tendsto {F : Type*} [NormedAddCommGroup F]
    {f g : ℕ → F} {a b : F}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun k => ‖f k - g k‖) atTop (𝓝 ‖a - b‖) := (hf.sub hg).norm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_limit_of_pairwise_bound {X F : Type*}
    [NormedAddCommGroup F] [CompleteSpace F]
    (f : ℕ → X → F) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ k l x, ‖f k x - f l x‖ ≤ r k + r l) :
    ∃ g : X → F, (∀ k x, ‖f k x - g x‖ ≤ r k) ∧ TendstoUniformly f g atTop := by
  have hc (x : X) : CauchySeq (fun k => f k x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (Iio_mem_nhds (half_pos hε)))
    refine ⟨N, fun k hk l hl => ?_⟩
    rw [dist_eq_norm]
    exact (hb k l x).trans_lt (by linarith [hN k hk, hN l hl])
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hc x)
  have hbg (k : ℕ) (x : X) : ‖f k x - g x‖ ≤ r k := by
    have ht := (((hg x).const_sub (f k x)).norm).sub (hr.const_add (r k))
    have ht' : Tendsto (fun l => ‖f k x - f l x‖ - (r k + r l)) atTop (𝓝 (‖f k x - g x‖ - r k)) := by
      simpa using ht
    have h := le_of_tendsto ht' (Filter.Eventually.of_forall (fun l => sub_nonpos.mpr (hb k l x)))
    linarith
  refine ⟨g, hbg, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hr.eventually (Iio_mem_nhds hε)] with k hk
  intro x
  rw [dist_eq_norm, norm_sub_rev]
  exact (hbg k x).trans_lt hk

end OAI.Analysis.PDE.Schauder
end
end WrapFile1104

noncomputable section WrapFile1105
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_C2_limit {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hα1 : α < 1)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ContDiff ℝ 2 (newtonianPotential f) ∧
      TendstoUniformly (fun k => fderiv ℝ (mollifiedNewtonianPotential f k))
        (fderiv ℝ (newtonianPotential f)) atTop ∧
      TendstoUniformly (fun k => fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)))
        (fderiv ℝ (fderiv ℝ (newtonianPotential f))) atTop := by
  obtain ⟨r, hr, hrT, hc⟩ := mollifiedNewtonianPotential_cauchy hm f hf hfc hH
    (half_pos hα) (half_lt_self hα) hα1 hh
  obtain ⟨G, hGb, hG⟩ := exists_uniform_limit_of_pairwise_bound
    (fun k => fderiv ℝ (mollifiedNewtonianPotential f k)) r hrT (fun k l x => (hc k l).2.1 x)
  obtain ⟨J, hJb, hJ⟩ := exists_uniform_limit_of_pairwise_bound
    (fun k => fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k))) r hrT (fun k l x => (hc k l).2.2.1 x)
  have hs (k : ℕ) : ContDiff ℝ 2 (mollifiedNewtonianPotential f k) :=
    (contDiff_mollifiedNewtonianPotential (show 1 ≤ m by omega) f hf hfc k).of_le (by simp)
  have hDf (x : EuclideanSpace ℝ (Fin m)) : HasFDerivAt (newtonianPotential f) (G x) x :=
    hasFDerivAt_of_tendstoUniformly hG
      (fun k x => ((hs k).differentiable (by norm_num) x).hasFDerivAt)
      (mollifiedNewtonianPotential_tendsto hm f hf hfc hH hα hh) x
  have hDG (x : EuclideanSpace ℝ (Fin m)) : HasFDerivAt G (J x) x :=
    hasFDerivAt_of_tendstoUniformly hJ
      (fun k x => (((hs k).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt)
      (fun x => hG.tendsto_at x) x
  have hGid : fderiv ℝ (newtonianPotential f) = G := funext (fun x => (hDf x).fderiv)
  have hJid : fderiv ℝ (fderiv ℝ (newtonianPotential f)) = J := by
    rw [hGid]
    exact funext (fun x => (hDG x).fderiv)
  have hJcont : Continuous J := hJ.continuous (Frequently.of_forall (fun k =>
    (((hs k).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous))
  have hGc : ContDiff ℝ 1 G := by
    rw [contDiff_one_iff_fderiv]
    exact ⟨fun x => (hDG x).differentiableAt, by simpa only [funext (fun x => (hDG x).fderiv)] using hJcont⟩
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ (1 + 1) (newtonianPotential f)
    rw [contDiff_succ_iff_fderiv]
    exact ⟨fun x => (hDf x).differentiableAt, by simp, by simpa only [hGid] using hGc⟩
  · simpa only [hGid] using hG
  · simpa only [hJid] using hJ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem newtonianPotential_holder_hessian {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), Continuous f → HasCompactSupport f →
      ∀ H, 0 ≤ H → (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) →
      ∀ x y, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential f)) y‖ ≤ C * H * ‖x - y‖ ^ α := by
  obtain ⟨C, hC, hc⟩ := newtonianPotential_hessian_holder hm hα hα1
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨(m : ℝ) * m * C, by positivity, ?_⟩
  intro f hf hfc H hH hh x y
  have hJ := (newtonianPotential_C2_limit hm f hf hfc hH hα hα1 hh).2.2
  have he (i j : Fin m) :
      |(fderiv ℝ (fderiv ℝ (newtonianPotential f)) x - fderiv ℝ (fderiv ℝ (newtonianPotential f)) y)
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ C * H * ‖x - y‖ ^ α := by
    have ht (z : EuclideanSpace ℝ (Fin m)) :
        Tendsto (fun k => fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) z
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) atTop
          (𝓝 (fderiv ℝ (fderiv ℝ (newtonianPotential f)) z
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))) :=
      clm_apply_tendsto (clm_apply_tendsto (hJ.tendsto_at z) (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
    change |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      fderiv ℝ (fderiv ℝ (newtonianPotential f)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ _
    apply le_of_tendsto ((ht x).sub (ht y)).abs
    filter_upwards with k
    have hentry := euclidean_bilinear_entry_le_norm
      (fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) x -
        fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) y) i j
    exact hentry.trans (hc (smoothData (standardMollifier m k) f)
      ((contDiff_smoothData _ f hf).of_le (by simp)) (hasCompactSupport_smoothData _ f hfc)
      H hH (smoothData_holder _ f hf hh) y x)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |(fderiv ℝ (fderiv ℝ (newtonianPotential f)) x - fderiv ℝ (fderiv ℝ (newtonianPotential f)) y)
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, C * H * ‖x - y‖ ^ α :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => he i j))
    _ = _ := by simp; ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile1105

noncomputable section WrapFile1076
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothData_hessian_kernel {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (smoothData φ u)) x v w =
      ∫ y, fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v * u (x - y) := by
  rw [second_fderiv_smoothData φ u hu huc]
  have hg : ContDiff ℝ 2 (fun y => u (x - y)) := hu.comp (contDiff_const.sub contDiff_id)
  have hgc := huc.comp_homeomorph (Homeomorph.subLeft x)
  have h := integral_mul_second_fderiv_compact (φ.normed volume) (fun y => u (x - y))
    φ.contDiff_normed hg hgc v w
  simpa only [smoothData, scalarConvolution, second_fderiv_reflect_translate u hu] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mollifier_hessian_integrable {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (v w : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y => fderiv ℝ (fderiv ℝ (φ.normed volume)) y v w) := by
  have hK : ContDiff ℝ 2 (φ.normed volume) := φ.contDiff_normed
  have hD : ContDiff ℝ 1 (fderiv ℝ (φ.normed volume)) := hK.fderiv_right (by norm_num)
  exact ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const).integrable_of_hasCompactSupport
    (((φ.hasCompactSupport_normed.fderiv ℝ).fderiv_apply ℝ v).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L w) (by simp))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mollifier_hessian_bound {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    {M : ℝ} (_ : 0 ≤ M) (hbound : ∀ x, |u x| ≤ M) (x v w : EuclideanSpace ℝ (Fin m)) :
    |fderiv ℝ (fderiv ℝ (smoothData φ u)) x v w| ≤
      M * ∫ y, |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v| := by
  rw [smoothData_hessian_kernel φ u hu huc, ← Real.norm_eq_abs]
  have hb : ∀ᵐ y, ‖fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v * u (x - y)‖ ≤
      M * |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v| := by
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound _) (abs_nonneg _)
  have hi := (mollifier_hessian_integrable φ w v).norm.const_mul M
  have hi' : Integrable (fun y => M * |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v|) := by
    simpa only [Real.norm_eq_abs] using hi
  have h := norm_integral_le_of_norm_le hi' hb
  simpa only [integral_const_mul, Real.norm_eq_abs] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_interpolation_mollifier {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ B ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) →
      ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ (m : ℝ) * m * φ.rOut ^ α * H + B * M := by
  let B : ℝ := ∑ i : Fin m, ∑ j : Fin m, ∫ y,
    |fderiv ℝ (fderiv ℝ (φ.normed volume)) y (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun y => abs_nonneg _
  refine ⟨B, hB, ?_⟩
  intro u hu huc H M hH hM hbound hh x
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hentry (i j : Fin m) : |fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ H * φ.rOut ^ α +
      M * ∫ y, |fderiv ℝ (fderiv ℝ (φ.normed volume)) y
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))| := by
    let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
    let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
    have hh' (a b : EuclideanSpace ℝ (Fin m)) :
        |fderiv ℝ (fderiv ℝ u) a v w - fderiv ℝ (fderiv ℝ u) b v w| ≤ H * ‖a - b‖ ^ α :=
      (euclidean_bilinear_entry_le_norm (fderiv ℝ (fderiv ℝ u) a - fderiv ℝ (fderiv ℝ u) b) i j).trans (hh a b)
    have he := smoothData_error φ (fun y => fderiv ℝ (fderiv ℝ u) y v w)
      ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const) hH hα hh' x
    rw [← second_fderiv_smoothData φ u hu huc x v w] at he
    have hb := mollifier_hessian_bound φ u hu huc hM hbound x v w
    have ht' := abs_add_le (fderiv ℝ (fderiv ℝ u) x v w - fderiv ℝ (fderiv ℝ (smoothData φ u)) x v w)
      (fderiv ℝ (fderiv ℝ (smoothData φ u)) x v w)
    rw [sub_add_cancel, abs_sub_comm] at ht'
    exact ht'.trans (add_le_add he hb)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, (H * φ.rOut ^ α + M * ∫ y,
        |fderiv ℝ (fderiv ℝ (φ.normed volume)) y (EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ))|) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, B]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_interpolation {m : ℕ} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) →
      ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε * H + B * M := by
  have ht : Tendsto (fun k => (m : ℝ) * m * (standardMollifier m k).rOut ^ α) atTop (𝓝 0) := by
    simpa using ((standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul ((m : ℝ) * m)
  obtain ⟨k, hk⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨B, hB, hb⟩ := hessian_interpolation_mollifier (standardMollifier m k) hα.le
  refine ⟨B + 1, by linarith, ?_⟩
  intro u hu huc H M hH hM hbound hh x
  exact (hb u hu huc H M hH hM hbound hh x).trans
    (add_le_add (mul_le_mul_of_nonneg_right hk.le hH) (mul_le_mul_of_nonneg_right (by linarith) hM))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1076

noncomputable section WrapFile1483
noncomputable section
open MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundaryMollifier (m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def regularizedTrace {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y, (boundaryMollifier m).normed volume y * h (x - t • y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_regularizedTrace {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y ↦ (boundaryMollifier m).normed volume y * h (x - t • y)) := by
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ h (x - t • y)) :=
    hh.comp (continuous_const.sub (continuous_id.const_smul t))
  have hρ : Continuous ((boundaryMollifier m).normed volume) :=
    (boundaryMollifier m).continuous_normed
  have hs : HasCompactSupport (fun y ↦ (boundaryMollifier m).normed volume y * h (x - t • y)) := by
    exact ((boundaryMollifier m).hasCompactSupport_normed (μ := volume)).mul_right
  exact (hρ.mul hc).integrable_of_hasCompactSupport hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem regularizedTrace_zero {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace h 0 x = h x := by
  simp only [regularizedTrace, zero_smul, sub_zero, integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_regularizedTrace_le {m : ℕ} {α : ℝ}
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    |regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t x| ≤ ‖h‖ := by
  have hb : ∀ᵐ y, ‖(boundaryMollifier m).normed volume y *
      OAI.Analysis.Normed.Function.Holder.HolderMap.value h (x - t • y)‖ ≤ (boundaryMollifier m).normed volume y * ‖h‖ := by
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((boundaryMollifier m).nonneg_normed y)]
    exact mul_le_mul_of_nonneg_left (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le h _)
      ((boundaryMollifier m).nonneg_normed y)
  have hi := ((boundaryMollifier m).integrable_normed (μ := volume)).mul_const ‖h‖
  simpa only [regularizedTrace, Real.norm_eq_abs, integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul] using norm_integral_le_of_norm_le hi hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedTrace_sub {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace h t x - h x =
      ∫ y, (boundaryMollifier m).normed volume y * (h (x - t • y) - h x) := by
  have hc : h x = ∫ y, (boundaryMollifier m).normed volume y * h x := by
    rw [integral_mul_const, (boundaryMollifier m).integral_normed, one_mul]
  change (∫ y, (boundaryMollifier m).normed volume y * h (x - t • y)) - h x = _
  conv_lhs => rw [hc]
  rw [← integral_sub (integrable_regularizedTrace h hh t x)
    (((boundaryMollifier m).integrable_normed (μ := volume)).mul_const (h x))]
  apply integral_congr_ae
  filter_upwards with y
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_regularizedTrace_sub_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    |regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t x - OAI.Analysis.Normed.Function.Holder.HolderMap.value h x| ≤ ‖h‖ * |t| ^ α := by
  rw [regularizedTrace_sub _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous]
  have hb : ∀ᵐ y, ‖(boundaryMollifier m).normed volume y *
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value h (x - t • y) - OAI.Analysis.Normed.Function.Holder.HolderMap.value h x)‖ ≤
      (boundaryMollifier m).normed volume y * (‖h‖ * |t| ^ α) := by
    filter_upwards with y
    by_cases hy : (boundaryMollifier m).normed volume y = 0
    · simp [hy]
    have hymem : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      change y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (boundaryMollifier m).rOut
      rw [← (boundaryMollifier m).support_normed_eq (μ := volume)]
      exact hy
    have hynorm : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hymem).le
    have hd : ‖x - t • y - x‖ ≤ |t| := by
      have he : x - t • y - x = -(t • y) := by abel
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hynorm (abs_nonneg t)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((boundaryMollifier m).nonneg_normed y)]
    apply mul_le_mul_of_nonneg_left _ ((boundaryMollifier m).nonneg_normed y)
    have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le h (x - t • y) x
    rw [dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hd hα) (norm_nonneg h))
  have hi := ((boundaryMollifier m).integrable_normed (μ := volume)).mul_const (‖h‖ * |t| ^ α)
  simpa only [Real.norm_eq_abs, integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul] using norm_integral_le_of_norm_le hi hb

end OAI.Analysis.PDE.Schauder
end
end WrapFile1483

noncomputable section WrapFile1485
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundarySmoothingKernel (m : ℕ)
    (q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  (|q.1.1| ^ m)⁻¹ * (boundaryMollifier m).normed volume (q.1.1⁻¹ • (q.1.2 - q.2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedTrace_kernel {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {t : ℝ} (ht : t ≠ 0) (z : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace h t z = ∫ y, boundarySmoothingKernel m ((t, z), y) * h y := by
  let f := fun y : EuclideanSpace ℝ (Fin m) =>
    (boundaryMollifier m).normed volume (t⁻¹ • y) * h (z - y)
  have hi := Measure.integral_comp_smul volume f t
  have he : (fun y => f (t • y)) =
      (fun y => (boundaryMollifier m).normed volume y * h (z - t • y)) := by
    funext y
    simp only [f, inv_smul_smul₀ ht]
  rw [he] at hi
  change regularizedTrace h t z = _ at hi
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_inv, abs_pow, smul_eq_mul] at hi
  rw [hi]
  have hs := integral_sub_left_eq_self f volume z
  rw [← hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [boundarySmoothingKernel, f, sub_sub_cancel]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_boundarySmoothingKernel (m : ℕ) :
    ContDiffOn ℝ ∞ (boundarySmoothingKernel m) {q | q.1.1 ≠ 0} := by
  intro q hq
  have ht : ContDiffAt ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => p.1.1) q :=
    contDiffAt_fst.fst
  have hz : ContDiffAt ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => p.1.2 - p.2) q :=
    contDiffAt_fst.snd.sub contDiffAt_snd
  have harg := (ht.inv hq).smul hz
  have hρ : ContDiff ℝ ∞ ((boundaryMollifier m).normed volume) :=
    (boundaryMollifier m).contDiff_normed (μ := volume)
  exact (((ht.abs hq).pow m).inv (pow_ne_zero _ (abs_ne_zero.mpr hq))).mul
    (hρ.contDiffAt.comp q harg) |>.contDiffWithinAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundarySmoothingKernel_eq_zero {m : ℕ} {t : ℝ} (ht : t ≠ 0)
    (z y : EuclideanSpace ℝ (Fin m)) (hy : |t| + ‖z‖ < ‖y‖) :
    boundarySmoothingKernel m ((t, z), y) = 0 := by
  suffices hzero : (boundaryMollifier m).normed volume (t⁻¹ • (z - y)) = 0 by
    simp only [boundarySmoothingKernel, hzero, mul_zero]
  by_contra hn
  have hm : t⁻¹ • (z - y) ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    change t⁻¹ • (z - y) ∈ ball (0 : EuclideanSpace ℝ (Fin m)) (boundaryMollifier m).rOut
    rw [← (boundaryMollifier m).support_normed_eq (μ := volume)]
    exact hn
  have hb : ‖z - y‖ < |t| := by
    have hh := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hm) (abs_pos.mpr ht)
    rw [← Real.norm_eq_abs t, ← norm_smul, smul_inv_smul₀ ht, mul_one] at hh
    simpa only [Real.norm_eq_abs] using hh
  have hn := norm_sub_le z (z - y)
  rw [sub_sub_cancel] at hn
  linarith

end OAI.Analysis.PDE.Schauder
end
end WrapFile1485

noncomputable section WrapFile1486
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothingParameterSet (m : ℕ) (R : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | p.1 ≠ 0 ∧ |p.1| + ‖p.2‖ < R}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_smoothingParameterSet (m : ℕ) (R : ℝ) : IsOpen (smoothingParameterSet m R) :=
  (isOpen_ne.preimage continuous_fst).inter
    (isOpen_lt (continuous_fst.abs.add continuous_snd.norm) continuous_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedTrace_eq_ball_kernel {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {R : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : p ∈ smoothingParameterSet m R) :
    regularizedTrace h p.1 p.2 =
      ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin m)) R, boundarySmoothingKernel m (p, y) * h y := by
  rw [regularizedTrace_kernel h hp.1]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hn : R < ‖y‖ := lt_of_not_ge (fun hn => hy (mem_closedBall_zero_iff.mpr hn))
  rw [boundarySmoothingKernel_eq_zero hp.1 p.2 y (hp.2.trans hn), zero_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_regularizedTrace_parameterSet {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h) (R : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2)
      (smoothingParameterSet m R) := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin m)) R
  have hK : IsCompact K := isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  let ν : Measure K := (volume.restrict K).comap Subtype.val
  have hΩ : IsOpen {q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) | q.1.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.fst)
  have hs := contDiffOn_weighted_kernel_integral (μ := ν)
    (isOpen_smoothingParameterSet m R) hΩ (boundarySmoothingKernel m)
    (contDiffOn_boundarySmoothingKernel m) (fun t : K => (t : EuclideanSpace ℝ (Fin m)))
    continuous_subtype_val (fun t : K => h t) (hh.comp continuous_subtype_val)
    (fun p hp _ => hp.1)
  apply hs.congr
  intro p hp
  rw [regularizedTrace_eq_ball_kernel h hp]
  have he := integral_subtype_comap (μ := volume.restrict K) hK.isClosed.measurableSet
    (fun y => boundarySmoothingKernel m (p, y) * h y)
  simpa only [ν, Measure.restrict_restrict hK.isClosed.measurableSet, inter_self,
    smul_eq_mul, mul_comm] using he.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_regularizedTrace {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (p : ℝ × EuclideanSpace ℝ (Fin m)) (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h q.1 q.2) p := by
  let R := |p.1| + ‖p.2‖ + 1
  have hmem : p ∈ smoothingParameterSet m R := ⟨hp, by dsimp [R]; linarith⟩
  exact (contDiffOn_regularizedTrace_parameterSet h hh R p hmem).contDiffAt
    ((isOpen_smoothingParameterSet m R).mem_nhds hmem)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1486

noncomputable section WrapFile1488
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance unitJetFirstGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance unitJetFirstSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance unitJetSecondGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance unitJetSecondSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance unitJetThirdGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_regularizedTrace_unit_three_bound (m : ℕ) :
    ∃ C > 0, ∀ (h : EuclideanSpace ℝ (Fin m) → ℝ), Continuous h →
      ∀ W, 0 ≤ W → (∀ y, ‖y‖ ≤ 3 → |h y| ≤ W) →
      let S := fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2
      ‖fderiv ℝ S (1, 0)‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ S) (1, 0)‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S)) (1, 0)‖ ≤ C * W := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin m)) 3
  have hK : IsCompact K := isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  let ν : Measure K := (volume.restrict K).comap Subtype.val
  have hΩ : IsOpen {q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) | q.1.1 ≠ 0} :=
    isOpen_ne.preimage continuous_fst.fst
  have hx : (1, (0 : EuclideanSpace ℝ (Fin m))) ∈ smoothingParameterSet m 3 := by
    constructor <;> norm_num
  obtain ⟨C, hC, hb⟩ := exists_weighted_kernel_three_bound (μ := ν)
    (isOpen_smoothingParameterSet m 3) hΩ (boundarySmoothingKernel m)
    (contDiffOn_boundarySmoothingKernel m) (fun t : K => (t : EuclideanSpace ℝ (Fin m)))
    continuous_subtype_val (fun p hp _ => hp.1) hx
  refine ⟨C, hC, ?_⟩
  intro h hh W hW hsup
  have hbounds := hb (fun t : K => h t) (hh.comp continuous_subtype_val) W hW
    (fun t => hsup t (mem_closedBall_zero_iff.mp t.property))
  have he : (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2) =ᶠ[𝓝 (1, 0)]
      (fun p => ∫ t : K, h t • boundarySmoothingKernel m (p, t) ∂ν) := by
    filter_upwards [(isOpen_smoothingParameterSet m 3).mem_nhds hx] with p hp
    rw [regularizedTrace_eq_ball_kernel h hp]
    have hi := integral_subtype_comap (μ := volume.restrict K) hK.isClosed.measurableSet
      (fun y => boundarySmoothingKernel m (p, y) * h y)
    simpa only [ν, Measure.restrict_restrict hK.isClosed.measurableSet, inter_self,
      smul_eq_mul, mul_comm] using hi.symm
  dsimp only
  rw [he.fderiv_eq, he.fderiv.fderiv_eq, he.fderiv.fderiv.fderiv_eq]
  exact hbounds

end OAI.Analysis.PDE.Schauder
end
end WrapFile1488

noncomputable section WrapFile1049
noncomputable section
open MeasureTheory Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def poissonNormalization (m : ℕ) : ℝ :=
  (m : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem poissonNormalization_ne_zero {m : ℕ} (hm : 3 ≤ m) : poissonNormalization m ≠ 0 := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hV : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  exact mul_ne_zero (mul_ne_zero (by linarith) hV.ne') (by linarith)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def poissonPotential {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  (poissonNormalization m)⁻¹ • newtonianPotential f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_poissonPotential {m : ℕ} (hm : 1 ≤ m) {k : ℕ∞}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ k f) (hfc : HasCompactSupport f) :
    ContDiff ℝ k (poissonPotential f) := by
  simpa only [poissonPotential, Pi.smul_apply] using!
    (contDiff_newtonianPotential hm f hf hfc).const_smul (poissonNormalization m)⁻¹

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_poissonPotential {m : ℕ} (hm : 3 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) :
    (laplacian (poissonPotential f) : EuclideanSpace ℝ (Fin m) → ℝ) x = f x := by
  rw [poissonPotential, laplacian_smul _
    (contDiff_newtonianPotential (show 1 ≤ m by omega) f hf hfc).contDiffAt,
    laplacian_newtonianPotential (show 2 ≤ m by omega) f hf hfc x]
  change (poissonNormalization m)⁻¹ * (poissonNormalization m * f x) = f x
  rw [← mul_assoc, inv_mul_cancel₀ (poissonNormalization_ne_zero hm), one_mul]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1049
