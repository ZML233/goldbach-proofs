import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part042
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part046
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part048
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part049
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part051
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part052

noncomputable section WrapFile1275
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem local_halfspace_tangential_difference_energy
    (ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : Continuous A) {lam Λ D K : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD0 : 0 ≤ D) (hK0 : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < ℓ x})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hweak : WeakDivergenceEquation ({x | 0 < ℓ x} ∩ U)
      (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) (htangent : ℓ (Pi.single j 1) = 0) {h : ℝ} (hh : h ≠ 0)
    (hDA : ∀ x, ‖differenceQuotient (Pi.single j 1) h A x‖ ≤ D)
    (hsub : tsupport η ⊆ U)
    (hshift : (fun x => x + (-h) • Pi.single j 1) ⁻¹' tsupport η ⊆ U) :
    ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume (Pi.single j 1) h p.2)‖ ^ 2 ≤
      ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
        4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam := by
  have hpall : p ∈ H1Zero univ := by
    apply closure_mono (s := smoothH1Graph {x | 0 < ℓ x}) (t := smoothH1Graph univ) _ hp
    rintro q ⟨u, hu, hs, hsu, hq⟩
    exact ⟨u, hu, hs, subset_univ _, hq⟩
  apply interior_difference_energy_of_admissible A hA hlam hΛ hD0 hK0 hAM hell
    p hpall f hweak η hη hηM hηK j hh hDA (Ωtest := {x | 0 < ℓ x} ∩ tsupport η)
  let q := cutoffH1Pair η (hη.of_le (by simp)) hηM hηK
    (cutoffH1Pair η (hη.of_le (by simp)) hηM hηK
      (differenceH1Pair (Pi.single j 1) h p))
  have hd : differenceH1Pair (Pi.single j 1) h p ∈ H1Zero {x | 0 < ℓ x} :=
    OAI.Analysis.PDE.Weak.H1Zero.tangential_difference ℓ hp _ htangent h
  have hc := OAI.Analysis.PDE.Weak.H1Zero.cutoff hd η hη hηM hηK
    (show tsupport η ∩ {x | 0 < ℓ x} ⊆ {x | 0 < ℓ x} ∩ tsupport η from
      fun _ hx => ⟨hx.2, hx.1⟩)
  have hq : q ∈ H1Zero ({x | 0 < ℓ x} ∩ tsupport η) :=
    OAI.Analysis.PDE.Weak.H1Zero.cutoff hc η hη hηM hηK inter_subset_right
  refine ⟨hq, OAI.Analysis.PDE.Weak.H1Zero.difference hq _ (-h) ?_ ?_⟩
  · exact fun x hx => ⟨hx.1, hsub hx.2⟩
  · intro x hx
    refine ⟨?_, hshift hx.2⟩
    change 0 < ℓ x
    have hpos : 0 < ℓ (x + (-h) • Pi.single j 1) := hx.1
    simpa only [map_add, map_smul, htangent, smul_zero, add_zero] using hpos

end OAI.Analysis.PDE.Weak
end
end WrapFile1275

noncomputable section WrapFile1276
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem local_halfspace_tangential_weak_gradient_derivative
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
    ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      ‖g‖ ≤ Real.sqrt
        (((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
          4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam) + L * ‖p.2‖ ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffL2 η hη.continuous hηM p.2) g := by
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m)
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
  let v : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  have hv : ‖v‖ = 1 := by simp [v, Pi.norm_single]
  obtain ⟨s, hs0, hsn, hshift⟩ :=
    exists_small_backward_shifts hs.isCompact hU hsub v hv.le
  let E := ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
    4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam
  have hE : 0 ≤ E := by dsimp [E]; positivity
  apply exists_weakDerivative_of_differenceQuotient_bound volume
    (cutoffL2 η hη.continuous hηM p.2)
    (integrable_cutoffL2 volume η hη.continuous hs hηM p.2) v hs0 hsn
  intro n
  have hAD : ∀ x, ‖differenceQuotient v (s n) A x‖ ≤ D := by
    intro x
    simpa only [hv, mul_one] using norm_differenceQuotient_le A hA v x (hsn n)
      (fun t _ ↦ hDA _)
  have hηD : ∀ x, |differenceQuotient v (s n) η x| ≤ L := by
    intro x
    simpa only [hv, mul_one, Real.norm_eq_abs] using
      norm_differenceQuotient_le η (hη.of_le (by simp)) v x (hsn n) (fun t _ ↦ hηL _)
  have henergy := local_halfspace_tangential_difference_energy ℓ A hA.continuous hlam hΛ hD hK hAM hell
    p hp f hweak η hη hηM hηK j htangent (hsn n) hAD hsub (hshift n)
  have hn : ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ≤ Real.sqrt E := by
    change ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ^ 2 ≤ E at henergy
    nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E,
      norm_nonneg (cutoffL2 η hη.continuous hηM (differenceQuotientL2 volume v (s n) p.2))]
  exact (norm_differenceQuotientL2_cutoff_le volume η hη.continuous hηM v (s n) hηD p.2).trans
    (add_le_add hn le_rfl)

end OAI.Analysis.PDE.Weak
end
end WrapFile1276

noncomputable section WrapFile1371
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianCongruence_add (Q H K : E →L[ℝ] E) :
    hessianCongruence Q (H + K) = hessianCongruence Q H + hessianCongruence Q K := by
  ext x; simp [hessianCongruence]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianCongruence_inverse (Q J A : E →L[ℝ] E)
    (hJQ : J.comp Q = ContinuousLinearMap.id ℝ E) :
    hessianCongruence Q (hessianCongruence J A) = A := by
  have hadj : Q.adjoint.comp J.adjoint = ContinuousLinearMap.id ℝ E := by
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using
      congrArg (ContinuousLinearMap.adjoint : (E →L[ℝ] E) → _) hJQ
  have ha : Q.adjoint * J.adjoint = 1 := hadj
  have hj : J * Q = 1 := hJQ
  change Q.adjoint * ((J.adjoint * (A * J)) * Q) = A
  calc
    _ = (Q.adjoint * J.adjoint) * A * (J * Q) := by noncomm_ring
    _ = A := by rw [ha, hj, one_mul, mul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianCongruence_variation (J K A : E →L[ℝ] E) :
    ‖hessianCongruence J A - hessianCongruence K A‖ ≤
      ‖J - K‖ * ‖A‖ * ‖J‖ + ‖K‖ * ‖A‖ * ‖J - K‖ := by
  have hid : hessianCongruence J A - hessianCongruence K A =
      (J.adjoint - K.adjoint) * A * J + K.adjoint * A * (J - K) := by
    change J.adjoint * (A * J) - K.adjoint * (A * K) = _
    noncomm_ring
  rw [hid]
  have h1 := (norm_mul_le ((J.adjoint - K.adjoint) * A) J).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le (J.adjoint - K.adjoint) A) (norm_nonneg _))
  have h2 := (norm_mul_le (K.adjoint * A) (J - K)).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le K.adjoint A) (norm_nonneg _))
  have hn : ‖J.adjoint - K.adjoint‖ = ‖J - K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simpa only [hn, ContinuousLinearMap.adjoint.norm_map] using
    (norm_add_le _ _).trans (add_le_add h1 h2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_hessian_change_error_bound {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) (Q : E →L[ℝ] E)
    (hQ : ‖Q‖ ≤ V) (hJQ : (fderiv ℝ G z).comp Q = ContinuousLinearMap.id ℝ E) :
    ‖(fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')) -
      hessianCongruence Q (fderiv ℝ (gradient (fun y => u (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y))) z')‖ ≤
      (3 * V ^ 5 + V ^ 4) * ‖z - z'‖ := by
  let J := fderiv ℝ G z
  let K := fderiv ℝ G z'
  let A := fderiv ℝ (gradient u) (G z)
  let B := fderiv ℝ (gradient u) (G z')
  have hid : (A - B) -
      hessianCongruence Q (fderiv ℝ (gradient (fun y => u (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y))) z') =
      hessianCongruence Q ((hessianCongruence K B - hessianCongruence J B) -
        (chartCurvature u G z - chartCurvature u G z')) := by
    rw [hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt,
      hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt]
    change (A - B) - hessianCongruence Q
      ((hessianCongruence J A + chartCurvature u G z) -
        (hessianCongruence K B + chartCurvature u G z')) = _
    simp only [hessianCongruence_sub, hessianCongruence_add,
      hessianCongruence_inverse Q J A hJQ, hessianCongruence_inverse Q J B hJQ]
    abel
  change ‖(A - B) - _‖ ≤ _
  rw [hid]
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hJK : ‖J - K‖ ≤ V * ‖z - z'‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hDG.differentiable (by norm_num) y)
      (fun y hy => (second_fderiv_norm_le_iterated y).trans (hG2 y hy)) hS hz' hz
  have hvar : ‖hessianCongruence K B - hessianCongruence J B‖ ≤ 2 * V ^ 3 * ‖z - z'‖ := by
    rw [norm_sub_rev]
    apply (hessianCongruence_variation J K B).trans
    have h1 := mul_le_mul (mul_le_mul hJK (hu2 z' hz') (norm_nonneg _) (by positivity))
      (hG1 z hz) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul (hG1 z' hz') (hu2 z' hz') (norm_nonneg _) hV)
      hJK (norm_nonneg _) (by positivity)
    dsimp [J, K, B] at *
    nlinarith
  have hcur := chartCurvature_lipschitz hu hG hS hV hu1 hu2 hG1 hG2 hG3 hz hz'
  have hinner := (norm_sub_le _ _).trans (add_le_add hvar hcur)
  apply (hessianCongruence_norm Q _).trans
  have hq2 : ‖Q‖ ^ 2 ≤ V ^ 2 := by nlinarith [norm_nonneg Q]
  have hh := mul_le_mul hq2 hinner (norm_nonneg _) (sq_nonneg V)
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1371

noncomputable section WrapFile1381
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_hessian_holder_from_mixed {n : ℕ} [Nonempty (Fin n)]
    {u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 3 G)
    {v z z' : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {V lam α M K D : ℝ}
    (hv : ‖v‖ = 1) (hV : 0 < V) (hlam : 0 < lam) (hα : α ≤ 1)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hz : ‖z‖ ≤ 1 / 8) (hz' : ‖z'‖ ≤ 1 / 8)
    (hvz : inner ℝ v z = 0) (hvz' : inner ℝ v z' = 0)
    (hu1 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ u (G y)‖ ≤ V)
    (hu2 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G y)‖ ≤ V)
    (hG1 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ G y‖ ≤ V)
    (hG2 : ∀ y ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 G y‖ ≤ V)
    (hG3 : ∀ y ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 3 G y‖ ≤ V)
    (Q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hQ : ‖Q‖ ≤ V)
    (hJQ : (fderiv ℝ G z).comp Q = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hQJ : Q.comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u (G y) = B (G y))
    (hm : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      |fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z v e -
        fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z' v e| ≤ M * ‖z - z'‖ ^ α)
    (hBack : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * ‖z - z'‖)
    (hpos : (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))).PosDef)
    (hpos' : (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z'))).PosDef)
    (hlo : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) w))
    (hlo' : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z')) w))
    (hA : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V)
    (hA' : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z'))‖ ≤ V)
    (hlog : |Real.log (OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) -
      Real.log (OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z')))| ≤ D * ‖z - z'‖) :
    let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (4 * M + K)
    ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      (V ^ 2 * ((D + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * V * R) / (lam / V ^ 2)) + R) *
        ‖z - z'‖ ^ α := by
  have hzc : z ∈ closedHalfBall v := ⟨by linarith, hvz.ge⟩
  have hz'c : z' ∈ closedHalfBall v := ⟨by linarith, hvz'.ge⟩
  have hdist : ‖z - z'‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith)
  have hpow := Real.self_le_rpow_of_le_one (norm_nonneg (z - z')) hdist hα
  let s := ‖z - z'‖ ^ α
  have hs : 0 ≤ s := Real.rpow_nonneg (norm_nonneg _) _
  have hdist_s : ‖z - z'‖ ≤ s := hpow
  have hbackground : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * s :=
    hBack.trans (mul_le_mul_of_nonneg_left hdist_s hK)
  obtain ⟨t, ht⟩ := flat_hessian_remainder_with_background
    (u := fun y => u (G y)) (B := fun y => B (G y))
    (hu.comp (hG.of_le (by norm_num))) (hB.comp (hG.of_le (by norm_num))) hv
    (by linarith) (by linarith) hvz hvz' hzero (mul_nonneg hM hs) hm hbackground
  have ht' : ‖(fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z') - t • rankOne ℝ v v‖ ≤ (4 * M + K) * s := by
    convert ht using 1 ; dsimp [s] ; ring
  have herr := chart_hessian_change_error_bound hu hG (convex_closedHalfBall v) hV.le
    hu1 hu2 hG1 hG2 hG3 hzc hz'c Q hQ hJQ
  have herr' := herr.trans (mul_le_mul_of_nonneg_left hdist_s (by positivity : 0 ≤ 3 * V ^ 5 + V ^ 4))
  have hlog' := hlog.trans (mul_le_mul_of_nonneg_left hdist_s hD)
  have hb := log_hessian_chart_recovery hu hu (G z') (G z) v Q (fderiv ℝ G z)
    (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => u (G y))) z')
    hlam hV.le hV hv hQJ hQ (hG1 z hzc) hpos' hpos hlo' hlo hA' hA herr' ht' hlog'
  dsimp only
  convert hb using 1 ; dsimp [s] ; ring

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1381

noncomputable section WrapFile1382
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem flat_boundary_mem_closure_halfBall {v z : E} (hv : ‖v‖ = 1)
    (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0) : z ∈ closure (openHalfBall v) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t := min ((1 - ‖z‖) / 2) (ε / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have ht1 : t ≤ (1 - ‖z‖) / 2 := min_le_left _ _
  have ht2 : t ≤ ε / 2 := min_le_right _ _
  refine ⟨z + t • v, ⟨?_, ?_⟩, ?_⟩
  · have hn : ‖t • v‖ = t := by simp [norm_smul, abs_of_pos ht, hv]
    exact (norm_add_le _ _).trans_lt (by rw [hn]; linarith)
  · simp only [inner_add_right, real_inner_smul_right, hvz, real_inner_self_eq_norm_sq, hv]
    nlinarith
  · have hn : dist (z + t • v) z = t := by
      simp [dist_eq_norm, norm_smul, abs_of_pos ht, hv]
    simpa only [dist_comm z] using (hn.trans_lt (by linarith : t < ε))

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_density_chart_lipschitz {f : E → ℝ} {G : E → E} {S : Set E} {V W : ℝ}
    (hS : Convex ℝ S) (hf : ∀ z ∈ S, DifferentiableAt ℝ f (G z))
    (hG : ∀ z ∈ S, DifferentiableAt ℝ G z)
    (hne : ∀ z ∈ S, f (G z) ≠ 0)
    (hV : 0 ≤ V) (_ : 0 ≤ W)
    (hdf : ∀ z ∈ S, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V)
    (hdG : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ W)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    |Real.log (f (G z)) - Real.log (f (G z'))| ≤ V * W * ‖z - z'‖ := by
  have hd (y) (hy : y ∈ S) := ((hf y hy).hasFDerivAt.log (hne y hy)).comp y (hG y hy).hasFDerivAt
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (fun y hy => (hd y hy).differentiableAt) _ hS hz' hz
  intro y hy
  rw [(hd y hy).fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  have hm := mul_le_mul (hdf y hy) (hdG y hy) (norm_nonneg _) hV
  simpa only [div_eq_mul_inv, mul_comm (|f (G y)|⁻¹)] using hm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_equation_chart_boundary {n : ℕ}
    {u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hG : Continuous G)
    {v z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0)
    (heq : ∀ y ∈ openHalfBall v, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G y)) = f (G y)) :
    OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) = f (G z) :=
  (Set.EqOn.closure heq ((OAI.Analysis.PDE.Dirichlet.continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots hu).comp hG) (hf.comp hG))
    (flat_boundary_mem_closure_halfBall hv hz hvz)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1382

noncomputable section WrapFile1383
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_boundary_chart_holder {n : ℕ} [Nonempty (Fin n)]
    {lam L mu V : ℝ} (hlam : 0 < lam) (hL : 0 < L) (hmu : 0 < mu) (hV : 0 < V)
    (P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hB : ContDiff ℝ 3 B) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ‖v‖ = 1 →
      (∀ z ∈ closedHalfBall v, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ P (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ G z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V) →
      ∀ (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ), ContDiff ℝ 3 u → Continuous f →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))).PosDef) →
      (∀ z ∈ closedHalfBall v, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, mu * ‖w‖ ^ 2 ≤ inner ℝ w
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ closedHalfBall v, f (G z) ≠ 0) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hmixed⟩ := log_equation_chart_mixed_holder (n := n) hlam hL
  obtain ⟨M, hM, hmixed⟩ := hmixed P G B hP hG hB V hV.le
  obtain ⟨K, hK, hback⟩ := exists_compact_hessian_lipschitz
    (B := fun y => B (G y)) (hB.comp hG) (isCompact_closedBall (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) 1)
    (convex_closedBall _ _)
  let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (4 * M + K)
  let C := V ^ 2 * ((V ^ 2 + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * V * R) / (mu / V ^ 2)) + R
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨α, C, hα, hα1, hC, ?_⟩
  intro v hv hinv hP1 hG1 hG2 hG3 u f hu hf hDu hD2u hpos hA hAA hraw hlo hhi hdf hfne hf1 heq hzero
  have hopen (y) (hy : y ∈ openHalfBall v) : y ∈ closedHalfBall v := ⟨hy.1.le, hy.2.le⟩
  have hm := hmixed v hv hinv u f hu hDu hD2u hA hAA hlo hhi
    (fun y hy => hdf y (hopen y hy)) (fun y hy => hf1 y (hopen y hy)) heq hzero
  intro z z' hz hz' hvz hvz'
  have hzc : z ∈ closedHalfBall v := ⟨by linarith, hvz.ge⟩
  have hz'c : z' ∈ closedHalfBall v := ⟨by linarith, hvz'.ge⟩
  have hJ := chart_jacobians_inverse (hP.differentiable (by norm_num) (G z))
    (hG.differentiable (by norm_num) z) (hinv z hzc)
  have hlog := log_density_chart_lipschitz (convex_closedHalfBall v) hdf
    (fun y _ => hG.differentiable (by norm_num) y) hfne hV.le hV.le hf1 hG1 hzc hz'c
  have heqpoint (y) (hy : ‖y‖ < 1) (hvy : inner ℝ v y = 0) :
      OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G y)) = f (G y) :=
    moore_equation_chart_boundary (hu.of_le (by norm_num)) hf hG.continuous hv hy hvy
      (fun a ha => (heq a ha).eq_of_nhds)
  have hlog' : |Real.log (OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) -
      Real.log (OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z')))| ≤ V ^ 2 * ‖z - z'‖ := by
    rw [heqpoint z (by linarith) hvz, heqpoint z' (by linarith) hvz']
    simpa only [pow_two] using hlog
  exact chart_hessian_holder_from_mixed (hu.of_le (by norm_num)) (hB.of_le (by norm_num)) hG
    hv hV hmu hα1.le hM.le hK.le (sq_nonneg V) hz hz' hvz hvz' hDu hD2u hG1 hG2 hG3
    (fderiv ℝ P (G z)) (hP1 z hzc) hJ.2 hJ.1
    (fun y hy hyv => hzero y (by linarith) hyv)
    (fun e he hve => hm e he hve z z' hz hz' hvz hvz')
    (hback z (by simpa using hzc.1) z' (by simpa using hz'c.1))
    (hpos z hzc) (hpos z' hz'c) (hraw z hzc) (hraw z' hz'c) (hA z hzc) (hA z' hz'c) hlog'

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1383

noncomputable section WrapFile1384
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pullbackEllipticOperator_norm_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T A : E →L[ℝ] E) :
    ‖pullbackEllipticOperator T A‖ ≤ ‖T‖ ^ 2 * ‖A‖ := by
  simpa only [hessianCongruence, pullbackEllipticOperator, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint.norm_map] using hessianCongruence_norm T.adjoint A

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_boundary_fixed_chart_holder {n : ℕ} [Nonempty (Fin n)]
    {lam V C0 : ℝ} (hlam : 0 < lam) (hV : 0 < V) (hC0 : 0 < C0)
    (P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hB : ContDiff ℝ 3 B)
    (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (hv : ‖v‖ = 1)
    (hinv : ∀ z ∈ closedHalfBall v, (fun y => P (G y)) =ᶠ[𝓝 z] id)
    (hP1 : ∀ z ∈ closedHalfBall v, ‖fderiv ℝ P (G z)‖ ≤ C0)
    (hG1 : ∀ z ∈ closedHalfBall v, ‖fderiv ℝ G z‖ ≤ C0)
    (hG2 : ∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 G z‖ ≤ C0)
    (hG3 : ∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 3 G z‖ ≤ C0) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ), ContDiff ℝ 3 u → Continuous f →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))).PosDef) →
      (∀ z ∈ closedHalfBall v, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) w)) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ closedHalfBall v, f (G z) ≠ 0) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤ C * ‖z - z'‖ ^ α := by
  let W := V + C0 + C0 ^ 2 * V + 1
  have hW : 0 < W := by dsimp [W]; positivity
  have hCV : 0 ≤ C0 ^ 2 * V := mul_nonneg (sq_nonneg C0) hV.le
  have hVW : V ≤ W := by dsimp [W]; linarith
  have hCW : C0 ≤ W := by dsimp [W]; linarith
  have hC2W : C0 ^ 2 * V ≤ W := by dsimp [W]; linarith
  obtain ⟨α, C, hα, hα1, hC, hholder⟩ := log_equation_boundary_chart_holder
    (div_pos hlam (sq_pos_of_pos hC0)) (mul_pos hV (sq_pos_of_pos hC0)) hlam hW P G B hP hG hB
  refine ⟨α, C, hα, hα1, hC, ?_⟩
  intro u f hu hf hDu hD2u hpos hA hlo hdf hfne hf1 heq hzero
  have hupper (z) (hz : z ∈ closedHalfBall v) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) :
      inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) w) ≤ V * ‖w‖ ^ 2 := by
    apply (real_inner_le_norm _ _).trans
    have hh := (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))).le_opNorm w
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hA z hz) (norm_nonneg w))
    nlinarith [mul_le_mul_of_nonneg_left hh' (norm_nonneg w)]
  have hb (z) (hz : z ∈ closedHalfBall v) := pullbackEllipticOperator_bounds_of_inverse
    (fderiv ℝ P (G z)) (fderiv ℝ G z) (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))
    hC0 hlam.le hV.le
    (chart_jacobians_inverse (hP.differentiable (by norm_num) (G z))
      (hG.differentiable (by norm_num) z) (hinv z hz)).1
    (hP1 z hz) (hG1 z hz) (hlo z hz) (hupper z hz)
  have hnorm (z) (hz : z ∈ closedHalfBall v) :
      ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))‖ ≤ W := by
    apply (pullbackEllipticOperator_norm_bound _ _).trans
    apply le_trans _ hC2W
    exact mul_le_mul (by nlinarith [norm_nonneg (fderiv ℝ P (G z)), hP1 z hz])
      (hA z hz) (norm_nonneg _) (sq_nonneg C0)
  exact hholder v hv hinv (fun z hz => (hP1 z hz).trans hCW)
    (fun z hz => (hG1 z hz).trans hCW) (fun z hz => (hG2 z hz).trans hCW)
    (fun z hz => (hG3 z hz).trans hCW) u f hu hf
    (fun z hz => (hDu z hz).trans hVW) (fun z hz => (hD2u z hz).trans hVW) hpos
    (fun z hz => (hA z hz).trans hVW) hnorm hlo
    (fun z hz w => (hb z hz w).1) (fun z hz w => (hb z hz w).2)
    hdf hfne (fun z hz => (hf1 z hz).trans hVW) heq hzero

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1384

noncomputable section WrapFile1559
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_hessian_oscillation_bound {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z'‖ ≤
      V ^ 2 * ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ +
        (3 * V ^ 3 + V ^ 2) * ‖z - z'‖ := by
  let J := fderiv ℝ G z
  let K := fderiv ℝ G z'
  let A := fderiv ℝ (gradient u) (G z)
  let B := fderiv ℝ (gradient u) (G z')
  have hid : fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z' =
      hessianCongruence J (A - B) +
        (hessianCongruence J B - hessianCongruence K B) +
        (chartCurvature u G z - chartCurvature u G z') := by
    rw [hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt,
      hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt]
    change (hessianCongruence J A + chartCurvature u G z) -
      (hessianCongruence K B + chartCurvature u G z') = _
    rw [hessianCongruence_sub]
    abel
  rw [hid]
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hJK : ‖J - K‖ ≤ V * ‖z - z'‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hDG.differentiable (by norm_num) y)
      (fun y hy => (second_fderiv_norm_le_iterated y).trans (hG2 y hy)) hS hz' hz
  have hvar : ‖hessianCongruence J B - hessianCongruence K B‖ ≤ 2 * V ^ 3 * ‖z - z'‖ := by
    apply (hessianCongruence_variation J K B).trans
    have h1 := mul_le_mul (mul_le_mul hJK (hu2 z' hz') (norm_nonneg _) (by positivity))
      (hG1 z hz) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul (hG1 z' hz') (hu2 z' hz') (norm_nonneg _) hV)
      hJK (norm_nonneg _) (by positivity)
    dsimp [J, K, B] at *
    nlinarith
  have hcur := chartCurvature_lipschitz hu hG hS hV hu1 hu2 hG1 hG2 hG3 hz hz'
  have hmain : ‖hessianCongruence J (A - B)‖ ≤ V ^ 2 * ‖A - B‖ := by
    apply (hessianCongruence_norm J (A - B)).trans
    exact mul_le_mul_of_nonneg_right (by nlinarith [hG1 z hz, norm_nonneg J]) (norm_nonneg _)
  have hn := (norm_add_le (hessianCongruence J (A - B) +
    (hessianCongruence J B - hessianCongruence K B)) (chartCurvature u G z - chartCurvature u G z')).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  dsimp [A, B] at *
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_hessian_scaled_oscillation {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S)
    {h β C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (_ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hd : ‖z - z'‖ ≤ h)
    (hphys : ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      C * (‖z - z'‖ / h) ^ β) :
    ‖fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z'‖ ≤
      (V ^ 2 * C + 3 * V ^ 3 + V ^ 2) * (‖z - z'‖ / h) ^ β := by
  have hratio : 0 ≤ ‖z - z'‖ / h := div_nonneg (norm_nonneg _) hh.le
  have hratio1 : ‖z - z'‖ / h ≤ 1 := (div_le_one hh).2 hd
  have hdp : ‖z - z'‖ ≤ (‖z - z'‖ / h) ^ β := by
    calc
      ‖z - z'‖ ≤ ‖z - z'‖ / h := le_div_self (norm_nonneg _) hh hh1
      _ ≤ (‖z - z'‖ / h) ^ β := Real.self_le_rpow_of_le_one hratio hratio1 hβ1
  have hb := chart_hessian_oscillation_bound hu hG hS hV hu1 hu2 hG1 hG2 hG3 hz hz'
  have h1 := mul_le_mul_of_nonneg_left hphys (sq_nonneg V)
  have h2 := mul_le_mul_of_nonneg_left hdp (show 0 ≤ 3 * V ^ 3 + V ^ 2 by positivity)
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1559

noncomputable section WrapFile1385
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pullbackEllipticOperator_variation (J K A B : E →L[ℝ] E) :
    ‖pullbackEllipticOperator J A - pullbackEllipticOperator K B‖ ≤
      ‖J‖^2 * ‖A-B‖ + ‖J-K‖ * ‖B‖ * ‖J‖ + ‖K‖ * ‖B‖ * ‖J-K‖ := by
  have hid : pullbackEllipticOperator J A - pullbackEllipticOperator K B =
      hessianCongruence J.adjoint (A-B) +
        (hessianCongruence J.adjoint B - hessianCongruence K.adjoint B) := by
    rw [hessianCongruence_sub]
    simp only [hessianCongruence, pullbackEllipticOperator, ContinuousLinearMap.adjoint_adjoint]
    abel
  rw [hid]
  have h1 := hessianCongruence_norm J.adjoint (A-B)
  have h2 := hessianCongruence_variation J.adjoint K.adjoint B
  have hJK : ‖J.adjoint-K.adjoint‖ = ‖J-K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simp only [ContinuousLinearMap.adjoint.norm_map, hJK] at h1 h2
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pullback_coefficient_holder_on_unit_diameter
    (A : E → E →L[ℝ] E) (G : E → E) (J : E → E →L[ℝ] E)
    {S : Set E} {L N α : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hAn : ∀ x ∈ S, ‖A (G x)‖ ≤ N)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α)
    (hJn : ∀ x ∈ S, ‖J x‖ ≤ L)
    (hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L * ‖x-y‖)
    (hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L * ‖x-y‖) :
    (∀ x ∈ S, ‖pullbackEllipticOperator (J x) (A (G x))‖ ≤ L^2*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖pullbackEllipticOperator (J x) (A (G x)) -
        pullbackEllipticOperator (J y) (A (G y))‖ ≤
          (L^2 * L^α + 2*L^2) * N * ‖x-y‖^α) := by
  constructor
  · intro x hx
    apply (pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x), hJn x hx]) (hAn x hx)
      (norm_nonneg _) (sq_nonneg L)
  · intro x hx y hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hJxy : ‖J x-J y‖ ≤ L * ‖x-y‖^α :=
      (hJh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    have hAxy : ‖A (G x)-A (G y)‖ ≤ N * L^α * ‖x-y‖^α := by
      calc
        _ ≤ N * ‖G x-G y‖^α := hAh x hx y hy
        _ ≤ N * (L * ‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hGh x hx y hy) hα) hN
        _ = N * L^α * ‖x-y‖^α := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2 * ‖A (G x)-A (G y)‖ + ‖J x-J y‖ * ‖A (G y)‖ * ‖J x‖ +
          ‖J y‖ * ‖A (G y)‖ * ‖J x-J y‖ := pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2 * (N * L^α * ‖x-y‖^α) + (L * ‖x-y‖^α) * N * L +
          L * N * (L * ‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x hx | exact hJn y hy | exact hAn y hy
      _ = (L^2 * L^α + 2*L^2) * N * ‖x-y‖^α := by ring

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1385

noncomputable section WrapFile1560
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_remainder_scaled_oscillation {u B : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 3 G)
    (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S)
    {h β C K : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hK : 0 ≤ K) (hd : ‖z - z'‖ ≤ h)
    (hphys : ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      C * (‖z - z'‖ / h) ^ β)
    (hback : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * ‖z - z'‖) :
    ‖fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z'‖ ≤
      (V ^ 2 * C + 3 * V ^ 3 + V ^ 2 + K) * (‖z - z'‖ / h) ^ β := by
  have hpu : ContDiff ℝ 2 (fun y => u (G y)) := hu.comp (hG.of_le (by norm_num))
  have hpB : ContDiff ℝ 2 (fun y => B (G y)) := hB.comp (hG.of_le (by norm_num))
  have hbase := chart_hessian_scaled_oscillation hu hG hS hV hu1 hu2 hG1 hG2 hG3
    hz hz' hh hh1 hβ hβ1 hd hphys
  have hdp : ‖z - z'‖ ≤ (‖z - z'‖ / h) ^ β := by
    exact (le_div_self (norm_nonneg _) hh hh1).trans
      (Real.self_le_rpow_of_le_one (by positivity) ((div_le_one hh).2 hd) hβ1)
  have hback' := hback.trans (mul_le_mul_of_nonneg_left hdp hK)
  rw [hessianOperator_sub hpu hpB, hessianOperator_sub hpu hpB]
  have hid :
      (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => B (G y))) z) -
      (fderiv ℝ (gradient (fun y => u (G y))) z' - fderiv ℝ (gradient (fun y => B (G y))) z') =
      (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => u (G y))) z') -
      (fderiv ℝ (gradient (fun y => B (G y))) z - fderiv ℝ (gradient (fun y => B (G y))) z') := by abel
  rw [hid]
  exact (norm_sub_le _ _).trans ((add_le_add hbase hback').trans_eq (by ring))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1560

noncomputable section WrapFile1561
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_chart_interior_oscillation {n : ℕ}
    {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ}
    {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G)
    {ν : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ σ β D : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      ∀ x, ‖x‖ ≤ 1 / 4 → 0 < inner ℝ ν x →
      ∀ y ∈ closedBall x (σ * inner ℝ ν x / 2),
        ‖fderiv ℝ (fderiv ℝ (fun z => ψ (G z) - B (G z))) y -
          fderiv ℝ (fderiv ℝ (fun z => ψ (G z) - B (G z))) x‖ ≤
            D * (‖y - x‖ / inner ℝ ν x) ^ β := by
  have hS : IsCompact (closedHalfBall ν) := by
    have he : closedHalfBall ν = closedBall 0 1 ∩ {x | 0 ≤ inner ℝ ν x} := by
      ext x; simp [closedHalfBall, mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le (continuous_const : Continuous fun _ => (_ : ℝ)) (continuous_const.inner continuous_id))
  obtain ⟨κ, β, C, hκ, hκ1, hβ, hβ1, hC, hdepth⟩ :=
    log_equation_hessian_at_depth hr (hS.image hG.continuous) hU
      (by rintro _ ⟨x, hx, rfl⟩; exact hGU x hx) hc hlam hL hL₁ hL₂ hV.le
  obtain ⟨K, hK, hback⟩ := exists_compact_hessian_lipschitz
    (B := fun z => B (G z)) (hB.comp hG) hS (convex_closedHalfBall ν)
  let σ := min 1 (κ / (V + 1))
  have hσ : 0 < σ := lt_min zero_lt_one (div_pos hκ (by linarith))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hVσ : V * σ ≤ κ := by
    have ht := (le_div_iff₀ (show 0 < V + 1 by linarith)).mp (min_le_right 1 (κ / (V + 1)))
    change σ * (V + 1) ≤ κ at ht
    nlinarith
  let C' := C * (V / κ) ^ β
  let D := V ^ 2 * C' + 3 * V ^ 3 + V ^ 2 + K
  have hC' : 0 < C' := mul_pos hC (Real.rpow_pos_of_pos (div_pos hV hκ) _)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨σ, β, D, hσ, hσ1, hβ, hβ1, hD, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 x hx hxν y hy
  let h := inner ℝ ν x
  have hh : 0 < h := hxν
  have hhx : h ≤ ‖x‖ := by
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ν x).trans_eq (by rw [hν, one_mul]))
  have hh1 : h ≤ 1 := by linarith
  have hxc : x ∈ closedHalfBall ν := ⟨by linarith, hxν.le⟩
  have hdist : ‖y - x‖ ≤ σ * h / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hdist_half : ‖y - x‖ ≤ h / 2 := hdist.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hh.le hσ1) (by norm_num))
  have hyc : y ∈ closedHalfBall ν := by
    constructor
    · have hn := norm_add_le (y - x) x
      rw [sub_add_cancel] at hn
      linarith
    · have hi := abs_real_inner_le_norm ν (y - x)
      rw [hν, one_mul, inner_sub_right] at hi
      have hl := (abs_le.mp hi).1
      change -‖y - x‖ ≤ inner ℝ ν y - h at hl
      linarith
  have hGdiff : ‖G y - G x‖ ≤ V * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ closedHalfBall ν) => hG.differentiable (by norm_num) z)
      hG1 (convex_closedHalfBall ν) hxc hyc
  have hGball : G y ∈ closedBall (G x) (κ * h) := by
    rw [mem_closedBall, r_dist_eq_norm]
    have ht := mul_le_mul_of_nonneg_left hdist hV.le
    have ht' := mul_le_mul_of_nonneg_right hVσ hh.le
    nlinarith
  have hb := (hdepth ψ F hψ hpos heq hell hnorm hlog hlog₂ (G x)
    ⟨x, hxc, rfl⟩ h hh hh1 (hrG x hxc) (G y) hGball).2
  have hfrac : dist (G y) (G x) / (κ * h) ≤ (V / κ) * (‖y - x‖ / h) := by
    rw [r_dist_eq_norm]
    calc
      ‖G y - G x‖ / (κ * h) ≤ (V * ‖y - x‖) / (κ * h) :=
        div_le_div_of_nonneg_right hGdiff (mul_pos hκ hh).le
      _ = (V / κ) * (‖y - x‖ / h) := by field_simp
  have hpow := Real.rpow_le_rpow (show 0 ≤ dist (G y) (G x) / (κ * h) by positivity) hfrac hβ.le
  rw [Real.mul_rpow (div_pos hV hκ).le (div_nonneg (norm_nonneg _) hh.le)] at hpow
  have hphys : ‖fderiv ℝ (gradient ψ) (G y) - fderiv ℝ (gradient ψ) (G x)‖ ≤
      C' * (‖y - x‖ / h) ^ β := by
    rw [norm_fderiv_gradient_sub (hψ.of_le (by norm_num))]
    exact hb.trans ((mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by dsimp [C']; ring))
  have hrem : ContDiff ℝ 2 (fun z => ψ (G z) - B (G z)) :=
    ((hψ.of_le (by norm_num)).comp (hG.of_le (by norm_num))).sub
      ((hB.of_le (by norm_num)).comp (hG.of_le (by norm_num)))
  rw [← norm_fderiv_gradient_sub hrem]
  exact chart_remainder_scaled_oscillation (hψ.of_le (by norm_num)) (hB.of_le (by norm_num))
    hG (convex_closedHalfBall ν) hV.le hψ1 hψ2 hG1 hG2 hG3 hyc hxc
    hh hh1 hβ.le hβ1.le hK.le (by linarith) hphys (hback y hyc x hxc)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1561

noncomputable section WrapFile1405
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_coefficient_holder_constant
    (G P : E → E) (hG : ContDiff ℝ 2 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (N : ℝ), 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      (∀ x ∈ S, ‖pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))‖ ≤ C*N) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x)) -
          pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y))‖ ≤ C*N*‖x-y‖^α) := by
  let J := fun x => fderiv ℝ P (G x)
  have hJ : ContDiff ℝ 1 J := (hP.fderiv_right (by norm_num)).comp (hG.of_le (by norm_num))
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hJ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  let L := max 1 (max M₀ (max M₁ M₂))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₀ : M₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : M₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := fun x hx => (hM₀ x hx).trans h₀
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hJ.differentiable one_ne_zero z) (fun z hz => (hM₁ z hz).trans h₁) hSc hy hx
  have hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable (by norm_num) z) (fun z hz => (hM₂ z hz).trans h₂) hSc hy hx
  let C := L^2 + (L^2 * L^α + 2*L^2) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hnorm : L^2 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (sq_nonneg L) (Real.rpow_nonneg hL.le α), sq_nonneg L]
  have hhold : L^2 * L^α + 2*L^2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg L]
  refine ⟨C, hC, ?_⟩
  intro A N hN hAn hAh
  obtain ⟨hn, hh⟩ := pullback_coefficient_holder_on_unit_diameter A G J hL.le hN hα hα1
    hdiam hAn hAh hJn hJh hGh
  constructor
  · intro x hx
    exact (hn x hx).trans (mul_le_mul_of_nonneg_right hnorm hN)
  · intro x hx y hy
    exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhold hN) (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1405

noncomputable section WrapFile1567
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_chart_physical_interior_oscillation {n : ℕ}
    {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ}
    {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (_ : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G)
    {ν : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (_ : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (_ : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ σ β D : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      ∀ x, ‖x‖ ≤ 1 / 4 → 0 < inner ℝ ν x →
      ∀ y ∈ closedBall x (σ * inner ℝ ν x / 2),
        ‖fderiv ℝ (gradient ψ) (G y) -
          fderiv ℝ (gradient ψ) (G x)‖ ≤
            D * (‖y - x‖ / inner ℝ ν x) ^ β := by
  have hS : IsCompact (closedHalfBall ν) := by
    have he : closedHalfBall ν = closedBall 0 1 ∩ {x | 0 ≤ inner ℝ ν x} := by
      ext x; simp [closedHalfBall, mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le (continuous_const : Continuous fun _ => (_ : ℝ)) (continuous_const.inner continuous_id))
  obtain ⟨κ, β, C, hκ, hκ1, hβ, hβ1, hC, hdepth⟩ :=
    log_equation_hessian_at_depth hr (hS.image hG.continuous) hU
      (by rintro _ ⟨x, hx, rfl⟩; exact hGU x hx) hc hlam hL hL₁ hL₂ hV.le
  let σ := min 1 (κ / (V + 1))
  have hσ : 0 < σ := lt_min zero_lt_one (div_pos hκ (by linarith))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hVσ : V * σ ≤ κ := by
    have ht := (le_div_iff₀ (show 0 < V + 1 by linarith)).mp (min_le_right 1 (κ / (V + 1)))
    change σ * (V + 1) ≤ κ at ht
    nlinarith
  let C' := C * (V / κ) ^ β
  let D := C'
  have hC' : 0 < C' := mul_pos hC (Real.rpow_pos_of_pos (div_pos hV hκ) _)
  have hD : 0 < D := hC'
  refine ⟨σ, β, D, hσ, hσ1, hβ, hβ1, hD, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 x hx hxν y hy
  let h := inner ℝ ν x
  have hh : 0 < h := hxν
  have hhx : h ≤ ‖x‖ := by
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ν x).trans_eq (by rw [hν, one_mul]))
  have hh1 : h ≤ 1 := by linarith
  have hxc : x ∈ closedHalfBall ν := ⟨by linarith, hxν.le⟩
  have hdist : ‖y - x‖ ≤ σ * h / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hdist_half : ‖y - x‖ ≤ h / 2 := hdist.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hh.le hσ1) (by norm_num))
  have hyc : y ∈ closedHalfBall ν := by
    constructor
    · have hn := norm_add_le (y - x) x
      rw [sub_add_cancel] at hn
      linarith
    · have hi := abs_real_inner_le_norm ν (y - x)
      rw [hν, one_mul, inner_sub_right] at hi
      have hl := (abs_le.mp hi).1
      change -‖y - x‖ ≤ inner ℝ ν y - h at hl
      linarith
  have hGdiff : ‖G y - G x‖ ≤ V * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ closedHalfBall ν) => hG.differentiable (by norm_num) z)
      hG1 (convex_closedHalfBall ν) hxc hyc
  have hGball : G y ∈ closedBall (G x) (κ * h) := by
    rw [mem_closedBall, r_dist_eq_norm]
    have ht := mul_le_mul_of_nonneg_left hdist hV.le
    have ht' := mul_le_mul_of_nonneg_right hVσ hh.le
    nlinarith
  have hb := (hdepth ψ F hψ hpos heq hell hnorm hlog hlog₂ (G x)
    ⟨x, hxc, rfl⟩ h hh hh1 (hrG x hxc) (G y) hGball).2
  have hfrac : dist (G y) (G x) / (κ * h) ≤ (V / κ) * (‖y - x‖ / h) := by
    rw [r_dist_eq_norm]
    calc
      ‖G y - G x‖ / (κ * h) ≤ (V * ‖y - x‖) / (κ * h) :=
        div_le_div_of_nonneg_right hGdiff (mul_pos hκ hh).le
      _ = (V / κ) * (‖y - x‖ / h) := by field_simp
  have hpow := Real.rpow_le_rpow (show 0 ≤ dist (G y) (G x) / (κ * h) by positivity) hfrac hβ.le
  rw [Real.mul_rpow (div_pos hV hκ).le (div_nonneg (norm_nonneg _) hh.le)] at hpow
  have hphys : ‖fderiv ℝ (gradient ψ) (G y) - fderiv ℝ (gradient ψ) (G x)‖ ≤
      C' * (‖y - x‖ / h) ^ β := by
    rw [norm_fderiv_gradient_sub (hψ.of_le (by norm_num))]
    exact hb.trans ((mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by dsimp [C']; ring))
  exact hphys

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1567

noncomputable section WrapFile1406
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance driftHolderSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance driftHolderSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_inverseChartDrift_holder_constant
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (N : ℝ), 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      (∀ x ∈ S, ‖inverseChartDrift A G P x‖ ≤ C*N) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖inverseChartDrift A G P x - inverseChartDrift A G P y‖ ≤ C*N*‖x-y‖^α) := by
  obtain ⟨C₀, hC₀, hcoefficient⟩ := exists_chart_coefficient_holder_constant G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  let J := fun x => fderiv ℝ P (G x)
  let H := fderiv ℝ (fderiv ℝ G)
  have hJ : ContDiff ℝ 1 J := (hP.fderiv_right (by norm_num)).comp (hG.of_le (by norm_num))
  have hH : ContDiff ℝ 1 H := (hG.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hJ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂raw⟩ := hS.exists_bound_of_continuousOn hH.continuous.norm.continuousOn
  have hM₂ : ∀ x ∈ S, ‖H x‖ ≤ M₂ := by
    intro x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM₂raw x hx
  obtain ⟨M₃, hM₃⟩ := hS.exists_bound_of_continuousOn
    (hH.continuous_fderiv (by norm_num)).continuousOn
  let L := max 1 (max M₀ (max M₁ (max M₂ M₃)))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₀ : M₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : M₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have h₃ : M₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := fun x hx => (hM₀ x hx).trans h₀
  have hHn : ∀ x ∈ S, ‖H x‖ ≤ L := fun x hx => (hM₂ x hx).trans h₂
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hJ.differentiable one_ne_zero z) (fun z hz => (hM₁ z hz).trans h₁) hSc hy hx
  have hHh : ∀ x ∈ S, ∀ y ∈ S, ‖H x-H y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hH.differentiable one_ne_zero z) (fun z hz => (hM₃ z hz).trans h₃) hSc hy hx
  let C := 3 * Module.finrank ℝ E * L^2 * C₀ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hnorm : Module.finrank ℝ E * L^2 * C₀ ≤ C := by
    have hp : 0 ≤ (Module.finrank ℝ E : ℝ) * L^2 * C₀ := by positivity
    dsimp [C]; nlinarith
  have hhold : 3 * Module.finrank ℝ E * L^2 * C₀ ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro A N hN hAn hAh
  obtain ⟨hBn, hBh⟩ := hcoefficient A N hN hAn hAh
  let B := fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))
  obtain ⟨hn, hh⟩ := secondTrace_holder_bound J H B hL.le (mul_nonneg hC₀.le hN)
    hα1 hdiam hJn hHn hJh hHh hBn hBh
  constructor
  · intro x hx
    change ‖J x (secondTrace (H x) (B x))‖ ≤ C*N
    exact (hn x hx).trans (by nlinarith [mul_le_mul_of_nonneg_right hnorm hN])
  · intro x hx y hy
    change ‖J x (secondTrace (H x) (B x)) - J y (secondTrace (H y) (B y))‖ ≤ C*N*‖x-y‖^α
    exact (hh x hx y hy).trans (by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhold hN)
        (Real.rpow_nonneg (norm_nonneg (x-y)) α)
      nlinarith)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1406

noncomputable section WrapFile1407
open Set InnerProductSpace
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_convex_holder_extension_of_bounds {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K)
    {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M) (f : K → F) (hf : Continuous f)
    (hn : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x - f y‖ ≤ M * dist x y ^ α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap E F α, (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = f x) ∧ ‖g‖ ≤ M := by
  let v : K →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hn
  let U := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh
  obtain ⟨g, hg, hgn⟩ := exists_convex_holder_extension hne hc hconv hα U
  refine ⟨g, hg, hgn.trans ?_⟩
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα v hM hh).trans
  exact max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf hM hn) le_rfl

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_inverseChartDrift
    {A : E → E →L[ℝ] E} (hA : Continuous A)
    {G P : E → E} (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P) :
    Continuous (inverseChartDrift A G P) := by
  let J := fun x => fderiv ℝ P (G x)
  have hJ : Continuous J := (hP.continuous_fderiv (by norm_num)).comp hG.continuous
  have hH : Continuous (fderiv ℝ (fderiv ℝ G)) :=
    ((hG.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  have hB : Continuous (fun x => pullbackEllipticOperator (J x) (A (G x))) := by
    exact hJ.clm_comp ((hA.comp hG.continuous).clm_comp
      (ContinuousLinearMap.adjoint.continuous.comp hJ))
  unfold inverseChartDrift chartDrift
  apply hJ.clm_apply
  apply continuous_finsetSum
  intro i _
  exact (hH.clm_apply (hB.clm_apply continuous_const)).clm_apply continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_holder_fields
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hne : S.Nonempty) (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ A : E → E →L[ℝ] E, Continuous A → ∀ N : ℝ, 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      ∃ (B : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] E) α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α),
        ‖B‖ ≤ C*N ∧ ‖b‖ ≤ C*N ∧
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
          pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))) ∧
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value b x = inverseChartDrift A G P x) := by
  obtain ⟨C₁, hC₁, hprincipal⟩ := exists_chart_coefficient_holder_constant G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  obtain ⟨C₂, hC₂, hdrift⟩ := exists_inverseChartDrift_holder_constant G P
    hG hP hS hSc hdiam hα hα1
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro A hA N hN hAn hAh
  obtain ⟨hBn, hBh⟩ := hprincipal A N hN hAn hAh
  obtain ⟨hbn, hbh⟩ := hdrift A N hN hAn hAh
  let B₀ := fun x => pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))
  have hJ : Continuous (fun x => fderiv ℝ P (G x)) :=
    (hP.continuous_fderiv (by norm_num)).comp hG.continuous
  have hB₀ : Continuous B₀ := hJ.clm_comp ((hA.comp hG.continuous).clm_comp
    (ContinuousLinearMap.adjoint.continuous.comp hJ))
  obtain ⟨B, hB, hBn'⟩ := exists_convex_holder_extension_of_bounds hne hS.isComplete hSc
    hα (mul_nonneg hC₁.le hN) (fun x : S => B₀ x) (hB₀.comp continuous_subtype_val)
    (fun x => hBn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hBh x x.property y y.property)
  obtain ⟨b, hb, hbn'⟩ := exists_convex_holder_extension_of_bounds hne hS.isComplete hSc
    hα (mul_nonneg hC₂.le hN) (fun x : S => inverseChartDrift A G P x)
    ((continuous_inverseChartDrift hA hG hP).comp continuous_subtype_val)
    (fun x => hbn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hbh x x.property y y.property)
  exact ⟨B, b, hBn'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN),
    hbn'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hN),
    fun x hx => hB ⟨x, hx⟩, fun x hx => hb ⟨x, hx⟩⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1407

noncomputable section WrapFile1408
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceChartEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceChartEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceChartSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceChartSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_holder_on_of_bounds {S : Set E} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (f : S → F) (hf : Continuous f)
    (hn : ∀ x, ‖f x‖ ≤ M) (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap S F α, (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = f x) ∧ ‖H‖ ≤ M := by
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hn
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hh, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b hM hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf hM hn) le_rfl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_holder_fields_on
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (A : E → E →L[ℝ] E)
      (a : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x) →
      ∃ (B : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap S E α),
        ‖B‖ ≤ C*‖a‖ ∧ ‖V‖ ≤ C*‖a‖ ∧
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
          pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))) ∧
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = inverseChartDrift A G P x) := by
  obtain ⟨C₁,hC₁,hprincipal⟩ := exists_chart_coefficient_holder_constant G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  obtain ⟨C₂,hC₂,hdrift⟩ := exists_inverseChartDrift_holder_constant G P
    hG hP hS hSc hdiam hα hα1
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro A a ha
  have hn (x) (hx : x ∈ S) : ‖A (G x)‖ ≤ ‖a‖ := by
    rw [← ha ⟨G x,hGK hx⟩]; exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le a _
  have hh (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ‖A (G x)-A (G y)‖ ≤ ‖a‖*‖G x-G y‖^α := by
    rw [← ha ⟨G x,hGK hx⟩, ← ha ⟨G y,hGK hy⟩]
    simpa only [Subtype.dist_eq, dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le a ⟨G x,hGK hx⟩ ⟨G y,hGK hy⟩
  obtain ⟨hBn,hBh⟩ := hprincipal A ‖a‖ (norm_nonneg a) hn hh
  obtain ⟨hVn,hVh⟩ := hdrift A ‖a‖ (norm_nonneg a) hn hh
  let J : S → E →L[ℝ] E := fun x => fderiv ℝ P (G x)
  have hJ : Continuous J := (hP.continuous_fderiv (by norm_num)).comp
    (hG.continuous.comp continuous_subtype_val)
  have hAg : Continuous (fun x : S => A (G x)) := by
    have hi : Continuous (fun x : S => (⟨G x,hGK x.property⟩ : K)) := by fun_prop
    exact ((OAI.Analysis.Normed.Function.Holder.HolderMap.value a).continuous.comp hi).congr
      (fun x => ha ⟨G x,hGK x.property⟩)
  have hB : Continuous (fun x : S => pullbackEllipticOperator (J x) (A (G x))) :=
    hJ.clm_comp (hAg.clm_comp (ContinuousLinearMap.adjoint.continuous.comp hJ))
  have hH : Continuous (fun x : S => fderiv ℝ (fderiv ℝ G) x) :=
    (((hG.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).continuous).comp continuous_subtype_val
  have hV : Continuous (fun x : S => inverseChartDrift A G P x) := by
    apply hJ.clm_apply
    apply continuous_finsetSum
    intro i _
    exact (hH.clm_apply (hB.clm_apply continuous_const)).clm_apply continuous_const
  obtain ⟨B,hBval,hBnorm⟩ := exists_holder_on_of_bounds hα (mul_nonneg hC₁.le (norm_nonneg a))
    _ hB (fun x => hBn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hBh x x.property y y.property)
  obtain ⟨V,hVval,hVnorm⟩ := exists_holder_on_of_bounds hα (mul_nonneg hC₂.le (norm_nonneg a))
    _ hV (fun x => hVn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hVh x x.property y y.property)
  exact ⟨B,V,hBnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg a)),
    hVnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg a)),hBval,hVval⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1408

noncomputable section WrapFile1626
open Set Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem openHalfBall_open (v : E) : IsOpen (OAI.Analysis.PDE.Elliptic.openHalfBall v) := by
  unfold OAI.Analysis.PDE.Elliptic.openHalfBall
  simp only [Set.ofPred_and]
  exact (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) (innerSL ℝ v).continuous)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem openHalfBall_convex (v : E) : Convex ℝ (OAI.Analysis.PDE.Elliptic.openHalfBall v) := by
  have he : OAI.Analysis.PDE.Elliptic.openHalfBall v = Metric.ball 0 1 ∩ (innerSL ℝ v) ⁻¹' Ioi 0 := by
    ext x
    simp [OAI.Analysis.PDE.Elliptic.openHalfBall, Metric.mem_ball, dist_zero_right]
  rw [he]
  exact (convex_ball _ _).inter ((convex_Ioi 0).linear_preimage (innerSL ℝ v).toLinearMap)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem closure_openHalfBall_subset (v : E) :
    closure (OAI.Analysis.PDE.Elliptic.openHalfBall v) ⊆ OAI.Analysis.PDE.Elliptic.closedHalfBall v := by
  apply closure_minimal
  · intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  unfold OAI.Analysis.PDE.Elliptic.closedHalfBall
  simp only [Set.ofPred_and]
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le (continuous_const : Continuous fun _ => (_ : ℝ)) (innerSL ℝ v).continuous)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem mem_closure_openHalfBall {v z : E} (hv : ‖v‖ = 1)
    (hn : ‖z‖ < 1) (hi : 0 ≤ inner ℝ v z) : z ∈ closure (OAI.Analysis.PDE.Elliptic.openHalfBall v) := by
  rcases hi.eq_or_lt with he | hp
  · exact OAI.Analysis.PDE.Elliptic.flat_boundary_mem_closure_halfBall hv hn he.symm
  · exact subset_closure ⟨hn, hp⟩

omit [Nontrivial E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivWithinAt_regular_sublevel_of_continuous_trace
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {f : E → F} {A : E → E →L[ℝ] F}
    (hf : ContinuousOn f {x | r x ≤ 0})
    (hA : ContinuousOn A {x | r x ≤ 0})
    (hd : ∀ x, r x < 0 → HasFDerivAt f (A x) x)
    {a : E} (ha : r a ≤ 0) :
    HasFDerivWithinAt f (A a) {x | r x ≤ 0} a := by
  by_cases hzero : r a = 0
  · obtain ⟨v, c, C, G, P, hv, hc, _, hG, hP, hG0, hchart⟩ :=
      OAI.Analysis.PDE.Elliptic.exists_bounded_normalized_chart hr a (hreg a hzero) isOpen_univ (mem_univ a)
    have hz : (0 : E) ∈ Metric.closedBall 0 2 := by simp
    obtain ⟨hPa, R, hR, V, hV, haV, _, hGP, hPV⟩ :=
      OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood hP hG hG0 (hchart 0 hz).2.1
        (by norm_num : (0 : ℝ) < 1/2)
    have hball (z : E) (hz : ‖z‖ ≤ 1) : z ∈ Metric.closedBall 0 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (hz.trans (by norm_num : (1 : ℝ) ≤ 2))
    have hlevel (z : E) (hz : ‖z‖ ≤ 1) : r (G z) = -c * inner ℝ v z := by
      simpa only [hzero, sub_zero] using (hchart z (hball z hz)).2.2.1
    have hGD : MapsTo G (closure (OAI.Analysis.PDE.Elliptic.openHalfBall v)) {x | r x ≤ 0} := by
      intro z hz
      have hh := closure_openHalfBall_subset v hz
      change r (G z) ≤ 0
      rw [hlevel z hh.1]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hh.2
    have hGΩ : MapsTo G (OAI.Analysis.PDE.Elliptic.openHalfBall v) {x | r x < 0} := by
      intro z hz
      change r (G z) < 0
      rw [hlevel z hz.1.le]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hz.2
    have hPK : MapsTo P (V ∩ {x | r x ≤ 0}) (closure (OAI.Analysis.PDE.Elliptic.openHalfBall v)) := by
      intro y hy
      have hn : ‖P y‖ < 1/2 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hPV hy.1
      have hn1 : ‖P y‖ < 1 := hn.trans (by norm_num)
      apply mem_closure_openHalfBall hv hn1
      have hval := hlevel (P y) hn1.le
      rw [hGP y hy.1] at hval
      have hnonpos : r y ≤ 0 := hy.2
      nlinarith
    have hK : V ∩ {x | r x ≤ 0} ∈ 𝓝[{x | r x ≤ 0}] a :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds haV)) self_mem_nhdsWithin
    have hinv : (fun x => G (P x)) =ᶠ[𝓝 a] id := by
      filter_upwards [hV.mem_nhds haV] with x hx
      exact hGP x hx
    have hPclosure : P a ∈ closure (OAI.Analysis.PDE.Elliptic.openHalfBall v) := by
      rw [hPa]
      exact mem_closure_openHalfBall hv (by simp) (by simp)
    exact hasFDerivWithinAt_of_chart_trace (openHalfBall_open v) (openHalfBall_convex v)
      (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hGD hGΩ hPK hPclosure hK hinv hf hA hd
  · exact (hd a (lt_of_le_of_ne ha hzero)).hasFDerivWithinAt

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1626

noncomputable section WrapFile1676
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_of_positive_holder_bound
    {X : Type*} [PseudoMetricSpace X] {g : X → ℝ} {α B : ℝ}
    (hα : 0 < α) (hh : ∀ x y, |g x - g y| ≤ B * dist x y ^ α) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : Continuous (fun y : X ↦ B * dist y x ^ α) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const (fun _ ↦ Or.inr hα.le))
  have ht : Tendsto (fun y : X ↦ B * dist y x ^ α) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self, Real.zero_rpow hα.ne', mul_zero] using hc.tendsto x
  filter_upwards [ht (gt_mem_nhds hε)] with y hy
  have hd : dist (g y) (g x) ≤ B * dist y x ^ α := by
    simpa only [Real.dist_eq] using hh y x
  exact hd.trans_lt hy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_compact_convex_chart_bound
    (G : E → E) (hG : ContDiff ℝ 1 G) {S : Set E}
    (hS : IsCompact S) (hSc : Convex ℝ S) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ S, ∀ y ∈ S, dist (G x) (G y) ≤ L * dist x y := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro x hx y hy
  have hder z (hz : z ∈ S) : ‖fderiv ℝ G z‖ ≤ |M| + 1 :=
    (hM z hz).trans ((le_abs_self M).trans (by linarith))
  simpa only [dist_eq_norm] using
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hG.differentiable (by norm_num) z) hder hSc hy hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_raw_forcing_extension
    (G : E → E) (hG : ContDiff ℝ 1 G) {S : Set E}
    (hne : S.Nonempty) (hS : IsCompact S) (hSc : Convex ℝ S)
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set E, MapsTo G S K →
      ∀ B : ℝ, 0 ≤ B → ∀ g : E → ℝ,
      (∀ x ∈ K, |g x| ≤ B) →
      (∀ x ∈ K, ∀ y ∈ K, |g x - g y| ≤ B * dist x y ^ α) →
      ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = g (G x)) ∧ ‖F‖ ≤ C * B := by
  obtain ⟨L, hL, hLb⟩ := exists_compact_convex_chart_bound G hG hS hSc
  let C := 1 + L ^ α
  have hC1 : 1 ≤ C := by
    dsimp [C]
    have := Real.rpow_nonneg hL.le α
    linarith
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC1, ?_⟩
  intro K hGK B hB g hgn hgh
  let f : S → ℝ := fun x ↦ g (G x)
  have hfn (x : S) : ‖f x‖ ≤ C * B := by
    change |g (G x)| ≤ C * B
    exact (hgn (G x) (hGK x.property)).trans (by nlinarith)
  have hfh (x y : S) : |f x - f y| ≤ (C * B) * dist x y ^ α := by
    calc
      |f x - f y| ≤ B * dist (G x) (G y) ^ α := hgh _ (hGK x.property) _ (hGK y.property)
      _ ≤ B * (L * dist (x : E) (y : E)) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg (hLb x x.property y y.property) hα.le) hB
      _ = (L ^ α * B) * dist x y ^ α := by
        rw [Real.mul_rpow hL.le dist_nonneg]
        simp only [Subtype.dist_eq]
        ring
      _ ≤ (C * B) * dist x y ^ α := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg α)
        exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hB
  obtain ⟨F, hF, hFn⟩ := OAI.Analysis.PDE.Elliptic.exists_convex_holder_extension_of_bounds
    hne hS.isComplete hSc hα.le (mul_nonneg (zero_le_one.trans hC1) hB)
    f (continuous_of_positive_holder_bound hα hfh) hfn
    (fun x y ↦ by simpa only [Real.norm_eq_abs] using hfh x y)
  exact ⟨F, fun x hx ↦ hF ⟨x, hx⟩, hFn⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_forcing_extension
    (G : E → E) (hG : ContDiff ℝ 1 G) {S : Set E}
    (hne : S.Nonempty) (hS : IsCompact S) (hSc : Convex ℝ S)
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set E, ∀ hGK : MapsTo G S K,
      ∀ f : OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α, ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
        (∀ x (hx : x ∈ S), OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f ⟨G x, hGK hx⟩) ∧
          ‖F‖ ≤ C * ‖f‖ := by
  classical
  obtain ⟨C, hC, hCe⟩ := exists_chart_raw_forcing_extension G hG hne hS hSc hα
  refine ⟨C, hC, ?_⟩
  intro K hGK f
  let g : E → ℝ := fun x ↦ if hx : x ∈ K then OAI.Analysis.Normed.Function.Holder.HolderMap.value f ⟨x, hx⟩ else 0
  have hgn x (hx : x ∈ K) : |g x| ≤ ‖f‖ := by
    simpa only [g, dite_eq_left hx, Real.norm_eq_abs] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f ⟨x, hx⟩
  have hgh x (hx : x ∈ K) y (hy : y ∈ K) : |g x - g y| ≤ ‖f‖ * dist x y ^ α := by
    simpa only [g, dite_eq_left hx, dite_eq_left hy, Real.norm_eq_abs, Subtype.dist_eq] using
      OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨F, hF, hFn⟩ := hCe K hGK ‖f‖ (norm_nonneg f) g hgn hgh
  refine ⟨F, ?_, hFn⟩
  intro x hx
  rw [hF x hx]
  exact dite_eq_left (hGK hx)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1676

noncomputable section WrapFile1627
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedHigherFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedHigherFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedHigherSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedHigherSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedHigherThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedHigherThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedHigherFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedHigherFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance

omit [Nontrivial E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_three_regular_sublevel_of_continuous_traces
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {f : E → F} {G : E → E →L[ℝ] F}
    {H : E → E →L[ℝ] E →L[ℝ] F}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    (hf : ContinuousOn f {x | r x ≤ 0}) (hG : ContinuousOn G {x | r x ≤ 0})
    (hH : ContinuousOn H {x | r x ≤ 0}) (hT : ContinuousOn T {x | r x ≤ 0})
    (hd₀ : ∀ x, r x < 0 → HasFDerivAt f (G x) x)
    (hd₁ : ∀ x, r x < 0 → HasFDerivAt G (H x) x)
    (hd₂ : ∀ x, r x < 0 → HasFDerivAt H (T x) x) :
    ContDiffOn ℝ 3 f {x | r x ≤ 0} := by
  have hH₁ : ContDiffOn ℝ 1 H {x | r x ≤ 0} :=
    contDiffOn_succ_of_derivative_field 0 (contDiffOn_zero.mpr hT)
      (fun x hx => hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg hH hT hd₂ hx)
  have hG₂ : ContDiffOn ℝ 2 G {x | r x ≤ 0} :=
    contDiffOn_succ_of_derivative_field 1 hH₁
      (fun x hx => hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg hG hH hd₁ hx)
  exact contDiffOn_succ_of_derivative_field 2 hG₂
    (fun x hx => hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg hf hG hd₀ hx)

omit [Nontrivial E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_four_regular_sublevel_of_continuous_traces
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {f : E → F} {G : E → E →L[ℝ] F}
    {H : E → E →L[ℝ] E →L[ℝ] F}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    {Q : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    (hf : ContinuousOn f {x | r x ≤ 0}) (hG : ContinuousOn G {x | r x ≤ 0})
    (hH : ContinuousOn H {x | r x ≤ 0}) (hT : ContinuousOn T {x | r x ≤ 0})
    (hQ : ContinuousOn Q {x | r x ≤ 0})
    (hd₀ : ∀ x, r x < 0 → HasFDerivAt f (G x) x)
    (hd₁ : ∀ x, r x < 0 → HasFDerivAt G (H x) x)
    (hd₂ : ∀ x, r x < 0 → HasFDerivAt H (T x) x)
    (hd₃ : ∀ x, r x < 0 → HasFDerivAt T (Q x) x) :
    ContDiffOn ℝ 4 f {x | r x ≤ 0} := by
  have hG₃ : ContDiffOn ℝ 3 G {x | r x ≤ 0} :=
    contDiffOn_three_regular_sublevel_of_continuous_traces hr hreg hG hH hT hQ hd₁ hd₂ hd₃
  exact contDiffOn_succ_of_derivative_field 3 hG₃
    (fun x hx => hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg hf hG hd₀ hx)

omit [Nontrivial E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem C2Holder.contDiffOn_three_closed_of_trace
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩD α)
    (hv : ContDiffOn ℝ 3 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) {x | r x < 0})
    (T : {x | r x ≤ 0} →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F))
    (hT : ∀ x (hx : r x < 0), T ⟨x, hx.le⟩ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)))) x) :
    ContDiffOn ℝ 3 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) {x | r x ≤ 0} := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  apply contDiffOn_three_regular_sublevel_of_continuous_traces hr hreg
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension T)
    (fun x hx => OAI.Analysis.Normed.Function.Holder.C2Holder.hasFDerivAt_value_extension U hx)
    (fun x hx => OAI.Analysis.Normed.Function.Holder.C2Holder.hasFDerivAt_first_extension U hx)
  intro x hx
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply T (x := x) hx.le, hT x hx]
  have he : OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) =ᶠ[𝓝 x]
      fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) (x := y) hy.le]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ U hy).2.symm
  have hd := (((hv x hx).contDiffAt (hΩ.mem_nhds hx)).fderiv_right
    (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  exact (hd.differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq he

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1627

noncomputable section WrapFile1740
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedC2FirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedC2FirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedC2SecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedC2SecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

omit [Nontrivial E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem c2Holder_closed_derivative_fields
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩD α) {x : E} (hx : r x ≤ 0) :
    HasFDerivWithinAt (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))
      (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U) x) {x | r x ≤ 0} x ∧
    HasFDerivWithinAt (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U))
      (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) x) {x | r x ≤ 0} x := by
  constructor
  · exact hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg
      (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))
      (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U))
      (fun y hy => OAI.Analysis.Normed.Function.Holder.C2Holder.hasFDerivAt_value_extension U hy) hx
  · exact hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg
      (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U))
      (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U))
      (fun y hy => OAI.Analysis.Normed.Function.Holder.C2Holder.hasFDerivAt_first_extension U hy) hx

omit [Nontrivial E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem c2Holder_contDiffOn_two_closed
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩD α) :
    ContDiffOn ℝ 2 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) {x | r x ≤ 0} := by
  have hfirst : ContDiffOn ℝ 1 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U))
      {x | r x ≤ 0} :=
    contDiffOn_succ_of_derivative_field 0
      (contDiffOn_zero.mpr (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U)))
      (fun x hx => (c2Holder_closed_derivative_fields hr hreg U hx).2)
  exact contDiffOn_succ_of_derivative_field 1 hfirst
    (fun x hx => (c2Holder_closed_derivative_fields hr hreg U hx).1)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1740

noncomputable section WrapFile1741
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedExtractionFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedExtractionFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedExtractionSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedExtractionSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

omit [Nontrivial E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem closed_tangent_contDiffOn_of_jet
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0})
    (W : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) {f : V → ℝ}
    (he : ∀ z (hz : z ∈ S), OAI.Analysis.Normed.Function.Holder.C2Holder.value W ⟨G z,hGS hz⟩ = f z) :
    ContDiffOn ℝ 2 f S := by
  apply ((c2Holder_contDiffOn_two_closed hr hreg W).comp hG hGS).congr
  intro z hz
  rw [Function.comp_apply,OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hGS hz)]
  exact (he z hz).symm

omit [Nontrivial E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem first_tangent_contDiffOn_of_parameter_curve
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α} (hU : DifferentiableAt ℝ U 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0})
    {f : V → ℝ} (v : V) (hf : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨G z,hGS hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    ContDiffOn ℝ 2 (constantDirectional f v) S := by
  apply closed_tangent_contDiffOn_of_jet hr hreg hG hGS (deriv U 0)
  intro z hz
  exact first_parameter_jet_matches_tangent hU _ v (hf z hz) (he z hz)

omit [Nontrivial E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem diagonal_tangent_contDiffOn_of_parameter_curve
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α} (hU : ContDiffAt ℝ 2 U 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0})
    {f : V → ℝ} (v : V) (hf : ∀ z ∈ S, ContDiffAt ℝ 2 f z)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨G z,hGS hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z + t • v)) :
    ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (fderiv ℝ f) z v v) S := by
  apply closed_tangent_contDiffOn_of_jet hr hreg hG hGS (deriv (deriv U) 0)
  intro z hz
  exact second_parameter_jet_matches_tangent hU _ v (hf z hz) (he z hz)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1741
