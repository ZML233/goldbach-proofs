import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part034

noncomputable section WrapFile0417
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_comp_linear
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : F → ℝ} (hf : ContDiff ℝ 2 f) (x a b : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (L y))) x a b =
      fderiv ℝ (fderiv ℝ f) (L x) (L a) (L b) := by
  have hfL : ContDiff ℝ 2 (fun y => f (L y)) := hf.comp L.contDiff
  have hfirst : (fun y => fderiv ℝ (fun z => f (L z)) y b) =
      fun y => fderiv ℝ f (L y) (L b) := by
    funext y
    have h := congrArg (fun Q : E →L[ℝ] ℝ => Q b)
      (fderiv_comp y (hf.differentiable (by norm_num) (L y)) L.differentiableAt)
    simpa [Function.comp_def] using h
  have hg : ContDiff ℝ 1 (fun z => fderiv ℝ f z (L b)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  calc
    _ = fderiv ℝ (fun y => fderiv ℝ (fun z => f (L z)) y b) x a :=
      (directional_twice hfL a b x).symm
    _ = fderiv ℝ (fun y => fderiv ℝ f (L y) (L b)) x a := by rw [hfirst]
    _ = fderiv ℝ (fun z => fderiv ℝ f z (L b)) (L x) (L a) := by
      simpa [Function.comp_def] using congrArg (fun Q : E →L[ℝ] ℝ => Q a)
        (fderiv_comp x (hg.differentiable (by norm_num) (L x)) L.differentiableAt)
    _ = _ := directional_twice hf (L a) (L b) (L x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def timeProjectionLinear (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s where
  toFun x := WithLp.toLp 2 (fun p => x (0, p.2))
  map_add' x y := by ext p; rfl
  map_smul' c x := by ext p; rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def timeProjection (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s :=
  (timeProjectionLinear n s).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeProjection_coordinate_zero (n s : ℕ) (α : Fin s) :
    timeProjection n s (OAI.Analysis.PDE.Dirichlet.coordinateVector (0, α)) = OAI.Analysis.PDE.Dirichlet.coordinateVector (0, α) := by
  ext p
  obtain ⟨p, β⟩ := p
  have hp : p = 0 := Fin.eq_zero p
  subst p
  simp [timeProjection, timeProjectionLinear, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeProjection_coordinate_succ (n s : ℕ) (i : Fin n) (α : Fin s) :
    timeProjection n s (OAI.Analysis.PDE.Dirichlet.coordinateVector (i.succ, α)) = 0 := by
  ext p
  simp [timeProjection, timeProjectionLinear, OAI.Analysis.PDE.Dirichlet.coordinateVector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_time_zero_zero {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x 0 0 =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e η (timeProjection n s x) 0 0 := by
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian,
    second_fderiv_comp_linear (timeProjection n s) hη, timeProjection_coordinate_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_time_succ_row {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (i : Fin n) (j : Fin (n + 1)) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x i.succ j = 0 := by
  simp [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian,
    second_fderiv_comp_linear (timeProjection n s) hη, timeProjection_coordinate_succ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_time_succ_col {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (i : Fin (n + 1)) (j : Fin n) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x i j.succ = 0 := by
  simp [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian,
    second_fderiv_comp_linear (timeProjection n s) hη, timeProjection_coordinate_succ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_time_only {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x =
      Laplacian.laplacian η (timeProjection n s x) • OAI.OLinearAlgebra.Moore.coordinateProjector (n + 1) 0 := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [quaternionHessian_time_zero_zero e hη]
      have ht := OAI.Analysis.PDE.Dirichlet.quaternionHessian_trace e he hη.contDiffAt (x := timeProjection n s x)
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one] at ht
      rw [ht]
      ext <;> simp [OAI.OLinearAlgebra.Moore.coordinateProjector]
    · rw [quaternionHessian_time_succ_col e hη]
      simp [OAI.OLinearAlgebra.Moore.coordinateProjector]
  · rw [quaternionHessian_time_succ_row e hη]
    simp [OAI.OLinearAlgebra.Moore.coordinateProjector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTrace_mul_time_test {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.OLinearAlgebra.Moore.realTrace (A * OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x) =
      Laplacian.laplacian η (timeProjection n s x) * (A 0 0).re := by
  rw [quaternionHessian_time_only e he hη, Matrix.mul_smul,
    OAI.OLinearAlgebra.Moore.realTrace_smul, OAI.OLinearAlgebra.Moore.realTrace_mul_coordinate]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_normal_of_spatial_posSemidef {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (hA : A.IsHermitian)
    (hD : (OAI.OLinearAlgebra.Moore.complexify (A.submatrix Fin.succ Fin.succ)).PosSemidef) :
    (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 1) A 0 0).re = OAI.OLinearAlgebra.Moore.mooreDet n (A.submatrix Fin.succ Fin.succ) := by
  have h := OAI.OLinearAlgebra.Moore.mooreCofactor_hermitianBlock_normal_posSemidef (A 0 0).re
    (fun i => A i.succ 0) (A.submatrix Fin.succ Fin.succ) hD
  rw [← OAI.OLinearAlgebra.Moore.hermitianBlock_reconstruct A hA] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_time_test {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (hA : A.IsHermitian)
    (hD : (OAI.OLinearAlgebra.Moore.complexify (A.submatrix Fin.succ Fin.succ)).PosSemidef)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.OLinearAlgebra.Moore.mooreDifferential (n + 1) A
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x) =
      Laplacian.laplacian η (timeProjection n s x) *
        OAI.OLinearAlgebra.Moore.mooreDet n (A.submatrix Fin.succ Fin.succ) := by
  have ht : ContDiff ℝ 2 (fun y => η (timeProjection n s y)) :=
    hη.comp (timeProjection n s).contDiff
  rw [← OAI.OLinearAlgebra.Moore.mooreCofactor_pairing (n + 1) A _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e ht.contDiffAt),
    realTrace_mul_time_test e he hη, mooreCofactor_normal_of_spatial_posSemidef A hA hD]

end OAI.Analysis.PDE.Green
end
end WrapFile0417

noncomputable section WrapFile0418
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialPencilEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) : ℝ :=
  u x * ∫ t in (0 : ℝ)..1, OAI.OLinearAlgebra.Moore.mooreDet n
    ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix Fin.succ Fin.succ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem determinant_energy_weak_time_laplacian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B)
    (hη : ContDiff ℝ 3 η) (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0)
    (hspatial : ∀ x, r x < 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef) :
    (∫ x in {x | r x < 0}, Laplacian.laplacian η (timeProjection n s x) *
      spatialPencilEnergyDensity e B u x) =
    ∫ x in {x | r x < 0}, η (timeProjection n s x) *
      (OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have htest : ContDiff ℝ 3 (fun y => η (timeProjection n s y)) :=
    hη.comp (timeProjection n s).contDiff
  have hv := determinant_pencil_energy_variation e hr hu hB htest hb hrne huz hcommon
  rw [← hv]
  apply setIntegral_congr_fun (isOpen_lt hr.continuous continuous_const).measurableSet
  intro x hx
  dsimp only
  unfold spatialPencilEnergyDensity
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
  have hp : ContDiff ℝ 2 (fun y => B y + t * u y) :=
    (hB.of_le (by norm_num)).add (contDiff_const.mul (hu.of_le (by norm_num)))
  dsimp only
  rw [mooreDifferential_time_test e he (hη.of_le (by norm_num)) _
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hp.contDiffAt) (hspatial x hx t ht')]
  ring

end OAI.Analysis.PDE.Green
end
end WrapFile0418

noncomputable section WrapFile0419
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def timeSpaceIndexEquiv (n s : ℕ) :
    (Fin 1 × Fin s) ⊕ (Fin n × Fin s) ≃ Fin (n + 1) × Fin s where
  toFun := Sum.elim (fun p => (0, p.2)) (fun p => (p.1.succ, p.2))
  invFun p := Fin.cases (Sum.inl (0, p.2)) (fun i => Sum.inr (i, p.2)) p.1
  left_inv p := by
    rcases p with ⟨i, α⟩ | ⟨i, α⟩
    · have hi : i = 0 := Fin.eq_zero i
      subst i
      rfl
    · rfl
  right_inv p := by
    rcases p with ⟨i, α⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def timeSpaceEquiv (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃ᵐ
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s :=
  (MeasurableEquiv.toLp 2 ((Fin (n + 1) × Fin s) → ℝ)).symm |>.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm) |>.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)) |>.trans
    ((MeasurableEquiv.toLp 2 ((Fin 1 × Fin s) → ℝ)).prodCongr
      (MeasurableEquiv.toLp 2 ((Fin n × Fin s) → ℝ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurePreserving_timeSpaceEquiv (n s : ℕ) :
    MeasurePreserving (timeSpaceEquiv n s) := by
  exact (((PiLp.volume_preserving_ofLp (Fin (n + 1) × Fin s)).trans
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm)).trans
    (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ))).trans
    ((PiLp.volume_preserving_toLp (Fin 1 × Fin s)).prod
      (PiLp.volume_preserving_toLp (Fin n × Fin s)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeSpaceEquiv_fst (n s : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    (timeSpaceEquiv n s x).1 = timeProjection n s x := by
  ext ⟨i, α⟩
  have hi : i = 0 := Fin.eq_zero i
  subst i
  change MeasurableEquiv.piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm
    (WithLp.ofLp x) ((timeSpaceIndexEquiv n s).symm (0, α)) = x (0, α)
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeSpaceEquiv_snd_apply (n s : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (i : Fin n) (α : Fin s) :
    (timeSpaceEquiv n s x).2 (i, α) = x (i.succ, α) := by
  change MeasurableEquiv.piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm
    (WithLp.ofLp x) ((timeSpaceIndexEquiv n s).symm (i.succ, α)) = x (i.succ, α)
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialInjectionLinear (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s where
  toFun x := WithLp.toLp 2 (fun p => Fin.cases 0 (fun i => x (i, p.2)) p.1)
  map_add' x y := by
    ext ⟨i, α⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_smul' c x := by
    ext ⟨i, α⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialInjection (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s :=
  (spatialInjectionLinear n s).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def timeInjection (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s :=
  WithLp.toLp 2 (fun p => Fin.cases (z (0, p.2)) (fun _ => 0) p.1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberEmbedding (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s := timeInjection n s z + spatialInjection n s y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeSpaceEquiv_symm_apply (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    (timeSpaceEquiv n s).symm (z, y) = fiberEmbedding n s z y := by
  apply (timeSpaceEquiv n s).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · rw [timeSpaceEquiv_fst]
    ext ⟨i, α⟩
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp [timeProjection, timeProjectionLinear, fiberEmbedding, timeInjection,
      spatialInjection, spatialInjectionLinear]
  · ext ⟨i, α⟩
    rw [timeSpaceEquiv_snd_apply]
    simp [fiberEmbedding, timeInjection,
      spatialInjection, spatialInjectionLinear]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeProjection_fiberEmbedding (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) : timeProjection n s (fiberEmbedding n s z y) = z := by
  rw [← timeSpaceEquiv_fst, ← timeSpaceEquiv_symm_apply, MeasurableEquiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_fiberEmbedding (n s : ℕ) :
    Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s => fiberEmbedding n s p.1 p.2) := by
  have ht : Continuous (timeInjection n s) := by
    unfold timeInjection
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) × Fin s => ℝ)).comp
    apply continuous_pi
    intro p
    refine Fin.cases ?_ (fun i => ?_) p.1
    · exact PiLp.continuous_apply 2 (fun _ : Fin 1 × Fin s => ℝ) (0, p.2)
    · exact continuous_const
  exact (ht.comp continuous_fst).add ((spatialInjection n s).continuous.comp continuous_snd)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_fiberEmbedding {n s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hf : Integrable f) :
    (∫ x, f x) = ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ∫ y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s,
      f (fiberEmbedding n s z y) := by
  have hmp := (measurePreserving_timeSpaceEquiv n s).symm
  have hi : Integrable (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s =>
      f ((timeSpaceEquiv n s).symm p)) := hmp.integrable_comp_of_integrable hf
  calc
    _ = ∫ p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s, f ((timeSpaceEquiv n s).symm p) :=
      (hmp.integral_comp (timeSpaceEquiv n s).symm.measurableEmbedding f).symm
    _ = ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ∫ y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s,
        f ((timeSpaceEquiv n s).symm (z, y)) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod _ hi
    _ = _ := by simp only [timeSpaceEquiv_symm_apply]

end OAI.Analysis.PDE.Green
end
end WrapFile0419

noncomputable section WrapFile0455
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_sublevel_fibers {n s : ℕ} {r f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hr : Continuous r) (hf : IntegrableOn f {x | r x < 0}) :
    (∫ x in {x | r x < 0}, f x) =
      ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ∫ y in {y | r (fiberEmbedding n s z y) < 0},
        f (fiberEmbedding n s z y) := by
  have hS : MeasurableSet {x | r x < 0} := (isOpen_lt hr continuous_const).measurableSet
  rw [← integral_indicator hS,
    integral_fiberEmbedding ((integrable_indicator_iff hS).2 hf)]
  apply integral_congr_ae
  filter_upwards [] with z
  have hz : Continuous (fun y => fiberEmbedding n s z y) :=
    (continuous_fiberEmbedding n s).comp (continuous_const.prodMk continuous_id)
  have hSz : MeasurableSet {y | r (fiberEmbedding n s z y) < 0} :=
    (isOpen_lt (hr.comp hz) continuous_const).measurableSet
  rw [← integral_indicator hSz]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [Set.indicator, Set.mem_ofPred_eq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_sublevel_time_weight {n s : ℕ} {r f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hr : Continuous r) (ρ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ)
    (hf : IntegrableOn (fun x => ρ (timeProjection n s x) * f x) {x | r x < 0}) :
    (∫ x in {x | r x < 0}, ρ (timeProjection n s x) * f x) =
      ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ρ z *
        ∫ y in {y | r (fiberEmbedding n s z y) < 0}, f (fiberEmbedding n s z y) := by
  rw [integral_sublevel_fibers hr hf]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [timeProjection_fiberEmbedding]
  rw [integral_const_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_spatialPencilEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u) :
    Continuous (spatialPencilEnergyDensity e B u) := by
  have hBH := OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB
  have huH := OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu
  have hmat : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1) :=
    (hBH.comp continuous_fst).add (continuous_snd.smul (huH.comp continuous_fst))
  have hsub : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1).submatrix
        Fin.succ Fin.succ) := by
    exact continuous_pi (fun i => continuous_pi (fun j =>
      (continuous_apply j.succ).comp ((continuous_apply i.succ).comp hmat)))
  have hdet : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.OLinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1).submatrix
        Fin.succ Fin.succ)) := by
    simpa only using! (OAI.OLinearAlgebra.Moore.continuous_mooreDet n).comp hsub
  have hp : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.OLinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + p.2 * u y) p.1).submatrix
        Fin.succ Fin.succ)) := by
    simpa only [quaternionHessian_add_mul e (hB.of_le (by norm_num))
      (hu.of_le (by norm_num))] using hdet
  exact hu.continuous.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hp 0 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberDeterminantEnergy {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (r B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in {y | r (fiberEmbedding n s z y) < 0},
    spatialPencilEnergyDensity e B u (fiberEmbedding n s z y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberDeterminantDifference {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (r B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in {y | r (fiberEmbedding n s z y) < 0},
    OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun x => B x + u x) (fiberEmbedding n s z y)) -
      OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B (fiberEmbedding n s z y))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_time_laplacian {s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 3 η) :
    Continuous (Laplacian.laplacian η) := by
  have hc := OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hη
  refine (Quaternion.continuous_re.comp
    ((continuous_apply 0).comp ((continuous_apply 0).comp hc))).congr ?_
  intro z
  have ht := OAI.Analysis.PDE.Dirichlet.quaternionHessian_trace e he (hη.of_le (by norm_num)).contDiffAt (x := z)
  simpa only [Function.comp_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_one, Quaternion.re_coe] using!
    congrArg (fun q : Quaternion ℝ => q.re) ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberDeterminantEnergy_weak_laplacian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B)
    (hη : ContDiff ℝ 3 η) (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0)
    (hspatial : ∀ x, r x < 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef) :
    (∫ z, Laplacian.laplacian η z * fiberDeterminantEnergy e r B u z) =
      ∫ z, η z * fiberDeterminantDifference e r B u z := by
  have hden := continuous_spatialPencilEnergyDensity e hB hu
  have hΔ := continuous_time_laplacian e he hη
  have hd1 : Continuous (fun x => OAI.OLinearAlgebra.Moore.mooreDet (n + 1)
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)) := by
    simpa only using! (OAI.OLinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp
      (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e (hB.add hu))
  have hd0 : Continuous (fun x => OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
    simpa only using! (OAI.OLinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp
      (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB)
  have hi1 := OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
    ((hΔ.comp (timeProjection n s).continuous).mul hden)
  have hi2 : IntegrableOn (fun x => η (timeProjection n s x) *
      (OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x))) {x | r x < 0} :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
    ((hη.continuous.comp (timeProjection n s).continuous).mul (hd1.sub hd0))
  unfold fiberDeterminantEnergy fiberDeterminantDifference
  rw [← integral_sublevel_time_weight hr.continuous _ hi1,
    ← integral_sublevel_time_weight hr.continuous _ hi2]
  exact determinant_energy_weak_time_laplacian e he hr hu hB hη hb hrne huz hcommon hspatial

end OAI.Analysis.PDE.Green
end
end WrapFile0455

noncomputable section WrapFile0420
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set MeasureTheory
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_preserving_uncurry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ).symm := by
  let e := (MeasurableEquiv.curry ι κ ℝ).symm
  refine ⟨e.measurable, ?_⟩
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have he : e ⁻¹' Set.pi univ s = Set.pi univ (fun i => Set.pi univ (fun j => s (i, j))) := by
    ext x
    simp only [mem_preimage, mem_pi, mem_univ, forall_true_left]
    exact ⟨fun h i j => h (i, j), fun h p => h p.1 p.2⟩
  rw [he, volume_pi_pi]
  simp only [volume_pi_pi, Fintype.prod_prod_type]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_preserving_curry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) :=
  (volume_preserving_uncurry ι κ).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def complexRealCoordinates (ι : Type*) : (ι → ℂ) ≃ᵐ (ι × Fin 2 → ℝ) :=
  (MeasurableEquiv.piCongrRight (fun _ : ι => Complex.measurableEquivPi)).trans
    (MeasurableEquiv.curry ι (Fin 2) ℝ).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurePreserving_complexRealCoordinates (ι : Type*) [Fintype ι] :
    MeasurePreserving (complexRealCoordinates ι) := by
  have h : MeasurePreserving
      (MeasurableEquiv.piCongrRight (fun _ : ι => Complex.measurableEquivPi)) :=
    volume_preserving_pi (fun _ => Complex.volume_preserving_equiv_pi)
  exact h.trans (volume_preserving_uncurry ι (Fin 2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialRealComplexIndex (ι : Type*) : (ι ⊕ (ι × Fin 2)) ≃ (ι × Fin 3) where
  toFun := Sum.elim (fun i => (i, 0)) (fun p => (p.1, p.2.succ))
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; refine Fin.cases ?_ (fun j => ?_) j <;> rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialRealComplexEquiv (ι : Type*) :
    EuclideanSpace ℝ (ι × Fin 3) ≃ᵐ ((ι → ℝ) × (ι → ℂ)) :=
  (MeasurableEquiv.toLp 2 ((ι × Fin 3) → ℝ)).symm |>.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (spatialRealComplexIndex ι).symm) |>.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)) |>.trans
    ((MeasurableEquiv.refl (ι → ℝ)).prodCongr (complexRealCoordinates ι).symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurePreserving_spatialRealComplexEquiv (ι : Type*) [Fintype ι] :
    MeasurePreserving (spatialRealComplexEquiv ι) := by
  exact (((PiLp.volume_preserving_ofLp (ι × Fin 3)).trans
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (spatialRealComplexIndex ι).symm)).trans
    (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ))).trans
    ((MeasurePreserving.id volume).prod (measurePreserving_complexRealCoordinates ι).symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialRealComplexEmbedding (ι : Type*) (x : ι → ℝ) (q : ι → ℂ) :
    EuclideanSpace ℝ (ι × Fin 3) := (spatialRealComplexEquiv ι).symm (x, q)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialRealComplexEmbedding_apply (ι : Type*) (x : ι → ℝ) (q : ι → ℂ)
    (i : ι) (j : Fin 3) :
    spatialRealComplexEmbedding ι x q (i, j) = ![x i, (q i).re, (q i).im] j := by
  fin_cases j <;> rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialRealComplexEmbeddingLinear (ι : Type*) [Fintype ι] :
    ((ι → ℝ) × (ι → ℂ)) →ₗ[ℝ] EuclideanSpace ℝ (ι × Fin 3) where
  toFun p := spatialRealComplexEmbedding ι p.1 p.2
  map_add' p q := by
    ext ⟨i, j⟩
    simp only [PiLp.add_apply, spatialRealComplexEmbedding_apply]
    fin_cases j <;> rfl
  map_smul' c p := by
    ext ⟨i, j⟩
    simp only [PiLp.smul_apply, spatialRealComplexEmbedding_apply]
    fin_cases j <;> simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_spatialRealComplexEmbedding (ι : Type*) [Fintype ι] (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : (ι → ℝ) × (ι → ℂ) => spatialRealComplexEmbedding ι p.1 p.2) :=
  (spatialRealComplexEmbeddingLinear ι).toContinuousLinearMap.contDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_realComplex_fibers {ι : Type*} [Fintype ι]
    {K : Set (ι → ℝ)} {D : Set (ι → ℂ)} (hK : MeasurableSet K) (hD : MeasurableSet D)
    {f : EuclideanSpace ℝ (ι × Fin 3) → ℝ}
    (hf : IntegrableOn f ((spatialRealComplexEquiv ι) ⁻¹' (K ×ˢ D))) :
    (∫ y in (spatialRealComplexEquiv ι) ⁻¹' (K ×ˢ D), f y) =
      ∫ x in K, ∫ q in D, f (spatialRealComplexEmbedding ι x q) := by
  classical
  let e := spatialRealComplexEquiv ι
  have hKD := hK.prod hD
  have hS : MeasurableSet (e ⁻¹' (K ×ˢ D)) := hKD.preimage e.measurable
  have hmp := (measurePreserving_spatialRealComplexEquiv ι).symm
  have hi := hmp.integrable_comp_of_integrable ((integrable_indicator_iff hS).2 hf)
  have he : (fun p => ((e ⁻¹' (K ×ˢ D)).indicator f) (e.symm p)) =
      (K ×ˢ D).indicator (fun p => f (e.symm p)) := by
    funext p
    have hp : e.symm p ∈ e ⁻¹' (K ×ˢ D) ↔ p ∈ K ×ˢ D := by
      change e (e.symm p) ∈ K ×ˢ D ↔ p ∈ K ×ˢ D
      rw [e.apply_symm_apply]
    simp only [indicator, hp]
  have hp : IntegrableOn (fun p => f (e.symm p)) (K ×ˢ D) :=
    (integrable_indicator_iff hKD).1 (he ▸ hi)
  rw [← integral_indicator hS]
  calc
    _ = ∫ p, ((e ⁻¹' (K ×ˢ D)).indicator f) (e.symm p) :=
      (hmp.integral_comp e.symm.measurableEmbedding _).symm
    _ = ∫ p in K ×ˢ D, f (e.symm p) := by rw [he, integral_indicator hKD]
    _ = _ := by
      rw [Measure.volume_eq_prod] at hp ⊢
      exact setIntegral_prod _ hp

end OAI.Analysis.PDE.Green
end
end WrapFile0420

noncomputable section WrapFile0680
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_comp_affine
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (c : F) {f : F → ℝ} (hf : ContDiff ℝ 2 f) (x a b : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (c + L y))) x a b =
      fderiv ℝ (fderiv ℝ f) (c + L x) (L a) (L b) := by
  have hg : ContDiff ℝ 2 (fun z => f (c + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  rw [second_fderiv_comp_linear L hg]
  have hfirst : fderiv ℝ (fun z => f (c + z)) = fun z => fderiv ℝ f (c + z) :=
    funext (fun z => fderiv_comp_add_left c)
  rw [hfirst, fderiv_comp_add_left]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialInjection_coordinate (n s : ℕ) (i : Fin n) (α : Fin s) :
    spatialInjection n s (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) = OAI.Analysis.PDE.Dirichlet.coordinateVector (i.succ, α) := by
  ext ⟨j, β⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [spatialInjection, spatialInjectionLinear, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply]
  · simp [spatialInjection, spatialInjectionLinear, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_fiberEmbedding {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hf : ContDiff ℝ 2 f)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun x => f (fiberEmbedding n s z x)) y =
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (fiberEmbedding n s z y)).submatrix Fin.succ Fin.succ := by
  apply Matrix.ext
  intro i j
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian, fiberEmbedding,
    second_fderiv_comp_affine (spatialInjection n s) (timeInjection n s z) hf,
    spatialInjection_coordinate, Matrix.submatrix_apply]

end OAI.Analysis.PDE.Green
end
end WrapFile0680

noncomputable section WrapFile0451
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_comp_linear_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : F → ℝ} (hf : ContDiff ℝ 1 f) (x v : E) :
    fderiv ℝ (fun y => f (L y)) x v = fderiv ℝ f (L x) (L v) := by
  simpa [Function.comp_def] using congrArg (fun Q : E →L[ℝ] ℝ => Q v)
    (fderiv_comp x (hf.differentiable (by norm_num) (L x)) L.differentiableAt)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_coordinate_cell_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] {m : ℕ}
    (e : E ≃L[ℝ] (Fin (m + 1) → ℝ)) (he : MeasurePreserving e)
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → E → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : E → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ e ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 →
      ∑ i, fderiv ℝ r x (e.symm (Pi.single i 1)) * F i x = 0)
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (r (e.symm (i.insertNth (b i) y)) = r (e.symm (i.insertNth (a i) y)) ∧
        F i (e.symm (i.insertNth (b i) y)) = F i (e.symm (i.insertNth (a i) y))) ∨
      (0 ≤ r (e.symm (i.insertNth (b i) y)) ∧ 0 ≤ r (e.symm (i.insertNth (a i) y))) ∨
      (F i (e.symm (i.insertNth (b i) y)) = 0 ∧ F i (e.symm (i.insertNth (a i) y)) = 0)) :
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
  have hreg : ∀ y ∈ Icc a b, r (e.symm y) = 0 →
      fderiv ℝ (fun z => r (e.symm z)) y ≠ 0 := by
    intro y hy hyr hz
    apply hrne (e.symm y) (by simpa using hy) hyr
    ext v
    have hh := congrArg (fun Q : (Fin (m + 1) → ℝ) →L[ℝ] ℝ => Q (e v)) hz
    simpa only [hdr, e.symm_apply_apply, zero_apply] using hh
  have htang : ∀ y, r (e.symm y) = 0 →
      ∑ i, fderiv ℝ (fun z => r (e.symm z)) y (Pi.single i 1) * F i (e.symm y) = 0 := by
    intro y hy
    simpa only [hdr] using hzero (e.symm y) hy
  have hz := integral_divergence_cell_sublevel_zero a b hab
    (fun i y => F i (e.symm y)) hfc hc hreg htang hface
  simp_rw [hdf] at hz
  have hm := he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y => ∑ i, fderiv ℝ (F i) (e.symm y) (e.symm (Pi.single i 1)))
    (Icc a b ∩ {y | r (e.symm y) < 0})
  simpa only [Set.preimage_inter, Set.preimage_ofPred_eq, e.symm_apply_apply, hz] using hm

end OAI.Analysis.PDE.Green
end
end WrapFile0451

noncomputable section WrapFile0452
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def euclideanCoordinates {ι : Type*} [Fintype ι] {m : ℕ} (c : ι ≃ Fin (m + 1)) :
    EuclideanSpace ℝ ι ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (m + 1) => ℝ) c)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurePreserving_euclideanCoordinates {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) : MeasurePreserving (euclideanCoordinates c) := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => ℝ) c).comp
    (PiLp.volume_preserving_ofLp ι)
  simpa only [euclideanCoordinates] using! h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclideanCoordinates_symm_single {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) (i : Fin (m + 1)) :
    (euclideanCoordinates c).symm (Pi.single i 1) = EuclideanSpace.single (c.symm i) 1 := by
  ext j
  change ((Pi.single i (1 : ℝ)) : Fin (m + 1) → ℝ) (c j) =
    ((Pi.single (c.symm i) (1 : ℝ)) : ι → ℝ) j
  by_cases hj : j = c.symm i
  · subst j
    simp
  · have hcj : c j ≠ i := by
      intro hh
      apply hj
      exact c.injective (hh.trans (c.apply_symm_apply i).symm)
    simp [hj, hcj]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_euclidean_cell_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 →
      ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x = 0)
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) =
          r ((euclideanCoordinates c).symm (i.insertNth (a i) y)) ∧
        F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (b i) y)) =
          F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
      (0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) ∧
        0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
      (F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (b i) y)) = 0 ∧
        F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (a i) y)) = 0)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) = 0 := by
  have hzero' : ∀ x, r x = 0 → ∑ i : Fin (m + 1),
      fderiv ℝ r x ((euclideanCoordinates c).symm (Pi.single i 1)) * F (c.symm i) x = 0 := by
    intro x hx
    simp only [euclideanCoordinates_symm_single]
    rw [c.symm.sum_comp (fun j => fderiv ℝ r x (EuclideanSpace.single j 1) * F j x)]
    exact hzero x hx
  have hz := integral_divergence_coordinate_cell_zero (euclideanCoordinates c)
    (measurePreserving_euclideanCoordinates c) a b hab (fun i => F (c.symm i))
    (fun i => hF (c.symm i)) hr hrne hzero' hface
  have hsum (x : EuclideanSpace ℝ ι) :=
    c.symm.sum_comp (fun j => fderiv ℝ (F j) x (EuclideanSpace.single j 1))
  simpa only [euclideanCoordinates_symm_single, hsum] using hz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def CompatibleCellFaces {ι : Type*} [Fintype ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (r : EuclideanSpace ℝ ι → ℝ)
    (F : ι → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    (r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) =
        r ((euclideanCoordinates c).symm (i.insertNth (a i) y)) ∧
      F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (b i) y)) =
        F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
    (0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) ∧
      0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
    (F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (b i) y)) = 0 ∧
      F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (a i) y)) = 0)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isBounded_euclidean_cell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) :
    Bornology.IsBounded (euclideanCoordinates c ⁻¹' Icc a b) := by
  apply (isCompact_Icc.image (euclideanCoordinates c).symm.continuous).isBounded.subset
  intro x hx
  exact ⟨euclideanCoordinates c x, hx, (euclideanCoordinates c).symm_apply_apply x⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem real_operator_second_green_cell
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 →
      (∑ i, ∑ j, K i j x * (fderiv ℝ r x (EuclideanSpace.single i 1) *
        fderiv ℝ r x (EuclideanSpace.single j 1))) = 0)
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
  have he := integral_divergence_euclidean_cell_zero c a b hab (secondGreenFlux d K u v)
    (contDiff_secondGreenFlux d K hK hu hv) hr hrne
    (secondGreenFlux_tangent d K hr hu huz hnormal) hface
  change (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (secondGreenFlux d K u v i) x (d i)) = 0 at he
  simp_rw [secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have heq := sub_eq_zero.mp he
  simpa only [realFlux_divergence d K hK hv hdiv,
    realFlux_divergence d K hK hu hdiv] using heq

end OAI.Analysis.PDE.Green
end
end WrapFile0452

noncomputable section WrapFile0453
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_current_second_green_cell {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 → (OAI.Analysis.PDE.Dirichlet.quaternionForm (A x) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0)
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      v x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have hn (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : r x = 0) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q *
        (fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) * fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector q))) = 0 := by
    rw [realCoefficients_quadratic]
    exact hnormal x hx
  have h := real_operator_second_green_cell c a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd hrne huz hn hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_second_green_cell {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 → (OAI.Analysis.PDE.Dirichlet.quaternionForm
      (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0)
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_second_green_cell e c a b hab hA
    (fun _ => OAI.OLinearAlgebra.Moore.mooreCofactor_isHermitian n _)
    (fun x j => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt j)
    hu hv hr hrne huz hnormal hface
  simpa only [OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt),
    OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hu.contDiffAt)] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pencil_second_green_cell {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 2 v) (t : ℝ)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0)
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  apply moore_cofactor_second_green_cell e c a b hab
    (hB.add (contDiff_const.mul hu)) (hu.of_le (by norm_num)) hv hr hrne huz
    (boundary_pencil_normal_cofactor_zero e hr (hu.of_le (by norm_num))
      (hB.of_le (by norm_num)) t huz hcommon) hface

end OAI.Analysis.PDE.Green
end
end WrapFile0453

noncomputable section WrapFile0454
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem determinant_pencil_energy_variation_cell {n s m : ℕ}
    (e : Fin s → Quaternion ℝ) (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 3 v)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0)
    (hface : ∀ t : ℝ, CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∫ t in (0 : ℝ)..1, u x * OAI.OLinearAlgebra.Moore.mooreDifferential n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      (OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hgreen (t : ℝ) := pencil_second_green_cell e c a b hab hr hu hB
    (hv.of_le (by norm_num)) t hrne huz hcommon (hface t)
  simp_rw [quaternionHessian_add_mul e (hB.of_le (by norm_num))
    (hu.of_le (by norm_num))] at hgreen ⊢
  have he := integrate_pencil_green hb hu.continuous hv.continuous
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hv) hgreen
  simpa only [OAI.Analysis.PDE.Energy.hessian_sum e (hB.of_le (by norm_num))
    (hu.of_le (by norm_num))] using he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem determinant_energy_weak_time_laplacian_cell {n s m : ℕ}
    (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B)
    (hη : ContDiff ℝ 3 η)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0)
    (hspatial : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef)
    (hface : ∀ t : ℝ, CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (timeProjection n s x)))) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (timeProjection n s x) * spatialPencilEnergyDensity e B u x) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) *
      (OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have htest : ContDiff ℝ 3 (fun y => η (timeProjection n s y)) :=
    hη.comp (timeProjection n s).contDiff
  have hv := determinant_pencil_energy_variation_cell e c a b hab hr hu hB htest
    hrne huz hcommon hface
  rw [← hv]
  apply setIntegral_congr_fun ((isClosed_Icc.preimage
    (euclideanCoordinates c).continuous).measurableSet.inter
    (isOpen_lt hr.continuous continuous_const).measurableSet)
  intro x hx
  dsimp only
  unfold spatialPencilEnergyDensity
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
  have hp : ContDiff ℝ 2 (fun y => B y + t * u y) :=
    (hB.of_le (by norm_num)).add (contDiff_const.mul (hu.of_le (by norm_num)))
  dsimp only
  rw [mooreDifferential_time_test e he (hη.of_le (by norm_num)) _
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hp.contDiffAt) (hspatial x hx t ht')]
  ring

end OAI.Analysis.PDE.Green
end
end WrapFile0454

noncomputable section WrapFile0456
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_set_fibers {n s : ℕ} {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)}
    (hS : MeasurableSet S) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hf : IntegrableOn f S) :
    (∫ x in S, f x) = ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s,
      ∫ y in (fiberEmbedding n s z) ⁻¹' S, f (fiberEmbedding n s z y) := by
  rw [← integral_indicator hS,
    integral_fiberEmbedding ((integrable_indicator_iff hS).2 hf)]
  apply integral_congr_ae
  filter_upwards [] with z
  have hz : Continuous (fun y => fiberEmbedding n s z y) :=
    (continuous_fiberEmbedding n s).comp (continuous_const.prodMk continuous_id)
  rw [← integral_indicator (hS.preimage hz.measurable)]
  apply integral_congr_ae
  filter_upwards [] with y
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_set_time_weight {n s : ℕ} {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)}
    (hS : MeasurableSet S) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (ρ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ)
    (hf : IntegrableOn (fun x => ρ (timeProjection n s x) * f x) S) :
    (∫ x in S, ρ (timeProjection n s x) * f x) =
      ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ρ z *
        ∫ y in (fiberEmbedding n s z) ⁻¹' S, f (fiberEmbedding n s z y) := by
  rw [integral_set_fibers hS hf]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [timeProjection_fiberEmbedding]
  rw [integral_const_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def setFiberDeterminantEnergy {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in (fiberEmbedding n s z) ⁻¹' S,
    spatialPencilEnergyDensity e B u (fiberEmbedding n s z y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def setFiberDeterminantDifference {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in (fiberEmbedding n s z) ⁻¹' S,
    OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun x => B x + u x) (fiberEmbedding n s z y)) -
      OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B (fiberEmbedding n s z y))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellFiberDeterminantEnergy_weak_laplacian {n s m : ℕ}
    (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B)
    (hη : ContDiff ℝ 3 η)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0)
    (hspatial : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef)
    (hface : ∀ t : ℝ, CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (timeProjection n s x)))) :
    (∫ z, Laplacian.laplacian η z * setFiberDeterminantEnergy e
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) B u z) =
    ∫ z, η z * setFiberDeterminantDifference e
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) B u z := by
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hS : MeasurableSet ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    (isClosed_Icc.preimage (euclideanCoordinates c).continuous).measurableSet.inter
      (isOpen_lt hr.continuous continuous_const).measurableSet
  have hden := continuous_spatialPencilEnergyDensity e hB hu
  have hΔ := continuous_time_laplacian e he hη
  have hd1 : Continuous (fun x => OAI.OLinearAlgebra.Moore.mooreDet (n + 1)
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)) := by
    simpa only using! (OAI.OLinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp
      (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e (hB.add hu))
  have hd0 : Continuous (fun x => OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
    simpa only using! (OAI.OLinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp
      (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB)
  have hi1 := OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
    ((hΔ.comp (timeProjection n s).continuous).mul hden)
  have hi2 : IntegrableOn (fun x => η (timeProjection n s x) *
      (OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      ((hη.continuous.comp (timeProjection n s).continuous).mul (hd1.sub hd0))
  unfold setFiberDeterminantEnergy setFiberDeterminantDifference
  rw [← integral_set_time_weight hS _ hi1, ← integral_set_time_weight hS _ hi2]
  exact determinant_energy_weak_time_laplacian_cell e he c a b hab hr hu hB hη
    hrne huz hcommon hspatial hface

end OAI.Analysis.PDE.Green
end
end WrapFile0456

noncomputable section WrapFile0458
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def combinedEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) : ℝ :=
  -u x * (A x 0 0).re + lam⁻¹ * spatialPencilEnergyDensity e B u x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def setFiberCombinedEnergy {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s))
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in (fiberEmbedding n s z) ⁻¹' S, combinedEnergyDensity e lam A B u (fiberEmbedding n s z y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_quaternion_real : Continuous (fun q : Quaternion ℝ => q.re) := by
  let L : Quaternion ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.continuous_of_finiteDimensional

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_current_mass {n s : ℕ}
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : Continuous A) : Continuous (fun x => (A x 0 0).re) := by
  apply continuous_quaternion_real.comp
  exact (continuous_apply 0).comp ((continuous_apply 0).comp hA)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_current_pairing {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : Continuous A) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hu : ContDiff ℝ 3 u) :
    Continuous (fun x => OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)) := by
  have hH := OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu
  change Continuous (fun x => (∑ i, ∑ j, A x i j * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x j i).re)
  apply continuous_quaternion_real.comp
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_combinedEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : Continuous A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u) :
    Continuous (combinedEnergyDensity e lam A B u) :=
  (hu.continuous.neg.mul (continuous_current_mass hA)).add
    (continuous_const.mul (continuous_spatialPencilEnergyDensity e hB hu))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatial_hessian_segment_posSemidef {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (h0 : (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x).submatrix Fin.succ Fin.succ)).PosSemidef)
    (h1 : (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
      Fin.succ Fin.succ)).PosSemidef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
      Fin.succ Fin.succ)).PosSemidef := by
  have h := OAI.Analysis.PDE.Energy.hessian_segment e hB hu t x
  simp only [smul_eq_mul] at h
  rw [h]
  change (OAI.OLinearAlgebra.Moore.complexify (t • (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
    Fin.succ Fin.succ + (1 - t) • (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x).submatrix Fin.succ Fin.succ)).PosSemidef
  rw [OAI.OLinearAlgebra.Moore.complexify_add, OAI.OLinearAlgebra.Moore.complexify_real_smul, OAI.OLinearAlgebra.Moore.complexify_real_smul]
  exact (h1.smul ht.1).add (h0.smul (sub_nonneg.mpr ht.2))

end OAI.Analysis.PDE.Green
end
end WrapFile0458

noncomputable section WrapFile0459
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_quaternionHessian_infty {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hH : ContDiff ℝ ∞ (OAI.Analysis.PDE.Dirichlet.realHessian ψ) := by
    apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (OAI.Analysis.Calculus.Quaternion.hessianCLM e).contDiff.comp hH

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_spatialPencilEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (spatialPencilEnergyDensity e B u) := by
  have hBH := contDiff_quaternionHessian_infty e hB
  have huH := contDiff_quaternionHessian_infty e hu
  have hmat : ContDiff ℝ ∞ (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1) :=
    (hBH.comp contDiff_fst).add (contDiff_snd.smul (huH.comp contDiff_fst))
  have hsub : ContDiff ℝ ∞ (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1).submatrix
        Fin.succ Fin.succ) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    exact (contDiff_apply_apply ℝ i.succ j.succ).comp hmat
  let f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ → ℝ := fun p =>
    OAI.OLinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1).submatrix
      Fin.succ Fin.succ)
  have hf : ContDiff ℝ ∞ f := by
    simpa only [f] using! (OAI.OLinearAlgebra.Moore.contDiff_mooreDet n ∞).comp hsub
  have hI : ContDiff ℝ ∞ (fun x => ∫ t in Ioc (0 : ℝ) 1, f (x, t)) := by
    apply contDiffOn_univ.mp
    exact contDiffOn_compact_setIntegral volume isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self isCompact_Icc.measure_lt_top isOpen_univ isOpen_univ
      f hf.contDiffOn (by intros; trivial)
  have he : spatialPencilEnergyDensity e B u =
      (fun x => u x * ∫ t in Ioc (0 : ℝ) 1, f (x, t)) := by
    funext x
    simp only [spatialPencilEnergyDensity, f,
      quaternionHessian_add_mul e (hB.of_le (by simp)) (hu.of_le (by simp)),
      intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  rw [he]
  exact hu.mul hI

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_quaternion_real (k : ℕ∞ω) :
    ContDiff ℝ k (fun q : Quaternion ℝ => q.re) := by
  let L : Quaternion ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_combinedEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (combinedEnergyDensity e lam A B u) := by
  have hmass : ContDiff ℝ ∞ (fun x => (A x 0 0).re) :=
    (contDiff_quaternion_real ∞).comp ((contDiff_apply_apply ℝ 0 0).comp hA)
  exact (hu.neg.mul hmass).add (contDiff_const.mul (contDiff_spatialPencilEnergyDensity e hB hu))

end OAI.Analysis.PDE.Green
end
end WrapFile0459

noncomputable section WrapFile0677
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem real_operator_first_green_cell
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleCellFaces c a b r
      (fun i x => u x * realFlux (fun j => EuclideanSpace.single j 1) K v i x)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
    -(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, ∑ j, K i j x * fderiv ℝ u x (EuclideanSpace.single i 1) *
        fderiv ℝ v x (EuclideanSpace.single j 1)) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hF := contDiff_realFlux d K hK hv
  have hQ : IntegrableOn (fun x => ∑ i, fderiv ℝ u x (d i) * realFlux d K v i x)
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (continuous_finsetSum _
      (fun i _ => (continuous_directional hu (d i)).mul (hF i).continuous))
  have hO : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (realFlux d K v i) x (d i))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (hF i) (d i))))
  have he := integral_divergence_euclidean_cell_zero c a b hab
    (fun i x => u x * realFlux d K v i x) (fun i => hu.mul (hF i)) hr hrne
    (fun x hx => by simp only [huz x hx, zero_mul, mul_zero, Finset.sum_const_zero]) hface
  change (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (fun y => u y * realFlux d K v i y) x (d i)) = 0 at he
  simp_rw [weightedFlux_divergence d _ hF hu] at he
  rw [integral_add hQ hO] at he
  have hquad (x : EuclideanSpace ℝ ι) :
      (∑ i, fderiv ℝ u x (d i) * realFlux d K v i x) =
        ∑ i, ∑ j, K i j x * fderiv ℝ u x (d i) * fderiv ℝ v x (d j) := by
    simp only [realFlux, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hquad, realFlux_divergence d K hK hv hdiv] at he
  exact eq_neg_of_add_eq_zero_right he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_current_first_green_cell {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleCellFaces c a b r (fun p x => u x *
      realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) v p x)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    -(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have h := real_operator_first_green_cell c a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hd hrne huz hface
  have hform (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian v x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian v x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hv.contDiffAt)
  simpa only [hform, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.realGradient, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h

end OAI.Analysis.PDE.Green
end
end WrapFile0677

noncomputable section WrapFile0678
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_first_green_cell {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleCellFaces c a b r (fun p x => u x * realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) v p x)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    -(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_first_green_cell e c a b hab hA
    (fun x j => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt j)
    hu hv hr hrne huz hface
  simpa only [OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt)] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_energy_cell {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleCellFaces c a b r (fun p x => u x * realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u p x)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, (-u x) *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
  have h := moore_cofactor_first_green_cell e c a b hab hψ (hu.of_le (by norm_num))
    hu hr hrne huz hface
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient u x q) =
      (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
    simp_rw [mul_assoc]
    exact realCoefficients_quadratic _ e (OAI.Analysis.PDE.Dirichlet.realGradient u x)
  simp_rw [he] at h
  simp_rw [neg_mul]
  rw [integral_neg, h, neg_neg]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_energy_cell_nonneg {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleCellFaces c a b r (fun p x => u x * realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u p x))
    (hpos : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)).PosSemidef) :
    0 ≤ ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, (-u x) *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  rw [moore_cofactor_energy_cell e c a b hab hψ hu hr hrne huz hface]
  apply setIntegral_nonneg
    ((isClosed_Icc.preimage (euclideanCoordinates c).continuous).measurableSet.inter
      (isOpen_lt hr.continuous continuous_const).measurableSet)
  intro x hx
  exact (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff (OAI.OLinearAlgebra.Moore.mooreCofactor_isHermitian n _)).mp
    (OAI.OLinearAlgebra.Moore.mooreCofactor_posSemidef _ (hpos x hx)) _

end OAI.Analysis.PDE.Green
end
end WrapFile0678

noncomputable section WrapFile0679
noncomputable section
namespace OAI.Analysis.PDE.Energy

open Set Matrix MeasureTheory OAI.Analysis.Calculus.Quaternion
  OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cofactor_background_bound_cell {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {B r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : OAI.Analysis.PDE.Green.CompatibleCellFaces c a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)) p q) u p x))
    (hpos : ∀ x ∈ (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)).PosSemidef) :
    cofactorBackgroundMass e ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) B u ≤
      (n : ℝ) * determinantMass e ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0})
        (fun y => B y + u y) u := by
  let A := OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y)
  have hb := (OAI.Analysis.PDE.Green.isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hXi := continuous_integrableOn_bounded hb (continuous_mass_integrand e (hB.add hu) hu.continuous)
  have hYi := continuous_integrableOn_bounded hb (continuous_background_integrand e hB hu)
  have hp (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) =
        (n : ℝ) * ((-u x) * OAI.OLinearAlgebra.Moore.mooreDet n (A x)) -
          (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) := by
    have he : OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) +
        OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) = (n : ℝ) * OAI.OLinearAlgebra.Moore.mooreDet n (A x) := by
      rw [← OAI.OLinearAlgebra.Moore.mooreDifferential_add,
        ← hessian_sum e (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) x]
      exact OAI.OLinearAlgebra.Moore.mooreDifferential_self n (A x)
    linear_combination (-u x) * he
  have hg := OAI.Analysis.PDE.Green.moore_cofactor_energy_cell_nonneg e c a b hab (hB.add hu)
    (hu.of_le (by norm_num)) hr hrne huz hface hpos
  change 0 ≤ ∫ x in (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
    (-u x) * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) at hg
  simp_rw [hp] at hg
  rw [integral_sub (hXi.const_mul _) hYi, integral_const_mul] at hg
  exact sub_nonneg.mp hg

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem determinant_energy_comparison_of_background_bound {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s)}
    (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hu0 : ∀ x ∈ S, u x ≤ 0)
    (hpos : ∀ x ∈ S, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)).PosSemidef)
    (hrank : ∀ x ∈ S, ∃ w : Fin (n + 2) → Quaternion ℝ, OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w)
    (hbound : cofactorBackgroundMass e S B u ≤ ((n : ℝ) + 2) *
      determinantMass e S (fun y => B y + u y) u) :
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * determinantMass e S (fun y => B y + u y) u ≤
      determinantMass e S (fun y => B y + u y) u + determinantSegmentEnergy e S B u ∧
    determinantMass e S (fun y => B y + u y) u + determinantSegmentEnergy e S B u ≤
      determinantMass e S (fun y => B y + u y) u := by
  let X := determinantMass e S (fun y => B y + u y) u
  let Y := cofactorBackgroundMass e S B u
  have hX : 0 ≤ X := by
    apply setIntegral_nonneg hS
    intro x hx
    exact mul_nonneg (neg_nonneg.mpr (hu0 x hx))
      (OAI.OLinearAlgebra.Moore.mooreDet_nonneg_of_complexify_posSemidef _ (hpos x hx))
  have hY : 0 ≤ Y := by
    apply setIntegral_nonneg hS
    intro x hx
    obtain ⟨w, hw⟩ := hrank x hx
    rw [hw]
    exact mul_nonneg (neg_nonneg.mpr (hu0 x hx))
      (OAI.OLinearAlgebra.Moore.mooreDifferential_outer_nonneg _ w (hpos x hx))
  have hdim : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  have hc := segment_energy_comparison (n + 1) hX hY (by rw [hdim]; exact hbound)
  dsimp only at hc
  rw [integral_segment] at hc
  have hn : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hn] at hc
  change _ ≤ X + determinantSegmentEnergy e S B u ∧ determinantMass e S (fun y => B y + u y) u +
    determinantSegmentEnergy e S B u ≤ X
  rw [determinant_segment_energy_formula e hS hb hB hu hrank]
  have hn3 : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
  have hn2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  rw [hn3, hn2] at hc
  simpa only [X, Y] using hc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_determinant_energy_comparison_cell {n s m : ℕ}
    (e : Fin s → Quaternion ℝ)
    (c : (Fin (n + 2) × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {B r u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : OAI.Analysis.PDE.Green.CompatibleCellFaces c a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)) p q) u p x))
    (hu0 : ∀ x ∈ (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x ≤ 0)
    (hpos : ∀ x ∈ (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)).PosSemidef)
    (hrank : ∀ x ∈ (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∃ w : Fin (n + 2) → Quaternion ℝ, OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w)
    {lam : ℝ} (hlam : 0 < lam)
    (heq : ∀ x ∈ (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) = lam * μ x) :
    let S := (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}
    let X₀ := ∫ x in S, (-u x) * μ x
    let E := determinantSegmentEnergy e S B u / lam
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ X₀ + E ∧ X₀ + E ≤ X₀ := by
  have hb := (OAI.Analysis.PDE.Green.isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hS : MeasurableSet ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    (isClosed_Icc.preimage (OAI.Analysis.PDE.Green.euclideanCoordinates c).continuous).measurableSet.inter
      (isOpen_lt hr.continuous continuous_const).measurableSet
  have hbound := cofactor_background_bound_cell e c a b hab hB hu hr hrne huz hface hpos
  have h := determinant_energy_comparison_of_background_bound e hS hb hB hu hu0 hpos hrank
    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hbound)
  rw [determinantMass_of_equation e hS _ _ _ lam heq] at h
  exact scaled_energy_comparison hlam h

end OAI.Analysis.PDE.Energy
end
end WrapFile0679

noncomputable section WrapFile1223
open Set MeasureTheory
open scoped ContDiff Manifold
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_test_decomposition {ι : Type*}
    (U : ι→Set (CellCoordinates m)) (hU : ∀ i, IsOpen (U i))
    (φ : CellCoordinates m→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hcover : tsupport φ ⊆ ⋃ i, U i) :
    ∃ s : Finset ι, ∃ ψ : s→CellCoordinates m→ℝ,
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i)⊆U i) ∧
      φ=fun x ↦ ∑ i, ψ i x := by
  classical
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U hU hcover
  have hcover' : tsupport φ ⊆ ⋃ i:s, U i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hi,hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,CellCoordinates m)) (isClosed_tsupport φ) (fun i:s ↦ U i) (fun i ↦ hU i) hcover'
  let ψ : s→CellCoordinates m→ℝ := fun i x ↦ ρ i x*φ x
  refine ⟨s,ψ,?_,?_⟩
  · intro i
    have hi : ContDiff ℝ ∞ (ρ i) := contMDiff_iff_contDiff.mp (ρ i).contMDiff
    exact ⟨hi.mul hφ,hc.mul_left,(tsupport_mul_subset_left).trans (hρ i)⟩
  · funext x
    change φ x=∑ i:s, ρ i x*φ x
    rw [← Finset.sum_mul]
    by_cases hx : φ x=0
    · simp only [hx,mul_zero]
    · have hsum := ρ.sum_eq_one (subset_tsupport φ hx)
      rw [finsum_eq_sum_of_fintype] at hsum
      rw [hsum,one_mul]

end OAI.Analysis.PDE.Variational
end
end WrapFile1223
