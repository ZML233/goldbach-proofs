import Mathlib.LinearAlgebra.Basis.Prod
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part087
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part091

noncomputable section WrapFile0844
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.PDE.Concentration
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def dropFourthLinear (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 where
  toFun x := WithLp.toLp 2 (fun i => x (i.1, i.2.castSucc))
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def dropFourth (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 :=
  (dropFourthLinear m).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def insertFourthLinear (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 where
  toFun x := WithLp.toLp 2 (fun i => Fin.lastCases 0 (fun a => x (i.1, a)) i.2)
  map_add' x y := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => x (i, b) + y (i, b)) a =
      Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => x (i, b)) a +
        Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => y (i, b)) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
  map_smul' c x := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => c * x (i, b)) a =
      c * Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => x (i, b)) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def insertFourth (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 :=
  (insertFourthLinear m).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem dropFourth_apply (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (i : Fin m) (a : Fin 3) :
    dropFourth m x (i, a) = x (i, a.castSucc) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem insertFourth_castSucc (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) (i : Fin m) (a : Fin 3) :
    insertFourth m x (i, a.castSucc) = x (i, a) := by
  change Fin.lastCases 0 (fun a => x (i, a)) a.castSucc = x (i, a)
  exact Fin.lastCases_castSucc a

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem insertFourth_last (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) (i : Fin m) :
    insertFourth m x (i, Fin.last 3) = 0 := by
  change Fin.lastCases (motive := fun _ => ℝ) 0 (fun a => x (i, a)) (Fin.last 3) = 0
  exact Fin.lastCases_last

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem dropFourth_insertFourth (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) :
    dropFourth m (insertFourth m x) = x := by ext ⟨i, a⟩; simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem dropFourth_coordinate_castSucc (m : ℕ) (i : Fin m) (a : Fin 3) :
    dropFourth m (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, a.castSucc)) = OAI.Analysis.PDE.Dirichlet.coordinateVector (i, a) := by
  ext ⟨j, b⟩
  simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem dropFourth_coordinate_last (m : ℕ) (i : Fin m) :
    dropFourth m (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, Fin.last 3)) = 0 := by
  ext ⟨j, b⟩
  simp only [dropFourth_apply, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply, Prod.mk.injEq,
    Fin.castSucc_ne_last, and_false, ite_false, PiLp.zero_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem fourSlots_castSucc (a : Fin 3) : OAI.Analysis.Calculus.Quaternion.fourSlots a.castSucc = OAI.Analysis.Calculus.Quaternion.threeSlots a := by
  fin_cases a <;> rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_dropFourth {m : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 → ℝ}
    (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => f (dropFourth m y)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots f (dropFourth m x) := by
  apply Matrix.ext
  intro i j
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian,
    OAI.Analysis.PDE.Green.second_fderiv_comp_linear (dropFourth m) hf]
  rw [Fin.sum_univ_castSucc]
  simp only [dropFourth_coordinate_last, map_zero, zero_apply,
    zero_smul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Fin.sum_univ_castSucc]
  simp only [dropFourth_coordinate_last, map_zero, zero_smul, add_zero,
    dropFourth_coordinate_castSucc, fourSlots_castSucc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_dropFourth_at {m : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4} (hf : ContDiffAt ℝ 2 f (dropFourth m x)) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => f (dropFourth m y)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots f (dropFourth m x) := by
  obtain ⟨g, hg, heq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hf
  have heq' := heq.comp_tendsto (dropFourth m).continuous.continuousAt
  change (fun y => g (dropFourth m y)) =ᶠ[𝓝 x] (fun y => f (dropFourth m y)) at heq'
  rw [← OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots heq', quaternionHessian_dropFourth hg,
    OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots heq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_insertFourth_of_independent {m : ℕ}
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ} (hu : ContDiff ℝ 2 u)
    (hind : ∀ x, u x = u (insertFourth m (dropFourth m x))) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun z => u (insertFourth m z)) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (insertFourth m y) := by
  have hf : ContDiff ℝ 2 (fun z => u (insertFourth m z)) := hu.comp (insertFourth m).contDiff
  have hfun : (fun x => u (insertFourth m (dropFourth m x))) = u :=
    funext (fun x => (hind x).symm)
  have he := quaternionHessian_dropFourth hf (insertFourth m y)
  simp only [dropFourth_insertFourth] at he
  rw [hfun] at he
  exact he.symm

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0844

noncomputable section WrapFile0845
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Concentration

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fourthCoordinatesLinear (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →ₗ[ℝ] (Fin m → ℝ) where
  toFun x i := x (i, Fin.last 3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fourthCoordinates (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →L[ℝ] (Fin m → ℝ) :=
  (fourthCoordinatesLinear m).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fourthInjectionLinear (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 where
  toFun d := WithLp.toLp 2 (fun i => Fin.lastCases (d i.1) (fun _ => 0) i.2)
  map_add' d e := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) (d i + e i) (fun _ => 0) a =
      Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) a +
        Fin.lastCases (motive := fun _ => ℝ) (e i) (fun _ => 0) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
  map_smul' c d := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) (c * d i) (fun _ => 0) a =
      c * Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fourthInjection (m : ℕ) : (Fin m → ℝ) →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 :=
  (fourthInjectionLinear m).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem fourthCoordinates_apply (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (i : Fin m) :
    fourthCoordinates m x i = x (i, Fin.last 3) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem fourthInjection_last (m : ℕ) (d : Fin m → ℝ) (i : Fin m) :
    fourthInjection m d (i, Fin.last 3) = d i := by
  change Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) (Fin.last 3) = d i
  exact Fin.lastCases_last

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem fourthInjection_castSucc (m : ℕ) (d : Fin m → ℝ) (i : Fin m) (a : Fin 3) :
    fourthInjection m d (i, a.castSucc) = 0 := by
  change Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) a.castSucc = 0
  exact Fin.lastCases_castSucc a

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem dropFourth_fourthInjection (m : ℕ) (d : Fin m → ℝ) :
    dropFourth m (fourthInjection m d) = 0 := by ext ⟨i,a⟩; simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem fourthCoordinates_insertFourth (m : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) :
    fourthCoordinates m (insertFourth m y) = 0 := by
  ext i
  exact insertFourth_last m y i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem fourthCoordinates_fourthInjection (m : ℕ) (d : Fin m → ℝ) :
    fourthCoordinates m (fourthInjection m d) = d := by
  ext i
  exact fourthInjection_last m d i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem insertFourth_dropFourth_add (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) :
    insertFourth m (dropFourth m x) + fourthInjection m (fourthCoordinates m x) = x := by
  ext ⟨i,a⟩
  refine Fin.lastCases ?_ (fun a => ?_) a <;>
    simp only [PiLp.add_apply, insertFourth_last, fourthInjection_last,
      fourthCoordinates_apply, zero_add, insertFourth_castSucc, fourthInjection_castSucc,
      dropFourth_apply, add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fourthSplit (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 × (Fin m → ℝ) where
  toFun x := (dropFourth m x, fourthCoordinates m x)
  invFun p := insertFourth m p.1 + fourthInjection m p.2
  left_inv := insertFourth_dropFourth_add m
  right_inv p := by
    apply Prod.ext
    · simp only [map_add, dropFourth_insertFourth, dropFourth_fourthInjection, add_zero]
    · simp only [map_add, fourthCoordinates_insertFourth, fourthCoordinates_fourthInjection, zero_add]
  map_add' x y := by simp
  map_smul' c x := by simp
  continuous_toFun := (dropFourth m).continuous.prodMk (fourthCoordinates m).continuous
  continuous_invFun := ((insertFourth m).continuous.comp continuous_fst).add
    ((fourthInjection m).continuous.comp continuous_snd)

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def paddedLatticeSplit (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] (P × (Fin m → ℝ)) × V :=
  (fourthSplit m).trans ((e.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin m → ℝ))).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ P V (Fin m → ℝ)).trans
    (((ContinuousLinearEquiv.refl ℝ P).prodCongr
      (ContinuousLinearEquiv.prodComm ℝ V (Fin m → ℝ))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ P (Fin m → ℝ) V).symm)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedLatticeSplit_apply (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) :
    paddedLatticeSplit e x = (((e (dropFourth m x)).1, fourthCoordinates m x),
      (e (dropFourth m x)).2) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedLatticeSplit_symm (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V)
    (p : P) (d : Fin m → ℝ) (v : V) :
    (paddedLatticeSplit e).symm ((p,d),v) =
      insertFourth m (e.symm (p,v)) + fourthInjection m d := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def paddedLatticeBasis (b : Basis ι ℝ P) : Basis (ι ⊕ Fin m) ℝ (P × (Fin m → ℝ)) :=
  b.prod (Pi.basisFun ℝ (Fin m))

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_dropFourth {W : Type*} (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V)
    (b : Basis ι ℝ P) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 → W} (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (paddedLatticeSplit (m := m) (P := P) (V := V) e) (paddedLatticeBasis (m := m) b)
      (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 => f (dropFourth m x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  rcases i with i | i
  · have hper := hf (dropFourth m x) ⟨b i, Submodule.subset_span (mem_range_self i)⟩
    have he : e.symm ((e (dropFourth m x)).1 + b i, (e (dropFourth m x)).2) =
        dropFourth m x + e.symm (b i, 0) := by
      apply e.injective
      simp only [ContinuousLinearEquiv.apply_symm_apply, map_add]
      apply Prod.ext <;> simp
    rw [he] at hper
    simpa only [paddedLatticeBasis, Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      paddedLatticeSplit_symm, map_add, dropFourth_insertFourth,
      dropFourth_fourthInjection, add_zero] using hper
  · simp only [paddedLatticeBasis, Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
      paddedLatticeSplit_symm, map_add, dropFourth_fourthInjection, add_zero, Prod.mk_zero_zero, map_zero]

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0845

noncomputable section WrapFile0855
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def paddedPhysicalSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 ≃L[ℝ]
    ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) × (Option (Fin d) → ℂ) :=
  paddedLatticeSplit (OAI.Analysis.PDE.Concentration.physicalSpatialSplit d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def paddedPhysicalDefining (d : ℕ) (a : ℝ) (τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) : ℝ :=
  OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (paddedPhysicalSplit d x).2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalDefining_eq (d : ℕ) (a : ℝ) (τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :
    paddedPhysicalDefining d a τ x = OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ (dropFourth (d + 1) x) := by
  simp only [paddedPhysicalDefining, paddedPhysicalSplit, paddedLatticeSplit_apply,
    OAI.Analysis.PDE.Concentration.physicalSpatialSplit_snd, OAI.Analysis.PDE.Concentration.spatialDefiningFunction, Function.comp_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def paddedPhysicalTransport (d : ℕ) (a : ℝ) (τ₀ τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 :=
  (paddedPhysicalSplit d).symm ((paddedPhysicalSplit d x).1,
    physicalFiberTransport a τ₀ τ (paddedPhysicalSplit d x).2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalTransport_split (d : ℕ) (a : ℝ) (τ₀ τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :
    paddedPhysicalSplit d (paddedPhysicalTransport d a τ₀ τ x) =
      ((paddedPhysicalSplit d x).1, physicalFiberTransport a τ₀ τ (paddedPhysicalSplit d x).2) :=
  (paddedPhysicalSplit d).apply_symm_apply _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalTransport_defining (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    paddedPhysicalDefining d a τ (paddedPhysicalTransport d a τ₀ τ x) =
      paddedPhysicalDefining d a τ₀ x := by
  simpa only [paddedPhysicalDefining, paddedPhysicalTransport_split] using
    physicalFiberTransport_defining a τ₀ τ ha ht hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalTransport_inverse (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    paddedPhysicalTransport d a τ τ₀ (paddedPhysicalTransport d a τ₀ τ x) = x := by
  apply (paddedPhysicalSplit d).injective
  rw [paddedPhysicalTransport_split, paddedPhysicalTransport_split,
    physicalFiberTransport_inverse a τ₀ τ ha ht₀ ht hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalTransport_self (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) : paddedPhysicalTransport d a τ τ x = x := by
  apply (paddedPhysicalSplit d).injective
  rw [paddedPhysicalTransport_split, physicalFiberTransport_self a τ ha ht hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_paddedPhysicalTransport_joint (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      paddedPhysicalTransport d a τ₀ p.1 p.2) (τ,x) := by
  have hp : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (p.1, (paddedPhysicalSplit d p.2).2)) := by fun_prop
  have hq := (contDiffAt_physicalFiberTransport_joint a τ₀ τ ha ht₀ hx).comp (τ,x) hp.contDiffAt
  have hr : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (paddedPhysicalSplit d p.2).1) := by fun_prop
  exact (paddedPhysicalSplit d).symm.contDiff.contDiffAt.comp (τ,x) (hr.contDiffAt.prodMk hq)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_paddedPhysicalTransport_reverse_joint (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      paddedPhysicalTransport d a p.1 τ₀ p.2) (τ,x) := by
  have hp : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (p.1, (paddedPhysicalSplit d p.2).2)) := by fun_prop
  have hq := (contDiffAt_physicalFiberTransport_reverse_joint a τ₀ τ ha ht hx).comp (τ,x) hp.contDiffAt
  have hr : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (paddedPhysicalSplit d p.2).1) := by fun_prop
  exact (paddedPhysicalSplit d).symm.contDiff.contDiffAt.comp (τ,x) (hr.contDiffAt.prodMk hq)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0855

noncomputable section WrapFile0846
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped ContDiff ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_translate {E P V W ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → W}
    (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) (c : E) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (c + x)) := by
  intro x l
  have he : c + e.symm ((e x).1 + (l : P), (e x).2) =
      e.symm ((e (c + x)).1 + (l : P), (e (c + x)).2) := by
    apply e.injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add, Prod.snd_add]
    apply Prod.ext <;> simp [add_assoc]
  simpa only [he] using hf (c + x) l

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dirichlet_translation_invariance {m : ℕ} (hm : 1 ≤ m)
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r B F u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hBper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b B)
    (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hupos : ∀ x, r x < 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B y + u y) x)).PosDef)
    (heq : ∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet m
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B y + u y) x) = F x)
    (hzero : ∀ x, r x = 0 → u x = 0)
    (c : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)
    (hrc : ∀ x, r (c + x) = r x) (hBc : ∀ x, B (c + x) = B x)
    (hFc : ∀ x, F (c + x) = F x) :
    ∀ x, r x ≤ 0 → u (c + x) = u x := by
  let v := fun x => B x + u x
  have hv : ContDiff ℝ 2 v := hB.add hu
  have hvc : ContDiff ℝ 2 (fun x => v (c + x)) := hv.comp (contDiff_const.add contDiff_id)
  have hpv : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b v := hBper.add huper
  have hpositive : ∀ x, r x < 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => v (c + y)) x)).PosDef := by
    intro x hx
    rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_translation]
    exact hupos _ (by simpa only [hrc] using hx)
  have hdet : ∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet m
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => v (c + y)) x) =
        OAI.OLinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x) := by
    intro x hx
    rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_translation, heq _ (by simpa only [hrc] using hx), heq _ hx, hFc]
  have hbd : ∀ x, r x = 0 → v (c + x) = v x := by
    intro x hx
    simp only [v, hBc, hzero x hx, hzero (c + x) (by simpa only [hrc] using hx)]
  have huniq := OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_uniqueness_continuous_lattice hm e b hC
    hvc.contDiffOn hv.contDiffOn hr hvc.continuous.continuousOn hv.continuous.continuousOn
    hbounded hrper (latticePeriodic_translate e b hpv c) hpv hrpos hpositive hupos hdet hbd
  intro x hx
  have he := huniq x hx
  simpa only [v, hBc, add_right_inj] using he

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0846

noncomputable section WrapFile0847
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped ContDiff ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure PeriodicQuaternionicData {m s : ℕ} (slots : Fin s → Quaternion ℝ)
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  dimension : 1 ≤ m
  defining : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  background : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  density : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  transverse : Set V
  compact : IsCompact transverse
  bounded : ∀ x, defining x ≤ 0 → (e x).2 ∈ transverse
  defining_smooth : ContDiff ℝ ∞ defining
  background_smooth : ContDiff ℝ ∞ background
  density_smooth : ContDiff ℝ ∞ density
  defining_periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b defining
  background_periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b background
  density_periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b density
  regular : ∀ x, defining x = 0 → fderiv ℝ defining x ≠ 0
  defining_positive : ∀ x, defining x ≤ 0 →
    (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots defining x)).PosDef
  background_nonnegative : ∀ x, defining x ≤ 0 →
    (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots background x)).PosSemidef
  background_degenerate : ∀ x, defining x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots background x) = 0
  density_positive : ∀ x, defining x ≤ 0 → 0 < density x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure PeriodicQuaternionicSolution {m s : ℕ} {slots : Fin s → Quaternion ℝ}
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (D : PeriodicQuaternionicData slots e b) where
  u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  smooth : ContDiff ℝ ∞ u
  periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u
  boundary : ∀ x, D.defining x = 0 → u x = 0
  admissible : ∀ x, D.defining x < 0 →
    (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun y => D.background y + u y) x)).PosDef
  equation : ∀ x, D.defining x < 0 →
    OAI.OLinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun y => D.background y + u y) x) = D.density x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def FourSlotDirichletExistence : Prop :=
  ∀ (m : ℕ) (P V ι : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [Fintype ι]
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b), Nonempty (PeriodicQuaternionicSolution D)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.nonpositive {m : ℕ}
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b} (S : PeriodicQuaternionicSolution D) :
    ∀ x, D.defining x ≤ 0 → S.u x ≤ 0 := by
  have hc := OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_comparison_continuous_lattice D.dimension e b D.compact
    ((D.background_smooth.add S.smooth).of_le (by simp)).contDiffOn
    (D.background_smooth.of_le (by simp)).contDiffOn (D.defining_smooth.of_le (by simp))
    (D.background_smooth.continuous.add S.smooth.continuous).continuousOn
    D.background_smooth.continuous.continuousOn D.bounded D.defining_periodic
    (D.background_periodic.add S.periodic) D.background_periodic
    (fun x hx => D.defining_positive x hx.le) S.admissible
    (fun x hx => by rw [S.equation x hx, D.background_degenerate x hx.le]; exact (D.density_positive x hx.le).le)
    (fun x hx => by simp only [S.boundary x hx, add_zero, le_refl])
  intro x hx
  have h := hc x hx
  linarith

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0847

noncomputable section WrapFile0857
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalTransport_add (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
    (p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) :
    paddedPhysicalTransport d a τ₀ τ (x + (paddedPhysicalSplit d).symm (p,0)) =
      paddedPhysicalTransport d a τ₀ τ x + (paddedPhysicalSplit d).symm (p,0) := by
  apply (paddedPhysicalSplit d).injective
  simp only [paddedPhysicalTransport_split, map_add, ContinuousLinearEquiv.apply_symm_apply,
    Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalTransport_self_germ (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) :
    paddedPhysicalTransport d a τ τ =ᶠ[𝓝 x] id := by
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (hx.trans (show (0 : ℝ) ≤ 1 by norm_num))
  have hp : Continuous (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 => (paddedPhysicalSplit d y).2) :=
    continuous_snd.comp (paddedPhysicalSplit d).continuous
  have hn := hp.continuousAt.preimage_mem_nhds ((OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ).mem_nhds hreg)
  filter_upwards [hn] with y hy
  apply (paddedPhysicalSplit d).injective
  rw [paddedPhysicalTransport_split]
  exact Prod.ext rfl (OAI.Analysis.Calculus.Current.physicalCoordinates_left_inverse a τ _ ha.ne' hy.1 hy.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalTransport_self_fderiv (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) :
    fderiv ℝ (paddedPhysicalTransport d a τ τ) x = ContinuousLinearMap.id ℝ _ := by
  rw [(paddedPhysicalTransport_self_germ d a τ ha ht hx).fderiv_eq, fderiv_id]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalTransport_self_second_fderiv (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) :
    fderiv ℝ (fderiv ℝ (paddedPhysicalTransport d a τ τ)) x = 0 := by
  rw [((paddedPhysicalTransport_self_germ d a τ ha ht hx).fderiv (𝕜 := ℝ)).fderiv_eq]
  have he : fderiv ℝ (id : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) =
      fun _ => ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) := funext (fun _ => fderiv_id)
  rw [he]
  exact (hasFDerivAt_const (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) x).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalTransportJ (d : ℕ) (a : ℝ) (τ₀ : ℂ)
    (p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 :=
  fderiv ℝ (paddedPhysicalTransport d a p.1 τ₀) (paddedPhysicalTransport d a τ₀ p.1 p.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalTransportK (d : ℕ) (a : ℝ) (τ₀ : ℂ)
    (p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 :=
  fderiv ℝ (fderiv ℝ (paddedPhysicalTransport d a p.1 τ₀)) (paddedPhysicalTransport d a τ₀ p.1 p.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalTransportJ_base (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) :
    physicalTransportJ d a τ (τ,x) = ContinuousLinearMap.id ℝ _ := by
  unfold physicalTransportJ
  rw [paddedPhysicalTransport_self d a τ ha ht hx]
  exact paddedPhysicalTransport_self_fderiv d a τ ha ht hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalTransportK_base (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) :
    physicalTransportK d a τ (τ,x) = 0 := by
  unfold physicalTransportK
  rw [paddedPhysicalTransport_self d a τ ha ht hx]
  exact paddedPhysicalTransport_self_second_fderiv d a τ ha ht hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_spatial_fderiv {Z E F : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Z × E → F} {p : Z × E} (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (fun q : Z × E => fderiv ℝ (fun y => f (q.1,y)) q.2) p := by
  have hg : ContDiffAt ℝ ∞ (fun q : (Z × E) × E => f (q.1.1,q.2)) (p,p.2) :=
    hf.comp (p,p.2) ((contDiffAt_fst.comp (p,p.2) contDiffAt_fst).prodMk contDiffAt_snd)
  exact hg.fderiv contDiffAt_snd (by simp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalTransportJ (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    ContDiffAt ℝ ∞ (physicalTransportJ d a τ₀) (τ,x) := by
  have hy : paddedPhysicalDefining d a τ (paddedPhysicalTransport d a τ₀ τ x) ≤ 0 := by
    rwa [paddedPhysicalTransport_defining d a τ₀ τ ha ht hx]
  have hr := contDiffAt_spatial_fderiv
    (contDiffAt_paddedPhysicalTransport_reverse_joint d a τ₀ τ ha ht hy)
  exact hr.comp (τ,x) (contDiffAt_fst.prodMk
    (contDiffAt_paddedPhysicalTransport_joint d a τ₀ τ ha ht₀ hx))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalTransportK (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    ContDiffAt ℝ ∞ (physicalTransportK d a τ₀) (τ,x) := by
  have hy : paddedPhysicalDefining d a τ (paddedPhysicalTransport d a τ₀ τ x) ≤ 0 := by
    rwa [paddedPhysicalTransport_defining d a τ₀ τ ha ht hx]
  have hr := contDiffAt_spatial_fderiv (contDiffAt_spatial_fderiv
    (contDiffAt_paddedPhysicalTransport_reverse_joint d a τ₀ τ ha ht hy))
  exact hr.comp (τ,x) (contDiffAt_fst.prodMk
    (contDiffAt_paddedPhysicalTransport_joint d a τ₀ τ ha ht₀ hx))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalTransport_fderiv_add (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
    (p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) :
    fderiv ℝ (paddedPhysicalTransport d a τ₀ τ) (x + (paddedPhysicalSplit d).symm (p,0)) =
      fderiv ℝ (paddedPhysicalTransport d a τ₀ τ) x := by
  rw [← fderiv_comp_add_right]
  have he := funext (fun y => paddedPhysicalTransport_add d a τ₀ τ y p)
  rw [he, fderiv_add_const]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalTransport_second_fderiv_add (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
    (p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) :
    fderiv ℝ (fderiv ℝ (paddedPhysicalTransport d a τ₀ τ))
        (x + (paddedPhysicalSplit d).symm (p,0)) =
      fderiv ℝ (fderiv ℝ (paddedPhysicalTransport d a τ₀ τ)) x := by
  rw [← fderiv_comp_add_right]
  exact congrArg (fun f => fderiv ℝ f x)
    (funext (fun y => paddedPhysicalTransport_fderiv_add d a τ₀ τ y p))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalTransportJ_add (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
    (p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) :
    physicalTransportJ d a τ₀ (τ, x + (paddedPhysicalSplit d).symm (p,0)) =
      physicalTransportJ d a τ₀ (τ,x) := by
  simp only [physicalTransportJ, paddedPhysicalTransport_add,
    paddedPhysicalTransport_fderiv_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalTransportK_add (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
    (p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) :
    physicalTransportK d a τ₀ (τ, x + (paddedPhysicalSplit d).symm (p,0)) =
      physicalTransportK d a τ₀ (τ,x) := by
  simp only [physicalTransportK, paddedPhysicalTransport_add,
    paddedPhysicalTransport_second_fderiv_add]

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0857

noncomputable section WrapFile0858
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_jointPhysicalRegular (d : ℕ) :
    IsOpen {p : ℂ × (Option (Fin d) → ℂ) | p.2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain p.1} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hY : ContinuousAt (fun q : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalEmbedding q.1 q.2 none) p := by
    exact ((continuous_apply none).comp (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).continuous).continuousAt
  have hD : ContinuousAt (fun q : ℂ × (Option (Fin d) → ℂ) =>
      OAI.Analysis.Calculus.Current.fiberDenominator (OAI.Analysis.Calculus.Current.ratio (OAI.Analysis.Calculus.Current.physicalEmbedding q.1 q.2))) p := by
    have hc : ContDiffAt ℝ ∞ (fun z : OAI.Analysis.Calculus.Current.Index d → ℂ => OAI.Analysis.Calculus.Current.fiberDenominator (OAI.Analysis.Calculus.Current.ratio z))
        (OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2) := by
      have hs : ContDiffAt ℝ ∞ (fun z : OAI.Analysis.Calculus.Current.Index d → ℂ => OAI.Analysis.Calculus.Current.fiberQuadratic (OAI.Analysis.Calculus.Current.ratio z))
          (OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2) := by
        apply ContDiffAt.sum
        intro i _
        exact ((OAI.Analysis.Calculus.Current.contDiffAt_ratio _ hp.1 i).mul (OAI.Analysis.Calculus.Current.contDiffAt_ratio _ hp.1 i)).of_le (by simp)
      exact contDiffAt_const.add (hs.div_const 2)
    exact (hc.comp p (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).contDiffAt).continuousAt
  exact inter_mem (hY.eventually_ne hp.1) (hD.eventually_ne hp.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalFiberTransport_regular {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    {q : Option (Fin d) → ℂ} (hq : q ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ₀) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) => physicalFiberTransport a τ₀ p.1 p.2)
      (τ,q) := by
  have hc := (contDiffAt_physicalCoordinates_joint a τ₀ q hq.1).comp (τ,q)
    (contDiffAt_const.prodMk contDiffAt_snd)
  have hD : OAI.Analysis.Calculus.Current.fiberDenominator (fun i => OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ q (some i)) ≠ 0 := hq.2
  have hcomp := (((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a τ _ hD).restrict_scalars ℝ).of_le (m := ∞) (by simp)).comp
    (τ,q) (contDiffAt_fst.prodMk hc)
  exact hcomp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalFiberTransport_reverse_regular {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    {q : Option (Fin d) → ℂ} (hq : q ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) => physicalFiberTransport a p.1 τ₀ p.2)
      (τ,q) := by
  have hD : OAI.Analysis.Calculus.Current.fiberDenominator (fun i => OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q (some i)) ≠ 0 := hq.2
  have hcomp := (((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse a τ₀ _ hD).restrict_scalars ℝ).of_le (m := ∞) (by simp)).comp
    (τ,q) (contDiffAt_physicalCoordinates_joint a τ q hq.1)
  exact hcomp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_paddedPhysicalTransport_regular (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hx : (paddedPhysicalSplit d x).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ₀) :
    ContDiffAt ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      paddedPhysicalTransport d a τ₀ p.1 p.2) (τ,x) := by
  have hp : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (p.1, (paddedPhysicalSplit d p.2).2)) := by fun_prop
  have hq := (contDiffAt_physicalFiberTransport_regular a τ₀ τ hx).comp (τ,x) hp.contDiffAt
  have hr : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (paddedPhysicalSplit d p.2).1) := by fun_prop
  exact (paddedPhysicalSplit d).symm.contDiff.contDiffAt.comp (τ,x) (hr.contDiffAt.prodMk hq)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_paddedPhysicalTransport_reverse_regular (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hx : (paddedPhysicalSplit d x).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ) :
    ContDiffAt ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      paddedPhysicalTransport d a p.1 τ₀ p.2) (τ,x) := by
  have hp : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (p.1, (paddedPhysicalSplit d p.2).2)) := by fun_prop
  have hq := (contDiffAt_physicalFiberTransport_reverse_regular a τ₀ τ hx).comp (τ,x) hp.contDiffAt
  have hr : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (paddedPhysicalSplit d p.2).1) := by fun_prop
  exact (paddedPhysicalSplit d).symm.contDiff.contDiffAt.comp (τ,x) (hr.contDiffAt.prodMk hq)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def transportRegularDomain (d : ℕ) (a : ℝ) (τ₀ : ℂ) :
    Set (ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :=
  {p | (paddedPhysicalSplit d p.2).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ₀ ∧
    (paddedPhysicalSplit d (paddedPhysicalTransport d a τ₀ p.1 p.2)).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain p.1}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_transportRegularDomain (d : ℕ) (a : ℝ) (τ₀ : ℂ) :
    IsOpen (transportRegularDomain d a τ₀) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hsource : IsOpen {q : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 |
      (paddedPhysicalSplit d q.2).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ₀} :=
    (OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ₀).preimage (by fun_prop)
  have htarget : ContinuousAt (fun q : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (q.1, (paddedPhysicalSplit d (paddedPhysicalTransport d a τ₀ q.1 q.2)).2)) p := by
    exact continuousAt_fst.prodMk
      ((continuous_snd.comp (paddedPhysicalSplit d).continuous).continuousAt.comp
        (contDiffAt_paddedPhysicalTransport_regular d a τ₀ p.1 hp.1).continuousAt)
  exact inter_mem (hsource.mem_nhds hp.1)
    (htarget.preimage_mem_nhds ((isOpen_jointPhysicalRegular d).mem_nhds hp.2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem closedFiber_mem_transportRegularDomain (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    (τ,x) ∈ transportRegularDomain d a τ₀ := by
  constructor
  · exact OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ₀ ha ht₀
      (hx.trans (show (0 : ℝ) ≤ 1 by norm_num))
  · have hy : paddedPhysicalDefining d a τ (paddedPhysicalTransport d a τ₀ τ x) ≤ 0 := by
      rwa [paddedPhysicalTransport_defining d a τ₀ τ ha ht hx]
    exact OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (hy.trans (show (0 : ℝ) ≤ 1 by norm_num))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_physicalTransportJ (d : ℕ) (a : ℝ) (τ₀ : ℂ) :
    ContDiffOn ℝ ∞ (physicalTransportJ d a τ₀) (transportRegularDomain d a τ₀) := by
  intro p hp
  have hr := contDiffAt_spatial_fderiv
    (contDiffAt_paddedPhysicalTransport_reverse_regular d a τ₀ p.1 hp.2)
  exact (hr.comp p (contDiffAt_fst.prodMk
    (contDiffAt_paddedPhysicalTransport_regular d a τ₀ p.1 hp.1))).contDiffWithinAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_physicalTransportK (d : ℕ) (a : ℝ) (τ₀ : ℂ) :
    ContDiffOn ℝ ∞ (physicalTransportK d a τ₀) (transportRegularDomain d a τ₀) := by
  intro p hp
  have hr := contDiffAt_spatial_fderiv (contDiffAt_spatial_fderiv
    (contDiffAt_paddedPhysicalTransport_reverse_regular d a τ₀ p.1 hp.2))
  exact (hr.comp p (contDiffAt_fst.prodMk
    (contDiffAt_paddedPhysicalTransport_regular d a τ₀ p.1 hp.1))).contDiffWithinAt

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0858

noncomputable section WrapFile0848
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Concentration
open scoped ContDiff Topology ComplexOrder

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V} {b : Basis ι ℝ P}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def PeriodicQuaternionicData.padFourth (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b) :
    PeriodicQuaternionicData (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      OAI.Analysis.Calculus.Quaternion.fourSlots (paddedLatticeSplit e) (paddedLatticeBasis (m := m) b) where
  dimension := D.dimension
  defining x := D.defining (dropFourth m x)
  background x := D.background (dropFourth m x)
  density x := D.density (dropFourth m x)
  transverse := D.transverse
  compact := D.compact
  bounded x hx := D.bounded _ hx
  defining_smooth := D.defining_smooth.comp (dropFourth m).contDiff
  background_smooth := D.background_smooth.comp (dropFourth m).contDiff
  density_smooth := D.density_smooth.comp (dropFourth m).contDiff
  defining_periodic := latticePeriodic_dropFourth e b D.defining_periodic
  background_periodic := latticePeriodic_dropFourth e b D.background_periodic
  density_periodic := latticePeriodic_dropFourth e b D.density_periodic
  regular x hx hzero := by
    apply D.regular _ hx
    ext v
    have hz := congrArg (fun L : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →L[ℝ] ℝ => L (insertFourth m v)) hzero
    have hd := fderiv_comp x (D.defining_smooth.differentiable (by simp) _)
      (dropFourth m).differentiableAt
    change fderiv ℝ (fun y => D.defining (dropFourth m y)) x = _ at hd
    rw [hd] at hz
    simpa only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
      dropFourth_insertFourth, zero_apply] using hz
  defining_positive x hx := by
    rw [quaternionHessian_dropFourth (D.defining_smooth.of_le (by simp))]
    exact D.defining_positive _ hx
  background_nonnegative x hx := by
    rw [quaternionHessian_dropFourth (D.background_smooth.of_le (by simp))]
    exact D.background_nonnegative _ hx
  background_degenerate x hx := by
    rw [quaternionHessian_dropFourth (D.background_smooth.of_le (by simp))]
    exact D.background_degenerate _ hx
  density_positive x hx := D.density_positive _ hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.dummy_translation
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth)
    (d : Fin m → ℝ) : ∀ x, D.defining (dropFourth m x) ≤ 0 →
      S.u (fourthInjection m d + x) = S.u x := by
  apply dirichlet_translation_invariance (m := m) (P := P × (Fin m → ℝ))
    (V := V) (ι := ι ⊕ Fin m) D.dimension
    (paddedLatticeSplit e) (paddedLatticeBasis (m := m) b) D.compact
    (D.padFourth.defining_smooth.of_le (by simp))
    (D.padFourth.background_smooth.of_le (by simp)) (S.smooth.of_le (by simp))
    D.padFourth.bounded D.padFourth.defining_periodic D.padFourth.background_periodic S.periodic
    (fun x hx => D.padFourth.defining_positive x hx.le) S.admissible S.equation S.boundary
  all_goals intro x; simp only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, map_add,
    dropFourth_fourthInjection, zero_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.independent_fourth
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (hx : D.defining (dropFourth m x) ≤ 0) :
    S.u x = S.u (insertFourth m (dropFourth m x)) := by
  have he := S.dummy_translation D (fourthCoordinates m x) (insertFourth m (dropFourth m x))
    (by simpa only [dropFourth_insertFourth] using hx)
  rw [add_comm, insertFourth_dropFourth_add] at he
  exact he

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0848

noncomputable section WrapFile0892
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Concentration
open scoped ContDiff Topology ComplexOrder

variable {m : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V} {b : Basis ι ℝ P}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_basis_add {E P V ι W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → W} (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (i : ι) (x : E) : f (x + e.symm (b i,0)) = f x := by
  have h := hf x ⟨b i, Submodule.subset_span (mem_range_self i)⟩
  have he : e.symm ((e x).1 + b i, (e x).2) = x + e.symm (b i,0) := by
    apply e.injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext <;> simp
  simpa only [he] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_insertFourth {W : Type} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → W}
    (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (paddedLatticeSplit (m := m) (P := P) (V := V) e) (paddedLatticeBasis (m := m) b) f) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun y => f (insertFourth m y)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i y
  have h := latticePeriodic_basis_add (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
    (paddedLatticeSplit (m := m) (P := P) (V := V) e) (paddedLatticeBasis (m := m) b)
    hf (Sum.inl i) (insertFourth m y)
  simpa only [paddedLatticeBasis, Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
    LinearMap.inl_apply, paddedLatticeSplit_symm, map_zero, add_zero, ← map_add] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.descended_potential_hessian
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) (hy : D.defining y < 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun z => D.background z + S.u (insertFourth m z)) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun x => D.padFourth.background x + S.u x) (insertFourth m y) := by
  have hf : ContDiff ℝ 2 (fun z => D.background z + S.u (insertFourth m z)) :=
    (D.background_smooth.add (S.smooth.comp (insertFourth m).contDiff)).of_le (by simp)
  have he := quaternionHessian_dropFourth hf (insertFourth m y)
  have hmem : {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 | D.defining (dropFourth m x) < 0} ∈ 𝓝 (insertFourth m y) :=
    (isOpen_lt (D.defining_smooth.continuous.comp (dropFourth m).continuous) continuous_const).mem_nhds
      (by change D.defining (dropFourth m (insertFourth m y)) < 0
          simpa only [dropFourth_insertFourth] using hy)
  have hg : (fun x => D.background (dropFourth m x) + S.u (insertFourth m (dropFourth m x))) =ᶠ[𝓝 (insertFourth m y)]
      (fun x => D.padFourth.background x + S.u x) := by
    filter_upwards [hmem] with x hx
    exact congrArg (fun t => D.background (dropFourth m x) + t)
      (S.independent_fourth D x hx.le).symm
  rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hg, dropFourth_insertFourth] at he
  exact he.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def PeriodicQuaternionicSolution.descend
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth) :
    PeriodicQuaternionicSolution D where
  u y := S.u (insertFourth m y)
  smooth := S.smooth.comp (insertFourth m).contDiff
  periodic := latticePeriodic_insertFourth S.periodic
  boundary y hy := S.boundary _ (by simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using hy)
  admissible y hy := by
    rw [S.descended_potential_hessian D y hy]
    exact S.admissible _ (by simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using hy)
  equation y hy := by
    rw [S.descended_potential_hessian D y hy]
    simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using
      S.equation (insertFourth m y) (by simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using hy)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem threeSlotDirichlet_of_fourSlot [Nontrivial V] (hsolve : FourSlotDirichletExistence)
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b) : Nonempty (PeriodicQuaternionicSolution D) := by
  obtain ⟨S⟩ := hsolve m (P × (Fin m → ℝ)) V (ι ⊕ Fin m)
    (paddedLatticeSplit e) (paddedLatticeBasis (m := m) b) D.padFourth
  exact ⟨S.descend D⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0892

noncomputable section WrapFile0891
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetTransportJ (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :=
  physicalTransportJ d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetTransportK (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :=
  physicalTransportK d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_packetTransport_extensions (d : ℕ) (a : ℝ)
    (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (ha : 0 < a) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)))
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (hTreg : ∀ z ∈ T, a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    ∃ (J : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →
        OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
      (K : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →
        OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4),
      ContDiff ℝ ∞ J ∧ ContDiff ℝ ∞ K ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => J (z,x))) ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => K (z,x))) ∧
      ∀ z ∈ T, ∀ x, paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0 →
        J =ᶠ[𝓝 (z,x)] packetTransportJ d a z₀ ∧
        K =ᶠ[𝓝 (z,x)] packetTransportK d a z₀ := by
  let C : Set (Option (Fin d) → ℂ) :=
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) q ≤ 0}
  have hC : IsCompact C := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀ 0 (by norm_num)
  let Ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 :=
    fun p => (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)
  have hΨ : ContDiff ℝ ∞ Ψ := ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk contDiff_snd
  let U := Ψ ⁻¹' transportRegularDomain d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
  have hU : IsOpen U := (isOpen_transportRegularDomain d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)).preimage hΨ.continuous
  have hCU (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ T) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
      (hx : (paddedPhysicalSplit d x).2 ∈ C) : (z,x) ∈ U :=
    closedFiber_mem_transportRegularDomain d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z)
      ha hz₀ (hTreg z hz) hx
  have hJ : ContDiffOn ℝ ∞ (packetTransportJ d a z₀) U :=
    (contDiffOn_physicalTransportJ d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)).comp hΨ.contDiffOn (fun _ hx => hx)
  have hK : ContDiffOn ℝ ∞ (packetTransportK d a z₀) U :=
    (contDiffOn_physicalTransportK d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)).comp hΨ.contDiffOn (fun _ hx => hx)
  have hpJ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => packetTransportJ d a z₀ (z,x)) := by
    apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
    intro i x
    exact physicalTransportJ_add d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) x (b i)
  have hpK (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => packetTransportK d a z₀ (z,x)) := by
    apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
    intro i x
    exact physicalTransportK_add d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) x (b i)
  obtain ⟨J, hJs, hJp, hJe⟩ := exists_smooth_parameter_lattice_extension
    (paddedPhysicalSplit d) b hT hC hU hCU (packetTransportJ d a z₀) hJ hpJ
  obtain ⟨K, hKs, hKp, hKe⟩ := exists_smooth_parameter_lattice_extension
    (paddedPhysicalSplit d) b hT hC hU hCU (packetTransportK d a z₀) hK hpK
  exact ⟨J,K,hJs,hKs,hJp,hKp,fun z hz x hx => ⟨hJe z hz x hx,hKe z hz x hx⟩⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0891

noncomputable section WrapFile0894
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped Topology ContDiff ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_physical_defining {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    ∃ r : (Option (Fin d) → ℂ) → ℝ, ContDiff ℝ ∞ r ∧
      (∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        r =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ) ∧
      (∀ q, r q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ q, r q ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) := by
  exact OAI.Analysis.PDE.Green.exists_global_sublevel_extension (k := ⊤) (OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ)
    ((OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (d := d) (1 / 10) a τ).of_le (by simp))
    (show (0 : ℝ) ≤ 1 by norm_num)
    (OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a τ ha ht 1 le_rfl)
    (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalSpatialProjection_surjective (d : ℕ) :
    Function.Surjective (OAI.Analysis.PDE.Green.physicalSpatialProjection d) := by
  intro q
  exact ⟨OAI.Analysis.PDE.Green.physicalSpatialEmbedding d 0 q, OAI.Analysis.PDE.Green.physicalSpatialProjection_embedding d 0 q⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialDefiningFunction_fderiv_ne_zero (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ x = 0) :
    fderiv ℝ (OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ) x ≠ 0 := by
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) ≤ 1
      from hx.le.trans (by norm_num))
  have hf := ((OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (d := d) (1 / 10) a τ).contDiffAt
    ((OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ).mem_nhds hreg)).differentiableAt (by simp)
  apply OAI.Analysis.PDE.Green.fderiv_comp_surjective_ne_zero (OAI.Analysis.PDE.Green.physicalSpatialProjection d)
    (physicalSpatialProjection_surjective d) hf
  intro hz
  have hn := OAI.Analysis.Calculus.Current.physicalFiberDefining_fderiv_norm_lower a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)
    ha ht ht' hx.le (by
      change -(1 / 2 : ℝ) ≤ OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ x
      rw [hx]
      norm_num)
  rw [hz, norm_zero] at hn
  norm_num at hn

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_physical_dirichlet_geometry {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    (b : Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ)) :
    ∃ r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ,
      ContDiff ℝ ∞ r ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit d) b r ∧
      (∀ x, OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ x ≤ 0 → r =ᶠ[𝓝 x] OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ) ∧
      (∀ x, r x < 0 ↔ OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ x < 0) ∧
      (∀ x, r x ≤ 0 ↔ OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ x ≤ 0) ∧
      (∀ x, r x = 0 → fderiv ℝ r x ≠ 0) ∧
      (∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots r x)).PosDef) := by
  obtain ⟨r, hr, hg, hn, hl⟩ := exists_smooth_physical_defining (d := d) a τ ha ht
  let r' := r ∘ OAI.Analysis.PDE.Green.physicalSpatialProjection d
  have hg' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ x ≤ 0) :
      r' =ᶠ[𝓝 x] OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ :=
    (hg _ hx).comp_tendsto (OAI.Analysis.PDE.Green.physicalSpatialProjection d).continuous.continuousAt
  refine ⟨r', hr.comp (OAI.Analysis.PDE.Green.physicalSpatialProjection d).contDiff,
    OAI.Analysis.PDE.Concentration.transverse_latticePeriodic b r, hg', (fun x => hn _), (fun x => hl _), ?_, ?_⟩
  · intro x hx
    have hle := (hl _).mp hx.le
    have he := hg' x hle
    rw [he.fderiv_eq]
    apply spatialDefiningFunction_fderiv_ne_zero d a τ ha ht ht' x
    rw [← he.eq_of_nhds]
    exact hx
  · intro x hx
    have hle := (hl _).mp hx
    have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (hle.trans (show (0 : ℝ) ≤ 1 by norm_num))
    rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots (hg' x hle),
      OAI.Analysis.PDE.Concentration.quaternionHessian_spatialDefiningFunction d a τ x hreg]
    exact OAI.Analysis.PDE.Concentration.spatial_defining_matrix_uniform_posDef d a τ _ ha ht ht' hle

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0894

noncomputable section WrapFile0893
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def pullPhysicalCoefficient (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → F)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) : F :=
  f (p.1, paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_comp_paddedPhysicalTransport (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)))
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → F} (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b f) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => f (paddedPhysicalTransport d a τ₀ τ x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  change f (paddedPhysicalTransport d a τ₀ τ (x + (paddedPhysicalSplit d).symm (b i,0))) =
    f (paddedPhysicalTransport d a τ₀ τ x)
  rw [paddedPhysicalTransport_add]
  exact latticePeriodic_basis_add (paddedPhysicalSplit d) b hf i _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_pullPhysicalCoefficient_extension [FiniteDimensional ℝ F]
    (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ha : 0 < a) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    (b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)))
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → F)
    (hf : ContDiff ℝ ∞ f)
    (hfp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => f (z,x))) :
    ∃ g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → F,
      ContDiff ℝ ∞ g ∧ (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => g (z,x))) ∧
      ∀ z ∈ T, ∀ x, paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0 →
        g =ᶠ[𝓝 (z,x)] pullPhysicalCoefficient d a z₀ f := by
  let C : Set (Option (Fin d) → ℂ) :=
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) q ≤ 0}
  have hC : IsCompact C := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀ 0 (by norm_num)
  let U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :=
    {p | (paddedPhysicalSplit d p.2).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain (OAI.Analysis.PDE.Green.energyComplexTime z₀)}
  have hU : IsOpen U := (OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain (OAI.Analysis.PDE.Green.energyComplexTime z₀)).preimage (by fun_prop)
  have hCU (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (_ : z ∈ T) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
      (hx : (paddedPhysicalSplit d x).2 ∈ C) : (z,x) ∈ U :=
    OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀
      (hx.trans (show (0 : ℝ) ≤ 1 by norm_num))
  have hcomp : ContDiffOn ℝ ∞ (pullPhysicalCoefficient d a z₀ f) U := by
    intro p hp
    have hc : ContDiff ℝ ∞ (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
        (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)) :=
      ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk contDiff_snd
    have hΦ := (contDiffAt_paddedPhysicalTransport_regular d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
      (OAI.Analysis.PDE.Green.energyComplexTime p.1) hp).comp p hc.contDiffAt
    exact (hf.contDiffAt.comp p (contDiffAt_fst.prodMk hΦ)).contDiffWithinAt
  exact exists_smooth_parameter_lattice_extension (paddedPhysicalSplit d) b hT hC hU hCU
    (pullPhysicalCoefficient d a z₀ f) hcomp
    (fun z => latticePeriodic_comp_paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
      (OAI.Analysis.PDE.Green.energyComplexTime z) b (hfp z))

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0893

noncomputable section WrapFile1007
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.closed_equation (S : PeriodicQuaternionicSolution D) :
    ∀ x, D.defining x ≤ 0 →
      OAI.OLinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => D.background y + S.u y) x) = D.density x := by
  apply OAI.Analysis.PDE.Dirichlet.equality_on_regular_sublevel_of_interior (D.defining_smooth.of_le (by simp)) D.regular
    (OAI.Analysis.PDE.Dirichlet.continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots ((D.background_smooth.add S.smooth).of_le (by simp)))
    D.density_smooth.continuous
  intro x hx
  exact S.equation x (OAI.Analysis.PDE.Dirichlet.neg_of_mem_interior_regular_sublevel D.regular hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.closed_positive (S : PeriodicQuaternionicSolution D) :
    ∀ x, D.defining x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => D.background y + S.u y) x)).PosDef :=
  OAI.Analysis.PDE.Dirichlet.quaternionHessian_posDef_on_regular_sublevel (D.defining_smooth.of_le (by simp)) D.regular
    ((D.background_smooth.add S.smooth).of_le (by simp)) D.density_smooth.continuous
    D.density_positive S.admissible S.equation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.exists_banach_jet (S : PeriodicQuaternionicSolution D)
    {hΩD : {x | D.defining x < 0} ⊆ {x | D.defining x ≤ 0}}
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e b,
      (∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value U.val x = S.u x) ∧
      (∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U.val x = fderiv ℝ S.u x) ∧
      (∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U.val x =
        fderiv ℝ (fderiv ℝ S.u) x) := by
  obtain ⟨U,_,_,_,hU₀,hU₁,hU₂,hU⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodic_dirichlet_C2Holder_jet e b D.compact
    D.defining_smooth.continuous D.defining_periodic D.bounded S.u
    (S.smooth.of_le (by simp)) S.periodic S.boundary hα hα1
  exact ⟨⟨U,hU⟩,hU₀,hU₁,hU₂⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.exists_full_banach_jet (S : PeriodicQuaternionicSolution D)
    {hΩD : {x | D.defining x < 0} ⊆ {x | D.defining x ≤ 0}}
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e b,
      ∃ g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      (∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value U.val x = S.u x) ∧
      (∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U.val x = fderiv ℝ S.u x) ∧
      (∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U.val x =
        fderiv ℝ (fderiv ℝ S.u) x) ∧
      (∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x =
        fderiv ℝ (fderiv ℝ (fun y => D.background y + S.u y)) x) ∧
      (∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value g x = D.background x + S.u x) ∧
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)) := by
  obtain ⟨U,hU₀,hU₁,hU₂⟩ := S.exists_banach_jet (hΩD := hΩD) hα hα1
  obtain ⟨g,_,_,_,hg₀,_,hg₂,hgp⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodic_C2Holder_jet e b D.compact
    D.defining_smooth.continuous D.defining_periodic D.bounded (hΩD := hΩD)
    (fun y => D.background y + S.u y)
    ((D.background_smooth.add S.smooth).of_le (by simp))
    (D.background_periodic.add S.periodic) hα hα1
  exact ⟨U,g,hU₀,hU₁,hU₂,hg₂,hg₀,hgp⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1007

noncomputable section WrapFile0851
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Concentration

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicData.fourSlot_barriers
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b) :
    ∃ B c : ℝ, 0 < c ∧ c ≤ B ∧ ∀ S : PeriodicQuaternionicSolution D,
      ∀ x, D.defining x ≤ 0 → B*D.defining x ≤ S.u x ∧ S.u x ≤ c*D.defining x := by
  by_cases hne : {x | D.defining x ≤ 0}.Nonempty
  · obtain ⟨c,B,hc,hcB,hbounds⟩ := OAI.Analysis.PDE.Dirichlet.uniform_dirichlet_solution_barriers_lattice D.dimension
      e b D.compact hne (D.background_smooth.of_le (by simp))
      (D.defining_smooth.of_le (by simp)) D.density D.density_smooth.continuous
      D.bounded D.background_periodic D.defining_periodic D.density_periodic
      D.background_nonnegative D.defining_positive D.background_degenerate D.density_positive
    exact ⟨B,c,hc,hcB,fun S => hbounds S.u (S.smooth.of_le (by simp)) S.periodic
      S.admissible S.equation S.boundary⟩
  · refine ⟨1,1,by norm_num,le_rfl,fun S x hx => ?_⟩
    exact False.elim (hne ⟨x,hx⟩)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def PeriodicQuaternionicSolution.padFourth
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b} (S : PeriodicQuaternionicSolution D) :
    PeriodicQuaternionicSolution D.padFourth where
  u x := S.u (dropFourth m x)
  smooth := S.smooth.comp (dropFourth m).contDiff
  periodic := latticePeriodic_dropFourth e b S.periodic
  boundary x hx := S.boundary _ hx
  admissible x hx := by
    change (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
      (fun y => D.background (dropFourth m y)+S.u (dropFourth m y)) x)).PosDef
    rw [quaternionHessian_dropFourth ((D.background_smooth.add S.smooth).of_le (by simp))]
    exact S.admissible _ hx
  equation x hx := by
    change OAI.OLinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
      (fun y => D.background (dropFourth m y)+S.u (dropFourth m y)) x) =
        D.density (dropFourth m x)
    rw [quaternionHessian_dropFourth ((D.background_smooth.add S.smooth).of_le (by simp))]
    exact S.equation _ hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicData.threeSlot_barriers
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b) :
    ∃ B c : ℝ, 0 < c ∧ c ≤ B ∧ ∀ S : PeriodicQuaternionicSolution D,
      ∀ x, D.defining x ≤ 0 → B*D.defining x ≤ S.u x ∧ S.u x ≤ c*D.defining x := by
  obtain ⟨B,c,hc,hcB,hbounds⟩ := D.padFourth.fourSlot_barriers
  refine ⟨B,c,hc,hcB,fun S x hx => ?_⟩
  have h := hbounds S.padFourth (insertFourth m x)
    (by simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth,dropFourth_insertFourth] using hx)
  simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth,OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.padFourth,
    dropFourth_insertFourth] using h

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0851

noncomputable section WrapFile0852
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem solution_barriers_of_determinant_bounds
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b) {c B : ℝ}
    (hc : 0 < c) (hcB : c ≤ B)
    (hsmall : ∀ x, D.defining x ≤ 0 →
      OAI.OLinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots D.background x +
        c • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots D.defining x) ≤ D.density x)
    (hlarge : ∀ x, D.defining x ≤ 0 → D.density x ≤
      OAI.OLinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots D.background x +
        B • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots D.defining x))
    (S : PeriodicQuaternionicSolution D) :
    ∀ x, D.defining x ≤ 0 → B*D.defining x ≤ S.u x ∧ S.u x ≤ c*D.defining x := by
  have hB₀ : ContDiff ℝ 2 D.background := D.background_smooth.of_le (by simp)
  have hr : ContDiff ℝ 2 D.defining := D.defining_smooth.of_le (by simp)
  have hu : ContDiff ℝ 2 S.u := S.smooth.of_le (by simp)
  have hlower : ∀ x, D.defining x ≤ 0 →
      D.background x+B • D.defining x ≤ D.background x+S.u x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_comparison_lattice D.dimension e b D.compact
      (hB₀.add (hr.const_smul B)) (hB₀.add hu) hr D.bounded D.defining_periodic
      (D.background_periodic.add (D.defining_periodic.smul B))
      (D.background_periodic.add S.periodic) (fun x hx => D.defining_positive x hx.le)
    · intro x hx
      rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact OAI.Analysis.PDE.Dirichlet.moore_barrier_matrix_posDef _ _ (D.background_nonnegative x hx.le)
        (D.defining_positive x hx.le) (hc.trans_le hcB)
    · intro x hx
      rw [S.equation x hx, OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact hlarge x hx.le
    · intro x hx
      simp [hx,S.boundary x hx]
  have hupper : ∀ x, D.defining x ≤ 0 →
      D.background x+S.u x ≤ D.background x+c • D.defining x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_comparison_lattice D.dimension e b D.compact
      (hB₀.add hu) (hB₀.add (hr.const_smul c)) hr D.bounded D.defining_periodic
      (D.background_periodic.add S.periodic)
      (D.background_periodic.add (D.defining_periodic.smul c))
      (fun x hx => D.defining_positive x hx.le) S.admissible
    · intro x hx
      rw [S.equation x hx, OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact hsmall x hx.le
    · intro x hx
      simp [hx,S.boundary x hx]
  intro x hx
  exact ⟨by simpa only [smul_eq_mul,add_le_add_iff_left] using hlower x hx,
    by simpa only [smul_eq_mul,add_le_add_iff_left] using hupper x hx⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_periodic_dirichlet_family_barriers
    {Z : Type*} [TopologicalSpace Z] (D : Z → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    {U : Set Z} {C : Set (Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))} (hC : IsCompact C)
    (hclosed : ∀ p ∈ C, (D p.1).defining p.2 ≤ 0)
    (hcover : ∀ z ∈ U, ∀ x, (D z).defining x ≤ 0 →
      (z,OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x) ∈ C)
    (hA : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).background p.2) C)
    (hR : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).defining p.2) C)
    (hF : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) => (D p.1).density p.2) C) :
    ∃ B c : ℝ, 0 < c ∧ c ≤ B ∧ ∀ z ∈ U, ∀ S : PeriodicQuaternionicSolution (D z),
      ∀ x, (D z).defining x ≤ 0 →
        B*(D z).defining x ≤ S.u x ∧ S.u x ≤ c*(D z).defining x := by
  by_cases hne : C.Nonempty
  · let : CompactSpace C := isCompact_iff_compactSpace.mp hC
    let : Nonempty C := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let A : C → Matrix (Fin m) (Fin m) (Quaternion ℝ) :=
      fun p => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.val.1).background p.val.2
    let R : C → Matrix (Fin m) (Fin m) (Quaternion ℝ) :=
      fun p => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.val.1).defining p.val.2
    let F : C → ℝ := fun p => (D p.val.1).density p.val.2
    have hAc : Continuous A := continuousOn_iff_continuous_domRestrict.mp hA
    have hRc : Continuous R := continuousOn_iff_continuous_domRestrict.mp hR
    have hFc : Continuous F := continuousOn_iff_continuous_domRestrict.mp hF
    obtain ⟨c,B,hc,hcB,hbounds⟩ := OAI.Analysis.PDE.Dirichlet.exists_uniform_moore_barriers (D hne.choose.1).dimension
      (isCompact_univ : IsCompact (univ : Set C)) Set.univ_nonempty A R F hAc hRc hFc
      (fun p _ => (D p.val.1).background_nonnegative _ (hclosed p.val p.property))
      (fun p _ => (D p.val.1).defining_positive _ (hclosed p.val p.property))
      (fun p _ => (D p.val.1).background_degenerate _ (hclosed p.val p.property))
      (fun p _ => (D p.val.1).density_positive _ (hclosed p.val p.property))
    refine ⟨B,c,hc,hcB,fun z hz S => ?_⟩
    have hdet (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) (hx : (D z).defining x ≤ 0) :
        OAI.OLinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D z).background x +
          c • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D z).defining x) < (D z).density x ∧
        (D z).density x < OAI.OLinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D z).background x +
          B • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D z).defining x) := by
      have h := hbounds ⟨(z,OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x),hcover z hz x hx⟩ (mem_univ _)
      dsimp only [A,R,F] at h
      simpa only [((D z).background_periodic.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative,
        ((D z).defining_periodic.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative,
        (D z).density_periodic.representative] using h
    exact solution_barriers_of_determinant_bounds (D z) hc hcB
      (fun x hx => (hdet x hx).1.le) (fun x hx => (hdet x hx).2.le) S
  · refine ⟨1,1,by norm_num,le_rfl,fun z hz S x hx => ?_⟩
    exact False.elim (hne ⟨_,hcover z hz x hx⟩)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0852

noncomputable section WrapFile0853
noncomputable section
open Set Module
open scoped Topology ContDiff
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet

variable {m : ℕ} {P V ι Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [TopologicalSpace Z]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_closure_family_of_transport
    (D₀ : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    (D : Z → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    {U L : Set Z} (hL : IsCompact L) (hLU : L ⊆ U)
    (Φ Ψ : Z → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))
    (hΦ : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) => Φ p.1 p.2)
      (U ×ˢ {x | D₀.defining x ≤ 0}))
    (hforward : ∀ z ∈ U, ∀ x, D₀.defining x ≤ 0 → (D z).defining (Φ z x) ≤ 0)
    (hbackward : ∀ z ∈ U, ∀ x, (D z).defining x ≤ 0 → D₀.defining (Ψ z x) ≤ 0)
    (hinverse : ∀ z ∈ U, ∀ x, (D z).defining x ≤ 0 → Φ z (Ψ z x) = x)
    (hperiodic : ∀ z ∈ U, ∀ x, (e (Ψ z x)).1 = (e x).1) :
    ∃ C : Set (Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)), IsCompact C ∧
      C ⊆ {p | p.1 ∈ U ∧ (D p.1).defining p.2 ≤ 0} ∧
      ∀ z ∈ L, ∀ x, (D z).defining x ≤ 0 → (z,OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x) ∈ C := by
  let S := OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b D₀.transverse D₀.defining
  have hS : IsCompact S :=
    OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b D₀.compact D₀.defining_smooth.continuous
  let T : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) → Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) := fun p => (p.1,Φ p.1 p.2)
  have hT : ContinuousOn T (L ×ˢ S) :=
    continuous_fst.continuousOn.prodMk (hΦ.mono (fun p hp => ⟨hLU hp.1,hp.2.2⟩))
  refine ⟨T '' (L ×ˢ S),(hL.prod hS).image_of_continuousOn hT,?_,?_⟩
  · rintro _ ⟨⟨z,x⟩,⟨hz,hx⟩,rfl⟩
    exact ⟨hLU hz,hforward z (hLU hz) x hx.2⟩
  · intro z hz x hx
    let y := OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x
    have hy : (D z).defining y ≤ 0 := by
      dsimp only [y]
      rwa [(D z).defining_periodic.representative]
    have hx₀ := hbackward z (hLU hz) y hy
    have hcell : Ψ z y ∈ S := by
      refine ⟨⟨e (Ψ z y),⟨?_,D₀.bounded _ hx₀⟩,e.symm_apply_apply _⟩,hx₀⟩
      rw [hperiodic z (hLU hz) y]
      change (e (e.symm (ZSpan.fract b (e x).1,(e x).2))).1 ∈ parallelepiped b
      rw [e.apply_symm_apply]
      exact ZSpan.fundamentalDomain_subset_parallelepiped b
        (ZSpan.fract_mem_fundamentalDomain b (e x).1)
    refine ⟨(z,Ψ z y),⟨hz,hcell⟩,?_⟩
    exact Prod.ext rfl (hinverse z (hLU hz) y hy)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_barriers_of_closure_transport
    (D₀ : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    (D : Z → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    {U L : Set Z} (hL : IsCompact L) (hLU : L ⊆ U)
    (Φ Ψ : Z → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))
    (hΦ : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) => Φ p.1 p.2)
      (U ×ˢ {x | D₀.defining x ≤ 0}))
    (hforward : ∀ z ∈ U, ∀ x, D₀.defining x ≤ 0 → (D z).defining (Φ z x) ≤ 0)
    (hbackward : ∀ z ∈ U, ∀ x, (D z).defining x ≤ 0 → D₀.defining (Ψ z x) ≤ 0)
    (hinverse : ∀ z ∈ U, ∀ x, (D z).defining x ≤ 0 → Φ z (Ψ z x) = x)
    (hperiodic : ∀ z ∈ U, ∀ x, (e (Ψ z x)).1 = (e x).1)
    (hA : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).background p.2)
      {p | p.1 ∈ U ∧ (D p.1).defining p.2 ≤ 0})
    (hR : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).defining p.2)
      {p | p.1 ∈ U ∧ (D p.1).defining p.2 ≤ 0})
    (hF : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) => (D p.1).density p.2)
      {p | p.1 ∈ U ∧ (D p.1).defining p.2 ≤ 0}) :
    ∃ B c : ℝ, 0 < c ∧ c ≤ B ∧ ∀ z ∈ L, ∀ S : PeriodicQuaternionicSolution (D z),
      ∀ x, (D z).defining x ≤ 0 →
        B*(D z).defining x ≤ S.u x ∧ S.u x ≤ c*(D z).defining x := by
  obtain ⟨C,hC,hCD,hcover⟩ := compact_closure_family_of_transport D₀ D hL hLU
    Φ Ψ hΦ hforward hbackward hinverse hperiodic
  exact uniform_periodic_dirichlet_family_barriers D hC (fun p hp => (hCD hp).2)
    hcover (hA.mono hCD) (hR.mono hCD) (hF.mono hCD)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0853

noncomputable section WrapFile0887
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_family_quaternionHessian
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {m s : ℕ} (slots : Fin s → Quaternion ℝ)
    {f : Z × OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ} {p : Z × OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s}
    (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (fun q : Z × OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun x => f (q.1,x)) q.2) p := by
  have h := contDiffAt_spatial_fderiv (contDiffAt_spatial_fderiv hf)
  exact (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM slots).contDiff.contDiffAt.comp p h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousOn_family_quaternionHessian_of_germs
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {m s : ℕ} (slots : Fin s → Quaternion ℝ)
    {S : Set (Z × OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s)}
    {f : Z × OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ}
    {g : Z → OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ}
    (hf : ∀ p ∈ S, ContDiffAt ℝ ∞ f p)
    (hg : ∀ p ∈ S, g p.1 =ᶠ[𝓝 p.2] (fun x => f (p.1,x))) :
    ContinuousOn (fun p : Z × OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (g p.1) p.2) S := by
  have hc : ContinuousOn (fun p : Z × OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun x => f (p.1,x)) p.2) S :=
    fun p hp => (contDiffAt_family_quaternionHessian slots (hf p hp)).continuousAt.continuousWithinAt
  apply hc.congr
  intro p hp
  exact OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ slots (hg p hp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_paddedPhysicalDefining_joint (d : ℕ) (a : ℝ)
    (ha : 0 < a) (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4)
    (hp : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime p.1‖)
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0) :
    ContDiffAt ℝ ∞ (fun q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4 =>
      paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2) p := by
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a (OAI.Analysis.PDE.Green.energyComplexTime p.1) ha hp
    (hx.trans (show (0 : ℝ) ≤ 1 by norm_num))
  have hm : ContDiff ℝ ∞ (fun q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4 =>
      OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.energyComplexTime q.1) (paddedPhysicalSplit d q.2).2) := by
    have hi : ContDiff ℝ ∞ (fun q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4 =>
        (OAI.Analysis.PDE.Green.energyComplexTime q.1,(paddedPhysicalSplit d q.2).2)) :=
      ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk
        (contDiff_snd.comp ((paddedPhysicalSplit d).contDiff.comp contDiff_snd))
    exact (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).comp hi
  have hcomp := ((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1/10) a _ hreg.1).of_le (m := ∞) (by simp)).comp p (hm.contDiffAt (x := p))
  exact hcomp

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0887
