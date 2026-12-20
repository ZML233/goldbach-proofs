import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part092
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part093

noncomputable section WrapFile0820
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Fourier.WavePackets

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance torusCoordinatesCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance torusCoordinatesCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance torusCoordinatesCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_torus_reindex {D E : Type*} [Fintype D] [Fintype E]
    (e : D ≃ E) (f : UnitAddTorus E → ℝ) :
    (∫ x : UnitAddTorus D, f (fun i => x (e.symm i))) = ∫ y, f y := by
  have hm := volume_measurePreserving_piCongrLeft (fun _ : E => UnitAddCircle) e
  have he (x : UnitAddTorus D) :
      MeasurableEquiv.piCongrLeft (fun _ : E => UnitAddCircle) e x =
        fun i => x (e.symm i) := by
    funext i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simpa only [he] using hm.integral_comp' f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem torusIndexedWave_reindex {D E ι : Type*} [Fintype D] [Fintype E] [Fintype ι]
    (e : D ≃ E) (m : ι → E → ℤ) (a : ι → ℂ) (x : UnitAddTorus D) :
    torusIndexedWave (fun j i => m j (e i)) a x =
      torusIndexedWave m a (fun i => x (e.symm i)) := by
  simp only [torusIndexedWave, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, mFourier_reindex]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_torusIndexedWave_reindex {D E ι : Type*} [Fintype D] [Fintype E] [Fintype ι]
    (e : D ≃ E) (m : ι → E → ℤ) (a : ι → ℂ) (F : ℂ → ℝ) :
    (∫ x, F (torusIndexedWave (fun j i => m j (e i)) a x)) =
      ∫ y, F (torusIndexedWave m a y) := by
  simp_rw [torusIndexedWave_reindex]
  exact integral_torus_reindex e (fun y => F (torusIndexedWave m a y))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_torusIndexedWave_reindex {D E ι : Type*} [Fintype D] [Fintype E] [Fintype ι]
    (e : D ≃ E) (m : ι → E → ℤ) (a : ι → ℂ) :
    ‖torusIndexedWave (fun j i => m j (e i)) a‖ = ‖torusIndexedWave m a‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    rw [torusIndexedWave_reindex]
    exact ContinuousMap.norm_coe_le_norm _ _
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro y
    have hb := ContinuousMap.norm_coe_le_norm
      (torusIndexedWave (fun j i => m j (e i)) a) (fun i => y (e i))
    simpa only [torusIndexedWave_reindex, Equiv.apply_symm_apply] using hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem torusPacket_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ) :
    torusPacket κ cR cI v m 0 = torusIndexedWave m (fun j => cR j + cI j * Complex.I) := by
  simp [torusPacket, phaseComplex_eq_exp, OAI.Analysis.Calculus.Current.phaseArgument]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetSupNorm_eq_fin_torus_norm {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100) :
    packetSupNorm κ cR cI v =
      ‖torusIndexedWave (fun j i => m j (finSuccEquiv d i)) (fun j => cR j + cI j * Complex.I)‖ := by
  rw [packetSupNorm_eq_torus_norm R κ cR cI v m hm, torusPacket_zero,
    norm_torusIndexedWave_reindex]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_packetBaseWave_zero_eq_fin_torus {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100) (F : ℂ → ℝ) :
    (∫ y in physicalSpatialCell R, F (packetBaseWave κ cR cI v 0 y)) =
      |LinearMap.det (spatialCellMap R).toLinearMap| *
        ∫ x, F (torusIndexedWave (fun j i => m j (finSuccEquiv d i))
          (fun j => cR j + cI j * Complex.I) x) := by
  rw [integral_packetBaseWave_eq_torus R κ cR cI v m hm, torusPacket_zero,
    integral_torusIndexedWave_reindex]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_packetBaseWave_eq_periodicHalfWave {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hinj : Function.Injective m) (hκ : ∀ i, 0 ≤ κ i)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100)
    (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (h t : ℝ)
    (hφ : ∀ j, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency (fun i => m j (finSuccEquiv d i))) = 1) (F : ℂ → ℝ) :
    (∫ y in physicalSpatialCell R.toContinuousLinearEquiv,
      F (packetBaseWave κ cR cI v (physicalNullTime d t) y)) =
      |LinearMap.det (spatialCellMap R.toContinuousLinearEquiv).toLinearMap| *
        ∫ x, F (OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t
          (torusIndexedWave (fun j i => m j (finSuccEquiv d i)) (fun j => cR j + cI j * Complex.I)) x) := by
  rw [integral_packetBaseWave_eq_torus R.toContinuousLinearEquiv κ cR cI v m hm,
    ← integral_torus_reindex (finSuccEquiv d)]
  simp_rw [periodicHalfWave_eq_packet R κ cR cI v m hinj hκ hm φ h t hφ]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0820

noncomputable section WrapFile2009
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

open scoped Inst_linearizedFirstGroup Inst_linearizedFirstSpace Inst_linearizedSecondGroup Inst_linearizedSecondSpace
open scoped Inst_residualFirstGroup Inst_residualFirstSpace Inst_residualSecondGroup Inst_residualSecondSpace

variable {n : ℕ} {Z E X P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_joint_geometric_halfpatch
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ)
    (f : Z × E → ℝ) {S₀ : Set Z} (hS₀ : IsOpen S₀) {p₀ : Z} (hp₀ : p₀ ∈ S₀)
    (hc : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := E) e b r f hΩK α p₀)
    (hinterior : ∀ p ∈ S₀, ∀ x, r x < 0 → ContDiffAt ℝ ∞ f (p,x))
    (j : X ≃ₗᵢ[ℝ] E) (G : X → E) (P' : E → X)
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (hinv : (fun x => P' (G x)) =ᶠ[𝓝 (0:X)] id)
    (k : X →L[ℝ] ℝ) (ν : X) (hν : k ν = 1) {c : ℝ} (hcpos : 0 < c)
    (hlevel : ∀ x ∈ ball (0:X) 1, r (G x) = -c * k x)
    (ht : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := k.ker) e b r f hΩK α p₀)
    (hf : ∀ p ∈ S₀, ∀ x, r x ≤ 0 → ContDiffAt ℝ 2 (fun y => f (p,y)) x)
    (Bg : Z × X → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)
    (J : Z × X → (CoordinateSpace n 4) →L[ℝ] X)
    (T : Z × X → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] X) (load : Z × X → ℝ)
    (hBg : ContDiff ℝ ∞ Bg) (hJ : ContDiff ℝ ∞ J)
    (hT : ContDiff ℝ ∞ T) (hload : ContDiff ℝ ∞ load)
    (honto : ∀ p ∈ S₀, ∀ x ∈ ball (0:X) 1, 0 ≤ k x → Function.Surjective (J (p,x)))
    (hpositive : ∀ p ∈ S₀, ∀ x ∈ ball (0:X) 1, 0 ≤ k x →
      (OAI.OLinearAlgebra.Moore.complexify (mooreChartMatrix (Bg (p,x)) (J (p,x)) (T (p,x))
        (fderiv ℝ (fun y => f (p,G y)) x)
        (fderiv ℝ (fderiv ℝ (fun y => f (p,G y))) x))).PosDef)
    (heq : ∀ p ∈ S₀, ∀ x ∈ ball (0:X) 1, 0 ≤ k x →
      OAI.OLinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg (p,x)) (J (p,x)) (T (p,x))
        (fderiv ℝ (fun y => f (p,G y)) x)
        (fderiv ℝ (fderiv ℝ (fun y => f (p,G y))) x)) = load (p,x)) :
    ∃ O : Set (Z × X), IsOpen O ∧ (p₀,(0:X)) ∈ O ∧
      ∃ u : Z × X → ℝ, ContDiff ℝ ∞ u ∧
        ∀ p ∈ O, 0 ≤ k p.2 → u p = f (p.1,G p.2) := by
  have hGQ : MapsTo G ({x | 0 ≤ k x} ∩ ball (0:X) 1) {x | r x ≤ 0} := by
    intro x hx
    change r (G x) ≤ 0
    rw [hlevel x hx.2]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcpos.le) hx.1
  obtain ⟨S₁,hS₁,hp₁,O₁,hO₁,h0₁,hmix⟩ :=
    ht.all_joint_mixed_chart_orders (hr.of_le (by simp)) hrp hreg j G P' hG hP hinv
      ((-c) • k) 0 (by
        intro x hx
        simpa only [zero_add,smul_apply,smul_eq_mul] using hlevel x hx)
      k.ker.subtypeL (by
        intro v
        change (-c) * k (v:X) = 0
        exact mul_eq_zero_of_right _ (show k (v:X) = 0 from v.property)) hGQ
  obtain ⟨S₂,hS₂,hp₂,g,hg,hge⟩ := hc.exists_joint_C2_extension hr hreg
  let S : Set Z := (S₀ ∩ S₁) ∩ S₂
  have hS : IsOpen S := (hS₀.inter hS₁).inter hS₂
  have hpS : p₀ ∈ S := ⟨⟨hp₀,hp₁⟩,hp₂⟩
  let Q : Set (Z × X) := S ×ˢ (({x | 0 ≤ k x} ∩ ball (0:X) 1) ∩ O₁)
  let d := Module.finrank ℝ (Z × X)
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Z × X :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  let O : Set (EuclideanSpace ℝ (Fin d)) := L ⁻¹' (S ×ˢ (ball (0:X) 1 ∩ O₁))
  have hO : IsOpen O := (hS.prod (isOpen_ball.inter hO₁)).preimage L.continuous
  have hpO : L.symm (p₀,0) ∈ O := by
    change (L (L.symm (p₀,(0:X)))).1 ∈ S ∧
      (L (L.symm (p₀,(0:X)))).2 ∈ ball (0:X) 1 ∩ O₁
    rw [L.apply_symm_apply]
    exact ⟨hpS,⟨mem_ball_self zero_lt_one,h0₁⟩⟩
  have hnormal : (k.comp (reindexSpatialProjection L)) (L.symm (0,ν)) = 1 := by
    change k (L (L.symm (0,ν))).2 = 1
    simpa only [L.apply_symm_apply] using hν
  have hzero : (k.comp (reindexSpatialProjection L)) (L.symm (p₀,0)) = 0 := by
    change k (L (L.symm (p₀,0))).2 = 0
    simp only [L.apply_symm_apply,map_zero]
  have hmaps : MapsTo L ({x | 0 ≤ (k.comp (reindexSpatialProjection L)) x} ∩ O) Q := by
    intro x hx
    exact ⟨hx.2.1,⟨⟨hx.1,hx.2.2.1⟩,hx.2.2.2⟩⟩
  have hQ : ∀ p ∈ Q, p.1 ∈ S ∧ G p.2 ∈ {x | r x ≤ 0} := by
    intro p hp
    exact ⟨hp.1,hGQ hp.2.1⟩
  have hinner : ∀ x ∈ O, 0 < (k.comp (reindexSpatialProjection L)) x →
      ContDiffAt ℝ ∞ (fun y => f ((L y).1,G (L y).2)) x := by
    intro x hx hpos
    have hneg : r (G (L x).2) < 0 := by
      rw [hlevel _ hx.2.1]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hcpos) hpos
    exact (hinterior (L x).1 hx.1.1.1 _ hneg).comp x
      ((contDiff_fst.prodMk (hG.comp contDiff_snd)).comp L.contDiff).contDiffAt
  have hmixed : ∀ (N : ℕ) (v : Fin N → Z × k.ker),
      ContDiffOn ℝ 2 (fun p : Z × X => iteratedFDeriv ℝ N
        (fun t : Z × k.ker => f (p.1+t.1,G (p.2+(t.2:X)))) 0 v) Q := by
    intro N v
    exact (hmix N v).mono (fun p hp => ⟨hp.1.1.2,hp.2⟩)
  obtain ⟨O',hO',hpO',hO'O,u,hu,hue⟩ := exists_smooth_joint_classical_halfpatch L k
    Bg J T load hBg hJ hT hload (L.symm (0,ν)) hnormal
    (isOpen_lt hr.continuous continuous_const) hΩK hclosure
    (fun p (hp : p ∈ S) x hx => hf p hp.1.1 x hx) hg
    (fun p (hp : p ∈ S) x hx => hge p hp.2 x hx) G hG hO hmaps hQ hinner hmixed
    (fun p hp => honto p.1 hp.1.1.1 p.2 hp.2.1.2 hp.2.1.1)
    (fun p hp => hpositive p.1 hp.1.1.1 p.2 hp.2.1.2 hp.2.1.1)
    (fun p hp => heq p.1 hp.1.1.1 p.2 hp.2.1.2 hp.2.1.1) hpO hzero
  refine ⟨L.symm ⁻¹' O',hO'.preimage L.symm.continuous,hpO',
    fun p => u (L.symm p),hu.comp L.symm.contDiff,?_⟩
  intro p hp hkp
  have hkh : 0 ≤ (k.comp (reindexSpatialProjection L)) (L.symm p) := by
    change 0 ≤ k (L (L.symm p)).2
    simpa only [L.apply_symm_apply] using hkp
  simpa only [L.apply_symm_apply] using hue ⟨hkh,hp⟩

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile2009

noncomputable section WrapFile2013
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

open scoped Inst_linearizedFirstGroup Inst_linearizedFirstSpace Inst_linearizedSecondGroup Inst_linearizedSecondSpace
open scoped Inst_residualFirstGroup Inst_residualFirstSpace Inst_residualSecondGroup Inst_residualSecondSpace

variable {n : ℕ} {Z E X P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_joint_physical_chart
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ)
    (f : Z × E → ℝ) {S₀ : Set Z} (hS₀ : IsOpen S₀) {p₀ : Z} (hp₀ : p₀ ∈ S₀)
    (hc : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := E) e b r f hΩK α p₀)
    (hinterior : ∀ p ∈ S₀, ∀ x, r x < 0 → ContDiffAt ℝ ∞ f (p,x))
    (j : X ≃ₗᵢ[ℝ] E) (G : X → E) (P' : E → X)
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (k : X →L[ℝ] ℝ) (ν : X) (hν : k ν = 1) {c : ℝ} (hcpos : 0 < c)
    (hlevel : ∀ x ∈ ball (0:X) 1, r (G x) = -c * k x)
    (hPG : ∀ x ∈ ball (0:X) 1, (fun y => P' (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ball (0:X) 1, (fun y => G (P' y)) =ᶠ[𝓝 (G x)] id)
    (ht : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := k.ker) e b r f hΩK α p₀)
    (hf : ∀ p ∈ S₀, ∀ x, r x ≤ 0 → ContDiffAt ℝ 2 (fun y => f (p,y)) x)
    (Bg : Z × E → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)
    (J : Z × E → (CoordinateSpace n 4) →L[ℝ] E)
    (T : Z × E → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E) (load : Z × E → ℝ)
    (hBg : ContDiff ℝ ∞ Bg) (hJ : ContDiff ℝ ∞ J)
    (hT : ContDiff ℝ ∞ T) (hload : ContDiff ℝ ∞ load)
    (honto : ∀ p ∈ S₀, ∀ x, r x ≤ 0 → Function.Surjective (J (p,x)))
    (hpositive : ∀ p ∈ S₀, ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (mooreChartMatrix (Bg (p,x)) (J (p,x)) (T (p,x))
        (fderiv ℝ (fun y => f (p,y)) x)
        (fderiv ℝ (fderiv ℝ (fun y => f (p,y))) x))).PosDef)
    (heq : ∀ p ∈ S₀, ∀ x, r x ≤ 0 →
      OAI.OLinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg (p,x)) (J (p,x)) (T (p,x))
        (fderiv ℝ (fun y => f (p,y)) x)
        (fderiv ℝ (fderiv ℝ (fun y => f (p,y))) x)) = load (p,x))
    {a : E} (hPa : P' a = 0) {V₀ : Set E} (hV₀ : IsOpen V₀) (haV₀ : a ∈ V₀)
    (hGPinV : ∀ x ∈ V₀, G (P' x) = x) (hPV : MapsTo P' V₀ (ball 0 1)) :
    ∃ O : Set (Z × E), IsOpen O ∧ (p₀,a) ∈ O ∧
      ∃ u : Z × E → ℝ, ContDiff ℝ ∞ u ∧
        ∀ p ∈ O, r p.2 ≤ 0 → u p = f p := by
  have hside (x : X) (hx : x ∈ ball (0:X) 1) (hk : 0 ≤ k x) : r (G x) ≤ 0 := by
    rw [hlevel x hx]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcpos.le) hk
  have hmatrix (p : Z) (hp : p ∈ S₀) (x : X) (hx : x ∈ ball (0:X) 1) (hk : 0 ≤ k x) :=
    mooreChartMatrix_jointChart Bg J T (q := (p,x))
      (hf p hp (G x) (hside x hx hk)) (hG.contDiffAt.of_le (by simp))
      (hP.contDiffAt.of_le (by simp)) (hPG x hx).eq_of_nhds (hGP x hx)
  dsimp only [Function.comp_def] at hmatrix
  obtain ⟨O,hO,hpO,u,hu,hue⟩ := ParameterDeformation.exists_smooth_joint_geometric_halfpatch e b r hr hrp hreg
    hclosure hΩK α f hS₀ hp₀ hc hinterior j G P' hG hP
    (hPG 0 (mem_ball_self zero_lt_one)) k ν hν hcpos hlevel ht hf
    (jointChartBackground G Bg) (jointChartJacobian P' G J)
    (jointChartCurvature P' G J T) (jointChartLoad G load)
    (contDiff_jointChartBackground hG hBg) (contDiff_jointChartJacobian hP hG hJ)
    (contDiff_jointChartCurvature hP hG hJ hT) (contDiff_jointChartLoad hG hload)
    (fun p hp x hx hk => jointChartJacobian_surjective J
      (hG.differentiable (by simp) x) (hP.differentiable (by simp) (G x))
      (hPG x hx) (honto p hp (G x) (hside x hx hk)))
    (fun p hp x hx hk => by
      rw [hmatrix p hp x hx hk]
      exact hpositive p hp (G x) (hside x hx hk))
    (fun p hp x hx hk => by
      rw [hmatrix p hp x hx hk]
      exact heq p hp (G x) (hside x hx hk))
  let H : Z × E → Z × X := fun p => (p.1,P' p.2)
  have hH : ContDiff ℝ ∞ H := contDiff_fst.prodMk (hP.comp contDiff_snd)
  refine ⟨(H ⁻¹' O) ∩ (univ ×ˢ V₀),(hO.preimage hH.continuous).inter (isOpen_univ.prod hV₀),
    ⟨?_,⟨mem_univ _,haV₀⟩⟩,fun p => u (H p),hu.comp hH,?_⟩
  · change (p₀,P' a) ∈ O
    simpa only [hPa] using hpO
  · intro p hp hpr
    have he : r p.2 = -c * k (P' p.2) := by
      exact (congrArg r (hGPinV p.2 hp.2.2)).symm.trans
        (hlevel (P' p.2) (hPV hp.2.2))
    have hk : 0 ≤ k (P' p.2) := by nlinarith
    exact (hue (H p) hp.1 hk).trans (congrArg (fun x => f (p.1,x)) (hGPinV p.2 hp.2.2))

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile2013
