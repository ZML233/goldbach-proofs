import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Conjectures.BenGreen.BinaryStepCount.Pack053
import Conjectures.BenGreen.BinaryStepCount.Pack056
import Conjectures.BenGreen.BinaryStepCount.Pack059
import Conjectures.BenGreen.BinaryStepCount.Pack061
import Conjectures.BenGreen.BinaryStepCount.Pack064
import Conjectures.BenGreen.BinaryStepCount.Pack065
import Conjectures.BenGreen.BinaryStepCount.Pack066

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/ProjectedCatalogueRestriction.lean
section
open Filter MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)

noncomputable def projectedBaseRole (p : K × Fin 3) :
    RoleProjectedLabel S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R × Fin 3 :=
  (RoleProjectedLabel.base S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R p.1,p.2)

noncomputable def projectedBaseRename (z : K) : ℕ → ℕ :=
  encodedCatalogueSubset (projectedBaseRole S U D A R) (projectedBaseRole S U D A R (z,0))

theorem projectedBaseRename_role (z k : K) (j : Fin 3) :
    projectedBaseRename S U D A R z (ternaryMixedRoleLabel k j) =
      ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R k) j :=
  encodedCatalogueSubset_encode _ _ (k,j)

set_option maxHeartbeats 500000 in
theorem projectedBaseRename_map (z : K) (hz : D z = 1)
    (hAz : transportGradeFamilies (fun i => S i × Fin 2) hz (A z) = 0)
    (ν ξ : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (hξ : TernaryMixedRoleMarginals S U D A ξ) :
    ν.map (coordinateRelabel (projectedBaseRename S U D A R z)) = ξ := by
  let E := RoleProjectedLabel.degree S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R
  let B := RoleProjectedLabel.family S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R
  let DE : (K × Fin 3) → ℕ := D ∘ Prod.fst
  let EE : (RoleProjectedLabel S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R × Fin 3) → ℕ := E ∘ Prod.fst
  let b := ternaryMixedRoleFamily S D A
  let b' := ternaryMixedRoleFamily S E B
  let f := projectedBaseRole S U D A R
  have hd (p) : EE (f p) = DE p := rfl
  have hb (p) : transportGradeFamilies (fun i => S i × ternaryPhaseSupport) (hd p) (b' (f p)) = b p := rfl
  have he : EE (f (z,0)) = 1 := hz
  have hBz : transportGradeFamilies (fun i => S i × ternaryPhaseSupport) he (b' (f (z,0))) = 0 := by
    have H {d : ℕ} (e : d = 1) (T : GradeFamilies (fun i => S i × Fin 2) d)
        (ht : transportGradeFamilies _ e T = 0) :
        transportGradeFamilies _ e (ternaryRoleImage S 0 T) = 0 := by
      subst d
      change T = 0 at ht
      rw [ht]
      apply Subtype.ext
      funext i
      change roleTensorGrade (ternaryRoleSite (S i) 0) 0 = 0
      exact map_zero (roleTensorGradeOperator (ternaryRoleSite (S i) 0) 1)
    exact H hz (A z) hAz
  have h := ambientMarginals_encodedSubset (fun i => S i × ternaryPhaseSupport) U DE EE b b'
      f (f (z,0)) hd hb he hBz ν hν
  exact gaussianCoordinateLaws_unique _ _ _
    (primitiveCoordinateLaws _ U _ _ _ h) (primitiveCoordinateLaws _ U _ _ _ hξ)

end Green17.PhaseHaar
end

-- Green17/OriginalCatalogueHitting.lean
section
open Filter MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable {G B L : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))

noncomputable def originalCatalogueRole (j : Fin 3) :
    ProductTerminalJoint F P → ProductTerminalObservation (G := G) (K := K) :=
  Prod.map (Prod.map (phaseRole F P j) (fun x k => x (ternaryMixedRoleLabel k j))) (rawWordRole j)

theorem measurable_originalCatalogueRole (j : Fin 3) :
    Measurable (originalCatalogueRole F P (K := K) j) :=
  ((continuous_pullbackPhase _ _ _ _).measurable.prodMap
    (Measurable.of_eval fun _ => measurable_pi_apply _)).prodMap (measurable_rawWordRole j)

set_option maxHeartbeats 1100000 in

 
theorem originalCatalogue_sameSet
    (hU : (U : Filter ℕ) ≤ atTop) (hF : Function.Injective F)
    (hP : ∀ s, (fun _ => s) ∈ P)
    (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k))
    (z : K) (hz : D z = 1)
    (hAz : transportGradeFamilies (fun i => S i × Fin 2) hz (A z) = 0)
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals S U D A ξ)
    (Q : Set (ProductTerminalObservation (G := G) (K := K))) (hQ : MeasurableSet Q)
    (hpos : 0 < (productTerminalJointLaw F P ξ)
      (originalCatalogueRole F P 0 ⁻¹' Q)) :
    0 < (productTerminalJointLaw F P ξ) {x | ∀ j, originalCatalogueRole F P j x ∈ Q} := by
  obtain ⟨R⟩ := exists_roleProjectionData S U hU D A (originalWindowGenerators S U D A)
    originalWindowSizes (originalWindowGenerators_primitive S U D A hA) hA
  obtain ⟨ν,hν⟩ := exists_ternaryProjectedCatalogue_model S U D A
    (originalWindowGenerators S U D A) originalWindowSizes R hD hA
  obtain ⟨C,X,hXm,hX,hγ⟩ := exists_gaussianTerminal S U D A R hU ν hν
  let q := coordinateRelabel (projectedBaseRename S U D A R z)
  have hq : MeasurePreserving q (ν : Measure (ℕ → ℝ)) (ξ : Measure (ℕ → ℝ)) :=
    ⟨measurable_coordinateRelabel _, by
      rw [← ProbabilityMeasure.toMeasure_map ν]
      rw [projectedBaseRename_map S U D A R z hz hAz ν ξ hν hξ]⟩
  let Lf : ProductTerminalJoint F P → ProductTerminalJoint F P :=
    Prod.map (Prod.map id q) id
  have hLf : MeasurePreserving Lf (productTerminalJointLaw F P ν) (productTerminalJointLaw F P ξ) :=
    ((MeasurePreserving.id _).prod hq).prod (MeasurePreserving.id _)
  let Y := productTerminalRole S U D A R F P C X
  let O := productTerminalObserve S U D A R (G := G) C hD
  let M := productTerminalMarginalLaw S U D A R (G := G) C ((ν : Measure _).map (X 0))
  have : IsProbabilityMeasure ((ν : Measure _).map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).mpr inferInstance
  have hY (j : Fin 3) : MeasurePreserving (Y j) (productTerminalJointLaw F P ν) M :=
    measurePreserving_productTerminalRole S U D A R F P C ν _ X (fun l => ⟨hXm l,hγ l 0⟩) hF hP j
  have hO : Measurable O := measurable_productTerminalObserve S U D A R C hD
  have hEq (j : Fin 3) : (O ∘ Y j) =ᵐ[productTerminalJointLaw F P ν]
      (originalCatalogueRole F P j ∘ Lf) := by
    have H : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ k,
        gaussianTerminalOriginal S U D A R C hD (X j x) k = q x (ternaryMixedRoleLabel k j) := by
      filter_upwards [gaussianTerminalOriginal_actual S U D A R C hD hU ν hν j (X j) (hX j)] with x hx k
      simpa only [q,coordinateRelabel,projectedBaseRename_role] using hx k
    have hk : MeasurePreserving (fun x : ProductTerminalJoint F P => x.1.2)
        (productTerminalJointLaw F P ν) (ν : Measure (ℕ → ℝ)) :=
      measurePreserving_snd.comp measurePreserving_fst
    filter_upwards [hk.quasiMeasurePreserving.ae H] with x hx
    change ((phaseRole F P j x.1.1,gaussianTerminalOriginal S U D A R C hD (X j x.1.2)),
      rawWordRole j x.2) = ((phaseRole F P j x.1.1,fun k => q x.1.2 (ternaryMixedRoleLabel k j)),rawWordRole j x.2)
    rw [funext hx]
  have hm : 0 < M (O ⁻¹' Q) := by
    rw [← (hY 0).measure_preimage (hO hQ).nullMeasurableSet]
    change 0 < (productTerminalJointLaw F P ν) ((O ∘ Y 0) ⁻¹' Q)
    have hset : (O ∘ Y 0) ⁻¹' Q =ᵐ[productTerminalJointLaw F P ν]
        (Lf ⁻¹' (originalCatalogueRole F P 0 ⁻¹' Q)) :=
      (hEq 0).mono fun x e => by
        change ((O ∘ Y 0) x ∈ Q) ↔ ((originalCatalogueRole F P 0 ∘ Lf) x ∈ Q)
        rw [e]
    rw [measure_congr hset]
    change 0 < (productTerminalJointLaw F P ν) (Lf ⁻¹' (originalCatalogueRole F P 0 ⁻¹' Q))
    rw [hLf.measure_preimage (measurable_originalCatalogueRole F P 0 hQ).nullMeasurableSet]
    exact hpos
  have hj := productTerminal_sameSet S U D A R F P C X hXm ν hν hX (fun j => hγ j 0) hU hF hP hD Q hQ hm
  have he : {x | ∀ j, O (Y j x) ∈ Q} =ᵐ[productTerminalJointLaw F P ν]
      (Lf ⁻¹' {x | ∀ j, originalCatalogueRole F P j x ∈ Q}) := by
    have H : ∀ᵐ x ∂(productTerminalJointLaw F P ν), ∀ j,
        (O ∘ Y j) x = (originalCatalogueRole F P j ∘ Lf) x := ae_all_iff.mpr hEq
    filter_upwards [H] with x hx
    simp only [Set.mem_ofPred_eq,Set.mem_preimage]
    exact forall_congr' fun j => by rw [show O (Y j x) = originalCatalogueRole F P j (Lf x) from hx j]
  rw [measure_congr he] at hj
  have hAll : MeasurableSet {x | ∀ j, originalCatalogueRole F P (K := K) j x ∈ Q} := by
    rw [show {x | ∀ j, originalCatalogueRole F P (K := K) j x ∈ Q} =
      ⋂ j, (originalCatalogueRole F P (K := K) j ⁻¹' Q) from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun j => measurable_originalCatalogueRole F P j hQ
  rwa [hLf.measure_preimage hAll.nullMeasurableSet] at hj

end Green17.PhaseHaar
end

-- Green17/ResidualCatalogueAdmissible.lean
section
open Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

theorem residualCatalogue_positiveDegrees (d : ℕ → ℕ → ℕ) (hd : ∀ m k, 0 < d m k) :
    ∀ k : GlobalResidualLabel,
      0 < physicalResidualDegree (J := ℕ) (complementResidualDegree d) k := by
  rintro (⟨r,b⟩ | (⟨m,k⟩ | ⟨⟩) | (⟨m,k⟩ | ⟨⟩)) <;> first | exact Nat.one_pos | exact hd _ _

theorem residualCatalogue_primitive
    (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))
    (hA : ∀ m k, gradeClass _ U _ (A m k) ∈ rolePrimitiveSpace (fun i => Fin (N i)) U (d m k))
    (k : GlobalResidualLabel) :
    gradeClass _ U _ (physicalResidualCatalogue (fun i => Fin (N i)) U hU
      (globalPhysicalSite N hN) (complementResidualDegree d) (complementResidualFamily N d A) k) ∈
      rolePrimitiveSpace (fun i => Fin (N i)) U (physicalResidualDegree (J := ℕ) (complementResidualDegree d) k) := by
  rcases k with (⟨r,b⟩ | (⟨m,t⟩ | ⟨⟩) | (⟨m,t⟩ | ⟨⟩))
  · exact physicalRawPrimitive_primitive _ U _ b
  · exact hA m t
  · exact degree_one_is_primitive _ U _
  · exact physicalResidualFamily_primitive _ U hU _ _ (hA m t)
  · exact degree_one_is_primitive _ U _

end Green17.PhaseHaar
end

-- Green17/TernaryResidualFeatureHitting.lean
section
open Filter MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable {G B L : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))

noncomputable def phaseResidualRole (j : Fin 3) :
    ProductTerminalJoint F P → PhaseMargin (G := G) × ResidualWord false :=
  fun x => (phaseRole F P j x.1.1,fullTernaryTerminalRead j (x.1.2,x.2))

theorem measurable_phaseResidualRole (j : Fin 3) :
    Measurable (phaseResidualRole F P j) :=
  ((continuous_pullbackPhase _ _ _ _).measurable.comp (measurable_fst.comp measurable_fst)).prodMk
    (((measurable_coordinateRelabel _).comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_rawWordRole _).comp measurable_snd))

def residualCatalogueObserve :
    ProductTerminalObservation (G := G) (K := GlobalResidualLabel) →
        PhaseMargin (G := G) × ResidualWord false :=
  fun x => (x.1.1,(fun n => x.1.2 (.inr (.inr (residualKeyAt n)))),x.2)

theorem measurable_residualCatalogueObserve :
    Measurable (residualCatalogueObserve (G := G)) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((Measurable.of_eval fun n =>
      (measurable_pi_apply (.inr (.inr (residualKeyAt n)) : GlobalResidualLabel)).comp
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)

set_option maxHeartbeats 950000 in

 
theorem phaseResidual_sameSet
    (hF : Function.Injective F) (hP : ∀ s, (fun _ => s) ∈ P)
    (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (d : ℕ → ℕ → ℕ) (hd : ∀ m k, 0 < d m k)
    (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))
    (hA : ∀ m k, gradeClass _ U _ (A m k) ∈ rolePrimitiveSpace (fun i => Fin (N i)) U (d m k))
    (ξ : ProbabilityMeasure (ℕ → ℝ))
    (hξ : TernaryMixedRoleMarginals (fun i => Fin (N i)) U
      (physicalResidualDegree (J := ℕ) (complementResidualDegree d))
      (physicalResidualCatalogue (fun i => Fin (N i)) U hU (globalPhysicalSite N hN)
        (complementResidualDegree d) (complementResidualFamily N d A)) ξ)
    {T : Type*} [MeasurableSpace T] (f : PhaseMargin (G := G) × ResidualWord false → T)
    (hf : Measurable f) (Q : Set T) (hQ : MeasurableSet Q)
    (hpos : 0 < ((productTerminalJointLaw F P ξ).map (f ∘ phaseResidualRole F P 0)) Q) :
    0 < (productTerminalJointLaw F P ξ) {x | ∀ j, f (phaseResidualRole F P j x) ∈ Q} := by
  let S := fun i => Fin (N i)
  let D := physicalResidualDegree (J := ℕ) (complementResidualDegree d)
  let B := physicalResidualCatalogue S U hU (globalPhysicalSite N hN)
    (complementResidualDegree d) (complementResidualFamily N d A)
  let z : GlobalResidualLabel := .inr (.inl (.inr ()))
  have hz : D z = 1 := rfl
  have hBz : transportGradeFamilies (FullRoleSpace N) hz (B z) = 0 := rfl
  rw [Measure.map_apply (hf.comp (measurable_phaseResidualRole F P 0)) hQ] at hpos
  let Q' := (f ∘ residualCatalogueObserve) ⁻¹' Q
  have hQ' : MeasurableSet Q' := (hf.comp measurable_residualCatalogueObserve) hQ
  exact originalCatalogue_sameSet S U D B F P hU hF hP
    (residualCatalogue_positiveDegrees d hd) (residualCatalogue_primitive N hN U hU d A hA)
    z hz hBz ξ hξ Q' hQ' hpos

end Green17.PhaseHaar
end

