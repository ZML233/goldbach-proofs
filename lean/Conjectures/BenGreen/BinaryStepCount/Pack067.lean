import Conjectures.BenGreen.BinaryStepCount.Pack075
import Conjectures.BenGreen.BinaryStepCount.Pack077
import Conjectures.BenGreen.BinaryStepCount.Pack079
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Conjectures.BenGreen.BinaryStepCount.Pack053
import Conjectures.BenGreen.BinaryStepCount.Pack056
import Conjectures.BenGreen.BinaryStepCount.Pack059
import Conjectures.BenGreen.BinaryStepCount.Pack061
import Conjectures.BenGreen.BinaryStepCount.Pack064
import Conjectures.BenGreen.BinaryStepCount.Pack065
import Conjectures.BenGreen.BinaryStepCount.Pack066

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/CascadeExactUnmarkedLaw.lean
section
open Filter MeasureTheory
open scoped Topology
namespace Green17.PhaseHaar
open Green17 SymmetricChaos CharacteristicRefinement

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))

set_option maxHeartbeats 1500000 in
theorem cascadeUnmarkedLaw_sameSet
    (hN : ∀ i, 0 < N i) (hU : (U : Filter ℕ) ≤ atTop) (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (hr : r.comp (boundedPhaseSubgroup N (U : Filter ℕ)).subtype =
      AddMonoidHom.id (boundedPhaseSubgroup N (U : Filter ℕ)))
    (ν : ProbabilityMeasure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν))
    (Q : Set ((CascadeWitnessIndex U N mark ε hε base) → ℂ)) (hQ : MeasurableSet Q)
    (hpos : 0 < (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) {z | cascadeRoleReadout N U mark ε hε base r z 0 ∈ Q}) :
    0 < (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) {z | ∀ a, (cascadeMarkedReadout N U mark ε hε base r z a).1 ∈ Q} := by
  classical
  obtain ⟨B,ξ,Z,hξ,hZ,hLow⟩ := cascadeLowTerminalLaw_eq N U mark ε hε base r hN hU hGrow ν hν
  obtain ⟨d,hd⟩ := exists_cascadeBoundedPhaseReadout N U mark ε hε base r ν hν
  let Y (x : JointRawResidualSpace) (j : ((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3)) := Z j.1 (fullTernaryTerminalRead j.2 x)
  have hY : Measurable Y := Measurable.of_eval fun j =>
    (hZ _).comp ((measurable_coordinateRelabel _).prodMap measurable_id |>.comp
      (measurable_id.prodMap (measurable_rawWordRole _)))
  let q : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) → (CascadeCompPhase N U mark ε hε base r) × (((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) → ℝ) := fun z => (z.1.1,cascadeLowReal z.2)
  let ρ : ProductTerminalJoint (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) → (CascadeCompPhase N U mark ε hε base r) × (((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) → ℝ) := fun x => (x.1.1,Y (x.1.2,x.2))
  let E := cascadeLowReadout N U mark ε hε base r d
  let η := productTerminalJointLaw (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) ξ
  let H := phaseHaar (phaseResonance (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport))
  have hq : Measurable q := (measurable_fst.comp measurable_fst).prodMk
      (continuous_cascadeLowReal.measurable.comp measurable_snd)
  have hρ : Measurable ρ := (measurable_fst.comp measurable_fst).prodMk
      (hY.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hE : Measurable E := measurable_cascadeLowReadout N U mark ε hε base r d
  have hHaar := cascadeJointLimit_haar N U mark ε hε base r hr ν hν
  let M := cascadeForgetMarks N U mark ε hε base r
  have hM := (continuous_cascadeForgetMarks N U mark ε hε base r).measurable
  letI : IsProbabilityMeasure (ν.map M).val := (ν.map M).property
  letI : IsProbabilityMeasure ((ν.map M).val.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hEq : (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))).map q = η.map ρ := by
    let p : (CascadeCompPhase N U mark ε hε base r) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ) → (CascadeCompPhase N U mark ε hε base r) × (((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) → ℝ) := Prod.map id cascadeLowReal
    have hp : Measurable p := measurable_id.prodMap continuous_cascadeLowReal.measurable
    change (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))).map (p ∘ M) = _
    rw [← Measure.map_map hp hM]
    change ((ν.map M).val.map p) = _
    change Measure.map p (ν.map (cascadeForgetMarks N U mark ε hε base r)).val = _
    calc
      _ = Measure.map p (H.prod (((ν.map M).val).map Prod.snd)) :=
        congrArg (fun (m : Measure ((CascadeCompPhase N U mark ε hε base r) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) => m.map p) hHaar
      _ = _ := by
        rw [← Measure.map_prod_map _ _ measurable_id continuous_cascadeLowReal.measurable]
        rw [Measure.map_id, Measure.map_map continuous_cascadeLowReal.measurable measurable_snd]
        have ht : (((ν.map M).val).map (cascadeLowReal ∘ Prod.snd)) =
            (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))).map ((cascadeLowReal ∘ Prod.snd) ∘ M) :=
          Measure.map_map (continuous_cascadeLowReal.measurable.comp measurable_snd) hM
        rw [ht]
        have hComp : (cascadeLowReal ∘ Prod.snd) ∘ M = cascadeLowReal ∘ (Prod.snd : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) → (PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ) := rfl
        rw [hComp, hLow]
        symm
        exact ((MeasurePreserving.id H).prod ⟨hY,rfl⟩).comp
          (measurePreserving_prodAssoc H (ξ : Measure (ℕ → ℝ)) rawJointWordLaw) |>.map_eq
  let g (z : PhaseMargin (G := ComplementPhaseGroup U (cascadePhaseArray N U mark ε hε base) r) × ResidualWord false) (j : (CascadeWitnessIndex U N mark ε hε base)) : ℂ :=
    Complex.mk (Z (.inl j,false) z.2) (Z (.inl j,true) z.2) *
      (witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j z.1 * complexPathLimit
        (fun m => Complex.mk (Z (.inr (j,d j m),false) z.2) (Z (.inr (j,d j m),true) z.2)))
  have hMk : Measurable (fun t : ℝ × ℝ => Complex.mk t.1 t.2) :=
    Complex.equivRealProdCLM.symm.continuous.measurable
  have hg : Measurable g := Measurable.of_eval fun j =>
    (hMk.comp (((hZ _).comp measurable_snd).prodMk ((hZ _).comp measurable_snd))).mul
      (((continuous_witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j).measurable.comp measurable_fst).mul
        (measurable_complexPathLimit.comp (Measurable.of_eval fun m =>
          hMk.comp (((hZ _).comp measurable_snd).prodMk ((hZ _).comp measurable_snd)))))
  have hEg (x) (a : Fin 3) :
      E (ρ x) a = g (phaseResidualRole (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) (progressionCountingRole a) x) := rfl
  have hAeq := cascadeLowReadout_ae N U mark ε hε base r ν d hd
  let a₀ := progressionCountingRole.symm 0
  have hPerm : progressionCountingRole a₀ = 0 := progressionCountingRole.apply_symm_apply 0
  have hEvent (s : Set (Fin 3 → (CascadeWitnessIndex U N mark ε hε base) → ℂ)) (hs : MeasurableSet s) :
      (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) {z | (fun a => (cascadeMarkedReadout N U mark ε hε base r z a).1) ∈ s} =
      η {z | E (ρ z) ∈ s} := by
    have hset : {z | (fun a => (cascadeMarkedReadout N U mark ε hε base r z a).1) ∈ s} =ᵐ[(ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))]
        ((E ∘ q) ⁻¹' s) := hAeq.symm.mono fun x hx => by
          change ((fun a => (cascadeMarkedReadout N U mark ε hε base r x a).1) ∈ s) ↔ ((E ∘ q) x ∈ s)
          exact iff_of_eq (congrArg (fun y : Fin 3 → (CascadeWitnessIndex U N mark ε hε base) → ℂ => y ∈ s) hx)
    rw [measure_congr hset,← Measure.map_apply (hE.comp hq) hs,← Measure.map_map hE hq,hEq,
      Measure.map_map hE hρ,Measure.map_apply (hE.comp hρ) hs]
    rfl
  have hp : 0 < (η.map (g ∘ phaseResidualRole (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) 0)) Q := by
    rw [Measure.map_apply (hg.comp (measurable_phaseResidualRole (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) 0)) hQ]
    have hc := hEvent ((fun z => z a₀) ⁻¹' Q) ((measurable_pi_apply a₀) hQ)
    simp only [Set.mem_preimage,hEg,hPerm] at hc
    change (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) {z | cascadeRoleReadout N U mark ε hε base r z (progressionCountingRole a₀) ∈ Q} =
       η _ at hc
    rw [hPerm] at hc
    exact hc ▸ hpos
  let p m := fun a => physicalPadForm N U m (B m a)
  let D m := catalogueDegrees U (FullRoleSpace N) (p m)
  let C m := catalogueFamilies U (FullRoleSpace N) (p m)
  have hdiag (s : Fin 3) : (fun _ => s) ∈ (ternaryPhaseSupport) := by simp [ternaryPhaseSupport,ternaryAtomSupport]
  have hHit := phaseResidual_sameSet (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) (complementPhaseInclusion_injective U (cascadePhaseArray N U mark ε hε base) r) hdiag
    N hN U hU D (fun m => catalogueDegrees_pos _ _ _) C (fun m => catalogueFamilies_primitive _ _ _)
      ξ hξ g hg Q hQ hp
  let allS : Set (Fin 3 → (CascadeWitnessIndex U N mark ε hε base) → ℂ) := {z | ∀ a, z a ∈ Q}
  have hall : MeasurableSet allS := by
    rw [show allS = ⋂ a : Fin 3, (fun z : Fin 3 → (CascadeWitnessIndex U N mark ε hε base) → ℂ => z a) ⁻¹' Q from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun a => (measurable_pi_apply a) hQ
  have he := hEvent allS hall
  change 0 < (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) {z | (fun a => (cascadeMarkedReadout N U mark ε hε base r z a).1) ∈ allS}
  rw [he]
  convert hHit using 2
  ext x
  simp only [allS,Set.mem_ofPred_eq,hEg]
  constructor
  · intro h a
    simpa only [Equiv.apply_symm_apply] using h (progressionCountingRole.symm a)
  · intro h a
    exact h (progressionCountingRole a)

end Green17.PhaseHaar
end
