import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Conjectures.BenGreen.BinaryStepCount.Pack053
import Conjectures.BenGreen.BinaryStepCount.Pack056
import Conjectures.BenGreen.BinaryStepCount.Pack059
import Conjectures.BenGreen.BinaryStepCount.Pack061
import Conjectures.BenGreen.BinaryStepCount.Pack064
import Conjectures.BenGreen.BinaryStepCount.Pack065
import Conjectures.BenGreen.BinaryStepCount.Pack066

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/CountableRealCharacteristicLaw.lean
section
open MeasureTheory ProbabilityTheory Filter WithLp
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement
open Green17

 
theorem countableRealLaw_eq_of_characteristic {K : Type*}
    (μ ν : Measure (K → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (s : Finset K) (β : s → ℝ),
      (∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂μ) =
        ∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂ν) :
    μ = ν := by
  classical
  apply countableObservation_measure_ext
  intro s
  let Q (x : K → ℝ) : EuclideanSpace ℝ s := toLp 2 (finiteObservation s x)
  let e := MeasurableEquiv.toLp 2 (s → ℝ)
  have hQ : Measurable Q := e.measurable.comp (measurable_finiteObservation s)
  have fm (ρ : Measure (K → ℝ)) [IsFiniteMeasure ρ] : IsFiniteMeasure (ρ.map Q) := inferInstance
  have : IsFiniteMeasure (μ.map Q) := fm μ
  have : IsFiniteMeasure (ν.map Q) := fm ν
  have heq : μ.map Q = ν.map Q := by
    apply Measure.ext_of_charFun
    funext t
    have H (ρ : Measure (K → ℝ)) : charFun (ρ.map Q) t =
        ∫ x, smoothPhase 1 (∑ j : s, t j * x j.val) ∂ρ := by
      rw [charFun_apply, integral_map hQ.aemeasurable (by fun_prop)]
      apply integral_congr_ae
      filter_upwards with x
      simp [Q, finiteObservation, smoothPhase, PiLp.inner_apply, mul_comm]
    rw [H μ,H ν,h s]
  have hh := congrArg (fun p : Measure (EuclideanSpace ℝ s) => p.map e.symm) heq
  simpa only [Measure.map_map e.symm.measurable hQ,show e.symm ∘ Q = finiteObservation s from
    funext fun x => e.symm_apply_apply (finiteObservation s x)] using hh

end Green17.CharacteristicRefinement

open MeasureTheory Filter
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement
open Green17

 
theorem countableRealLaw_eq_of_characteristic_tendsto {K I : Type*} [Countable K]
    {l : Filter I} [l.NeBot] (μs : I → ProbabilityMeasure (K → ℝ))
    (μ : ProbabilityMeasure (K → ℝ)) (ν : Measure (K → ℝ)) [IsFiniteMeasure ν]
    (hμ : Tendsto μs l (𝓝 μ))
    (hν : ∀ (s : Finset K) (β : s → ℝ),
      Tendsto (fun i => ∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂(μs i : Measure (K → ℝ)))
        l (𝓝 (∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂ν))) :
    (μ : Measure (K → ℝ)) = ν := by
  apply countableRealLaw_eq_of_characteristic
  intro s β
  let f : (K → ℝ) → ℂ := fun x => smoothPhase 1 (∑ j : s, β j * x j.val)
  have hf : Continuous f := by unfold f smoothPhase; fun_prop
  let g : BoundedContinuousFunction (K → ℝ) ℂ := ⟨⟨f,hf⟩,⟨2,fun x y => by
    rw [dist_eq_norm]
    simpa only [f,smoothPhase_norm,one_add_one_eq_two] using norm_sub_le (f x) (f y)⟩⟩
  have H := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ g
  exact tendsto_nhds_unique H (hν s β)

end Green17.CharacteristicRefinement
end

-- Green17/CascadeLowTerminalLaw.lean
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 SymmetricChaos CharacteristicRefinement HermiteProduct

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))

abbrev LowCascadeIndex (α : Type*) := α ⊕ (α × ℕ)

def lowCascadeSlot {α : Type*} : LowCascadeIndex α → PhaseObservationIndex α
  | .inl j => .inl (.inl j)
  | .inr j => .inr j

def cascadeLowComplex {α : Type*} (z : PhaseObservationIndex α × Fin 3 → ℂ)
    (j : LowCascadeIndex α × Fin 3) : ℂ := z (lowCascadeSlot j.1,j.2)

def cascadeLowReal {α : Type*} (z : PhaseObservationIndex α × Fin 3 → ℂ)
    (j : (LowCascadeIndex α × Bool) × Fin 3) : ℝ :=
  if j.1.2 then (cascadeLowComplex z (j.1.1,j.2)).im else (cascadeLowComplex z (j.1.1,j.2)).re

theorem continuous_cascadeLowReal {α : Type*} : Continuous (cascadeLowReal (α := α)) := by
  apply continuous_pi
  intro j
  rw [show (fun x => cascadeLowReal x j) = (if j.1.2 then Complex.im else Complex.re) ∘
    (fun x : PhaseObservationIndex α × Fin 3 → ℂ => x (lowCascadeSlot j.1.1,j.2)) from by
      funext x; by_cases h : j.1.2 = true <;> simp [cascadeLowReal,cascadeLowComplex,h]]
  exact (by split <;> fun_prop : Continuous (if j.1.2 then Complex.im else Complex.re)).comp (continuous_apply _)

set_option maxHeartbeats 2400000 in

 
theorem cascadeLowTerminalLaw_eq
    (hN : ∀ i, 0 < N i) (hU : (U : Filter ℕ) ≤ atTop) (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (ν : ProbabilityMeasure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν)) :
    ∃ (B : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ξ : ProbabilityMeasure (ℕ → ℝ))
      (Z : LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool → ResidualWord false → ℝ),
      let p m := fun a => physicalPadForm N U m (B m a)
      let d m := catalogueDegrees U (FullRoleSpace N) (p m)
      let C m := catalogueFamilies U (FullRoleSpace N) (p m)
      TernaryMixedRoleMarginals (fun i => Fin (N i)) U
        (physicalResidualDegree (J := ℕ) (complementResidualDegree d))
        (physicalResidualCatalogue (fun i => Fin (N i)) U hU (globalPhysicalSite N hN)
          (complementResidualDegree d) (complementResidualFamily N d C)) ξ ∧
      (∀ j, Measurable (Z j)) ∧
      (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))).map (cascadeLowReal ∘ Prod.snd) =
        (((ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw).map
          (fun (x : JointRawResidualSpace) (j : ((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3)) => Z j.1 (fullTernaryTerminalRead j.2 x))) := by
  classical
  let d (j : LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base)) := cascadeObservationDegree N U mark ε hε base (lowCascadeSlot j)
  let g (j : LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base)) := (cascadeObservation N U mark ε hε base r) (lowCascadeSlot j)
  have hDegree (j : LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base)) (i) (k) (h : d j < ternaryWordDegree k) :
      complexTernaryCoeff (g j i) k = 0 := by
    rcases j with j | ⟨j,e⟩
    · exact cascadePolynomial_high_zero N U mark ε hε base j i k h
    · exact ternaryDegreeProject_high_zero e (boundedWitnessPhase U (cascadePhaseArray N U mark ε hε base) r j i) k h
  have hE (j : LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base)) (i) : CharacteristicQuantization.energy
      (tensorWordMass ternaryNoiseWeight) (g j i) ≤ 1 :=
    cascadeObservation_energy N U mark ε hε base r (lowCascadeSlot j) i
  obtain ⟨B,ξ,Z,hξ,hZ,hTest⟩ := exists_originalTernary_terminalLaw N hN U hU hGrow
    (encodedComplexWitnessCoefficients g) (encodedComplexWitnessDegrees d)
    (encodedComplexWitnessCoefficients_high_zero g d hDegree) (fun _ => 1) (fun _ => by norm_num)
    (encodedComplexWitnessCoefficients_energy g hE)
  let Z' (j : LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) := Z (Encodable.encode j)
  let q : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) → (((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) → ℝ) := cascadeLowReal ∘ Prod.snd
  let Y (x : JointRawResidualSpace) (j : ((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3)) := Z' j.1 (fullTernaryTerminalRead j.2 x)
  let η := ((ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw).map Y
  let hq : Continuous q := continuous_cascadeLowReal.comp continuous_snd
  have hμ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hν hq
  refine ⟨B,ξ,Z',hξ,fun j => hZ _,?_⟩
  change (ν.map q).val = η
  apply countableRealLaw_eq_of_characteristic_tendsto _ (ν.map q) η hμ
  intro s β
  let emb : ((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) ↪ ℕ × Fin 3 :=
    ⟨fun j => (Encodable.encode j.1,j.2),fun a b h =>
      Prod.ext (Encodable.encode_injective (congrArg (Prod.fst : ℕ × Fin 3 → ℕ) h)) (congrArg (Prod.snd : ℕ × Fin 3 → Fin 3) h)⟩
  let S' := s.map emb
  let e : s ≃ S' := Finset.equivMap emb s
  let β' : S' → ℝ := β ∘ e.symm
  have ene (j : s) : (e j).val = emb j.val := rfl
  have hβ (j : s) : β' (e j) = β j := by simp [β']
  have hmono := hTest S' β' 1
  have ht₀ : Continuous (fun x : ((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) → ℝ => smoothPhase 1 (∑ j : s, β j * x j.val)) := by
    unfold smoothPhase
    fun_prop
  have H (n : ℕ) : hybridCharacteristic (fun _ : Fin (N n) => false)
      (fun j : S' => encodedComplexWitnessCoefficients g j.val.1 n)
      (fun j : S' => j.val.2) β' 1 =
      ∫ x, smoothPhase 1 (∑ j : s, β j * x j.val)
        ∂(((cascadeJointEmpirical N U mark ε hε base r n).map q : ProbabilityMeasure _) : Measure (((LowCascadeIndex (CascadeWitnessIndex U N mark ε hε base) × Bool) × Fin 3) → ℝ)) := by
    change _ = ∫ x, _ ∂(((cascadeJointEmpirical N U mark ε hε base r n) : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))).map q)
    rw [integral_map hq.measurable.aemeasurable ht₀.measurable.aestronglyMeasurable]
    rw [show (cascadeJointEmpirical N U mark ε hε base r n : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) =
      (Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure ternaryPhaseSupport)).map
        (cascadeJointObservation N U mark ε hε base r n) from rfl]
    have ht : Continuous (fun x : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) => smoothPhase 1 (∑ j : s, β j * q x j.val)) := by
      unfold smoothPhase
      fun_prop
    rw [integral_map (measurable_of_finite _).aemeasurable ht.measurable.aestronglyMeasurable]
    unfold hybridCharacteristic
    change (∫ x, _ ∂(Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure ternaryPhaseSupport))) =
      ∫ x, _ ∂(Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    symm
    apply Fintype.sum_equiv e
    intro j
    rw [hβ,ene]
    change β j * (if j.val.1.2 then (g j.val.1.1 n _).im else (g j.val.1.1 n _).re) =
      β j * jointHybridPolynomial (fun _ : Fin (N n) => false) j.val.2 (encodedComplexWitnessCoefficients g
        (Encodable.encode j.val.1) n) x
    rw [encodedComplexWitnessCoefficients_read]
    rfl
  have hY : Measurable Y := Measurable.of_eval fun j =>
    (hZ _).comp ((measurable_coordinateRelabel _).prodMap measurable_id |>.comp
      (measurable_id.prodMap (measurable_rawWordRole _)))
  have hLim : (∫ x, smoothPhase 1 (∑ j : S',
      β' j * Z j.val.1 (fullTernaryTerminalRead j.val.2 x))
          ∂((ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw)) =
      ∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂η := by
    unfold η
    rw [integral_map hY.aemeasurable ht₀.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    symm
    apply Fintype.sum_equiv e
    intro j
    rw [hβ,ene]
    rfl
  rw [hLim] at hmono
  exact hmono.congr' (.of_forall H)

end Green17.PhaseHaar
end

