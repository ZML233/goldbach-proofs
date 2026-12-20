import Mathlib.SetTheory.Cardinal.Free
import Conjectures.BenGreen.BinaryStepCount.Pack018
import Conjectures.BenGreen.BinaryStepCount.Pack020
import Conjectures.BenGreen.BinaryStepCount.Pack051
import Conjectures.BenGreen.BinaryStepCount.Pack052
import Conjectures.BenGreen.BinaryStepCount.Pack053
import Conjectures.BenGreen.BinaryStepCount.Pack065

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/CountablePhaseSplitting.lean
section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Green17.PhaseHaar

variable {J : Type*} [Countable J] {N : ℕ → ℕ} (U : Ultrafilter ℕ)
variable (A : J → Fin 3 → ScalarPhaseArray N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
variable (hr : r.comp (boundedPhaseSubgroup N (U : Filter ℕ)).subtype =
  AddMonoidHom.id (boundedPhaseSubgroup N (U : Filter ℕ)))

def boundedPhaseFamily (j : J) (s : Fin 3) : ScalarPhaseArray N :=
  (r (A j s)).val

def complementaryPhaseFamily (j : J) (s : Fin 3) : ScalarPhaseArray N :=
  A j s - boundedPhaseFamily U A r j s

def complementaryPhaseLift : FreeAbelianGroup J →+ (Fin 3 → ScalarPhaseArray N) :=
  FreeAbelianGroup.lift (complementaryPhaseFamily U A r)

abbrev ComplementPhaseGroup := (complementaryPhaseLift U A r).range

def complementPhaseInclusion :
    ComplementPhaseGroup U A r →+ (Fin 3 → ScalarPhaseArray N) :=
  (complementaryPhaseLift U A r).range.subtype

theorem complementPhaseInclusion_injective : Function.Injective (complementPhaseInclusion U A r) :=
  Subtype.val_injective

instance complementPhaseGroup_countable : Countable (ComplementPhaseGroup U A r) :=
  (AddMonoidHom.rangeRestrict_surjective (complementaryPhaseLift U A r)).countable

def complementPhaseIndex (j : J) : ComplementPhaseGroup U A r :=
  (complementaryPhaseLift U A r).rangeRestrict (FreeAbelianGroup.of j)

theorem complementPhaseIndex_apply (j : J) (s : Fin 3) :
    complementPhaseInclusion U A r (complementPhaseIndex U A r j) s =
      complementaryPhaseFamily U A r j s := by
  change complementaryPhaseLift U A r (FreeAbelianGroup.of j) s = _
  simp [complementaryPhaseLift]

include hr in
theorem complementPhaseInclusion_ker (g : ComplementPhaseGroup U A r) (s : Fin 3) :
    complementPhaseInclusion U A r g s ∈ r.ker := by
  obtain ⟨g,hg⟩ := g
  obtain ⟨q,rfl⟩ := hg
  change complementaryPhaseLift U A r q s ∈ r.ker
  induction q using FreeAbelianGroup.induction_on with
  | zero => simp
  | of j =>
    rw [show complementaryPhaseLift U A r (FreeAbelianGroup.of j) s =
      complementaryPhaseFamily U A r j s from complementPhaseIndex_apply U A r j s]
    exact phase_complement_mem_ker r hr (A j s)
  | neg q ih =>
    rw [map_neg, Pi.neg_apply]
    exact r.ker.neg_mem ih
  | add p q hp hq =>
    rw [map_add,Pi.add_apply]
    exact r.ker.add_mem hp hq

theorem complementPhaseInclusion_anchor (hA : ∀ j, A j 0 = 0)
    (g : ComplementPhaseGroup U A r) :
    complementPhaseInclusion U A r g 0 = 0 := by
  obtain ⟨g,hg⟩ := g
  obtain ⟨q,rfl⟩ := hg
  change complementaryPhaseLift U A r q 0 = 0
  induction q using FreeAbelianGroup.induction_on with
  | zero => simp
  | of j =>
    rw [show complementaryPhaseLift U A r (FreeAbelianGroup.of j) 0 =
      complementaryPhaseFamily U A r j 0 from complementPhaseIndex_apply U A r j 0]
    simp [complementaryPhaseFamily,boundedPhaseFamily,hA]
  | neg q ih => simp [ih]
  | add p q hp hq => simp [hp,hq]

theorem boundedPhaseFamily_eventually_energy (j : J) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ᶠ n in (U : Filter ℕ),
      (∑ i, ∑ s : Fin 3, ternaryNoiseWeight s * ‖boundedPhaseFamily U A r j s n i‖^2) ≤ E₀ := by
  have hk (s : Fin 3) : (r (A j s)).val ∈ (boundedPhaseSubgroup N (U : Filter ℕ)) := (r (A j s)).property
  choose M hM using hk
  refine ⟨∑ s, max (M s) 0,Finset.sum_nonneg fun _ _ => le_max_right _ _,?_⟩
  have hf : ∀ᶠ n in (U : Filter ℕ), ∀ s, scalarPhaseEnergy (boundedPhaseFamily U A r j s) n ≤ M s :=
    Filter.eventually_all.mpr hM
  filter_upwards [hf] with n hn
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  refine (le_trans ?_ (hn s)).trans (le_max_left _ _)
  unfold scalarPhaseEnergy
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_of_le_one_left (sq_nonneg _)
  fin_cases s <;> norm_num [ternaryNoiseWeight]

end Green17.PhaseHaar
end

-- Green17/PhaseWitnessFactorization.lean
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17

variable {J : Type*} [Countable J] {N : ℕ → ℕ}

 
noncomputable def phaseWitnessArray
    (P : J → ∀ n, UnitPhaseWord (Fin (N n)) (Fin 3))
    (j : J) (s : Fin 3) (n : ℕ) (i : Fin (N n)) : AddCircle (1 : ℝ) :=
  if s = 0 then 0 else
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm ⟨(P j n).val i s,mem_sphere_zero_iff_norm.mpr ((P j n).property i s)⟩

theorem phaseWitnessArray_anchor
    (P : J → ∀ n, UnitPhaseWord (Fin (N n)) (Fin 3)) (j : J) :
    phaseWitnessArray P j 0 = 0 := by
  funext n i
  simp [phaseWitnessArray]

theorem phaseWitnessArray_eval (P : J → ∀ n, UnitPhaseWord (Fin (N n)) (Fin 3))
    (j : J) (n : ℕ) (h : ∀ i, (P j n).val i 0 = 1) (i : Fin (N n)) (s : Fin 3) :
    (AddCircle.toCircle (phaseWitnessArray P j s n i) : ℂ) = (P j n).val i s := by
  by_cases hs : s = 0
  · subst s
    simp [phaseWitnessArray,h]
  · rw [phaseWitnessArray,if_neg hs]
    let h := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
    let z : Circle := ⟨(P j n).val i s,mem_sphere_zero_iff_norm.mpr ((P j n).property i s)⟩
    have e := congrArg (fun c : Circle => (c : ℂ)) (h.apply_symm_apply z)
    change (h (h.symm z) : ℂ) = (z : ℂ) at e
    simpa only [h,AddCircle.homeomorphCircle_apply] using e

variable (U : Ultrafilter ℕ)
variable (A : J → Fin 3 → ScalarPhaseArray N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))

noncomputable def boundedWitnessPhase (j : J) (n : ℕ) (w : Fin (N n) → Fin 3) : ℂ :=
  ∏ i, (AddCircle.toCircle (boundedPhaseFamily U A r j (w i) n i) : ℂ)

theorem boundedWitnessPhase_norm (j : J) (n : ℕ) (w : Fin (N n) → Fin 3) :
    ‖boundedWitnessPhase U A r j n w‖ = 1 := by
  simp [boundedWitnessPhase,norm_prod,Circle.norm_coe]

noncomputable def witnessPhaseCharacter (j : J) (p : phaseDual (⊥ : AddSubgroup (ComplementPhaseGroup U A r))) : ℂ :=
  (AddCircle.toCircle (p.val (complementPhaseIndex U A r j)) : ℂ)

theorem continuous_witnessPhaseCharacter (j : J) : Continuous (witnessPhaseCharacter U A r j) :=
  continuous_subtype_val.comp (continuous_evalPhase (⊥ : AddSubgroup (ComplementPhaseGroup U A r)) _)

theorem wordPhase_role_character (j : J) (n : ℕ) (w : Fin (N n) → (ternaryPhaseSupport)) (a : Fin 3) :
    witnessPhaseCharacter U A r j (phaseRole (complementPhaseInclusion U A r) (ternaryPhaseSupport) a (wordPhase (complementPhaseInclusion U A r) (ternaryPhaseSupport) n w)) =
      ∏ i, (AddCircle.toCircle (complementaryPhaseFamily U A r j ((w i).val a) n i) : ℂ) := by
  change (AddCircle.toCircle ((wordPhase (complementPhaseInclusion U A r) (ternaryPhaseSupport) n w).val (roleEmbed a (complementPhaseIndex U A r j))) : ℂ) = _
  rw [wordPhase_character]
  apply Finset.prod_congr rfl
  intro i _
  have H : atomArray (complementPhaseInclusion U A r) (ternaryPhaseSupport) (roleEmbed a (complementPhaseIndex U A r j)) (w i) =
      (complementPhaseInclusion U A r) (complementPhaseIndex U A r j) ((w i).val a) := by
    unfold atomArray roleEmbed
    simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,apply_ite (fun g => (complementPhaseInclusion U A r) g _),map_zero,Pi.zero_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [H, complementPhaseIndex_apply]

theorem wordPhase_witness_factorization (j : J) (n : ℕ) (w : Fin (N n) → (ternaryPhaseSupport)) (a : Fin 3) :
    (∏ i, (AddCircle.toCircle (A j ((w i).val a) n i) : ℂ)) =
      witnessPhaseCharacter U A r j (phaseRole (complementPhaseInclusion U A r) (ternaryPhaseSupport) a (wordPhase (complementPhaseInclusion U A r) (ternaryPhaseSupport) n w)) *
        boundedWitnessPhase U A r j n (fun i => (w i).val a) := by
  rw [wordPhase_role_character, boundedWitnessPhase, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Circle.coe_mul,← AddCircle.toCircle_add]
  congr 2
  change A j ((w i).val a) n i =
      A j ((w i).val a) n i - boundedPhaseFamily U A r j ((w i).val a) n i +
        boundedPhaseFamily U A r j ((w i).val a) n i
  exact (sub_add_cancel _ _).symm

theorem boundedWitnessPhase_anchor (hA : ∀ j, A j 0 = 0) (j : J) :
    boundedPhaseFamily U A r j 0 = 0 := by
  simp [boundedPhaseFamily,hA]

theorem complementPhase_hypotheses
    (hr : r.comp (boundedPhaseSubgroup N (U : Filter ℕ)).subtype =
      AddMonoidHom.id (boundedPhaseSubgroup N (U : Filter ℕ))) :
    (∀ a ∈ r.ker, a ∈ boundedPhaseSubgroup N (U : Filter ℕ) → a = 0) ∧
    (∀ g s, (complementPhaseInclusion U A r) g s ∈ r.ker) ∧ Function.Injective (complementPhaseInclusion U A r) := by
  exact ⟨fun _ hK hE => phase_relation_eq_zero r hr hE hK,
    complementPhaseInclusion_ker U A r hr,complementPhaseInclusion_injective U A r⟩

end Green17.PhaseHaar
end

-- Green17/CharacteristicExactMarkedTables.lean
section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace Green17.CharacteristicModel
open Green17 CharacteristicRefinement AtomFreeGrid
open Classical

 
theorem levelApproximation_of_joint_marked
    {ι : Type} {n : ι → ℕ} {l : Filter ι} [l.NeBot]
    (mark : ∀ i, TWord (n i) → Bool) (C : CharacteristicLevel n)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [BorelSpace (X × Bool)] [OpensMeasurableSpace (Fin 3 → X × Bool)]
    [HasOuterApproxClosed (X × Bool)] [HasOuterApproxClosed (Fin 3 → X × Bool)]
    [MeasurableSpace C.Cells] [MeasurableSingletonClass C.Cells]
    (obs : ∀ i, TWord (n i) → X) (a : X → C.Cells) (ha : Measurable a)
    (he : ∀ᶠ i in l, ∀ x, a (obs i x) = C.label i x)
    (μ : ProbabilityMeasure (X × Bool)) (ν : ProbabilityMeasure (Fin 3 → X × Bool))
    (hν : Tendsto (fun i => tripleEmpiricalProbability (fun x => (obs i x,mark i x))) l (𝓝 ν))
    (hRole : ∀ j, ν.map (fun z => z j) = μ)
    (hCell : ∀ b : C.Cells, (μ : Measure (X × Bool)) (frontier ((a ∘ Prod.fst) ⁻¹' {b})) = 0) :
    Tendsto (fun i => selfTernaryCorr (levelApproximation mark C i)) l
      (𝓝 (Complex.ofReal (∫ z : Fin 3 → X × Bool,
        modelCellMean μ (a ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a (z 0).1) *
        modelCellMean μ (a ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a (z 1).1) *
        modelCellMean μ (a ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a (z 2).1) ∂(ν : Measure _)))) := by
  let Ω := X × Bool
  let F (i : ι) (x : TWord (n i)) : Ω := (obs i x,mark i x)
  let b : Ω → C.Cells := a ∘ Prod.fst
  have hb : Measurable b := ha.comp measurable_fst
  have hMarg : Tendsto (fun i => empiricalProbability (tensorWordMass ternaryNoiseWeight)
      (ternaryWordMass_mem (n i)).1 (ternaryWordMass_mem (n i)).2 (F i)) l (𝓝 μ) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hν (continuous_apply (0 : Fin 3))
    rw [hRole 0] at h
    exact h.congr' (.of_forall fun i => tripleEmpiricalProbability_role (F i) 0)
  have hEmp : ∀ᶠ i in l, (fun x => b (F i x)) = C.label i := he.mono fun _ hi => funext hi
  let T := tableLimit_of_marked_empirical (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
    (fun i => (ternaryWordMass_mem (n i)).1) (fun i => (ternaryWordMass_mem (n i)).2)
    F b Prod.snd continuous_snd μ hMarg
      (fun y => (measurableSet_singleton y).preimage hb) hCell
  let T' : TableLimit l (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
      (fun i x => if mark i x then 1 else 0) C.label := {
    masses := T.masses
    moments := T.moments
    mass_tendsto := fun y => (T.mass_tendsto y).congr' (hEmp.mono fun _ hi => by rw [hi])
    moment_tendsto := fun y => (T.moment_tendsto y).congr' (hEmp.mono fun _ hi => by rw [hi]) }
  let Q (d : Fin 3 → C.Cells) : Set (Fin 3 → Ω) := {z | ∀ j, b (z j) = d j}
  have hQ (d : Fin 3 → C.Cells) : MeasurableSet (Q d) := by
    rw [show Q d = ⋂ j, (fun (z : Fin 3 → Ω) => z j) ⁻¹' (b ⁻¹' {d j}) from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun j => ((measurableSet_singleton _).preimage hb).preimage (measurable_pi_apply j)
  have hn (d : Fin 3 → C.Cells) : (ν : Measure (Fin 3 → Ω)) (frontier (Q d)) = 0 := by
    rw [show Q d = ⋂ j, (fun (z : Fin 3 → Ω) => z j) ⁻¹' (b ⁻¹' {d j}) from Set.ofPred_forall _]
    let E (j : Fin 3) := (fun (z : Fin 3 → Ω) => z j) ⁻¹' (b ⁻¹' {d j})
    change (ν : Measure _) (frontier (⋂ j, E j)) = 0
    rw [show (⋂ j, E j) = ⋂ j ∈ (Finset.univ : Finset (Fin 3)), E j from by simp]
    apply null_frontier_finset_inter
    intro j _
    let p : (Fin 3 → Ω) → Ω := fun z => z j
    have hp : Continuous p := continuous_apply j
    apply measure_mono_null (hp.frontier_preimage_subset _)
    rw [← Measure.map_apply hp.measurable measurableSet_frontier,← ProbabilityMeasure.toMeasure_map ν,
      show ν.map p = μ from hRole j]
    exact hCell _
  have hCount (d : Fin 3 → C.Cells) : Tendsto (fun i => jointTernaryCells (C.label i) d) l
      (𝓝 ((ν : Measure (Fin 3 → Ω)).real (Q d))) := by
    have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν (hn d)
    have H' := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure (Fin 3 → Ω)) (Q d))).comp H
    apply H'.congr'
    filter_upwards [hEmp] with i hi
    have h := tripleEmpiricalProbability_cell (F i) b d (hQ d)
    rwa [show b ∘ F i = C.label i from hi] at h
  have hMain := levelApproximation_tendsto_indicator_table mark C T' _ hCount
  convert hMain using 2
  congr 1
  have Htab := modelCellMean_three_role_table (μ : Measure Ω) (ν : Measure (Fin 3 → Ω))
    b hb (Prod.snd ⁻¹' ({true} : Set Bool)) (fun z => z 0) (fun z => z 1) (fun z => z 2)
    (measurable_pi_apply _) (measurable_pi_apply _) (measurable_pi_apply _)
  refine Htab.trans ?_
  apply Finset.sum_congr rfl
  intro d _
  have hr : ((fun z : Fin 3 → Ω => roleWord (b (z 0)) (b (z 1)) (b (z 2))) ⁻¹' {d}) = Q d := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Q,Set.mem_ofPred_eq,funext_iff]
    exact forall_congr' fun j => by fin_cases j <;> rfl
  rw [hr]
  try simp only [T', T, tableLimit_of_marked_empirical, modelCellMean, measureReal_def]
  try rfl

end Green17.CharacteristicModel
end

-- Green17/CascadePhaseObservation.lean
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)

noncomputable def cascadePolynomial (j : (CascadeWitnessIndex U N mark ε hε base)) (n : ℕ) : TWord (N n) → ℂ :=
  ternaryDegreeProject ((characteristicCascadeStep U N mark ε hε base) j.1).D
    (cappedComplexObservation (fun _ => tensorWordMass ternaryNoiseWeight) (fun j : (CascadeWitnessIndex U N mark ε hε base) => ((cascadeWitnessData U N mark ε hε base) j).poly) j n)

noncomputable def cascadePhaseArray (j : (CascadeWitnessIndex U N mark ε hε base)) : Fin 3 → ScalarPhaseArray N :=
  phaseWitnessArray (fun j : (CascadeWitnessIndex U N mark ε hε base) => ((cascadeWitnessData U N mark ε hε base) j).phase) j

theorem cascadePolynomial_eventually_eq (j : (CascadeWitnessIndex U N mark ε hε base)) :
    ∀ᶠ n in (U : Filter ℕ), cascadePolynomial N U mark ε hε base j n = ((cascadeWitnessData U N mark ε hε base) j).poly n := by
  have hE : ∀ᶠ n in (U : Filter ℕ), CharacteristicQuantization.energy
      (tensorWordMass ternaryNoiseWeight) (((cascadeWitnessData U N mark ε hε base) j).poly n) ≤ 1 := by
    filter_upwards [((cascadeWitnessData U N mark ε hε base) j).good] with n hn
    simpa only [CharacteristicQuantization.energy,norm_mul,wordProductTest,norm_prod,
      (((cascadeWitnessData U N mark ε hε base) j).phase n).property,Finset.prod_const_one,mul_one] using hn.2.2
  have H := cappedComplexObservation_eventually_eq (fun _ => tensorWordMass ternaryNoiseWeight)
      (fun j : (CascadeWitnessIndex U N mark ε hε base) => ((cascadeWitnessData U N mark ε hε base) j).poly) j hE
  filter_upwards [H,((cascadeWitnessData U N mark ε hε base) j).good] with n he hn
  unfold cascadePolynomial
  rw [he]
  exact ternaryDegreeProject_eq_of_high_zero _ _ hn.2.1

theorem cascadePolynomial_high_zero (j : (CascadeWitnessIndex U N mark ε hε base)) (n : ℕ) (k : TWord (N n))
    (hk : ((characteristicCascadeStep U N mark ε hε base) j.1).D < ternaryWordDegree k) :
    complexTernaryCoeff (cascadePolynomial N U mark ε hε base j n) k = 0 :=
  ternaryDegreeProject_high_zero _ _ _ hk

theorem cascadePolynomial_energy (j : (CascadeWitnessIndex U N mark ε hε base)) (n : ℕ) :
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (cascadePolynomial N U mark ε hε base j n) ≤ 1 :=
  (ternaryDegreeProject_energy_le _ _).trans (cappedComplexObservation_energy
    (fun _ => tensorWordMass ternaryNoiseWeight) (fun j : (CascadeWitnessIndex U N mark ε hε base) => ((cascadeWitnessData U N mark ε hε base) j).poly) j n)

variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))

 
abbrev PhaseObservationIndex (W : Type*) := (W ⊕ W) ⊕ (W × ℕ)

noncomputable def cascadeObservation (t : PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base)) (n : ℕ) :
    TWord (N n) → ℂ :=
  match t with
  | .inl (.inl j) => cascadePolynomial N U mark ε hε base j n
  | .inl (.inr j) => boundedWitnessPhase U (cascadePhaseArray N U mark ε hε base) r j n
  | .inr (j,d) => ternaryDegreeProject d (boundedWitnessPhase U (cascadePhaseArray N U mark ε hε base) r j n)

noncomputable def cascadeObservationDegree (t : PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base)) : ℕ :=
  match t with
  | .inl (.inl j) => ((characteristicCascadeStep U N mark ε hε base) j.1).D
  | .inl (.inr _) => 0
  | .inr (_,d) => d

theorem boundedWitnessPhase_energy (j : (CascadeWitnessIndex U N mark ε hε base)) (n : ℕ) :
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (boundedWitnessPhase U (cascadePhaseArray N U mark ε hε base) r j n) = 1 := by
  unfold CharacteristicQuantization.energy
  simpa only [boundedWitnessPhase_norm,one_pow,mul_one] using (ternaryWordMass_mem (N n)).2

theorem cascadeObservation_energy (t : PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base)) (n : ℕ) :
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (cascadeObservation N U mark ε hε base r t n) ≤ 1 := by
  rcases t with (j | j) | ⟨j,d⟩
  · exact cascadePolynomial_energy N U mark ε hε base j n
  · exact (boundedWitnessPhase_energy N U mark ε hε base r j n).le
  · exact (ternaryDegreeProject_energy_le d _).trans
      (boundedWitnessPhase_energy N U mark ε hε base r j n).le

noncomputable abbrev CascadeCompPhase := phaseDual (phaseResonance (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport))

noncomputable def cascadeJointObservation
    (n : ℕ) (x : Fin (N n) → (ternaryPhaseSupport)) :
    (CascadeCompPhase N U mark ε hε base r × (Fin 3 → Bool)) ×
      (PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3 → ℂ) :=
  ((wordPhase (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) n x, fun j => mark n (fun i => (x i).val j)),
    fun t => cascadeObservation N U mark ε hε base r t.1 n (fun i => (x i).val t.2))

noncomputable def cascadeJointEmpirical (n : ℕ) : ProbabilityMeasure
    ((CascadeCompPhase N U mark ε hε base r × (Fin 3 → Bool)) × (PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3 → ℂ)) :=
  ⟨(Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure (ternaryPhaseSupport))).map
    (cascadeJointObservation N U mark ε hε base r n),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

theorem exists_cascadeJointLimit : ∃ ν : ProbabilityMeasure
    ((CascadeCompPhase N U mark ε hε base r × (Fin 3 → Bool)) × (PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3 → ℂ)),
    Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν) := by
  classical
  let μ : Measure (ternaryPhaseSupport) := ternaryPhaseProbability
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (ternaryPhaseProbability : Measure (ternaryPhaseSupport)))
  let w n := coordinateProductWeight (fun (_ : Fin (N n)) p => μ.real {p})
  let Y := cascadeJointObservation N U mark ε hε base r
  let B n x := (Y n x).1
  let V (t : PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) n x := (Y n x).2 t
  have hV (t) (n) : CharacteristicQuantization.energy (w n) (V t n) ≤ 1 := by
    unfold CharacteristicQuantization.energy
    change (∑ x, w n x * ‖cascadeObservation N U mark ε hε base r t.1 n
      (fun i => (x i).val t.2)‖^2) ≤ 1
    exact (weighted_role_pullback μ (fun x : (ternaryPhaseSupport) => x.val t.2)
      (ternaryPhaseProbability_uniform_role t.2)
      (fun u => ‖cascadeObservation N U mark ε hε base r t.1 n u‖^2)).le.trans
      (cascadeObservation_energy N U mark ε hε base r t.1 n)
  obtain ⟨ν,hν⟩ := exists_countable_capped_complex_observation_law U w
    (fun _ _ => Finset.prod_nonneg fun _ _ => measureReal_nonneg)
    (fun _ => finitePi_weight_total μ) B V
  refine ⟨ν,hν.congr' (.of_forall fun n => ?_)⟩
  apply Subtype.ext
  change _ = (Measure.pi fun _ : Fin (N n) => μ).map (Y n)
  have hEq : (fun x => (B n x, fun t => cappedComplexObservation w V t n x)) = Y n := by
    funext x
    apply Prod.ext
    · rfl
    · funext t
      simp [cappedComplexObservation,hV,B,V]
  rw [hEq]
  exact finiteWordEmpirical_apply_eq_measure_map μ (N n) (Y n)

end Green17.PhaseHaar
end

-- Green17/CascadeMarkedReadout.lean
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)

noncomputable def modifiedCascadeWitness (n : ℕ) (w : TWord (N n)) (j : (CascadeWitnessIndex U N mark ε hε base)) : ℂ :=
  cascadePolynomial N U mark ε hε base j n w *
    ∏ i, (AddCircle.toCircle ((cascadePhaseArray N U mark ε hε base) j (w i) n i) : ℂ)

theorem modifiedCascadeWitness_eventually (j : (CascadeWitnessIndex U N mark ε hε base)) :
    ∀ᶠ n in (U : Filter ℕ), ∀ w, modifiedCascadeWitness N U mark ε hε base n w j = ((cascadeWitnessData U N mark ε hε base) j).value n w := by
  filter_upwards [cascadePolynomial_eventually_eq N U mark ε hε base j,((cascadeWitnessData U N mark ε hε base) j).good] with n hN hW w
  unfold modifiedCascadeWitness CharacteristicWitnessData.value wordProductTest
  rw [hN]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact phaseWitnessArray_eval _ j n hW.1 i (w i)

 
theorem modifiedCascadeLabel_eventually (k : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), ∀ w,
      cascadeEvaluate U N mark ε hε base (base.label n w)
        (modifiedCascadeWitness N U mark ε hε base n w) k = ((characteristicCascade U N mark ε hε base) k).label n w := by
  induction k with
  | zero => exact .of_forall fun _ _ => rfl
  | succ k ih =>
    let Q := (characteristicCascadeStep U N mark ε hε base) k
    have H : ∀ᶠ n in (U : Filter ℕ), ∀ j : Fin Q.r, ∀ w,
        modifiedCascadeWitness N U mark ε hε base n w ⟨k,j⟩ = (Q.part.witness j).value n w :=
      Filter.eventually_all.mpr fun j => modifiedCascadeWitness_eventually N U mark ε hε base ⟨k,j⟩
    filter_upwards [ih,H] with n hn hW w
    change Q.part.evaluate _ (cascadeEvaluate U N mark ε hε base (base.label n w)
      (modifiedCascadeWitness N U mark ε hε base n w) k) _ = Q.part.label _ ((characteristicCascade U N mark ε hε base) k).label n w
    rw [hn w,show (fun j : Fin Q.r => modifiedCascadeWitness N U mark ε hε base n w ⟨k,j⟩) =
      (fun j => (Q.part.witness j).value n w) from funext fun j => hW j w]
    exact Q.part.evaluate_empirical _ ((characteristicCascade U N mark ε hε base) k).label n w

variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))

noncomputable def cascadeRoleReadout (z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) (p : Fin 3) (j : (CascadeWitnessIndex U N mark ε hε base)) : ℂ :=
  z.2 (.inl (.inl j),p) *
    (witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j (phaseRole (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) p z.1.1) * z.2 (.inl (.inr j),p))

noncomputable def cascadeMarkedReadout (z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) (a : Fin 3) : ((CascadeWitnessIndex U N mark ε hε base) → ℂ) × Bool :=
  (cascadeRoleReadout N U mark ε hε base r z (progressionCountingRole a),
    z.1.2 (progressionCountingRole a))

theorem continuous_cascadeMarkedReadout : Continuous (cascadeMarkedReadout N U mark ε hε base r) := by
  apply continuous_pi
  intro a
  refine (continuous_pi fun j => ?_).prodMk ((continuous_apply _).comp (continuous_snd.comp continuous_fst))
  have hc : Continuous (fun z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) => witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j
      (phaseRole (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) (progressionCountingRole a) z.1.1)) :=
    (continuous_witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j).comp
      ((continuous_pullbackPhase _ _ _ _).comp (continuous_fst.comp continuous_fst))
  exact ((continuous_apply _).comp continuous_snd).mul
    (hc.mul ((continuous_apply _).comp continuous_snd))

theorem cascadeMarkedReadout_empirical (n : ℕ) :
    (cascadeJointEmpirical N U mark ε hε base r n).map
      (cascadeMarkedReadout N U mark ε hε base r) =
    tripleEmpiricalProbability (fun w => (modifiedCascadeWitness N U mark ε hε base n w,mark n w)) := by
  let R := cascadeMarkedReadout N U mark ε hε base r
  have hR : Measurable R := (continuous_cascadeMarkedReadout N U mark ε hε base r).measurable
  apply Subtype.ext
  change ((Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure (ternaryPhaseSupport))).map
    (cascadeJointObservation N U mark ε hε base r n)).map R = _
  rw [Measure.map_map hR (measurable_of_finite _)]
  refine Eq.trans ?_ (ternarySupportWords_push_counting (N n)
    (fun w => (modifiedCascadeWitness N U mark ε hε base n w,mark n w)))
  congr 1
  funext x a
  apply Prod.ext
  · funext j
    change cascadeRoleReadout N U mark ε hε base r
      (cascadeJointObservation N U mark ε hε base r n x) (progressionCountingRole a) j = _
    unfold cascadeRoleReadout modifiedCascadeWitness
    change cascadePolynomial N U mark ε hε base j n _ *
      (witnessPhaseCharacter U (cascadePhaseArray N U mark ε hε base) r j (phaseRole (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) (progressionCountingRole a) (wordPhase (complementPhaseInclusion U (cascadePhaseArray N U mark ε hε base) r) (ternaryPhaseSupport) n x)) *
        boundedWitnessPhase U (cascadePhaseArray N U mark ε hε base) r j n _) = _
    rw [← wordPhase_witness_factorization]
  · rfl

theorem cascadeMarkedReadout_tendsto
    (ν : ProbabilityMeasure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν)) :
    Tendsto (fun n => tripleEmpiricalProbability (fun w =>
      (modifiedCascadeWitness N U mark ε hε base n w,mark n w))) (U : Filter ℕ)
        (𝓝 (ν.map (cascadeMarkedReadout N U mark ε hε base r))) := by
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hν
    (continuous_cascadeMarkedReadout N U mark ε hε base r)).congr'
  exact .of_forall (cascadeMarkedReadout_empirical N U mark ε hε base r)

end Green17.PhaseHaar
end
