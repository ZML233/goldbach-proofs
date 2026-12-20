import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GeometricCoefficientLaw
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.KernelDifferenceMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FrozenHistogramError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseFeatureBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorCutoff
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidatePairSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LowAlternativePairs
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RegularPrefixChoices
import Mathlib.Data.Finset.Sigma
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphCoefficientReindex

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateRepeatEvent.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs

open Classical in
noncomputable def pairSplitChoices (B L : ℕ) (τ C : ℝ) (S R : Finset ℕ) :
    Finset (Finset ℕ × Finset ℕ) :=
  (endpointSplits B L τ C S).product (endpointSplits B L τ C R)

def CandidateRepeatWitness {M : ℕ} (T : ℕ) (e : BlockCandidateIndex M)
    (S : Fin M → Finset ℕ) : Prop :=
  ∃ s : Fin M, s ≠ e.1.1 ∧ s ≠ e.1.2 ∧
    T*candidateQuotient e ≤ (candidateSiteValue e s).natAbs ∧
    PrimeProductAvailable (candidateSiteValue e s).natAbs (S s)

def PairRepeatEvent (B L T H M : ℕ) (τ C : ℝ) (i k : Fin M)
    (S : Fin M → Finset ℕ) : Prop :=
  ∃ ab ∈ pairSplitChoices B L τ C (S i) (S k),
    BlockCandidateAdmissible B L T H τ C ((i,k),ab) ∧
    CandidateRepeatWitness T ((i,k),ab) S


theorem coincident_candidates_pair_event {B L T H M : ℕ} {τ C : ℝ}
    {S : Fin M → Finset ℕ} {e f : BlockCandidateIndex M}
    (he : e ∈ blockCandidates B L T H M τ C S)
    (hf : f ∈ blockCandidates B L T H M τ C S)
    (hp : e.1 ≠ f.1) (hr : blockCandidateRoot e = blockCandidateRoot f) :
    PairRepeatEvent B L T H M τ C e.1.1 e.1.2 S := by
  have hw := coincident_candidate_has_third_coefficient he hf hp hr
  obtain ⟨hs,ha⟩ := mem_blockCandidates.mp he
  refine ⟨e.2,?_,?_,?_⟩
  · simpa only [pairSplitChoices,Finset.product_eq_sprod,mem_product] using hs
  · exact ha
  · obtain ⟨s,hi,hk,havail,hlarge⟩ := hw
    exact ⟨s,hi,hk,hlarge,havail⟩

open Classical in
theorem repeatWitness_merge_iff {B T M : ℕ} (e : BlockCandidateIndex M)
    (a : ({e.1.1,e.1.2} : Finset (Fin M)) → (auxiliaryPrimes B).powerset)
    (b : {s : Fin M // s ∉ ({e.1.1,e.1.2} : Finset (Fin M))} → (auxiliaryPrimes B).powerset) :
    CandidateRepeatWitness T e (fun i => (mergeSitePartition {e.1.1,e.1.2} a b i).val) ↔
      ∃ s : {s : Fin M // s ∉ ({e.1.1,e.1.2} : Finset (Fin M))},
        T*candidateQuotient e ≤ (candidateSiteValue e s.val).natAbs ∧
        PrimeProductAvailable (candidateSiteValue e s.val).natAbs (b s).val := by
  constructor
  · rintro ⟨s,hi,hk,hlarge,havail⟩
    have hs : s ∉ ({e.1.1,e.1.2} : Finset (Fin M)) := by simp only [mem_insert,mem_singleton]; tauto
    refine ⟨⟨s,hs⟩,hlarge,?_⟩
    simpa only [mergeSitePartition,dite_eq_right hs] using havail
  · rintro ⟨s,hlarge,havail⟩
    have hs : s.val ≠ e.1.1 ∧ s.val ≠ e.1.2 := by simpa only [mem_insert,mem_singleton,not_or] using s.property
    refine ⟨s.val,hs.1,hs.2,hlarge,?_⟩
    simpa only [mergeSitePartition,dite_eq_right s.property] using havail

open Classical in

theorem repeatWitness_remaining_probability {B L T H M : ℕ} {τ C : ℝ}
    (hT : 0 < T) {e : BlockCandidateIndex M}
    (he : BlockCandidateAdmissible B L T H τ C e)
    (a : ({e.1.1,e.1.2} : Finset (Fin M)) → (auxiliaryPrimes B).powerset) :
    finiteProbability
      (siteProductMass (fun _ : {s : Fin M // s ∉ ({e.1.1,e.1.2} : Finset (Fin M))} =>
        independentPrimeSetMass B))
      (fun b => CandidateRepeatWitness T e
        (fun i => (mergeSitePartition {e.1.1,e.1.2} a b i).val)) ≤
      (M : ℝ)/((T : ℝ)*Real.exp B) := by
  let I : Finset (Fin M) := {e.1.1,e.1.2}
  have hN : 0 < T*candidateQuotient e := Nat.mul_pos hT he.2.2.2.1
  have hq : (0 : ℝ) < (T : ℝ)*candidateQuotient e := by exact_mod_cast hN
  have hbig : (T : ℝ)*Real.exp B ≤ (T : ℝ)*candidateQuotient e :=
    mul_le_mul_of_nonneg_left (candidate_quotient_exp_bounds he).1 (Nat.cast_nonneg T)
  have hevent : (fun b => CandidateRepeatWitness T e (fun i => (mergeSitePartition I a b i).val)) =
      (fun b => ∃ s : {s : Fin M // s ∉ I},
        T*candidateQuotient e ≤ (candidateSiteValue e s.val).natAbs ∧
        PrimeProductAvailable (candidateSiteValue e s.val).natAbs (b s).val) := by
    funext b
    exact propext (repeatWitness_merge_iff e a b)
  rw [hevent]
  calc
    _ ≤ (Fintype.card {s : Fin M // s ∉ I} : ℝ)/(T*candidateQuotient e : ℕ) :=
      independent_large_coefficients_probability (ι := {s : Fin M // s ∉ I})
        B (T*candidateQuotient e) hN (fun s => (candidateSiteValue e s.val).natAbs)
    _ ≤ (M : ℝ)/((T : ℝ)*candidateQuotient e) := by
      push_cast
      apply div_le_div_of_nonneg_right _ hq.le
      exact_mod_cast (show Fintype.card {s : Fin M // s ∉ I} ≤ M from by
        simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun s : Fin M => s ∉ I))
    _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) hbig

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateRepeatConditional.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology


theorem pairRepeatEvent_conditional_bound {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ), 0 < T → ∀ (i k : Fin M),
      ∀ a : ({i,k} : Finset (Fin M)) → (auxiliaryPrimes B).powerset,
      finiteProbability (siteProductMass
        (fun _ : {s : Fin M // s ∉ ({i,k} : Finset (Fin M))} => independentPrimeSetMass B))
        (fun b => PairRepeatEvent B L T H M τ C i k
          (fun s => (mergeSitePartition {i,k} a b s).val)) ≤
        (B : ℝ)^2*(M : ℝ)/((T : ℝ)*Real.exp B) := by
  classical
  filter_upwards [endpointSplits_card hL hτ hτsmall] with B hcard
  intro C T H M hT i k a
  let I : Finset (Fin M) := {i,k}
  let S₁ := (a ⟨i,by simp⟩).val
  let S₂ := (a ⟨k,by simp⟩).val
  let J := pairSplitChoices B L τ C S₁ S₂
  let w := siteProductMass (fun _ : {s : Fin M // s ∉ I} => independentPrimeSetMass B)
  let Z := (M : ℝ)/((T : ℝ)*Real.exp B)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hJ : (J.card : ℝ) ≤ (B : ℝ)^2 := by
    have hn : J.card ≤ B*B := by
      dsimp [J,pairSplitChoices]
      rw [card_product]
      exact Nat.mul_le_mul (hcard C S₁) (hcard C S₂)
    simpa only [pow_two] using (show (J.card : ℝ) ≤ (B : ℝ)*B by exact_mod_cast hn)
  have hmerge₁ (b : {s : Fin M // s ∉ I} → (auxiliaryPrimes B).powerset) :
      (mergeSitePartition I a b i).val = S₁ := by simp [mergeSitePartition,I,S₁]
  have hmerge₂ (b : {s : Fin M // s ∉ I} → (auxiliaryPrimes B).powerset) :
      (mergeSitePartition I a b k).val = S₂ := by simp [mergeSitePartition,I,S₂]
  let E := fun (ab : Finset ℕ × Finset ℕ) (b : {s : Fin M // s ∉ I} → (auxiliaryPrimes B).powerset) =>
    BlockCandidateAdmissible B L T H τ C ((i,k),ab) ∧
      CandidateRepeatWitness T ((i,k),ab) (fun s => (mergeSitePartition I a b s).val)
  have hprob (ab : Finset ℕ × Finset ℕ) : finiteProbability w (E ab) ≤ Z := by
    by_cases he : BlockCandidateAdmissible B L T H τ C ((i,k),ab)
    · simpa only [E,he,true_and] using repeatWitness_remaining_probability hT he a
    · simpa only [E,he,false_and,finiteProbability,ite_false,sum_const_zero] using hZ
  have hevent : (fun b => PairRepeatEvent B L T H M τ C i k
      (fun s => (mergeSitePartition I a b s).val)) = (fun b => ∃ ab ∈ J, E ab b) := by
    funext b
    simp only [PairRepeatEvent,hmerge₁,hmerge₂,J,E]
  rw [hevent]
  calc
    _ ≤ ∑ ab ∈ J, finiteProbability w (E ab) := finiteProbability_exists_mem w
      (siteProductMass_nonneg _ (fun _ => independentPrimeSetMass_nonneg B)) J E
    _ ≤ ∑ _ab ∈ J, Z := sum_le_sum (fun ab _ => hprob ab)
    _ = (J.card : ℝ)*Z := by simp
    _ ≤ (B : ℝ)^2*Z := mul_le_mul_of_nonneg_right hJ hZ
    _ = _ := by dsimp [Z]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateRepeatProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology

def RepeatedCandidateRoot (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) : Prop :=
  ∃ e ∈ blockCandidates B L T H M τ C S,
    ∃ f ∈ blockCandidates B L T H M τ C S,
      e ≠ f ∧ blockCandidateRoot e = blockCandidateRoot f

open Classical in
theorem repeatedCandidateRoot_pair_event {B L T H M : ℕ} {τ C : ℝ}
    {S : Fin M → Finset ℕ} (hS : ∀ i, S i ⊆ auxiliaryPrimes B)
    (h : RepeatedCandidateRoot B L T H M τ C S) :
    ∃ ik : Fin M × Fin M, PairRepeatEvent B L T H M τ C ik.1 ik.2 S := by
  obtain ⟨e,he,f,hf,hne,hr⟩ := h
  have hp : e.1 ≠ f.1 := fun hp => hne (blockCandidate_same_pair_root_unique hS he hf hp hr)
  exact ⟨e.1,coincident_candidates_pair_event he hf hp hr⟩

open Classical in
theorem pairRepeatEvent_probability {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ), 0 < T → ∀ (i k : Fin M),
      finiteProbability (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun S => PairRepeatEvent B L T H M τ C i k (fun s => (S s).val)) ≤
        (B : ℝ)^2*(M : ℝ)/((T : ℝ)*Real.exp B) := by
  filter_upwards [pairRepeatEvent_conditional_bound hL hτ hτsmall] with B hB
  intro C T H M hT i k
  apply siteProduct_probability_of_conditional_bound _
    (fun _ => independentPrimeSetMass_nonneg B)
    (fun _ => independentPrimeSetMass_sum B) {i,k}
  exact hB C T H M hT i k

open Classical in

theorem repeatedCandidateRoot_probability {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ), 0 < T →
      finiteProbability (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun S => RepeatedCandidateRoot B L T H M τ C (fun s => (S s).val)) ≤
        (M : ℝ)^3*(B : ℝ)^2/((T : ℝ)*Real.exp B) := by
  filter_upwards [pairRepeatEvent_probability hL hτ hτsmall] with B hB
  intro C T H M hT
  let w := siteProductMass (fun _ : Fin M => independentPrimeSetMass B)
  have hw : ∀ S, 0 ≤ w S := siteProductMass_nonneg _ (fun _ => independentPrimeSetMass_nonneg B)
  calc
    _ ≤ finiteProbability w (fun S => ∃ ik : Fin M × Fin M,
        PairRepeatEvent B L T H M τ C ik.1 ik.2 (fun s => (S s).val)) := by
      apply finiteProbability_mono w hw
      intro S hS
      exact repeatedCandidateRoot_pair_event (fun i => mem_powerset.mp (S i).property) hS
    _ ≤ ∑ ik : Fin M × Fin M, finiteProbability w
        (fun S => PairRepeatEvent B L T H M τ C ik.1 ik.2 (fun s => (S s).val)) :=
      finiteProbability_union_le w hw _
    _ ≤ ∑ _ik : Fin M × Fin M, (B : ℝ)^2*(M : ℝ)/((T : ℝ)*Real.exp B) :=
      sum_le_sum (fun ik _ => hB C T H M hT ik.1 ik.2)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateForcedEvent.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs

def CandidateForcedWitness {M : ℕ} (B : ℕ) (e : BlockCandidateIndex M)
    (S : Fin M → Finset ℕ) : Prop :=
  ∃ s : Fin M, s ≠ e.1.1 ∧ s ≠ e.1.2 ∧
    ∃ p ∈ candidateForcedPrimes B e s, p ∈ S s

open Classical in
theorem forcedWitness_merge_iff {B M : ℕ} (e : BlockCandidateIndex M)
    (a : ({e.1.1,e.1.2} : Finset (Fin M)) → (auxiliaryPrimes B).powerset)
    (b : {s : Fin M // s ∉ ({e.1.1,e.1.2} : Finset (Fin M))} → (auxiliaryPrimes B).powerset) :
    CandidateForcedWitness B e (fun i => (mergeSitePartition {e.1.1,e.1.2} a b i).val) ↔
      ∃ s : {s : Fin M // s ∉ ({e.1.1,e.1.2} : Finset (Fin M))},
        ∃ p ∈ candidateForcedPrimes B e s.val, p ∈ (b s).val := by
  constructor
  · rintro ⟨s,hi,hk,p,hp,hS⟩
    have hs : s ∉ ({e.1.1,e.1.2} : Finset (Fin M)) := by
      simp only [mem_insert,mem_singleton]; tauto
    refine ⟨⟨s,hs⟩,p,hp,?_⟩
    simpa only [mergeSitePartition,dite_eq_right hs] using hS
  · rintro ⟨s,p,hp,hS⟩
    have hs : s.val ≠ e.1.1 ∧ s.val ≠ e.1.2 := by
      simpa only [mem_insert,mem_singleton,not_or] using s.property
    refine ⟨s.val,hs.1,hs.2,p,hp,?_⟩
    simpa only [mergeSitePartition,dite_eq_right s.property] using hS

open Classical in
theorem forcedWitness_remaining_probability {B L T H M : ℕ} {τ C : ℝ}
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    (hP : 0 < auxiliaryCutoff B) {e : BlockCandidateIndex M}
    (he : BlockCandidateAdmissible B L T H τ C e)
    (a : ({e.1.1,e.1.2} : Finset (Fin M)) → (auxiliaryPrimes B).powerset) :
    finiteProbability
      (siteProductMass (fun _ : {s : Fin M // s ∉ ({e.1.1,e.1.2} : Finset (Fin M))} =>
        independentPrimeSetMass B))
      (fun b => CandidateForcedWitness B e
        (fun i => (mergeSitePartition {e.1.1,e.1.2} a b i).val)) ≤
      (M : ℝ)*(5*(B : ℝ)/(Real.log 2*auxiliaryCutoff B)) := by
  classical
  let I : Finset (Fin M) := {e.1.1,e.1.2}
  let w := siteProductMass (fun _ : {s : Fin M // s ∉ I} => independentPrimeSetMass B)
  let D := 5*(B : ℝ)/(Real.log 2*auxiliaryCutoff B)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs (s : {s : Fin M // s ∉ I}) : finiteProbability w
      (fun b => ∃ p ∈ candidateForcedPrimes B e s.val, p ∈ (b s).val) ≤ D := by
    have hm := siteProduct_expectation_coordinate
      (fun _ : {s : Fin M // s ∉ I} => independentPrimeSetMass B)
      (fun _ => independentPrimeSetMass_sum B) s
      (fun R => if ∃ p ∈ candidateForcedPrimes B e s.val, p ∈ R.val then 1 else 0)
    have hh := hm.le.trans (candidate_forced_hit_bound hB hT hM hP he s.val)
    rw [finiteProbability_eq_indicator_mean]
    convert hh using 1
    apply congrArg (finiteExpectation w)
    funext b
    split_ifs <;> rfl
  have hevent : (fun b => CandidateForcedWitness B e
      (fun i => (mergeSitePartition I a b i).val)) =
      (fun b => ∃ s : {s : Fin M // s ∉ I},
        ∃ p ∈ candidateForcedPrimes B e s.val, p ∈ (b s).val) := by
    funext b
    exact propext (forcedWitness_merge_iff e a b)
  rw [hevent]
  calc
    _ ≤ ∑ s : {s : Fin M // s ∉ I}, finiteProbability w
        (fun b => ∃ p ∈ candidateForcedPrimes B e s.val, p ∈ (b s).val) :=
      finiteProbability_union_le w
        (siteProductMass_nonneg _ (fun _ => independentPrimeSetMass_nonneg B)) _
    _ ≤ ∑ _s : {s : Fin M // s ∉ I}, D := sum_le_sum (fun s _ => hs s)
    _ = (Fintype.card {s : Fin M // s ∉ I} : ℝ)*D := by simp
    _ ≤ (M : ℝ)*D := by
      apply mul_le_mul_of_nonneg_right _ hD
      exact_mod_cast (show Fintype.card {s : Fin M // s ∉ I} ≤ M from by
        simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun s : Fin M => s ∉ I))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateForcedConditional.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology

def PairForcedEvent (B L T H M : ℕ) (τ C : ℝ) (i k : Fin M)
    (S : Fin M → Finset ℕ) : Prop :=
  ∃ ab ∈ pairSplitChoices B L τ C (S i) (S k),
    BlockCandidateAdmissible B L T H τ C ((i,k),ab) ∧
    CandidateForcedWitness B ((i,k),ab) S

theorem pairForcedEvent_conditional_bound {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ), (T : ℝ) ≤ Real.exp B →
      (M : ℝ) ≤ Real.exp B → ∀ (i k : Fin M),
      ∀ a : ({i,k} : Finset (Fin M)) → (auxiliaryPrimes B).powerset,
      finiteProbability (siteProductMass
        (fun _ : {s : Fin M // s ∉ ({i,k} : Finset (Fin M))} => independentPrimeSetMass B))
        (fun b => PairForcedEvent B L T H M τ C i k
          (fun s => (mergeSitePartition {i,k} a b s).val)) ≤
        (B : ℝ)^2*(M : ℝ)*(5*(B : ℝ)/(Real.log 2*auxiliaryCutoff B)) := by
  classical
  filter_upwards [endpointSplits_card hL hτ hτsmall,eventually_ge_atTop 2] with B hcard hB
  intro C T H M hT hM i k a
  have hP : 0 < auxiliaryCutoff B := pow_pos (by omega) 1000
  let I : Finset (Fin M) := {i,k}
  let S₁ := (a ⟨i,by simp⟩).val
  let S₂ := (a ⟨k,by simp⟩).val
  let J := pairSplitChoices B L τ C S₁ S₂
  let w := siteProductMass (fun _ : {s : Fin M // s ∉ I} => independentPrimeSetMass B)
  let Z := (M : ℝ)*(5*(B : ℝ)/(Real.log 2*auxiliaryCutoff B))
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hJ : (J.card : ℝ) ≤ (B : ℝ)^2 := by
    have hn : J.card ≤ B*B := by
      dsimp [J,pairSplitChoices]
      rw [card_product]
      exact Nat.mul_le_mul (hcard C S₁) (hcard C S₂)
    simpa only [pow_two] using (show (J.card : ℝ) ≤ (B : ℝ)*B by exact_mod_cast hn)
  have hmerge₁ (b : {s : Fin M // s ∉ I} → (auxiliaryPrimes B).powerset) :
      (mergeSitePartition I a b i).val = S₁ := by simp [mergeSitePartition,I,S₁]
  have hmerge₂ (b : {s : Fin M // s ∉ I} → (auxiliaryPrimes B).powerset) :
      (mergeSitePartition I a b k).val = S₂ := by simp [mergeSitePartition,I,S₂]
  let E := fun (ab : Finset ℕ × Finset ℕ) (b : {s : Fin M // s ∉ I} → (auxiliaryPrimes B).powerset) =>
    BlockCandidateAdmissible B L T H τ C ((i,k),ab) ∧
      CandidateForcedWitness B ((i,k),ab) (fun s => (mergeSitePartition I a b s).val)
  have hprob (ab : Finset ℕ × Finset ℕ) : finiteProbability w (E ab) ≤ Z := by
    by_cases he : BlockCandidateAdmissible B L T H τ C ((i,k),ab)
    · simpa only [E,he,true_and] using forcedWitness_remaining_probability hB hT hM hP he a
    · simpa only [E,he,false_and,finiteProbability,ite_false,sum_const_zero] using hZ
  have hevent : (fun b => PairForcedEvent B L T H M τ C i k
      (fun s => (mergeSitePartition I a b s).val)) = (fun b => ∃ ab ∈ J, E ab b) := by
    funext b
    simp only [PairForcedEvent,hmerge₁,hmerge₂,J,E]
  rw [hevent]
  calc
    _ ≤ ∑ ab ∈ J, finiteProbability w (E ab) := finiteProbability_exists_mem w
      (siteProductMass_nonneg _ (fun _ => independentPrimeSetMass_nonneg B)) J E
    _ ≤ ∑ _ab ∈ J, Z := sum_le_sum (fun ab _ => hprob ab)
    _ = (J.card : ℝ)*Z := by simp
    _ ≤ (B : ℝ)^2*Z := mul_le_mul_of_nonneg_right hJ hZ
    _ = _ := by dsimp [Z]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateForcedProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology

def ForcedCandidateHit (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) : Prop :=
  ∃ e ∈ blockCandidates B L T H M τ C S, CandidateForcedWitness B e S

open Classical in
theorem forcedCandidateHit_pair_event {B L T H M : ℕ} {τ C : ℝ}
    {S : Fin M → Finset ℕ} (h : ForcedCandidateHit B L T H M τ C S) :
    ∃ ik : Fin M × Fin M, PairForcedEvent B L T H M τ C ik.1 ik.2 S := by
  obtain ⟨e,he,hw⟩ := h
  obtain ⟨hs,ha⟩ := mem_blockCandidates.mp he
  refine ⟨e.1,e.2,?_,ha,hw⟩
  simpa only [pairSplitChoices,Finset.product_eq_sprod,mem_product] using hs

open Classical in
theorem pairForcedEvent_probability {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ), (T : ℝ) ≤ Real.exp B → (M : ℝ) ≤ Real.exp B → ∀ (i k : Fin M),
      finiteProbability (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun S => PairForcedEvent B L T H M τ C i k (fun s => (S s).val)) ≤
        (B : ℝ)^2*(M : ℝ)*(5*(B : ℝ)/(Real.log 2*auxiliaryCutoff B)) := by
  filter_upwards [pairForcedEvent_conditional_bound hL hτ hτsmall] with B hB
  intro C T H M hT hM i k
  apply siteProduct_probability_of_conditional_bound _
    (fun _ => independentPrimeSetMass_nonneg B)
    (fun _ => independentPrimeSetMass_sum B) {i,k}
  exact hB C T H M hT hM i k

open Classical in

theorem forcedCandidateHit_probability {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ), (T : ℝ) ≤ Real.exp B → (M : ℝ) ≤ Real.exp B →
      finiteProbability (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun S => ForcedCandidateHit B L T H M τ C (fun s => (S s).val)) ≤
        5*(M : ℝ)^3*(B : ℝ)^3/(Real.log 2*auxiliaryCutoff B) := by
  filter_upwards [pairForcedEvent_probability hL hτ hτsmall] with B hB
  intro C T H M hT hM
  let w := siteProductMass (fun _ : Fin M => independentPrimeSetMass B)
  have hw : ∀ S, 0 ≤ w S := siteProductMass_nonneg _ (fun _ => independentPrimeSetMass_nonneg B)
  calc
    _ ≤ finiteProbability w (fun S => ∃ ik : Fin M × Fin M,
        PairForcedEvent B L T H M τ C ik.1 ik.2 (fun s => (S s).val)) := by
      apply finiteProbability_mono w hw
      intro S hS
      exact forcedCandidateHit_pair_event hS
    _ ≤ ∑ ik : Fin M × Fin M, finiteProbability w
        (fun S => PairForcedEvent B L T H M τ C ik.1 ik.2 (fun s => (S s).val)) :=
      finiteProbability_union_le w hw _
    _ ≤ ∑ _ik : Fin M × Fin M, (B : ℝ)^2*(M : ℝ)*(5*(B : ℝ)/(Real.log 2*auxiliaryCutoff B)) :=
      sum_le_sum (fun ik _ => hB C T H M hT hM ik.1 ik.2)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GeometricPeriodLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap

noncomputable def geometricPeriodSum (B j : ℕ) (a b T t : ℝ)
    (S : Finset ℤ) (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ w : ℝ → ℝ) : ℂ :=
  (B : ℂ)*∑ k ∈ S, ∫ θ in (0 : ℝ)..1,
    geometricBoxIntegrand B j a b T t g h w₁ w₂ w k θ

theorem geometric_period_split (B j Q : ℕ) {a b T t l u : ℝ} (hT : 0 < T)
    (S : Finset ℤ) (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ w : ℝ → ℝ)
    (hl : 0 < l) (hlu : l ≤ u) (hsupp : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    geometricPeriodSum B j a b T t S g h w₁ w₂ w-
      geometricSmallArcSum B j Q a b T t S g h w₁ w₂ w =
      (B : ℂ)*∑ k ∈ S,
        ((∫ θ in minorArcRegion B j (Real.exp ((k : ℝ)*t)/T),
          geometricBoxIntegrand B j a b T t g h w₁ w₂ w k θ)+
        (∫ θ in largeMajorArcRegion B j (Real.exp ((k : ℝ)*t)/T) Q,
          geometricBoxIntegrand B j a b T t g h w₁ w₂ w k θ)) := by
  unfold geometricPeriodSum geometricSmallArcSum
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  have hc : Continuous (geometricBoxIntegrand B j a b T t g h w₁ w₂ w k) :=
    ((endpointFourierSum_continuous _ _ _ _ _ _).mul
      ((endpointFourierSum_continuous _ _ _ _ _ _).comp continuous_neg)).mul
      ((smoothCoefficientAdditiveSum_continuous B hl.le hlu (div_pos (Real.exp_pos _) hT) hsupp).comp
        (continuous_const.mul continuous_id))
  rw [majorMinor_integral B j _ hc,majorArc_truncated_integral B j Q _ hc]
  ring

theorem geometric_period_model_vanishing
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {a b l u t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u)
    (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) (w' : ℝ → ℝ) {M M₀ D₀ : ℝ}
    (hM0 : 0 ≤ M) (hM₀ : 0 ≤ M₀) (hD₀ : 0 ≤ D₀)
    (hw₁ : ∀ x, |w₁ x| ≤ M) (hw₂ : ∀ x, |w₂ x| ≤ M)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : Continuous w')
    (hwb : ∀ x, |w x| ≤ M₀) (hwd : ∀ x, |w' x| ≤ D₀)
    (hsupp : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
      ∀ T : ℝ, 0 < T → η*T ≤ B → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let d := fun k : ℤ => coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
      T*‖geometricPeriodSum B j a b T t S g h w₁ w₂ w-
        geometricFullArcSum B j Q a b T t S d g h w₁ w₂ w‖ ≤ ε B := by
  obtain ⟨c,hc,hcpos,H,ε₁,hε₁,hcoef⟩ := geometric_coefficient_law_vanishing hSD hSW hM hMP
    ha hab hl hlu ht hη w₁ w₂ w w' hM0 hM₀ hD₀ hw₁ hw₂ hw hw' hwb hwd hsupp
  obtain ⟨ε₂,hε₂,hdiscard⟩ := geometric_discarded_arcs_vanishing hSD hSW hM hMP
    ha hab hl hlu ht w₁ w₂ w w' hM0 hM₀ hD₀ hw₁ hw₂ hw hw' hwb hwd hsupp
  refine ⟨c,hc,hcpos,H,fun B => ε₂ B+ε₁ B,by simpa using hε₂.add hε₁,?_⟩
  filter_upwards [hcoef,hdiscard] with B hcoefB hdiscardB
  intro T hT hscale S hbox hlog j _ Q hQ g h hg hh
  dsimp only
  have hfirst := hdiscardB T hT S hbox hlog Q hQ j g h hg hh
  rw [← geometric_period_split B j Q hT S g h w₁ w₂ w hl hlu hsupp] at hfirst
  have hsecond := hcoefB T hT hscale S hbox hlog j Q g h hg hh
  exact ((mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) hT.le).trans_eq
    (mul_add _ _ _)).trans (add_le_add hfirst hsecond)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FullModelLinearity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap

 theorem fullSmallMajorArcModel_mul (B j : ℕ) [NeZero j] (X : ℝ) (Q : ℕ)
    (F W : ℝ → ℂ) (a : ℕ+ → ℂ) (r : ℂ) :
    fullSmallMajorArcModel B j X Q F (fun ξ => r*W ξ) a =
      r*fullSmallMajorArcModel B j X Q F W a := by
  classical
  unfold fullSmallMajorArcModel
  have hi (q : ℕ+) (h : ZMod (j*(q : ℕ))) :
      (∫ ξ : ℝ, F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*(r*W ξ)) =
      r*∫ ξ : ℝ, F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*W ξ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ξ => by ring)
  simp_rw [hi]
  rw [mul_left_comm r]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  split_ifs
  · rw [mul_sum]
    apply sum_congr rfl
    intro h _
    split_ifs <;> ring
  · ring

noncomputable def weightedGeometricPeriodSum (B j : ℕ) (a b T t : ℝ)
    (S : Finset ℤ) (r : ℤ → ℝ) (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (w₁ w₂ w : ℝ → ℝ) : ℂ :=
  (B : ℂ)*∑ k ∈ S, (r k : ℂ)*(∫ θ in (0 : ℝ)..1,
    geometricBoxIntegrand B j a b T t g h w₁ w₂ w k θ)

noncomputable def weightedGeometricSmallArcSum (B j Q : ℕ) (a b T t : ℝ)
    (S : Finset ℤ) (r : ℤ → ℝ) (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (w₁ w₂ w : ℝ → ℝ) : ℂ :=
  (B : ℂ)*∑ k ∈ S, (r k : ℂ)*(∫ θ in smallMajorArcRegion B j (Real.exp ((k : ℝ)*t)/T) Q,
    geometricBoxIntegrand B j a b T t g h w₁ w₂ w k θ)

theorem weightedGeometricSmallArcSum_sub_model (B j Q : ℕ) [NeZero j] (a b T t : ℝ)
    (S : Finset ℤ) (r d : ℤ → ℝ) (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) :
    weightedGeometricSmallArcSum B j Q a b T t S r g h w₁ w₂ w-
      geometricFullArcSum B j Q a b T t S (fun k => r k*d k) g h w₁ w₂ w =
      ∑ k ∈ S, (r k : ℂ)*((B : ℂ)*
        ((∫ θ in smallMajorArcRegion B j (Real.exp ((k : ℝ)*t)/T) Q,
          geometricBoxIntegrand B j a b T t g h w₁ w₂ w k θ)-
        fullSmallMajorArcModel B j (Real.exp ((k : ℝ)*t)/T) Q
          (fun θ => endpointFourierSum B a b (Real.exp ((k : ℝ)*t))
              (subsetSiteTest (auxiliaryPrimes B) g) w₁ θ*
            endpointFourierSum B a b (Real.exp ((k : ℝ)*t))
              (subsetSiteTest (auxiliaryPrimes B) h) w₂ (-θ))
          (fun ξ => (d k : ℂ)*testFourierTransform w ξ)
          (fun q => (ArithmeticFunction.moebius (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ)))) := by
  unfold weightedGeometricSmallArcSum geometricFullArcSum
  simp only [Complex.ofReal_mul,← mul_assoc,fullSmallMajorArcModel_mul]
  rw [← mul_sub,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro k _
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedArithmeticIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

noncomputable def weightedGeometricArithmeticSum (B j : ℕ) (a b l u T t : ℝ)
    (S : Finset ℤ) (r : ℤ → ℝ) (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ w : ℝ → ℝ) : ℝ :=
  B*∑ k ∈ S, r k*
    ∑ c ∈ Ioc ⌊l*(Real.exp ((k : ℝ)*t)/T)⌋₊ ⌊u*(Real.exp ((k : ℝ)*t)/T)⌋₊,
    ∑ n₂ ∈ Ioc ⌊a*Real.exp ((k : ℝ)*t)⌋₊ ⌊b*Real.exp ((k : ℝ)*t)⌋₊,
    ∑ n₁ ∈ Ioc ⌊a*Real.exp ((k : ℝ)*t)⌋₊ ⌊b*Real.exp ((k : ℝ)*t)⌋₊,
      if n₁ = n₂+j*c then
        (signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) n₁*
          w₁ (n₁/Real.exp ((k : ℝ)*t)))*
        (signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) n₂*
          w₂ (n₂/Real.exp ((k : ℝ)*t)))*
        (coefficientWeight B c*w (c/(Real.exp ((k : ℝ)*t)/T)))
      else 0

theorem weightedGeometricPeriodSum_eq_arithmeticSum (B j : ℕ) {a b l u T t : ℝ}
    (hT : 0 < T) (hl : 0 < l) (hlu : l ≤ u)
    (S : Finset ℤ) (r : ℤ → ℝ) (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ w : ℝ → ℝ)
    (hsupp : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    weightedGeometricPeriodSum B j a b T t S r g h w₁ w₂ w =
      (weightedGeometricArithmeticSum B j a b l u T t S r g h w₁ w₂ w : ℂ) := by
  classical
  have hcoeff (X : ℝ) (hX : 0 < X) (θ : ℝ) :
      smoothCoefficientAdditiveSum B X θ w =
        finiteAdditiveSum (Ioc ⌊l*X⌋₊ ⌊u*X⌋₊)
          (fun c => (coefficientWeight B c*w (c/X) : ℝ)) θ := by
    unfold smoothCoefficientAdditiveSum finiteAdditiveSum
    rw [tsum_eq_Ioc_of_scaled_support hl.le hlu hX hsupp _
      (by intro n hn; simp [hn])]
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  unfold weightedGeometricPeriodSum weightedGeometricArithmeticSum
  push_cast
  congr 1
  apply sum_congr rfl
  intro k _
  congr 1
  have hX : 0 < Real.exp ((k : ℝ)*t)/T := div_pos (Real.exp_pos _) hT
  simp only [geometricBoxIntegrand,endpointFourierSum]
  simp_rw [hcoeff _ hX]
  rw [finiteKernel_orthogonality]
  simp only [apply_ite,Complex.ofReal_mul,Complex.ofReal_zero]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeMultiplicityExponent.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

noncomputable def largeMultiplicityBase : ℝ := 2*Real.log 2-1-weightBaseExponent

noncomputable def largeMultiplicityLoss (Δ δ τ ε : ℝ) : ℝ :=
  3*Δ+2*δ+(Real.log 2-Real.log (2*δ))*τ+5*ε+2*highOmissionExponent τ

theorem largeMultiplicityBase_bounds : 0 < largeMultiplicityBase ∧
    largeMultiplicityBase < (233/1000 : ℝ) := by
  unfold largeMultiplicityBase weightBaseExponent
  constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]


theorem large_multiplicity_exponent_bound {g Δ δ τ ε ℓ : ℝ} {d f : ℕ}
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hδ : 0 ≤ δ) :
    largeAvailabilityExponent g Δ δ τ ε ℓ d+
      ((g/2)*Real.binEntropy (2*min ((d : ℝ)/(g*ℓ)) (1/2))+ε+highOmissionExponent τ)+
      ((g/2)*Real.binEntropy (2*min ((f : ℝ)/(g*ℓ)) (1/2))+ε+highOmissionExponent τ)+
      ((g/2)*Real.binEntropy (2*min ((f : ℝ)/(g*ℓ)) (1/2))+ε) ≤
        largeMultiplicityBase+largeMultiplicityLoss Δ δ τ ε := by
  have hd := Real.binEntropy_le_log_two (p := 2*min ((d : ℝ)/(g*ℓ)) (1/2))
  have hf := Real.binEntropy_le_log_two (p := 2*min ((f : ℝ)/(g*ℓ)) (1/2))
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hd hf) hg
  have hb := mul_le_mul_of_nonneg_right hg1 largeMultiplicityBase_bounds.1.le
  have hδg := mul_le_mul_of_nonneg_right hg1 hδ
  unfold largeAvailabilityExponent largeMultiplicityBase largeMultiplicityLoss at *
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeAlternativeBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem large_high_alternative_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {g Δ δ ε : ℝ}
    (hkg : (k : ℝ)/L = g) (hg : 0 < g) (hg1 : g ≤ 1)
    (hΔ : 0 < Δ) (hgap : 2*Δ < g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hε : 0 < ε) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
        ∀ (C : ℝ) (A D V : Finset ℕ) (j d f : ℕ),
          A ⊆ auxiliaryPrimes B → D ⊆ auxiliaryPrimes B → V ⊆ auxiliaryPrimes B →
          RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D → RegularPrimeSet B L τ C V →
          (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
          0 < j → j ≤ auxiliaryCutoff B → (j : ℝ) ≤ (B : ℝ)^2 →
          tiltedLargeHighPairCount B L k j d f τ C Δ A D V ≤
            K/(j : ℝ)*((A.card : ℝ)+1)*((D.card : ℝ)+1)*((V.card : ℝ)+1)*
              Real.exp ((largeMultiplicityBase+largeMultiplicityLoss Δ δ τ ε)*auxiliaryLogLength B) := by
  obtain ⟨τa,hτa,henv⟩ := omissionEnvelope_entropy hk hε
  obtain ⟨τb,hτb,hpre⟩ := regularPrefixChoices_entropy hk hε
  refine ⟨min τa (min τb 1),lt_min hτa (lt_min hτb (by norm_num)),?_⟩
  intro τ hτ hτsmall
  have hτa' : τ ≤ τa := hτsmall.trans (min_le_left _ _)
  have hτb' : τ ≤ τb := (hτsmall.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 := (hτsmall.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨K,hK,hactive⟩ := active_high_addition_class_bound hFord hM hk hkg hg hg1 hΔ hgap hδ hδ1 hτ.le hτ1 hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hactive,auxiliaryLogLength_tendsto.eventually_gt_atTop 0] with B hB hℓ
  intro C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB
  let ℓ := auxiliaryLogLength B
  let E := omissionEnvelope B L k τ A d
  let F := omissionEnvelope B L k τ D f
  let P := regularPrefixChoices B L k V f
  let S := K/(j : ℝ)*Real.exp (largeAvailabilityExponent g Δ δ τ ε ℓ d*ℓ)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hpoint (Oa : Finset ℕ) (_hOa : Oa ∈ E) (Od : Finset ℕ) (_hOd : Od ∈ F)
      (Y : Finset ℕ) (hY : Y ∈ P) :
      tiltedRegularSubsetCount B L τ C A (activeHighAdditionClass B L k τ C Δ A
        (∏ p ∈ A \ Oa, p) j ((∏ p ∈ D \ Od, p)*(∏ p ∈ Y, p)) d) ≤ S := by
    have hYsub : Y ⊆ auxiliaryPrimes B := by
      have hy := mem_powerset.mp (mem_filter.mp hY).1
      have hp : primePrefix B ((k : ℝ)/L) V ⊆ V := by
        unfold primePrefix
        split_ifs
        · exact filter_subset _ _
        · exact subset_rfl
      exact (hy.trans hp).trans hV
    have he0 : 0 < (∏ p ∈ A \ Oa, p : ℕ) :=
      prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hA (mem_sdiff.mp hp).1)).pos)
    have hb0 : 0 < (∏ p ∈ D \ Od, p : ℕ)*(∏ p ∈ Y, p) := mul_pos
      (prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hD (mem_sdiff.mp hp).1)).pos))
      (prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hYsub hp)).pos))
    have heA : (∏ p ∈ A \ Oa, p : ℕ) ≤ ∏ p ∈ A, p :=
      Nat.le_of_dvd (prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hA hp)).pos))
        (prod_dvd_prod_of_subset _ _ id sdiff_subset)
    exact hB C A _ j _ d hA hAsize he0 hb0 hj hcut
      (auxiliary_product_coprime_lag (sdiff_subset.trans hA) hj hcut)
      ((show ((∏ p ∈ A \ Oa, p : ℕ) : ℝ) ≤ (∏ p ∈ A, p : ℕ) by exact_mod_cast heA).trans hAsize) hjB
  have hcount := tiltedLargeHighPairCount_le_classes A D V hk hτ.le hℓ hA hAr hDr hVr
    (j := j) (d := d) (f := f) (Δ := Δ)
  have hcounts : tiltedLargeHighPairCount B L k j d f τ C Δ A D V ≤
      (E.card : ℝ)*F.card*P.card*S := by
    refine hcount.trans ?_
    calc
      _ ≤ ∑ Oa ∈ E, ∑ Od ∈ F, ∑ Y ∈ P, S := by
        apply sum_le_sum
        intro Oa hOa
        apply sum_le_sum
        intro Od hOd
        exact sum_le_sum (fun Y hY => hpoint Oa hOa Od hOd Y hY)
      _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
  let ea := (g/2)*Real.binEntropy (2*min ((d : ℝ)/(g*ℓ)) (1/2))+ε+highOmissionExponent τ
  let eb := (g/2)*Real.binEntropy (2*min ((f : ℝ)/(g*ℓ)) (1/2))+ε+highOmissionExponent τ
  let ec := (g/2)*Real.binEntropy (2*min ((f : ℝ)/(g*ℓ)) (1/2))+ε
  have hca : (E.card : ℝ) ≤ ((A.card : ℝ)+1)*Real.exp (ea*ℓ) := by
    have hh := henv τ hτ hτa' B C A d hℓ hAr
    rwa [hkg] at hh
  have hcb : (F.card : ℝ) ≤ ((D.card : ℝ)+1)*Real.exp (eb*ℓ) := by
    have hh := henv τ hτ hτa' B C D f hℓ hDr
    rwa [hkg] at hh
  have hcc : (P.card : ℝ) ≤ ((V.card : ℝ)+1)*Real.exp (ec*ℓ) := by
    have hh := hpre τ hτ.le hτb' B C V f hℓ hVr
    rwa [hkg] at hh
  have hexp := large_multiplicity_exponent_bound (Δ := Δ) (τ := τ) (ε := ε)
    (ℓ := ℓ) (d := d) (f := f) hg.le hg1 hδ.le
  have hprod := mul_le_mul (mul_le_mul hca hcb (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (Real.exp_pos _).le)) hcc (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (mul_nonneg (by positivity) (Real.exp_pos _).le))
  refine hcounts.trans ((mul_le_mul_of_nonneg_right hprod hS).trans ?_)
  have heq : Real.exp (ea*ℓ)*Real.exp (eb*ℓ)*Real.exp (ec*ℓ)*
      Real.exp (largeAvailabilityExponent g Δ δ τ ε ℓ d*ℓ) =
      Real.exp ((largeAvailabilityExponent g Δ δ τ ε ℓ d+ea+eb+ec)*ℓ) := by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = K/(j : ℝ)*((A.card : ℝ)+1)*((D.card : ℝ)+1)*((V.card : ℝ)+1)*
        (Real.exp (ea*ℓ)*Real.exp (eb*ℓ)*Real.exp (ec*ℓ)*
          Real.exp (largeAvailabilityExponent g Δ δ τ ε ℓ d*ℓ)) := by dsimp only [S]; ring
    _ = K/(j : ℝ)*((A.card : ℝ)+1)*((D.card : ℝ)+1)*((V.card : ℝ)+1)*
        Real.exp ((largeAvailabilityExponent g Δ δ τ ε ℓ d+ea+eb+ec)*ℓ) := by rw [heq]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hexp hℓ.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LowAlternativeCount.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem largeLowAlternativePairs_count {B L k j d f : ℕ} {τ C Δ : ℝ}
    (A U D V : Finset ℕ) (hk : k ∈ Icc 1 L)
    (hτ : 0 ≤ τ) (hℓ : 0 < auxiliaryLogLength B)
    (hA : A ⊆ auxiliaryPrimes B) (hU : U ⊆ auxiliaryPrimes B \ A)
    (hAr : RegularPrimeSet B L τ C A) (hUr : RegularPrimeSet B L τ C U)
    (hDr : RegularPrimeSet B L τ C D) (hVr : RegularPrimeSet B L τ C V) :
    (largeLowAlternativePairs B L k j d f τ C Δ A U D V).card ≤
      ∑ Oa ∈ omissionEnvelope B L k τ A d,
        ∑ Od ∈ omissionEnvelope B L k τ D f,
          ∑ Y ∈ regularPrefixChoices B L k V f,
            ((activeLowAdditionClass B L k τ C Δ A (∏ p ∈ A \ Oa, p) j
              ((∏ p ∈ D \ Od, p)*(∏ p ∈ Y, p)) d).filter (fun Z => Z ⊆ U)).card := by
  let E := omissionEnvelope B L k τ A d
  let F := omissionEnvelope B L k τ D f
  let P := regularPrefixChoices B L k V f
  let target := E.sigma (fun Oa => F.sigma (fun Od => P.sigma (fun Y =>
    (activeLowAdditionClass B L k τ C Δ A (∏ p ∈ A \ Oa, p) j
      ((∏ p ∈ D \ Od, p)*(∏ p ∈ Y, p)) d).filter (fun Z => Z ⊆ U))))
  let enc : (Finset ℕ × Finset ℕ) → Σ _ : Finset ℕ, Σ _ : Finset ℕ, Σ _ : Finset ℕ, Finset ℕ :=
    fun XY => ⟨A \ XY.1,⟨D \ XY.2,⟨XY.2 \ D,XY.1 \ A⟩⟩⟩
  have hmap (XY : Finset ℕ × Finset ℕ)
      (hXY : XY ∈ largeLowAlternativePairs B L k j d f τ C Δ A U D V) : enc XY ∈ target := by
    have hh := largeLowAlternativePairs_encoding hk hτ hℓ hA hU hAr hUr hDr hVr hXY
    simpa only [target,enc,E,F,P,mem_sigma] using hh
  have hinj : Set.InjOn enc (largeLowAlternativePairs B L k j d f τ C Δ A U D V) := by
    intro XY _ ZW _ he
    have h₁ := congrArg (fun t : Σ _ : Finset ℕ, Σ _ : Finset ℕ, Σ _ : Finset ℕ, Finset ℕ => t.1) he
    have h₂ := congrArg (fun t : Σ _ : Finset ℕ, Σ _ : Finset ℕ, Σ _ : Finset ℕ, Finset ℕ => t.2.1) he
    have h₃ := congrArg (fun t : Σ _ : Finset ℕ, Σ _ : Finset ℕ, Σ _ : Finset ℕ, Finset ℕ => t.2.2.1) he
    have h₄ := congrArg (fun t : Σ _ : Finset ℕ, Σ _ : Finset ℕ, Σ _ : Finset ℕ, Finset ℕ => t.2.2.2) he
    change A \ XY.1 = A \ ZW.1 at h₁
    change D \ XY.2 = D \ ZW.2 at h₂
    change XY.2 \ D = ZW.2 \ D at h₃
    change XY.1 \ A = ZW.1 \ A at h₄
    apply Prod.ext
    · ext p
      have h₁ := Finset.ext_iff.mp h₁ p
      have h₄ := Finset.ext_iff.mp h₄ p
      simp only [Finset.mem_sdiff] at *
      tauto
    · ext p
      have h₂ := Finset.ext_iff.mp h₂ p
      have h₃ := Finset.ext_iff.mp h₃ p
      simp only [Finset.mem_sdiff] at *
      tauto
  have hc := card_le_card_of_injOn enc hmap hinj
  simpa only [target,card_sigma,E,F,P] using hc

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LowAlternativeExpectation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def tiltedLargeLowPairCount (B L k j d f : ℕ) (τ C Δ : ℝ)
    (A D V : Finset ℕ) : ℝ :=
  ∑ U ∈ (auxiliaryPrimes B \ A).powerset,
    bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) U *
      if RegularPrimeSet B L τ C U then
        ((largeLowAlternativePairs B L k j d f τ C Δ A U D V).card : ℝ) else 0

theorem tiltedLargeLowPairCount_le_classes {B L k j d f : ℕ} {τ C Δ : ℝ}
    (A D V : Finset ℕ) (hk : k ∈ Icc 1 L)
    (hτ : 0 ≤ τ) (hℓ : 0 < auxiliaryLogLength B)
    (hA : A ⊆ auxiliaryPrimes B)
    (hAr : RegularPrimeSet B L τ C A) (hDr : RegularPrimeSet B L τ C D)
    (hVr : RegularPrimeSet B L τ C V) :
    tiltedLargeLowPairCount B L k j d f τ C Δ A D V ≤
      ∑ Oa ∈ omissionEnvelope B L k τ A d,
        ∑ Od ∈ omissionEnvelope B L k τ D f,
          ∑ Y ∈ regularPrefixChoices B L k V f,
            tiltedRegularSubsetCount B L τ C A
              (activeLowAdditionClass B L k τ C Δ A (∏ p ∈ A \ Oa, p) j
                ((∏ p ∈ D \ Od, p)*(∏ p ∈ Y, p)) d) := by
  let μ := fun U => bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) U
  let E := omissionEnvelope B L k τ A d
  let F := omissionEnvelope B L k τ D f
  let P := regularPrefixChoices B L k V f
  let G := fun Oa Od Y => activeLowAdditionClass B L k τ C Δ A (∏ p ∈ A \ Oa, p) j
    ((∏ p ∈ D \ Od, p)*(∏ p ∈ Y, p)) d
  have hmass (U : Finset ℕ) (hU : U ∈ (auxiliaryPrimes B \ A).powerset) : 0 ≤ μ U := by
    apply bernoulliSubsetMass_nonneg (mem_powerset.mp hU)
    intro p hp
    have hprime := auxiliaryPrimes_prime B p (mem_sdiff.mp hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    constructor
    · apply div_nonneg (by norm_num)
      linarith
    · apply (div_le_one (by linarith : (0 : ℝ) < 2*p-1)).mpr
      linarith
  have hpoint (U : Finset ℕ) (hU : U ∈ (auxiliaryPrimes B \ A).powerset) :
      μ U*(if RegularPrimeSet B L τ C U then
        ((largeLowAlternativePairs B L k j d f τ C Δ A U D V).card : ℝ) else 0) ≤
      ∑ Oa ∈ E, ∑ Od ∈ F, ∑ Y ∈ P,
        μ U*(if RegularPrimeSet B L τ C U then (((G Oa Od Y).filter (fun Z => Z ⊆ U)).card : ℝ) else 0) := by
    by_cases hUr : RegularPrimeSet B L τ C U
    · simp only [hUr,ite_true]
      have hc : ((largeLowAlternativePairs B L k j d f τ C Δ A U D V).card : ℝ) ≤
          ∑ Oa ∈ E, ∑ Od ∈ F, ∑ Y ∈ P, (((G Oa Od Y).filter (fun Z => Z ⊆ U)).card : ℝ) := by
        exact_mod_cast largeLowAlternativePairs_count A U D V hk hτ hℓ hA (mem_powerset.mp hU) hAr hUr hDr hVr
      simpa only [mul_sum] using mul_le_mul_of_nonneg_left hc (hmass U hU)
    · simp [hUr]
  calc
    _ ≤ ∑ U ∈ (auxiliaryPrimes B \ A).powerset,
        ∑ Oa ∈ E, ∑ Od ∈ F, ∑ Y ∈ P,
          μ U*(if RegularPrimeSet B L τ C U then (((G Oa Od Y).filter (fun Z => Z ⊆ U)).card : ℝ) else 0) :=
      sum_le_sum hpoint
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro Oa _
      rw [sum_comm]
      apply sum_congr rfl
      intro Od _
      rw [sum_comm]
      rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LowAlternativeBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem large_low_alternative_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {g Δ δ ε : ℝ}
    (hkg : (k : ℝ)/L = g) (hg : 0 < g) (hg1 : g ≤ 1)
    (hΔ : 0 < Δ) (hgap : 2*Δ < g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hε : 0 < ε) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
        ∀ (C : ℝ) (A D V : Finset ℕ) (j d f : ℕ),
          A ⊆ auxiliaryPrimes B → D ⊆ auxiliaryPrimes B → V ⊆ auxiliaryPrimes B →
          RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D → RegularPrimeSet B L τ C V →
          (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
          0 < j → j ≤ auxiliaryCutoff B → (j : ℝ) ≤ (B : ℝ)^2 →
          tiltedLargeLowPairCount B L k j d f τ C Δ A D V ≤
            K/(j : ℝ)*((A.card : ℝ)+1)*((D.card : ℝ)+1)*((V.card : ℝ)+1)*
              Real.exp ((largeMultiplicityBase+largeMultiplicityLoss Δ δ τ ε)*auxiliaryLogLength B) := by
  obtain ⟨τa,hτa,henv⟩ := omissionEnvelope_entropy hk hε
  obtain ⟨τb,hτb,hpre⟩ := regularPrefixChoices_entropy hk hε
  refine ⟨min τa (min τb 1),lt_min hτa (lt_min hτb (by norm_num)),?_⟩
  intro τ hτ hτsmall
  have hτa' : τ ≤ τa := hτsmall.trans (min_le_left _ _)
  have hτb' : τ ≤ τb := (hτsmall.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 := (hτsmall.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨K,hK,hactive⟩ := active_low_addition_class_bound hFord hM hk hkg hg hg1 hΔ hgap hδ hδ1 hτ.le hτ1 hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hactive,auxiliaryLogLength_tendsto.eventually_gt_atTop 0] with B hB hℓ
  intro C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB
  let ℓ := auxiliaryLogLength B
  let E := omissionEnvelope B L k τ A d
  let F := omissionEnvelope B L k τ D f
  let P := regularPrefixChoices B L k V f
  let S := K/(j : ℝ)*Real.exp (largeAvailabilityExponent g Δ δ τ ε ℓ d*ℓ)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hpoint (Oa : Finset ℕ) (_hOa : Oa ∈ E) (Od : Finset ℕ) (_hOd : Od ∈ F)
      (Y : Finset ℕ) (hY : Y ∈ P) :
      tiltedRegularSubsetCount B L τ C A (activeLowAdditionClass B L k τ C Δ A
        (∏ p ∈ A \ Oa, p) j ((∏ p ∈ D \ Od, p)*(∏ p ∈ Y, p)) d) ≤ S := by
    have hYsub : Y ⊆ auxiliaryPrimes B := by
      have hy := mem_powerset.mp (mem_filter.mp hY).1
      have hp : primePrefix B ((k : ℝ)/L) V ⊆ V := by
        unfold primePrefix
        split_ifs
        · exact filter_subset _ _
        · exact subset_rfl
      exact (hy.trans hp).trans hV
    have he0 : 0 < (∏ p ∈ A \ Oa, p : ℕ) :=
      prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hA (mem_sdiff.mp hp).1)).pos)
    have hb0 : 0 < (∏ p ∈ D \ Od, p : ℕ)*(∏ p ∈ Y, p) := mul_pos
      (prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hD (mem_sdiff.mp hp).1)).pos))
      (prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hYsub hp)).pos))
    have heA : (∏ p ∈ A \ Oa, p : ℕ) ≤ ∏ p ∈ A, p :=
      Nat.le_of_dvd (prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hA hp)).pos))
        (prod_dvd_prod_of_subset _ _ id sdiff_subset)
    exact hB C A _ j _ d hA hAsize he0 hb0 hj hcut
      (auxiliary_product_coprime_lag (sdiff_subset.trans hA) hj hcut)
      ((show ((∏ p ∈ A \ Oa, p : ℕ) : ℝ) ≤ (∏ p ∈ A, p : ℕ) by exact_mod_cast heA).trans hAsize) hjB
  have hcount := tiltedLargeLowPairCount_le_classes A D V hk hτ.le hℓ hA hAr hDr hVr
    (j := j) (d := d) (f := f) (Δ := Δ)
  have hcounts : tiltedLargeLowPairCount B L k j d f τ C Δ A D V ≤
      (E.card : ℝ)*F.card*P.card*S := by
    refine hcount.trans ?_
    calc
      _ ≤ ∑ Oa ∈ E, ∑ Od ∈ F, ∑ Y ∈ P, S := by
        apply sum_le_sum
        intro Oa hOa
        apply sum_le_sum
        intro Od hOd
        exact sum_le_sum (fun Y hY => hpoint Oa hOa Od hOd Y hY)
      _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
  let ea := (g/2)*Real.binEntropy (2*min ((d : ℝ)/(g*ℓ)) (1/2))+ε+highOmissionExponent τ
  let eb := (g/2)*Real.binEntropy (2*min ((f : ℝ)/(g*ℓ)) (1/2))+ε+highOmissionExponent τ
  let ec := (g/2)*Real.binEntropy (2*min ((f : ℝ)/(g*ℓ)) (1/2))+ε
  have hca : (E.card : ℝ) ≤ ((A.card : ℝ)+1)*Real.exp (ea*ℓ) := by
    have hh := henv τ hτ hτa' B C A d hℓ hAr
    rwa [hkg] at hh
  have hcb : (F.card : ℝ) ≤ ((D.card : ℝ)+1)*Real.exp (eb*ℓ) := by
    have hh := henv τ hτ hτa' B C D f hℓ hDr
    rwa [hkg] at hh
  have hcc : (P.card : ℝ) ≤ ((V.card : ℝ)+1)*Real.exp (ec*ℓ) := by
    have hh := hpre τ hτ.le hτb' B C V f hℓ hVr
    rwa [hkg] at hh
  have hexp := large_multiplicity_exponent_bound (Δ := Δ) (τ := τ) (ε := ε)
    (ℓ := ℓ) (d := d) (f := f) hg.le hg1 hδ.le
  have hprod := mul_le_mul (mul_le_mul hca hcb (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (Real.exp_pos _).le)) hcc (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (mul_nonneg (by positivity) (Real.exp_pos _).le))
  refine hcounts.trans ((mul_le_mul_of_nonneg_right hprod hS).trans ?_)
  have heq : Real.exp (ea*ℓ)*Real.exp (eb*ℓ)*Real.exp (ec*ℓ)*
      Real.exp (largeAvailabilityExponent g Δ δ τ ε ℓ d*ℓ) =
      Real.exp ((largeAvailabilityExponent g Δ δ τ ε ℓ d+ea+eb+ec)*ℓ) := by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = K/(j : ℝ)*((A.card : ℝ)+1)*((D.card : ℝ)+1)*((V.card : ℝ)+1)*
        (Real.exp (ea*ℓ)*Real.exp (eb*ℓ)*Real.exp (ec*ℓ)*
          Real.exp (largeAvailabilityExponent g Δ δ τ ε ℓ d*ℓ)) := by dsimp only [S]; ring
    _ = K/(j : ℝ)*((A.card : ℝ)+1)*((D.card : ℝ)+1)*((V.card : ℝ)+1)*
        Real.exp ((largeAvailabilityExponent g Δ δ τ ε ℓ d+ea+eb+ec)*ℓ) := by rw [heq]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hexp hℓ.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GeometricFeatureBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem geometric_primeCoarseKernel_bound {m B : ℕ} (hm : 0 < m) (hB : 1 ≤ B)
    {t β a b D M₁ M₂ M₀ : ℝ} (ht : 0 < t) (ha : 0 < a) (hab : a ≤ b)
    (hD : 0 ≤ D) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₀ : 0 ≤ M₀)
    (S : Finset ℤ) (d : ℤ → ℝ) (w₁ w₂ w : ℝ → ℝ)
    (hd : ∀ k ∈ S, |d k| ≤ D)
    (hw₁ : ∀ z, |w₁ z| ≤ M₁) (hw₂ : ∀ z, |w₂ z| ≤ M₂) (hw : ∀ z, |w z| ≤ M₀)
    (x y : auxiliaryPrimes B → Bool) :
    |primeCoarseKernel m B
      (geometricWindowKernel m B t (Real.log a) (Real.log b) S
        (endpointSpatialWeight m B t β d w₁ w₂ w)) x y| ≤
      (m : ℝ)^2*(2*((((1+Real.log b-Real.log a)/t+1)*(D*M₁*M₂*M₀)))*
        (Real.log b-Real.log a+2))/channelMesh m := by
  have hBpos : 0 < B := by omega
  have hBr : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hlogs := Real.log_le_log ha hab
  let M := ((1+Real.log b-Real.log a)/t+1)*(D*M₁*M₂*M₀)
  have hoverlap : 0 ≤ (1+Real.log b-Real.log a)/t+1 :=
    (add_nonneg) (div_nonneg (by linarith) ht.le) zero_le_one
  have hM : 0 ≤ M := mul_nonneg hoverlap (by positivity)
  have hwidth : 0 ≤ Real.log b-Real.log a+1 := by linarith
  have hwidth' : 0 ≤ Real.log b-Real.log a+2 := by linarith
  have hmesh : (B : ℝ)*channelMesh (channelFineCount m B) ≤ 1 :=
    (channelMesh_scale_bound hm hBpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num : -(1/10 : ℝ) ≤ 0))
  obtain ⟨hheight,hsupp⟩ := geometricWindowKernel_bounds hm hB ht hlogs
    (by positivity : 0 ≤ D*M₁*M₂*M₀) S (endpointSpatialWeight m B t β d w₁ w₂ w)
    (endpointSpatialWeight_bound m B t β S d w₁ w₂ w hD hM₁ hM₂ hd hw₁ hw₂ hw)
  have hr := (fineGridKernel_schur (channelFineCount_pos hm hBpos) _ hBr hwidth hM hmesh hheight hsupp).1
  have hh := primeCoarseKernel_bound hm hBpos
    (geometricWindowKernel m B t (Real.log a) (Real.log b) S
      (endpointSpatialWeight m B t β d w₁ w₂ w)) (by positivity : 0 ≤ 2*M*(Real.log b-Real.log a+2))
    (by intro i; convert hr i using 1; ring) x y
  simpa only [M,sub_add_eq_add_sub,add_assoc] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GraphTripleSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem graphTripleWeight_nonzero_supported {B L T : ℕ} (hB : 0 < B) (hT : 0 < T)
    (τ C : ℝ) {i : GraphCoefficientTriple} {j : ℤ}
    (hi : i ∈ arithmeticGraphTriples B T) (hlag : graphTripleLag i = j)
    {n : ℕ} (hw : graphTripleWeight B L τ C T i n ≠ 0) :
    i ∈ supportedGraphTriples B T j := by
  classical
  let a := ∏ p ∈ i.2.1, p
  let b := ∏ p ∈ i.2.2, p
  let c := ∏ p ∈ i.1, p
  have hzero (hu : amplificationOuterWeight B c = 0) : False := by
    apply hw
    simp only [graphTripleWeight, arithmeticGraphPairWeight]
    change (amplificationOuterWeight B c * _ * _) * _ * _ = 0
    rw [hu, zero_mul, zero_mul, zero_mul, zero_mul]
  have hza (hu : amplificationInnerWeight T a c = 0) : False := by
    apply hw
    simp only [graphTripleWeight, arithmeticGraphPairWeight]
    change _ * (_ * _ * amplificationInnerWeight T a c) * _ = 0
    rw [hu, mul_zero, mul_zero, zero_mul]
  have hzb (hu : amplificationInnerWeight T b c = 0) : False := by
    apply hw
    simp only [graphTripleWeight, arithmeticGraphPairWeight]
    change _ * (_ * _ * amplificationInnerWeight T b c) = 0
    rw [hu, mul_zero, mul_zero]
  have hpa : (a,c) ∈ amplificationCoefficientPairs B T := by
    by_contra hn
    have hs := amplificationSmoothWeight_support hB hT a c hn
    exact (mul_ne_zero hzero hza) hs
  have hpb : (b,c) ∈ amplificationCoefficientPairs B T := by
    by_contra hn
    have hs := amplificationSmoothWeight_support hB hT b c hn
    exact (mul_ne_zero hzero hzb) hs
  exact mem_filter.mpr ⟨hi,hlag,hpa,hpb⟩

theorem graphTriple_edge_coprime {B T N : ℕ} {i : GraphCoefficientTriple}
    (hi : i ∈ arithmeticGraphTriples B T) {n : ℕ} (hn : n ∈ graphTripleEdges N i) :
    (∏ p ∈ i.2.1, p).Coprime (∏ p ∈ i.1, p) := by
  classical
  have hs := graphTriple_subsets hi
  have ha : 0 < ∏ p ∈ i.2.1, p :=
    prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hs.2.1 hp)).pos)
  have hc : 0 < ∏ p ∈ i.1, p :=
    prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hs.1 hp)).pos)
  have hg := (mem_filter.mp hi).2
  have hm := (divisorEdge_inverse_mem ha hc hg.2.2.2.1 hg.2.2.2.2 hn).1
  exact (coprime_of_divisor_linear_succ (mem_filter.mp hm).2.2.2.1).1

open Classical in
noncomputable def coprimeGraphTriples (B T : ℕ) (j : ℤ) : Finset GraphCoefficientTriple :=
  (supportedGraphTriples B T j).filter fun i =>
    (∏ p ∈ i.2.1, p).Coprime (∏ p ∈ i.1, p)

theorem graphTriple_size_bound :
    ∀ᶠ B : ℕ in atTop, ∀ T : ℕ, 0 < T →
      (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → ∀ j : ℤ,
      ∀ i ∈ supportedGraphTriples B T j,
        ((∏ p ∈ i.2.1, p : ℕ) : ℝ)*(∏ p ∈ i.2.2, p : ℕ)*(∏ p ∈ i.1, p : ℕ) ≤
          Real.exp (10*(B : ℝ)) := by
  filter_upwards [amplificationCoefficientPairs_size] with B hB
  intro T hT hTs j i hi
  have h := (mem_filter.mp hi).2
  have ha := hB T _ _ hT hTs h.2.1
  have hb := hB T _ _ hT hTs h.2.2
  calc
    _ ≤ Real.exp ((16/5 : ℝ)*B)*Real.exp ((16/5 : ℝ)*B)*Real.exp ((16/5 : ℝ)*B) := by
      gcongr
      exacts [ha.1, hb.1, ha.2]
    _ = Real.exp ((48/5 : ℝ)*B) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (10*(B : ℝ)) := Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) B])

end JointDickman

end OAI

end
