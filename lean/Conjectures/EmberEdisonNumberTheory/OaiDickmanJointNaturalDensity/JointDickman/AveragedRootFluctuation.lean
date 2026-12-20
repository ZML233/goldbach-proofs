import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FrozenHistogramError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TotientProductTruncation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve.JointDickman.Arithmetic.RequiredPrimeSubset
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RemainderFailureWeight
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeDigitCRT
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointFourierReflection
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesTruncation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PositiveArithmeticGraph
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HistogramProductError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphCoefficientReindex
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidatePairSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.IndependentRegularityLoss
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointSplitAverage
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteHitMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs

open Classical in
theorem finitePushMass_probability {Ω A : Type*} [Fintype Ω] [Fintype A]
    (w : Ω → ℝ) (f : Ω → A) (E : A → Prop) :
    finiteProbability (finitePushMass w f) E = finiteProbability w (fun x => E (f x)) := by
  simp only [finiteProbability_eq_indicator_mean,finiteExpectation]
  exact finitePushMass_test_real w f (fun a => if E a then 1 else 0)

open Classical in
theorem finiteHitMass_l1_point {α : Type*} [DecidableEq α]
    (I : Finset α) (w : I.powerset → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hwone : ∑ S, w S = 1) :
    (∑ S, |w S-(if S.val = ∅ then 1 else 0)|) ≤
      2*∑ i ∈ I, finiteProbability w (fun S => i ∈ S.val) := by
  let empty : I.powerset := ⟨∅,by simp⟩
  have hempty (S : I.powerset) : S = empty ↔ S.val = ∅ := Subtype.ext_iff
  have hp := finiteMass_l1_point w hw hwone empty
  simp only [hempty] at hp
  rw [hp]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hevent : (fun S : I.powerset => S.val ≠ ∅) =
      (fun S => ∃ i ∈ I, i ∈ S.val) := by
    funext S
    apply propext
    constructor
    · intro h
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
      exact ⟨i,mem_powerset.mp S.property hi,hi⟩
    · rintro ⟨i,_,hi⟩ h
      simp only [h,Finset.notMem_empty] at hi
  simp only [ne_eq,hempty] at ⊢
  rw [hevent]
  exact finiteProbability_exists_mem w hw I (fun i S => i ∈ S.val)

open Classical in
theorem finiteHitMass_l1_le_marginals {α : Type*} [DecidableEq α]
    (I : Finset α) (w v : I.powerset → ℝ)
    (hw : ∀ S, 0 ≤ w S) (hv : ∀ S, 0 ≤ v S)
    (hwone : ∑ S, w S = 1) (hvone : ∑ S, v S = 1) :
    (∑ S, |w S-v S|) ≤
      2*∑ i ∈ I, finiteProbability w (fun S => i ∈ S.val)+
      2*∑ i ∈ I, finiteProbability v (fun S => i ∈ S.val) := by
  calc
    _ ≤ (∑ S, |w S-(if S.val = ∅ then 1 else 0)|)+
        ∑ S, |v S-(if S.val = ∅ then 1 else 0)| := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro S _
      simpa only [abs_sub_comm] using
        abs_sub_le (w S) (if S.val = ∅ then 1 else 0) (v S)
    _ ≤ _ := add_le_add (finiteHitMass_l1_point I w hw hwone)
      (finiteHitMass_l1_point I v hv hvone)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RestrictedRootMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs

noncomputable def restrictedRootMass {α : Type*} [DecidableEq α]
    (I : Finset α) {p : ℕ} (root : α → ZMod p) (U : Finset (ZMod p))
    (S : I.powerset) : ℝ :=
  finitePushMass (fun _ : U => 1/(U.card : ℝ)) (fun r => rootHitType I root r.val) S

theorem restrictedRootMass_nonneg {α : Type*} [DecidableEq α]
    (I : Finset α) {p : ℕ} (root : α → ZMod p) (U : Finset (ZMod p))
    (S : I.powerset) : 0 ≤ restrictedRootMass I root U S :=
  finitePushMass_nonneg _ (fun _ => by positivity) _ _

theorem restrictedRootMass_sum {α : Type*} [DecidableEq α]
    (I : Finset α) {p : ℕ} (root : α → ZMod p) (U : Finset (ZMod p)) (hU : 0 < U.card) :
    (∑ S, restrictedRootMass I root U S) = 1 := by
  classical
  unfold restrictedRootMass
  rw [finitePushMass_sum]
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  field_simp

open Classical in
theorem restrictedRootMass_hit_le {α : Type*} [DecidableEq α]
    (I : Finset α) {p : ℕ} (root : α → ZMod p) (U : Finset (ZMod p))
    {i : α} (hi : i ∈ I) :
    finiteProbability (restrictedRootMass I root U) (fun S => i ∈ S.val) ≤ 1/(U.card : ℝ) := by
  unfold restrictedRootMass
  rw [finitePushMass_probability]
  unfold finiteProbability
  have he (r : U) : i ∈ (rootHitType I root r.val).val ↔ root i = r.val := by
    simp only [rootHitType,rootHitSet,mem_filter,hi,true_and]
  simp only [he]
  have hh : (∑ r : U, if root i = r.val then 1/(U.card : ℝ) else 0) =
      ∑ r ∈ U, if root i = r then 1/(U.card : ℝ) else 0 :=
    sum_coe_sort U (fun r => if root i = r then 1/(U.card : ℝ) else 0)
  rw [hh]
  by_cases hr : root i ∈ U
  · simp [eq_comm,hr]
  · simp [eq_comm,hr]

open Classical in
theorem bernoulliSubsetMass_hit {α : Type*} [DecidableEq α]
    (I : Finset α) (q : α → ℝ) {i : α} (hi : i ∈ I) :
    finiteProbability (fun S : I.powerset => bernoulliSubsetMass I q S.val)
      (fun S => i ∈ S.val) = q i := by
  unfold finiteProbability
  dsimp only
  have hh := sum_coe_sort I.powerset
    (fun S => if i ∈ S then bernoulliSubsetMass I q S else 0)
  calc
    _ = ∑ S ∈ I.powerset, if i ∈ S then bernoulliSubsetMass I q S else 0 := by
      convert hh using 1
      apply sum_congr rfl
      intro S _
      by_cases hs : i ∈ S.val <;> simp [hs]
    _ = q i := by
      simpa only [singleton_subset_iff,prod_singleton] using
        bernoulliSubsetMass_required I {i} q (singleton_subset_iff.mpr hi)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RestrictedRootComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs

open Classical in
theorem restrictedRootMass_eq_categorical {α : Type*} [DecidableEq α]
    (I : Finset α) {p : ℕ} (root : α → ZMod p)
    (hinj : Set.InjOn root I) (U : Finset (ZMod p)) (hU : 0 < U.card)
    (hroot : ∀ i ∈ I, root i ∈ U) (S : I.powerset) :
    restrictedRootMass I root U S =
      categoricalSubsetMass I (fun _ => 1/(U.card : ℝ)) S.val := by
  have h := root_site_uniform_restricted_mean I root hinj U hU hroot
    (fun R => if R = S.val then (1 : ℝ) else 0)
  have hr : (∑ R ∈ I.powerset, categoricalSubsetMass I (fun _ => 1/(U.card : ℝ)) R*
      (if R = S.val then 1 else 0)) =
      categoricalSubsetMass I (fun _ => 1/(U.card : ℝ)) S.val := by
    simp only [mul_ite,mul_one,mul_zero]
    exact (sum_ite_eq' I.powerset S.val _).trans (ite_eq_left S.property)
  rw [hr] at h
  apply Eq.trans _ h
  unfold restrictedRootMass finitePushMass
  simp only [rootHitType,Subtype.ext_iff,sum_div,ite_div,zero_div]
  exact sum_coe_sort U (fun r => if rootHitSet I root r = S.val then 1/(U.card : ℝ) else 0)

open Classical in

theorem restrictedRootMass_l1_crude {α : Type*} [DecidableEq α]
    (I : Finset α) {p : ℕ} (hp : p.Prime) (root : α → ZMod p)
    (U : Finset (ZMod p)) (hU : 0 < U.card) :
    (∑ S : I.powerset, |restrictedRootMass I root U S-
      bernoulliSubsetMass I (fun _ => 1/(p : ℝ)) S.val|) ≤
      2*(I.card : ℝ)/(U.card : ℝ)+2*(I.card : ℝ)/(p : ℝ) := by
  have hq (i : α) (_hi : i ∈ I) : 0 ≤ 1/(p : ℝ) ∧ 1/(p : ℝ) ≤ 1 := by
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact ⟨by positivity,(div_le_one hpos).mpr (by exact_mod_cast hp.one_le)⟩
  have hv : (∑ S : I.powerset, bernoulliSubsetMass I (fun _ => 1/(p : ℝ)) S.val) = 1 :=
    (sum_coe_sort _ _).trans (bernoulliSubsetMass_sum _ _)
  apply (finiteHitMass_l1_le_marginals I (restrictedRootMass I root U)
    (fun S => bernoulliSubsetMass I (fun _ => 1/(p : ℝ)) S.val)
    (restrictedRootMass_nonneg I root U)
    (fun S => bernoulliSubsetMass_nonneg (mem_powerset.mp S.property) hq)
    (restrictedRootMass_sum I root U hU) hv).trans
  calc
    _ ≤ 2*(∑ _i ∈ I, 1/(U.card : ℝ))+2*(∑ _i ∈ I, 1/(p : ℝ)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi =>
          restrictedRootMass_hit_le I root U hi)) (by norm_num)
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum (fun i hi => (bernoulliSubsetMass_hit I _ hi).le)
    _ = _ := by simp [div_eq_mul_inv]; ring

open Classical in
theorem restrictedRootMass_l1_good {α : Type*} [DecidableEq α]
    (I : Finset α) {p : ℕ} [NeZero p] (root : α → ZMod p)
    (hinj : Set.InjOn root I) (forbidden : Finset (ZMod p))
    (hsize : forbidden.card < p) (hhalf : 2*forbidden.card ≤ p)
    (havoid : ∀ i ∈ I, root i ∉ forbidden) :
    (∑ S : I.powerset, |restrictedRootMass I root (univ \ forbidden) S-
      bernoulliSubsetMass I (fun _ => 1/(p : ℝ)) S.val|) ≤
      8*((I.card : ℝ)+(forbidden.card : ℝ))^2/(p : ℝ)^2 := by
  have hcard : (univ \ forbidden).card = p-forbidden.card := by
    rw [card_sdiff_of_subset (subset_univ forbidden),card_univ,ZMod.card]
  have hU : 0 < (univ \ forbidden).card := by rw [hcard]; omega
  have hroot (i : α) (hi : i ∈ I) : root i ∈ univ \ forbidden :=
    mem_sdiff.mpr ⟨mem_univ _,havoid i hi⟩
  simp_rw [restrictedRootMass_eq_categorical I root hinj _ hU hroot,hcard]
  exact (sum_coe_sort _ _).trans_le (unoccupied_categorical_l1 I p forbidden.card hsize hhalf)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/OutsideCandidateMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def outsideCandidatePrimeMass {M : ℕ} (I : Finset (BlockCandidateIndex M))
    (p : ℕ) [Fact p.Prime] (S : I.powerset) : ℝ :=
  restrictedRootMass I (candidateModRoot p) (univ \ univ.image (blockSiteRoot M p)) S

theorem blockForbidden_card {M p : ℕ} (hp : M < p) :
    (univ.image (blockSiteRoot M p)).card = M := by
  classical
  rw [card_image_of_injective _ (blockSiteRoot_injective M p hp),card_univ,Fintype.card_fin]

theorem outsideCandidatePrimeMass_nonneg {M : ℕ} (I : Finset (BlockCandidateIndex M))
    (p : ℕ) [Fact p.Prime] (S : I.powerset) : 0 ≤ outsideCandidatePrimeMass I p S :=
  restrictedRootMass_nonneg _ _ _ _

theorem outsideCandidatePrimeMass_sum {M : ℕ} (I : Finset (BlockCandidateIndex M))
    (p : ℕ) [Fact p.Prime] (hp : M < p) : (∑ S, outsideCandidatePrimeMass I p S) = 1 := by
  apply restrictedRootMass_sum
  rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,blockForbidden_card hp]
  omega

open Classical in
theorem outsideCandidatePrimeMass_l1 {B M p : ℕ} [Fact p.Prime]
    (I : Finset (BlockCandidateIndex M)) (hp : p ∈ auxiliaryPrimes B)
    (hsize : M < p) (hhalf : 2*M ≤ p) :
    (∑ S : I.powerset, |outsideCandidatePrimeMass I p S-
      bernoulliSubsetMass I (fun _ => 1/(p : ℝ)) S.val|) ≤
      8*((I.card : ℝ)+(M : ℝ))^2/(p : ℝ)^2+
        if p ∈ candidateDefectPrimes B I then 6*(I.card : ℝ)/(p : ℝ) else 0 := by
  have hcard := blockForbidden_card hsize
  by_cases hbad : p ∈ candidateDefectPrimes B I
  · rw [ite_eq_left hbad]
    have hU : 0 < (univ \ univ.image (blockSiteRoot M p)).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,hcard]
      omega
    have hh := restrictedRootMass_l1_crude I (Fact.out : p.Prime) (candidateModRoot p)
      (univ \ univ.image (blockSiteRoot M p)) hU
    have hc : (univ \ univ.image (blockSiteRoot M p)).card = p-M := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,hcard]
    rw [hc] at hh
    have hrec := (unoccupied_reciprocal_estimates p M hsize hhalf).1
    calc
      _ ≤ 2*(I.card : ℝ)/((p-M : ℕ) : ℝ)+2*(I.card : ℝ)/(p : ℝ) := hh
      _ ≤ 6*(I.card : ℝ)/(p : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hrec (show 0 ≤ 2*(I.card : ℝ) by positivity)
        calc
          _ = (2*(I.card : ℝ))*(1/((p-M : ℕ) : ℝ))+2*(I.card : ℝ)/(p : ℝ) := by ring
          _ ≤ (2*(I.card : ℝ))*(2/(p : ℝ))+2*(I.card : ℝ)/(p : ℝ) := add_le_add h le_rfl
          _ = _ := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · rw [ite_eq_right hbad,add_zero]
    obtain ⟨hinj,havoid⟩ := candidate_good_prime_roots I hp hbad
    have hn (e : BlockCandidateIndex M) (he : e ∈ I) :
        candidateModRoot p e ∉ univ.image (blockSiteRoot M p) := by
      rintro h
      obtain ⟨s,_,hs⟩ := mem_image.mp h
      exact havoid e he s hs.symm
    have hh := restrictedRootMass_l1_good I (candidateModRoot p) hinj
      (univ.image (blockSiteRoot M p)) (by rwa [hcard]) (by rwa [hcard]) hn
    simpa only [outsideCandidatePrimeMass,hcard] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/OutsideCandidateProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def outsideCandidateProductMass {M : ℕ} (B : ℕ)
    (I : Finset (BlockCandidateIndex M)) (Q : Finset ℕ) (hQ : Q ⊆ auxiliaryPrimes B)
    (R : Q → I.powerset) : ℝ :=
  finiteProductMass (fun p : Q => @outsideCandidatePrimeMass M I p.val
    ⟨auxiliaryPrimes_prime B p.val (hQ p.property)⟩) R

open Classical in
theorem outsideCandidateProduct_l1 {B M : ℕ} (I : Finset (BlockCandidateIndex M))
    (Q : Finset ℕ) (hQ : Q ⊆ auxiliaryPrimes B)
    (hsize : ∀ p ∈ Q, M < p) (hhalf : ∀ p ∈ Q, 2*M ≤ p) :
    (∑ R, |outsideCandidateProductMass B I Q hQ R-
      bernoulliProductMass I (fun p : Q => fun _ => 1/(p.val : ℝ)) R|) ≤
      8*((I.card : ℝ)+(M : ℝ))^2*(∑ p ∈ auxiliaryPrimes B, 1/(p : ℝ)^2)+
        6*(I.card : ℝ)*(∑ p ∈ candidateDefectPrimes B I, 1/(p : ℝ)) := by
  let a := fun p : Q => @outsideCandidatePrimeMass M I p.val
    ⟨auxiliaryPrimes_prime B p.val (hQ p.property)⟩
  let b := fun p : Q => fun S : I.powerset => bernoulliSubsetMass I (fun _ => 1/(p.val : ℝ)) S.val
  have ha (p : Q) (S : I.powerset) : 0 ≤ a p S := by
    let : Fact p.val.Prime := ⟨auxiliaryPrimes_prime B p.val (hQ p.property)⟩
    exact outsideCandidatePrimeMass_nonneg I p.val S
  have haone (p : Q) : ∑ S, a p S = 1 := by
    let : Fact p.val.Prime := ⟨auxiliaryPrimes_prime B p.val (hQ p.property)⟩
    exact outsideCandidatePrimeMass_sum I p.val (hsize p.val p.property)
  have hb (p : Q) (S : I.powerset) : 0 ≤ b p S := by
    apply bernoulliSubsetMass_nonneg (mem_powerset.mp S.property)
    intro _ _
    have hp : (1 : ℝ) ≤ p.val := by
      exact_mod_cast (auxiliaryPrimes_prime B p.val (hQ p.property)).one_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr hp⟩
  have hbone (p : Q) : ∑ S, b p S = 1 :=
    (sum_coe_sort _ _).trans (bernoulliSubsetMass_sum _ _)
  have hlocal (p : Q) : (∑ S, |a p S-b p S|) ≤
      8*((I.card : ℝ)+(M : ℝ))^2/(p.val : ℝ)^2+
        if p.val ∈ candidateDefectPrimes B I then 6*(I.card : ℝ)/(p.val : ℝ) else 0 :=
    @outsideCandidatePrimeMass_l1 B M p.val
      ⟨auxiliaryPrimes_prime B p.val (hQ p.property)⟩ I (hQ p.property)
      (hsize p.val p.property) (hhalf p.val p.property)
  have hsq : (∑ p ∈ Q, 1/(p : ℝ)^2) ≤ ∑ p ∈ auxiliaryPrimes B, 1/(p : ℝ)^2 :=
    sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)
  have hdef : Q.filter (fun p => p ∈ candidateDefectPrimes B I) ⊆ candidateDefectPrimes B I :=
    fun _ hp => (mem_filter.mp hp).2
  have hrec : (∑ p ∈ Q, if p ∈ candidateDefectPrimes B I then 1/(p : ℝ) else 0) ≤
      ∑ p ∈ candidateDefectPrimes B I, 1/(p : ℝ) := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg hdef (fun _ _ _ => by positivity)
  calc
    _ ≤ ∑ p : Q, ∑ S, |a p S-b p S| := finiteProductMass_l1_le a b ha hb haone hbone
    _ ≤ ∑ p : Q, (8*((I.card : ℝ)+(M : ℝ))^2/(p.val : ℝ)^2+
        if p.val ∈ candidateDefectPrimes B I then 6*(I.card : ℝ)/(p.val : ℝ) else 0) :=
      sum_le_sum (fun p _ => hlocal p)
    _ = 8*((I.card : ℝ)+(M : ℝ))^2*(∑ p ∈ Q, 1/(p : ℝ)^2)+
        6*(I.card : ℝ)*(∑ p ∈ Q, if p ∈ candidateDefectPrimes B I then 1/(p : ℝ) else 0) := by
      rw [show (∑ p : Q, (8*((I.card : ℝ)+(M : ℝ))^2/(p.val : ℝ)^2+
        if p.val ∈ candidateDefectPrimes B I then 6*(I.card : ℝ)/(p.val : ℝ) else 0)) =
        ∑ p ∈ Q, (8*((I.card : ℝ)+(M : ℝ))^2/(p : ℝ)^2+
        if p ∈ candidateDefectPrimes B I then 6*(I.card : ℝ)/(p : ℝ) else 0) from
          sum_coe_sort Q (fun p : ℕ => (8*((I.card : ℝ)+(M : ℝ))^2/(p : ℝ)^2+
            if p ∈ candidateDefectPrimes B I then 6*(I.card : ℝ)/(p : ℝ) else 0))]
      simp only [sum_add_distrib,mul_sum]
      apply congrArg₂ (· + ·)
      · apply sum_congr rfl; intro p _; ring
      · apply sum_congr rfl; intro p _; split_ifs <;> ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity))
      (mul_le_mul_of_nonneg_left hrec (by positivity))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RootComparisonScale.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem candidate_count_power_bound {B M N : ℕ} (hM : M ≤ B^2) (hN : N ≤ M^2*B^2) :
    N ≤ B^6 := by
  calc
    N ≤ M^2*B^2 := hN
    _ ≤ (B^2)^2*B^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM 2)
    _ = B^6 := by ring

theorem root_product_error_polynomial {B M N : ℕ} (hB : 1 ≤ B)
    (hM : M ≤ B^2) (hN : N ≤ M^2*B^2) {U D : ℝ}
    (hU : U ≤ 1/(auxiliaryCutoff B : ℝ))
    (hD : D ≤ (N : ℝ)*(2+5*(M : ℝ)+8*N)*(B : ℝ)/(Real.log 2*auxiliaryCutoff B)) :
    8*((N : ℝ)+(M : ℝ))^2*U+6*(N : ℝ)*D ≤
      212*(B : ℝ)^19/(auxiliaryCutoff B : ℝ) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hB)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hP : (0 : ℝ) < auxiliaryCutoff B := by
    exact_mod_cast (pow_pos (lt_of_lt_of_le Nat.zero_lt_one hB) 1000)
  have hn : (N : ℝ) ≤ (B : ℝ)^6 := by exact_mod_cast candidate_count_power_bound hM hN
  have hm : (M : ℝ) ≤ (B : ℝ)^6 := by
    exact (show (M : ℝ) ≤ (B : ℝ)^2 by exact_mod_cast hM).trans
      (pow_le_pow_right₀ hB1 (by norm_num : 2 ≤ 6))
  have hb6 : (1 : ℝ) ≤ (B : ℝ)^6 := one_le_pow₀ hB1
  have hlog : (1/2 : ℝ) ≤ Real.log 2 := by have h := Real.log_two_gt_d9; linarith
  have hrec : 1/(Real.log 2*auxiliaryCutoff B) ≤ 2/(auxiliaryCutoff B : ℝ) := by
    have hh : (auxiliaryCutoff B : ℝ)/2 ≤ Real.log 2*auxiliaryCutoff B := by nlinarith
    calc
      _ ≤ 1/((auxiliaryCutoff B : ℝ)/2) := one_div_le_one_div_of_le (by positivity) hh
      _ = _ := by ring
  have hd : D ≤ 30*(B : ℝ)^13/(auxiliaryCutoff B : ℝ) := by
    calc
      D ≤ (N : ℝ)*(2+5*(M : ℝ)+8*N)*(B : ℝ)*(1/(Real.log 2*auxiliaryCutoff B)) := by
        convert hD using 1; ring
      _ ≤ (B : ℝ)^6*(15*(B : ℝ)^6)*(B : ℝ)*(2/(auxiliaryCutoff B : ℝ)) := by
        gcongr
        nlinarith
      _ = _ := by ring
  have hf : 8*((N : ℝ)+(M : ℝ))^2*U ≤ 32*(B : ℝ)^19/(auxiliaryCutoff B : ℝ) := by
    calc
      _ ≤ 8*((N : ℝ)+(M : ℝ))^2*(1/(auxiliaryCutoff B : ℝ)) := by gcongr
      _ ≤ 8*(2*(B : ℝ)^6)^2*(1/(auxiliaryCutoff B : ℝ)) := by gcongr; linarith
      _ = 32*(B : ℝ)^12/(auxiliaryCutoff B : ℝ) := by ring
      _ ≤ _ := by gcongr; norm_num
  have hg : 6*(N : ℝ)*D ≤ 180*(B : ℝ)^19/(auxiliaryCutoff B : ℝ) := by
    calc
      _ ≤ 6*(N : ℝ)*(30*(B : ℝ)^13/(auxiliaryCutoff B : ℝ)) := by gcongr
      _ ≤ 6*(B : ℝ)^6*(30*(B : ℝ)^13/(auxiliaryCutoff B : ℝ)) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ 32*(B : ℝ)^19/(auxiliaryCutoff B : ℝ)+180*(B : ℝ)^19/(auxiliaryCutoff B : ℝ) :=
      (add_le_add) hf hg
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/DischargedMinorArcBox.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Finset MeasureTheory
open scoped Topology

theorem minorArc_box_bound_bounded_log
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {a b c d ε : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop, ∀ T X : ℝ, 0 < T → 0 < X →
      (9/10 : ℝ)*B ≤ Real.log X → Real.log X ≤ (11/5 : ℝ)*B →
      Real.log (T*X) ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B) →
      ∀ j : ℕ, ∀ g h : Finset ℕ → ℝ,
      (∀ S ⊆ auxiliaryPrimes B, |g S| ≤ 1) →
      (∀ S ⊆ auxiliaryPrimes B, |h S| ≤ 1) →
      ∀ (w₁ w₂ w₃ w₃' : ℝ → ℝ) (M M₃ N₃ : ℝ),
      0 ≤ M → 0 ≤ M₃ → 0 ≤ N₃ →
      (∀ t, |w₁ t| ≤ M) → (∀ t, |w₂ t| ≤ M) →
      (∀ t, HasDerivAt w₃ (w₃' t) t) → Continuous w₃' →
      (∀ t, |w₃ t| ≤ M₃) → (∀ t, |w₃' t| ≤ N₃) →
      (∀ t, t ≤ c ∨ d < t → w₃ t = 0) →
      ‖(B : ℂ)*(∫ θ in minorArcRegion B j X,
        endpointFourierSum B a b (T*X) g w₁ θ *
        endpointFourierSum B a b (T*X) h w₂ (-θ) *
        smoothCoefficientAdditiveSum B X (-(j : ℝ)*θ) w₃)‖ ≤
      K*M^2*(2*M₃+N₃*(d-c))*(B : ℝ)^(-5/4+ε)/T := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hmom⟩ := endpoint_fourier_moments hSD hM hMP ha hab (half_pos hε)
  obtain ⟨C₃,hC₃,hminor⟩ := smooth_coefficient_minorArc_bounded_log hc hcd (half_pos hε)
  have hd : 0 < d := hc.trans_le hcd
  refine ⟨C₂*C₃*d,by positivity,?_⟩
  filter_upwards [hmom,hminor,eventually_gt_atTop 0] with B hmomB hminorB hB
  intro T X hT hX hlogX hlogXhi hlogTX j g h hg hh w₁ w₂ w₃ w₃' M M₃ N₃ hM0 hM₃ hN₃
    hw₁ hw₂ hw₃ hw₃' hbw₃ hbw₃' hsupp
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  let Q := C₂*M^2*(B : ℝ)^(-7/4+ε/2)/(T*X)
  let D := C₃*d*(2*M₃+N₃*(d-c))*X*(B : ℝ)^(-1/2+ε/2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF := (hmomB (T*X) (mul_pos hT hX) hlogTX.1 hlogTX.2 g hg w₁ M hM0 hw₁).2
  have hG : (∫ θ in (0 : ℝ)..1, ‖endpointFourierSum B a b (T*X) h w₂ (-θ)‖^2) ≤ Q := by
    simpa only [endpointFourierSum_neg_norm] using
      (hmomB (T*X) (mul_pos hT hX) hlogTX.1 hlogTX.2 h hh w₂ M hM0 hw₂).2
  have hint := discarded_region_integral_bound
    (H := fun θ => smoothCoefficientAdditiveSum B X (-(j : ℝ)*θ) w₃)
    (minorArcRegion_measurable B j X) (minorArcRegion_subset B j X) hD
    (endpointFourierSum_continuous B a b (T*X) g w₁)
    ((endpointFourierSum_continuous B a b (T*X) h w₂).comp continuous_neg)
    (fun θ hθ => hminorB X (-(j : ℝ)*θ) hX hlogX hlogXhi hθ.2 w₃ w₃' M₃ N₃
      hM₃ hN₃ hw₃ hw₃' hbw₃ hbw₃' hsupp)
  rw [norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (B : ℝ)*(D/2*(Q+Q)) := mul_le_mul_of_nonneg_left
      (hint.trans (mul_le_mul_of_nonneg_left (add_le_add hF hG) (div_nonneg hD (by norm_num)))) hB0.le
    _ = _ := by
      have hp : (B : ℝ)^(-5/4+ε) =
          (B : ℝ)*(B : ℝ)^(-1/2+ε/2)*(B : ℝ)^(-7/4+ε/2) := by
        calc
          _ = (B : ℝ)^((1+(-1/2+ε/2))+(-7/4+ε/2)) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hB0,Real.rpow_add hB0,Real.rpow_one]
      rw [hp]
      dsimp [D,Q]
      field_simp
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GeometricDiscardedArcs.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology

noncomputable def geometricBoxIntegrand (B j : ℕ) (a b T t : ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ w₃ : ℝ → ℝ)
    (k : ℤ) (θ : ℝ) : ℂ :=
  endpointFourierSum B a b (Real.exp ((k : ℝ)*t)) (subsetSiteTest (auxiliaryPrimes B) g) w₁ θ*
    endpointFourierSum B a b (Real.exp ((k : ℝ)*t)) (subsetSiteTest (auxiliaryPrimes B) h) w₂ (-θ)*
    smoothCoefficientAdditiveSum B (Real.exp ((k : ℝ)*t)/T) (-(j : ℝ)*θ) w₃

theorem geometric_discarded_arcs_vanishing
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {a b l u t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u) (ht : 0 < t)
    (w₁ w₂ w₃ w₃' : ℝ → ℝ) {M M₃ N₃ : ℝ}
    (hM0 : 0 ≤ M) (hM₃ : 0 ≤ M₃) (hN₃ : 0 ≤ N₃)
    (hw₁ : ∀ x, |w₁ x| ≤ M) (hw₂ : ∀ x, |w₂ x| ≤ M)
    (hw₃ : ∀ x, HasDerivAt w₃ (w₃' x) x) (hw₃' : Continuous w₃')
    (hwb₃ : ∀ x, |w₃ x| ≤ M₃) (hwd₃ : ∀ x, |w₃' x| ≤ N₃)
    (hsupp : ∀ x, x ≤ l ∨ u < x → w₃ x = 0) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
      ∀ T : ℝ, 0 < T → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ Q : ℕ, (B : ℝ)^(2/5 : ℝ) ≤ Q → ∀ j : ℕ,
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*‖(B : ℂ)*∑ k ∈ S,
        ((∫ θ in minorArcRegion B j (Real.exp ((k : ℝ)*t)/T),
            geometricBoxIntegrand B j a b T t g h w₁ w₂ w₃ k θ)+
          (∫ θ in largeMajorArcRegion B j (Real.exp ((k : ℝ)*t)/T) Q,
            geometricBoxIntegrand B j a b T t g h w₁ w₂ w₃ k θ))‖ ≤ ε B := by
  obtain ⟨C₁,hC₁,hminor⟩ := minorArc_box_bound_bounded_log hSD hM hMP ha hab hl hlu
    (by norm_num : (0 : ℝ) < 1/20)
  obtain ⟨C₂,D,K,hC₂,hD,hK,hmajor⟩ := largeMajorArc_box_bound hSD hSW hM hMP ha hab hl hlu
    (by norm_num : (0 : ℝ) < 1/20)
  let A := C₁*M^2*(2*M₃+N₃*(u-l))
  let C := C₂*M^2*(D*M₃*(u-l)+K*u*(2*M₃+(N₃+2*Real.pi*M₃)*(u-l)))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; have hu := hl.trans_le hlu; positivity
  let ε₁ := fun B : ℕ => ((8/(5*t)+1)*A)*(B : ℝ)^((-(6/5 : ℝ))+1)
  let ε₂ := fun B : ℕ => ((8/(5*t)+1)*C)*(B : ℝ)^((-(11/10 : ℝ))+1)
  refine ⟨fun B => ε₁ B+ε₂ B,?_,?_⟩
  · simpa using (geometric_box_error_vanishing (C := A) (r := -(6/5 : ℝ)) ht (by norm_num)).add
      (geometric_box_error_vanishing (C := C) (r := -(11/10 : ℝ)) ht (by norm_num))
  filter_upwards [hminor,hmajor,eventually_ge_atTop 1] with B hmin hmaj hB
  intro T hT S hbox hlog Q hQ j g h hg hh
  have hN (k : ℤ) : T*(Real.exp ((k : ℝ)*t)/T) = Real.exp ((k : ℝ)*t) := by field_simp
  have hNlog (k : ℤ) (hk : k ∈ S) : Real.log (T*(Real.exp ((k : ℝ)*t)/T)) ∈
      Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B) := by rw [hN,Real.log_exp]; exact hbox k hk
  let E₁ := fun k : ℤ => (B : ℂ)*(∫ θ in minorArcRegion B j (Real.exp ((k : ℝ)*t)/T),
    geometricBoxIntegrand B j a b T t g h w₁ w₂ w₃ k θ)
  let E₂ := fun k : ℤ => (B : ℂ)*(∫ θ in largeMajorArcRegion B j (Real.exp ((k : ℝ)*t)/T) Q,
    geometricBoxIntegrand B j a b T t g h w₁ w₂ w₃ k θ)
  have he₁ : ∀ k ∈ S, T*‖E₁ k‖ ≤ A*(B : ℝ)^(-(6/5 : ℝ)) := by
    intro k hk
    have he := hmin T (Real.exp ((k : ℝ)*t)/T) hT (div_pos (Real.exp_pos _) hT)
      (hlog k hk).1 (hlog k hk).2 (hNlog k hk) j (subsetSiteTest (auxiliaryPrimes B) g)
      (subsetSiteTest (auxiliaryPrimes B) h) (fun _ _ => hg _) (fun _ _ => hh _)
      w₁ w₂ w₃ w₃' M M₃ N₃ hM0 hM₃ hN₃ hw₁ hw₂ hw₃ hw₃' hwb₃ hwd₃ hsupp
    rw [hN] at he
    norm_num only [show (-5/4+(1/20 : ℝ)) = -6/5 by norm_num] at he
    simpa only [E₁,E₂,geometricBoxIntegrand,A,C,mul_comm T] using (le_div_iff₀ hT).mp he
  have he₂ : ∀ k ∈ S, T*‖E₂ k‖ ≤ C*(B : ℝ)^(-(11/10 : ℝ)) := by
    intro k hk
    have he := hmaj T (Real.exp ((k : ℝ)*t)/T) hT (div_pos (Real.exp_pos _) hT)
      (hlog k hk) (hNlog k hk) Q hQ j (subsetSiteTest (auxiliaryPrimes B) g)
      (subsetSiteTest (auxiliaryPrimes B) h) (fun _ _ => hg _) (fun _ _ => hh _)
      w₁ w₂ w₃ w₃' M M₃ N₃ hM0 hM₃ hN₃ hw₁ hw₂ hw₃ hw₃' hwb₃ hwd₃ hsupp
    rw [hN] at he
    norm_num only [show (-23/20+(1/20 : ℝ)) = -11/10 by norm_num] at he
    simpa only [E₁,E₂,geometricBoxIntegrand,A,C,mul_comm T] using (le_div_iff₀ hT).mp he
  have hsum₁ := geometric_box_error_sum hB ht S hbox E₁ hT.le hA he₁
  have hsum₂ := geometric_box_error_sum hB ht S hbox E₂ hT.le hC he₂
  have heq : (B : ℂ)*∑ k ∈ S,
      ((∫ θ in minorArcRegion B j (Real.exp ((k : ℝ)*t)/T),
          geometricBoxIntegrand B j a b T t g h w₁ w₂ w₃ k θ)+
        (∫ θ in largeMajorArcRegion B j (Real.exp ((k : ℝ)*t)/T) Q,
          geometricBoxIntegrand B j a b T t g h w₁ w₂ w₃ k θ)) =
      (∑ k ∈ S, E₁ k)+(∑ k ∈ S, E₂ k) := by simp only [mul_sum,mul_add,sum_add_distrib,E₁,E₂]
  rw [heq]
  exact ((mul_le_mul_of_nonneg_left (norm_add_le _ _) hT.le).trans_eq (mul_add _ _ _)).trans
    (add_le_add hsum₁ hsum₂)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedDiscardedArcs.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology

theorem weighted_geometric_discarded_arcs_vanishing
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {a b l u t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u) (ht : 0 < t)
    (w₁ w₂ w₃ w₃' : ℝ → ℝ) {M M₃ N₃ R : ℝ}
    (hR : 0 ≤ R)
    (hM0 : 0 ≤ M) (hM₃ : 0 ≤ M₃) (hN₃ : 0 ≤ N₃)
    (hw₁ : ∀ x, |w₁ x| ≤ M) (hw₂ : ∀ x, |w₂ x| ≤ M)
    (hw₃ : ∀ x, HasDerivAt w₃ (w₃' x) x) (hw₃' : Continuous w₃')
    (hwb₃ : ∀ x, |w₃ x| ≤ M₃) (hwd₃ : ∀ x, |w₃' x| ≤ N₃)
    (hsupp : ∀ x, x ≤ l ∨ u < x → w₃ x = 0) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
      ∀ T : ℝ, 0 < T → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ R) →
      ∀ Q : ℕ, (B : ℝ)^(2/5 : ℝ) ≤ Q → ∀ j : ℕ,
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*‖(B : ℂ)*∑ k ∈ S, (r k : ℂ)*
        ((∫ θ in minorArcRegion B j (Real.exp ((k : ℝ)*t)/T),
            geometricBoxIntegrand B j a b T t g h w₁ w₂ w₃ k θ)+
          (∫ θ in largeMajorArcRegion B j (Real.exp ((k : ℝ)*t)/T) Q,
            geometricBoxIntegrand B j a b T t g h w₁ w₂ w₃ k θ))‖ ≤ ε B := by
  obtain ⟨C₁,hC₁,hminor⟩ := minorArc_box_bound_bounded_log hSD hM hMP ha hab hl hlu
    (by norm_num : (0 : ℝ) < 1/20)
  obtain ⟨C₂,D,K,hC₂,hD,hK,hmajor⟩ := largeMajorArc_box_bound hSD hSW hM hMP ha hab hl hlu
    (by norm_num : (0 : ℝ) < 1/20)
  let A := C₁*M^2*(2*M₃+N₃*(u-l))
  let C := C₂*M^2*(D*M₃*(u-l)+K*u*(2*M₃+(N₃+2*Real.pi*M₃)*(u-l)))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; have hu := hl.trans_le hlu; positivity
  let ε₁ := fun B : ℕ => ((8/(5*t)+1)*(R*A))*(B : ℝ)^((-(6/5 : ℝ))+1)
  let ε₂ := fun B : ℕ => ((8/(5*t)+1)*(R*C))*(B : ℝ)^((-(11/10 : ℝ))+1)
  refine ⟨fun B => ε₁ B+ε₂ B,?_,?_⟩
  · simpa using (geometric_box_error_vanishing (C := R*A) (r := -(6/5 : ℝ)) ht (by norm_num)).add
      (geometric_box_error_vanishing (C := R*C) (r := -(11/10 : ℝ)) ht (by norm_num))
  filter_upwards [hminor,hmajor,eventually_ge_atTop 1] with B hmin hmaj hB
  intro T hT S hbox hlog r hr Q hQ j g h hg hh
  have hN (k : ℤ) : T*(Real.exp ((k : ℝ)*t)/T) = Real.exp ((k : ℝ)*t) := by field_simp
  have hNlog (k : ℤ) (hk : k ∈ S) : Real.log (T*(Real.exp ((k : ℝ)*t)/T)) ∈
      Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B) := by rw [hN,Real.log_exp]; exact hbox k hk
  let E₁ := fun k : ℤ => (B : ℂ)*(∫ θ in minorArcRegion B j (Real.exp ((k : ℝ)*t)/T),
    geometricBoxIntegrand B j a b T t g h w₁ w₂ w₃ k θ)
  let E₂ := fun k : ℤ => (B : ℂ)*(∫ θ in largeMajorArcRegion B j (Real.exp ((k : ℝ)*t)/T) Q,
    geometricBoxIntegrand B j a b T t g h w₁ w₂ w₃ k θ)
  have he₁ : ∀ k ∈ S, T*‖E₁ k‖ ≤ A*(B : ℝ)^(-(6/5 : ℝ)) := by
    intro k hk
    have he := hmin T (Real.exp ((k : ℝ)*t)/T) hT (div_pos (Real.exp_pos _) hT)
      (hlog k hk).1 (hlog k hk).2 (hNlog k hk) j (subsetSiteTest (auxiliaryPrimes B) g)
      (subsetSiteTest (auxiliaryPrimes B) h) (fun _ _ => hg _) (fun _ _ => hh _)
      w₁ w₂ w₃ w₃' M M₃ N₃ hM0 hM₃ hN₃ hw₁ hw₂ hw₃ hw₃' hwb₃ hwd₃ hsupp
    rw [hN] at he
    norm_num only [show (-5/4+(1/20 : ℝ)) = -6/5 by norm_num] at he
    simpa only [E₁,E₂,geometricBoxIntegrand,A,C,mul_comm T] using (le_div_iff₀ hT).mp he
  have he₂ : ∀ k ∈ S, T*‖E₂ k‖ ≤ C*(B : ℝ)^(-(11/10 : ℝ)) := by
    intro k hk
    have he := hmaj T (Real.exp ((k : ℝ)*t)/T) hT (div_pos (Real.exp_pos _) hT)
      (hlog k hk) (hNlog k hk) Q hQ j (subsetSiteTest (auxiliaryPrimes B) g)
      (subsetSiteTest (auxiliaryPrimes B) h) (fun _ _ => hg _) (fun _ _ => hh _)
      w₁ w₂ w₃ w₃' M M₃ N₃ hM0 hM₃ hN₃ hw₁ hw₂ hw₃ hw₃' hwb₃ hwd₃ hsupp
    rw [hN] at he
    norm_num only [show (-23/20+(1/20 : ℝ)) = -11/10 by norm_num] at he
    simpa only [E₁,E₂,geometricBoxIntegrand,A,C,mul_comm T] using (le_div_iff₀ hT).mp he
  have hr' : ∀ k ∈ S, ‖(r k : ℂ)‖ ≤ R := by
    intro k hk
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hr k hk
  have hsum₁ := geometric_weighted_box_error_sum hB ht S hbox E₁ (fun k => (r k : ℂ))
    hT.le hA hR hr' he₁
  have hsum₂ := geometric_weighted_box_error_sum hB ht S hbox E₂ (fun k => (r k : ℂ))
    hT.le hC hR hr' he₂
  have heq : (B : ℂ)*∑ k ∈ S, (r k : ℂ)*
      ((∫ θ in minorArcRegion B j (Real.exp ((k : ℝ)*t)/T),
          geometricBoxIntegrand B j a b T t g h w₁ w₂ w₃ k θ)+
        (∫ θ in largeMajorArcRegion B j (Real.exp ((k : ℝ)*t)/T) Q,
          geometricBoxIntegrand B j a b T t g h w₁ w₂ w₃ k θ)) =
      (∑ k ∈ S, (r k : ℂ)*E₁ k)+(∑ k ∈ S, (r k : ℂ)*E₂ k) := by
    simp only [mul_sum,mul_add,sum_add_distrib,E₁,E₂]
    congr 1 <;> apply sum_congr rfl <;> intro k _ <;> ring
  rw [heq]
  exact ((mul_le_mul_of_nonneg_left (norm_add_le _ _) hT.le).trans_eq (mul_add _ _ _)).trans
    (add_le_add hsum₁ hsum₂)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/EndpointRowScale.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def endpointRowScale (T b : ℕ) : ℕ := ⌈(b : ℝ)/(2*T)⌉₊

def EndpointCoefficientWindow (B T b : ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ (B : ℝ) ≤ Real.log c ∧ Real.log c ≤ 2*B ∧
    T*c ≤ b ∧ b ≤ 2*T*c


theorem endpointRowScale_window {B T b c : ℕ} (hB : 2 ≤ B) (hT : 0 < T)
    (hc : 0 < c) (hlog : (B : ℝ) ≤ Real.log c)
    (hlo : T*c ≤ b) (hhi : b ≤ 2*T*c) :
    Real.exp ((1/2 : ℝ)*B) ≤ (endpointRowScale T b : ℝ) ∧
      c ∈ Ico (endpointRowScale T b) (4*endpointRowScale T b) ∧
      T*endpointRowScale T b ≤ b := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hlo' : (T : ℝ)*c ≤ b := by exact_mod_cast hlo
  have hhi' : (b : ℝ) ≤ 2*T*c := by exact_mod_cast hhi
  have hqc : endpointRowScale T b ≤ c := by
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2*T)).mpr (by nlinarith)
  have hbq : (b : ℝ) ≤ (endpointRowScale T b : ℝ)*(2*T) := by
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2*T)).mp (Nat.le_ceil _)
  have hcq : (c : ℝ) ≤ 2*(endpointRowScale T b : ℝ) := by nlinarith
  have hq0 : (0 : ℝ) < endpointRowScale T b := by nlinarith
  have hclt : c < 4*endpointRowScale T b := by exact_mod_cast (by nlinarith : (c : ℝ) < 4*(endpointRowScale T b : ℝ))
  have hexp : Real.exp (B : ℝ) ≤ c := (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hcr)
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have he2 : (2 : ℝ) ≤ Real.exp ((1/2 : ℝ)*B) := by
    have hh := Real.add_one_le_exp ((1/2 : ℝ)*B)
    linarith
  have he : Real.exp (B : ℝ) = Real.exp ((1/2 : ℝ)*B)^2 := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  refine ⟨?_,mem_Ico.mpr ⟨hqc,hclt⟩,(Nat.mul_le_mul_left T hqc).trans hlo⟩
  rw [he] at hexp
  nlinarith


theorem endpointCoefficientWindow_size {B T b : ℕ} (hB : 10 ≤ B)
    (hT : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    (hw : EndpointCoefficientWindow B T b) :
    (b : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) := by
  obtain ⟨c,hc,_,hcsize,_,hbc⟩ := hw
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hce : (c : ℝ) ≤ Real.exp (2*B) := by
    rw [← Real.exp_log hcr]
    exact Real.exp_le_exp.mpr hcsize
  have hB' : (10 : ℝ) ≤ B := by exact_mod_cast hB
  have he2 : (2 : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) := by
    have hh := Real.add_one_le_exp ((1/10 : ℝ)*B)
    linarith
  calc
    (b : ℝ) ≤ 2*(T : ℝ)*c := by exact_mod_cast hbc
    _ ≤ Real.exp ((1/10 : ℝ)*B)*Real.exp ((1/10 : ℝ)*B)*Real.exp (2*B) := by
      exact mul_le_mul (mul_le_mul he2 hT (Nat.cast_nonneg T) (Real.exp_pos _).le)
        hce (Nat.cast_nonneg c) (by positivity)
    _ = Real.exp ((11/5 : ℝ)*B) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B])

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/EndpointConditionalMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
noncomputable def supportedEndpointTest (B T b j a : ℕ) : ℝ :=
  if EndpointCoefficientWindow B T b then
    endpointCoefficientTest B b j (endpointRowScale T b) a else 0

theorem supportedEndpointTest_nonneg (B T b j a : ℕ) :
    0 ≤ supportedEndpointTest B T b j a := by
  unfold supportedEndpointTest
  split_ifs
  · exact endpointCoefficientTest_nonneg _ _ _ _ _
  · rfl

theorem supportedEndpointTest_ge {B T b j a c : ℕ}
    (hB : 10 ≤ B) (hT : 0 < T) (hTs : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    (hc : 0 < c) (hlog : (B : ℝ) ≤ Real.log c) (hlog' : Real.log c ≤ 2*B)
    (hlo : T*c ≤ b) (hhi : b ≤ 2*T*c) (ha : a = b+j*c)
    (hasize : a ≤ 2*T*c) :
    coefficientWeight B c ≤ supportedEndpointTest B T b j a := by
  have hw : EndpointCoefficientWindow B T b := ⟨c,hc,hlog,hlog',hlo,hhi⟩
  have hwa : EndpointCoefficientWindow B T a :=
    ⟨c,hc,hlog,hlog',by omega,hasize⟩
  rw [supportedEndpointTest,ite_eq_left hw]
  exact endpointCoefficientTest_ge (endpointRowScale_window (by omega) hT hc hlog hlo hhi).2.1
    ha (endpointCoefficientWindow_size hB hTs hwa)


theorem supportedEndpointTest_mean_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T b j : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      Disjoint b.primeFactors (Nat.primesLE (auxiliaryCutoff B)) →
      (∑ S ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
        ∑ A ∈ endpointSplits B L τ C S,
          regularCoefficientWeight B L τ C (∏ p ∈ A, p)*
            regularResidueWeight B L τ C (S \ A)*
              supportedEndpointTest B T b j (∏ p ∈ A, p)) ≤
        K/(T : ℝ)*singularFactor 24 j := by
  classical
  obtain ⟨K,hK,hbound⟩ := endpointCoefficientMass_bound hFord hM
    (show (0 : ℝ) < 1/2 by norm_num) (16/5)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hmass hB
  intro L T b j τ C hT hTs hj hbrough
  by_cases hw : EndpointCoefficientWindow B T b
  · have hwcopy := hw
    obtain ⟨c,hc,hlog,_,hlo,hhi⟩ := hwcopy
    have hscale := endpointRowScale_window (by omega) hT hc hlog hlo hhi
    have hbsize := endpointCoefficientWindow_size hB hTs hw
    simp only [supportedEndpointTest,hw,ite_true]
    calc
      _ ≤ (B : ℝ)*endpointCoefficientMass B b j (endpointRowScale T b) :=
        independent_endpoint_coefficient_average (by omega) b j _
      _ ≤ (B : ℝ)*(K/((B : ℝ)*T)*singularFactor 24 j) :=
        mul_le_mul_of_nonneg_left
          (hmass T _ j b hT hscale.1 hscale.2.2 hj hbsize hbrough) (Nat.cast_nonneg B)
      _ = _ := by
        have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
        field_simp
  · simp only [supportedEndpointTest,hw,ite_false,mul_zero,sum_const_zero]
    exact mul_nonneg (div_nonneg hK.le (Nat.cast_nonneg T))
      ((singularFactor_one_le (by norm_num) j).trans' zero_le_one)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/EndpointRowEnvelope.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def endpointSplitWeight (B L : ℕ) (τ C : ℝ) (S A : Finset ℕ) : ℝ :=
  regularCoefficientWeight B L τ C (∏ p ∈ A, p)*regularResidueWeight B L τ C (S \ A)

theorem endpointSplitWeight_nonneg (B L : ℕ) (τ C : ℝ) (S A : Finset ℕ) :
    0 ≤ endpointSplitWeight B L τ C S A :=
  mul_nonneg (regularCoefficientWeight_nonneg _ _ _ _ _) (regularResidueWeight_nonneg _ _ _ _ _)


theorem endpointSplitWeight_sum_le {B L : ℕ} {τ C : ℝ} (hB : 1 < B)
    {S : Finset ℕ} (hS : S ⊆ auxiliaryPrimes B) :
    (∑ A ∈ endpointSplits B L τ C S, endpointSplitWeight B L τ C S A) ≤ B := by
  classical
  have he (A : Finset ℕ) (hA : A ∈ endpointSplits B L τ C S) :
      endpointSplitWeight B L τ C S A = (B : ℝ)*(1/2 : ℝ)^S.card := by
    obtain ⟨hAS,hr,hrem⟩ := mem_endpointSplits.mp hA
    unfold endpointSplitWeight
    rw [regular_arithmetic_split_identity hB hS hAS]
    simp only [hr,hrem,and_self,ite_true,mul_one,subsetRetentionMass,hAS]
  have hcard : ((endpointSplits B L τ C S).card : ℝ) ≤ (2 : ℝ)^S.card := by
    exact_mod_cast (show (endpointSplits B L τ C S).card ≤ 2^S.card from by
      simpa only [card_powerset] using
        card_le_card (show endpointSplits B L τ C S ⊆ S.powerset from filter_subset _ _))
  have hp : (2 : ℝ)^S.card*(1/2 : ℝ)^S.card = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((endpointSplits B L τ C S).card : ℝ)*((B : ℝ)*(1/2 : ℝ)^S.card) := by
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
    _ ≤ (2 : ℝ)^S.card*((B : ℝ)*(1/2 : ℝ)^S.card) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by nlinarith [hp]

noncomputable def endpointRowEnvelope (B L T j : ℕ) (τ C : ℝ) (S R : Finset ℕ) : ℝ :=
  independentRootMean B L τ C/(B : ℝ)*
    ∑ A ∈ endpointSplits B L τ C S, endpointSplitWeight B L τ C S A*
      ∑ D ∈ endpointSplits B L τ C R, endpointSplitWeight B L τ C R D*
        supportedEndpointTest B T (∏ p ∈ A, p) j (∏ p ∈ D, p)

theorem endpointRowEnvelope_nonneg (B L T j : ℕ) (τ C : ℝ) (S R : Finset ℕ) :
    0 ≤ endpointRowEnvelope B L T j τ C S R := by
  apply mul_nonneg (div_nonneg (independentRootMean_nonneg _ _ _ _) (Nat.cast_nonneg B))
  apply sum_nonneg
  intro A _
  apply mul_nonneg (endpointSplitWeight_nonneg _ _ _ _ _ _) (sum_nonneg _)
  intro D _
  exact mul_nonneg (endpointSplitWeight_nonneg _ _ _ _ _ _)
    (supportedEndpointTest_nonneg _ _ _ _ _)

theorem endpointRowEnvelope_mean_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T j : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      ∀ S ⊆ auxiliaryPrimes B,
      finiteExpectation (independentPrimeSetMass B)
        (fun R => endpointRowEnvelope B L T j τ C S R.val) ≤
          K/(T : ℝ)*singularFactor 24 j := by
  classical
  obtain ⟨D,hD,hsecond⟩ := supportedEndpointTest_mean_bound hFord hM
  obtain ⟨K,hK,hroot⟩ := independentRootMean_bounded hM
  refine ⟨K*D,by positivity,?_⟩
  filter_upwards [hsecond,hroot,eventually_gt_atTop 1] with B hsecond hroot hB
  intro L T j τ C hT hTs hj S hS
  have hm := independentRootMean_nonneg B L τ C
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hD0 : 0 ≤ D/(T : ℝ)*singularFactor 24 j :=
    mul_nonneg (div_nonneg hD.le (Nat.cast_nonneg T))
      (zero_le_one.trans (singularFactor_one_le (by norm_num) j))
  have hfixed (A : Finset ℕ) (hA : A ∈ endpointSplits B L τ C S) :
      (∑ R ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
        ∑ E ∈ endpointSplits B L τ C R, endpointSplitWeight B L τ C R E*
          supportedEndpointTest B T (∏ p ∈ A, p) j (∏ p ∈ E, p)) ≤
      D/(T : ℝ)*singularFactor 24 j := by
    have hAsub := (mem_endpointSplits.mp hA).1.trans hS
    have hr : Disjoint (∏ p ∈ A, p).primeFactors (Nat.primesLE (auxiliaryCutoff B)) := by
      rw [Nat.primeFactors_prod (fun p hp => auxiliaryPrimes_prime B p (hAsub hp))]
      exact auxiliarySubset_disjoint_small hAsub
    exact hsecond L T _ j τ C hT hTs hj hr
  have he : finiteExpectation (independentPrimeSetMass B)
      (fun R => endpointRowEnvelope B L T j τ C S R.val) =
      independentRootMean B L τ C/(B : ℝ)*
      ∑ A ∈ endpointSplits B L τ C S, endpointSplitWeight B L τ C S A*
        ∑ R ∈ (auxiliaryPrimes B).powerset,
          bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
          ∑ E ∈ endpointSplits B L τ C R, endpointSplitWeight B L τ C R E*
            supportedEndpointTest B T (∏ p ∈ A, p) j (∏ p ∈ E, p) := by
    unfold finiteExpectation independentPrimeSetMass
    change (∑ R : (auxiliaryPrimes B).powerset,
      (fun R : Finset ℕ => bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
        endpointRowEnvelope B L T j τ C S R) R.val) = _
    calc
      _ = ∑ R ∈ (auxiliaryPrimes B).powerset,
          bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
            endpointRowEnvelope B L T j τ C S R := sum_coe_sort _ _
      _ = _ := by
        unfold endpointRowEnvelope
        simp_rw [mul_left_comm (bernoulliSubsetMass _ _ _) (independentRootMean _ _ _ _/(B : ℝ)),← mul_sum]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro A _
        apply sum_congr rfl
        intro R _
        apply sum_congr rfl
        intro E _
        ring
  rw [he]
  calc
    _ ≤ independentRootMean B L τ C/(B : ℝ)*
        ∑ A ∈ endpointSplits B L τ C S, endpointSplitWeight B L τ C S A*
          (D/(T : ℝ)*singularFactor 24 j) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hm hBpos.le)
      exact sum_le_sum (fun A hA => mul_le_mul_of_nonneg_left (hfixed A hA)
        (endpointSplitWeight_nonneg _ _ _ _ _ _))
    _ = independentRootMean B L τ C/(B : ℝ)*
        ((∑ A ∈ endpointSplits B L τ C S, endpointSplitWeight B L τ C S A)*
          (D/(T : ℝ)*singularFactor 24 j)) := by rw [sum_mul]
    _ ≤ independentRootMean B L τ C/(B : ℝ)*
        ((B : ℝ)*(D/(T : ℝ)*singularFactor 24 j)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (endpointSplitWeight_sum_le hB hS) hD0) (div_nonneg hm hBpos.le)
    _ = independentRootMean B L τ C*(D/(T : ℝ)*singularFactor 24 j) := by field_simp
    _ ≤ K*(D/(T : ℝ)*singularFactor 24 j) := mul_le_mul_of_nonneg_right (hroot L τ C) hD0
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateRowMajorant.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem candidateMeanWeight_le_endpointTest {M B L T H : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
    (hB : 10 ≤ B) (hT : 0 < T) (hTs : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    {e : BlockCandidateIndex M} (he : BlockCandidateAdmissible B L T H τ C e)
    (hχ : χ e ≤ 1) :
    candidateMeanWeight B L τ C S χ e ≤
      independentRootMean B L τ C/(B : ℝ)*
        (endpointSplitWeight B L τ C (S e.1.1) e.2.1*
          (endpointSplitWeight B L τ C (S e.1.2) e.2.2*
            supportedEndpointTest B T (candidateLow e) (candidateLag e) (candidateHigh e))) := by
  obtain ⟨_,_,_,hc,hrel,_,_,_,_,_,hclo,hchi,hblo,hbhi,_,hahi⟩ := he
  have ht := (regularCoefficientWeight_le B L τ C (candidateQuotient e)).trans
    (supportedEndpointTest_ge hB hT hTs hc hclo hchi hblo hbhi hrel hahi)
  let d := independentRootMean B L τ C/(B : ℝ)*
    (endpointSplitWeight B L τ C (S e.1.1) e.2.1*
      endpointSplitWeight B L τ C (S e.1.2) e.2.2)
  have hd : 0 ≤ d := mul_nonneg
    (div_nonneg (independentRootMean_nonneg _ _ _ _) (Nat.cast_nonneg B))
    (mul_nonneg (endpointSplitWeight_nonneg _ _ _ _ _ _) (endpointSplitWeight_nonneg _ _ _ _ _ _))
  have hreg := regularCoefficientWeight_nonneg B L τ C (candidateQuotient e)
  calc
    _ = (d*regularCoefficientWeight B L τ C (candidateQuotient e))*χ e := by
      rw [candidateMeanWeight_eq]
      dsimp [d,endpointSplitWeight,candidateLow,candidateHigh]
      ring
    _ ≤ d*regularCoefficientWeight B L τ C (candidateQuotient e) :=
      mul_le_of_le_one_right (mul_nonneg hd hreg) hχ
    _ ≤ d*supportedEndpointTest B T (candidateLow e) (candidateLag e) (candidateHigh e) :=
      mul_le_mul_of_nonneg_left ht hd
    _ = _ := by dsimp [d]; ring


theorem latentCandidateKernel_le_rowEnvelope {M B L T H : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
    (hB : 10 ≤ B) (hT : 0 < T) (hTs : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    (hχ : ∀ e, χ e ≤ 1) (i k : Fin M) (hik : i < k) :
    latentCandidateKernel B L T H M τ C S χ i k ≤
      endpointRowEnvelope B L T (k.val-i.val) τ C (S i) (S k) := by
  classical
  rw [latentCandidateKernel_pair B L T H τ C S χ i k hik]
  unfold endpointRowEnvelope
  simp_rw [mul_sum]
  apply sum_le_sum
  intro A _
  apply sum_le_sum
  intro D _
  split_ifs with he
  · exact candidateMeanWeight_le_endpointTest S χ hB hT hTs he (hχ _)
  · exact mul_nonneg
      (div_nonneg (independentRootMean_nonneg _ _ _ _) (Nat.cast_nonneg B))
      (mul_nonneg (endpointSplitWeight_nonneg _ _ _ _ _ _)
        (mul_nonneg (endpointSplitWeight_nonneg _ _ _ _ _ _)
          (supportedEndpointTest_nonneg _ _ _ _ _)))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateConditionalMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology


theorem latentCandidateKernel_forward_conditional_mean
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H M : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ),
      (∀ e, χ e ≤ 1) → ∀ i k : Fin M, i < k → S i ⊆ auxiliaryPrimes B →
      finiteExpectation (independentPrimeSetMass B)
        (fun R => latentCandidateKernel B L T H M τ C (Function.update S k R.val) χ i k) ≤
          K/(T : ℝ)*singularFactor 24 (k.val-i.val) := by
  classical
  obtain ⟨K,hK,hbound⟩ := endpointRowEnvelope_mean_bound hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hbound hB
  intro L T H M τ C hT hTs S χ hχ i k hik hSi
  have hik' : i ≠ k := ne_of_lt hik
  have hi : i.val < k.val := hik
  calc
    _ ≤ finiteExpectation (independentPrimeSetMass B)
        (fun R => endpointRowEnvelope B L T (k.val-i.val) τ C (S i) R.val) := by
      apply finiteExpectation_mono _ (independentPrimeSetMass_nonneg B)
      intro R
      simpa only [Function.update_of_ne hik',Function.update_self] using
        latentCandidateKernel_le_rowEnvelope (L := L) (H := H) (τ := τ) (C := C) (Function.update S k R.val) χ hB hT hTs hχ i k hik
    _ ≤ _ := hbound L T _ τ C hT hTs (by omega) (S i) hSi

theorem latentCandidateKernel_forward_mean
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H M : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, χ e ≤ 1) → ∀ i k : Fin M, i < k →
      finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun S => latentCandidateKernel B L T H M τ C (fun i => (S i).val) χ i k) ≤
          K/(T : ℝ)*singularFactor 24 (k.val-i.val) := by
  classical
  obtain ⟨K,hK,hbound⟩ := endpointRowEnvelope_mean_bound hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hbound hB
  intro L T H M τ C hT hTs χ hχ i k hik
  have hj : k.val-i.val ≠ 0 := by have hi : i.val < k.val := hik; omega
  calc
    _ ≤ finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun S => endpointRowEnvelope B L T (k.val-i.val) τ C (S i).val (S k).val) := by
      apply finiteExpectation_mono _
        (siteProductMass_nonneg _ (fun _ => independentPrimeSetMass_nonneg B))
      intro S
      exact latentCandidateKernel_le_rowEnvelope (fun i => (S i).val) χ hB hT hTs hχ i k hik
    _ = finiteExpectation (independentPrimeSetMass B) (fun S =>
        finiteExpectation (independentPrimeSetMass B)
          (fun R => endpointRowEnvelope B L T (k.val-i.val) τ C S.val R.val)) :=
      siteProduct_expectation_two (fun _ : Fin M => independentPrimeSetMass B)
        (fun _ => independentPrimeSetMass_sum B) (ne_of_lt hik)
        (fun S R : (auxiliaryPrimes B).powerset =>
          endpointRowEnvelope B L T (k.val-i.val) τ C S.val R.val)
    _ ≤ finiteExpectation (independentPrimeSetMass B)
        (fun _ => K/(T : ℝ)*singularFactor 24 (k.val-i.val)) := by
      apply finiteExpectation_mono _ (independentPrimeSetMass_nonneg B)
      intro S
      exact hbound L T _ τ C hT hTs hj S.val (mem_powerset.mp S.property)
    _ = _ := finiteExpectation_const _ (independentPrimeSetMass_sum B) _

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateForwardMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology

theorem candidateMatrix_forward_total {ι : Type*} [Fintype ι] {M : ℕ}
    (row col : ι → Fin M) (v : ι → ℝ) (hord : ∀ e, row e < col e) :
    (∑ i : Fin M, ∑ k : Fin M, if i < k then candidateMatrix row col v i k else 0) = ∑ e, v e := by
  classical
  have hpoint (i k : Fin M) (e : ι) :
      (if i < k then
        (if i = row e then if k = col e then v e else 0 else 0)+
        (if i = col e then if k = row e then v e else 0 else 0)
        else 0) = (if i = row e then if k = col e then v e else 0 else 0) := by
    by_cases hik : i < k
    · rw [ite_eq_left hik]
      have hz : (if i = col e then if k = row e then v e else 0 else 0) = 0 := by
        split_ifs with hi hk
        · have ho : k < i := by simpa only [hi,hk] using hord e
          exact False.elim ((not_lt_of_ge hik.le) ho)
        · rfl
        · rfl
      rw [hz,add_zero]
    · rw [ite_eq_right hik]
      symm
      split_ifs with hi hk
      · have ho : i < k := by simpa only [hi,hk] using hord e
        exact False.elim (hik ho)
      · rfl
      · rfl

  have hexpand (i k : Fin M) :
      (if i < k then candidateMatrix row col v i k else 0) =
        ∑ e, if i < k then
          (if i = row e then if k = col e then v e else 0 else 0)+
          (if i = col e then if k = row e then v e else 0 else 0) else 0 := by
    by_cases h : i < k
    · simp only [h,ite_true,candidateMatrix]
    · simp only [h,ite_false,sum_const_zero]
  simp_rw [hexpand,hpoint]
  calc
    _ = ∑ e : ι, ∑ i : Fin M, ∑ k : Fin M,
        (if i = row e then if k = col e then v e else 0 else 0) := by
      conv_lhs => arg 2; ext i; rw [sum_comm]
      rw [sum_comm]
    _ = _ := by simp

theorem latentCandidateKernel_forward_zero {B L T H M : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ) (i k : Fin M)
    (hik : i < k) (hlag : T ≤ k.val-i.val) :
    latentCandidateKernel B L T H M τ C S χ i k = 0 := by
  classical
  rw [latentCandidateKernel_pair B L T H τ C S χ i k hik]
  apply sum_eq_zero
  intro A _
  apply sum_eq_zero
  intro D _
  have hn : ¬ BlockCandidateAdmissible B L T H τ C ((i,k),(A,D)) := by
    intro he
    have ht := he.2.2.1
    change k.val-i.val < T at ht
    omega
  exact ite_eq_right hn

theorem latentCandidateKernel_forward_total_mean
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H M : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, χ e ≤ 1) →
      finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun S => ∑ i : Fin M, ∑ k : Fin M,
          if i < k then latentCandidateKernel B L T H M τ C (fun i => (S i).val) χ i k else 0) ≤
        K*M := by
  classical
  obtain ⟨K,hK,hbound⟩ := latentCandidateKernel_forward_mean hFord hM
  refine ⟨K*Real.exp 24,by positivity,?_⟩
  filter_upwards [hbound] with B hbound
  intro L T H M τ C hT hTs χ hχ
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  simp_rw [finiteExpectation_sum]
  calc
    _ ≤ ∑ i : Fin M, ∑ k : Fin M,
        if i < k ∧ k.val-i.val < T then K/(T : ℝ)*singularFactor 24 (k.val-i.val) else 0 := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro k _
      by_cases hik : i < k
      · simp only [hik,ite_true,true_and]
        by_cases ht : k.val-i.val < T
        · simp only [ht,ite_true]
          exact hbound L T H M τ C hT hTs χ hχ i k hik
        · simp only [ht,ite_false]
          have hz (S : Fin M → (auxiliaryPrimes B).powerset) :=
            latentCandidateKernel_forward_zero (B := B) (L := L) (T := T) (H := H) (τ := τ) (C := C)
              (fun i => (S i).val) χ i k hik (by omega)
          simp only [hz,finiteExpectation,mul_zero,sum_const_zero,le_refl]
      · simp only [hik,ite_false,false_and,finiteExpectation,mul_zero,sum_const_zero,le_refl]
    _ = ∑ i : Fin M, K/(T : ℝ)*
        ∑ k : Fin M, if i < k ∧ k.val-i.val < T then singularFactor 24 (k.val-i.val) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      split_ifs <;> simp only [mul_zero]
    _ ≤ ∑ _i : Fin M, K/(T : ℝ)*(Real.exp 24*T) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (forward_lag_singular_sum i T)
        (div_nonneg hK.le hTr.le))
    _ = _ := by simp; field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AveragedRootFluctuation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology


theorem candidateMean_total_mean
    (hFord : FordUpperSieveInput) (hM : PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H M : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, χ e ≤ 1) →
      finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun S => ∑ e : blockCandidates B L T H M τ C (fun i => (S i).val),
          candidateMeanWeight B L τ C (fun i => (S i).val) χ e.val) ≤ K*M := by
  obtain ⟨K,hK,hbound⟩ := latentCandidateKernel_forward_total_mean hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hbound
  intro L T H M τ C hT hTs χ hχ
  have he (S : Fin M → (auxiliaryPrimes B).powerset) :
      (∑ i : Fin M, ∑ k : Fin M,
        if i < k then latentCandidateKernel B L T H M τ C (fun i => (S i).val) χ i k else 0) =
      ∑ e : blockCandidates B L T H M τ C (fun i => (S i).val),
        candidateMeanWeight B L τ C (fun i => (S i).val) χ e.val := by
    exact candidateMatrix_forward_total
      (fun e : blockCandidates B L T H M τ C (fun i => (S i).val) => e.val.1.1)
      (fun e => e.val.1.2)
      (fun e => candidateMeanWeight B L τ C (fun i => (S i).val) χ e.val)
      (fun e => (mem_blockCandidates.mp e.property).2.1)
  simpa only [he] using hbound L T H M τ C hT hTs χ hχ

noncomputable def averagedIndependentRootError (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) : ℝ :=
  finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B)) (fun S =>
    finiteExpectation (siteProductMass
      (fun _ : blockCandidates B L T H M τ C (fun i => (S i).val) => independentPrimeSetMass B))
      (fun R => kernelCutNorm (fun i k =>
        independentCandidateKernel B L T H M τ C (fun i => (S i).val) χ R i k-
          latentCandidateKernel B L T H M τ C (fun i => (S i).val) χ i k)))


theorem averagedIndependentRootError_bound
    (hFord : FordUpperSieveInput) (hM : PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → 0 < M →
      ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      averagedIndependentRootError B L T H M τ C χ ≤
        K*(B : ℝ)^(-(7/200 : ℝ)) := by
  obtain ⟨K,hK,hmean⟩ := candidateMean_total_mean hFord hM
  refine ⟨3*Real.log 2+4*K,by positivity,?_⟩
  filter_upwards [hmean,actual_candidate_root_fluctuation hL hτ hτsmall] with B hmean hfluc
  intro C T H M hT hTs hM0 χ hχ
  let w := siteProductMass (fun _ : Fin M => independentPrimeSetMass B)
  let f := fun S : Fin M → (auxiliaryPrimes B).powerset =>
    ∑ e : blockCandidates B L T H M τ C (fun i => (S i).val),
      candidateMeanWeight B L τ C (fun i => (S i).val) χ e.val
  let δ : ℝ := (B : ℝ)^(-(7/200 : ℝ))
  have hw : ∀ S, 0 ≤ w S := siteProductMass_nonneg _ (fun _ => independentPrimeSetMass_nonneg B)
  have hwone : (∑ S, w S) = 1 := siteProductMass_sum _ (fun _ => independentPrimeSetMass_sum B)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hm : finiteExpectation w f/(M : ℝ) ≤ K := by
    exact (div_le_iff₀ hMr).mpr (hmean L T H M τ C hT hTs χ (fun e => (hχ e).2))
  calc
    _ ≤ finiteExpectation w (fun S => δ*(3*Real.log 2+4*f S/(M : ℝ))) :=
      finiteExpectation_mono w hw (fun S => hfluc C T H M hM0 (fun i => (S i).val) χ hχ)
    _ = δ*(3*Real.log 2+4*finiteExpectation w f/(M : ℝ)) := by
      simp only [div_eq_mul_inv,finiteExpectation_const_mul,finiteExpectation_add,
        finiteExpectation_mul_const,finiteExpectation_const w hwone]
    _ ≤ δ*(3*Real.log 2+4*K) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg B) _)
      rw [mul_div_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 4 by norm_num))
    _ = _ := mul_comm _ _

end JointDickman

end OAI

end
