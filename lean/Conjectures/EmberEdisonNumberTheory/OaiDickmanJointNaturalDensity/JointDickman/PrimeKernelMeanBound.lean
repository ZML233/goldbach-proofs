import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AveragedRootFluctuation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.KernelDifferenceMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphTripleSupport

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/OccupiedPrimeMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs

theorem finiteExpectation_finset_sum {Ω ι : Type*} [Fintype Ω]
    (w : Ω → ℝ) (I : Finset ι) (f : ι → Ω → ℝ) :
    finiteExpectation w (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, finiteExpectation w (f i) := by
  unfold finiteExpectation
  simp only [mul_sum]
  exact sum_comm

open Classical in
noncomputable def occupiedPrimeReciprocalMass {M : ℕ} (B : ℕ) (S : Fin M → Finset ℕ) : ℝ :=
  ∑ p ∈ auxiliaryPrimes B, if ∃ i, p ∈ S i then 1/(p : ℝ) else 0

open Classical in
theorem independent_site_prime_hit {B M : ℕ} {p : ℕ} (hp : p ∈ auxiliaryPrimes B) (i : Fin M) :
    finiteProbability (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
      (fun S => p ∈ (S i).val) = 1/(p : ℝ) := by
  rw [finiteProbability_eq_indicator_mean]
  have hc := siteProduct_expectation_coordinate (fun _ : Fin M => independentPrimeSetMass B)
    (fun _ => independentPrimeSetMass_sum B) i
    (fun R => if p ∈ R.val then (1 : ℝ) else 0)
  have hm := bernoulliSubsetMass_hit (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) hp
  rw [finiteProbability_eq_indicator_mean] at hm
  trans finiteExpectation (independentPrimeSetMass B) (fun R => if p ∈ R.val then (1 : ℝ) else 0)
  · convert hc using 1
    apply congrArg (finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B)))
    funext S
    by_cases hs : p ∈ (S i).val <;> simp [hs]
  · convert hm using 1
    apply congrArg (finiteExpectation (independentPrimeSetMass B))
    funext R
    by_cases hs : p ∈ R.val <;> simp [hs]

open Classical in
theorem independent_occupied_prime_probability {B M : ℕ} {p : ℕ}
    (hp : p ∈ auxiliaryPrimes B) :
    finiteProbability (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
      (fun S => ∃ i, p ∈ (S i).val) ≤ (M : ℝ)/(p : ℝ) := by
  calc
    _ ≤ ∑ i : Fin M, finiteProbability
        (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun S => p ∈ (S i).val) := finiteProbability_union_le _
      (siteProductMass_nonneg _ (fun _ => independentPrimeSetMass_nonneg B)) _
    _ = _ := by simp_rw [independent_site_prime_hit hp]; simp [div_eq_mul_inv]

open Classical in

theorem independent_occupied_prime_mass (B M : ℕ) :
    finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
      (fun S => occupiedPrimeReciprocalMass B (fun i => (S i).val)) ≤
      (M : ℝ)*(∑ p ∈ auxiliaryPrimes B, 1/(p : ℝ)^2) := by
  let w := siteProductMass (fun _ : Fin M => independentPrimeSetMass B)
  have he (p : ℕ) : finiteExpectation w
      (fun S => if ∃ i, p ∈ (S i).val then 1/(p : ℝ) else 0) =
      (1/(p : ℝ))*finiteProbability w (fun S => ∃ i, p ∈ (S i).val) := by
    unfold finiteExpectation finiteProbability
    dsimp only
    rw [mul_sum]
    apply sum_congr rfl
    intro S _
    by_cases hs : ∃ i, p ∈ (S i).val <;> simp [hs,mul_comm]
  unfold occupiedPrimeReciprocalMass
  rw [finiteExpectation_finset_sum]
  calc
    _ = ∑ p ∈ auxiliaryPrimes B,
        (1/(p : ℝ))*finiteProbability w (fun S => ∃ i, p ∈ (S i).val) := sum_congr rfl (fun p _ => he p)
    _ ≤ ∑ p ∈ auxiliaryPrimes B, (1/(p : ℝ))*((M : ℝ)/(p : ℝ)) := by
      apply sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (independent_occupied_prime_probability hp) (by positivity)
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro p _; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/ConditionedPrimeResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def emptyBlockPrimeHit (M : ℕ) : (univ : Finset (Fin M)).powerset :=
  ⟨∅,by simp⟩

theorem blockPrimeHit_empty_iff (M p : ℕ) (r : ZMod p) :
    blockPrimeHit M p r = emptyBlockPrimeHit M ↔
      r ∉ univ.image (blockSiteRoot M p) := by
  constructor
  · intro h hr
    obtain ⟨i,_,hi⟩ := mem_image.mp hr
    have hm : i ∈ (blockPrimeHit M p r).val := by
      change i ∈ rootHitSet univ (blockSiteRoot M p) r
      simp [rootHitSet,hi]
    rw [h] at hm
    simp only [emptyBlockPrimeHit,Finset.notMem_empty] at hm
  · intro hr
    apply Subtype.ext
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hi' : blockSiteRoot M p i = r := (mem_filter.mp hi).2
    exact hr (mem_image.mpr ⟨i,mem_univ _,hi'⟩)

theorem blockPrimeFiber_empty (M p : ℕ) [NeZero p] :
    uniformFiber (blockPrimeHit M p) (emptyBlockPrimeHit M) =
      univ \ univ.image (blockSiteRoot M p) := by
  ext r
  simp only [uniformFiber,mem_filter,mem_univ,true_and,mem_sdiff,
    blockPrimeHit_empty_iff]

theorem emptyBlockPrimeFiber_pos {M p : ℕ} [NeZero p] (hp : M < p) :
    0 < (uniformFiber (blockPrimeHit M p) (emptyBlockPrimeHit M)).card := by
  rw [blockPrimeFiber_empty,card_sdiff_of_subset (subset_univ _),card_univ,
    ZMod.card,blockForbidden_card hp]
  omega

theorem blockPrimeImageMass (M p : ℕ) [NeZero p] (hp : M < p)
    (H : (univ : Finset (Fin M)).powerset) :
    uniformImageMass (blockPrimeHit M p) H =
      categoricalSubsetMass univ (fun _ : Fin M => 1/(p : ℝ)) H.val := by
  rw [uniformImageMass_eq_push]
  simpa only [ZMod.card] using congrFun (blockPrimeHit_pushMass M p hp) H

noncomputable def maskedCandidatePrimeHit {M : ℕ}
    (I : Finset (BlockCandidateIndex M)) (p : ℕ) [Fact p.Prime]
    (H : (univ : Finset (Fin M)).powerset) (r : ZMod p) : I.powerset :=
  if H = emptyBlockPrimeHit M then rootHitType I (candidateModRoot p) r else
    ⟨∅,by simp⟩


theorem emptySite_candidate_push {M p : ℕ} [Fact p.Prime]
    (I : Finset (BlockCandidateIndex M)) (hp : M < p) (R : I.powerset) :
    finitePushMass (totalUniformConditionalMass (blockPrimeHit M p) (emptyBlockPrimeHit M))
      (rootHitType I (candidateModRoot p)) R = outsideCandidatePrimeMass I p R := by
  have hpos := emptyBlockPrimeFiber_pos hp
  have hn : (uniformFiber (blockPrimeHit M p) (emptyBlockPrimeHit M)).card ≠ 0 := hpos.ne'
  have hn' : (univ \ univ.image (blockSiteRoot M p)).card ≠ 0 := by
    rwa [blockPrimeFiber_empty] at hn
  have he (r : ZMod p) :
      totalUniformConditionalMass (blockPrimeHit M p) (emptyBlockPrimeHit M) r =
      if r ∈ univ \ univ.image (blockSiteRoot M p) then
        1/((univ \ univ.image (blockSiteRoot M p)).card : ℝ) else 0 := by
    simp only [totalUniformConditionalMass,blockPrimeFiber_empty,hn',ite_false,uniformConditionalMass,
      blockPrimeHit_empty_iff,blockPrimeFiber_empty,mem_sdiff,mem_univ,true_and]
  unfold outsideCandidatePrimeMass restrictedRootMass finitePushMass
  simp only [he]
  rw [sum_coe_sort (univ \ univ.image (blockSiteRoot M p))
    (fun r => if rootHitType I (candidateModRoot p) r = R then
      1/((univ \ univ.image (blockSiteRoot M p)).card : ℝ) else 0)]
  have hU : univ.filter (fun r : ZMod p => r ∈ univ \ univ.image (blockSiteRoot M p)) =
      univ \ univ.image (blockSiteRoot M p) := by ext r; simp
  have hs := sum_filter (s := univ)
    (p := fun r : ZMod p => r ∈ univ \ univ.image (blockSiteRoot M p))
    (f := fun r => if rootHitType I (candidateModRoot p) r = R then
      1/((univ \ univ.image (blockSiteRoot M p)).card : ℝ) else 0)
  rw [hU] at hs
  rw [hs]
  apply sum_congr rfl
  intro r _
  by_cases hr : r ∈ univ.image (blockSiteRoot M p) <;>
    by_cases hh : rootHitType I (candidateModRoot p) r = R <;> simp [hr,hh]


theorem maskedCandidatePrimeHit_push {M p : ℕ} [Fact p.Prime]
    (I : Finset (BlockCandidateIndex M)) (hp : M < p)
    (H : (univ : Finset (Fin M)).powerset) (R : I.powerset) :
    finitePushMass (totalUniformConditionalMass (blockPrimeHit M p) H)
      (maskedCandidatePrimeHit I p H) R =
    if H = emptyBlockPrimeHit M then outsideCandidatePrimeMass I p R else
      (if R.val = ∅ then 1 else 0) := by
  by_cases hH : H = emptyBlockPrimeHit M
  · subst H
    have hf : maskedCandidatePrimeHit I p (emptyBlockPrimeHit M) =
        rootHitType I (candidateModRoot p) := by funext r; simp [maskedCandidatePrimeHit]
    rw [hf,ite_eq_left rfl]
    exact emptySite_candidate_push I hp R
  · simp only [maskedCandidatePrimeHit,hH,ite_false,finitePushMass]
    have he : (⟨∅,by simp⟩ : I.powerset) = R ↔ R.val = ∅ := by
      constructor
      · intro h; exact (congrArg Subtype.val h).symm
      · intro h; exact Subtype.ext h.symm
    simp only [he]
    by_cases hR : R.val = ∅
    · simp only [hR,ite_true]
      exact totalUniformConditionalMass_sum _ _
    · simp [hR]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeKernelMeanBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem fullPrimeMass_total (P : Finset ℕ) : (∑ x, fullPrimeMass P x) = 1 :=
  bernoulliSiteMass_sum _

theorem primeKernel_mean_abs_le (B : ℕ)
    (K : (auxiliaryPrimes B → Bool) → (auxiliaryPrimes B → Bool) → ℝ)
    {C : ℝ} (hK : ∀ x y, |K x y| ≤ C) :
    |∑ x, ∑ y, fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*K x y| ≤ C := by
  let μ := fullPrimeMass (auxiliaryPrimes B)
  have hμ : ∀ x, 0 ≤ μ x := fullPrimeMass_nonneg _ (auxiliaryPrimes_prime B)
  calc
    _ ≤ ∑ x, ∑ y, μ x*μ y*|K x y| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro x _
      exact (abs_sum_le_sum_abs _ _).trans_eq (by
        apply sum_congr rfl
        intro y _
        rw [abs_mul,abs_of_nonneg (mul_nonneg (hμ x) (hμ y))])
    _ ≤ ∑ x, ∑ y, μ x*μ y*C := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (hK x y) (mul_nonneg (hμ x) (hμ y))
    _ = C := by
      simp only [mul_assoc,← mul_sum,← sum_mul,μ,fullPrimeMass_total,one_mul]

end JointDickman

end OAI

end
