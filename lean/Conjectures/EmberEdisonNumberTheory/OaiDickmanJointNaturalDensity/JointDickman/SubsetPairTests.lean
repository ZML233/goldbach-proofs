import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LatentRowSquareMass
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FiniteArithmeticKernel
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingKernelBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeLSeriesBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticLongFluctuation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PerronTailDecay
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwistedBinDistance
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedCandidateComparison.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem weightedCandidateRetained_bounds (B L j : ℕ) (τ C : ℝ) (T V : ℕ)
    (q : ℕ → ℕ → ℝ) (hq : ∀ a b, 0 ≤ q a b ∧ q a b ≤ 1) (A D : Finset ℕ) :
    0 ≤ weightedCandidateRetained B L j τ C T V q A D ∧
      weightedCandidateRetained B L j τ C T V q A D ≤ candidateRetainedWeight B L j τ C T V A D := by
  have hf := (candidateRetainedWeight_bounds B L j τ C T V A D).1
  exact ⟨mul_nonneg hf (hq _ _).1,
    (mul_le_mul_of_nonneg_left (hq _ _).2 hf).trans_eq (mul_one _)⟩

open Classical in
theorem weighted_candidate_remainder_removal
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, ∀ τ : ℝ, 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ C : ℝ, 0 ≤ C → ∀ j T U V : ℕ,
          0 < T → Real.log T ≤ (B : ℝ)/10 → (∏ p ∈ auxiliaryPrimes B,p) ≤ U →
          ∀ q : ℕ → ℕ → ℝ, (∀ a b, 0 ≤ q a b ∧ q a b ≤ 1) →
          ∀ g h : Finset ℕ → ℝ, (∀ S, |g S| ≤ 1) → (∀ R, |h R| ≤ 1) →
          |subsetKernelBilinear B g h (retainedSubsetKernel (auxiliaryPrimes B)
              (weightedCandidateRetained B L j τ C T V q))-
            subsetKernelBilinear B g h (regularRemainderKernel B L τ C
              (weightedCandidateRetained B L j τ C T V q))| ≤
          K*(ε B+Real.exp (-(1/10 : ℝ)*C))*
            amplificationArithmeticSum B j T U V (fun _ => 1) (fun _ => 1) := by
  obtain ⟨K,hK,hloss⟩ := remainderKernel_regularity_estimate hM
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hloss⟩ := hloss L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hloss,eventually_ge_atTop 30] with B hb hB
  intro C hC j T U V hT hlog hU q hq g h hg hh
  have hbnd := weightedCandidateRetained_bounds B L j τ C T V q hq
  have he := hb C hC (weightedCandidateRetained B L j τ C T V q)
    (fun A _ D _ => (hbnd A D).1)
    (fun A _ D _ hne => candidateRetainedWeight_support hB hT hlog
      (left_ne_zero_of_mul hne)) g h hg hh
  have hmass : (∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) A*
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) D*
      weightedCandidateRetained B L j τ C T V q A D) ≤
      amplificationArithmeticSum B j T U V (fun _ => 1) (fun _ => 1) := by
    apply le_trans _ (candidateRetainedWeight_positive_mass_le B L j T U V τ C hU)
    apply sum_le_sum
    intro A hA
    apply sum_le_sum
    intro D hD
    have hp : ∀ p ∈ auxiliaryPrimes B, 0 ≤ (1/2 : ℝ)/p ∧ (1/2 : ℝ)/p ≤ 1 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).two_le
      exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
    exact mul_le_mul_of_nonneg_left (hbnd A D).2
      (mul_nonneg (bernoulliSubsetMass_nonneg (mem_powerset.mp hA) hp)
        (bernoulliSubsetMass_nonneg (mem_powerset.mp hD) hp))
  exact he.trans (mul_le_mul_of_nonneg_left hmass
    (mul_nonneg hK.le (add_nonneg (hε0 B) (Real.exp_pos _).le)))

open Classical in
theorem weighted_candidate_coefficient_removal
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, ∀ τ : ℝ, 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ T : ℕ, 0 < T → Real.log T ≤ (B : ℝ)/10 →
          ∀ (C : ℝ) (j U V : ℕ), 0 ≤ C → 0 < j → (∏ p ∈ auxiliaryPrimes B,p) ≤ U →
          (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
            ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U) →
          (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
            ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊ ≤ V) →
          ∀ q : ℕ → ℕ → ℝ, (∀ a b, |q a b| ≤ 1) →
          ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
          (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
          |subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g) (subsetSiteTest (auxiliaryPrimes B) h)
              (retainedSubsetKernel (auxiliaryPrimes B) (weightedCandidateRetained B L j τ C T V q))-
            weightedAmplificationArithmeticSum B j T U V q h g| ≤
            ((B : ℝ)*coefficientScale B)/(4*(auxiliaryCutoff B : ℝ))+
              K/T*singularFactor 24 j*(ε B+Real.exp (-(1/10 : ℝ)*C)) := by
  obtain ⟨K,hK,hloss⟩ := amplification_signed_regularity_loss hFord hM
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hloss⟩ := hloss L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hloss,eventually_gt_atTop 0] with B hb hB
  intro T hT hlog C j U V hC hj hU hdyU hdyV q hq g h hg hh
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hc := (weighted_amplification_regularization_error B L j τ C T U V q hq h g).trans
    (hb T hT1 hlog C j U V hC (Nat.ne_of_gt hj) hdyU hdyV h g hh hg)
  rw [abs_sub_comm] at hc
  exact (abs_sub_le _ (weightedRegularizedArithmeticSum B L j τ C T U V q h g) _).trans
    (add_le_add (weightedCandidateMean_coprime_error hB hj L T U V τ C hU q hq g h hg hh) hc)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedCandidateMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
theorem weightedCandidateMean_eq_remainderMean {B L T H M V : ℕ} {τ C : ℝ}
    (hB : 1 < B) (hT : 0 < T) (hV : ⌊Real.exp (2*(B : ℝ))⌋₊ ≤ V)
    (i t : Fin M) (hit : i < t) (hH : H < t.val-i.val) (hjT : t.val-i.val < T)
    (q : ℕ → ℕ → ℝ) (g h : Finset ℕ → ℝ) :
    subsetKernelBilinear B g h
      (candidateSiteKernel B L T H M τ C
        (fun e => candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e*
          q (candidateHigh e) (candidateLow e)) i t) =
    independentRootMean B L τ C*subsetKernelBilinear B g h
      (regularRemainderKernel B L τ C (weightedCandidateRetained B L (t.val-i.val) τ C T V q)) := by
  unfold subsetKernelBilinear
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro R hR
  rw [candidateSiteKernel_product_weight hB hT hV i t hit hH hjT q
    (mem_powerset.mp hS) (mem_powerset.mp hR)]
  ring

open Classical in
theorem weighted_candidate_arithmetic_comparison
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ Kr Kc : ℝ, 0 < Kr ∧ 0 < Kc ∧ ∀ L : ℕ, ∀ τ : ℝ, 0 < L → 0 < τ →
      ∃ er ec : ℕ → ℝ, (∀ B, 0 ≤ er B) ∧ (∀ B, 0 ≤ ec B) ∧
        Tendsto er atTop (𝓝 0) ∧ Tendsto ec atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M U V : ℕ),
          0 ≤ C → 0 < T → Real.log T ≤ (B : ℝ)/10 →
          (∏ p ∈ auxiliaryPrimes B,p) ≤ U →
          ⌊Real.exp (2*(B : ℝ))⌋₊ ≤ V →
          (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
            ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U) →
          (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
            ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊ ≤ V) →
          ∀ i t : Fin M, i < t → H < t.val-i.val → t.val-i.val < T →
          ∀ q : ℕ → ℕ → ℝ, (∀ a b, 0 ≤ q a b ∧ q a b ≤ 1) →
          ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
          (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
          |subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
              (subsetSiteTest (auxiliaryPrimes B) h)
              (candidateSiteKernel B L T H M τ C
                (fun e => candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e*
          q (candidateHigh e) (candidateLow e)) i t)-
            independentRootMean B L τ C*weightedAmplificationArithmeticSum B (t.val-i.val) T U V q h g| ≤
          independentRootMean B L τ C*
            (Kr*(er B+Real.exp (-(1/10 : ℝ)*C))*
                amplificationArithmeticSum B (t.val-i.val) T U V (fun _ => 1) (fun _ => 1)+
              ((B : ℝ)*coefficientScale B)/(4*(auxiliaryCutoff B : ℝ))+
              Kc/T*singularFactor 24 (t.val-i.val)*(ec B+Real.exp (-(1/10 : ℝ)*C))) := by
  obtain ⟨Kr,hKr,hrem⟩ := weighted_candidate_remainder_removal hM
  obtain ⟨Kc,hKc,hcoef⟩ := weighted_candidate_coefficient_removal hFord hM
  refine ⟨Kr,Kc,hKr,hKc,?_⟩
  intro L τ hL hτ
  obtain ⟨er,her0,her,hrem⟩ := hrem L τ hL hτ
  obtain ⟨ec,hec0,hec,hcoef⟩ := hcoef L τ hL hτ
  refine ⟨er,ec,her0,hec0,her,hec,?_⟩
  filter_upwards [hrem,hcoef,eventually_ge_atTop 30] with B hr hc hB
  intro C T H M U V hC hT hlog hU hV hdyU hdyV i t hit hH hjT q hq g h hg hh
  have hB1 : 1 < B := by omega
  have hj : 0 < t.val-i.val := Nat.sub_pos_of_lt hit
  have her := hr C hC (t.val-i.val) T U V hT hlog hU
    q hq (subsetSiteTest (auxiliaryPrimes B) g) (subsetSiteTest (auxiliaryPrimes B) h)
    (fun S => hg _) (fun R => hh _)
  have hec := hc T hT hlog C (t.val-i.val) U V hC hj hU hdyU hdyV q (fun a b => by rw [abs_of_nonneg (hq a b).1]; exact (hq a b).2) g h hg hh
  rw [weightedCandidateMean_eq_remainderMean hB1 hT hV i t hit hH hjT q]
  rw [← mul_sub,abs_mul,abs_of_nonneg (independentRootMean_nonneg B L τ C)]
  apply mul_le_mul_of_nonneg_left _ (independentRootMean_nonneg B L τ C)
  have hs := abs_sub_le
    (subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
      (subsetSiteTest (auxiliaryPrimes B) h)
      (regularRemainderKernel B L τ C (weightedCandidateRetained B L (t.val-i.val) τ C T V q)))
    (subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
      (subsetSiteTest (auxiliaryPrimes B) h)
      (retainedSubsetKernel (auxiliaryPrimes B) (weightedCandidateRetained B L (t.val-i.val) τ C T V q)))
    (weightedAmplificationArithmeticSum B (t.val-i.val) T U V q h g)
  rw [abs_sub_comm] at her
  exact hs.trans (by linarith only [her,hec])

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RampedCandidate.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

noncomputable def rampedCandidateCutoff {M : ℕ} (B T : ℕ) (δ σ : ℝ)
    (e : BlockCandidateIndex M) : ℝ :=
  candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e*
    countingRamp δ σ ((candidateLow e : ℝ)/(T*candidateQuotient e))

noncomputable def rampedProductCutoff (T j : ℕ) (δ σ : ℝ) (a b : ℕ) : ℝ :=
  countingRamp δ σ ((b : ℝ)/(T*((a-b)/j : ℕ)))

theorem rampedProductCutoff_bounds {δ : ℝ} (hδ : 0 < δ) (T j : ℕ) (σ : ℝ) (a b : ℕ) :
    0 ≤ rampedProductCutoff T j δ σ a b ∧ rampedProductCutoff T j δ σ a b ≤ 1 :=
  countingRamp_bounds hδ σ _

open Classical in
theorem candidateSiteKernel_pair_cutoff_congr {B L T H M : ℕ} {τ C : ℝ}
    (χ ψ : BlockCandidateIndex M → ℝ) (i t : Fin M) (hit : i < t)
    (hχ : ∀ A D, χ ((i,t),(A,D)) = ψ ((i,t),(A,D))) (S R : Finset ℕ) :
    candidateSiteKernel B L T H M τ C χ i t S R =
      candidateSiteKernel B L T H M τ C ψ i t S R := by
  rw [candidateSiteKernel_factor_sum χ i t hit,candidateSiteKernel_factor_sum ψ i t hit]
  apply sum_congr rfl
  intro ab _
  unfold candidateCoefficientFactor
  rw [hχ]

theorem rampedCandidateCutoff_pair {M : ℕ} (B T : ℕ) (δ σ : ℝ)
    (i t : Fin M) (A D : Finset ℕ) :
    rampedCandidateCutoff B T δ σ ((i,t),(A,D)) =
      candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) ((i,t),(A,D))*
        rampedProductCutoff T (t.val-i.val) δ σ
          (candidateHigh ((i,t),(A,D))) (candidateLow ((i,t),(A,D))) := rfl

open Classical in
theorem rampedCandidateCutoff_bounds {M : ℕ} {δ : ℝ} (hδ : 0 < δ) (B T : ℕ)
    (σ : ℝ) (e : BlockCandidateIndex M) :
    0 ≤ rampedCandidateCutoff B T δ σ e ∧ rampedCandidateCutoff B T δ σ e ≤ 1 := by
  have hb : 0 ≤ candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e ∧
      candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e ≤ 1 := by
    unfold candidateCutoff amplificationOuterWeight amplificationInnerWeight
    have h1 := amplificationBump_bounds (Real.log (candidateQuotient e)/(B : ℝ))
    have h2 := amplificationBump_bounds ((candidateHigh e : ℝ)/(T*candidateQuotient e))
    have h3 := amplificationBump_bounds ((candidateLow e : ℝ)/(T*candidateQuotient e))
    constructor
    · exact mul_nonneg (mul_nonneg h1.1 h2.1) h3.1
    · exact (mul_le_mul (mul_le_mul h1.2 h2.2 h2.1 zero_le_one) h3.2 h3.1
        (by norm_num)).trans_eq (by norm_num)
  have hr := countingRamp_bounds hδ σ ((candidateLow e : ℝ)/(T*candidateQuotient e))
  exact ⟨mul_nonneg hb.1 hr.1,
    (mul_le_mul hb.2 hr.2 hr.1 zero_le_one).trans_eq (one_mul _)⟩

open Classical in
theorem rampedArithmetic_eq_weighted (B j T U V : ℕ) (hj : 0 < j) (δ σ : ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    rampedAmplificationArithmeticSum B j T U V δ σ g h =
      weightedAmplificationArithmeticSum B j T U V (rampedProductCutoff T j δ σ) g h := by
  unfold rampedAmplificationArithmeticSum weightedAmplificationArithmeticSum
  refine congrArg (fun x : ℝ => (B : ℝ) * x) ?_
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  by_cases he : a = b+j*c
  · have hq : (a-b)/j = c := by rw [he,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left c hj]
    simp only [rampedProductCutoff,hq]
  · simp only [amplificationArithmeticTerm,ite_eq_right he,zero_mul]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RampedCandidateMean.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
theorem ramped_candidate_arithmetic_comparison
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ Kr Kc : ℝ, 0 < Kr ∧ 0 < Kc ∧ ∀ L : ℕ, ∀ τ : ℝ, 0 < L → 0 < τ →
      ∃ er ec : ℕ → ℝ, (∀ B, 0 ≤ er B) ∧ (∀ B, 0 ≤ ec B) ∧
        Tendsto er atTop (𝓝 0) ∧ Tendsto ec atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M U V : ℕ),
          0 ≤ C → 0 < T → Real.log T ≤ (B : ℝ)/10 →
          (∏ p ∈ auxiliaryPrimes B,p) ≤ U →
          ⌊Real.exp (2*(B : ℝ))⌋₊ ≤ V →
          (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
            ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U) →
          (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
            ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊ ≤ V) →
          ∀ i t : Fin M, i < t → H < t.val-i.val → t.val-i.val < T →
          ∀ δ σ : ℝ, 0 < δ →
          ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
          (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
          |subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
              (subsetSiteTest (auxiliaryPrimes B) h)
              (candidateSiteKernel B L T H M τ C
                (rampedCandidateCutoff B T δ σ) i t)-
            independentRootMean B L τ C*rampedAmplificationArithmeticSum B (t.val-i.val) T U V δ σ h g| ≤
          independentRootMean B L τ C*
            (Kr*(er B+Real.exp (-(1/10 : ℝ)*C))*
                amplificationArithmeticSum B (t.val-i.val) T U V (fun _ => 1) (fun _ => 1)+
              ((B : ℝ)*coefficientScale B)/(4*(auxiliaryCutoff B : ℝ))+
              Kc/T*singularFactor 24 (t.val-i.val)*(ec B+Real.exp (-(1/10 : ℝ)*C))) := by
  obtain ⟨Kr,Kc,hKr,hKc,hcomp⟩ := weighted_candidate_arithmetic_comparison hFord hM
  refine ⟨Kr,Kc,hKr,hKc,?_⟩
  intro L τ hL hτ
  obtain ⟨er,ec,her0,hec0,her,hec,hcomp⟩ := hcomp L τ hL hτ
  refine ⟨er,ec,her0,hec0,her,hec,?_⟩
  filter_upwards [hcomp] with B hb
  intro C T H M U V hC hT hlog hU hV hdyU hdyV i t hit hH hjT δ σ hδ g h hg hh
  let q := rampedProductCutoff T (t.val-i.val) δ σ
  have he := hb C T H M U V hC hT hlog hU hV hdyU hdyV i t hit hH hjT
    q (rampedProductCutoff_bounds hδ T (t.val-i.val) σ) g h hg hh
  have hk : candidateSiteKernel B L T H M τ C (rampedCandidateCutoff B T δ σ) i t =
      candidateSiteKernel B L T H M τ C
        (fun e => candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e*
          q (candidateHigh e) (candidateLow e)) i t := by
    funext S R
    exact candidateSiteKernel_pair_cutoff_congr _ _ i t hit
      (rampedCandidateCutoff_pair B T δ σ i t) S R
  rw [← hk] at he
  have ha := rampedArithmetic_eq_weighted B (t.val-i.val) T U V (Nat.sub_pos_of_lt hit) δ σ h g
  rw [← ha] at he
  exact he

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteWeightCountPrefix.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology Classical

theorem finite_weight_count_prefix {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ N : ℕ in atTop,
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → f (p^k) = 1) →
      (∀ D ∈ E.powerset, ∀ n : ℕ, 0 < n → f ((∏ p ∈ D, p)*n) = f n) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (N:ℝ)^c < (p:ℝ)) → Disjoint E P →
      ∀ w : ℕ → ℝ, (∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1) →
      ∀ t : ℝ, T ≤ |t| → |t| ≤ 3*(Real.log N)^8 →
      ‖∑ n ∈ Icc 1 N, (f n*(finitePrimeWeight E w n:ℂ)*halaszPowerPhase t n)/
        ((finitePrimeDivisorCount P n:ℂ)+1)‖/(N:ℝ) ≤ ε := by
  let C : ℝ := E.powerset.card
  have hC : 0 < C := by dsimp [C]; exact_mod_cast (card_pos.mpr ⟨∅,empty_mem_powerset E⟩)
  let δ := ε/C
  have hδ : 0 < δ := div_pos hε hC
  obtain ⟨T,hT,hprefix⟩ := rough_count_prefix_unrestricted hc hc1 hδ
  refine ⟨T,hT,?_⟩
  have hlocals : ∀ D ∈ E.powerset, ∀ᶠ N : ℕ in atTop,
      (1 ≤ N/(∏ p ∈ D,p) ∧ 3*(Real.log N)^8 ≤ 4*(Real.log (N/(∏ p ∈ D,p):ℕ))^8) ∧
      ∀ (f : ArithmeticFunction ℂ) (P : Finset ℕ),
      f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (N/(∏ p ∈ D,p):ℕ)^c →
        p^k ≤ N/(∏ p ∈ D,p) → f (p^k) = 1) →
      (∀ p ∈ P, p.Prime ∧ (N/(∏ p ∈ D,p):ℕ)^c < (p:ℝ)) →
      ∀ t : ℝ, T ≤ |t| → |t| ≤ 4*(Real.log (N/(∏ p ∈ D,p):ℕ))^8 →
        ‖∑ n ∈ Icc 1 (N/(∏ p ∈ D,p)), (f n*halaszPowerPhase t n)/
          ((finitePrimeDivisorCount P n:ℂ)+1)‖/(N/(∏ p ∈ D,p):ℕ) ≤ δ := by
    intro D hD
    have hd : 0 < ∏ p ∈ D,p := prod_pos (fun p hp => (hE p (mem_powerset.mp hD hp)).pos)
    exact (fixed_divisor_logarithmic_window hd).and
      ((Nat.tendsto_div_const_atTop hd.ne').eventually hprefix)
  filter_upwards [(eventually_all_finset E.powerset).mpr hlocals,eventually_ge_atTop 1]
    with N hN hN1
  intro f hf hfb hsmall hinv P hP hdis w hw t htlo hthi
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [finite_weight_count_phase_expansion E P hE (fun p hp => (hP p hp).1)
    hdis w f hinv]
  apply (div_le_iff₀ hNr).mpr
  calc
    _ ≤ ∑ D ∈ E.powerset, ‖((∏ p ∈ D, (w p-1):ℝ):ℂ)*
        halaszPowerPhase t (∏ p ∈ D, (p:ℝ))*
        ∑ n ∈ Icc 1 (N/(∏ p ∈ D,p)), (f n*halaszPowerPhase t n)/
          ((finitePrimeDivisorCount P n:ℂ)+1)‖ := norm_sum_le _ _
    _ ≤ ∑ _D ∈ E.powerset, δ*(N:ℝ) := by
      apply sum_le_sum
      intro D hD
      let k := N/(∏ p ∈ D,p)
      obtain ⟨⟨hk1,hkt⟩,hk⟩ := hN D hD
      have hkN : k ≤ N := Nat.div_le_self _ _
      have hkr : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hkc : (k:ℝ)^c ≤ (N:ℝ)^c :=
        Real.rpow_le_rpow hkr.le (by exact_mod_cast hkN) hc.le
      have hb := hk f P hf hfb
        (fun p j hp hpc hpj => hsmall p j hp (hpc.trans hkc) (hpj.trans hkN))
        (fun p hp => ⟨(hP p hp).1,hkc.trans_lt (hP p hp).2⟩) t htlo (hthi.trans hkt)
      have hb' : ‖∑ n ∈ Icc 1 k, (f n*halaszPowerPhase t n)/
          ((finitePrimeDivisorCount P n:ℂ)+1)‖ ≤ δ*(N:ℝ) :=
        ((div_le_iff₀ hkr).mp hb).trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hkN) hδ.le)
      have hwD : ‖((∏ p ∈ D, (w p-1):ℝ):ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_prod]
        apply prod_le_one₀ (fun _ _ => abs_nonneg _)
        intro p hp
        have hwP := hw p (mem_powerset.mp hD hp)
        apply abs_le.mpr
        constructor <;> linarith
      rw [norm_mul,norm_mul,halasz_power_phase_norm,mul_one]
      exact (mul_le_mul_of_nonneg_right hwD (norm_nonneg _)).trans (by simpa using hb')
    _ = ε*(N:ℝ) := by
      simp only [sum_const,nsmul_eq_mul]
      change C*(ε/C*N)=ε*N
      field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/TwistedAuxiliaryCofactor.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology

theorem twisted_auxiliary_cofactor {ι : Type*} [Fintype ι]
    {J : ℕ} (hJ : 0 < J) (j : ι → ℕ) (hj : ∀ i, 1 ≤ j i)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) {A H α β : ℝ}
    (hA : 0 < A) (hH : 2 ≤ H) (hα : 0 < α) (hαβ : α ≤ β)
    (hαJ : α ≤ (1:ℝ)/J) (hβ : β < 1/12)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, (N:ℝ)/A ≤ x →
      ∀ (m : ℕ) (a : ι → Fin m) (w : ℕ → ℝ),
      (∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1) →
      ∀ k ∈ auxiliaryLogBins H α β N, ∀ t : ℝ, |t| ≤ N →
      ‖mrtCofactorPolynomial (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β))
        (twistedWeightedBinInterpolant (fun i => primeBin x J (j i))
          (finitePrimeWeight E w) a χ) N (mrtPrimeLogLower H k) t‖ ≤ ε := by
  have hc : 0 < α/4 := by positivity
  have hc1 : α/4 ≤ 1 := by linarith
  have hroot : 0 < (1:ℝ)/J := by positivity
  obtain ⟨K,_hK,hbound⟩ := character_count_window χ hχ hc hc1 E hε
  have hdiv : Tendsto (fun N : ℕ => (N:ℝ)/A) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hA
  have hscale := (eventually_scaled_power_lt (show α/4<(1:ℝ)/J by linarith)
    (by norm_num : (0:ℝ)<2) hA).filter_mono tendsto_natCast_atTop_atTop
  filter_upwards [hscale,auxiliary_cofactor_floor_scales,
    auxiliary_range_scales 1 hα (show β<1 by linarith),
    hdiv.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (K:ℝ)),eventually_ge_atTop (1:ℕ)] with
    N hscale hfloor hrange hdiv1 hKroot hN
  intro x hx m a w hw k hk t ht
  let F := twistedWeightedBinInterpolant (fun i => primeBin x J (j i))
    (finitePrimeWeight E w) a χ
  have hn : (0:ℝ)<N := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0<1) hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hx1 : 1 ≤ x := hdiv1.trans hx
  have hends := auxiliary_log_bins_endpoints (show 1≤H by linarith)
    (show 0≤β by linarith) hn1 hk
  have ha := (hrange _ hends.1 hends.2).2.1
  have haQuarter : mrtPrimeLogLower H k ≤ (N:ℝ)^(1/4:ℝ) := hends.2.trans
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  obtain ⟨hm,hnorm,hnupper⟩ := hfloor _ ha haQuarter
  have hmK : K ≤ ⌊(N:ℝ)/mrtPrimeLogLower H k⌋₊ := by exact_mod_cast hKroot.trans hm
  have hcupper : (⌊(2*N:ℝ)/mrtPrimeLogLower H k⌋₊:ℝ)^(α/4) ≤ (2*(N:ℝ))^(α/4) :=
    Real.rpow_le_rpow (by positivity) hnupper hc.le
  have hrootx : ((N:ℝ)/A)^((1:ℝ)/J) ≤ x^((1:ℝ)/J) :=
    Real.rpow_le_rpow (by positivity) hx hroot.le
  have hmult : F.IsMultiplicative := twistedWeightedBinInterpolant_multiplicative _ _
    (finitePrimeWeight_multiplicative hE w) a χ
  have hnormF : ∀ n, ‖F n‖ ≤ 1 := by
    intro n
    apply twistedWeightedBinInterpolant_norm_le _ _ _ a χ n
    intro v
    rw [abs_of_nonneg (finitePrimeWeight_bounds hw v).1]
    exact (finitePrimeWeight_bounds hw v).2
  have heq : ∀ p : ℕ, p.Prime → p ∉ E →
      (p:ℝ) ≤ (⌊(2*N:ℝ)/mrtPrimeLogLower H k⌋₊:ℝ)^(α/4) → F p=χ p := by
    intro p hp hpE hpc
    apply twistedWeightedBinInterpolant_small_prime hJ j hj hE w a χ hx1 hp hpE
    exact hpc.trans (hcupper.trans ((show (2*(N:ℝ))^(α/4)<((N:ℝ)/A)^((1:ℝ)/J)
      from hscale).le.trans hrootx))
  have hh := hbound N (mrtPrimeLogLower H k) ha hmK F hmult hnormF heq
    ∅ (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)) (by simp)
    (fun _ hp => mrtPrimeBand_prime hp) t (ht.trans hnorm)
  have hempty : mrtMissingCoefficient F ∅=(F : ℕ → ℂ) := by
    funext n
    simp [mrtMissingCoefficient,mrtPrimeMask,mrtPrimeAvoids]
  rwa [hempty] at hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteCutoffProfiles.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def primeCandidatePool (B M : ℕ) : Finset (BlockCandidateIndex M) :=
  univ ×ˢ ((auxiliaryPrimes B).powerset ×ˢ (auxiliaryPrimes B).powerset)

theorem blockCandidates_subset_primePool {B L T H M : ℕ} {τ C : ℝ}
    {S : Fin M → Finset ℕ} (hS : ∀ i, S i ⊆ auxiliaryPrimes B) :
    blockCandidates B L T H M τ C S ⊆ primeCandidatePool B M := by
  intro e he
  have hs := (mem_blockCandidates.mp he).1
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨mem_powerset.mpr ((mem_endpointSplits.mp hs.1).1.trans (hS _)),
      mem_powerset.mpr ((mem_endpointSplits.mp hs.2).1.trans (hS _))⟩⟩

noncomputable def finiteCutProfile (B M N u : ℕ) : primeCandidatePool B M → Bool :=
  fun e => decide (candidateQuotient e.val*(u+(e.val.1.1.val+1)) < candidateLow e.val*(N+1))

noncomputable def profileCandidateCutoff (B T M : ℕ) (s : primeCandidatePool B M → Bool)
    (e : BlockCandidateIndex M) : ℝ :=
  if he : e ∈ primeCandidatePool B M then
    if s ⟨e,he⟩ then candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e else 0
  else 0

theorem profileCandidateCutoff_bounds (B T M : ℕ) (s : primeCandidatePool B M → Bool)
    (e : BlockCandidateIndex M) :
    0 ≤ profileCandidateCutoff B T M s e ∧ profileCandidateCutoff B T M s e ≤ 1 := by
  unfold profileCandidateCutoff
  split_ifs
  · unfold candidateCutoff amplificationOuterWeight amplificationInnerWeight
    have h1 := amplificationBump_bounds (Real.log (candidateQuotient e)/(B : ℝ))
    have h2 := amplificationBump_bounds ((candidateHigh e : ℝ)/(T*candidateQuotient e))
    have h3 := amplificationBump_bounds ((candidateLow e : ℝ)/(T*candidateQuotient e))
    exact ⟨mul_nonneg (mul_nonneg h1.1 h2.1) h3.1,
      (mul_le_mul (mul_le_mul h1.2 h2.2 h2.1 (by norm_num)) h3.2 h3.1
        (by norm_num)).trans_eq (by norm_num)⟩
  all_goals exact ⟨le_rfl,by norm_num⟩

theorem finiteCutProfile_intervals (B M N : ℕ) (u v w : ℕ) (huv : u ≤ v) (hvw : v ≤ w)
    (he : finiteCutProfile B M N u = finiteCutProfile B M N w) :
    finiteCutProfile B M N v = finiteCutProfile B M N u := by
  funext e
  have he' := congrFun he e
  dsimp only [finiteCutProfile] at he' ⊢
  have hlo : candidateQuotient e.val*(u+(e.val.1.1.val+1)) ≤
      candidateQuotient e.val*(v+(e.val.1.1.val+1)) := Nat.mul_le_mul_left _ (Nat.add_le_add_right huv _)
  have hhi : candidateQuotient e.val*(v+(e.val.1.1.val+1)) ≤
      candidateQuotient e.val*(w+(e.val.1.1.val+1)) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hvw _)
  by_cases hu : candidateQuotient e.val*(u+(e.val.1.1.val+1)) < candidateLow e.val*(N+1)
  · have hw : candidateQuotient e.val*(w+(e.val.1.1.val+1)) < candidateLow e.val*(N+1) := by
      have hh : decide (candidateQuotient e.val*(w+(e.val.1.1.val+1)) < candidateLow e.val*(N+1)) = true := by
        simpa only [hu,decide_true] using he'.symm
      exact of_decide_eq_true hh
    simp only [hu,hhi.trans_lt hw,decide_true]
  · have hv : ¬ candidateQuotient e.val*(v+(e.val.1.1.val+1)) < candidateLow e.val*(N+1) :=
      fun h => hu (hlo.trans_lt h)
    simp only [hu,hv,decide_false]

theorem profileCandidateCutoff_finite {B T M N u : ℕ} {e : BlockCandidateIndex M}
    (he : e ∈ primeCandidatePool B M) :
    profileCandidateCutoff B T M (finiteCutProfile B M N u) e = finiteCandidateCutoff B T N u e := by
  simp [profileCandidateCutoff,he,finiteCutProfile,finiteCandidateCutoff]

theorem actualCandidateCutError_congr {B L T H M u : ℕ} {τ C : ℝ}
    {χ ψ : BlockCandidateIndex M → ℝ}
    (hχ : ∀ e ∈ blockCandidates B L T H M τ C
      (fun i => coefficientPrimeSet B (u+(i.val+1))), χ e = ψ e) :
    actualCandidateCutError B L T H M τ C χ u = actualCandidateCutError B L T H M τ C ψ u := by
  have hroot (e : blockCandidates B L T H M τ C
      (fun i => coefficientPrimeSet B (u+(i.val+1)))) (R : Finset ℕ) :
      candidateRootWeight B L τ C (fun i => coefficientPrimeSet B (u+(i.val+1))) χ e.val R =
      candidateRootWeight B L τ C (fun i => coefficientPrimeSet B (u+(i.val+1))) ψ e.val R := by
    unfold candidateRootWeight
    rw [hχ e.val e.property]
  have hactual : actualCandidateKernel B L T H M τ C χ u =
      actualCandidateKernel B L T H M τ C ψ u := by
    rw [actualCandidateKernel_explicit,actualCandidateKernel_explicit]
    funext i k
    unfold candidateMatrix
    apply sum_congr rfl
    intro e _
    dsimp only
    rw [hroot]
  have hlatent : latentCandidateKernel B L T H M τ C
      (fun i => coefficientPrimeSet B (u+(i.val+1))) χ =
      latentCandidateKernel B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1))) ψ := by
    funext i k
    unfold latentCandidateKernel candidateMatrix
    apply sum_congr rfl
    intro e _
    have hw : candidateMeanWeight B L τ C (fun i => coefficientPrimeSet B (u+(i.val+1))) χ e.val =
        candidateMeanWeight B L τ C (fun i => coefficientPrimeSet B (u+(i.val+1))) ψ e.val := by
      unfold candidateMeanWeight finiteExpectation
      apply sum_congr rfl
      intro R _
      dsimp only
      rw [hroot]
    dsimp only
    rw [hw]
  unfold actualCandidateCutError
  rw [hactual,hlatent]

theorem actualCandidateCutError_finiteProfile (B L T H M N u : ℕ) (τ C : ℝ) :
    actualCandidateCutError B L T H M τ C
      (profileCandidateCutoff B T M (finiteCutProfile B M N u)) u =
    actualCandidateCutError B L T H M τ C (finiteCandidateCutoff B T N u) u := by
  apply actualCandidateCutError_congr
  intro e he
  exact profileCandidateCutoff_finite (blockCandidates_subset_primePool (fun _ => filter_subset _ _) he)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteCutoffMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem residueCandidateCutError_mean {B L T H M : ℕ} {τ C : ℝ}
    (hT : T ≤ auxiliaryCutoff B) (χ : BlockCandidateIndex M → ℝ) :
    (∑ r : ZMod (auxiliarySquarePeriod B), residueCandidateCutError B L T H M τ C χ r)/
        (auxiliarySquarePeriod B : ℝ) =
      arithmeticSquareMean B (actualCandidateCutError B L T H M τ C χ) := by
  have ht := real_periodic_moment_tendsto (residueCandidateCutError B L T H M τ C χ) 1
  simp only [pow_one,residueCandidateCutError_natCast hT χ] at ht
  exact tendsto_nhds_unique ht (actualCandidateCutError_mean_tendsto hT χ)

theorem finite_cutoff_sum_bound {B L T H M : ℕ} {τ C A E : ℝ}
    (hT : T ≤ auxiliaryCutoff B) (hA : 0 ≤ A)
    (hcap : ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      ∀ u, |actualCandidateCutError B L T H M τ C χ u| ≤ A)
    (hmean : ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      arithmeticSquareMean B (actualCandidateCutError B L T H M τ C χ) ≤ E)
    (N K : ℕ) :
    (∑ u ∈ range K, actualCandidateCutError B L T H M τ C (finiteCandidateCutoff B T N u) u) ≤
      (K : ℝ)*E+(Fintype.card (primeCandidatePool B M → Bool) : ℝ)*
        (2*(auxiliarySquarePeriod B : ℝ)*A) := by
  let F := fun (s : primeCandidatePool B M → Bool) =>
    residueCandidateCutError B L T H M τ C (profileCandidateCutoff B T M s)
  have hf (s : primeCandidatePool B M → Bool) (r : ZMod (auxiliarySquarePeriod B)) :
      |F s r| ≤ A := hcap _ (profileCandidateCutoff_bounds B T M s) r.val
  have hm (s : primeCandidatePool B M → Bool) :
      (∑ r, F s r)/(auxiliarySquarePeriod B : ℝ) ≤ E := by
    rw [show (∑ r, F s r)/(auxiliarySquarePeriod B : ℝ) =
      arithmeticSquareMean B (actualCandidateCutError B L T H M τ C
        (profileCandidateCutoff B T M s)) from residueCandidateCutError_mean hT _]
    exact hmean _ (profileCandidateCutoff_bounds B T M s)
  have hh := periodic_interval_profile_bound F hA hf hm (finiteCutProfile B M N)
    (finiteCutProfile_intervals B M N) K
  have heq u : F (finiteCutProfile B M N u) (u : ZMod (auxiliarySquarePeriod B)) =
      actualCandidateCutError B L T H M τ C (finiteCandidateCutoff B T N u) u := by
    dsimp only [F]
    rw [residueCandidateCutError_natCast hT,actualCandidateCutError_finiteProfile]
  simpa only [heq] using hh

theorem finite_cutoff_arithmetic_decay
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ),
        0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → T ≤ auxiliaryCutoff B →
        0 < M → M ≤ B^2 → (M : ℝ) ≤ Real.exp B →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ N : ℕ,
          (∑ u ∈ range K, actualCandidateCutError B L T H M τ C
            (finiteCandidateCutoff B T N u) u)/(K : ℝ) < E B+ε := by
  obtain ⟨E,hE,hm⟩ := actual_arithmetic_fluctuation_decay hFord hMertens hL hτ hτsmall
  refine ⟨E,hE,?_⟩
  filter_upwards [hm,candidate_root_error_cap hL hτ hτsmall] with B hm hcap
  intro C T H M hT hTs hTP hM0 hM hMexp ε hε
  let A : ℝ := (Fintype.card (primeCandidatePool B M → Bool) : ℝ)*
    (2*(auxiliarySquarePeriod B : ℝ)*(B : ℝ)^10)
  have hlim : Tendsto (fun K : ℕ => A/(K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat A
  filter_upwards [hlim.eventually (Iio_mem_nhds hε),eventually_gt_atTop 0] with K hK hK0
  intro N
  have hs := finite_cutoff_sum_bound (L := L) (H := H) (τ := τ) (C := C) hTP
    (pow_nonneg (Nat.cast_nonneg B) 10)
    (fun χ hχ u => hcap C T H M hM0 hM (fun i => coefficientPrimeSet B (u+(i.val+1)))
      χ hχ (primeSiteTranspose _ (auxiliaryPrimes B)
        (arithmeticCandidatePrimeFamily B _ (candidateArithmeticQuotient u))))
    (fun χ hχ => hm C T H M hT hTs hTP hM0 hM hMexp χ hχ) N K
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  calc
    _ ≤ ((K : ℝ)*E B+A)/(K : ℝ) := div_le_div_of_nonneg_right hs hKr.le
    _ = E B+A/(K : ℝ) := by field_simp
    _ < E B+ε := by linarith only [hK]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SubsetPairTests.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def extendSubsetTest (B : ℕ) (g : (auxiliaryPrimes B).powerset → ℝ)
    (x : auxiliaryPrimes B → Bool) : ℝ :=
  g ((subsetHitEquiv (auxiliaryPrimes B)).symm x)

theorem extendSubsetTest_subset (B : ℕ) (g : (auxiliaryPrimes B).powerset → ℝ)
    (S : (auxiliaryPrimes B).powerset) :
    subsetSiteTest (auxiliaryPrimes B) (extendSubsetTest B g) S.val = g S := by
  change g ((subsetHitEquiv (auxiliaryPrimes B)).symm (subsetHitEquiv (auxiliaryPrimes B) S)) = g S
  rw [Equiv.symm_apply_apply]

theorem subsetKernelBilinear_eq_expectation (B : ℕ) (g h : Finset ℕ → ℝ)
    (F : Finset ℕ → Finset ℕ → ℝ) :
    subsetKernelBilinear B g h F =
      finiteExpectation (independentPrimeSetMass B) (fun S =>
        finiteExpectation (independentPrimeSetMass B) (fun R => F S.val R.val*g S.val*h R.val)) := by
  rw [independentPrimePair_expectation B (fun S R => F S R*g S*h R)]
  unfold subsetKernelBilinear
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro R _
  ring

theorem subsetKernelBilinear_sub (B : ℕ) (g h : Finset ℕ → ℝ)
    (F G : Finset ℕ → Finset ℕ → ℝ) :
    subsetKernelBilinear B g h (fun S R => F S R-G S R) =
      subsetKernelBilinear B g h F-subsetKernelBilinear B g h G := by
  simp only [subsetKernelBilinear,mul_sub,sum_sub_distrib]

theorem subset_pair_error_of_boolean_tests (B : ℕ) (F G : Finset ℕ → Finset ℕ → ℝ)
    {ε : ℝ}
    (hFG : ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      |subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
        (subsetSiteTest (auxiliaryPrimes B) h) F-
       subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
        (subsetSiteTest (auxiliaryPrimes B) h) G| ≤ ε)
    (g h : (auxiliaryPrimes B).powerset → ℝ)
    (hg : ∀ S, |g S| ≤ 1) (hh : ∀ S, |h S| ≤ 1) :
    |finiteExpectation (independentPrimeSetMass B) (fun S =>
      finiteExpectation (independentPrimeSetMass B)
        (fun R => (F S.val R.val-G S.val R.val)*g S*h R))| ≤ ε := by
  have hf := hFG (extendSubsetTest B g) (extendSubsetTest B h)
    (fun x => hg _) (fun x => hh _)
  rw [← subsetKernelBilinear_sub,subsetKernelBilinear_eq_expectation] at hf
  simpa only [extendSubsetTest_subset] using hf

end JointDickman

end OAI

end
