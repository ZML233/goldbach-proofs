import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BlockMatrixIndices
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidateExpectedDegree
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstPairMassBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortAffineLimit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorBoxRegularity
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientProductSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AmplificationTensorProfile
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszDenominatorBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SignedRemainderError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeCoarseFeatures
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PolylogPrimeHyperbola
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogIntervalSquareError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeWindowError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphEdgeSwap

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MaskedArithmeticFluctuation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs Classical
open scoped Topology

theorem siteConditionedRootProduct_nonneg {B M : ℕ}
    (I : Finset (BlockCandidateIndex M)) (S : Fin M → Finset ℕ)
    (R : auxiliaryPrimes B → I.powerset) :
    0 ≤ siteConditionedRootProductMass B I S R := by
  apply finiteProductMass_nonneg
  intro p A
  let : Fact p.val.Prime := ⟨auxiliaryPrimes_prime B p.val p.property⟩
  exact siteConditionedRootPrimeMass_nonneg I S p.val A

theorem siteConditionedRootProduct_sum {B M : ℕ}
    (I : Finset (BlockCandidateIndex M)) (S : Fin M → Finset ℕ)
    (hsize : ∀ p ∈ auxiliaryPrimes B, M < p) :
    (∑ R, siteConditionedRootProductMass B I S R) = 1 := by
  apply finiteProductMass_sum
  intro p
  let : Fact p.val.Prime := ⟨auxiliaryPrimes_prime B p.val p.property⟩
  exact siteConditionedRootPrimeMass_sum I S p.val (hsize p.val p.property)

noncomputable def patternRootCutError (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (S : BlockPrimePatterns B M)
    (R : auxiliaryPrimes B → (blockCandidates B L T H M τ C (primePatternsSites S)).powerset) : ℝ :=
  kernelCutNorm (fun i k => independentCandidateKernel B L T H M τ C (primePatternsSites S) χ
      (primeSiteTranspose _ (auxiliaryPrimes B) R) i k-
    latentCandidateKernel B L T H M τ C (primePatternsSites S) χ i k)

noncomputable def patternRootMean (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (S : BlockPrimePatterns B M) : ℝ :=
  finiteExpectation
    (siteConditionedRootProductMass B (blockCandidates B L T H M τ C (primePatternsSites S))
      (primePatternsSites S)) (patternRootCutError B L T H M τ C χ S)

noncomputable def maskedDigitCutError (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (r : ∀ p : auxiliaryPrimes B, ZMod p.val) : ℝ :=
  patternRootCutError B L T H M τ C χ (residuePrimePatterns r)
    (maskedPrimeRootFamily (blockCandidates B L T H M τ C (primePatternsSites (residuePrimePatterns r)))
      (residuePrimePatterns r) r)

theorem patternRootMean_transpose (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) :
    (∑ S : BlockPrimePatterns B M, bernoulliProductMass univ
      (fun p : auxiliaryPrimes B => fun _ : Fin M => 1/(p.val : ℝ)) S *
        patternRootMean B L T H M τ C χ S) =
      averagedConditionedRootError B L T H M τ C χ := by
  exact blockPatternEquiv_sum (fun S => finiteExpectation
    (siteConditionedRootProductMass B (blockCandidates B L T H M τ C (fun i => (S i).val))
      (fun i => (S i).val))
    (fun R => kernelCutNorm (fun i k =>
      independentCandidateKernel B L T H M τ C (fun i => (S i).val) χ
        (primeSiteTranspose _ (auxiliaryPrimes B) R) i k-
      latentCandidateKernel B L T H M τ C (fun i => (S i).val) χ i k)))

theorem patternRootMean_abs_bound {B L T H M : ℕ} {τ C : ℝ}
    (χ : BlockCandidateIndex M → ℝ) (hsize : ∀ p ∈ auxiliaryPrimes B, M < p)
    (hcap : ∀ S R, |patternRootCutError B L T H M τ C χ S R| ≤ (B : ℝ)^10)
    (S : BlockPrimePatterns B M) : |patternRootMean B L T H M τ C χ S| ≤ (B : ℝ)^10 := by
  let w := siteConditionedRootProductMass B (blockCandidates B L T H M τ C (primePatternsSites S))
    (primePatternsSites S)
  exact (finiteExpectation_abs_bound w _ (siteConditionedRootProduct_nonneg _ _)).trans
    ((finiteExpectation_mono w (siteConditionedRootProduct_nonneg _ _) (hcap S)).trans_eq
      (finiteExpectation_const w (siteConditionedRootProduct_sum _ _ hsize) _))

theorem maskedDigitCutError_mean {B L T H M : ℕ} {τ C : ℝ}
    [∀ p : auxiliaryPrimes B, NeZero p.val]
    (χ : BlockCandidateIndex M → ℝ) (hsize : ∀ p ∈ auxiliaryPrimes B, M < p) :
    finiteExpectation (primeDigitMass B) (maskedDigitCutError B L T H M τ C χ) =
      ∑ S : BlockPrimePatterns B M, categoricalProductMass univ
        (fun p : auxiliaryPrimes B => fun _ : Fin M => 1/(p.val : ℝ)) S *
          patternRootMean B L T H M τ C χ S := by
  exact masked_residue_disintegration hsize
    (fun S => blockCandidates B L T H M τ C (primePatternsSites S))
    (patternRootCutError B L T H M τ C χ)

theorem maskedDigitCutError_comparison {B L T H M : ℕ} {τ C : ℝ}
    [∀ p : auxiliaryPrimes B, NeZero p.val]
    (hB : 1 < B) (hM : M ≤ B^2) (χ : BlockCandidateIndex M → ℝ)
    (hsize : ∀ p ∈ auxiliaryPrimes B, M < p)
    (hcap : ∀ S R, |patternRootCutError B L T H M τ C χ S R| ≤ (B : ℝ)^10) :
    |finiteExpectation (primeDigitMass B) (maskedDigitCutError B L T H M τ C χ)-
      averagedConditionedRootError B L T H M τ C χ| ≤ 2/(B : ℝ) := by
  have hc := block_sites_auxiliary_comparison hB hM
    (patternRootMean B L T H M τ C χ) (C := 1) (by norm_num)
    (fun S => by simpa only [one_mul] using patternRootMean_abs_bound χ hsize hcap S)
  rw [block_sites_crt_mean M (auxiliaryPrimes B) (auxiliaryPrimes_prime B) hsize] at hc
  rw [← maskedDigitCutError_mean χ hsize,patternRootMean_transpose] at hc
  simpa only [mul_one] using hc

theorem masked_arithmetic_fluctuation_bound
    (hFord : FordUpperSieveInput) (hMertens : PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → 0 < M → M ≤ B^2 →
      (M : ℝ) ≤ Real.exp B → ∀ χ : BlockCandidateIndex M → ℝ,
      (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      arithmeticSquareMean B (fun u => maskedDigitCutError B L T H M τ C χ
        (arithmeticFirstDigits B u)) ≤
        K*(B : ℝ)^(-(7/200 : ℝ))+(B : ℝ)^10*conditionedRootError B+2/(B : ℝ) := by
  obtain ⟨K,hK,hbound⟩ := averagedConditionedRootError_bound hFord hMertens hL hτ hτsmall
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,candidate_root_error_cap hL hτ hτsmall,eventually_ge_atTop 2]
    with B hbound hcap hB
  intro C T H M hT hTs hM0 hM hMexp χ hχ
  let : ∀ p : auxiliaryPrimes B, NeZero p.val :=
    fun p => ⟨(auxiliaryPrimes_prime B p.val p.property).ne_zero⟩
  have hsize : ∀ p ∈ auxiliaryPrimes B, M < p := fun _ hp => (block_prime_twice_sites hB hM hp).1
  have hc := maskedDigitCutError_comparison (by omega : 1 < B) hM χ hsize
    (fun S R => hcap C T H M hM0 hM (primePatternsSites S) χ hχ
      (primeSiteTranspose _ (auxiliaryPrimes B) R))
  have he : arithmeticSquareMean B (fun u => maskedDigitCutError B L T H M τ C χ
      (arithmeticFirstDigits B u)) =
      finiteExpectation (primeDigitMass B) (maskedDigitCutError B L T H M τ C χ) := by
    exact (prime_square_crt_average B (fun r _ => maskedDigitCutError B L T H M τ C χ r)).trans
      (congrArg (finiteExpectation (primeDigitMass B))
        (funext (fun _ => finiteExpectation_const _ (primeDigitMass_sum B) _)))
  rw [he]
  have hi := hbound C T H M hT hTs hM0 hM hMexp χ hχ
  have hu := (le_abs_self _).trans hc
  linarith only [hi,hu]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ActualArithmeticFluctuation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs Classical
open scoped Topology

noncomputable def actualCandidateCutError (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (u : ℕ) : ℝ :=
  kernelCutNorm (fun i k => actualCandidateKernel B L T H M τ C χ u i k-
    latentCandidateKernel B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1))) χ i k)

theorem actualCandidateCutError_eq_masked {B L T H M u : ℕ} {τ C : ℝ}
    (hT : T ≤ auxiliaryCutoff B) (χ : BlockCandidateIndex M → ℝ)
    (hf : ¬ ForcedCandidateHit B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1))))
    (ha : ¬ ActualCoefficientException B L T H M τ C u)
    (hm : ¬ MaskedCoefficientException B L T H M τ C u) :
    actualCandidateCutError B L T H M τ C χ u =
      maskedDigitCutError B L T H M τ C χ (arithmeticFirstDigits B u) := by
  have hk := actualCandidateKernel_eq_masked hT χ
    (fun e he hw => hf ⟨e,he,hw⟩) ha hm
  unfold actualCandidateCutError
  rw [hk]
  unfold maskedDigitCutError patternRootCutError
  rw [residuePrimePatterns_arithmetic]
  have hs : primePatternsSites (arithmeticPrimePatterns B M u) =
      (fun i => coefficientPrimeSet B (u+(i.val+1))) :=
    funext (primePatternsSites_arithmetic B M u)
  rw [hs]
  have hd : arithmeticFirstDigits B u = (fun p : auxiliaryPrimes B => (u : ZMod p.val)) := by
    funext p
    let : NeZero p.val := ⟨(auxiliaryPrimes_prime B p.val p.property).ne_zero⟩
    exact primeDigits_first u
  rw [hd]

theorem actualCandidateCutError_pointwise {B L T H M u : ℕ} {τ C : ℝ}
    (hT : T ≤ auxiliaryCutoff B) (χ : BlockCandidateIndex M → ℝ)
    (hcap : actualCandidateCutError B L T H M τ C χ u ≤ (B : ℝ)^10) :
    actualCandidateCutError B L T H M τ C χ u ≤
      maskedDigitCutError B L T H M τ C χ (arithmeticFirstDigits B u)+
        (B : ℝ)^10 *
          ((if ForcedCandidateHit B L T H M τ C
            (fun i => coefficientPrimeSet B (u+(i.val+1))) then 1 else 0)+
           (if ActualCoefficientException B L T H M τ C u then 1 else 0)+
           (if MaskedCoefficientException B L T H M τ C u then 1 else 0)) := by
  have hg : 0 ≤ maskedDigitCutError B L T H M τ C χ (arithmeticFirstDigits B u) :=
    kernelCutNorm_nonneg _
  have hQ : 0 ≤ (B : ℝ)^10 := pow_nonneg (Nat.cast_nonneg B) _
  by_cases hf : ForcedCandidateHit B L T H M τ C
      (fun i => coefficientPrimeSet B (u+(i.val+1)))
  · simp only [hf,ite_true]
    split_ifs <;> nlinarith
  · by_cases ha : ActualCoefficientException B L T H M τ C u
    · simp only [hf,ha,ite_false,ite_true]
      split_ifs <;> nlinarith
    · by_cases hm : MaskedCoefficientException B L T H M τ C u
      · simp only [hf,ha,hm,ite_false,ite_true]
        nlinarith
      · rw [actualCandidateCutError_eq_masked hT χ hf ha hm]
        simp only [hf,ha,hm,ite_false,mul_zero,add_zero,le_refl]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ActualArithmeticMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs Classical
open scoped Topology

theorem actual_arithmetic_fluctuation_bound
    (hFord : FordUpperSieveInput) (hMertens : PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → T ≤ auxiliaryCutoff B →
      0 < M → M ≤ B^2 → (M : ℝ) ≤ Real.exp B →
      ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      arithmeticSquareMean B (actualCandidateCutError B L T H M τ C χ) ≤
        K*(B : ℝ)^(-(7/200 : ℝ))+(B : ℝ)^10*conditionedRootError B+
        coefficientRootError B+
        (B : ℝ)^10*(5*(M : ℝ)^3*(B : ℝ)^3/(Real.log 2*auxiliaryCutoff B))+4/(B : ℝ) := by
  obtain ⟨K,hK,hmask⟩ := masked_arithmetic_fluctuation_bound hFord hMertens hL hτ hτsmall
  refine ⟨K,hK,?_⟩
  filter_upwards [hmask,arithmetic_forced_cost hL hτ hτsmall,
    candidate_root_error_cap hL hτ hτsmall,blockCandidates_card hL hτ hτsmall,
    eventually_ge_atTop 2] with B hmask hforced hcap hcount hB
  intro C T H M hT hTs hTP hM0 hM hMexp χ hχ
  have hTe : (T : ℝ) ≤ Real.exp B := hTs.trans (Real.exp_le_exp.mpr (by
    have hBr := Nat.cast_nonneg (α := ℝ) B
    nlinarith))
  have hP : 0 < auxiliaryCutoff B := pow_pos (by omega) _
  have hsize : ∀ p ∈ auxiliaryPrimes B, M < p :=
    fun _ hp => (block_prime_twice_sites hB hM hp).1
  have hhalf : ∀ p ∈ auxiliaryPrimes B, 2*M ≤ p :=
    fun _ hp => (block_prime_twice_sites hB hM hp).2
  have hN : M^2*B^2 ≤ B^6 := by
    calc
      _ ≤ (B^2)^2*B^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM 2)
      _ = _ := by ring
  let fa := fun u => if ActualCoefficientException B L T H M τ C u then (1 : ℝ) else 0
  let fm := fun u => if MaskedCoefficientException B L T H M τ C u then (1 : ℝ) else 0
  let ff := fun u => if ForcedCandidateHit B L T H M τ C
    (fun i => coefficientPrimeSet B (u+(i.val+1))) then (1 : ℝ) else 0
  have ha := actual_coefficient_exception_bound hB hTe hMexp hP hTP
    (fun S => hcount C T H M S)
  have hm := masked_coefficient_exception_bound hB hTe hMexp hP hsize hhalf
    (fun S => hcount C T H M S)
  have hcoeff : (B : ℝ)^10*(arithmeticSquareMean B fa+arithmeticSquareMean B fm) ≤
      coefficientRootError B := coefficient_error_polynomial hB hN ha hm
  have hpoint u : actualCandidateCutError B L T H M τ C χ u ≤
      maskedDigitCutError B L T H M τ C χ (arithmeticFirstDigits B u)+
        (B : ℝ)^10*(ff u+fa u+fm u) := by
    apply actualCandidateCutError_pointwise hTP χ
    have hc : |actualCandidateCutError B L T H M τ C χ u| ≤ (B : ℝ)^10 :=
      hcap C T H M hM0 hM (fun i => coefficientPrimeSet B (u+(i.val+1))) χ hχ
        (primeSiteTranspose _ (auxiliaryPrimes B)
          (arithmeticCandidatePrimeFamily B _ (candidateArithmeticQuotient u)))
    exact (le_abs_self _).trans hc
  have he := arithmeticSquareMean_mono B hpoint
  rw [arithmeticSquareMean_add,arithmeticSquareMean_const_mul,
    arithmeticSquareMean_add,arithmeticSquareMean_add] at he
  have hfo := hforced C T H M hTe hMexp hM
  rw [arithmeticSquareMean_const_mul] at hfo
  have hma := hmask C T H M hT hTs hM0 hM hMexp χ hχ
  change (B : ℝ)^10*arithmeticSquareMean B ff ≤
    (B : ℝ)^10*(5*(M : ℝ)^3*(B : ℝ)^3/(Real.log 2*auxiliaryCutoff B))+2/(B : ℝ) at hfo
  calc
    _ ≤ arithmeticSquareMean B (fun u => maskedDigitCutError B L T H M τ C χ (arithmeticFirstDigits B u))+
        (B : ℝ)^10*arithmeticSquareMean B ff+
        (B : ℝ)^10*(arithmeticSquareMean B fa+arithmeticSquareMean B fm) := he.trans_eq (by ring)
    _ ≤ (K*(B : ℝ)^(-(7/200 : ℝ))+(B : ℝ)^10*conditionedRootError B+2/(B : ℝ))+
        ((B : ℝ)^10*(5*(M : ℝ)^3*(B : ℝ)^3/(Real.log 2*auxiliaryCutoff B))+2/(B : ℝ))+
        coefficientRootError B := add_le_add (add_le_add hma hfo) hcoeff
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ActualArithmeticLimit.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

noncomputable def arithmeticFluctuationError (K : ℝ) (B : ℕ) : ℝ :=
  K*(B : ℝ)^(-(7/200 : ℝ))+(B : ℝ)^10*conditionedRootError B+
    coefficientRootError B+10*(B : ℝ)^19/(auxiliaryCutoff B : ℝ)+4/(B : ℝ)

theorem arithmeticFluctuationError_tendsto (K : ℝ) :
    Tendsto (arithmeticFluctuationError K) atTop (𝓝 0) := by
  have hr := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7/200)).comp
    tendsto_natCast_atTop_atTop
  have hp := (polynomial_div_primeCutoff_tendsto_zero (k := 19) (by norm_num)).comp
    tendsto_natCast_atTop_atTop
  have hp' : Tendsto (fun B : ℕ => (B : ℝ)^19/(auxiliaryCutoff B : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,auxiliaryCutoff,Nat.cast_pow] using hp
  have hi : Tendsto (fun B : ℕ => 4/(B : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ((((hr.const_mul K).add conditionedRootError_weighted_tendsto).add
    coefficientRootError_tendsto).add (hp'.const_mul 10)).add hi
  simp only [mul_zero,add_zero] at ht
  convert ht using 1
  funext B
  unfold arithmeticFluctuationError
  simp only [Function.comp_def]
  ring

theorem forced_cost_polynomial {B M : ℕ} (hB : 2 ≤ B) (hM : M ≤ B^2) :
    (B : ℝ)^10*(5*(M : ℝ)^3*(B : ℝ)^3/(Real.log 2*auxiliaryCutoff B)) ≤
      10*(B : ℝ)^19/(auxiliaryCutoff B : ℝ) := by
  have hP : (0 : ℝ) < auxiliaryCutoff B := by
    exact_mod_cast (show 0 < auxiliaryCutoff B from pow_pos (by omega) _)
  have hMr : (M : ℝ) ≤ (B : ℝ)^2 := by exact_mod_cast hM
  have hlog : (1/2 : ℝ) ≤ Real.log 2 := by have h := Real.log_two_gt_d9; linarith
  have hinv : 1/(Real.log 2*auxiliaryCutoff B) ≤ 2/(auxiliaryCutoff B : ℝ) := by
    have hh : (auxiliaryCutoff B : ℝ)/2 ≤ Real.log 2*auxiliaryCutoff B := by nlinarith
    exact (one_div_le_one_div_of_le (by positivity) hh).trans_eq (by ring)
  calc
    _ = 5*(B : ℝ)^10*(M : ℝ)^3*(B : ℝ)^3*(1/(Real.log 2*auxiliaryCutoff B)) := by ring
    _ ≤ 5*(B : ℝ)^10*((B : ℝ)^2)^3*(B : ℝ)^3*(2/(auxiliaryCutoff B : ℝ)) := by gcongr
    _ = _ := by ring

theorem actual_arithmetic_fluctuation_decay
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ),
        0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → T ≤ auxiliaryCutoff B →
        0 < M → M ≤ B^2 → (M : ℝ) ≤ Real.exp B →
        ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
          arithmeticSquareMean B (actualCandidateCutError B L T H M τ C χ) ≤ E B := by
  obtain ⟨K,_,hbound⟩ := actual_arithmetic_fluctuation_bound hFord hMertens hL hτ hτsmall
  refine ⟨arithmeticFluctuationError K,arithmeticFluctuationError_tendsto K,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 2] with B hbound hB
  intro C T H M hT hTs hTP hM0 hM hMexp χ hχ
  exact (hbound C T H M hT hTs hTP hM0 hM hMexp χ hχ).trans
    (by unfold arithmeticFluctuationError; linarith only [forced_cost_polynomial hB hM])

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateArithmeticPeriod.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem affine_quotient_modEq_prime {a b c m m' n n' p : ℕ}
    (hp : p.Prime) (hsq : Squarefree (a*b))
    (he : a*b*m+b = c*n) (he' : a*b*m'+b = c*n')
    (hn : n ≡ n' [MOD p^2]) : p ∣ m ↔ p ∣ m' := by
  have hab : a*b*m ≡ a*b*m' [MOD p^2] :=
    Nat.ModEq.add_right_cancel' b (by simpa only [he,he'] using hn.mul_left c)
  by_cases hd : p ∣ a*b
  · have hdd : ¬ p^2 ∣ a*b := by
      simpa only [pow_two] using (Nat.squarefree_iff_prime_squarefree.mp hsq p hp)
    rw [← prime_square_product_iff hp hd hdd,← prime_square_product_iff hp hd hdd]
    exact hab.dvd_iff (dvd_refl _)
  · have h := hab.dvd_iff (dvd_pow_self p (by omega : 2 ≠ 0))
    have hna : ¬ p ∣ a := fun ha => hd (dvd_mul_of_dvd_left ha b)
    have hnb : ¬ p ∣ b := fun hb => hd (dvd_mul_of_dvd_right hb a)
    simpa only [hp.dvd_mul,hna,hnb,false_or] using h

theorem coefficientPrimeSet_modEq {B n m : ℕ}
    (h : n ≡ m [MOD auxiliarySquarePeriod B]) :
    coefficientPrimeSet B n = coefficientPrimeSet B m := by
  simpa only [prod_empty,Nat.div_one] using
    coefficientPrimeSet_quotient_modEq (A := ∅) h (empty_subset _) (one_dvd n) (one_dvd m)

theorem blockPrimeSites_modEq {B M u v : ℕ}
    (h : u ≡ v [MOD auxiliarySquarePeriod B]) :
    (fun i : Fin M => coefficientPrimeSet B (u+(i.val+1))) =
      (fun i : Fin M => coefficientPrimeSet B (v+(i.val+1))) := by
  funext i
  exact coefficientPrimeSet_modEq (h.add_right _)

theorem candidateLowHigh_squarefree {B L T H M : ℕ} {τ C : ℝ}
    {S : Fin M → Finset ℕ} (hS : ∀ i, S i ⊆ auxiliaryPrimes B)
    {e : BlockCandidateIndex M} (he : e ∈ blockCandidates B L T H M τ C S) :
    Squarefree (candidateHigh e*candidateLow e) := by
  obtain ⟨hs,ha⟩ := mem_blockCandidates.mp he
  have hlow := (mem_endpointSplits.mp hs.1).1.trans (hS e.1.1)
  have hhigh := (mem_endpointSplits.mp hs.2).1.trans (hS e.1.2)
  apply (Nat.squarefree_mul ha.2.2.2.2.2.1.symm).mpr
  exact ⟨primeProduct_squarefree _ (fun p hp => auxiliaryPrimes_prime B p (hhigh hp)),
    primeProduct_squarefree _ (fun p hp => auxiliaryPrimes_prime B p (hlow hp))⟩

theorem candidateArithmeticQuotient_modEq {B L T H M u v : ℕ} {τ C : ℝ}
    (hT : T ≤ auxiliaryCutoff B) (h : u ≡ v [MOD auxiliarySquarePeriod B])
    {e : BlockCandidateIndex M}
    (he : e ∈ blockCandidates B L T H M τ C
      (fun i => coefficientPrimeSet B (u+(i.val+1)))) :
    coefficientPrimeSet B (candidateArithmeticQuotient u e) =
      coefficientPrimeSet B (candidateArithmeticQuotient v e) := by
  have hs := blockPrimeSites_modEq (M := M) h
  have he' := he
  rw [hs] at he'
  have hsq := candidateLowHigh_squarefree (fun _ => filter_subset _ _) he
  have heq := candidateArithmeticQuotient_equation hT he
  have heq' := candidateArithmeticQuotient_equation hT he'
  ext p
  by_cases hp : p ∈ auxiliaryPrimes B
  · have hprime := auxiliaryPrimes_prime B p hp
    have hn := (h.add_right (e.1.1.val+1)).of_dvd (auxiliarySquare_dvd_period hp)
    simp only [coefficientPrimeSet,mem_filter,hp,true_and]
    exact affine_quotient_modEq_prime hprime hsq heq heq' hn
  · simp [coefficientPrimeSet,hp]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationWeightBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem amplificationScalarWeight_bounds (B j : ℕ) (T : ℝ) (c b a : ℕ) :
    0 ≤ amplificationScalarWeight B j T c b a ∧
      amplificationScalarWeight B j T c b a ≤ coefficientScale B := by
  unfold amplificationScalarWeight
  split_ifs
  · have h1 := amplificationBump_bounds (Real.log c/B)
    have h2 := amplificationBump_bounds (a/(T*c))
    have h3 := amplificationBump_bounds (b/(T*c))
    have hprod : 0 ≤ amplificationBump (Real.log c/B)*amplificationBump (a/(T*c))*
        amplificationBump (b/(T*c)) := mul_nonneg (mul_nonneg h1.1 h2.1) h3.1
    have hprod1 : amplificationBump (Real.log c/B)*amplificationBump (a/(T*c))*
        amplificationBump (b/(T*c)) ≤ 1 := by
      calc
        _ ≤ (1 : ℝ)*1*1 := mul_le_mul (mul_le_mul h1.2 h2.2 h2.1 (by norm_num))
          h3.2 h3.1 (by norm_num)
        _ = _ := by norm_num
    exact ⟨mul_nonneg (coefficientWeight_nonneg B c) hprod,
      (mul_le_of_le_one_right (coefficientWeight_nonneg B c) hprod1).trans
        (coefficientWeight_le_scale B c)⟩
  · exact ⟨le_rfl,coefficientScale_nonneg B⟩

open Classical in
theorem amplificationScalarWeight_sum_le (B : ℕ) {j : ℕ} (hj : 0 < j)
    (T : ℝ) (V a b : ℕ) :
    (∑ c ∈ Ioc 0 V, amplificationScalarWeight B j T c b a) ≤ coefficientScale B := by
  let C := (Ioc 0 V).filter (fun c => a = b+j*c)
  have hcard : C.card ≤ 1 := by
    apply card_le_one.mpr
    intro c hc d hd
    have hc' := (mem_filter.mp hc).2
    have hd' := (mem_filter.mp hd).2
    exact Nat.mul_left_cancel hj (Nat.add_left_cancel (hc'.symm.trans hd'))
  calc
    _ = ∑ c ∈ C, amplificationScalarWeight B j T c b a := by
      symm
      apply sum_subset (filter_subset _ _)
      intro c hc hnot
      have hrel : a ≠ b+j*c := by
        intro he
        exact hnot (mem_filter.mpr ⟨hc,he⟩)
      simp [amplificationScalarWeight,hrel]
    _ ≤ ∑ _c ∈ C, coefficientScale B :=
      sum_le_sum (fun c _ => (amplificationScalarWeight_bounds B j T c b a).2)
    _ = (C.card : ℝ)*coefficientScale B := by simp
    _ ≤ (1 : ℝ)*coefficientScale B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (coefficientScale_nonneg B)
    _ = _ := one_mul _

open Classical in
noncomputable def amplificationProductWeight (B j : ℕ) (T : ℝ) (V a b : ℕ) : ℝ :=
  B*∑ c ∈ Ioc 0 V, amplificationScalarWeight B j T c b a

theorem amplificationProductWeight_bounds (B : ℕ) {j : ℕ} (hj : 0 < j)
    (T : ℝ) (V a b : ℕ) :
    0 ≤ amplificationProductWeight B j T V a b ∧
      amplificationProductWeight B j T V a b ≤ (B : ℝ)*coefficientScale B := by
  unfold amplificationProductWeight
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (sum_nonneg
    (fun c _ => (amplificationScalarWeight_bounds B j T c b a).1)),
    mul_le_mul_of_nonneg_left (amplificationScalarWeight_sum_le B hj T V a b) (Nat.cast_nonneg _)⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/DyadicBoxRegularity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem dyadic_tensor_box_conditions {B : ℕ} (hB : 30 ≤ B) {T : ℝ}
    (hT : 1 ≤ T) (hlog : Real.log T ≤ (B : ℝ)/10) {k : ℤ}
    (hk : k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T)) :
    let N := Real.exp ((k : ℝ)*Real.log 2)
    1 ≤ N ∧ 1 ≤ N/T ∧ Real.exp ((1/2 : ℝ)*B) ≤ 3*N ∧
      Real.exp ((1/2 : ℝ)*B) ≤ 3*(N/T) ∧
      (17/4 : ℝ)*N ≤ Real.exp ((16/5 : ℝ)*B) := by
  dsimp only
  have hBr : (30 : ℝ) ≤ B := by exact_mod_cast hB
  have hwin := (dyadic_scale_window hB hT hlog).2.1 k hk
  have hmin : Real.exp ((9/10 : ℝ)*B) ≤ Real.exp ((k : ℝ)*Real.log 2) :=
    Real.exp_le_exp.mpr hwin.1.1
  have hmax : Real.exp ((k : ℝ)*Real.log 2) ≤ Real.exp ((5/2 : ℝ)*B) :=
    Real.exp_le_exp.mpr hwin.1.2
  have hdiv : Real.exp ((9/10 : ℝ)*B) ≤ Real.exp ((k : ℝ)*Real.log 2)/T := by
    have he := Real.exp_le_exp.mpr hwin.2.1
    rwa [Real.exp_log (div_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one hT))] at he
  have hone : 1 ≤ Real.exp ((9/10 : ℝ)*B) := Real.one_le_exp_iff.mpr (by linarith)
  have hmid : Real.exp ((1/2 : ℝ)*B) ≤ Real.exp ((9/10 : ℝ)*B) :=
    Real.exp_le_exp.mpr (by linarith)
  have hfactor : (17/4 : ℝ) ≤ Real.exp ((7/10 : ℝ)*B) := by
    have hh := Real.add_one_le_exp ((7/10 : ℝ)*B)
    linarith
  refine ⟨hone.trans hmin,hone.trans hdiv,by linarith,by linarith,?_⟩
  calc
    _ ≤ Real.exp ((7/10 : ℝ)*B)*Real.exp ((5/2 : ℝ)*B) :=
      mul_le_mul hfactor hmax (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

open Classical in

theorem dyadicBox_signed_regularity_loss
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, ∀ τ : ℝ, 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ T : ℝ, 1 ≤ T → Real.log T ≤ (B : ℝ)/10 →
          ∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
          ∀ (C : ℝ) (j : ℕ), 0 ≤ C → j ≠ 0 →
          ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
          (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
          let N := Real.exp ((k : ℝ)*Real.log 2)
          signedLocalRegularityError B L j τ C
            (Ico (tensorIntervalLower N) (tensorIntervalUpper N))
            (Ico (tensorIntervalLower (N/T)) (tensorIntervalUpper (N/T))) g h
            (fun a b c => amplificationBoxWeight B (Real.log (N/T)/B)
              (a/N) (b/N) (c/(N/T))) ≤
            K/((B : ℝ)*T)*singularFactor 24 j*(ε B+Real.exp (-(1/10 : ℝ)*C)) := by
  obtain ⟨K,hK,hbox⟩ := tensorBox_signed_regularity_loss hFord hM
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hbox⟩ := hbox L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hbox,eventually_ge_atTop 30] with B hb hB
  intro T hT hlog k hk C j hC hj g h hg hh
  have hs := dyadic_tensor_box_conditions hB hT hlog hk
  dsimp only at hs ⊢
  apply hb C _ T j hC hs.1 (lt_of_lt_of_le zero_lt_one hT) hs.2.1 hj
    hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 g h hg hh
  intro a _ b _ c _
  unfold amplificationBoxWeight
  have h1 := amplificationBump_bounds
    (Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B+
      Real.log (c/(Real.exp ((k : ℝ)*Real.log 2)/T))/B)
  have h2 := amplificationSpatialProfile_bounds (a/Real.exp ((k : ℝ)*Real.log 2))
    (b/Real.exp ((k : ℝ)*Real.log 2)) (c/(Real.exp ((k : ℝ)*Real.log 2)/T))
  rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
  exact (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (mul_one 1)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationRegularityIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
noncomputable def discardedAmplificationTerm (B L j : ℕ) (τ C T : ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (c b a : ℕ) : ℝ :=
  if coefficientTripleRegular B L τ C a b c then 0 else
    |(B : ℝ)*amplificationArithmeticTerm B j T g h c b a|

open Classical in
noncomputable def discardedAmplificationBoxTerm (B L j : ℕ) (τ C T N : ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (c b a : ℕ) : ℝ :=
  if coefficientTripleRegular B L τ C a b c then 0 else
    |(B : ℝ)*amplificationBoxTerm B j T N g h c b a|

open Classical in
theorem discardedAmplificationBoxTerm_eq (B L j : ℕ) (τ C : ℝ) {T N : ℝ}
    (hT : 0 < T) (hN : 0 < N) (g h : (auxiliaryPrimes B → Bool) → ℝ) (c b a : ℕ) :
    discardedAmplificationBoxTerm B L j τ C T N g h c b a =
      discardedAmplificationTerm B L j τ C T g h c b a*dyadicPartitionWeight (c/(N/T)) := by
  unfold discardedAmplificationBoxTerm discardedAmplificationTerm
  rw [amplificationBoxTerm_eq B j hT hN]
  by_cases hr : coefficientTripleRegular B L τ C a b c
  · simp only [hr,ite_true,zero_mul]
  · simp only [hr,ite_false]
    rw [← mul_assoc,abs_mul,abs_of_nonneg (dyadicPartitionWeight_bounds _).1]

open Classical in
theorem discardedAmplificationBoxTerm_support (B L j : ℕ) (τ C : ℝ) {T N : ℝ}
    (hT : 0 < T) (hN : 0 < N) (g h : (auxiliaryPrimes B → Bool) → ℝ) (c b a : ℕ)
    (hn : discardedAmplificationBoxTerm B L j τ C T N g h c b a ≠ 0) :
    c ∈ Ioc ⌊(1/4 : ℝ)*(N/T)⌋₊ ⌊(17/4 : ℝ)*(N/T)⌋₊ ∧
    b ∈ Ioc ⌊(1/4 : ℝ)*N⌋₊ ⌊(17/4 : ℝ)*N⌋₊ ∧
    a ∈ Ioc ⌊(1/4 : ℝ)*N⌋₊ ⌊(17/4 : ℝ)*N⌋₊ := by
  apply amplificationBoxTerm_support B j hT hN g h
  intro hz
  exact hn (by simp [discardedAmplificationBoxTerm,hz])

open Classical in
theorem discardedAmplificationBox_sum (B L j : ℕ) (τ C T N : ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    (∑ c ∈ Ioc ⌊(1/4 : ℝ)*(N/T)⌋₊ ⌊(17/4 : ℝ)*(N/T)⌋₊,
      ∑ b ∈ Ioc ⌊(1/4 : ℝ)*N⌋₊ ⌊(17/4 : ℝ)*N⌋₊,
      ∑ a ∈ Ioc ⌊(1/4 : ℝ)*N⌋₊ ⌊(17/4 : ℝ)*N⌋₊,
        discardedAmplificationBoxTerm B L j τ C T N g h c b a) =
    signedLocalRegularityError B L j τ C
      (Ico (tensorIntervalLower N) (tensorIntervalUpper N))
      (Ico (tensorIntervalLower (N/T)) (tensorIntervalUpper (N/T))) g h
      (fun a b c => amplificationBoxWeight B (Real.log (N/T)/B)
        (a/N) (b/N) (c/(N/T))) := by
  have hi (a b : ℕ) : Ico (a+1) (b+1) = Ioc a b := by
    ext n
    simp only [mem_Ico,mem_Ioc]
    omega
  unfold signedLocalRegularityError
  simp only [tensorIntervalLower,tensorIntervalUpper,hi]
  rw [sum_comm]
  simp_rw [sum_comm (s := Ioc ⌊(1/4 : ℝ)*(N/T)⌋₊ ⌊(17/4 : ℝ)*(N/T)⌋₊)
    (t := Ioc ⌊(1/4 : ℝ)*N⌋₊ ⌊(17/4 : ℝ)*N⌋₊)]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  unfold discardedAmplificationBoxTerm amplificationBoxTerm
  by_cases hr : coefficientTripleRegular B L τ C a b c
  · rw [ite_eq_left hr,ite_eq_right (show ¬ (a = b+j*c ∧
        ¬ coefficientTripleRegular B L τ C a b c) from fun hh => hh.2 hr)]
  · rw [ite_eq_right hr]
    by_cases he : a = b+j*c
    · rw [ite_eq_left he,ite_eq_left ⟨he,hr⟩]
      congr 1
      ring
    · rw [ite_eq_right he,ite_eq_right (fun hh => he hh.1)]
      simp only [mul_zero,abs_zero]

open Classical in
theorem discarded_amplification_dyadic_identity {B : ℕ} (hB : 30 ≤ B) {T : ℝ}
    (hT : 1 ≤ T) (hlogT : Real.log T ≤ (B : ℝ)/10) (L j U V : ℕ) (τ C : ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (hU : ∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
      ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U)
    (hV : ∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
      ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊ ≤ V) :
    (∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
      discardedAmplificationTerm B L j τ C T g h c b a) =
    ∑ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
      signedLocalRegularityError B L j τ C
        (Ico (tensorIntervalLower (Real.exp ((k : ℝ)*Real.log 2)))
          (tensorIntervalUpper (Real.exp ((k : ℝ)*Real.log 2))))
        (Ico (tensorIntervalLower (Real.exp ((k : ℝ)*Real.log 2)/T))
          (tensorIntervalUpper (Real.exp ((k : ℝ)*Real.log 2)/T))) g h
        (fun a b c => amplificationBoxWeight B (Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B)
          (a/Real.exp ((k : ℝ)*Real.log 2)) (b/Real.exp ((k : ℝ)*Real.log 2))
          (c/(Real.exp ((k : ℝ)*Real.log 2)/T))) := by
  have hTpos := lt_of_lt_of_le zero_lt_one hT
  let S := dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T)
  obtain ⟨hLU,_,hbracket⟩ := dyadic_scale_window hB hT hlogT
  symm
  simp_rw [← discardedAmplificationBox_sum]
  change (∑ k ∈ S, ∑ c ∈ _, ∑ b ∈ _, ∑ a ∈ _,
    discardedAmplificationBoxTerm B L j τ C T (Real.exp ((k : ℝ)*Real.log 2)) g h c b a) = _
  calc
    _ = ∑ k ∈ S, ∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
        discardedAmplificationBoxTerm B L j τ C T (Real.exp ((k : ℝ)*Real.log 2)) g h c b a := by
      apply sum_congr rfl
      intro k hk
      apply finite_triple_sum_extend
      · intro n hn
        obtain ⟨hnl,hnu⟩ := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hnl,hnu.trans (hU k hk)⟩
      · intro n hn
        obtain ⟨hnl,hnu⟩ := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hnl,hnu.trans (hV k hk)⟩
      · exact discardedAmplificationBoxTerm_support B L j τ C hTpos (Real.exp_pos _) g h
    _ = ∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
        ∑ k ∈ S, discardedAmplificationBoxTerm B L j τ C T
          (Real.exp ((k : ℝ)*Real.log 2)) g h c b a :=
      sum_triple_interchange S (Ioc 0 U) (Ioc 0 V) _
    _ = _ := by
      apply sum_congr rfl
      intro c hc
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      simp_rw [discardedAmplificationBoxTerm_eq B L j τ C hTpos (Real.exp_pos _) g h c b a,
        div_div_eq_mul_div]
      rw [← mul_sum]
      by_cases he : discardedAmplificationTerm B L j τ C T g h c b a = 0
      · simp [he]
      · have harith : amplificationArithmeticTerm B j T g h c b a ≠ 0 := by
          intro hz
          exact he (by simp [discardedAmplificationTerm,hz])
        have hBp : 0 < B := lt_of_lt_of_le (by norm_num) hB
        obtain ⟨hlo,hhi⟩ := amplificationArithmeticTerm_log_support hBp j T g h c b a harith
        have hcp : (0 : ℝ) < c := by exact_mod_cast (mem_Ioc.mp hc).1
        obtain ⟨hcl,hcu⟩ := hbracket c hcp hlo hhi
        rw [geometric_dyadic_partition hLU (c*T) hcl hcu,mul_one]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationRegularityLoss.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem dyadicBoxIndices_card_bound {B : ℕ} (hB : 30 ≤ B) {T : ℝ}
    (hT : 1 ≤ T) (hlog : Real.log T ≤ (B : ℝ)/10) :
    ((dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T)).card : ℝ) ≤ 5*B := by
  have hBr : (30 : ℝ) ≤ B := by exact_mod_cast hB
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnon : 0 ≤ (2*(B : ℝ)+Real.log T)/Real.log 2 :=
    div_nonneg (by linarith [Real.log_nonneg hT]) (by linarith)
  have hceil := Nat.ceil_lt_add_one hnon
  have hfrac : (2*(B : ℝ)+Real.log T)/Real.log 2 ≤ (21/5 : ℝ)*B := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith
  have hU : (dyadicBoxUpper B T : ℝ) ≤ 5*B := by
    simp only [dyadicBoxUpper,Nat.cast_add,Nat.cast_one]
    linarith
  have hcard : (dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T)).card ≤
      dyadicBoxUpper B T := by
    unfold dyadicBoxIndices
    exact card_image_le.trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  exact (by exact_mod_cast hcard :
    ((dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T)).card : ℝ) ≤
      dyadicBoxUpper B T).trans hU

open Classical in

theorem amplification_signed_regularity_loss
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, ∀ τ : ℝ, 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ T : ℝ, 1 ≤ T → Real.log T ≤ (B : ℝ)/10 →
          ∀ (C : ℝ) (j U V : ℕ), 0 ≤ C → j ≠ 0 →
          (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
            ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U) →
          (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
            ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊ ≤ V) →
          ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
          (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
          (∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
            discardedAmplificationTerm B L j τ C T g h c b a) ≤
            K/T*singularFactor 24 j*(ε B+Real.exp (-(1/10 : ℝ)*C)) := by
  obtain ⟨K,hK,hbox⟩ := dyadicBox_signed_regularity_loss hFord hM
  refine ⟨5*K,by positivity,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hbox⟩ := hbox L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hbox,eventually_ge_atTop 30] with B hb hB
  intro T hT hlog C j U V hC hj hU hV g h hg hh
  rw [discarded_amplification_dyadic_identity hB hT hlog L j U V τ C g h hU hV]
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hA0 : 0 ≤ K/((B : ℝ)*T)*singularFactor 24 j*
      (ε B+Real.exp (-(1/10 : ℝ)*C)) := by
    apply mul_nonneg
    · exact mul_nonneg (by positivity)
        (zero_le_one.trans (singularFactor_one_le (by norm_num) j))
    · exact add_nonneg (hε0 B) (Real.exp_pos _).le
  calc
    _ ≤ ∑ _k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
        K/((B : ℝ)*T)*singularFactor 24 j*(ε B+Real.exp (-(1/10 : ℝ)*C)) := by
      apply sum_le_sum
      intro k hk
      exact hb T hT hlog k hk C j hC hj g h hg hh
    _ = ((dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T)).card : ℝ)*
        (K/((B : ℝ)*T)*singularFactor 24 j*(ε B+Real.exp (-(1/10 : ℝ)*C))) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ (5*(B : ℝ))*(K/((B : ℝ)*T)*singularFactor 24 j*
        (ε B+Real.exp (-(1/10 : ℝ)*C))) :=
      mul_le_mul_of_nonneg_right (dyadicBoxIndices_card_bound hB hT hlog) hA0
    _ = _ := by field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/PrincipalBinRestriction.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

noncomputable def coprimePrimeWeight (P : Finset ℕ) (t : ℕ → ℝ) (q : ℕ) : ArithmeticFunction ℝ :=
  finitePrimeWeight (P ∪ q.primeFactors) (fun p => if p ∈ q.primeFactors then 0 else t p)

theorem coprimePrimeWeight_eq (P : Finset ℕ) (t : ℕ → ℝ) {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    coprimePrimeWeight P t q n = if n.Coprime q then finitePrimeWeight P t n else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [coprimePrimeWeight]
  unfold coprimePrimeWeight
  simp only [finitePrimeWeight,ArithmeticFunction.coe_mk,hn,ite_false]
  by_cases hc : n.Coprime q
  · rw [ite_eq_left hc]
    have hd p (hp : p ∈ q.primeFactors) : ¬p ∣ n := by
      intro hpn
      have hpp := Nat.mem_primeFactors.mp hp
      exact hpp.1.ne_one (Nat.eq_one_of_dvd_coprimes hc hpn hpp.2.1)
    rw [prod_union_eq_left (fun p hp _ => by simp [hd p hp])]
    apply prod_congr rfl
    intro p _
    by_cases hp : p ∈ q.primeFactors
    · simp [hd p hp]
    · simp [hp]
  · rw [ite_eq_right hc]
    obtain ⟨p,hp,hpn,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpQ : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpq,hq⟩
    exact prod_eq_zero (mem_union_right P hpQ) (by simp [hpn,hpQ])

theorem principal_twistedWeightedBinAverage {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (P : Finset ℕ) (t : ℕ → ℝ)
    {q : ℕ} [NeZero q] (H z : ℝ) :
    twistedWeightedBinAverage E ζ μ (finitePrimeWeight P t) (1 : DirichletCharacter ℂ q) H z =
      weightedBinAverage E ζ μ (coprimePrimeWeight P t q) H z := by
  unfold twistedWeightedBinAverage weightedBinAverage
  congr 1
  apply sum_congr rfl
  intro n _
  rw [coprimePrimeWeight_eq P t (NeZero.ne q)]
  by_cases hc : n.Coprime q
  · rw [ite_eq_left hc,MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hc),mul_one]
  · rw [ite_eq_right hc,MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime n q).mp h))]
    simp

theorem principal_weightedBinAverage_short
    (hMR : RealShortIntervalInput) (hBill : FiniteBinDistributionInput)
    {J : ℕ} (hJ : 2 ≤ J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (P : ℕ → Finset ℕ) (hP : ∀ B p, p ∈ P B → p.Prime)
    (t : ℕ → ℕ → ℝ) (ht : ∀ B p, p ∈ P B → 0 ≤ t B p ∧ t B p ≤ 1)
    {q : ℕ} [NeZero q] (A scale H : ℕ → ℝ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∃ μ : ℂ, ‖μ‖ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖twistedWeightedBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (finitePrimeWeight (P B) (t B)) (1 : DirichletCharacter ℂ q) (H B) z‖^2) < ε := by
  have hp B p (h : p ∈ P B ∪ q.primeFactors) : p.Prime := by
    rcases mem_union.mp h with h | h
    · exact hP B p h
    · exact (Nat.mem_primeFactors.mp h).1
  have hb B p (h : p ∈ P B ∪ q.primeFactors) :
      0 ≤ (if p ∈ q.primeFactors then 0 else t B p) ∧ (if p ∈ q.primeFactors then 0 else t B p) ≤ (1 : ℝ) := by
    by_cases hh : p ∈ q.primeFactors
    · simp [hh]
    · simpa only [ite_eq_right hh] using ht B p ((mem_union.mp h).resolve_right hh)
  obtain ⟨μ,hμ,hbound⟩ := finitePrimeWeight_short_averages hMR hBill hJ ζ hζ
    (fun B => P B ∪ q.primeFactors) hp (fun B p => if p ∈ q.primeFactors then 0 else t B p) hb
    A scale H hA hscale hH
  refine ⟨μ,hμ,?_⟩
  simpa only [principal_twistedWeightedBinAverage,coprimePrimeWeight] using hbound

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FairAverageContraction.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem finite_probability_square_le {A : Type*} [Fintype A]
    (w f : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    (∑ a, w a*f a)^2 ≤ ∑ a, w a*(f a)^2 := by
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset A)
    (f := w) (g := fun a => w a*(f a)^2) (r := fun a => w a*f a)
    (fun a _ => hw a) (fun a _ => mul_nonneg (hw a) (sq_nonneg (f a)))
    (fun a _ => by ring_nf; exact le_rfl)
  simpa only [hs,one_mul] using hh

theorem fairSplitAverage_square_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Bool) (f : (ι → Bool) → ℝ) :
    (fairSplitAverage x f)^2 ≤ fairSplitAverage x (fun y => (f y)^2) :=
  finite_probability_square_le (fairRetentionMass x) f
    (fairRetentionMass_nonneg x) (fairRetentionMass_sum x)

theorem fairSplitAverage_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Bool) (f g : (ι → Bool) → ℝ) :
    fairSplitAverage x f-fairSplitAverage x g = fairSplitAverage x (fun y => f y-g y) := by
  simp only [fairSplitAverage,mul_sub,sum_sub_distrib]

theorem fairSplitAverage_square_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (f g : (ι → Bool) → ℝ) :
    (∑ x, bernoulliSiteMass q x*(fairSplitAverage x f-fairSplitAverage x g)^2) ≤
      ∑ y, bernoulliSiteMass (fun i => q i/2) y*(f y-g y)^2 := by
  simp_rw [fairSplitAverage_sub]
  calc
    _ ≤ ∑ x, bernoulliSiteMass q x*fairSplitAverage x (fun y => (f y-g y)^2) :=
      sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (fairSplitAverage_square_le x _) (bernoulliSiteMass_nonneg q hq x))
    _ = _ := fairSplitAverage_marginal q _

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CoarseFeatureAverage.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def coarseLogTest {m : ℕ} (d : Fin m) (s : ℝ) : ℝ :=
  if s ∈ Set.Ioc (channelLower m d) (channelUpper m d) then 1/channelMesh m else 0

theorem primeCoarseFeature_eq_average {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (d : Fin m) (x : auxiliaryPrimes B → Bool) :
    primeCoarseFeature m B d x = fairSplitAverage x (fun y =>
      coarseLogTest d (Real.log (retainedPrimeProduct (auxiliaryPrimes B) y)/B)) := by
  have hk := channelBlockCount_pos hm hB
  unfold primeCoarseFeature primeGroupedTransition partialFairPrimeTransition optionCellMass
  simp_rw [logarithmicCell_eq_some B _ _ (groupedCells_disjoint hm hk)]
  rw [sum_comm]
  unfold fairSplitAverage
  rw [sum_div]
  apply sum_congr rfl
  intro y _
  have he := groupedCell_indicator_sum hm hk d
    (Real.log (retainedPrimeProduct (auxiliaryPrimes B) y)/B)
  have hs : (∑ r : Fin (channelBlockCount m B),
      if Real.log (retainedPrimeProduct (auxiliaryPrimes B) y)/B ∈
        Set.Ioc (groupedLower m (channelBlockCount m B) (d,r))
          (groupedUpper m (channelBlockCount m B) (d,r))
      then fairRetentionMass x y else 0) = fairRetentionMass x y*
      (∑ r : Fin (channelBlockCount m B),
        if Real.log (retainedPrimeProduct (auxiliaryPrimes B) y)/B ∈
          Set.Ioc (groupedLower m (channelBlockCount m B) (d,r))
            (groupedUpper m (channelBlockCount m B) (d,r)) then (1 : ℝ) else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    split_ifs <;> simp
  rw [hs,he]
  unfold coarseLogTest
  split_ifs <;> simp_all only [ite_true,ite_false,mul_one,mul_zero,zero_mul,div_eq_mul_inv,one_mul]

theorem primeCoarseFeature_average_error {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (d : Fin m) (q : ℝ → ℝ) :
    (∑ x, fullPrimeMass (auxiliaryPrimes B) x*
      (primeCoarseFeature m B d x-fairSplitAverage x (fun y =>
        q (Real.log (retainedPrimeProduct (auxiliaryPrimes B) y)/B)))^2) ≤
      ∑ y, bernoulliSiteMass (fun p : auxiliaryPrimes B => 1/(2*(p.val : ℝ))) y*
        (coarseLogTest d (Real.log (retainedPrimeProduct (auxiliaryPrimes B) y)/B)-
          q (Real.log (retainedPrimeProduct (auxiliaryPrimes B) y)/B))^2 := by
  simp_rw [primeCoarseFeature_eq_average hm hB]
  have hq : ∀ p : auxiliaryPrimes B, 0 ≤ 1/(p.val : ℝ) ∧ 1/(p.val : ℝ) ≤ 1 := by
    intro p
    have hp := (auxiliaryPrimes_prime B p.val p.property).two_le
    constructor
    · positivity
    · exact (div_le_one (by exact_mod_cast (show 0 < p.val by omega))).mpr (by exact_mod_cast (show 1 ≤ p.val by omega))
  convert fairSplitAverage_square_error (fun p : auxiliaryPrimes B => 1/(p.val : ℝ)) hq
    (fun y => coarseLogTest d (Real.log (retainedPrimeProduct (auxiliaryPrimes B) y)/B))
    (fun y => q (Real.log (retainedPrimeProduct (auxiliaryPrimes B) y)/B)) using 1
  · rfl
  · congr 1
    funext y
    congr 1
    unfold bernoulliSiteMass
    congr 1
    funext p
    congr 1
    ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CoarseFeaturePolynomial.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem primeHalfLogInterval_upper
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      ∀ a b : ℝ, 1/4 ≤ a → a ≤ b → b ≤ 16/5 →
      (∑ y : auxiliaryPrimes B → Bool,
        if Real.log (retainedPrimeProduct (auxiliaryPrimes B) y)/B ∈ Set.Ioc a b then
          bernoulliSiteMass (fun p : auxiliaryPrimes B => 1/(2*(p.val : ℝ))) y else 0) ≤
        M*(b-a)+C*(B : ℝ)^(-(80 : ℝ)) := by
  obtain ⟨M,C,hM0,hC,hb⟩ := primeSite_interval_upper hSD hSW hM hMP (Or.inr rfl)
  refine ⟨M,C,hM0,hC,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with B hb hB
  intro a b ha hab hb'
  have hq : ((1 : ℕ) : ℝ) ≤ (B : ℝ)^(100 : ℝ) := by
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hB : (1 : ℝ) ≤ (B : ℝ)) (by norm_num : (0 : ℝ) ≤ 100)
  have hh := hb a b ha hab hb' 1 hq 1
  have hr (n : ℕ) : (n : ZMod 1) = ((1 : (ZMod 1)ˣ) : ZMod 1) := Subsingleton.elim _ _
  simpa only [hr,and_true,Nat.totient_one,Nat.cast_one,div_one,div_div] using hh

theorem coarseFeature_polynomial_error {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (d : Fin m) {δ η M C : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1/8)
    (P : Polynomial ℝ)
    (hP : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |P.eval t-logIntervalRamp (channelLower m d) (channelUpper m d) δ t/channelMesh m| ≤ η)
    (hbound : ∀ a b : ℝ, 1/4 ≤ a → a ≤ b → b ≤ 16/5 →
      (∑ y : auxiliaryPrimes B → Bool,
        if Real.log (retainedPrimeProduct (auxiliaryPrimes B) y)/B ∈ Set.Ioc a b then
          bernoulliSiteMass (fun p : auxiliaryPrimes B => 1/(2*(p.val : ℝ))) y else 0) ≤
        M*(b-a)+C*(B : ℝ)^(-(80 : ℝ))) :
    (∑ x, fullPrimeMass (auxiliaryPrimes B) x*
      (primeCoarseFeature m B d x-
        ∑ v ∈ range (P.natDegree+1), P.coeff v*primeLaplaceFeature (auxiliaryPrimes B) B v x)^2) ≤
      4*M*δ/(channelMesh m)^2+4*C/(channelMesh m)^2*(B : ℝ)^(-(80 : ℝ))+2*η^2 := by
  let a := channelLower m d
  let b := channelUpper m d
  let D := channelMesh m
  let w := bernoulliSiteMass (fun p : auxiliaryPrimes B => 1/(2*(p.val : ℝ)))
  let s := fun y : auxiliaryPrimes B → Bool => Real.log (retainedPrimeProduct (auxiliaryPrimes B) y)/B
  have hD : 0 < D := channelMesh_pos hm
  have hab : a ≤ b := by have he := channel_width m d; dsimp [a,b]; linarith
  have ha : 1/2 ≤ a := channelLower_ge m d
  have hb : b ≤ 3 := channelUpper_le hm d
  have hw (y : auxiliaryPrimes B → Bool) : 0 ≤ w y := by
    apply bernoulliSiteMass_nonneg
    intro p
    have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast (auxiliaryPrimes_prime B p.val p.property).one_lt.le
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  have he₁ := hbound (a-δ) a (by linarith) (by linarith) (by linarith)
  have he₂ := hbound b (b+δ) (by linarith) (by linarith) (by linarith)
  have hi := primeCoarseFeature_average_error hm hB d (fun s => P.eval (Real.exp (-s)))
  simp_rw [fairSplitAverage_polynomial (auxiliaryPrimes B) (auxiliaryPrimes_prime B)] at hi
  refine hi.trans ?_
  calc
    _ ≤ ∑ y, w y*(2/D^2*((if s y ∈ Set.Ioc (a-δ) a then (1 : ℝ) else 0)+
        (if s y ∈ Set.Ioc b (b+δ) then (1 : ℝ) else 0))+2*η^2) := by
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (hw y)
      exact polynomial_log_interval_square_error hab hδ P hP
        (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    _ = 2/D^2*((∑ y, if s y ∈ Set.Ioc (a-δ) a then w y else 0)+
        (∑ y, if s y ∈ Set.Ioc b (b+δ) then w y else 0))+2*η^2 := by
      simp only [mul_add,sum_add_distrib,← sum_mul,
        show ∑ y, w y = 1 from bernoulliSiteMass_sum _,one_mul]
      congr 1
      congr 1 <;> {rw [mul_sum]; apply sum_congr rfl; intro y _; split_ifs <;> ring}
    _ ≤ 2/D^2*((M*δ+C*(B : ℝ)^(-(80 : ℝ)))+
        (M*δ+C*(B : ℝ)^(-(80 : ℝ))))+2*η^2 := by
      apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · simpa only [sub_sub_cancel] using he₁
      · simpa only [add_sub_cancel_left] using he₂
    _ = _ := by dsimp [D]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/PolynomialTermAmplitudeVariation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem weightedTermCoefficient_parameter_variation
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (H : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ (j : ℕ) (T : ℝ) (S : Finset ℤ),
      (∀ u ∈ S, (9/10 : ℝ)*B ≤ Real.log (Real.exp ((u : ℝ)*t)/T)) →
      ∀ s₁ s₂ : ℤ → ℝ, (∀ u ∈ S, |s₁ u| ≤ 3) → (∀ u ∈ S, |s₂ u| ≤ 3) →
      ∀ r : ℤ → ℝ, (∀ u ∈ S, |r u| ≤ 1) → ∀ δ : ℝ, 0 ≤ δ →
      (∀ u ∈ S, |s₁ u-s₂ u| ≤ δ) → ∀ a b : Fin m,
      |weightedTermCoefficient P d m B j c H T t S s₁ r a b-
        weightedTermCoefficient P d m B j c H T t S s₂ r a b| ≤ C*δ := by
  obtain ⟨D,L,hD,_,hden⟩ := coefficientDensity_bounded_lipschitz hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) H
  obtain ⟨M₀,D₀,hM₀,_,hw₀,_,_⟩ := schwartz_value_derivative_bounds (tensorPowerFactor (d 0))
  obtain ⟨M₁,D₁,hM₁,_,hw₁,_,_⟩ := schwartz_value_derivative_bounds (tensorPowerFactor (d 1))
  obtain ⟨M₂,D₂,hM₂,_,hw₂,_,_⟩ := schwartz_value_derivative_bounds (tensorPowerFactor (d 2))
  let R := |P.coeff d| *(d 3 : ℝ)*(3 : ℝ)^(d 3-1)*D
  let C := channelMesh m*(2*(((1+Real.log (17/4)-Real.log (1/4))/t+1)*
    (R*M₀*M₁*M₂))*(Real.log (17/4)-Real.log (1/4)+2))
  have hR : 0 ≤ R := by positivity
  have hlogs : Real.log (1/4) ≤ Real.log (17/4) := Real.log_le_log (by norm_num) (by norm_num)
  have hC : 0 ≤ C := by
    have hh : 0 ≤ (1+Real.log (17/4)-Real.log (1/4))/t+1 := by
      apply add_nonneg _ zero_le_one
      exact div_nonneg (by linarith) ht.le
    have hw : 0 ≤ Real.log (17/4)-Real.log (1/4)+2 := by linarith
    dsimp only [C]
    exact mul_nonneg (channelMesh_pos hm).le
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hh (by positivity))) hw)
  refine ⟨C,hC,?_⟩
  filter_upwards [hden,eventually_ge_atTop 1] with B hd hB
  intro j T S hlog s₁ s₂ hs₁ hs₂ r hr δ hδ hdist a b
  have hcoeff : ∀ u ∈ S,
      |(r u*(P.coeff d*(s₁ u)^(d 3)))*coefficientDensity c H B (Real.log (Real.exp ((u : ℝ)*t)/T)/B)-
        (r u*(P.coeff d*(s₂ u)^(d 3)))*coefficientDensity c H B (Real.log (Real.exp ((u : ℝ)*t)/T)/B)| ≤ R*δ := by
    intro u hu
    have hden' : |coefficientDensity c H B (Real.log (Real.exp ((u : ℝ)*t)/T)/B)| ≤ D := by
      apply hd.1
      apply (le_div_iff₀ (show (0 : ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
      nlinarith [hlog u hu]
    have hp : |(s₁ u)^(d 3)-(s₂ u)^(d 3)| ≤ δ*(d 3 : ℝ)*(3 : ℝ)^(d 3-1) := by
      refine (abs_pow_sub_pow_le (s₁ u) (s₂ u) (d 3)).trans ?_
      gcongr
      · exact hdist u hu
      · exact max_le (hs₁ u hu) (hs₂ u hu)
    rw [show (r u*(P.coeff d*(s₁ u)^(d 3)))*coefficientDensity c H B (Real.log (Real.exp ((u : ℝ)*t)/T)/B)-
        (r u*(P.coeff d*(s₂ u)^(d 3)))*coefficientDensity c H B (Real.log (Real.exp ((u : ℝ)*t)/T)/B) =
        r u*P.coeff d*((s₁ u)^(d 3)-(s₂ u)^(d 3))*
          coefficientDensity c H B (Real.log (Real.exp ((u : ℝ)*t)/T)/B) by ring]
    simp only [abs_mul]
    have hh := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_right (hr u hu) (abs_nonneg (P.coeff d))) hp
        (abs_nonneg _) (by positivity : 0 ≤ 1*|P.coeff d|)) hden'
      (abs_nonneg _) (by positivity : 0 ≤ (1*|P.coeff d|)*(δ*(d 3 : ℝ)*(3 : ℝ)^(d 3-1)))
    convert hh using 1
    dsimp [R]
    ring
  have hh := geometric_coarseCoefficient_amplitude_difference (β := T/j) hm hB ht hlogs
    (mul_nonneg hR hδ) hM₀ hM₁ hM₂ S _ _ _ _ _ hcoeff hw₀ hw₁ hw₂ a b
  change |weightedTermCoefficient P d m B j c H T t S s₁ r a b-
    weightedTermCoefficient P d m B j c H T t S s₂ r a b| ≤ _ at hh
  convert hh using 1
  dsimp [C]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedCandidateMultiplicity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def candidateMultiplicityMoment (B L T H : ℕ) (τ C : ℝ)
    {M : ℕ} (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) : ℝ :=
  ∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset,
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
    (candidatePairRepresentations B L T H τ C i t S R).card*
    candidateSiteKernel B L T H M τ C χ i t S R


theorem candidateMultiplicityMoment_le_firstMass {B L T H M : ℕ} {τ C Q : ℝ}
    (χ : BlockCandidateIndex M → ℝ) (hχ : ∀ e, 0 ≤ χ e)
    (i t : Fin M) (hit : i < t)
    (hcount : ∀ A ∈ (auxiliaryPrimes B).powerset, ∀ D ∈ (auxiliaryPrimes B).powerset,
      BlockCandidateAdmissible B L T H τ C ((i,t),(A,D)) →
      RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D →
      tiltedCandidatePairCount B L T H τ C i t A D ≤ Q) :
    candidateMultiplicityMoment B L T H τ C χ i t ≤
      Q*candidateFirstPairMass B L T H τ C χ i t := by
  unfold candidateMultiplicityMoment
  rw [candidateSiteKernel_weighted_expectation χ i t hit]
  unfold candidateFirstPairMass
  rw [mul_sum]
  apply sum_le_sum
  intro ab hab
  have hp := mem_product.mp hab
  by_cases he : BlockCandidateAdmissible B L T H τ C ((i,t),ab)
  · simp only [he,ite_true]
    by_cases ha : RegularPrimeSet B L τ C ab.1
    · by_cases hd : RegularPrimeSet B L τ C ab.2
      · have hc := hcount ab.1 hp.1 ab.2 hp.2 he ha hd
        have hweight : 0 ≤ candidateCoefficientFactor B L τ C χ ((i,t),ab)*
            (remainderTiltNormalizer B ab.1/(∏ p ∈ ab.1, p : ℕ))*
            (remainderTiltNormalizer B ab.2/(∏ p ∈ ab.2, p : ℕ)) :=
          mul_nonneg (mul_nonneg (candidateCoefficientFactor_nonneg _ _ _ _ _ _ (hχ _))
            (div_nonneg (remainderTiltNormalizer_nonneg _ _) (Nat.cast_nonneg _)))
            (div_nonneg (remainderTiltNormalizer_nonneg _ _) (Nat.cast_nonneg _))
        exact (mul_le_mul_of_nonneg_left hc hweight).trans_eq (mul_comm _ _)
      · rw [candidateCoefficientFactor_zero_right χ i t (mem_powerset.mp hp.2) hd]
        simp
    · rw [candidateCoefficientFactor_zero_left χ i t (mem_powerset.mp hp.1) ha]
      simp
  · simp only [he,ite_false,mul_zero,le_refl]

end JointDickman

end OAI

end
