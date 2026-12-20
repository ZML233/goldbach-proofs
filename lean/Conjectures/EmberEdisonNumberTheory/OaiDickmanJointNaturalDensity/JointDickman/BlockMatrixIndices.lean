import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedSmoothFeatures
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AmplificationBoxFeatures
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwistedBinDistance
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LagParameterVariation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedPolynomialBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticKernelMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ArithmeticCoefficientProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs Classical

noncomputable def arithmeticSquareMean (B : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ u ∈ range (∏ p ∈ auxiliaryPrimes B, p^2), f u)/
    (∏ p ∈ auxiliaryPrimes B, (p : ℝ)^2)

noncomputable def residueCandidates (B L T H M : ℕ) (τ C : ℝ)
    (r : ∀ p : auxiliaryPrimes B, ZMod p.val) : Finset (BlockCandidateIndex M) :=
  blockCandidates B L T H M τ C (primePatternsSites (residuePrimePatterns r))

theorem residueCandidates_arithmetic (B L T H M u : ℕ) (τ C : ℝ) :
    residueCandidates B L T H M τ C (arithmeticFirstDigits B u) =
      blockCandidates B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1))) := by
  unfold residueCandidates
  rw [residuePrimePatterns_arithmetic]
  have hs : primePatternsSites (arithmeticPrimePatterns B M u) =
      (fun i => coefficientPrimeSet B (u+(i.val+1))) :=
    funext (primePatternsSites_arithmetic B M u)
  rw [hs]

def ActualCoefficientException (B L T H M : ℕ) (τ C : ℝ) (u : ℕ) : Prop :=
  ArithmeticCoefficientHit B
    (blockCandidates B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1))))
    (candidateArithmeticQuotient u)

def MaskedCoefficientException (B L T H M : ℕ) (τ C : ℝ) (u : ℕ) : Prop :=
  MaskedCoefficientEvent
    (blockCandidates B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1))))
    (arithmeticPrimePatterns B M u) (fun p => (u : ZMod p.val))

theorem actual_coefficient_exception_bound {B L T H M N : ℕ} {τ C : ℝ}
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    (hP : 0 < auxiliaryCutoff B) (hTP : T ≤ auxiliaryCutoff B)
    (hcard : ∀ S : Fin M → Finset ℕ, (blockCandidates B L T H M τ C S).card ≤ N) :
    arithmeticSquareMean B (fun u => if ActualCoefficientException B L T H M τ C u then 1 else 0) ≤
      12*(N : ℝ)*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) := by
  let : ∀ p : auxiliaryPrimes B, NeZero p.val :=
    fun p => ⟨(auxiliaryPrimes_prime B p.val p.property).ne_zero⟩
  let I := residueCandidates B L T H M τ C
  let F := fun r t => if CoefficientDigitEvent B (I r) r t then (1 : ℝ) else 0
  have hpoint (u : ℕ) :
      (if ActualCoefficientException B L T H M τ C u then (1 : ℝ) else 0) ≤
        F (arithmeticFirstDigits B u) (arithmeticSecondDigits B u) := by
    by_cases hu : ActualCoefficientException B L T H M τ C u
    · have hd := arithmetic_coefficient_hit_implies_digit _ (candidateArithmeticQuotient u)
        (fun _ he => (mem_blockCandidates.mp he).2)
        (fun _ he => candidateArithmeticQuotient_equation hTP he) hu
      have he : CoefficientDigitEvent B (I (arithmeticFirstDigits B u))
          (arithmeticFirstDigits B u) (arithmeticSecondDigits B u) := by
        simpa only [I,residueCandidates_arithmetic] using hd
      simp only [F,hu,he,ite_true,le_refl]
    · simp only [hu,ite_false,F]
      split_ifs <;> norm_num
  calc
    _ ≤ arithmeticSquareMean B (fun u => F (arithmeticFirstDigits B u) (arithmeticSecondDigits B u)) := by
      apply div_le_div_of_nonneg_right (sum_le_sum (fun u _ => hpoint u))
      positivity
    _ = finiteExpectation (primeDigitMass B) (fun r => finiteProbability (primeDigitMass B)
        (CoefficientDigitEvent B (I r) r)) := by
      rw [arithmeticSquareMean,prime_square_crt_average]
      apply congrArg (finiteExpectation (primeDigitMass B))
      funext r
      exact (finiteProbability_eq_indicator_mean _ _).symm
    _ ≤ _ := adaptive_coefficient_digit_probability hB hT hM hP I
      (fun _ _ he => (mem_blockCandidates.mp he).2) (fun r => hcard _)

theorem masked_coefficient_exception_bound {B L T H M N : ℕ} {τ C : ℝ}
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    (hP : 0 < auxiliaryCutoff B)
    (hsize : ∀ p ∈ auxiliaryPrimes B, M < p)
    (hhalf : ∀ p ∈ auxiliaryPrimes B, 2*M ≤ p)
    (hcard : ∀ S : Fin M → Finset ℕ, (blockCandidates B L T H M τ C S).card ≤ N) :
    arithmeticSquareMean B (fun u => if MaskedCoefficientException B L T H M τ C u then 1 else 0) ≤
      24*(N : ℝ)*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) := by
  let : ∀ p : auxiliaryPrimes B, NeZero p.val :=
    fun p => ⟨(auxiliaryPrimes_prime B p.val p.property).ne_zero⟩
  let I := fun S : BlockPrimePatterns B M => blockCandidates B L T H M τ C (primePatternsSites S)
  let F := fun r : ∀ p : auxiliaryPrimes B, ZMod p.val =>
    if MaskedCoefficientEvent (I (residuePrimePatterns r)) (residuePrimePatterns r) r then (1 : ℝ) else 0
  have hF (u : ℕ) :
      (if MaskedCoefficientException B L T H M τ C u then (1 : ℝ) else 0) =
        F (arithmeticFirstDigits B u) := by
    have hd : arithmeticFirstDigits B u = (fun p : auxiliaryPrimes B => (u : ZMod p.val)) :=
      funext (fun (p : auxiliaryPrimes B) => primeDigits_first u)
    have hs := residueCandidates_arithmetic B L T H M u τ C
    change (if MaskedCoefficientException B L T H M τ C u then (1 : ℝ) else 0) =
      if MaskedCoefficientEvent (residueCandidates B L T H M τ C (arithmeticFirstDigits B u))
        (residuePrimePatterns (arithmeticFirstDigits B u)) (arithmeticFirstDigits B u) then 1 else 0
    rw [hs,residuePrimePatterns_arithmetic,hd]
    rfl
  calc
    _ = arithmeticSquareMean B (fun u => F (arithmeticFirstDigits B u)) :=
      congrArg (arithmeticSquareMean B) (funext hF)
    _ = finiteExpectation (primeDigitMass B) F := by
      rw [arithmeticSquareMean,prime_square_crt_average B (fun r _ => F r)]
      simp only [finiteExpectation_const _ (primeDigitMass_sum B)]
    _ = finiteProbability (primeDigitMass B) (fun r =>
        MaskedCoefficientEvent (I (residuePrimePatterns r)) (residuePrimePatterns r) r) :=
      (finiteProbability_eq_indicator_mean _ _).symm
    _ ≤ _ := adaptive_masked_coefficient_probability hB hT hM hP hsize hhalf I
      (fun _ _ he => (mem_blockCandidates.mp he).2) (fun _ => hcard _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BlockPatternTranspose.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical PublishedInputs

noncomputable def univPiEquiv (α β : Type*) [Fintype α] :
    (↥(univ : Finset α) → β) ≃ (α → β) where
  toFun f a := f ⟨a,mem_univ a⟩
  invFun f a := f a.val
  left_inv f := by funext a; rfl
  right_inv f := rfl

noncomputable def blockPatternEquiv (B M : ℕ) :
    BlockPrimePatterns B M ≃ (Fin M → (auxiliaryPrimes B).powerset) :=
  (primeSiteTranspose (univ : Finset (Fin M)) (auxiliaryPrimes B)).trans
    (univPiEquiv (Fin M) ((auxiliaryPrimes B).powerset))

theorem blockPatternEquiv_val {B M : ℕ} (H : BlockPrimePatterns B M) (i : Fin M) :
    (blockPatternEquiv B M H i).val = primePatternsSites H i := rfl

theorem blockPatternEquiv_mass {B M : ℕ} (H : BlockPrimePatterns B M) :
    bernoulliProductMass univ
      (fun p : auxiliaryPrimes B => fun _ : Fin M => 1/(p.val : ℝ)) H =
    siteProductMass (fun _ : Fin M => independentPrimeSetMass B) (blockPatternEquiv B M H) := by
  rw [primeSiteTranspose_mass univ (auxiliaryPrimes B) (fun p : ℕ => 1/(p : ℝ)) H]
  change (∏ i : (univ : Finset (Fin M)),
    independentPrimeSetMass B (blockPatternEquiv B M H i.val)) =
      ∏ i : Fin M, independentPrimeSetMass B (blockPatternEquiv B M H i)
  exact (univ : Finset (Fin M)).prod_coe_sort
    (fun i => independentPrimeSetMass B (blockPatternEquiv B M H i))

theorem blockPatternEquiv_sum {B M : ℕ}
    (F : (Fin M → (auxiliaryPrimes B).powerset) → ℝ) :
    (∑ H : BlockPrimePatterns B M, bernoulliProductMass univ
      (fun p : auxiliaryPrimes B => fun _ : Fin M => 1/(p.val : ℝ)) H *
        F (blockPatternEquiv B M H)) =
      finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B)) F := by
  simp only [blockPatternEquiv_mass]
  exact (blockPatternEquiv B M).sum_comp
    (fun S => siteProductMass (fun _ : Fin M => independentPrimeSetMass B) S * F S)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/DyadicScaleWindow.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def dyadicBoxLower (B : ℕ) (T : ℝ) : ℕ :=
  ⌊((B : ℝ)+Real.log T)/Real.log 2⌋₊-1

noncomputable def dyadicBoxUpper (B : ℕ) (T : ℝ) : ℕ :=
  ⌈(2*(B : ℝ)+Real.log T)/Real.log 2⌉₊+1

theorem dyadic_scale_window {B : ℕ} (hB : 30 ≤ B) {T : ℝ} (hT : 1 ≤ T)
    (hlogT : Real.log T ≤ (B : ℝ)/10) :
    dyadicBoxLower B T ≤ dyadicBoxUpper B T ∧
    (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
      (k : ℝ)*Real.log 2 ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B) ∧
      Real.log (Real.exp ((k : ℝ)*Real.log 2)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) ∧
    (∀ c : ℝ, 0 < c → (B : ℝ) ≤ Real.log c → Real.log c ≤ 2*B →
      2 ≤ (c*T)/(2 : ℝ)^(dyadicBoxLower B T) ∧
      (c*T)/(2 : ℝ)^(dyadicBoxUpper B T) ≤ 1) := by
  have hBr : (30 : ℝ) ≤ B := by exact_mod_cast hB
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hlT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    simpa only [show (2 : ℝ)-1 = 1 by norm_num] using Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  let v := ((B : ℝ)+Real.log T)/Real.log 2
  let w := (2*(B : ℝ)+Real.log T)/Real.log 2
  have hv : (1 : ℝ) ≤ v := by
    apply (le_div_iff₀ hl2).mpr
    nlinarith
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hvw : v ≤ w := by dsimp [v,w]; gcongr; linarith
  have hf1 : 1 ≤ ⌊v⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ v)).mpr (by simpa only [Nat.cast_one] using hv)
  have hL : dyadicBoxLower B T+1 = ⌊v⌋₊ := Nat.sub_add_cancel hf1
  have hU : dyadicBoxUpper B T = ⌈w⌉₊+1 := rfl
  have hfloor := Nat.floor_le (show 0 ≤ v by linarith)
  have hfloor' := Nat.lt_floor_add_one v
  have hceil := Nat.le_ceil w
  have hceil' := Nat.ceil_lt_add_one hw
  have hfv : (⌊v⌋₊ : ℝ)*Real.log 2 ≤ (B : ℝ)+Real.log T := by
    have hm := mul_le_mul_of_nonneg_right hfloor hl2.le
    simpa only [v,div_mul_cancel₀ _ hl2.ne'] using hm
  have hfv' : (B : ℝ)+Real.log T-Real.log 2 < (⌊v⌋₊ : ℝ)*Real.log 2 := by
    have hm := mul_lt_mul_of_pos_right hfloor' hl2
    dsimp only [v] at hm
    rw [div_mul_cancel₀ _ hl2.ne'] at hm
    nlinarith
  have hcw : 2*(B : ℝ)+Real.log T ≤ (dyadicBoxUpper B T : ℝ)*Real.log 2 := by
    have hm := mul_le_mul_of_nonneg_right hceil hl2.le
    dsimp only [w] at hm
    rw [div_mul_cancel₀ _ hl2.ne'] at hm
    rw [hU,Nat.cast_add,Nat.cast_one]
    nlinarith
  have hcw' : (dyadicBoxUpper B T : ℝ)*Real.log 2 < 2*(B : ℝ)+Real.log T+2*Real.log 2 := by
    have hm := mul_lt_mul_of_pos_right hceil' hl2
    dsimp only [w] at hm
    rw [add_mul,div_mul_cancel₀ _ hl2.ne',one_mul] at hm
    rw [hU,Nat.cast_add,Nat.cast_one]
    nlinarith
  have hLU : dyadicBoxLower B T ≤ dyadicBoxUpper B T := by
    have hh := (Nat.floor_mono hvw).trans (Nat.floor_le_ceil w)
    dsimp only [dyadicBoxLower,dyadicBoxUpper]
    exact (Nat.sub_le _ _).trans (hh.trans (Nat.le_succ _))
  refine ⟨hLU,?_,?_⟩
  · intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    obtain ⟨hnL,hnU⟩ := mem_Ico.mp hn
    have hlo : ⌊v⌋₊ ≤ n+1 := by rw [← hL]; omega
    have hhi : n+1 ≤ dyadicBoxUpper B T := by omega
    have hlo' : (⌊v⌋₊ : ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast hlo
    have hhi' : ((n+1 : ℕ) : ℝ) ≤ dyadicBoxUpper B T := by exact_mod_cast hhi
    have hlo'' := mul_le_mul_of_nonneg_right hlo' hl2.le
    have hhi'' := mul_le_mul_of_nonneg_right hhi' hl2.le
    have hlog : Real.log (Real.exp (((n+1 : ℕ) : ℝ)*Real.log 2)/T) =
        ((n+1 : ℕ) : ℝ)*Real.log 2-Real.log T := by
      rw [Real.log_div (Real.exp_pos _).ne' hTpos.ne',Real.log_exp]
    simp only [Int.cast_natCast]
    rw [hlog]
    constructor <;> constructor <;> nlinarith
  · intro c hc hclo hchi
    have hct := mul_pos hc hTpos
    have hlogct : Real.log (c*T) = Real.log c+Real.log T := Real.log_mul hc.ne' hTpos.ne'
    constructor
    · apply (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
      have hh : (2 : ℝ)^(dyadicBoxLower B T+1) ≤ c*T := by
        rw [← exp_nat_log_two,← Real.exp_log hct]
        apply Real.exp_le_exp.mpr
        rw [hlogct,hL]
        exact hfv.trans (by linarith)
      simpa only [pow_succ,mul_comm] using hh
    · apply (div_le_one (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
      rw [← exp_nat_log_two,← Real.exp_log hct]
      apply Real.exp_le_exp.mpr
      rw [hlogct]
      exact (show Real.log c+Real.log T ≤ 2*(B : ℝ)+Real.log T by linarith).trans hcw

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CandidateCoefficientFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def candidateCoefficientFactor {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (e : BlockCandidateIndex M) : ℝ :=
  (regularCoefficientWeight B L τ C (candidateLow e)*
    regularCoefficientWeight B L τ C (candidateHigh e)*
    regularCoefficientWeight B L τ C (candidateQuotient e))/(B : ℝ)*χ e*
      independentRootMean B L τ C

theorem candidateCoefficientFactor_nonneg {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (e : BlockCandidateIndex M) (hχ : 0 ≤ χ e) :
    0 ≤ candidateCoefficientFactor B L τ C χ e := by
  unfold candidateCoefficientFactor
  exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg
    (mul_nonneg (regularCoefficientWeight_nonneg _ _ _ _ _)
      (regularCoefficientWeight_nonneg _ _ _ _ _))
    (regularCoefficientWeight_nonneg _ _ _ _ _)) (Nat.cast_nonneg B)) hχ)
    (independentRootMean_nonneg _ _ _ _)

theorem candidateMeanWeight_factor {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ) (e : BlockCandidateIndex M) :
    candidateMeanWeight B L τ C S χ e =
      candidateCoefficientFactor B L τ C χ e*
        regularResidueWeight B L τ C (S e.1.1 \ e.2.1)*
        regularResidueWeight B L τ C (S e.1.2 \ e.2.2) := by
  rw [candidateMeanWeight_eq]
  unfold candidateCoefficientFactor
  ring

theorem candidateCoefficientFactor_zero_left {B L M : ℕ} {τ C : ℝ}
    (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) {A D : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hr : ¬ RegularPrimeSet B L τ C A) :
    candidateCoefficientFactor B L τ C χ ((i,t),(A,D)) = 0 := by
  unfold candidateCoefficientFactor candidateLow
  rw [regularCoefficientWeight,coefficientPrimeSet_primeProduct hA,ite_eq_right hr]
  simp

theorem candidateCoefficientFactor_zero_right {B L M : ℕ} {τ C : ℝ}
    (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) {A D : Finset ℕ}
    (hD : D ⊆ auxiliaryPrimes B) (hr : ¬ RegularPrimeSet B L τ C D) :
    candidateCoefficientFactor B L τ C χ ((i,t),(A,D)) = 0 := by
  have hz : regularCoefficientWeight B L τ C (candidateHigh ((i,t),(A,D))) = 0 := by
    change regularCoefficientWeight B L τ C (∏ p ∈ D, p) = 0
    rw [regularCoefficientWeight,coefficientPrimeSet_primeProduct hD,ite_eq_right hr]
  simp only [candidateCoefficientFactor,hz,mul_zero,zero_div,zero_mul]


theorem candidateSiteKernel_factor_sum {B L T H M : ℕ} {τ C : ℝ}
    (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) (hit : i < t) (S R : Finset ℕ) :
    candidateSiteKernel B L T H M τ C χ i t S R =
      ∑ ab ∈ candidatePairRepresentations B L T H τ C i t S R,
        candidateCoefficientFactor B L τ C χ ((i,t),ab)*
          regularResidueWeight B L τ C (S \ ab.1)*regularResidueWeight B L τ C (R \ ab.2) := by
  unfold candidateSiteKernel
  rw [latentCandidateKernel_representation_sum B L T H M τ C _ χ i t hit]
  have hne : i ≠ t := ne_of_lt hit
  simp only [Function.update_of_ne hne,Function.update_self]
  apply sum_congr rfl
  intro ab _
  rw [candidateMeanWeight_factor]
  simp only [Function.update_of_ne hne,Function.update_self]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BinPrincipalShort.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory PublishedInputs
open scoped Topology

theorem finitePrimeWeight_short_averages
    (hMR : RealShortIntervalInput) (hBill : FiniteBinDistributionInput)
    {J : ℕ} (hJ : 2 ≤ J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (P : ℕ → Finset ℕ) (hP : ∀ B p, p ∈ P B → p.Prime)
    (t : ℕ → ℕ → ℝ) (ht : ∀ B p, p ∈ P B → 0 ≤ t B p ∧ t B p ≤ 1)
    (A scale H : ℕ → ℝ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∃ μ : ℂ, ‖μ‖ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖weightedBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1))
          ζ μ (finitePrimeWeight (P B) (t B)) (H B) z‖^2) < ε := by
  obtain ⟨μ,hμ,hmean⟩ := centeredBinPrefix_of_published hBill hJ ζ hζ
  refine ⟨μ,hμ,?_⟩
  apply weightedBinAverage_eventually_eventually hMR J (by omega)
    (fun i : Fin (J-1) => i.val+1) (fun _ => by omega) ζ μ
    (fun B => finitePrimeWeight (P B) (t B))
    (fun B => finitePrimeWeight_multiplicative (hP B) (t B))
    (fun B n => by
      rw [abs_of_nonneg (finitePrimeWeight_bounds (ht B) n).1]
      exact (finitePrimeWeight_bounds (ht B) n).2)
    A hA scale hscale H hH
  intro B
  exact (weightedBinAverage_long_tendsto (by omega) ζ μ hmean (hP B) (t B) (hA B)).comp hscale

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/NonprincipalBinShort.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

noncomputable def twistedWeightedBinAverage {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (H z : ℝ) : ℂ :=
  (∑ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊, (binLabel E ζ n-μ)*(w n : ℂ)*χ (n : ZMod q))/(H : ℂ)

theorem twistedWeightedBinAverage_eq_combination {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (J : ℕ) (c : (ι → Fin (J+1)) → ℂ)
    (Y H z : ℝ)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Y →
      binLabel E ζ n-μ = ∑ a : ι → Fin (J+1), c a*(binLabel E (fun i => interpolationNode (a i)) n : ℂ))
    (hzH : z+H ≤ Y) :
    twistedWeightedBinAverage E ζ μ w χ H z =
      complexFiniteShort univ c (fun a => twistedWeightedBinInterpolant E w a χ) H z := by
  unfold twistedWeightedBinAverage complexFiniteShort complexShortAverage
  calc
    _ = (∑ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊, ∑ a : ι → Fin (J+1),
        c a*twistedWeightedBinInterpolant E w a χ n)/(H : ℂ) := by
      congr 1
      apply sum_congr rfl
      intro n hn
      have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
      have hnY : (n : ℝ) ≤ Y :=
        ((Nat.le_floor_iff' (by omega : n ≠ 0)).mp (mem_Ioc.mp hn).2).trans hzH
      rw [hcoeff n hn1 hnY,sum_mul,sum_mul]
      apply sum_congr rfl
      intro a _
      simp only [twistedWeightedBinInterpolant,ArithmeticFunction.coe_mk,
        weightedBinInterpolant,ArithmeticFunction.pmul_apply,Complex.ofReal_mul,
        characterArithmetic,show n ≠ 0 by omega,ite_false]
      ring
    _ = _ := by
      rw [sum_comm]
      simp only [sum_div,mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro n _
      ring

theorem nonprincipal_weightedBinAverage_short
    (hMRT : ComplexShortIntervalInput) (hKMT : CharacterDistanceDivergence)
    (hM : PrimeReciprocalMertensInput)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ) (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (ζ : ι → ℂ) (μ : ℂ)
    (P : ℕ → Finset ℕ) (hP : ∀ B p, p ∈ P B → p.Prime)
    (t : ℕ → ℕ → ℝ) (ht : ∀ B p, p ∈ P B → 0 ≤ t B p ∧ t B p ≤ 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (A scale H : ℕ → ℝ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖twistedWeightedBinAverage (fun i => primeBin (scale n) J (k i)) ζ μ
          (finitePrimeWeight (P B) (t B)) χ (H B) z‖^2) < ε := by
  obtain ⟨c,hc⟩ := centered_binLabel_interpolation ζ μ J
  let E n i := primeBin (scale n) J (k i)
  let X B n := A B*scale n
  let f B n (a : ι → Fin (J+1)) := twistedWeightedBinInterpolant (E n) (finitePrimeWeight (P B) (t B)) a χ
  have hw B n : |finitePrimeWeight (P B) (t B) n| ≤ 1 := by
    rw [abs_of_nonneg (finitePrimeWeight_bounds (ht B) n).1]
    exact (finitePrimeWeight_bounds (ht B) n).2
  have hX B : Tendsto (X B) atTop atTop := hscale.const_mul_atTop (hA B)
  have hwindow B : ∀ᶠ n in atTop, ∀ v : ℕ, 1 ≤ v → (v : ℝ) ≤ 3*X B n →
      binLabel (E n) ζ v-μ = ∑ a : ι → Fin (J+1), c a*(binLabel (E n) (fun i => interpolationNode (a i)) v : ℂ) := by
    filter_upwards [hscale.eventually (primeBin_count_eventually_le J hJ (3*A B))] with n hn v hv hvX
    apply hc (E n) v (by omega)
    intro i
    apply hn (k i) (hk i) v hv
    simpa only [X,mul_assoc] using hvX
  have hbound := complexFiniteShort_eventually_eventually hMRT univ c f
    (fun B n a _ => twistedWeightedBinInterpolant_multiplicative _ _
      (finitePrimeWeight_multiplicative (hP B) (t B)) a χ)
    (fun B n a _ v => twistedWeightedBinInterpolant_norm_le _ _ (hw B) a χ v)
    H X hH hX
    (fun B a _ => twistedWeightedBinInterpolant_distance hKMT hM hJ k hk (hP B) (t B)
      (ht B) a χ hχ (hA B) scale hscale)
  have hi B : ∀ᶠ n in atTop,
      (∫ z in X B n..2*X B n, ‖twistedWeightedBinAverage (E n) ζ μ
        (finitePrimeWeight (P B) (t B)) χ (H B) z‖^2) =
      (∫ z in X B n..2*X B n, ‖complexFiniteShort univ c (f B n) (H B) z‖^2) := by
    filter_upwards [hwindow B,(hX B).eventually_gt_atTop 0,
      (hX B).eventually_ge_atTop (H B)] with n hn hpos hlen
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le (by linarith : X B n ≤ 2*X B n)] at hz
    dsimp only
    rw [twistedWeightedBinAverage_eq_combination (E n) ζ μ (finitePrimeWeight (P B) (t B)) χ J c
      (3*X B n) (H B) z hn (by linarith [hz.2])]
  intro ε hε
  filter_upwards [hbound ε hε] with B hb
  filter_upwards [hb,hi B] with n hn he
  change (1/X B n)*(∫ z in X B n..2*X B n, ‖twistedWeightedBinAverage (E n) ζ μ
    (finitePrimeWeight (P B) (t B)) χ (H B) z‖^2) < ε
  rw [he]
  exact hn

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PolynomialTermLagVariation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def weightedTermCoefficient (P : MvPolynomial (Fin 4) ℝ)
    (d : Fin 4 →₀ ℕ) (m B j : ℕ) (c : ℕ → ℝ) (H : ℕ)
    (T t : ℝ) (S : Finset ℤ) (s r : ℤ → ℝ) (a b : Fin m) : ℝ :=
  primeCoarseCoefficient m B
    (geometricWindowKernel m B t (Real.log (1/4)) (Real.log (17/4)) S
      (endpointSpatialWeight m B t (T/j)
        (fun k => (r k*(P.coeff d*(s k)^(d 3)))*
          coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B))
        (tensorPowerFactor (d 0)) (tensorPowerFactor (d 1)) (tensorPowerFactor (d 2)))) a b

theorem weightedPolynomialTermKernel_coefficients (P : MvPolynomial (Fin 4) ℝ)
    (d : Fin 4 →₀ ℕ) (m B j : ℕ) (c : ℕ → ℝ) (H : ℕ)
    (T t : ℝ) (S : Finset ℤ) (s r : ℤ → ℝ) (x y : auxiliaryPrimes B → Bool) :
    weightedPolynomialTermKernel P d m B j c H T t S s r x y =
      ∑ a, ∑ b, weightedTermCoefficient P d m B j c H T t S s r a b*
        primeCoarseFeature m B a x*primeCoarseFeature m B b y := rfl

theorem weightedTermCoefficient_lag_variation
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (H : ℕ) {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ (j k : ℕ) (T : ℝ),
      0 < T → η*T ≤ j → η*T ≤ k → ∀ S : Finset ℤ,
      (∀ u ∈ S, (9/10 : ℝ)*B ≤ Real.log (Real.exp ((u : ℝ)*t)/T)) →
      ∀ s : ℤ → ℝ, (∀ u ∈ S, |s u| ≤ 3) →
      ∀ r : ℤ → ℝ, (∀ u ∈ S, |r u| ≤ 1) → ∀ a b : Fin m,
      |weightedTermCoefficient P d m B j c H T t S s r a b-
        weightedTermCoefficient P d m B k c H T t S s r a b| ≤
        C*|(j : ℝ)-k|/T := by
  obtain ⟨D,L,hD,_,hden⟩ := coefficientDensity_bounded_lipschitz hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) H
  obtain ⟨M₀,D₀,hM₀,_,hw₀,_,_⟩ := schwartz_value_derivative_bounds (tensorPowerFactor (d 0))
  obtain ⟨M₁,D₁,hM₁,_,hw₁,_,_⟩ := schwartz_value_derivative_bounds (tensorPowerFactor (d 1))
  obtain ⟨M₂,D₂,_,hD₂,_,hd₂,_⟩ := schwartz_value_derivative_bounds (tensorPowerFactor (d 2))
  let K : NNReal := ⟨D₂,hD₂⟩
  have hLip : LipschitzWith K (tensorPowerFactor (d 2)) := by
    apply lipschitzWith_of_nnnorm_deriv_le (tensorPowerFactor (d 2)).differentiable
    intro x
    change ‖deriv (tensorPowerFactor (d 2)) x‖₊ ≤ K
    exact_mod_cast hd₂ x
  let R := |P.coeff d| *(3 : ℝ)^(d 3)*D
  let C₀ := channelMesh m*(2*(((1+Real.log (17/4)-Real.log (1/4))/t+1)*
    (R*M₀*M₁*(K : ℝ)*Real.exp (Real.log (17/4))))*(Real.log (17/4)-Real.log (1/4)+2))
  have hlogs : Real.log (1/4) ≤ Real.log (17/4) := Real.log_le_log (by norm_num) (by norm_num)
  have hR : 0 ≤ R := by positivity
  have hC₀ : 0 ≤ C₀ := by
    have hh : 0 ≤ (1+Real.log (17/4)-Real.log (1/4))/t+1 := by
      apply add_nonneg _ zero_le_one
      exact div_nonneg (by linarith) ht.le
    have hw : 0 ≤ Real.log (17/4)-Real.log (1/4)+2 := by linarith
    dsimp only [C₀]
    exact mul_nonneg (channelMesh_pos hm).le
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hh (by positivity))) hw)
  refine ⟨C₀/η^2,by positivity,?_⟩
  filter_upwards [hden,eventually_ge_atTop 1] with B hd hB
  intro j k T hT hj hk S hlog s hs r hr a b
  have hcoeff : ∀ u ∈ S, |(r u*(P.coeff d*(s u)^(d 3)))*
      coefficientDensity c H B (Real.log (Real.exp ((u : ℝ)*t)/T)/B)| ≤ R := by
    intro u hu
    have hden' : |coefficientDensity c H B (Real.log (Real.exp ((u : ℝ)*t)/T)/B)| ≤ D := by
      apply hd.1
      apply (le_div_iff₀ (show (0 : ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
      nlinarith [hlog u hu]
    rw [abs_mul,abs_mul,abs_mul,abs_pow]
    apply mul_le_mul _ hden' (abs_nonneg _) (by positivity)
    have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hs u hu) (d 3)) (abs_nonneg (P.coeff d))
    exact (mul_le_mul (hr u hu) hp (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
      zero_le_one).trans_eq (one_mul _)
  have he := geometric_coarseCoefficient_parameter_difference hm hB ht hlogs hR hM₀ hM₁
    S (fun u => (r u*(P.coeff d*(s u)^(d 3)))*
      coefficientDensity c H B (Real.log (Real.exp ((u : ℝ)*t)/T)/B))
    (tensorPowerFactor (d 0)) (tensorPowerFactor (d 1)) (tensorPowerFactor (d 2))
    (β := T/j) (γ := T/k) hLip hcoeff hw₀ hw₁ a b
  change |weightedTermCoefficient P d m B j c H T t S s r a b-
    weightedTermCoefficient P d m B k c H T t S s r a b| ≤ C₀*|T/j-T/k| at he
  have hb := he.trans (mul_le_mul_of_nonneg_left (reciprocal_lag_difference hT hη hj hk) hC₀)
  convert hb using 1
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/TermCoefficientBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem weightedTermCoefficient_bounded
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (H : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ (j : ℕ) (T : ℝ) (S : Finset ℤ),
      (∀ k ∈ S, (9/10 : ℝ)*B ≤ Real.log (Real.exp ((k : ℝ)*t)/T)) →
      ∀ s : ℤ → ℝ, (∀ k ∈ S, |s k| ≤ 3) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ 1) → ∀ a b : Fin m,
        |weightedTermCoefficient P d m B j c H T t S s r a b| ≤ C := by
  obtain ⟨D,L,hD,_,hden⟩ := coefficientDensity_bounded_lipschitz hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) H
  obtain ⟨M₀,_,hM₀,_,hw₀,_,_⟩ := schwartz_value_derivative_bounds (tensorPowerFactor (d 0))
  obtain ⟨M₁,_,hM₁,_,hw₁,_,_⟩ := schwartz_value_derivative_bounds (tensorPowerFactor (d 1))
  obtain ⟨M₂,_,hM₂,_,hw₂,_,_⟩ := schwartz_value_derivative_bounds (tensorPowerFactor (d 2))
  let R := |P.coeff d| *(3 : ℝ)^(d 3)*D
  let C := channelMesh m*(2*((((1+Real.log (17/4)-Real.log (1/4))/t+1)*(R*M₀*M₁*M₂)))*
    (Real.log (17/4)-Real.log (1/4)+2))
  have hR : 0 ≤ R := by positivity
  have hlogs : Real.log (1/4) ≤ Real.log (17/4) := Real.log_le_log (by norm_num) (by norm_num)
  have hw : 0 ≤ 1+Real.log (17/4)-Real.log (1/4) := by linarith
  have hw' : 0 ≤ Real.log (17/4)-Real.log (1/4)+2 := by linarith
  have hmesh := channelMesh_pos hm
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [hden,eventually_ge_atTop 1] with B hd hB
  intro j T S hlog s hs r hr a b
  have hcoeff : ∀ k ∈ S, |(r k*(P.coeff d*(s k)^(d 3)))*
      coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)| ≤ R := by
    intro k hk
    have hden' : |coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)| ≤ D := by
      apply hd.1
      apply (le_div_iff₀ (show (0 : ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
      nlinarith [hlog k hk]
    rw [abs_mul,abs_mul,abs_mul,abs_pow]
    apply mul_le_mul _ hden' (abs_nonneg _) (by positivity)
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs k hk) (d 3)) (abs_nonneg (P.coeff d))
    exact (mul_le_mul (hr k hk) hp (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)) zero_le_one).trans_eq (one_mul _)
  apply geometric_coarseCoefficient_bound hm hB ht hlogs (by positivity) S _ _ a b
  exact endpointSpatialWeight_bound m B t (T/j) S _ _ _ _ hR hM₀ hM₁ hcoeff hw₀ hw₁ hw₂

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ArithmeticLagCorrelations.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def arithmeticKernelMass (B L : ℕ) (τ C : ℝ) (T N : ℕ) (j : ℤ) : ℝ :=
  (∑ n ∈ Icc 1 (arithmeticGraphVertexCap B N),
    rawArithmeticGraphKernel B L τ C T N j n)/((B : ℝ)*T*N)

noncomputable def kernelLagCorrelation (B L : ℕ) (τ C : ℝ) (T N : ℕ)
    (j : ℤ) (F : ℕ → ℂ) : ℝ :=
  (∑ n ∈ Icc 1 (arithmeticGraphVertexCap B N),
    rawArithmeticGraphKernel B L τ C T N j n * (star (F n)*F ((n : ℤ)+j).toNat).re) /
      ((B : ℝ)*T*N)

theorem kernelLagCorrelation_abs (B L : ℕ) (τ C : ℝ) (T N : ℕ)
    (j : ℤ) (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 2) :
    |kernelLagCorrelation B L τ C T N j F| ≤ 4*arithmeticKernelMass B L τ C T N j := by
  have hpair (n : ℕ) : |(star (F n)*F ((n : ℤ)+j).toNat).re| ≤ 4 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, norm_star]
    have h := mul_le_mul (hF n) (hF ((n : ℤ)+j).toNat) (norm_nonneg _) (by norm_num)
    norm_num at h
    exact h
  have hs : |∑ n ∈ Icc 1 (arithmeticGraphVertexCap B N),
      rawArithmeticGraphKernel B L τ C T N j n * (star (F n)*F ((n : ℤ)+j).toNat).re| ≤
      4*∑ n ∈ Icc 1 (arithmeticGraphVertexCap B N), rawArithmeticGraphKernel B L τ C T N j n := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro n _
    rw [abs_mul, abs_of_nonneg (rawArithmeticGraphKernel_nonneg B L τ C T N j n)]
    exact (mul_le_mul_of_nonneg_left (hpair n)
      (rawArithmeticGraphKernel_nonneg B L τ C T N j n)).trans_eq (mul_comm _ _)
  unfold kernelLagCorrelation arithmeticKernelMass
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (B : ℝ)*T*N)]
  convert div_le_div_of_nonneg_right hs (by positivity : 0 ≤ (B : ℝ)*T*N) using 1; ring

theorem finite_kernelLagCorrelation_absolute_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ J : Finset ℤ, (∀ j ∈ J, j ≠ 0 ∧ j.natAbs ≤ auxiliaryCutoff B) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ L : ℕ, ∀ τ C : ℝ, ∀ F : ℕ → ℂ, (∀ n, ‖F n‖ ≤ 2) →
        (∑ j ∈ J, |kernelLagCorrelation B L τ C T N j F|) ≤
          (4*K/(T : ℝ))*(∑ j ∈ J, singularFactor 24 j.natAbs)+ε := by
  classical
  obtain ⟨K,hK,hbound⟩ := arithmeticKernelMass_bound hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro T hT hTs J hJ ε hε
  let δ : ℝ := ε/(4*((J.card : ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hall : ∀ᶠ N : ℕ in atTop, ∀ j ∈ J, ∀ L : ℕ, ∀ τ C : ℝ,
      arithmeticKernelMass B L τ C T N j ≤ K*singularFactor 24 j.natAbs/(T : ℝ)+δ := by
    apply (eventually_all_finset J).mpr
    intro j hj
    exact hB T j hT hTs (hJ j hj).1 (hJ j hj).2 δ hδ
  filter_upwards [hall] with N hN
  intro L τ C F hF
  have herr : 4*(J.card : ℝ)*δ ≤ ε := by
    have hc : (J.card : ℝ) ≤ (J.card : ℝ)+1 := by linarith
    calc
      _ ≤ 4*((J.card : ℝ)+1)*δ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by norm_num)) hδ.le
      _ = ε := by dsimp [δ]; field_simp
  calc
    _ ≤ ∑ j ∈ J, 4*(K*singularFactor 24 j.natAbs/(T : ℝ)+δ) := by
      apply sum_le_sum
      intro j hj
      exact (kernelLagCorrelation_abs B L τ C T N j F hF).trans
        (mul_le_mul_of_nonneg_left (hN j hj L τ C) (by norm_num))
    _ = (4*K/(T : ℝ))*(∑ j ∈ J, singularFactor 24 j.natAbs)+4*(J.card : ℝ)*δ := by
      simp only [mul_add, sum_add_distrib, sum_const, nsmul_eq_mul]
      rw [mul_sum]
      congr 1
      · apply sum_congr rfl
        intro j _
        ring
      · ring
    _ ≤ _ := by linarith only [herr]

theorem finite_kernelLagCorrelation_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ J : Finset ℤ, (∀ j ∈ J, j ≠ 0 ∧ j.natAbs ≤ auxiliaryCutoff B) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ L : ℕ, ∀ τ C : ℝ, ∀ F : ℕ → ℂ, (∀ n, ‖F n‖ ≤ 2) →
        |∑ j ∈ J, kernelLagCorrelation B L τ C T N j F| ≤
          (4*K/(T : ℝ))*(∑ j ∈ J, singularFactor 24 j.natAbs)+ε := by
  obtain ⟨K,hK,hbound⟩ := finite_kernelLagCorrelation_absolute_bound hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro T hT hTs J hJ ε hε
  filter_upwards [hB T hT hTs J hJ ε hε] with N hN
  intro L τ C F hF
  exact (abs_sum_le_sum_abs _ _).trans (hN L τ C F hF)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ShortLagSet.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

def nonzeroShortLags (H : ℕ) : Finset ℤ := (Icc (-(H : ℤ)) H).erase 0

theorem mem_nonzeroShortLags {H : ℕ} {j : ℤ} :
    j ∈ nonzeroShortLags H ↔ j ≠ 0 ∧ j.natAbs ≤ H := by
  simp only [nonzeroShortLags, mem_erase, mem_Icc]
  constructor
  · rintro ⟨hj,hl,hu⟩
    refine ⟨hj,?_⟩
    have h : |j| ≤ (H : ℤ) := abs_le.mpr ⟨hl,hu⟩
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  · rintro ⟨hj,h⟩
    have h' : |j| ≤ (H : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h
    exact ⟨hj,(abs_le.mp h').1,(abs_le.mp h').2⟩

theorem nonzeroShortLags_eq (H : ℕ) :
    nonzeroShortLags H = (Ioc 0 H).image (fun n : ℕ => (n : ℤ)) ∪
      (Ioc 0 H).image (fun n : ℕ => -(n : ℤ)) := by
  ext j
  rw [mem_nonzeroShortLags, mem_union]
  constructor
  · rintro ⟨hj,hjH⟩
    have hn : j.natAbs ∈ Ioc 0 H := mem_Ioc.mpr ⟨Int.natAbs_pos.mpr hj,hjH⟩
    by_cases h : 0 ≤ j
    · exact Or.inl (mem_image.mpr ⟨j.natAbs,hn,by rw [Int.natCast_natAbs,abs_of_nonneg h]⟩)
    · exact Or.inr (mem_image.mpr ⟨j.natAbs,hn,by
        rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h),neg_neg]⟩)
  · intro hj
    rcases hj with hj | hj
    · obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
      simp only [Int.natAbs_natCast]
      exact ⟨by exact_mod_cast (mem_Ioc.mp hn).1.ne', (mem_Ioc.mp hn).2⟩
    · obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
      simp only [Int.natAbs_neg,Int.natAbs_natCast,neg_ne_zero]
      exact ⟨by exact_mod_cast (mem_Ioc.mp hn).1.ne', (mem_Ioc.mp hn).2⟩

theorem sum_shortLag_natAbs (H : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ nonzeroShortLags H, f j.natAbs) = 2*∑ n ∈ Ioc 0 H, f n := by
  classical
  have hd : Disjoint ((Ioc 0 H).image (fun n : ℕ => (n : ℤ)))
      ((Ioc 0 H).image (fun n : ℕ => -(n : ℤ))) := by
    apply disjoint_left.mpr
    intro j hj hk
    obtain ⟨n,hn,hnj⟩ := mem_image.mp hj
    obtain ⟨m,hm,hmj⟩ := mem_image.mp hk
    have hn0 := (mem_Ioc.mp hn).1
    have hm0 := (mem_Ioc.mp hm).1
    omega
  rw [nonzeroShortLags_eq, sum_union hd, sum_image, sum_image]
  · simp only [Int.natAbs_natCast,Int.natAbs_neg]
    ring
  · intro a _ b _ hab
    exact Int.ofNat_inj.mp (neg_injective hab)
  · intro a _ b _ hab
    exact Int.ofNat_inj.mp hab

theorem shortLag_singular_sum (H : ℕ) :
    (∑ j ∈ nonzeroShortLags H, singularFactor 24 j.natAbs) ≤
      (2*Real.exp 24)*(H : ℝ) := by
  rw [sum_shortLag_natAbs]
  have h := singularFactor_nat_moment (by norm_num : (0 : ℝ) ≤ 24) 1 H
  simp only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one] at h
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BlockCounting.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

def blockOverlap (M : ℕ) (j : ℤ) : Finset ℤ :=
  (Icc 1 (M : ℤ)).filter (fun i => i+j ∈ Icc 1 (M : ℤ))

theorem card_blockOverlap (M : ℕ) (j : ℤ) (hj : j.natAbs ≤ M) :
    (blockOverlap M j).card = M-j.natAbs := by
  have hab : |j| ≤ (M : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hj
  by_cases hsign : 0 ≤ j
  · have he : blockOverlap M j = Icc 1 ((M : ℤ)-j) := by
      ext i
      simp only [blockOverlap, mem_filter, mem_Icc]
      omega
    rw [he, Int.card_Icc]
    have ha : (j.natAbs : ℤ) = j := by rw [Int.natCast_natAbs,abs_of_nonneg hsign]
    omega
  · have he : blockOverlap M j = Icc (1-j) (M : ℤ) := by
      ext i
      simp only [blockOverlap, mem_filter, mem_Icc]
      omega
    rw [he, Int.card_Icc]
    have ha : (j.natAbs : ℤ) = -j := by
      rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hsign)]
    omega

def blockOrigins (M V : ℕ) : Finset ℤ := Icc (1-(M : ℤ)) V

theorem sum_block_origins (M V : ℕ) (i : ℤ) (hi : i ∈ Icc 1 (M : ℤ))
    (f : ℤ → ℝ) :
    (∑ s ∈ blockOrigins M V, if s+i ∈ Icc 1 (V : ℤ) then f (s+i) else 0) =
      ∑ n ∈ Icc 1 (V : ℤ), f n := by
  classical
  have he : (blockOrigins M V).filter (fun s => s+i ∈ Icc 1 (V : ℤ)) =
      (Icc 1 (V : ℤ)).image (fun n => n-i) := by
    ext s
    simp only [mem_filter, blockOrigins, mem_Icc, mem_image]
    constructor
    · rintro ⟨hs,hn⟩
      exact ⟨s+i,hn,by omega⟩
    · rintro ⟨n,hn,he⟩
      have h := mem_Icc.mp hi
      constructor <;> omega
  rw [← sum_filter, he, sum_image]
  · simp
  · intro a _ b _ hab
    dsimp at hab
    omega

theorem sum_block_overlap (M V : ℕ) (j : ℤ) (hj : j.natAbs ≤ M)
    (f : ℤ → ℝ) :
    (∑ s ∈ blockOrigins M V, ∑ i ∈ blockOverlap M j,
      if s+i ∈ Icc 1 (V : ℤ) then f (s+i) else 0) =
        ((M-j.natAbs : ℕ) : ℝ)*(∑ n ∈ Icc 1 (V : ℤ), f n) := by
  rw [sum_comm]
  have he (i : ℤ) (hi : i ∈ blockOverlap M j) :=
    sum_block_origins M V i (mem_filter.mp hi).1 f
  simp_rw [sum_congr rfl he]
  simp only [sum_const, nsmul_eq_mul, card_blockOverlap M j hj]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BlockReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem sum_lag_pairs (M : ℕ) (J : Finset ℤ) (K : ℤ → ℤ → ℝ) :
    (∑ j ∈ J, ∑ i ∈ blockOverlap M j, K j i) =
      ∑ i ∈ Icc 1 (M : ℤ), ∑ k ∈ Icc 1 (M : ℤ),
        if k-i ∈ J then K (k-i) i else 0 := by
  classical
  simp only [blockOverlap, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, ← sum_filter]
  apply sum_bij (fun j _ => i+j)
  · intro j hj
    have h := mem_filter.mp hj
    exact mem_filter.mpr ⟨h.2,by simpa using h.1⟩
  · intro a _ b _ hab
    omega
  · intro k hk
    have h := mem_filter.mp hk
    refine ⟨k-i, mem_filter.mpr ⟨h.2,?_⟩,?_⟩
    · simpa only [add_sub_cancel] using h.1
    · simp
  · intro j _
    simp

noncomputable def finiteBlockAverage (M V : ℕ) (J : Finset ℤ)
    (K : ℤ → ℤ → ℝ) : ℝ :=
  (∑ s ∈ blockOrigins M V, ∑ j ∈ J, ∑ i ∈ blockOverlap M j,
    if s+i ∈ Icc 1 (V : ℤ) then K j (s+i) else 0)/(M : ℝ)

theorem finiteBlockAverage_eq (M V : ℕ) (hM : 0 < M)
    (J : Finset ℤ) (hJ : ∀ j ∈ J, j.natAbs ≤ M) (K : ℤ → ℤ → ℝ) :
    finiteBlockAverage M V J K =
      ∑ j ∈ J, (1-(j.natAbs : ℝ)/M)*(∑ n ∈ Icc 1 (V : ℤ), K j n) := by
  unfold finiteBlockAverage
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro j hj
  rw [sum_block_overlap M V j (hJ j hj), Nat.cast_sub (hJ j hj)]
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp

theorem finiteBlockAverage_square (M V : ℕ) (J : Finset ℤ)
    (K : ℤ → ℤ → ℝ) :
    finiteBlockAverage M V J K =
      (∑ s ∈ blockOrigins M V, ∑ i ∈ Icc 1 (M : ℤ), ∑ k ∈ Icc 1 (M : ℤ),
        if k-i ∈ J ∧ s+i ∈ Icc 1 (V : ℤ) then K (k-i) (s+i) else 0)/(M : ℝ) := by
  unfold finiteBlockAverage
  congr 1
  apply sum_congr rfl
  intro s _
  rw [sum_lag_pairs]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  by_cases h : k-i ∈ J <;> simp [h]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ShortLagRemoval.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem arithmetic_short_lags_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ H : ℕ, H ≤ auxiliaryCutoff B → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, ∀ τ C : ℝ, ∀ F : ℕ → ℂ,
      (∀ n, ‖F n‖ ≤ 2) →
      |∑ j ∈ nonzeroShortLags H, kernelLagCorrelation B L τ C T N j F| ≤
        K*(H : ℝ)/(T : ℝ)+ε := by
  obtain ⟨K,hK,hbound⟩ := finite_kernelLagCorrelation_bound hFord hM
  refine ⟨8*K*Real.exp 24, by positivity, ?_⟩
  filter_upwards [hbound] with B hB
  intro T hT hTs H hH ε hε
  have hJ : ∀ j ∈ nonzeroShortLags H, j ≠ 0 ∧ j.natAbs ≤ auxiliaryCutoff B := by
    intro j hj
    have h := mem_nonzeroShortLags.mp hj
    exact ⟨h.1,h.2.trans hH⟩
  filter_upwards [hB T hT hTs (nonzeroShortLags H) hJ ε hε] with N hN
  intro L τ C F hF
  apply (hN L τ C F hF).trans
  have h := mul_le_mul_of_nonneg_left (shortLag_singular_sum H)
    (show 0 ≤ 4*K/(T : ℝ) by positivity)
  have he : (4*K/(T : ℝ))*((2*Real.exp 24)*(H : ℝ)) =
      (8*K*Real.exp 24)*(H : ℝ)/(T : ℝ) := by ring
  rw [he] at h
  linarith only [h]

theorem graph_energy_eq_lag_correlations (B L : ℕ) (τ C : ℝ)
    (T N : ℕ) (F : ℕ → ℂ) :
    arithmeticOffDiagonalGraph B L τ C T N F/((B : ℝ)*T) =
      ∑ j ∈ Icc (-(T : ℤ)) T, kernelLagCorrelation B L τ C T N j F := by
  rw [arithmeticOffDiagonalGraph_kernel, sum_comm]
  unfold kernelLagCorrelation
  rw [← sum_div]
  ring

noncomputable def graphEnergyWithoutShortLags (B L : ℕ) (τ C : ℝ)
    (T N H : ℕ) (F : ℕ → ℂ) : ℝ :=
  ∑ j ∈ Icc (-(T : ℤ)) T\nonzeroShortLags H, kernelLagCorrelation B L τ C T N j F

theorem graph_short_lag_removal_identity (B L : ℕ) (τ C : ℝ)
    (T N H : ℕ) (hH : H ≤ T) (F : ℕ → ℂ) :
    arithmeticOffDiagonalGraph B L τ C T N F/((B : ℝ)*T) -
      graphEnergyWithoutShortLags B L τ C T N H F =
        ∑ j ∈ nonzeroShortLags H, kernelLagCorrelation B L τ C T N j F := by
  have hsub : nonzeroShortLags H ⊆ Icc (-(T : ℤ)) T := by
    intro j hj
    have hh := (mem_nonzeroShortLags.mp hj).2.trans hH
    have hab : |j| ≤ (T : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hh
    exact mem_Icc.mpr (abs_le.mp hab)
  have hs := sum_sdiff hsub (f := fun j => kernelLagCorrelation B L τ C T N j F)
  rw [graph_energy_eq_lag_correlations]
  unfold graphEnergyWithoutShortLags
  linarith

theorem arithmetic_short_lags_removable
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ H : ℕ, H ≤ T → H ≤ auxiliaryCutoff B → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, ∀ τ C : ℝ, ∀ F : ℕ → ℂ,
      (∀ n, ‖F n‖ ≤ 2) →
      |arithmeticOffDiagonalGraph B L τ C T N F/((B : ℝ)*T) -
        graphEnergyWithoutShortLags B L τ C T N H F| ≤ K*(H : ℝ)/(T : ℝ)+ε := by
  obtain ⟨K,hK,hbound⟩ := arithmetic_short_lags_bound hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro T hT hTs H hHT hHB ε hε
  filter_upwards [hB T hT hTs H hHB ε hε] with N hN
  intro L τ C F hF
  rw [graph_short_lag_removal_identity B L τ C T N H hHT F]
  exact hN L τ C F hF

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BlockEndpointLoss.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem kernelLagCorrelation_zero (B L : ℕ) (τ C : ℝ) (T N : ℕ)
    (F : ℕ → ℂ) : kernelLagCorrelation B L τ C T N 0 F = 0 := by
  simp [kernelLagCorrelation, rawArithmeticGraphKernel_zero_lag]

theorem graph_without_short_nonzero (B L : ℕ) (τ C : ℝ)
    (T N H : ℕ) (F : ℕ → ℂ) :
    graphEnergyWithoutShortLags B L τ C T N H F =
      ∑ j ∈ nonzeroShortLags T \ nonzeroShortLags H,
        kernelLagCorrelation B L τ C T N j F := by
  classical
  unfold graphEnergyWithoutShortLags nonzeroShortLags
  have he : (Icc (-(T : ℤ)) T \ (Icc (-(H : ℤ)) H).erase 0).erase 0 =
      (Icc (-(T : ℤ)) T).erase 0 \ (Icc (-(H : ℤ)) H).erase 0 := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_sdiff]
    tauto
  rw [← he, sum_erase_eq_sub]
  · simp [kernelLagCorrelation_zero]
  · simp

noncomputable def blockWeightedGraphEnergy (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (F : ℕ → ℂ) : ℝ :=
  ∑ j ∈ nonzeroShortLags T \ nonzeroShortLags H,
    (1-(j.natAbs : ℝ)/M)*kernelLagCorrelation B L τ C T N j F

theorem block_endpoint_loss_le (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (F : ℕ → ℂ) :
    |graphEnergyWithoutShortLags B L τ C T N H F -
      blockWeightedGraphEnergy B L τ C T N H M F| ≤
        ((T : ℝ)/M)*(∑ j ∈ nonzeroShortLags T,
          |kernelLagCorrelation B L τ C T N j F|) := by
  rw [graph_without_short_nonzero]
  unfold blockWeightedGraphEnergy
  rw [← sum_sub_distrib]
  have he (j : ℤ) : kernelLagCorrelation B L τ C T N j F -
      (1-(j.natAbs : ℝ)/M)*kernelLagCorrelation B L τ C T N j F =
      ((j.natAbs : ℝ)/M)*kernelLagCorrelation B L τ C T N j F := by ring
  simp_rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ nonzeroShortLags T \ nonzeroShortLags H,
        ((T : ℝ)/M)*|kernelLagCorrelation B L τ C T N j F| := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j.natAbs : ℝ)/M)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
      exact_mod_cast (mem_nonzeroShortLags.mp (mem_sdiff.mp hj).1).2
    _ ≤ ∑ j ∈ nonzeroShortLags T,
        ((T : ℝ)/M)*|kernelLagCorrelation B L τ C T N j F| := by
      apply sum_le_sum_of_subset_of_nonneg sdiff_subset
      intro j _ _
      positivity
    _ = _ := (mul_sum ..).symm

theorem arithmetic_block_endpoint_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      T ≤ auxiliaryCutoff B → ∀ M : ℕ, T ≤ M →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ H L : ℕ, ∀ τ C : ℝ, ∀ F : ℕ → ℂ, (∀ n, ‖F n‖ ≤ 2) →
      |graphEnergyWithoutShortLags B L τ C T N H F -
        blockWeightedGraphEnergy B L τ C T N H M F| ≤ K*T/M+ε := by
  obtain ⟨K,hK,hbound⟩ := finite_kernelLagCorrelation_absolute_bound hFord hMertens
  refine ⟨8*K*Real.exp 24, by positivity, ?_⟩
  filter_upwards [hbound] with B hB
  intro T hT hTs hTc M hTM ε hε
  have hJ : ∀ j ∈ nonzeroShortLags T, j ≠ 0 ∧ j.natAbs ≤ auxiliaryCutoff B := by
    intro j hj
    have h := mem_nonzeroShortLags.mp hj
    exact ⟨h.1,h.2.trans hTc⟩
  filter_upwards [hB T hT hTs (nonzeroShortLags T) hJ ε hε] with N hN
  intro H L τ C F hF
  have hmass := hN L τ C F hF
  have hs := mul_le_mul_of_nonneg_left (shortLag_singular_sum T)
    (show 0 ≤ 4*K/(T : ℝ) by positivity)
  have he : (4*K/(T : ℝ))*((2*Real.exp 24)*(T : ℝ)) = 8*K*Real.exp 24 := by
    field_simp
    ring
  rw [he] at hs
  have hmass' : (∑ j ∈ nonzeroShortLags T,
      |kernelLagCorrelation B L τ C T N j F|) ≤ 8*K*Real.exp 24+ε := by
    linarith only [hmass,hs]
  have hratio : (T : ℝ)/M ≤ 1 := by
    apply (div_le_one (by exact_mod_cast hT.trans_le hTM : (0 : ℝ) < M)).mpr
    exact_mod_cast hTM
  calc
    _ ≤ ((T : ℝ)/M)*(∑ j ∈ nonzeroShortLags T,
        |kernelLagCorrelation B L τ C T N j F|) := block_endpoint_loss_le ..
    _ ≤ ((T : ℝ)/M)*(8*K*Real.exp 24+ε) :=
      mul_le_mul_of_nonneg_left hmass' (by positivity)
    _ ≤ (8*K*Real.exp 24)*T/M+ε := by
      have hh := mul_le_mul_of_nonneg_right hratio hε.le
      calc
        _ = (8*K*Real.exp 24)*T/M+((T : ℝ)/M)*ε := by ring
        _ ≤ _ := by linarith only [hh]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ArithmeticBlockAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem sum_int_Icc_toNat (V : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 (V : ℤ), f n.toNat) = ∑ n ∈ Icc 1 V, f n := by
  apply sum_bij (fun n _ => n.toNat)
  · intro n hn
    have h := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro n hn m hm he
    have hn' := mem_Icc.mp hn
    have hm' := mem_Icc.mp hm
    omega
  · intro n hn
    refine ⟨(n : ℤ),?_,by simp⟩
    have h := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro n _
    rfl

noncomputable def arithmeticVertexCorrelation (B L : ℕ) (τ C : ℝ)
    (T N : ℕ) (F : ℕ → ℂ) (j n : ℤ) : ℝ :=
  (rawArithmeticGraphKernel B L τ C T N j n.toNat *
    (star (F n.toNat)*F ((n.toNat : ℤ)+j).toNat).re)/((B : ℝ)*T*N)

theorem sum_arithmeticVertexCorrelation (B L : ℕ) (τ C : ℝ)
    (T N : ℕ) (F : ℕ → ℂ) (j : ℤ) :
    (∑ n ∈ Icc 1 (arithmeticGraphVertexCap B N : ℤ),
      arithmeticVertexCorrelation B L τ C T N F j n) =
        kernelLagCorrelation B L τ C T N j F := by
  unfold arithmeticVertexCorrelation
  rw [sum_int_Icc_toNat (arithmeticGraphVertexCap B N) (fun n : ℕ =>
    (rawArithmeticGraphKernel B L τ C T N j n *
      (star (F n)*F ((n : ℤ)+j).toNat).re)/((B : ℝ)*T*N)), ← sum_div]
  rfl

noncomputable def arithmeticBlockAverage (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (F : ℕ → ℂ) : ℝ :=
  finiteBlockAverage M (arithmeticGraphVertexCap B N)
    (nonzeroShortLags T \ nonzeroShortLags H)
    (arithmeticVertexCorrelation B L τ C T N F)

theorem arithmeticBlockAverage_eq_weighted (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (hM : 0 < M) (hTM : T ≤ M) (F : ℕ → ℂ) :
    arithmeticBlockAverage B L τ C T N H M F =
      blockWeightedGraphEnergy B L τ C T N H M F := by
  unfold arithmeticBlockAverage blockWeightedGraphEnergy
  rw [finiteBlockAverage_eq M _ hM]
  · simp_rw [sum_arithmeticVertexCorrelation]
  · intro j hj
    exact ((mem_nonzeroShortLags.mp (mem_sdiff.mp hj).1).2).trans hTM

theorem arithmeticBlockAverage_square (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (F : ℕ → ℂ) :
    arithmeticBlockAverage B L τ C T N H M F =
      (∑ s ∈ blockOrigins M (arithmeticGraphVertexCap B N),
        ∑ i ∈ Icc 1 (M : ℤ), ∑ k ∈ Icc 1 (M : ℤ),
          if k-i ∈ nonzeroShortLags T \ nonzeroShortLags H ∧
              s+i ∈ Icc 1 (arithmeticGraphVertexCap B N : ℤ) then
            arithmeticVertexCorrelation B L τ C T N F (k-i) (s+i) else 0)/(M : ℝ) := by
  exact finiteBlockAverage_square ..

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BlockMatrixIndices.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

def blockIndexEquiv (M : ℕ) : Fin M ≃ (Icc (1 : ℤ) M) where
  toFun i := ⟨(i.val : ℤ)+1, mem_Icc.mpr ⟨by omega,by have h := i.isLt; omega⟩⟩
  invFun i := ⟨(i.val-1).toNat,by have h := mem_Icc.mp i.property; omega⟩
  left_inv i := by apply Fin.ext; simp
  right_inv i := by apply Subtype.ext; have h := mem_Icc.mp i.property; dsimp; omega

theorem sum_block_indices (M : ℕ) (f : ℤ → ℝ) :
    (∑ i : Fin M, f ((i.val : ℤ)+1)) = ∑ i ∈ Icc (1 : ℤ) M, f i := by
  calc
    _ = ∑ i : (Icc (1 : ℤ) M), f i.val := (blockIndexEquiv M).sum_comp (fun i => f i.val)
    _ = _ := sum_coe_sort _ _

end JointDickman

end OAI

end
