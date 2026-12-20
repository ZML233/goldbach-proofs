import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleBigO
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MellinProductSamples
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticGraphSymmetry
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidateSquareMoment
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BlockOriginSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstPairMassBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeHankelExpansion
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTRamareMeanError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwistedBinDistance
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszSecantBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SiteConditionedError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidateExpectedDegree

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RamareProductIntegral.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology


theorem ramare_product_sparse_integral (B : ℝ) (hB : 1 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ᶠ a : ℝ in atTop, ∀ (N : ℕ) (P Q : Finset ℕ) (F f : ℕ → ℂ),
      1 ≤ a → 2 ≤ (N:ℝ)/a → OneBounded F → OneBounded f →
      (∀ p ∈ Q, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*a) →
      ∀ (E : Set ℝ) (T τ b K : ℝ), MeasurableSet E → 0 ≤ T → 0 ≤ τ →
      E ⊆ Set.Ioc (-T) T → 2*T ≤ a^B →
      let Qf := mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
        (fun p => -Real.log (p:ℝ))
      (∀ U : Finset ℝ, (∀ t ∈ U, t ∈ E) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) →
        (U.card:ℝ) ≤ K ∧ ((U.filter (fun t => τ < ‖Qf t‖)).card:ℝ) ≤ a^γ) →
      (∀ t ∈ E, τ < ‖Qf t‖ → ‖mrtCofactorPolynomial P F N a t‖ ≤ b) →
      (∫ t in E, ‖Qf t*mrtCofactorPolynomial P F N a t‖^2) ≤
        2*(τ^2*(48000*(2*(1+Real.log (2*T+1))+K*Real.sqrt (2*T)*a/N))+
          b^2*(C/(Real.log a)^2)) := by
  obtain ⟨C,γ,hC,hγ,hsample⟩ := ramare_product_sparse_samples B hB
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [hsample] with a haSample
  intro N P Q F f ha hx hF hf hQ E T τ b K hEm hT hτ hET hTB Qf hcard hb
  apply bounded_integral_le_twice_samples E hEm _
    (((mrtExponentialPolynomial_continuous _ _ _).mul
      (mrtCofactorPolynomial_continuous P F N a)).norm.pow 2)
    (fun _ _ => sq_nonneg _) hT hET
  intro U hUE hsep
  obtain ⟨hK,hγU⟩ := hcard U hUE hsep
  have hdiam : ∀ x ∈ U, ∀ y ∈ U, |x-y| ≤ 2*T := by
    intro x hx y hy
    obtain ⟨hxlo,hxhi⟩ := hET (hUE x hx)
    obtain ⟨hylo,hyhi⟩ := hET (hUE y hy)
    apply abs_le.mpr
    constructor <;> linarith
  have hh := haSample N P Q F f ha hx hF hf hQ U (2*T) τ b
    (by positivity) hτ hsep hdiam hTB hγU
    (fun t ht hqt => hb t (hUE t ht) hqt)
  apply hh.trans
  gcongr

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RamareIntegralBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology

theorem ramare_product_integral_bound (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℝ in atTop,
      ∀ (N : ℕ) (P Q : Finset ℕ) (F f : ℕ → ℂ),
      1 ≤ a → 2 ≤ (N:ℝ)/a → OneBounded F → OneBounded f →
      (∀ p ∈ Q, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*a) →
      ∀ (E : Set ℝ) (T b K : ℝ), MeasurableSet E → 0 ≤ T →
      E ⊆ Set.Ioc (-T) T → 2*T ≤ a^B →
      (∀ U : Finset ℝ, (∀ t ∈ U, t ∈ E) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) → (U.card:ℝ) ≤ K) →
      (∀ t ∈ E, ‖mrtCofactorPolynomial P F N a t‖ ≤ b) →
      (∫ t in E, ‖mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
        (fun p => -Real.log (p:ℝ)) t*mrtCofactorPolynomial P F N a t‖^2) ≤
        2*((((Real.log a)^10)⁻¹)^2*
          (48000*(2*(1+Real.log (2*T+1))+K*Real.sqrt (2*T)*a/N))+
          b^2*(C/(Real.log a)^2)) := by
  obtain ⟨C,γ,hC,hγ,hbound⟩ := ramare_product_sparse_integral B hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,auxiliary_large_samples B hB hγ] with a haBound haLarge
  intro N P Q F f ha hx hF hf hQ E T b K hEm hT hET hTB hcard hb
  apply haBound N P Q F f ha hx hF hf hQ E T (((Real.log a)^10)⁻¹) b K
    hEm hT (by positivity) hET hTB
  · intro U hUE hsep
    refine ⟨hcard U hUE hsep,?_⟩
    apply haLarge Q hQ f hf U hsep
    intro t ht
    obtain ⟨hlo,hhi⟩ := hET (hUE t ht)
    have htT : |t| ≤ T := abs_le.mpr ⟨by linarith,by linarith⟩
    exact htT.trans (by linarith)
  · intro t ht _
    exact hb t ht

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateFiniteCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem divisorEdgeNew_iff_threshold {a b c n m N : ℕ} {j : ℤ}
    (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hba : b ≤ a)
    (hn : 0 < n) (hbn : b ∣ n) (han : (a : ℤ) ∣ (n : ℤ)+j)
    (hm : divisorEdgeInverse a b c n = m) (he : c*n = a*b*m+b) :
    n ∈ divisorEdgeNew a b c N j ↔ c*n < b*(N+1) := by
  have hcut : c*n < b*(N+1) ↔ a*m < N := by
    rw [he]
    constructor <;> intro h <;> nlinarith
  rw [hcut]
  constructor
  · intro h
    simpa only [hm] using (mem_filter.mp h).2.2.2.1
  · intro h
    have hbm : b*m < N := (Nat.mul_le_mul_right m hba).trans_lt h
    have hnN : n ≤ b*N := by
      have h1 : a*m+1 ≤ N := h
      have h2 : c*n ≤ b*N := by nlinarith
      have h3 : n ≤ c*n := Nat.le_mul_of_pos_left n hc
      exact h3.trans h2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hnN⟩,hbn,han,
      by simpa only [hm] using h,by simpa only [hm] using hbm⟩

theorem candidateGraphTriple_edge_iff {B L T H M u N : ℕ} {τ C : ℝ}
    (hT : T ≤ auxiliaryCutoff B) {e : BlockCandidateIndex M}
    (he : e ∈ blockCandidates B L T H M τ C
      (fun i => coefficientPrimeSet B (u+(i.val+1)))) :
    u+(e.1.1.val+1) ∈ graphTripleEdges N (candidateGraphTriple B e) ↔
      candidateQuotient e*(u+(e.1.1.val+1)) < candidateLow e*(N+1) := by
  obtain ⟨hs,ha⟩ := mem_blockCandidates.mp he
  have hlo := (mem_endpointSplits.mp hs.1).1
  have hhi := (mem_endpointSplits.mp hs.2).1
  have hloP := hlo.trans (show coefficientPrimeSet B (u+(e.1.1.val+1)) ⊆ auxiliaryPrimes B
    from filter_subset _ _)
  have hhiP := hhi.trans (show coefficientPrimeSet B (u+(e.1.2.val+1)) ⊆ auxiliaryPrimes B
    from filter_subset _ _)
  have hb : 0 < candidateLow e := prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hloP hp)).pos)
  have haa : 0 < candidateHigh e := prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hhiP hp)).pos)
  have hbd : candidateLow e ∣ u+(e.1.1.val+1) := (primeProduct_dvd_site_iff hloP).mpr hlo
  have had : candidateHigh e ∣ u+(e.1.2.val+1) := (primeProduct_dvd_site_iff hhiP).mpr hhi
  have hshift : ((u+(e.1.1.val+1) : ℕ) : ℤ)+(candidateLag e : ℤ) =
      (u+(e.1.2.val+1) : ℕ) := by
    rw [show (candidateLag e : ℤ) = (e.1.2.val : ℤ)-e.1.1.val from Int.ofNat_sub ha.1.le]
    push_cast
    ring
  have hcoeff := ha.2.2.2.2.2.2.2.2.1
  unfold graphTripleEdges
  rw [candidateGraphTriple_lag ha]
  change _ ∈ divisorEdgeNew (candidateHigh e) (candidateLow e)
    (∏ p ∈ coefficientPrimeSet B (candidateQuotient e), p) N (candidateLag e) ↔ _
  rw [← hcoeff]
  apply divisorEdgeNew_iff_threshold haa hb ha.2.2.2.1
    (by have := ha.2.2.2.2.1; omega) (by omega) hbd
    (by rw [hshift]; exact_mod_cast had) rfl
  exact (candidateArithmeticQuotient_equation hT he).symm

noncomputable def finiteCandidateCutoff {M : ℕ} (B T N u : ℕ)
    (e : BlockCandidateIndex M) : ℝ :=
  if candidateQuotient e*(u+(e.1.1.val+1)) < candidateLow e*(N+1) then
    candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e else 0

theorem finiteCandidateCutoff_bounds {M : ℕ} (B T N u : ℕ) (e : BlockCandidateIndex M) :
    0 ≤ finiteCandidateCutoff B T N u e ∧ finiteCandidateCutoff B T N u e ≤ 1 := by
  unfold finiteCandidateCutoff candidateCutoff amplificationOuterWeight amplificationInnerWeight
  split_ifs
  · have h1 := amplificationBump_bounds (Real.log (candidateQuotient e)/(B : ℝ))
    have h2 := amplificationBump_bounds ((candidateHigh e : ℝ)/(T*candidateQuotient e))
    have h3 := amplificationBump_bounds ((candidateLow e : ℝ)/(T*candidateQuotient e))
    exact ⟨mul_nonneg (mul_nonneg h1.1 h2.1) h3.1,
      (mul_le_mul (mul_le_mul h1.2 h2.2 h2.1 (by norm_num)) h3.2 h3.1 (by norm_num)).trans_eq (by norm_num)⟩
  · exact ⟨le_rfl,by norm_num⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RegularizedProductWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
noncomputable def regularizedProductWeight (B L j : ℕ) (τ C : ℝ) (T V : ℕ)
    (a b : ℕ) : ℝ :=
  B*∑ c ∈ Ioc 0 V, if coefficientTripleRegular B L τ C a b c then
    amplificationScalarWeight B j T c b a else 0

open Classical in
theorem regularizedProductWeight_bounds (B L j : ℕ) (τ C : ℝ) (T V a b : ℕ) :
    0 ≤ regularizedProductWeight B L j τ C T V a b ∧
      regularizedProductWeight B L j τ C T V a b ≤ amplificationProductWeight B j T V a b := by
  unfold regularizedProductWeight amplificationProductWeight
  have hterm (c : ℕ) :
      0 ≤ (if coefficientTripleRegular B L τ C a b c then amplificationScalarWeight B j T c b a else 0) ∧
      (if coefficientTripleRegular B L τ C a b c then amplificationScalarWeight B j T c b a else 0) ≤
        amplificationScalarWeight B j T c b a := by
    split_ifs
    · exact ⟨(amplificationScalarWeight_bounds ..).1,le_rfl⟩
    · exact ⟨le_rfl,(amplificationScalarWeight_bounds ..).1⟩
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun c _ => (hterm c).1)),
    mul_le_mul_of_nonneg_left (sum_le_sum (fun c _ => (hterm c).2)) (Nat.cast_nonneg _)⟩

open Classical in
theorem candidateRetainedWeight_eq_product (B L j : ℕ) (τ C : ℝ) (T V : ℕ)
    {A D : Finset ℕ} (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B) :
    candidateRetainedWeight B L j τ C T V A D =
      if (∏ p ∈ A,p).Coprime (∏ p ∈ D,p) then
        regularizedProductWeight B L j τ C T V (∏ p ∈ D,p) (∏ p ∈ A,p) else 0 := by
  unfold candidateRetainedWeight regularizedProductWeight regularArithmeticScalar
  simp only [coefficientTripleRegular,coefficientPrimeSet_primeProduct hA,
    coefficientPrimeSet_primeProduct hD]
  by_cases hc : (∏ p ∈ A,p).Coprime (∏ p ∈ D,p)
  · simp_rw [ite_and,ite_eq_left hc]
    by_cases ha : RegularPrimeSet B L τ C A
    all_goals by_cases hd : RegularPrimeSet B L τ C D
    all_goals simp only [ha,hd,ite_true,ite_false,sum_const_zero,mul_zero]
  · simp_rw [ite_and,ite_eq_right hc]
    simp only [sum_const_zero,mul_zero,ite_self]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateProductMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem candidateRetainedMean_eq_product (B L j : ℕ) (τ C : ℝ) (T V : ℕ)
    (g h : Finset ℕ → ℝ) :
    subsetKernelBilinear B g h (retainedSubsetKernel (auxiliaryPrimes B)
      (candidateRetainedWeight B L j τ C T V)) =
    ∑ a ∈ primeSplitProductSupport (auxiliaryPrimes B),
      ∑ b ∈ primeSplitProductSupport (auxiliaryPrimes B),
        if b.Coprime a then signedSplitProductMass (auxiliaryPrimes B) h a*
          signedSplitProductMass (auxiliaryPrimes B) g b*
          regularizedProductWeight B L j τ C T V a b else 0 := by
  have hk : retainedSubsetKernel (auxiliaryPrimes B) (candidateRetainedWeight B L j τ C T V) =
      retainedSubsetKernel (auxiliaryPrimes B) (fun A D =>
        if (∏ p ∈ A,p).Coprime (∏ p ∈ D,p) then
          regularizedProductWeight B L j τ C T V (∏ p ∈ D,p) (∏ p ∈ A,p) else 0) := by
    funext S R
    unfold retainedSubsetKernel
    apply sum_congr rfl
    intro A hA
    apply sum_congr rfl
    intro D hD
    rw [candidateRetainedWeight_eq_product B L j τ C T V (mem_powerset.mp hA) (mem_powerset.mp hD)]
  rw [hk,subsetKernel_product_mean B g h (fun b a =>
    if b.Coprime a then regularizedProductWeight B L j τ C T V a b else 0),sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases hc : b.Coprime a
  · rw [ite_eq_left hc,ite_eq_left hc]
    ring
  · rw [ite_eq_right hc,ite_eq_right hc,mul_zero]

open Classical in
theorem signedProductPair_sum_on (P : Finset ℕ) (g h : Finset ℕ → ℝ)
    (f : ℕ → ℕ → ℝ) (I : Finset ℕ) (hI : primeSplitProductSupport P ⊆ I) :
    (∑ a ∈ I, ∑ b ∈ I, signedSplitProductMass P g a*signedSplitProductMass P h b*f a b) =
    ∑ a ∈ primeSplitProductSupport P, ∑ b ∈ primeSplitProductSupport P,
      signedSplitProductMass P g a*signedSplitProductMass P h b*f a b := by
  symm
  calc
    _ = ∑ a ∈ I, ∑ b ∈ primeSplitProductSupport P,
        signedSplitProductMass P g a*signedSplitProductMass P h b*f a b := by
      apply sum_subset hI
      intro a _ ha
      rw [signedSplitProductMass_zero_off_support P g a ha]
      simp only [zero_mul,sum_const_zero]
    _ = _ := by
      apply sum_congr rfl
      intro a _
      apply sum_subset hI
      intro b _ hb
      rw [signedSplitProductMass_zero_off_support P h b hb]
      simp only [mul_zero,zero_mul]

open Classical in
theorem regularizedAmplificationArithmeticSum_eq_product (B L j : ℕ) (τ C : ℝ)
    (T U V : ℕ) (hU : (∏ p ∈ auxiliaryPrimes B,p) ≤ U)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    regularizedAmplificationArithmeticSum B L j τ C T U V g h =
    ∑ a ∈ primeSplitProductSupport (auxiliaryPrimes B),
      ∑ b ∈ primeSplitProductSupport (auxiliaryPrimes B),
        signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) a*
        signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) b*
        regularizedProductWeight B L j τ C T V a b := by
  rw [← signedProductPair_sum_on (auxiliaryPrimes B) _ _ _ (Ioc 0 U)
    (primeSplitProductSupport_subset_Ioc (auxiliaryPrimes_prime B) hU)]
  unfold regularizedAmplificationArithmeticSum regularizedProductWeight
  simp_rw [amplificationArithmeticTerm_factor,mul_sum]
  conv_lhs => arg 2; ext c; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  split_ifs <;> ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedCandidateProduct.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

noncomputable def weightedCandidateRetained (B L j : ℕ) (τ C : ℝ) (T V : ℕ)
    (q : ℕ → ℕ → ℝ) (A D : Finset ℕ) : ℝ :=
  candidateRetainedWeight B L j τ C T V A D*q (∏ p ∈ D,p) (∏ p ∈ A,p)

open Classical in
theorem weightedCandidateRetained_mean (B L j : ℕ) (τ C : ℝ) (T V : ℕ)
    (q : ℕ → ℕ → ℝ) (g h : Finset ℕ → ℝ) :
    subsetKernelBilinear B g h (retainedSubsetKernel (auxiliaryPrimes B)
      (weightedCandidateRetained B L j τ C T V q)) =
    ∑ a ∈ primeSplitProductSupport (auxiliaryPrimes B),
      ∑ b ∈ primeSplitProductSupport (auxiliaryPrimes B),
        if b.Coprime a then signedSplitProductMass (auxiliaryPrimes B) h a*
          signedSplitProductMass (auxiliaryPrimes B) g b*
          (regularizedProductWeight B L j τ C T V a b*q a b) else 0 := by
  have hk : retainedSubsetKernel (auxiliaryPrimes B) (weightedCandidateRetained B L j τ C T V q) =
      retainedSubsetKernel (auxiliaryPrimes B) (fun A D =>
        if (∏ p ∈ A,p).Coprime (∏ p ∈ D,p) then
          regularizedProductWeight B L j τ C T V (∏ p ∈ D,p) (∏ p ∈ A,p)*
            q (∏ p ∈ D,p) (∏ p ∈ A,p) else 0) := by
    funext S R
    unfold retainedSubsetKernel
    apply sum_congr rfl
    intro A hA
    apply sum_congr rfl
    intro D hD
    rw [weightedCandidateRetained,candidateRetainedWeight_eq_product B L j τ C T V
      (mem_powerset.mp hA) (mem_powerset.mp hD)]
    dsimp only
    by_cases hc : (∏ p ∈ A,p).Coprime (∏ p ∈ D,p)
    · rw [ite_eq_left hc,ite_eq_left hc]
    · rw [ite_eq_right hc,ite_eq_right hc,zero_mul]
  rw [hk,subsetKernel_product_mean B g h (fun b a =>
    if b.Coprime a then regularizedProductWeight B L j τ C T V a b*q a b else 0),sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases hc : b.Coprime a
  · rw [ite_eq_left hc,ite_eq_left hc]
    ring
  · rw [ite_eq_right hc,ite_eq_right hc,mul_zero]

open Classical in
noncomputable def weightedAmplificationArithmeticSum (B j : ℕ) (T : ℝ) (U V : ℕ)
    (q : ℕ → ℕ → ℝ) (g h : (auxiliaryPrimes B → Bool) → ℝ) : ℝ :=
  B*∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
    amplificationArithmeticTerm B j T g h c b a*q a b

open Classical in
noncomputable def weightedRegularizedArithmeticSum (B L j : ℕ) (τ C T : ℝ) (U V : ℕ)
    (q : ℕ → ℕ → ℝ) (g h : (auxiliaryPrimes B → Bool) → ℝ) : ℝ :=
  B*∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
    if coefficientTripleRegular B L τ C a b c then
      amplificationArithmeticTerm B j T g h c b a*q a b else 0

open Classical in
theorem weightedRegularizedArithmeticSum_eq_product (B L j : ℕ) (τ C : ℝ)
    (T U V : ℕ) (hU : (∏ p ∈ auxiliaryPrimes B,p) ≤ U)
    (q : ℕ → ℕ → ℝ) (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    weightedRegularizedArithmeticSum B L j τ C T U V q g h =
    ∑ a ∈ primeSplitProductSupport (auxiliaryPrimes B),
      ∑ b ∈ primeSplitProductSupport (auxiliaryPrimes B),
        signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) a*
        signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) b*
        (regularizedProductWeight B L j τ C T V a b*q a b) := by
  rw [← signedProductPair_sum_on (auxiliaryPrimes B) _ _ _ (Ioc 0 U)
    (primeSplitProductSupport_subset_Ioc (auxiliaryPrimes_prime B) hU)]
  unfold weightedRegularizedArithmeticSum regularizedProductWeight
  simp_rw [amplificationArithmeticTerm_factor,mul_sum,sum_mul]
  conv_lhs => arg 2; ext c; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [mul_sum]
  apply sum_congr rfl
  intro c _
  split_ifs <;> ring

open Classical in
theorem weighted_amplification_regularization_error (B L j : ℕ) (τ C T : ℝ) (U V : ℕ)
    (q : ℕ → ℕ → ℝ) (hq : ∀ a b, |q a b| ≤ 1)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    |weightedAmplificationArithmeticSum B j T U V q g h-
        weightedRegularizedArithmeticSum B L j τ C T U V q g h| ≤
      ∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
        discardedAmplificationTerm B L j τ C T g h c b a := by
  unfold weightedAmplificationArithmeticSum weightedRegularizedArithmeticSum
  simp_rw [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro c _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro b _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a _
  unfold discardedAmplificationTerm
  split_ifs
  · simp
  · simp only [mul_zero,sub_zero]
    rw [← mul_assoc,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hq a b) (abs_nonneg _)).trans_eq (mul_one _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedCandidateGcd.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
theorem weightedCandidateMean_coprime_error {B j : ℕ} (hB : 0 < B) (hj : 0 < j)
    (L T U V : ℕ) (τ C : ℝ) (hU : (∏ p ∈ auxiliaryPrimes B,p) ≤ U)
    (q : ℕ → ℕ → ℝ) (hq : ∀ a b, |q a b| ≤ 1)
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1) :
    |subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g) (subsetSiteTest (auxiliaryPrimes B) h)
        (retainedSubsetKernel (auxiliaryPrimes B) (weightedCandidateRetained B L j τ C T V q))-
      weightedRegularizedArithmeticSum B L j τ C T U V q h g| ≤
      ((B : ℝ)*coefficientScale B)/(4*(auxiliaryCutoff B : ℝ)) := by
  rw [abs_sub_comm,weightedRegularizedArithmeticSum_eq_product B L j τ C T U V hU,
    weightedCandidateRetained_mean]
  have he :
      (∑ a ∈ primeSplitProductSupport (auxiliaryPrimes B),
        ∑ b ∈ primeSplitProductSupport (auxiliaryPrimes B),
          if b.Coprime a then
            signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) a*
            signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) b*
            (regularizedProductWeight B L j τ C T V a b*q a b) else 0) =
      ∑ a ∈ primeSplitProductSupport (auxiliaryPrimes B),
        ∑ b ∈ primeSplitProductSupport (auxiliaryPrimes B),
          if a.Coprime b then
            signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) a*
            signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) b*
            (regularizedProductWeight B L j τ C T V a b*q a b) else 0 := by
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases hc : a.Coprime b
    · rw [ite_eq_left hc.symm,ite_eq_left hc]
    · rw [ite_eq_right (fun hba => hc hba.symm),ite_eq_right hc]
  rw [he]
  apply signedPrimeProductPair_coprime_error (auxiliaryPrimes B) (auxiliaryPrimes_prime B)
    (show auxiliaryCutoff B ≠ 0 by exact pow_ne_zero _ (Nat.ne_of_gt hB))
    (fun p hp => by exact_mod_cast (mem_filter.mp hp).2) h g hh hg
    (fun a b => regularizedProductWeight B L j τ C T V a b*q a b) (mul_nonneg (Nat.cast_nonneg _) (coefficientScale_nonneg B))
  intro a b
  rw [abs_mul,abs_of_nonneg (regularizedProductWeight_bounds B L j τ C T V a b).1]
  calc
    _ ≤ regularizedProductWeight B L j τ C T V a b := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hq a b)
        (regularizedProductWeight_bounds B L j τ C T V a b).1
    _ ≤ _ := (regularizedProductWeight_bounds B L j τ C T V a b).2.trans
      (amplificationProductWeight_bounds B hj T V a b).2

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateMeanBridge.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem candidateSiteKernel_eq_remainderKernel {B L T H M V : ℕ} {τ C : ℝ}
    (hB : 1 < B) (hT : 0 < T) (hV : ⌊Real.exp (2*(B : ℝ))⌋₊ ≤ V)
    (i t : Fin M) (hit : i < t) (hH : H < t.val-i.val) (hjT : t.val-i.val < T)
    {S R : Finset ℕ} (hS : S ⊆ auxiliaryPrimes B) (hR : R ⊆ auxiliaryPrimes B) :
    candidateSiteKernel B L T H M τ C
      (candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T)) i t S R =
    independentRootMean B L τ C*
      regularRemainderKernel B L τ C (candidateRetainedWeight B L (t.val-i.val) τ C T V) S R := by
  rw [candidateSiteKernel_eq_regularArithmetic hB hT hV i t hit hH hjT hS hR,
    regularRetainedArithmeticKernel_eq]

open Classical in
theorem amplification_positive_product_mass (B j T U V : ℕ)
    (hU : (∏ p ∈ auxiliaryPrimes B,p) ≤ U) :
    (∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) A*
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) D*
      amplificationProductWeight B j T V (∏ p ∈ D,p) (∏ p ∈ A,p)) =
      amplificationArithmeticSum B j T U V (fun _ => 1) (fun _ => 1) := by
  have hs := amplificationArithmeticSum_eq_fairKernel B j T U V hU (fun _ => 1) (fun _ => 1)
  rw [amplificationFairKernel_product_expectation] at hs
  have htest : subsetSiteTest (auxiliaryPrimes B) (fun _ => (1 : ℝ)) = (fun _ => 1) := rfl
  rw [htest] at hs
  simp_rw [signedSplitProductMass_one] at hs
  rw [hs,primeProductMass_pair_sum_test (auxiliaryPrimes B) (auxiliaryPrimes_prime B)]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro D _
  ring

open Classical in
theorem candidateRetainedWeight_positive_mass_le (B L j T U V : ℕ) (τ C : ℝ)
    (hU : (∏ p ∈ auxiliaryPrimes B,p) ≤ U) :
    (∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) A*
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) D*
      candidateRetainedWeight B L j τ C T V A D) ≤
      amplificationArithmeticSum B j T U V (fun _ => 1) (fun _ => 1) := by
  rw [← amplification_positive_product_mass B j T U V hU]
  apply sum_le_sum
  intro A hA
  apply sum_le_sum
  intro D hD
  have hq : ∀ p ∈ auxiliaryPrimes B, 0 ≤ (1/2 : ℝ)/p ∧ (1/2 : ℝ)/p ≤ 1 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).two_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  exact mul_le_mul_of_nonneg_left (candidateRetainedWeight_bounds B L j τ C T V A D).2
    (mul_nonneg (bernoulliSubsetMass_nonneg (mem_powerset.mp hA) hq)
      (bernoulliSubsetMass_nonneg (mem_powerset.mp hD) hq))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateRemainderRemoval.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
theorem candidate_remainder_removal
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, ∀ τ : ℝ, 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ C : ℝ, 0 ≤ C → ∀ j T U V : ℕ,
          0 < T → Real.log T ≤ (B : ℝ)/10 → (∏ p ∈ auxiliaryPrimes B,p) ≤ U →
          ∀ g h : Finset ℕ → ℝ, (∀ S, |g S| ≤ 1) → (∀ R, |h R| ≤ 1) →
          |subsetKernelBilinear B g h (retainedSubsetKernel (auxiliaryPrimes B)
              (candidateRetainedWeight B L j τ C T V))-
            subsetKernelBilinear B g h (regularRemainderKernel B L τ C
              (candidateRetainedWeight B L j τ C T V))| ≤
          K*(ε B+Real.exp (-(1/10 : ℝ)*C))*
            amplificationArithmeticSum B j T U V (fun _ => 1) (fun _ => 1) := by
  obtain ⟨K,hK,hloss⟩ := remainderKernel_regularity_estimate hM
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hloss⟩ := hloss L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hloss,eventually_ge_atTop 30] with B hb hB
  intro C hC j T U V hT hlog hU g h hg hh
  have he := hb C hC (candidateRetainedWeight B L j τ C T V)
    (fun A _ D _ => (candidateRetainedWeight_bounds B L j τ C T V A D).1)
    (fun A _ D _ hne => candidateRetainedWeight_support hB hT hlog hne) g h hg hh
  exact he.trans (mul_le_mul_of_nonneg_left
    (candidateRetainedWeight_positive_mass_le B L j T U V τ C hU)
    (mul_nonneg hK.le (add_nonneg (hε0 B) (Real.exp_pos _).le)))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MiddleCountPrefix.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology Classical

lemma prime_divisor_count_prime_pow_outside (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hp : p.Prime) (hpP : p ∉ P) (k : ℕ) :
    finitePrimeDivisorCount P (p^k) = 0 := by
  unfold finitePrimeDivisorCount
  apply sum_eq_zero
  intro q hq
  apply ite_eq_right
  intro hd
  have hqp : q ∣ p := (hP q hq).dvd_of_dvd_pow hd
  have he : q = p := ((Nat.dvd_prime hp).mp hqp).resolve_left (hP q hq).ne_one
  exact hpP (he ▸ hq)

theorem middle_frequency_count_prefix {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ) (P : Finset ℕ),
      F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → F (p^k) = 1) →
      (∀ p ∈ P, p.Prime ∧ (N:ℝ)^c < (p:ℝ)) →
      ∀ t : ℝ, (Real.log N)^((1:ℝ)/16) ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖∑ n ∈ Icc 1 N, (F n*halaszPowerPhase t n)/
        ((finitePrimeDivisorCount P n:ℂ)+1)‖/(N:ℝ) ≤ ε := by
  filter_upwards [rough_middle_frequency_small_primes hc hc1 hε,eventually_ge_atTop 1]
    with N hN hN1
  intro F P hF1 hFm hFb hsmall hP t htlo hthi
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply (div_le_iff₀ hNp).mpr
  apply mrt_reciprocal_count_polynomial_bound
  intro u hu hu1
  let G := mrtCountMaskedCoefficient F P u
  have hG1 : G 1 = 1 := by
    simp only [G,mrtCountMaskedCoefficient,hF1,mrtCountMask_one P (fun p hp => (hP p hp).1),
      Complex.ofReal_one,mul_one]
  have hGm : Multiplicative G := hFm.mrtCountMaskedCoefficient P (fun p hp => (hP p hp).1) u
  have hGb : OneBounded G := hFb.mrtCountMaskedCoefficient P hu hu1
  have hGl : ∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → G (p^k) = 1 := by
    intro p k hp hpc hpk
    have hpP : p ∉ P := fun h => (not_lt_of_ge hpc) (hP p h).2
    simp only [G,mrtCountMaskedCoefficient,mrtCountMask,
      prime_divisor_count_prime_pow_outside P (fun p hp => (hP p hp).1) hp hpP k,
      pow_zero,Complex.ofReal_one,mul_one,hsmall p k hp hpc hpk]
  have hb := (div_le_iff₀ hNp).mp (hN G hG1 hGm hGb hGl t htlo hthi)
  convert hb using 1
  congr 1
  unfold halaszPhaseMean
  apply sum_congr rfl
  intro n _
  dsimp [G,mrtCountMaskedCoefficient]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteWeightPhase.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical

lemma finitePrimeDivisorCount_mul_invariant (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {d : ℕ} (hd : ∀ p ∈ P, ¬p ∣ d) (n : ℕ) :
    finitePrimeDivisorCount P (d*n) = finitePrimeDivisorCount P n := by
  unfold finitePrimeDivisorCount
  apply sum_congr rfl
  intro p hp
  simp only [(hP p hp).dvd_mul, hd p hp, false_or]


theorem finite_weight_count_phase_expansion (E P : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) (hP : ∀ p ∈ P, p.Prime)
    (hdis : Disjoint E P) (w : ℕ → ℝ) (F : ℕ → ℂ)
    (hF : ∀ D ∈ E.powerset, ∀ n : ℕ, 0 < n →
      F ((∏ p ∈ D, p)*n) = F n) (t : ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (F n*(finitePrimeWeight E w n:ℂ)*halaszPowerPhase t n)/
      ((finitePrimeDivisorCount P n:ℂ)+1)) =
    ∑ D ∈ E.powerset, ((∏ p ∈ D, (w p-1):ℝ):ℂ)*
      halaszPowerPhase t (∏ p ∈ D, (p:ℝ))*
      ∑ n ∈ Icc 1 (N/(∏ p ∈ D, p)),
        (F n*halaszPowerPhase t n)/((finitePrimeDivisorCount P n:ℂ)+1) := by
  have he n (hn : n ∈ Icc 1 N) : (finitePrimeWeight E w n:ℂ) =
      ∑ D ∈ E.powerset, if (∏ p ∈ D, p) ∣ n then
        ((∏ p ∈ D, (w p-1):ℝ):ℂ) else 0 := by
    rw [finitePrimeWeight_expansion hE w (by have := (mem_Icc.mp hn).1; omega)]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    apply sum_congr rfl
    intro D _
    split_ifs <;> simp
  trans ∑ n ∈ Icc 1 N,
    (F n*(∑ D ∈ E.powerset, if (∏ p ∈ D, p) ∣ n then
      ((∏ p ∈ D, (w p-1):ℝ):ℂ) else 0)*halaszPowerPhase t n)/
        ((finitePrimeDivisorCount P n:ℂ)+1)
  · apply sum_congr rfl
    intro n hn
    rw [he n hn]
  simp only [mul_sum, sum_mul, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  let d := ∏ p ∈ D, p
  have hd : 0 < d := prod_pos (fun p hp => (hE p (mem_powerset.mp hD hp)).pos)
  have hnot : ∀ p ∈ P, ¬p ∣ d := by
    intro p hp hpd
    obtain ⟨q,hq,hpq⟩ := ((hP p hp).prime.dvd_finsetProd_iff id).mp hpd
    have heq : p=q := ((Nat.dvd_prime (hE q (mem_powerset.mp hD hq))).mp hpq).resolve_left
      (hP p hp).ne_one
    exact (disjoint_left.mp hdis (mem_powerset.mp hD hq) (heq ▸ hp))
  have hs : (∑ n ∈ Icc 1 N,
      F n*(if d ∣ n then ((∏ p ∈ D, (w p-1):ℝ):ℂ) else 0)*halaszPowerPhase t n /
        ((finitePrimeDivisorCount P n:ℂ)+1)) =
      ∑ n ∈ Icc 1 N, if d ∣ n then
        ((∏ p ∈ D, (w p-1):ℝ):ℂ)*
          (F n*halaszPowerPhase t n / ((finitePrimeDivisorCount P n:ℂ)+1)) else 0 := by
    apply sum_congr rfl
    intro n _
    split_ifs <;> ring
  rw [hs,sum_Icc_dvd_reindex hd]
  apply sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  rw [hF D hD n hn0,finitePrimeDivisorCount_mul_invariant P hP hnot,
    Nat.cast_mul,halasz_power_phase_mul t _ _ (by exact_mod_cast hd)
      (by exact_mod_cast hn0),Nat.cast_prod]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CanonicalAffineCost.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter TwoPointCorrelations
open scoped Topology

noncomputable def canonicalAffineBase (C H : ℝ) : ℝ :=
  5632*Real.exp 1*(8/mellinFirstPrime H+4/mellinResolution H)+
    2048*Real.exp 2/mellinResolution H+4/mellinFirstPrime H+
    96*Real.exp 1*C*Real.log (mellinFirstPrime H)/Real.log (mellinLastPrime H)

noncomputable def canonicalAffineSlope (C H : ℝ) : ℝ :=
  5632*Real.exp 1*(8/mellinFirstPrime H+4/mellinResolution H)+
    2048*Real.exp 2*mellinLastPrime H/mellinResolution H+4/mellinFirstPrime H+
    48*Real.exp 1*C*Real.log (mellinFirstPrime H)/Real.log (mellinLastPrime H)

theorem canonical_affine_budget (C : ℝ) :
    Tendsto (fun H => canonicalAffineBase C H+canonicalAffineSlope C H/H) atTop (𝓝 0) := by
  have h1 := mellinWindowCost_tendsto_zero.const_mul 2
  have h2 := ((tendsto_inv_atTop_zero.add_const 2).mul mellin_typical_cost_tendsto_zero).const_mul
    (48*Real.exp 1*C)
  have hh := h1.add h2
  simp only [mul_zero,add_zero] at hh
  convert hh using 1
  funext H
  dsimp only [canonicalAffineBase,canonicalAffineSlope,mellinWindowCost]
  ring

theorem canonical_affine_nonneg {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ H : ℝ in atTop, 0 ≤ canonicalAffineBase C H ∧ 0 ≤ canonicalAffineSlope C H := by
  filter_upwards [eventually_mellin_application_scales] with H hH
  have hP : 0 ≤ mellinFirstPrime H := by linarith [hH.1,Real.exp_pos 1]
  have hQ : 0 ≤ mellinLastPrime H := hP.trans hH.2.1
  have hR : 0 ≤ mellinResolution H := by linarith [hH.2.2.2.2.2]
  have hlogP : 0 ≤ Real.log (mellinFirstPrime H) := by linarith [hH.2.2.1]
  have hlogQ : 0 ≤ Real.log (mellinLastPrime H) := by linarith [hH.2.2.2.1]
  constructor <;> dsimp [canonicalAffineBase,canonicalAffineSlope] <;> positivity

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LatentEdgeSquareBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology


theorem candidateSquareMoment_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 10000 ≤ L) {η cap : ℝ} (hη : 0 < η) (hcap : 0 < cap) :
    ∃ τ K : ℝ, 0 < τ ∧ τ ≤ cap ∧ τ ≤ samplingTau ∧ 0 < K ∧
      ∀ᶠ B : ℕ in atTop, ∀ (T H M : ℕ) (C : ℝ),
        0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
        ∀ (χ : BlockCandidateIndex M → ℝ), (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
        ∀ (i t : Fin M), i < t → t.val-i.val ≤ auxiliaryCutoff B →
          ((t.val-i.val : ℕ) : ℝ) ≤ (B : ℝ)^2 →
          η*(B : ℝ)^(32/100 : ℝ) ≤ ((t.val-i.val : ℕ) : ℝ) →
          candidateSquareMoment B L T H τ C χ i t ≤
            K/(T : ℝ)*(B : ℝ)^(-(21/100 : ℝ))*singularFactor 24 (t.val-i.val) := by
  obtain ⟨τ,hτ,hτcap,hτsampling,hcount⟩ := tiltedCandidatePairCount_bound hFord hM hL hη hcap
  obtain ⟨K,hK,hfirst⟩ := candidateFirstPairMass_bound hFord hM
  refine ⟨τ,2*K,hτ,hτcap,hτsampling,by positivity,?_⟩
  filter_upwards [hcount,hfirst,candidateSquareMoment_le_multiplicity hM
    (show 1 ≤ L by omega) hτ.le hτsampling,eventually_ge_atTop 10]
    with B hcount hfirst hsquare hB
  intro T H M C hT hTs χ hχ i t hit hcut hjB hjlow
  have hTlarge : (T : ℝ) ≤ Real.exp B := hTs.trans (Real.exp_le_exp.mpr (by
    nlinarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B]))
  have hj : 0 < t.val-i.val := Nat.sub_pos_of_lt hit
  have hweighted := candidateMultiplicityMoment_le_firstMass χ (fun e => (hχ e).1) i t hit
    (Q := 2*(B : ℝ)^(8/1000 : ℝ)) (by
      intro A hA D hD he ha hd
      have hsizeA : (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) := by
        obtain ⟨_,_,_,hc,_,_,_,_,_,_,hclo,hchi,hlo,hhi,_,_⟩ := he
        exact endpointCoefficientWindow_size hB hTs ⟨_,hc,hclo,hchi,hlo,hhi⟩
      have hsizeD : (∏ p ∈ D, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) := by
        obtain ⟨_,_,_,hc,_,_,_,_,_,_,hclo,hchi,_,_,hlo,hhi⟩ := he
        exact endpointCoefficientWindow_size hB hTs ⟨_,hc,hclo,hchi,hlo,hhi⟩
      exact hcount T H M C i t A D hTlarge (mem_powerset.mp hA) (mem_powerset.mp hD)
        ha hd hsizeA hsizeD hj hcut hjB hjlow)
  have hbpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hpower : (B : ℝ)^(-(22/100 : ℝ))*(B : ℝ)^(8/1000 : ℝ) ≤
      (B : ℝ)^(-(21/100 : ℝ)) := by
    rw [← Real.rpow_add hbpos]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ B))
    norm_num
  have hbase : 0 ≤ 2*K/(T : ℝ)*singularFactor 24 (t.val-i.val) :=
    mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg T))
      (zero_le_one.trans (singularFactor_one_le (by norm_num) _))
  calc
    _ ≤ (B : ℝ)^(-(22/100 : ℝ))*candidateMultiplicityMoment B L T H τ C χ i t :=
      hsquare T H M C χ hχ i t hit
    _ ≤ (B : ℝ)^(-(22/100 : ℝ))*(2*(B : ℝ)^(8/1000 : ℝ)*candidateFirstPairMass B L T H τ C χ i t) :=
      mul_le_mul_of_nonneg_left hweighted (Real.rpow_nonneg hbpos.le _)
    _ ≤ (B : ℝ)^(-(22/100 : ℝ))*(2*(B : ℝ)^(8/1000 : ℝ)*
        (K/(T : ℝ)*singularFactor 24 (t.val-i.val))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hbpos.le _)
      exact mul_le_mul_of_nonneg_left (hfirst L T H M τ C hT hTs χ (fun e => (hχ e).2) i t hit)
        (by positivity)
    _ = (2*K/(T : ℝ)*singularFactor 24 (t.val-i.val))*
        ((B : ℝ)^(-(22/100 : ℝ))*(B : ℝ)^(8/1000 : ℝ)) := by ring
    _ ≤ (2*K/(T : ℝ)*singularFactor 24 (t.val-i.val))*(B : ℝ)^(-(21/100 : ℝ)) :=
      mul_le_mul_of_nonneg_left hpower hbase
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LatentSquareSymmetry.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem candidateSquareMoment_symm (B L T H : ℕ) (τ C : ℝ) {M : ℕ}
    (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) :
    candidateSquareMoment B L T H τ C χ i t = candidateSquareMoment B L T H τ C χ t i := by
  unfold candidateSquareMoment
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  apply sum_congr rfl
  intro S _
  rw [candidateSiteKernel_symm]
  ring

theorem candidateSiteKernel_zero_of_short {B L T H M : ℕ} {τ C : ℝ}
    (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) (S R : Finset ℕ)
    (hshort : Nat.dist i.val t.val ≤ H) :
    candidateSiteKernel B L T H M τ C χ i t S R = 0 := by
  have hf (i t : Fin M) (hit : i < t) (S R : Finset ℕ)
      (hshort : t.val-i.val ≤ H) : candidateSiteKernel B L T H M τ C χ i t S R = 0 := by
    rw [candidateSiteKernel_factor_sum χ i t hit]
    apply sum_eq_zero
    intro ab hab
    have he := (mem_filter.mp hab).2
    have hlag := he.2.1
    change H < t.val-i.val at hlag
    omega
  rcases lt_trichotomy i t with hit | rfl | hti
  · apply hf i t hit S R
    simpa only [Nat.dist_eq_sub_of_le hit.le] using hshort
  · exact candidateSiteKernel_diag _ _ _ _ _ _ _ _ _ _ _
  · rw [candidateSiteKernel_symm]
    apply hf t i hti R S
    simpa only [Nat.dist_eq_sub_of_le_right hti.le] using hshort

theorem candidateSquareMoment_diag (B L T H : ℕ) (τ C : ℝ) {M : ℕ}
    (χ : BlockCandidateIndex M → ℝ) (i : Fin M) :
    candidateSquareMoment B L T H τ C χ i i = 0 := by
  unfold candidateSquareMoment
  simp only [candidateSiteKernel_diag,zero_pow (by norm_num : 2 ≠ 0),mul_zero,sum_const_zero]

theorem candidateSquareMoment_zero_of_short {B L T H M : ℕ} {τ C : ℝ}
    (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) (hshort : Nat.dist i.val t.val ≤ H) :
    candidateSquareMoment B L T H τ C χ i t = 0 := by
  unfold candidateSquareMoment
  simp only [candidateSiteKernel_zero_of_short χ i t _ _ hshort,
    zero_pow (by norm_num : 2 ≠ 0),mul_zero,sum_const_zero]

theorem candidateSquareMoment_zero_of_far {B L T H M : ℕ} {τ C : ℝ}
    (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) (hfar : T ≤ Nat.dist i.val t.val) :
    candidateSquareMoment B L T H τ C χ i t = 0 := by
  unfold candidateSquareMoment
  simp only [candidateSiteKernel_zero_of_far χ i t _ _ hfar,
    zero_pow (by norm_num : 2 ≠ 0),mul_zero,sum_const_zero]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LatentRowSquareBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology


theorem candidateSquareMoment_row_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 10000 ≤ L) {η cap : ℝ} (hη : 0 < η) (hcap : 0 < cap) :
    ∃ τ K : ℝ, 0 < τ ∧ τ ≤ cap ∧ τ ≤ samplingTau ∧ 0 < K ∧
      ∀ᶠ B : ℕ in atTop, ∀ (T H M : ℕ) (C : ℝ),
        0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
        T ≤ auxiliaryCutoff B → (T : ℝ) ≤ (B : ℝ)^2 →
        η*(B : ℝ)^(32/100 : ℝ) ≤ H →
        ∀ (χ : BlockCandidateIndex M → ℝ), (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
        ∀ i : Fin M, (∑ t : Fin M, candidateSquareMoment B L T H τ C χ i t) ≤
          K*(B : ℝ)^(-(21/100 : ℝ)) := by
  obtain ⟨τ,K,hτ,hτcap,hτsampling,hK,hbound⟩ := candidateSquareMoment_bound hFord hM hL hη hcap
  refine ⟨τ,2*Real.exp 24*K,hτ,hτcap,hτsampling,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T H M C hT hTs hcut hT2 hH χ hχ i
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  let c := K/(T : ℝ)*(B : ℝ)^(-(21/100 : ℝ))
  have hc : 0 ≤ c := mul_nonneg (div_nonneg hK.le hTr.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpoint (t : Fin M) : candidateSquareMoment B L T H τ C χ i t ≤
      c*(if i ≠ t ∧ Nat.dist i.val t.val < T then singularFactor 24 (Nat.dist i.val t.val) else 0) := by
    by_cases heq : i = t
    · subst t
      simp only [candidateSquareMoment_diag,ne_eq,not_true_eq_false,false_and,ite_false,mul_zero,le_refl]
    by_cases hfar : T ≤ Nat.dist i.val t.val
    · rw [candidateSquareMoment_zero_of_far χ i t hfar,ite_eq_right (by omega),mul_zero]
    have hdist : Nat.dist i.val t.val < T := Nat.lt_of_not_ge hfar
    rw [ite_eq_left ⟨heq,hdist⟩]
    by_cases hshort : Nat.dist i.val t.val ≤ H
    · rw [candidateSquareMoment_zero_of_short χ i t hshort]
      exact mul_nonneg hc (zero_le_one.trans (singularFactor_one_le (by norm_num) _))
    have hjcut : Nat.dist i.val t.val ≤ auxiliaryCutoff B := hdist.le.trans hcut
    have hjB : (Nat.dist i.val t.val : ℝ) ≤ (B : ℝ)^2 :=
      (show (Nat.dist i.val t.val : ℝ) ≤ T by exact_mod_cast hdist.le).trans hT2
    have hjlow : η*(B : ℝ)^(32/100 : ℝ) ≤ (Nat.dist i.val t.val : ℝ) :=
      hH.trans (by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hshort)))
    rcases lt_or_gt_of_ne heq with hit | hti
    · have hh := hB T H M C hT hTs χ hχ i t hit
      simpa only [Nat.dist_eq_sub_of_le hit.le] using hh
        (by simpa only [Nat.dist_eq_sub_of_le hit.le] using hjcut)
        (by simpa only [Nat.dist_eq_sub_of_le hit.le] using hjB)
        (by simpa only [Nat.dist_eq_sub_of_le hit.le] using hjlow)
    · rw [candidateSquareMoment_symm B L T H τ C χ i t]
      have hh := hB T H M C hT hTs χ hχ t i hti
      simpa only [Nat.dist_eq_sub_of_le_right hti.le] using hh
        (by simpa only [Nat.dist_eq_sub_of_le_right hti.le] using hjcut)
        (by simpa only [Nat.dist_eq_sub_of_le_right hti.le] using hjB)
        (by simpa only [Nat.dist_eq_sub_of_le_right hti.le] using hjlow)
  calc
    _ ≤ ∑ t : Fin M, c*(if i ≠ t ∧ Nat.dist i.val t.val < T then
        singularFactor 24 (Nat.dist i.val t.val) else 0) := sum_le_sum (fun t _ => hpoint t)
    _ = c*∑ t : Fin M, if i ≠ t ∧ Nat.dist i.val t.val < T then
        singularFactor 24 (Nat.dist i.val t.val) else 0 := (mul_sum _ _ _).symm
    _ ≤ c*(2*Real.exp 24*T) := mul_le_mul_of_nonneg_left (distance_lag_singular_sum i T) hc
    _ = _ := by
      dsimp only [c]
      field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LatentRowSquareMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem independentPrimePair_expectation (B : ℕ) (F : Finset ℕ → Finset ℕ → ℝ) :
    finiteExpectation (independentPrimeSetMass B) (fun S =>
      finiteExpectation (independentPrimeSetMass B) (fun R => F S.val R.val)) =
    ∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*F S R := by
  unfold finiteExpectation independentPrimeSetMass
  calc
    _ = ∑ S ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
          ∑ R : (auxiliaryPrimes B).powerset,
            bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R.val*F S R.val :=
      sum_coe_sort _ _
    _ = _ := by
      apply sum_congr rfl
      intro S _
      rw [sum_coe_sort (auxiliaryPrimes B).powerset
        (fun R => bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*F S R),mul_sum]
      apply sum_congr rfl
      intro R _
      ring

theorem latentPrimeSiteKernel_row_square_eq (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (i : Fin M) :
    siteRowSquareMass (fun _ : Fin M => independentPrimeSetMass B)
      (latentPrimeSiteKernel B L T H M τ C χ) i =
      ∑ t : Fin M, candidateSquareMoment B L T H τ C χ i t := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,candidateSquareMoment_diag,zero_add]
  unfold siteRowSquareMass
  rw [finiteExpectation_sum]
  apply sum_congr rfl
  intro t _
  exact independentPrimePair_expectation B
    (fun S R => (candidateSiteKernel B L T H M τ C χ i t S R)^2)


theorem latentPrimeSiteKernel_row_square_mass
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 10000 ≤ L) {η cap : ℝ} (hη : 0 < η) (hcap : 0 < cap) :
    ∃ τ K : ℝ, 0 < τ ∧ τ ≤ cap ∧ τ ≤ samplingTau ∧ 0 < K ∧
      ∀ᶠ B : ℕ in atTop, ∀ (T H M : ℕ) (C : ℝ),
        0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
        T ≤ auxiliaryCutoff B → (T : ℝ) ≤ (B : ℝ)^2 →
        η*(B : ℝ)^(32/100 : ℝ) ≤ H →
        ∀ (χ : BlockCandidateIndex M → ℝ), (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
        ∀ i : Fin M,
          siteRowSquareMass (fun _ : Fin M => independentPrimeSetMass B)
            (latentPrimeSiteKernel B L T H M τ C χ) i ≤ K*(B : ℝ)^(-(21/100 : ℝ)) := by
  obtain ⟨τ,K,hτ,hτcap,hτsampling,hK,hbound⟩ := candidateSquareMoment_row_bound hFord hM hL hη hcap
  refine ⟨τ,K,hτ,hτcap,hτsampling,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro T H M C hT hTs hcut hT2 hH χ hχ i
  rw [latentPrimeSiteKernel_row_square_eq]
  exact hB T H M C hT hTs hcut hT2 hH χ hχ i

end JointDickman

end OAI

end
