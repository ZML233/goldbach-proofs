import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SignedRemainderError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstPairMassBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BlockMatrixIndices

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/AmplificationFairKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
noncomputable def amplificationScalarWeight (B j : ℕ) (T : ℝ) (c b a : ℕ) : ℝ :=
  if a = b+j*c then coefficientWeight B c*
    (amplificationBump (Real.log c/B)*amplificationBump (a/(T*c))*
      amplificationBump (b/(T*c))) else 0

open Classical in
noncomputable def amplificationFairKernel (B j : ℕ) (T : ℝ) (V : ℕ)
    (x z : auxiliaryPrimes B → Bool) : ℝ :=
  B*∑ c ∈ Ioc 0 V, ∑ y : auxiliaryPrimes B → Bool, ∑ w : auxiliaryPrimes B → Bool,
    fairRetentionMass x y*fairRetentionMass z w*
      amplificationScalarWeight B j T c
        (retainedPrimeProduct (auxiliaryPrimes B) w)
        (retainedPrimeProduct (auxiliaryPrimes B) y)

theorem primeSplitProductSupport_subset_Ioc {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {U : ℕ} (hU : (∏ p ∈ P, p) ≤ U) :
    primeSplitProductSupport P ⊆ Ioc 0 U := by
  classical
  intro n hn
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hn
  have hAP := mem_powerset.mp hA
  refine mem_Ioc.mpr ⟨prod_pos (fun p hp => (hP p (hAP hp)).pos),?_⟩
  exact (prod_le_prod_of_subset_of_one_le hAP (fun p hp _ => (hP p hp).one_le)).trans hU

open Classical in
theorem amplificationArithmeticTerm_factor (B j : ℕ) (T : ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (c b a : ℕ) :
    amplificationArithmeticTerm B j T g h c b a =
      signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) a*
      signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) b*
        amplificationScalarWeight B j T c b a := by
  unfold amplificationArithmeticTerm amplificationScalarWeight
  split_ifs <;> ring

open Classical in
theorem amplificationArithmeticSum_eq_fairKernel (B j : ℕ) (T : ℝ) (U V : ℕ)
    (hU : (∏ p ∈ auxiliaryPrimes B, p) ≤ U)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    amplificationArithmeticSum B j T U V g h =
      ∑ x : auxiliaryPrimes B → Bool, ∑ z : auxiliaryPrimes B → Bool,
        fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) z*g x*h z*
          amplificationFairKernel B j T V x z := by
  have hsupport := primeSplitProductSupport_subset_Ioc (auxiliaryPrimes_prime B) hU
  unfold amplificationArithmeticSum
  simp_rw [amplificationArithmeticTerm_factor]
  have hpair (c : ℕ) := signedSplitProductMass_pair_expectation (auxiliaryPrimes B) g h
    (fun a b => amplificationScalarWeight B j T c b a) (Ioc 0 U) (Ioc 0 U) hsupport hsupport
  have hreplace (c : ℕ) :
      (∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
        signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) a*
        signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) b*
          amplificationScalarWeight B j T c b a) =
      ∑ x : auxiliaryPrimes B → Bool, ∑ z : auxiliaryPrimes B → Bool,
        fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) z*g x*h z*
          ∑ y : auxiliaryPrimes B → Bool, ∑ w : auxiliaryPrimes B → Bool,
            fairRetentionMass x y*fairRetentionMass z w*
              amplificationScalarWeight B j T c
                (retainedPrimeProduct (auxiliaryPrimes B) w)
                (retainedPrimeProduct (auxiliaryPrimes B) y) := by
    rw [sum_comm]
    exact hpair c
  simp_rw [hreplace]
  unfold amplificationFairKernel
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro w _
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CandidateFairSplit.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem candidateCoefficientFactor_retention {B L M : ℕ} {τ C : ℝ}
    (hB : 1 < B) (χ : BlockCandidateIndex M → ℝ) (i t : Fin M)
    {S R A D : Finset ℕ} (hS : S ⊆ auxiliaryPrimes B) (hR : R ⊆ auxiliaryPrimes B)
    (hA : A ∈ endpointSplits B L τ C S) (hD : D ∈ endpointSplits B L τ C R) :
    candidateCoefficientFactor B L τ C χ ((i,t),(A,D))*
      regularResidueWeight B L τ C (S \ A)*regularResidueWeight B L τ C (R \ D) =
    (B : ℝ)*independentRootMean B L τ C*subsetRetentionMass S A*subsetRetentionMass R D*
      regularCoefficientWeight B L τ C (candidateQuotient ((i,t),(A,D)))*χ ((i,t),(A,D)) := by
  obtain ⟨hAS,hAr,hAc⟩ := mem_endpointSplits.mp hA
  obtain ⟨hDR,hDr,hDc⟩ := mem_endpointSplits.mp hD
  have hleft := regular_arithmetic_split_identity (L := L) (τ := τ) (C := C) hB hS hAS
  have hright := regular_arithmetic_split_identity (L := L) (τ := τ) (C := C) hB hR hDR
  simp only [hAr,hAc,and_self,ite_true,mul_one] at hleft
  simp only [hDr,hDc,and_self,ite_true,mul_one] at hright
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  unfold candidateCoefficientFactor candidateLow candidateHigh
  calc
    _ = ((regularCoefficientWeight B L τ C (∏ p ∈ A,p)*
          regularResidueWeight B L τ C (S \ A))*
        (regularCoefficientWeight B L τ C (∏ p ∈ D,p)*
          regularResidueWeight B L τ C (R \ D))/(B : ℝ))*
        regularCoefficientWeight B L τ C (candidateQuotient ((i,t),(A,D)))*
        χ ((i,t),(A,D))*independentRootMean B L τ C := by ring
    _ = _ := by
      rw [hleft,hright]
      field_simp [hB0]

open Classical in
theorem candidateSiteKernel_retention_sum {B L T H M : ℕ} {τ C : ℝ}
    (hB : 1 < B) (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) (hit : i < t)
    {S R : Finset ℕ} (hS : S ⊆ auxiliaryPrimes B) (hR : R ⊆ auxiliaryPrimes B) :
    candidateSiteKernel B L T H M τ C χ i t S R =
      (B : ℝ)*independentRootMean B L τ C*
        ∑ A ∈ endpointSplits B L τ C S, ∑ D ∈ endpointSplits B L τ C R,
          subsetRetentionMass S A*subsetRetentionMass R D*
            (if BlockCandidateAdmissible B L T H τ C ((i,t),(A,D)) then
              regularCoefficientWeight B L τ C (candidateQuotient ((i,t),(A,D)))*
                χ ((i,t),(A,D)) else 0) := by
  rw [candidateSiteKernel_factor_sum χ i t hit]
  unfold candidatePairRepresentations
  rw [sum_filter,Finset.product_eq_sprod,Finset.sum_product]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro D hD
  by_cases had : BlockCandidateAdmissible B L T H τ C ((i,t),(A,D))
  · simp only [had,ite_true]
    rw [candidateCoefficientFactor_retention hB χ i t hS hR hA hD]
    ring
  · simp [had]

open Classical in

theorem candidateCoefficientFactor_fair {B L M : ℕ} {τ C : ℝ}
    (hB : 1 < B) (χ : BlockCandidateIndex M → ℝ) (i t : Fin M)
    {S R A D : Finset ℕ} (hS : S ⊆ auxiliaryPrimes B) (hR : R ⊆ auxiliaryPrimes B)
    (hAS : A ⊆ S) (hDR : D ⊆ R) :
    candidateCoefficientFactor B L τ C χ ((i,t),(A,D))*
      regularResidueWeight B L τ C (S \ A)*regularResidueWeight B L τ C (R \ D) =
    (B : ℝ)*independentRootMean B L τ C*subsetRetentionMass S A*subsetRetentionMass R D*
      (if (RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C (S \ A)) ∧
          (RegularPrimeSet B L τ C D ∧ RegularPrimeSet B L τ C (R \ D)) then
        regularCoefficientWeight B L τ C (candidateQuotient ((i,t),(A,D)))*χ ((i,t),(A,D))
      else 0) := by
  have hleft := regular_arithmetic_split_identity (L := L) (τ := τ) (C := C) hB hS hAS
  have hright := regular_arithmetic_split_identity (L := L) (τ := τ) (C := C) hB hR hDR
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  unfold candidateCoefficientFactor candidateLow candidateHigh
  calc
    _ = ((regularCoefficientWeight B L τ C (∏ p ∈ A,p)*
          regularResidueWeight B L τ C (S \ A))*
        (regularCoefficientWeight B L τ C (∏ p ∈ D,p)*
          regularResidueWeight B L τ C (R \ D))/(B : ℝ))*
        regularCoefficientWeight B L τ C (candidateQuotient ((i,t),(A,D)))*
        χ ((i,t),(A,D))*independentRootMean B L τ C := by ring
    _ = _ := by
      rw [hleft,hright]
      by_cases ha : RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C (S \ A)
      all_goals by_cases hd : RegularPrimeSet B L τ C D ∧ RegularPrimeSet B L τ C (R \ D)
      all_goals simp only [ha,hd,and_self,and_false,false_and,ite_true,ite_false,
        mul_zero,zero_mul]
      all_goals field_simp [hB0] <;> ring

open Classical in

theorem candidateSiteKernel_fair_sum {B L T H M : ℕ} {τ C : ℝ}
    (hB : 1 < B) (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) (hit : i < t)
    {S R : Finset ℕ} (hS : S ⊆ auxiliaryPrimes B) (hR : R ⊆ auxiliaryPrimes B) :
    candidateSiteKernel B L T H M τ C χ i t S R =
      (B : ℝ)*independentRootMean B L τ C*
        ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
          subsetRetentionMass S A*subsetRetentionMass R D*
            (if BlockCandidateAdmissible B L T H τ C ((i,t),(A,D)) ∧
                (RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C (S \ A)) ∧
                (RegularPrimeSet B L τ C D ∧ RegularPrimeSet B L τ C (R \ D)) then
              regularCoefficientWeight B L τ C (candidateQuotient ((i,t),(A,D)))*χ ((i,t),(A,D))
            else 0) := by
  rw [candidateSiteKernel_unrestricted_sum χ i t hit S R hS hR,
    Finset.product_eq_sprod,Finset.sum_product]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro D _
  by_cases hAS : A ⊆ S
  · by_cases hDR : D ⊆ R
    · by_cases had : BlockCandidateAdmissible B L T H τ C ((i,t),(A,D))
      · rw [ite_eq_left ⟨had,hAS,hDR⟩,
          candidateCoefficientFactor_fair hB χ i t hS hR hAS hDR]
        simp only [had,true_and]
        ring
      · simp [had]
    · simp [hDR,subsetRetentionMass]
  · simp [hAS,subsetRetentionMass]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/TensorBoxRegularity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def tensorIntervalLower (X : ℝ) : ℕ := ⌊(1/4 : ℝ)*X⌋₊+1
noncomputable def tensorIntervalUpper (X : ℝ) : ℕ := ⌊(17/4 : ℝ)*X⌋₊+1

theorem tensorInterval_width {X : ℝ} (hX : 1 ≤ X) :
    3*X ≤ (tensorIntervalUpper X : ℝ)-tensorIntervalLower X ∧
      (tensorIntervalUpper X : ℝ)-tensorIntervalLower X ≤ 5*X := by
  have hl := Nat.floor_le (show 0 ≤ (1/4 : ℝ)*X by linarith)
  have hl' := Nat.lt_floor_add_one ((1/4 : ℝ)*X)
  have hu := Nat.floor_le (show 0 ≤ (17/4 : ℝ)*X by linarith)
  have hu' := Nat.lt_floor_add_one ((17/4 : ℝ)*X)
  simp only [tensorIntervalUpper,tensorIntervalLower,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith

theorem tensorInterval_order {X : ℝ} (hX : 0 ≤ X) :
    tensorIntervalLower X ≤ tensorIntervalUpper X := by
  unfold tensorIntervalLower tensorIntervalUpper
  exact Nat.add_le_add_right (Nat.floor_mono (by linarith : (1/4 : ℝ)*X ≤ (17/4 : ℝ)*X)) 1

theorem tensorInterval_point {X : ℝ} (hX : 0 ≤ X) {n : ℕ}
    (hn : n ∈ Ico (tensorIntervalLower X) (tensorIntervalUpper X)) :
    X/4 ≤ n ∧ (n : ℝ) ≤ (17/4 : ℝ)*X := by
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hn
  have hl : ⌊(1/4 : ℝ)*X⌋₊ < n := by
    change ⌊(1/4 : ℝ)*X⌋₊+1 ≤ n at hlo
    omega
  have hl' := (Nat.floor_lt (show 0 ≤ (1/4 : ℝ)*X by positivity)).mp hl
  have hu : n ≤ ⌊(17/4 : ℝ)*X⌋₊ := by
    change n < ⌊(17/4 : ℝ)*X⌋₊+1 at hhi
    omega
  have hu' : (n : ℝ) ≤ ⌊(17/4 : ℝ)*X⌋₊ := by exact_mod_cast hu
  exact ⟨by linarith,hu'.trans (Nat.floor_le (by positivity))⟩

open Classical in

theorem tensorBox_signed_regularity_loss
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, ∀ τ : ℝ, 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (C N T : ℝ) (j : ℕ),
          0 ≤ C → 1 ≤ N → 0 < T → 1 ≤ N/T → j ≠ 0 →
          Real.exp ((1/2 : ℝ)*B) ≤ 3*N →
          Real.exp ((1/2 : ℝ)*B) ≤ 3*(N/T) →
          (17/4 : ℝ)*N ≤ Real.exp ((16/5 : ℝ)*B) →
          ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
          (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
          ∀ W : ℕ → ℕ → ℕ → ℝ,
          (∀ a ∈ Ico (tensorIntervalLower N) (tensorIntervalUpper N),
            ∀ b ∈ Ico (tensorIntervalLower N) (tensorIntervalUpper N),
            ∀ c ∈ Ico (tensorIntervalLower (N/T)) (tensorIntervalUpper (N/T)), |W a b c| ≤ 1) →
          signedLocalRegularityError B L j τ C
            (Ico (tensorIntervalLower N) (tensorIntervalUpper N))
            (Ico (tensorIntervalLower (N/T)) (tensorIntervalUpper (N/T))) g h W ≤
              K/((B : ℝ)*T)*singularFactor 24 j*(ε B+Real.exp (-(1/10 : ℝ)*C)) := by
  obtain ⟨K₀,hK₀,hpoint⟩ := signed_local_regularity_domination hM
  obtain ⟨K₁,hK₁,hbox⟩ := signed_coefficient_regularity_loss hFord hM
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) ≤ 32)
  refine ⟨400*K₀^2*K₁,by positivity,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hbox⟩ := hbox L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hpoint,hbox,eventually_gt_atTop 0] with B hp hb hB
  intro C N T j hC hN hT hNT hj hlen hlen' hsize g h hg hh W hW
  have hN0 : 0 < N := by linarith
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hwidth := tensorInterval_width hN
  have hwidth' := tensorInterval_width hNT
  have hbound := hb C j (tensorIntervalLower N) (tensorIntervalUpper N)
    (tensorIntervalLower (N/T)) (tensorIntervalUpper (N/T)) hC
    (by exact_mod_cast hj) (tensorInterval_order hN0.le)
    (tensorInterval_order (div_pos hN0 hT).le) (hlen.trans hwidth.1) (hlen'.trans hwidth'.1)
  have hpoint := hp L j τ C (N/4) (by positivity) _ _
    (fun n hn => by
      have hn' := tensorInterval_point hN0.le hn
      exact ⟨hn'.1,hn'.2.trans hsize⟩) g h hg hh W hW
  have he0 : 0 ≤ ε B+Real.exp (-(1/10 : ℝ)*C) := add_nonneg (hε0 B) (Real.exp_pos _).le
  have hs0 : 0 ≤ singularFactor 24 j := zero_le_one.trans (singularFactor_one_le (by norm_num) j)
  calc
    _ ≤ K₀^2/((B : ℝ)*(N/4)^2)*
        (K₁*((tensorIntervalUpper N : ℝ)-tensorIntervalLower N)*
          ((tensorIntervalUpper (N/T) : ℝ)-tensorIntervalLower (N/T))*
          singularFactor 24 j*(ε B+Real.exp (-(1/10 : ℝ)*C))) :=
      hpoint.trans (mul_le_mul_of_nonneg_left hbound (by positivity))
    _ ≤ K₀^2/((B : ℝ)*(N/4)^2)*
        (K₁*(5*N)*(5*(N/T))*singularFactor 24 j*
          (ε B+Real.exp (-(1/10 : ℝ)*C))) := by
      gcongr
      · linarith [hwidth'.1]
      · exact hwidth.2
      · exact hwidth'.2
    _ = _ := by field_simp; ring

end JointDickman

end OAI

end
