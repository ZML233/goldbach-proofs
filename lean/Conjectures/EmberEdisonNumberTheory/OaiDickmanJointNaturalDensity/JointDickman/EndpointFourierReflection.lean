import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AdditionProgressionGeometry
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ConditionalCoinSwap
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointFourierMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.NoChangeCoinOperator
import Mathlib.MeasureTheory.Integral.Bochner.Set

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/OrientedProbabilityBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

def firstCoefficientGood (B L T : ℕ) (τ C : ℝ) (A D : Finset ℕ) : Prop :=
  (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ amplificationCoefficientPairs B T ∧
  RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D

def orientedTwoSplitTest (B L T : ℕ) (τ C Y : ℝ)
    (A R E D Q F : Finset ℕ) : Prop :=
  firstCoefficientGood B L T τ C A D ∧
  RegularPrimeSet B L τ C R ∧ RegularPrimeSet B L τ C Q ∧
  (∀ p ∈ symmDiff A E, Real.log p ≤ Y) ∧
  (∀ p ∈ symmDiff D F, Real.log p ≤ Y) ∧
  (∏ p ∈ E, p, ∏ p ∈ F, p) ∈ amplificationCoefficientPairs B T ∧
  ∃ p ∈ E \ A, Y / 2 < Real.log p

open Classical in
theorem orientedTwoSplitTest_conditional_bound {B L T i : ℕ} {τ C : ℝ}
    {A D : Finset ℕ} (hB : 0 < B)
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B) :
    conditionalCoinAverage (auxiliaryPrimes B) A D (fun R Q I J U V =>
      if orientedTwoSplitTest B L T τ C (primeTailEndpoint B i) A R (I ∪ U) D Q (J ∪ V)
      then 1 else 0) ≤
    if firstCoefficientGood B L T τ C A D then
      orientedSplitMass B A D (primeTailEndpoint B i) C T else 0 := by
  by_cases hg : firstCoefficientGood B L T τ C A D
  · rw [ite_eq_left hg]
    apply le_trans (b := nativeOrientedMass B L T τ C (primeTailEndpoint B i) A D)
      ?_ (nativeOrientedMass_le hB hA hD)
    unfold nativeOrientedMass
    apply conditionalCoinAverage_le_on_support (auxiliaryPrimes_prime B)
    intro I _ J _ R _ Q _ U hU V hV hAR hDQ
    by_cases he : orientedTwoSplitTest B L T τ C (primeTailEndpoint B i) A R (I ∪ U) D Q (J ∪ V)
    · have hn : nativeOrientedEvent B L T τ C (primeTailEndpoint B i) A D R Q I J U V :=
        ⟨hAR, hDQ, hU, hV, he.2.1, he.2.2.1, he.2.2.2.1,
          he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2⟩
      simp only [he, hn, ite_true, le_refl]
    · simp only [he, ite_false]
      split_ifs <;> norm_num
  · have hf (R Q I J U V : Finset ℕ) :
        ¬ orientedTwoSplitTest B L T τ C (primeTailEndpoint B i) A R (I ∪ U) D Q (J ∪ V) :=
      fun h => hg h.1
    simp only [conditionalCoinAverage, hg, hf, ite_false, mul_zero, sum_const_zero, le_refl]

open Classical in

theorem oriented_probability_bound {B L T i : ℕ} {τ C : ℝ} (hB : 0 < B) :
    twoSiteSplitProbability (auxiliaryPrimes B)
      (splitOrientationEvent (bothAmplificationSplitsGood B L T τ C) (primeTailEndpoint B i) false) ≤
    ∑ A ∈ (auxiliaryPrimes B).powerset, bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) A *
    ∑ D ∈ (auxiliaryPrimes B).powerset, bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) D *
      (if firstCoefficientGood B L T τ C A D then orientedSplitMass B A D (primeTailEndpoint B i) C T else 0) := by
  let F := fun A R E (_ : Finset ℕ) D Q H (_ : Finset ℕ) =>
    if orientedTwoSplitTest B L T τ C (primeTailEndpoint B i) A R E D Q H then (1 : ℝ) else 0
  have hu : twoSiteSplitProbability (auxiliaryPrimes B)
      (splitOrientationEvent (bothAmplificationSplitsGood B L T τ C) (primeTailEndpoint B i) false) ≤
      ∑ x : TwoSiteSplit (auxiliaryPrimes B), twoSiteSplitMass (auxiliaryPrimes B) x *
        F x.first₁.val (x.site₁.val \ x.first₁.val) x.second₁.val (x.site₁.val \ x.second₁.val)
          x.first₂.val (x.site₂.val \ x.first₂.val) x.second₂.val (x.site₂.val \ x.second₂.val) := by
    apply sum_le_sum
    intro x _
    have hm := twoSiteSplitMass_nonneg (auxiliaryPrimes B) (auxiliaryPrimes_prime B) x
    by_cases he : splitOrientationEvent (bothAmplificationSplitsGood B L T τ C) (primeTailEndpoint B i) false x
    · have ht : orientedTwoSplitTest B L T τ C (primeTailEndpoint B i)
          x.first₁.val (x.site₁.val \ x.first₁.val) x.second₁.val
          x.first₂.val (x.site₂.val \ x.first₂.val) x.second₂.val := by
        refine ⟨⟨he.1.1.1, he.1.1.2.1, he.1.1.2.2.1⟩,
          he.1.1.2.2.2.1, he.1.1.2.2.2.2, ?_, ?_, he.1.2.1, he.2.2⟩
        · intro p hp
          exact he.2.1 p (mem_union_left _ hp)
        · intro p hp
          exact he.2.1 p (mem_union_right _ hp)
      simp only [he, F, ht, ite_true, mul_one, le_refl]
    · simp only [he, ite_false, F]
      split_ifs <;> simp only [mul_one, mul_zero]
      · exact hm
      · exact le_rfl
  apply hu.trans
  rw [twoSiteSplit_coin_law (auxiliaryPrimes B) (auxiliaryPrimes_prime B)]
  apply sum_le_sum
  intro A hA
  apply mul_le_mul_of_nonneg_left
  · apply sum_le_sum
    intro D hD
    exact mul_le_mul_of_nonneg_left
      (orientedTwoSplitTest_conditional_bound hB (mem_powerset.mp hA) (mem_powerset.mp hD))
      (bernoulliSubsetMass_nonneg (mem_powerset.mp hD) (fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).two_le
        exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩))
  · apply bernoulliSubsetMass_nonneg (mem_powerset.mp hA)
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).two_le
    exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/NoChangeConditional.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem unchanged_split_parts {A R I U : Finset ℕ} (hd : Disjoint A R)
    (hU : U ⊆ R) (he : I ∪ U = A) : I = A ∧ U = ∅ := by
  have huA : U ⊆ A := by rw [← he]; exact subset_union_right
  have hu : U = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
    disjoint_left.mp hd (huA hp) (hU hp))
  exact ⟨by simpa only [hu, union_empty] using he, hu⟩

theorem regular_card_at_cutoff {B L : ℕ} {τ C : ℝ} {R : Finset ℕ}
    (hB : 1 < B) (hR : R ⊆ auxiliaryPrimes B) (hr : RegularPrimeSet B L τ C R) :
    (2 / 5 : ℝ) * Real.log ((B : ℝ) / Real.log (auxiliaryCutoff B)) - C ≤ (R.card : ℝ) := by
  have hh := hr.2 0
  simp only [primeTailEndpoint, pow_zero, one_mul] at hh
  change _ ≤ ((highPrimePart (Real.log (auxiliaryCutoff B)) R).card : ℝ) at hh
  rwa [highPrimePart_at_cutoff hB hR] at hh

def noChangeTwoSplitTest (B L T : ℕ) (τ C : ℝ) (A R E D Q F : Finset ℕ) : Prop :=
  firstCoefficientGood B L T τ C A D ∧ RegularPrimeSet B L τ C R ∧
    RegularPrimeSet B L τ C Q ∧ E = A ∧ F = D

open Classical in
theorem noChangeTwoSplitTest_conditional_bound {B L T : ℕ} {τ C : ℝ}
    {A D : Finset ℕ} (hB : 1 < B)
    :
    conditionalCoinAverage (auxiliaryPrimes B) A D (fun R Q I J U V =>
      if noChangeTwoSplitTest B L T τ C A R (I ∪ U) D Q (J ∪ V) then 1 else 0) ≤
    if firstCoefficientGood B L T τ C A D then noChangeSplitMass B A D C else 0 := by
  by_cases hg : firstCoefficientGood B L T τ C A D
  · rw [ite_eq_left hg]
    let k := (2 / 5 : ℝ) * Real.log ((B : ℝ) / Real.log (auxiliaryCutoff B)) - C
    have hn : noChangeSplitMass B A D C = noChangeCoinOperator (auxiliaryPrimes B) A D k :=
      (noChangeCoinOperator_eq _ _ _ _).symm
    rw [hn, noChangeCoinOperator_expansion]
    apply conditionalCoinAverage_le_on_support (auxiliaryPrimes_prime B)
    intro I _ J _ R hR Q hQ U hU V hV hAR hDQ
    by_cases he : noChangeTwoSplitTest B L T τ C A R (I ∪ U) D Q (J ∪ V)
    · obtain ⟨hi, hu⟩ := unchanged_split_parts hAR hU he.2.2.2.1
      obtain ⟨hj, hv⟩ := unchanged_split_parts hDQ hV he.2.2.2.2
      have hr := regular_card_at_cutoff hB hR he.2.1
      have hq := regular_card_at_cutoff hB hQ he.2.2.1
      rw [ite_eq_left he]
      change k ≤ (R.card : ℝ) at hr
      change k ≤ (Q.card : ℝ) at hq
      simp only [hi, hj, hu, hv, hr, hq, and_self, ite_true, le_refl]
    · simp only [he, ite_false]
      split_ifs <;> norm_num
  · have hf (R Q I J U V : Finset ℕ) :
        ¬ noChangeTwoSplitTest B L T τ C A R (I ∪ U) D Q (J ∪ V) := fun h => hg h.1
    simp only [conditionalCoinAverage, hg, hf, ite_false, mul_zero, sum_const_zero, le_refl]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SecondOrientedProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

def secondOrientedTwoSplitTest (B L T : ℕ) (τ C Y : ℝ)
    (A R E D Q F : Finset ℕ) : Prop :=
  firstCoefficientGood B L T τ C A D ∧
  RegularPrimeSet B L τ C R ∧ RegularPrimeSet B L τ C Q ∧
  (∀ p ∈ symmDiff A E, Real.log p ≤ Y) ∧
  (∀ p ∈ symmDiff D F, Real.log p ≤ Y) ∧
  (∏ p ∈ E, p, ∏ p ∈ F, p) ∈ amplificationCoefficientPairs B T ∧
  ∃ p ∈ F \ D, Y / 2 < Real.log p

open Classical in
theorem secondOrientedTwoSplitTest_conditional_bound {B L T i : ℕ} {τ C : ℝ}
    {A D : Finset ℕ} (hB : 0 < B) (hT : 0 < T)
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B) :
    conditionalCoinAverage (auxiliaryPrimes B) A D (fun R Q I J U V =>
      if secondOrientedTwoSplitTest B L T τ C (primeTailEndpoint B i) A R (I ∪ U) D Q (J ∪ V)
      then 1 else 0) ≤
    if firstCoefficientGood B L T τ C A D then
      orientedSplitMass B D A (primeTailEndpoint B i) C (1 / (2 * T)) else 0 := by
  by_cases hg : firstCoefficientGood B L T τ C A D
  · rw [ite_eq_left hg, conditionalCoinAverage_swap]
    apply conditional_oriented_event_bound (L := L) (τ := τ) hD hA
    intro I _ J _ R _ Q _ U _ V _ _ _ he
    obtain ⟨_, hQreg, hRreg, hnA, hnD, hpair, hadd⟩ := he
    obtain ⟨_, _, hlo, hhi⟩ := (mem_amplificationCoefficientPairs hB).mp hpair
    have hlo' : (T : ℝ) * (∏ p ∈ I ∪ U, p : ℕ) ≤ (∏ p ∈ J ∪ V, p : ℕ) := by
      exact_mod_cast hlo
    have hhi' : (∏ p ∈ J ∪ V, p : ℕ) ≤ 2 * ((T : ℝ) * (∏ p ∈ I ∪ U, p : ℕ)) := by
      have hh : (∏ p ∈ J ∪ V, p : ℕ) < 2 * (T : ℝ) * (∏ p ∈ I ∪ U, p : ℕ) := by
        exact_mod_cast hhi
      nlinarith only [hh]
    have ht0 : (0 : ℝ) < T := by exact_mod_cast hT
    obtain ⟨hrlo, hrhi⟩ := reciprocal_ratio_bounds ht0 hlo' hhi'
    exact ⟨hRreg, hQreg, hnD, hnA, hrlo, hrhi, hadd⟩
  · have hf (R Q I J U V : Finset ℕ) :
        ¬ secondOrientedTwoSplitTest B L T τ C (primeTailEndpoint B i) A R (I ∪ U) D Q (J ∪ V) :=
      fun h => hg h.1
    simp only [conditionalCoinAverage, hg, hf, ite_false, mul_zero, sum_const_zero, le_refl]

open Classical in

theorem second_oriented_probability_bound {B L T i : ℕ} {τ C : ℝ} (hB : 0 < B) (hT : 0 < T) :
    twoSiteSplitProbability (auxiliaryPrimes B)
      (splitOrientationEvent (bothAmplificationSplitsGood B L T τ C) (primeTailEndpoint B i) true) ≤
    ∑ A ∈ (auxiliaryPrimes B).powerset, bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) A *
    ∑ D ∈ (auxiliaryPrimes B).powerset, bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) D *
      (if firstCoefficientGood B L T τ C A D then orientedSplitMass B D A (primeTailEndpoint B i) C (1 / (2 * T)) else 0) := by
  let F := fun A R E (_ : Finset ℕ) D Q H (_ : Finset ℕ) =>
    if secondOrientedTwoSplitTest B L T τ C (primeTailEndpoint B i) A R E D Q H then (1 : ℝ) else 0
  have hu : twoSiteSplitProbability (auxiliaryPrimes B)
      (splitOrientationEvent (bothAmplificationSplitsGood B L T τ C) (primeTailEndpoint B i) true) ≤
      ∑ x : TwoSiteSplit (auxiliaryPrimes B), twoSiteSplitMass (auxiliaryPrimes B) x *
        F x.first₁.val (x.site₁.val \ x.first₁.val) x.second₁.val (x.site₁.val \ x.second₁.val)
          x.first₂.val (x.site₂.val \ x.first₂.val) x.second₂.val (x.site₂.val \ x.second₂.val) := by
    apply sum_le_sum
    intro x _
    have hm := twoSiteSplitMass_nonneg (auxiliaryPrimes B) (auxiliaryPrimes_prime B) x
    by_cases he : splitOrientationEvent (bothAmplificationSplitsGood B L T τ C) (primeTailEndpoint B i) true x
    · have ht : secondOrientedTwoSplitTest B L T τ C (primeTailEndpoint B i)
          x.first₁.val (x.site₁.val \ x.first₁.val) x.second₁.val
          x.first₂.val (x.site₂.val \ x.first₂.val) x.second₂.val := by
        refine ⟨⟨he.1.1.1, he.1.1.2.1, he.1.1.2.2.1⟩,
          he.1.1.2.2.2.1, he.1.1.2.2.2.2, ?_, ?_, he.1.2.1, he.2.2⟩
        · intro p hp
          exact he.2.1 p (mem_union_left _ hp)
        · intro p hp
          exact he.2.1 p (mem_union_right _ hp)
      simp only [he, F, ht, ite_true, mul_one, le_refl]
    · simp only [he, ite_false, F]
      split_ifs <;> simp only [mul_one, mul_zero]
      · exact hm
      · exact le_rfl
  apply hu.trans
  rw [twoSiteSplit_coin_law (auxiliaryPrimes B) (auxiliaryPrimes_prime B)]
  apply sum_le_sum
  intro A hA
  apply mul_le_mul_of_nonneg_left
  · apply sum_le_sum
    intro D hD
    exact mul_le_mul_of_nonneg_left
      (secondOrientedTwoSplitTest_conditional_bound hB hT (mem_powerset.mp hA) (mem_powerset.mp hD))
      (bernoulliSubsetMass_nonneg (mem_powerset.mp hD) (fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).two_le
        exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩))
  · apply bernoulliSubsetMass_nonneg (mem_powerset.mp hA)
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).two_le
    exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/DiscardedRegionBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory


theorem discarded_region_integral_bound {F G H : ℝ → ℂ} {E : Set ℝ} {D : ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ Set.Ioc 0 1) (hD : 0 ≤ D)
    (hF : Continuous F) (hG : Continuous G)
    (hH : ∀ θ ∈ E, ‖H θ‖ ≤ D) :
    ‖∫ θ in E, F θ*G θ*H θ‖ ≤
      D/2*((∫ θ in (0 : ℝ)..1, ‖F θ‖^2)+(∫ θ in (0 : ℝ)..1, ‖G θ‖^2)) := by
  let U : ℝ → ℝ := fun θ => D/2*(‖F θ‖^2+‖G θ‖^2)
  have hU : Continuous U := continuous_const.mul ((hF.norm.pow 2).add (hG.norm.pow 2))
  have hU0 (θ : ℝ) : 0 ≤ U θ := by dsimp [U]; positivity
  have hUi : IntegrableOn U (Set.Ioc 0 1) := (hU.intervalIntegrable 0 1).1
  have hUE : IntegrableOn U E := hUi.mono_set hsub
  have hbound (θ : ℝ) (hθ : θ ∈ E) : ‖F θ*G θ*H θ‖ ≤ U θ := by
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (‖F θ‖*‖G θ‖)*D := mul_le_mul_of_nonneg_left (hH θ hθ) (by positivity)
      _ ≤ U θ := by
        have h := sq_nonneg (‖F θ‖-‖G θ‖)
        have hh : ‖F θ‖*‖G θ‖ ≤ (‖F θ‖^2+‖G θ‖^2)/2 := by nlinarith
        have hh' := mul_le_mul_of_nonneg_right hh hD
        dsimp [U]
        nlinarith
  calc
    _ ≤ ∫ θ in E, ‖F θ*G θ*H θ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ θ in E, U θ := integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun θ => norm_nonneg _)) hUE
      (by filter_upwards [ae_restrict_mem hE] with θ hθ; exact hbound θ hθ)
    _ ≤ ∫ θ in Set.Ioc 0 1, U θ := setIntegral_mono_set hUi
      (Filter.Eventually.of_forall hU0) (Filter.Eventually.of_forall hsub)
    _ = _ := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      dsimp [U]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add]
      · exact (hF.norm.pow 2).intervalIntegrable 0 1
      · exact (hG.norm.pow 2).intervalIntegrable 0 1

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/EndpointFourierReflection.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open scoped ComplexConjugate

theorem finiteAdditiveSum_neg_real (s : Finset ℕ) (c : ℕ → ℝ) (θ : ℝ) :
    finiteAdditiveSum s (fun n => (c n : ℂ)) (-θ) =
      conj (finiteAdditiveSum s (fun n => (c n : ℂ)) θ) := by
  unfold finiteAdditiveSum
  rw [map_sum]
  apply sum_congr rfl
  intro n _
  rw [map_mul,Complex.conj_ofReal,additivePhase_conj]
  congr 2
  ring

theorem endpointFourierSum_neg_norm (B : ℕ) (a b X : ℝ)
    (g : Finset ℕ → ℝ) (w : ℝ → ℝ) (θ : ℝ) :
    ‖endpointFourierSum B a b X g w (-θ)‖ = ‖endpointFourierSum B a b X g w θ‖ := by
  unfold endpointFourierSum
  rw [finiteAdditiveSum_neg_real]
  exact Complex.norm_conj _

theorem endpointFourierSum_continuous (B : ℕ) (a b X : ℝ)
    (g : Finset ℕ → ℝ) (w : ℝ → ℝ) :
    Continuous (endpointFourierSum B a b X g w) :=
  finiteAdditiveSum_continuous _ _

end JointDickman

end OAI

end
