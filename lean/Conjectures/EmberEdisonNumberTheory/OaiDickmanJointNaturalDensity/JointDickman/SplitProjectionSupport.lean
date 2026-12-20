import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TotientProductTruncation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RemainderFailureWeight
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesMoments

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/OrientedSplitBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset Filter
open scoped Topology

open Classical in
noncomputable def additionRatioTest (Y T a c : ℝ) (U V : Finset ℕ) : ℝ :=
  if T * (c * (∏ p ∈ V, p : ℕ)) ≤ a * (∏ p ∈ U, p : ℕ) ∧
      a * (∏ p ∈ U, p : ℕ) ≤ 2 * (T * (c * (∏ p ∈ V, p : ℕ))) ∧
      Y / 2 ≤ Real.log (∏ p ∈ U, p : ℕ) then 1 else 0

noncomputable def orientedSplitMass (B : ℕ) (A D : Finset ℕ) (Y C T : ℝ) : ℝ :=
  let P := additionPrimes B Y
  let Q := upperAdditionPrimes B Y
  let k := (2 / 5 : ℝ) * Real.log ((B : ℝ) / Y) - C
  keptHighAverage (A ∩ P) (A ∩ Q) (fun I =>
    keptHighAverage (D ∩ P) (D ∩ Q) (fun J =>
      noHighAdditionAverage P Q (remainingPrimeParameter D) k (fun V =>
        noHighAdditionAverage P Q (remainingPrimeParameter A) k (fun U =>
          additionRatioTest Y T (∏ p ∈ I ∪ (A ∩ Q), p : ℕ)
            (∏ p ∈ J ∪ (D ∩ Q), p : ℕ) U V))))

theorem additionRatioTest_average (B : ℕ) (A D : Finset ℕ) (Y T a c : ℝ) :
    subsetAverage (additionPrimes B Y) (conditionalAdditionParameter D) (fun V =>
      subsetAverage (additionPrimes B Y) (conditionalAdditionParameter A)
        (fun U => additionRatioTest Y T a c U V)) = firstAdditionRatioMass B A D Y T a c := by
  classical
  unfold subsetAverage firstAdditionRatioMass additionRatioTest
  apply sum_congr rfl
  intro V _
  congr 1
  apply sum_congr rfl
  intro U _
  simp only [mul_ite, mul_one, mul_zero]


theorem oriented_split_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) (κ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (A D : Finset ℕ) (Y C T : ℝ),
      A ⊆ auxiliaryPrimes B → D ⊆ auxiliaryPrimes B →
      (∏ p ∈ A, p : ℕ) ≤ Real.exp (κ * B) →
      0 < Y → Real.log (auxiliaryCutoff B) ≤ Y → Y ≤ 8 * B → 0 < T →
      orientedSplitMass B A D Y C T ≤
        (1 / 2 : ℝ)^(A ∩ upperAdditionPrimes B Y).card *
        (1 / 2 : ℝ)^(D ∩ upperAdditionPrimes B Y).card *
        (highNoAdditionMass (upperAdditionPrimes B Y) (remainingPrimeParameter D)
          ((2 / 5 : ℝ) * Real.log ((B : ℝ) / Y) - C) *
        highNoAdditionMass (upperAdditionPrimes B Y) (remainingPrimeParameter A)
          ((2 / 5 : ℝ) * Real.log ((B : ℝ) / Y) - C) * (K / Y)) := by
  classical
  obtain ⟨K, hK, hbound⟩ := first_addition_ratio_bound hFord hM κ
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbound] with B hb
  intro A D Y C T hA hD hsize hY0 hY hYB hT
  let P := additionPrimes B Y
  let Q := upperAdditionPrimes B Y
  let k := (2 / 5 : ℝ) * Real.log ((B : ℝ) / Y) - C
  have hd : Disjoint P Q := additionPrimeRanges_disjoint B Y
  have hQA : ∀ p ∈ Q, 0 ≤ remainingPrimeParameter A p ∧ remainingPrimeParameter A p ≤ 1 :=
    fun p hp => remainingPrimeParameter_mem_Icc A (auxiliaryPrimes_prime B p (mem_sdiff.mp hp).1).two_le
  have hQD : ∀ p ∈ Q, 0 ≤ remainingPrimeParameter D p ∧ remainingPrimeParameter D p ≤ 1 :=
    fun p hp => remainingPrimeParameter_mem_Icc D (auxiliaryPrimes_prime B p (mem_sdiff.mp hp).1).two_le
  have hnonneg : 0 ≤ highNoAdditionMass Q (remainingPrimeParameter D) k *
      highNoAdditionMass Q (remainingPrimeParameter A) k :=
    mul_nonneg (highNoAdditionMass_nonneg Q _ k hQD) (highNoAdditionMass_nonneg Q _ k hQA)
  unfold orientedSplitMass
  apply keptHighAverage_pair_bound _ _ _ _ (hd.mono inter_subset_right inter_subset_right)
    (hd.mono inter_subset_right inter_subset_right)
  intro I hI J hJ
  have hIaux : I ∪ (A ∩ Q) ⊆ auxiliaryPrimes B :=
    union_subset (fun p hp => hA (mem_inter.mp (hI hp)).1) (fun p hp => hA (mem_inter.mp hp).1)
  have hJaux : J ∪ (D ∩ Q) ⊆ auxiliaryPrimes B :=
    union_subset (fun p hp => hD (mem_inter.mp (hJ hp)).1) (fun p hp => hD (mem_inter.mp hp).1)
  have ha : (0 : ℝ) < (∏ p ∈ I ∪ (A ∩ Q), p : ℕ) := by
    exact_mod_cast prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hIaux hp)).pos)
  have hc : (0 : ℝ) < (∏ p ∈ J ∪ (D ∩ Q), p : ℕ) := by
    exact_mod_cast prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hJaux hp)).pos)
  rw [noHighAdditionAverage_pair_eq P Q hd]
  change highNoAdditionMass Q (remainingPrimeParameter D) k *
      highNoAdditionMass Q (remainingPrimeParameter A) k *
        subsetAverage P (conditionalAdditionParameter D) (fun V =>
          subsetAverage P (conditionalAdditionParameter A) (fun U =>
            additionRatioTest Y T (∏ p ∈ I ∪ (A ∩ Q), p : ℕ)
              (∏ p ∈ J ∪ (D ∩ Q), p : ℕ) U V)) ≤ _
  rw [additionRatioTest_average]
  exact mul_le_mul_of_nonneg_left
    (hb A D Y T _ _ hA hsize hY hYB hT ha hc) hnonneg

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/RegularOrientedSplit.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset Filter
open scoped Topology


theorem regular_oriented_split_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) (κ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (A D : Finset ℕ) (L i : ℕ) (τ C T : ℝ),
      A ⊆ auxiliaryPrimes B → D ⊆ auxiliaryPrimes B →
      (∏ p ∈ A, p : ℕ) ≤ Real.exp (κ * B) →
      RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D →
      0 < primeTailEndpoint B i →
      Real.log (auxiliaryCutoff B) ≤ primeTailEndpoint B i →
      primeTailEndpoint B i ≤ 8 * B → 0 < T →
      orientedSplitMass B A D (primeTailEndpoint B i) C T ≤
        K * (2 : ℝ)^(4 * C) * (primeTailEndpoint B i / B)^amplificationExponent /
          primeTailEndpoint B i := by
  obtain ⟨K, hK, hbound⟩ := oriented_split_bound hFord hM κ
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop 0] with B hb hB
  intro A D L i τ C T hA hD hsize hAr hDr hY hYL hYB hT
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  let Y := primeTailEndpoint B i
  let Q := upperAdditionPrimes B Y
  let k := (2 / 5 : ℝ) * Real.log ((B : ℝ) / Y) - C
  have ha : k ≤ ((A ∩ Q).card : ℝ) := by
    rw [selected_upperAdditionPrimes hA]
    exact hAr.2 i
  have hd : k ≤ ((D ∩ Q).card : ℝ) := by
    rw [selected_upperAdditionPrimes hD]
    exact hDr.2 i
  have hparam (S : Finset ℕ) : ∀ p ∈ Q,
      0 ≤ remainingPrimeParameter S p ∧ remainingPrimeParameter S p ≤ 1 :=
    fun p hp => remainingPrimeParameter_mem_Icc S (auxiliaryPrimes_prime B p (mem_sdiff.mp hp).1).two_le
  have hx := highNoAdditionMass_nonneg Q (remainingPrimeParameter D) k (hparam D)
  have hy := highNoAdditionMass_nonneg Q (remainingPrimeParameter A) k (hparam A)
  have hxb := remaining_high_no_addition_bound Q (remainingPrimeParameter D) k (hparam D)
  have hyb := remaining_high_no_addition_bound Q (remainingPrimeParameter A) k (hparam A)
  have hfour := high_coin_four_factor_bound hB0 hY ha hd hx hy hxb hyb
  have hraw := hb A D Y C T hA hD hsize hY hYL hYB hT
  have hmul := mul_le_mul_of_nonneg_right hfour (div_nonneg hK.le hY.le)
  calc
    _ ≤ (1 / 2 : ℝ)^(A ∩ Q).card * (1 / 2 : ℝ)^(D ∩ Q).card *
        (highNoAdditionMass Q (remainingPrimeParameter D) k *
          highNoAdditionMass Q (remainingPrimeParameter A) k) * (K / Y) := by
      convert hraw using 1; ring
    _ ≤ ((2 : ℝ)^(4 * C) * (Y / B)^amplificationExponent) * (K / Y) := hmul
    _ = _ := by ring


theorem regular_oriented_scale_sum
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) (κ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (A D : Finset ℕ) (L : ℕ) (S : Finset ℕ) (τ C T : ℝ),
      A ⊆ auxiliaryPrimes B → D ⊆ auxiliaryPrimes B →
      (∏ p ∈ A, p : ℕ) ≤ Real.exp (κ * B) →
      RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D →
      (∀ i ∈ S, primeTailEndpoint B i ≤ 8 * B) → 0 < T →
      (∑ i ∈ S, orientedSplitMass B A D (primeTailEndpoint B i) C T) ≤ K * (2 : ℝ)^(4 * C) / B := by
  obtain ⟨K, hK, hbound⟩ := regular_oriented_split_bound hFord hM κ
  let G := (8 : ℝ)^(amplificationExponent - 1) *
    ((2 : ℝ)^(amplificationExponent - 1) / ((2 : ℝ)^(amplificationExponent - 1) - 1))
  have hpow : 1 < (2 : ℝ)^(amplificationExponent - 1) :=
    Real.one_lt_rpow (by norm_num) (sub_pos.mpr amplificationExponent_gt_one)
  have hG : 0 < G := by dsimp [G]; positivity
  have hlog : Tendsto (fun B : ℕ => Real.log (auxiliaryCutoff B)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp auxiliaryCutoff_tendsto)
  refine ⟨K * G, mul_pos hK hG, ?_⟩
  filter_upwards [hbound, hlog.eventually_gt_atTop 0, eventually_gt_atTop 0] with B hb hL0 hB
  intro A D L S τ C T hA hD hsize hAr hDr hcap hT
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hY0 (i : ℕ) : 0 < primeTailEndpoint B i := mul_pos (by positivity) hL0
  have hYL (i : ℕ) : Real.log (auxiliaryCutoff B) ≤ primeTailEndpoint B i := by
    exact le_mul_of_one_le_left hL0.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hs := amplification_scale_sum S hB0 hL0 hcap
  change (∑ i ∈ S, (primeTailEndpoint B i / B)^amplificationExponent / primeTailEndpoint B i) ≤ G / B at hs
  calc
    _ ≤ ∑ i ∈ S, K * (2 : ℝ)^(4 * C) * (primeTailEndpoint B i / B)^amplificationExponent / primeTailEndpoint B i :=
      sum_le_sum (fun i hi => hb A D L i τ C T hA hD hsize hAr hDr (hY0 i) (hYL i) (hcap i hi) hT)
    _ = (K * (2 : ℝ)^(4 * C)) *
        ∑ i ∈ S, (primeTailEndpoint B i / B)^amplificationExponent / primeTailEndpoint B i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ (K * (2 : ℝ)^(4 * C)) * (G / B) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/NoChangeSplitBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset Filter
open scoped Topology

theorem highPrimePart_at_cutoff {B : ℕ} {A : Finset ℕ} (hB : 1 < B)
    (hA : A ⊆ auxiliaryPrimes B) : highPrimePart (Real.log (auxiliaryCutoff B)) A = A := by
  classical
  apply filter_eq_self.mpr
  intro p hp
  have hP0 : (0 : ℝ) < auxiliaryCutoff B := by
    exact_mod_cast pow_pos (Nat.zero_lt_of_lt hB) 1000
  exact Real.log_lt_log hP0 (mem_filter.mp (hA hp)).2


noncomputable def noChangeSplitMass (B : ℕ) (A D : Finset ℕ) (C : ℝ) : ℝ :=
  let k := (2 / 5 : ℝ) * Real.log ((B : ℝ) / Real.log (auxiliaryCutoff B)) - C
  (1 / 2 : ℝ)^A.card * (1 / 2 : ℝ)^D.card *
    (highNoAdditionMass (auxiliaryPrimes B) (remainingPrimeParameter D) k *
      highNoAdditionMass (auxiliaryPrimes B) (remainingPrimeParameter A) k)

theorem regular_no_change_split_bound {B L : ℕ} {A D : Finset ℕ} {τ C : ℝ}
    (hB : 1 < B) (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B)
    (hAr : RegularPrimeSet B L τ C A) (hDr : RegularPrimeSet B L τ C D) :
    noChangeSplitMass B A D C ≤ (2 : ℝ)^(4 * C) * (auxiliaryRatio B)^(-amplificationExponent) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hY0 : 0 < Real.log (auxiliaryCutoff B) := by
    rw [log_auxiliaryCutoff]
    exact mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hB))
  let k := (2 / 5 : ℝ) * Real.log ((B : ℝ) / Real.log (auxiliaryCutoff B)) - C
  have ha : k ≤ (A.card : ℝ) := by
    have hh := hAr.2 0
    simp only [primeTailEndpoint, pow_zero, one_mul] at hh
    change k ≤ (highPrimePart (Real.log (auxiliaryCutoff B)) A).card at hh
    rwa [highPrimePart_at_cutoff hB hA] at hh
  have hd : k ≤ (D.card : ℝ) := by
    have hh := hDr.2 0
    simp only [primeTailEndpoint, pow_zero, one_mul] at hh
    change k ≤ (highPrimePart (Real.log (auxiliaryCutoff B)) D).card at hh
    rwa [highPrimePart_at_cutoff hB hD] at hh
  have hparam (S : Finset ℕ) : ∀ p ∈ auxiliaryPrimes B,
      0 ≤ remainingPrimeParameter S p ∧ remainingPrimeParameter S p ≤ 1 :=
    fun p hp => remainingPrimeParameter_mem_Icc S (auxiliaryPrimes_prime B p hp).two_le
  have hh := high_coin_four_factor_bound hB0 hY0 ha hd
    (highNoAdditionMass_nonneg _ _ k (hparam D))
    (highNoAdditionMass_nonneg _ _ k (hparam A))
    (remaining_high_no_addition_bound _ _ k (hparam D))
    (remaining_high_no_addition_bound _ _ k (hparam A))
  have heq : Real.log (auxiliaryCutoff B) / (B : ℝ) = (auxiliaryRatio B)⁻¹ := by
    rw [log_auxiliaryCutoff, auxiliaryRatio, inv_div]
  rw [heq, ← Real.rpow_neg_eq_inv_rpow] at hh
  exact hh

theorem regular_no_change_vanishing (L : ℕ) (τ C : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℕ in atTop, ∀ A D : Finset ℕ,
      A ⊆ auxiliaryPrimes B → D ⊆ auxiliaryPrimes B →
      RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D →
      (B : ℝ) * noChangeSplitMass B A D C ≤ ε := by
  intro ε hε
  have ht := amplification_no_change_tendsto.const_mul ((2 : ℝ)^(4 * C))
  simp only [mul_zero] at ht
  filter_upwards [ht.eventually (eventually_le_nhds hε), eventually_gt_atTop 1] with B hb hB
  intro A D hA hD hAr hDr
  have hh := mul_le_mul_of_nonneg_left (regular_no_change_split_bound hB hA hD hAr hDr)
    (Nat.cast_nonneg B)
  calc
    _ ≤ (2 : ℝ)^(4 * C) * ((B : ℝ) * (auxiliaryRatio B)^(-amplificationExponent)) := by
      convert hh using 1; ring
    _ ≤ ε := hb

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SplitSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem remainingSubsetMass_eq_zero {P A R : Finset ℕ} (hd : ¬ Disjoint A R) :
    bernoulliSubsetMass P (remainingPrimeParameter A) R = 0 := by
  classical
  obtain ⟨p, hpA, hpR⟩ := not_disjoint_iff.mp hd
  unfold bernoulliSubsetMass
  have hz : (∏ p ∈ R, remainingPrimeParameter A p) = 0 :=
    prod_eq_zero hpR (by simp only [remainingPrimeParameter, hpA, ite_true])
  rw [hz, zero_mul]


theorem no_high_changes_retained_added {A R I U : Finset ℕ} {Y : ℝ}
    (hd : Disjoint A R) (hI : I ⊆ A) (hU : U ⊆ R)
    (hno : ∀ p ∈ symmDiff A (I ∪ U), Real.log p ≤ Y) :
    highPrimePart Y I = highPrimePart Y A ∧ highPrimePart Y U = ∅ := by
  classical
  constructor
  · ext p
    simp only [highPrimePart, mem_filter]
    constructor
    · rintro ⟨hp, hy⟩
      exact ⟨hI hp, hy⟩
    · rintro ⟨hp, hy⟩
      refine ⟨?_, hy⟩
      by_contra hn
      have hnu : p ∉ U := fun hu => disjoint_left.mp hd hp (hU hu)
      have hm : p ∈ symmDiff A (I ∪ U) :=
        mem_symmDiff.mpr (Or.inl ⟨hp, by simpa only [mem_union, not_or] using And.intro hn hnu⟩)
      exact (not_le_of_gt hy) (hno p hm)
  · apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpu, hy⟩ := mem_filter.mp hp
    have hna : p ∉ A := fun ha => disjoint_left.mp hd ha (hU hpu)
    have hm : p ∈ symmDiff A (I ∪ U) :=
      mem_symmDiff.mpr (Or.inr ⟨mem_union_right I hpu, hna⟩)
    exact (not_le_of_gt hy) (hno p hm)


theorem addition_product_log_large {P A I U : Finset ℕ} {Y : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hU : U ⊆ P)
    (hadd : ∃ p ∈ (I ∪ U) \ A, Y / 2 < Real.log p) (hI : I ⊆ A) :
    Y / 2 < Real.log (∏ p ∈ U, p : ℕ) := by
  obtain ⟨p, hp, hy⟩ := hadd
  obtain ⟨hpIU, hpA⟩ := mem_sdiff.mp hp
  have hpU : p ∈ U := (mem_union.mp hpIU).elim (fun h => False.elim (hpA (hI h))) id
  have hn : 0 < ∏ p ∈ U, p := prod_pos (fun q hq => (hP q (hU hq)).pos)
  have hle : p ≤ ∏ p ∈ U, p := Nat.le_of_dvd hn (dvd_prod_of_mem (fun p : ℕ => p) hpU)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p (hU hpU)).pos
  exact hy.trans_le (Real.log_le_log hp0 (by exact_mod_cast hle))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SplitProjectionSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem retained_high_projection {B : ℕ} {Y : ℝ} {A R I U : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hR : R ⊆ auxiliaryPrimes B)
    (hd : Disjoint A R) (hI : I ⊆ A) (hU : U ⊆ R)
    (hno : ∀ p ∈ symmDiff A (I ∪ U), Real.log p ≤ Y) :
    I ∩ upperAdditionPrimes B Y = A ∩ upperAdditionPrimes B Y ∧
      U ∩ upperAdditionPrimes B Y = ∅ := by
  obtain ⟨hi, hu⟩ := no_high_changes_retained_added hd hI hU hno
  rw [selected_upperAdditionPrimes (hI.trans hA), selected_upperAdditionPrimes hA,
    selected_upperAdditionPrimes (hU.trans hR)]
  exact ⟨hi, hu⟩

theorem retained_low_high_union {B : ℕ} {Y : ℝ} {A I : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hI : I ⊆ A)
    (hhigh : I ∩ upperAdditionPrimes B Y = A ∩ upperAdditionPrimes B Y) :
    (I ∩ (A ∩ additionPrimes B Y)) ∪ (A ∩ upperAdditionPrimes B Y) = I := by
  have hi : I ∩ (A ∩ additionPrimes B Y) = I ∩ additionPrimes B Y := by
    ext p
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hI h.1, h.2⟩⟩
  rw [hi, ← hhigh]
  exact selected_additionPrimeRanges_union (hI.trans hA)

theorem added_low_projection {B : ℕ} {Y : ℝ} {U : Finset ℕ}
    (hU : U ⊆ auxiliaryPrimes B) (hhigh : U ∩ upperAdditionPrimes B Y = ∅) :
    U ∩ additionPrimes B Y = U := by
  have hh := selected_additionPrimeRanges_union hU (Y := Y)
  rwa [hhigh, union_empty] at hh


theorem native_oriented_ratio_test {B T : ℕ} {Y : ℝ}
    {A D R Q I J U V : Finset ℕ}
    (hB : 0 < B) (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B)
    (hR : R ⊆ auxiliaryPrimes B) (hQ : Q ⊆ auxiliaryPrimes B)
    (hAR : Disjoint A R) (hDQ : Disjoint D Q)
    (hI : I ⊆ A) (hJ : J ⊆ D) (hU : U ⊆ R) (hV : V ⊆ Q)
    (hnoA : ∀ p ∈ symmDiff A (I ∪ U), Real.log p ≤ Y)
    (hnoD : ∀ p ∈ symmDiff D (J ∪ V), Real.log p ≤ Y)
    (hpair : (∏ p ∈ I ∪ U, p, ∏ p ∈ J ∪ V, p) ∈ amplificationCoefficientPairs B T)
    (hadd : ∃ p ∈ (I ∪ U) \ A, Y / 2 < Real.log p) :
    additionRatioTest Y T
      (∏ p ∈ (I ∩ (A ∩ additionPrimes B Y)) ∪ (A ∩ upperAdditionPrimes B Y), p : ℕ)
      (∏ p ∈ (J ∩ (D ∩ additionPrimes B Y)) ∪ (D ∩ upperAdditionPrimes B Y), p : ℕ)
      (U ∩ additionPrimes B Y) (V ∩ additionPrimes B Y) = 1 := by
  classical
  obtain ⟨hIA, hUhi⟩ := retained_high_projection hA hR hAR hI hU hnoA
  obtain ⟨hJD, hVhi⟩ := retained_high_projection hD hQ hDQ hJ hV hnoD
  rw [retained_low_high_union hA hI hIA, retained_low_high_union hD hJ hJD,
    added_low_projection (hU.trans hR) hUhi, added_low_projection (hV.trans hQ) hVhi]
  have hIU : Disjoint I U := hAR.mono hI hU
  have hJV : Disjoint J V := hDQ.mono hJ hV
  obtain ⟨_, _, hlo, hhi⟩ := (mem_amplificationCoefficientPairs hB).mp hpair
  have hlo' : (T : ℝ) * ((∏ p ∈ J, p : ℕ) * (∏ p ∈ V, p : ℕ)) ≤
      (∏ p ∈ I, p : ℕ) * (∏ p ∈ U, p : ℕ) := by
    rw [prod_union hIU, prod_union hJV] at hlo
    exact_mod_cast hlo
  have hhi' : (∏ p ∈ I, p : ℕ) * (∏ p ∈ U, p : ℕ) ≤
      2 * ((T : ℝ) * ((∏ p ∈ J, p : ℕ) * (∏ p ∈ V, p : ℕ))) := by
    rw [prod_union hIU, prod_union hJV] at hhi
    have hh : (∏ p ∈ I, p : ℕ) * (∏ p ∈ U, p : ℕ) <
        2 * (T : ℝ) * ((∏ p ∈ J, p : ℕ) * (∏ p ∈ V, p : ℕ)) := by exact_mod_cast hhi
    nlinarith only [hh]
  have hlarge := addition_product_log_large (auxiliaryPrimes_prime B) (hU.trans hR) hadd hI
  unfold additionRatioTest
  rw [ite_eq_left ⟨hlo', hhi', hlarge.le⟩]

end JointDickman

end OAI

end
