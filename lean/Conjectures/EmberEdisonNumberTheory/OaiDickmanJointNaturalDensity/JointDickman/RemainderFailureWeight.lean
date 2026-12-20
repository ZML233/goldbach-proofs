import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.InteriorAmplificationWindows
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SignedRegularityLoss
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ConditionalPrimeParameters
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ProductComparison
import Mathlib.Algebra.Order.Archimedean.Basic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormHarmonic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SubsetThinning.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

open Classical in
noncomputable def subsetRetentionMass {α : Type*} [DecidableEq α]
    (S T : Finset α) : ℝ := if T ⊆ S then (1 / 2 : ℝ)^S.card else 0

theorem fairRetentionMass_subsets {α : Type*} [DecidableEq α]
    (P : Finset α) (S T : P.powerset) :
    fairRetentionMass (subsetHitEquiv P S) (subsetHitEquiv P T) =
      subsetRetentionMass S.val T.val := by
  classical
  have heq : fairRetentionMass (subsetHitEquiv P S) (subsetHitEquiv P T) =
      ∏ p ∈ P, if p ∈ S.val then (1 / 2 : ℝ) else if p ∈ T.val then 0 else 1 := by
    unfold fairRetentionMass finiteProductMass
    calc
      _ = ∏ p : P, if p.val ∈ S.val then (1 / 2 : ℝ) else if p.val ∈ T.val then 0 else 1 := by
        apply prod_congr rfl
        intro p _
        by_cases hs : p.val ∈ S.val <;> by_cases ht : p.val ∈ T.val <;>
          norm_num [subsetHitEquiv, fairRetentionBitMass, bernoulliBitMass, hs, ht]
      _ = _ := prod_coe_sort P (fun p => if p ∈ S.val then (1 / 2 : ℝ) else if p ∈ T.val then 0 else 1)

  rw [heq]
  by_cases ht : T.val ⊆ S.val
  · rw [subsetRetentionMass, ite_eq_left ht]
    have hp (p : α) : (if p ∈ S.val then (1 / 2 : ℝ) else if p ∈ T.val then 0 else 1) =
        if p ∈ S.val then (1 / 2 : ℝ) else 1 := by
      by_cases hs : p ∈ S.val
      · simp [hs]
      · have hn : p ∉ T.val := fun h => hs (ht h)
        simp [hs, hn]
    simp_rw [hp]
    rw [← prod_filter]
    have hf : P.filter (fun p => p ∈ S.val) = S.val := by
      ext p
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hp => (mem_powerset.mp S.property) hp)
    rw [hf, prod_const]
  · rw [subsetRetentionMass, ite_eq_right ht]
    obtain ⟨p, hpT, hpS⟩ := not_subset.mp ht
    apply prod_eq_zero (mem_powerset.mp T.property hpT)
    simp only [hpT, hpS, ite_false, ite_true]

theorem subsetRetentionMass_marginal {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) {T : Finset α} (hT : T ⊆ P) :
    (∑ S ∈ P.powerset, bernoulliSubsetMass P q S * subsetRetentionMass S T) =
      bernoulliSubsetMass P (fun p => q p / 2) T := by
  classical
  let t : P.powerset := ⟨T, mem_powerset.mpr hT⟩
  have h := fairRetentionMass_marginal (fun p : P => q p.val) (subsetHitEquiv P t)
  rw [← (subsetHitEquiv P).sum_comp] at h
  change (∑ s : P.powerset,
    finiteProductMass (fun p : P => bernoulliBitMass (q p.val)) (subsetHitEquiv P s) *
      fairRetentionMass (subsetHitEquiv P s) (subsetHitEquiv P t)) =
    finiteProductMass (fun p : P => bernoulliBitMass (q p.val / 2)) (subsetHitEquiv P t) at h
  simp_rw [bernoulliSubsetMass_eq_product, fairRetentionMass_subsets] at h
  rw [bernoulliSubsetMass_eq_product P (fun p => q p / 2) t] at h
  exact (sum_coe_sort P.powerset (fun S => bernoulliSubsetMass P q S * subsetRetentionMass S T)).symm.trans h


theorem subsetRetentionMass_expectation {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (F : Finset α → ℝ) :
    (∑ S ∈ P.powerset, bernoulliSubsetMass P q S *
      ∑ T ∈ P.powerset, subsetRetentionMass S T * F T) =
      ∑ T ∈ P.powerset, bernoulliSubsetMass P (fun p => q p / 2) T * F T := by
  classical
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [← sum_mul, subsetRetentionMass_marginal P q (mem_powerset.mp hT)]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ThinningRanges.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem sum_powerset_partition {α : Type*} [DecidableEq α]
    (P Q : Finset α) (hd : Disjoint P Q) (F : Finset α → ℝ) :
    (∑ S ∈ (P ∪ Q).powerset, F S) = ∑ A ∈ P.powerset, ∑ D ∈ Q.powerset, F (A ∪ D) := by
  classical
  have he := (subsetPartitionEquiv P Q hd).symm.sum_comp (fun S : (P ∪ Q).powerset => F S.val)
  rw [Fintype.sum_prod_type] at he
  calc
    _ = ∑ S : (P ∪ Q).powerset, F S.val := (sum_coe_sort _ _).symm
    _ = ∑ A : P.powerset, ∑ D : Q.powerset, F (A.val ∪ D.val) := he.symm
    _ = _ := (sum_coe_sort P.powerset (fun A => ∑ D : Q.powerset, F (A ∪ D.val))).trans
      (sum_congr rfl (fun A _ => sum_coe_sort Q.powerset (fun D => F (A ∪ D))))

theorem subsetRetentionMass_union {α : Type*} [DecidableEq α]
    {P Q S R U V : Finset α} (hd : Disjoint P Q)
    (hS : S ⊆ P) (hR : R ⊆ Q) (hU : U ⊆ P) (hV : V ⊆ Q) :
    subsetRetentionMass (S ∪ R) (U ∪ V) = subsetRetentionMass S U * subsetRetentionMass R V := by
  classical
  have hu : U ∪ V ⊆ S ∪ R ↔ U ⊆ S ∧ V ⊆ R := by
    constructor
    · intro h
      constructor
      · intro p hp
        rcases mem_union.mp (h (mem_union_left V hp)) with hs | hr
        · exact hs
        · exact False.elim (disjoint_left.mp hd (hU hp) (hR hr))
      · intro p hp
        rcases mem_union.mp (h (mem_union_right U hp)) with hs | hr
        · exact False.elim (disjoint_left.mp hd (hS hs) (hV hp))
        · exact hr
    · rintro ⟨hu, hv⟩
      exact union_subset_union hu hv
  have hc := card_union_of_disjoint (hd.mono hS hR)
  by_cases hus : U ⊆ S <;> by_cases hvr : V ⊆ R <;>
    simp [subsetRetentionMass, hu, hus, hvr, hc, pow_add]

noncomputable def jointRetentionMass {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (S T : Finset α) : ℝ :=
  bernoulliSubsetMass P q S * subsetRetentionMass S T

theorem jointRetentionMass_union {α : Type*} [DecidableEq α]
    {P Q S R U V : Finset α} (hd : Disjoint P Q)
    (hS : S ⊆ P) (hR : R ⊆ Q) (hU : U ⊆ P) (hV : V ⊆ Q) (q : α → ℝ) :
    jointRetentionMass (P ∪ Q) q (S ∪ R) (U ∪ V) =
      jointRetentionMass P q S U * jointRetentionMass Q q R V := by
  unfold jointRetentionMass
  rw [bernoulliSubsetMass_union hd hS hR, subsetRetentionMass_union hd hS hR hU hV]
  ring


theorem jointRetentionMass_partition {α : Type*} [DecidableEq α]
    (P Q : Finset α) (hd : Disjoint P Q) (q : α → ℝ) (F : Finset α → Finset α → ℝ) :
    (∑ S ∈ (P ∪ Q).powerset, ∑ T ∈ (P ∪ Q).powerset,
      jointRetentionMass (P ∪ Q) q S T * F S T) =
      ∑ S ∈ P.powerset, ∑ R ∈ Q.powerset, ∑ U ∈ P.powerset, ∑ V ∈ Q.powerset,
        jointRetentionMass P q S U * jointRetentionMass Q q R V * F (S ∪ R) (U ∪ V) := by
  rw [sum_powerset_partition P Q hd]
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro R hR
  rw [sum_powerset_partition P Q hd]
  apply sum_congr rfl
  intro U hU
  apply sum_congr rfl
  intro V hV
  rw [jointRetentionMass_union hd (mem_powerset.mp hS) (mem_powerset.mp hR)
    (mem_powerset.mp hU) (mem_powerset.mp hV)]

open Classical in

theorem remaining_high_no_addition_bound {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (k : ℝ)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1) :
    (∑ S ∈ P.powerset, if k ≤ (S.card : ℝ) then jointRetentionMass P q S ∅ else 0) ≤
      (1 / 2 : ℝ)^k := by
  have hpow {n : ℕ} (hn : k ≤ (n : ℝ)) : (1 / 2 : ℝ)^n ≤ (1 / 2 : ℝ)^k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hn
  calc
    _ ≤ ∑ S ∈ P.powerset, bernoulliSubsetMass P q S * (1 / 2 : ℝ)^k := by
      apply sum_le_sum
      intro S hS
      have hm := bernoulliSubsetMass_nonneg (mem_powerset.mp hS) hq
      split_ifs with hs
      · unfold jointRetentionMass subsetRetentionMass
        simp only [empty_subset, ite_true]
        exact mul_le_mul_of_nonneg_left (hpow hs) hm
      · exact mul_nonneg hm (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by rw [← sum_mul, bernoulliSubsetMass_sum, one_mul]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/HighLowThinning.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem partition_union_inter_left {α : Type*} [DecidableEq α]
    {P Q A D : Finset α} (hd : Disjoint P Q) (hA : A ⊆ P) (hD : D ⊆ Q) :
    (A ∪ D) ∩ P = A := by
  ext p
  have ha := @hA p
  have hn : p ∈ D → p ∉ P := fun hp hpp => disjoint_left.mp hd hpp (hD hp)
  simp only [mem_inter, mem_union]
  tauto

theorem partition_union_inter_right {α : Type*} [DecidableEq α]
    {P Q A D : Finset α} (hd : Disjoint P Q) (hA : A ⊆ P) (hD : D ⊆ Q) :
    (A ∪ D) ∩ Q = D := by
  rw [union_comm]
  exact partition_union_inter_left hd.symm hD hA

open Classical in
noncomputable def highNoAdditionMass {α : Type*} [DecidableEq α]
    (Q : Finset α) (q : α → ℝ) (k : ℝ) : ℝ :=
  ∑ R ∈ Q.powerset, if k ≤ (R.card : ℝ) then jointRetentionMass Q q R ∅ else 0

open Classical in

theorem high_low_thinning_factor {α : Type*} [DecidableEq α]
    (P Q : Finset α) (hd : Disjoint P Q) (q : α → ℝ) (k : ℝ) (F : Finset α → ℝ) :
    (∑ S ∈ (P ∪ Q).powerset, ∑ T ∈ (P ∪ Q).powerset,
      jointRetentionMass (P ∪ Q) q S T *
        (if k ≤ ((S ∩ Q).card : ℝ) ∧ T ∩ Q = ∅ then F (T ∩ P) else 0)) =
      highNoAdditionMass Q q k *
        (∑ U ∈ P.powerset, bernoulliSubsetMass P (fun p => q p / 2) U * F U) := by
  classical
  rw [jointRetentionMass_partition P Q hd]
  have hinner (S R U : Finset α) (hS : S ⊆ P) (hR : R ⊆ Q) (hU : U ⊆ P) :
      (∑ V ∈ Q.powerset, jointRetentionMass P q S U * jointRetentionMass Q q R V *
        (if k ≤ (((S ∪ R) ∩ Q).card : ℝ) ∧ (U ∪ V) ∩ Q = ∅ then F ((U ∪ V) ∩ P) else 0)) =
      jointRetentionMass P q S U * (if k ≤ (R.card : ℝ) then jointRetentionMass Q q R ∅ else 0) * F U := by
    have heq (V : Finset α) (hV : V ∈ Q.powerset) :
        jointRetentionMass P q S U * jointRetentionMass Q q R V *
          (if k ≤ (((S ∪ R) ∩ Q).card : ℝ) ∧ (U ∪ V) ∩ Q = ∅ then F ((U ∪ V) ∩ P) else 0) =
        if V = ∅ then
          jointRetentionMass P q S U * (if k ≤ (R.card : ℝ) then jointRetentionMass Q q R ∅ else 0) * F U
        else 0 := by
      rw [partition_union_inter_right hd hS hR,
        partition_union_inter_right hd hU (mem_powerset.mp hV),
        partition_union_inter_left hd hU (mem_powerset.mp hV)]
      by_cases hv : V = ∅ <;> by_cases hk : k ≤ (R.card : ℝ) <;> simp [hv, hk]
    rw [sum_congr rfl heq]
    simp only [sum_ite_eq', empty_mem_powerset, ite_true]
  calc
    _ = ∑ S ∈ P.powerset, ∑ R ∈ Q.powerset, ∑ U ∈ P.powerset,
        jointRetentionMass P q S U * (if k ≤ (R.card : ℝ) then jointRetentionMass Q q R ∅ else 0) * F U := by
      apply sum_congr rfl
      intro S hS
      apply sum_congr rfl
      intro R hR
      apply sum_congr rfl
      intro U hU
      exact hinner S R U (mem_powerset.mp hS) (mem_powerset.mp hR) (mem_powerset.mp hU)
    _ = highNoAdditionMass Q q k *
        (∑ S ∈ P.powerset, ∑ U ∈ P.powerset, jointRetentionMass P q S U * F U) := by
      unfold highNoAdditionMass
      rw [sum_comm]
      rw [sum_mul]
      apply sum_congr rfl
      intro R _
      simp only [mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro U _
      ring
    _ = _ := by
      congr 1
      simpa only [jointRetentionMass, ← mul_sum, mul_assoc] using subsetRetentionMass_expectation P q F

open Classical in

theorem fixed_high_retention_factor {α : Type*} [DecidableEq α]
    (P Q : Finset α) (hd : Disjoint P Q) (F : Finset α → ℝ) :
    (∑ S ∈ (P ∪ Q).powerset, bernoulliSubsetMass (P ∪ Q) (fun _ => (1 / 2 : ℝ)) S *
      (if S ∩ Q = Q then F (S ∩ P) else 0)) =
      (1 / 2 : ℝ)^Q.card * (∑ A ∈ P.powerset, bernoulliSubsetMass P (fun _ => (1 / 2 : ℝ)) A * F A) := by
  classical
  rw [bernoulliSubsetMass_partition_sum P Q hd]
  have hi (A : Finset α) (hA : A ⊆ P) :
      (∑ D ∈ Q.powerset,
        bernoulliSubsetMass P (fun _ => (1 / 2 : ℝ)) A *
          bernoulliSubsetMass Q (fun _ => (1 / 2 : ℝ)) D *
            (if (A ∪ D) ∩ Q = Q then F ((A ∪ D) ∩ P) else 0)) =
      (1 / 2 : ℝ)^Q.card * (bernoulliSubsetMass P (fun _ => (1 / 2 : ℝ)) A * F A) := by
    have he (D : Finset α) (hD : D ∈ Q.powerset) :
        bernoulliSubsetMass P (fun _ => (1 / 2 : ℝ)) A *
          bernoulliSubsetMass Q (fun _ => (1 / 2 : ℝ)) D *
            (if (A ∪ D) ∩ Q = Q then F ((A ∪ D) ∩ P) else 0) =
        if D = Q then bernoulliSubsetMass P (fun _ => (1 / 2 : ℝ)) A *
          bernoulliSubsetMass Q (fun _ => (1 / 2 : ℝ)) Q * F A else 0 := by
      rw [partition_union_inter_right hd hA (mem_powerset.mp hD),
        partition_union_inter_left hd hA (mem_powerset.mp hD)]
      split_ifs with h
      · rw [h]
      · exact mul_zero _
    rw [sum_congr rfl he]
    simp only [sum_ite_eq', mem_powerset.mpr (Subset.refl Q), ite_true,
      bernoulliSubsetMass_half (Subset.refl Q)]
    ring
  rw [sum_congr rfl (fun A hA => hi A (mem_powerset.mp hA)), mul_sum]

open Classical in

theorem high_low_thinning_bound {α : Type*} [DecidableEq α]
    (P Q : Finset α) (hd : Disjoint P Q) (q : α → ℝ) (k K : ℝ) (hK : 0 ≤ K)
    (hq : ∀ p ∈ P ∪ Q, 0 ≤ q p ∧ q p ≤ 1) (F : Finset α → ℝ)
    (hF : (∑ U ∈ P.powerset, bernoulliSubsetMass P (fun p => q p / 2) U * F U) ≤ K) :
    (∑ S ∈ (P ∪ Q).powerset, ∑ T ∈ (P ∪ Q).powerset,
      jointRetentionMass (P ∪ Q) q S T *
        (if k ≤ ((S ∩ Q).card : ℝ) ∧ T ∩ Q = ∅ then F (T ∩ P) else 0)) ≤
      (1 / 2 : ℝ)^k * K := by
  rw [high_low_thinning_factor P Q hd]
  have hnonneg : 0 ≤ highNoAdditionMass Q q k := by
    unfold highNoAdditionMass
    apply sum_nonneg
    intro R hR
    split_ifs
    · unfold jointRetentionMass subsetRetentionMass
      simp only [empty_subset, ite_true]
      exact mul_nonneg (bernoulliSubsetMass_nonneg (mem_powerset.mp hR)
        (fun p hp => hq p (mem_union_right P hp))) (by positivity)
    · exact le_rfl
  exact (mul_le_mul_of_nonneg_left hF hnonneg).trans
    (mul_le_mul_of_nonneg_right (remaining_high_no_addition_bound Q q k
      (fun p hp => hq p (mem_union_right P hp))) hK)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FourSubsetFailure.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

open Classical in
noncomputable def fairFourSubsetFailureAt (B L : ℕ) (τ C : ℝ) (A D : Finset ℕ) : ℝ :=
  ∑ R ∈ (auxiliaryPrimes B).powerset, ∑ Q ∈ (auxiliaryPrimes B).powerset,
    if (RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D) ∧
        (RegularPrimeSet B L τ C R ∧ RegularPrimeSet B L τ C Q) then 0 else
      fairSelectedRemainingMass (auxiliaryPrimes B) A R *
        fairSelectedRemainingMass (auxiliaryPrimes B) D Q

open Classical in
noncomputable def fairFourSubsetFailure (B L T : ℕ) (τ C : ℝ) : ℝ :=
  ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
    if (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ amplificationCoefficientPairs B T then
      fairFourSubsetFailureAt B L τ C A D else 0

theorem fairRemainingPairFailure_nonneg (B L : ℕ) (τ C : ℝ) {A D : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B) :
    0 ≤ fairRemainingPairFailure B L τ C A D := by
  unfold fairRemainingPairFailure
  apply sum_nonneg
  intro R hR
  apply sum_nonneg
  intro Q hQ
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (fairSelectedRemainingMass_nonneg (auxiliaryPrimes_prime B) hA (mem_powerset.mp hR))
      (fairSelectedRemainingMass_nonneg (auxiliaryPrimes_prime B) hD (mem_powerset.mp hQ))

open Classical in
theorem fairFourSubsetFailureAt_union (B L : ℕ) (τ C : ℝ) {A D : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B) :
    fairFourSubsetFailureAt B L τ C A D ≤
      (if RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D then 0 else
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) A *
          bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) D) +
      fairRemainingPairFailure B L τ C A D := by
  by_cases hreg : RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D
  · simp only [fairFourSubsetFailureAt, hreg, true_and, ite_true, zero_add, fairRemainingPairFailure]
    exact le_rfl
  · simp only [fairFourSubsetFailureAt, hreg, false_and, ite_false]
    rw [← sum_mul_sum, fairSelectedRemainingMass_sum (auxiliaryPrimes_prime B) hA,
      fairSelectedRemainingMass_sum (auxiliaryPrimes_prime B) hD]
    exact le_add_of_nonneg_right (fairRemainingPairFailure_nonneg B L τ C hA hD)

open Classical in
theorem fairFourSubsetFailure_union (B L T : ℕ) (τ C : ℝ) :
    fairFourSubsetFailure B L T τ C ≤
      (∑ ac ∈ amplificationCoefficientPairs B T, coefficientPairFailureMass B L τ C ac.1 ac.2) +
      ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
        if (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ amplificationCoefficientPairs B T then
          fairRemainingPairFailure B L τ C A D else 0 := by
  rw [coefficientPairFailureMass_selected_sum]
  simp only [← sum_add_distrib]
  unfold fairFourSubsetFailure
  apply sum_le_sum
  intro A hA
  apply sum_le_sum
  intro D hD
  by_cases hmem : (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ amplificationCoefficientPairs B T
  · simp only [hmem, ite_true]
    exact fairFourSubsetFailureAt_union B L τ C (mem_powerset.mp hA) (mem_powerset.mp hD)
  · simp only [hmem, ite_false, add_zero, le_refl]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationRegularity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology


theorem amplification_regularity_loss
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T : ℕ), 0 ≤ C → 0 < T →
          (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B) →
          (B : ℝ) * fairFourSubsetFailure B L T τ C ≤
            K * (ε B + Real.exp (-(1 / 10 : ℝ) * C)) := by
  classical
  obtain ⟨Kc, hKc, hcoef⟩ := coefficient_cutoff_removal hFord hM
  obtain ⟨Kr, hKr, hremaining⟩ := fair_remaining_pair_regularity_loss hM
    (by norm_num : (0 : ℝ) < 16 / 5)
  obtain ⟨M, hM0, hmass⟩ := coefficient_size_ratio_event_bound hFord hM
  let K := Kc + M * Kr
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro L τ hL hτ
  obtain ⟨εc, hεc0, hεc, hclarge⟩ := hcoef L τ hL hτ
  obtain ⟨εr, hεr0, hεr, hrlarge⟩ := hremaining L τ hL hτ
  let ε := fun B => εc B + εr B
  refine ⟨ε, fun B => add_nonneg (hεc0 B) (hεr0 B), ?_, ?_⟩
  · simpa only [ε, add_zero] using hεc.add hεr
  filter_upwards [hclarge, hrlarge, hmass, amplificationCoefficientPairs_size,
    eventually_gt_atTop 0] with B hc hr hm hsize hB
  intro C T hC hT hTsize
  let F := εr B + Real.exp (-(1 / 10 : ℝ) * C)
  have hF : 0 ≤ F := add_nonneg (hεr0 B) (Real.exp_pos _).le
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hrem : (∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
      if (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ amplificationCoefficientPairs B T then
        fairRemainingPairFailure B L τ C A D else 0) ≤
      (∑ ac ∈ amplificationCoefficientPairs B T,
        primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2) * Kr * F := by
    rw [primeProductPair_sum_event]
    simp only [sum_mul]
    apply sum_le_sum
    intro A hA
    apply sum_le_sum
    intro D hD
    by_cases hp : (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ amplificationCoefficientPairs B T
    · simp only [hp, ite_true]
      obtain ⟨ha, hd⟩ := hsize T _ _ hT hTsize hp
      exact hr A D C hC (mem_powerset.mp hA) (mem_powerset.mp hD) ha hd
    · simp only [hp, ite_false, zero_mul, le_refl]
  have hrem' : (B : ℝ) * (∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
      if (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ amplificationCoefficientPairs B T then
        fairRemainingPairFailure B L τ C A D else 0) ≤ M * Kr * F := by
    calc
      _ ≤ (B : ℝ) * ((∑ ac ∈ amplificationCoefficientPairs B T,
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
            primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2) * Kr * F) :=
        mul_le_mul_of_nonneg_left hrem hB0
      _ = ((B : ℝ) * (∑ ac ∈ amplificationCoefficientPairs B T,
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
            primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2)) * Kr * F := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hm T hT hTsize) hKr.le) hF
  have hc' := hc C T hC hT hTsize
  have hu := mul_le_mul_of_nonneg_left (fairFourSubsetFailure_union B L T τ C) hB0
  have hx := mul_nonneg hKc.le (hεr0 B)
  have hy := mul_nonneg (mul_nonneg hM0.le hKr.le) (hεc0 B)
  dsimp only [K, ε, F] at *
  nlinarith only [hu, hc', hrem', hx, hy]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RegularAmplificationMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

open Classical in
noncomputable def fairRegularAmplificationAt (B L : ℕ) (τ C : ℝ) (A D : Finset ℕ) : ℝ :=
  ∑ R ∈ (auxiliaryPrimes B).powerset, ∑ Q ∈ (auxiliaryPrimes B).powerset,
    if (RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D) ∧
        (RegularPrimeSet B L τ C R ∧ RegularPrimeSet B L τ C Q) then
      fairSelectedRemainingMass (auxiliaryPrimes B) A R *
        fairSelectedRemainingMass (auxiliaryPrimes B) D Q else 0

open Classical in
noncomputable def fairRegularAmplificationMass (B L T : ℕ) (τ C : ℝ) : ℝ :=
  ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
    if (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ amplificationCoefficientPairs B T then
      fairRegularAmplificationAt B L τ C A D else 0

theorem fairRegularAmplificationAt_complement (B L : ℕ) (τ C : ℝ) {A D : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B) :
    fairRegularAmplificationAt B L τ C A D + fairFourSubsetFailureAt B L τ C A D =
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) A *
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) D := by
  unfold fairRegularAmplificationAt fairFourSubsetFailureAt
  rw [← sum_add_distrib]
  calc
    _ = ∑ R ∈ (auxiliaryPrimes B).powerset, ∑ Q ∈ (auxiliaryPrimes B).powerset,
        fairSelectedRemainingMass (auxiliaryPrimes B) A R *
          fairSelectedRemainingMass (auxiliaryPrimes B) D Q := by
      apply sum_congr rfl
      intro R _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro Q _
      split_ifs <;> simp only [zero_add, add_zero]
    _ = _ := by
      rw [← sum_mul_sum, fairSelectedRemainingMass_sum (auxiliaryPrimes_prime B) hA,
        fairSelectedRemainingMass_sum (auxiliaryPrimes_prime B) hD]

theorem fairRegularAmplificationMass_complement (B L T : ℕ) (τ C : ℝ) :
    fairRegularAmplificationMass B L T τ C + fairFourSubsetFailure B L T τ C =
      ∑ ac ∈ amplificationCoefficientPairs B T,
        primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2 := by
  rw [primeProductPair_sum_event]
  unfold fairRegularAmplificationMass fairFourSubsetFailure
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro A hA
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro D hD
  split_ifs
  · exact fairRegularAmplificationAt_complement B L τ C (mem_powerset.mp hA) (mem_powerset.mp hD)
  · exact add_zero 0


theorem regular_amplification_first_moment_lower
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T : ℕ), C₀ ≤ C →
        0 < T → (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B) →
        d ≤ (B : ℝ) * fairRegularAmplificationMass B L T τ C := by
  obtain ⟨d, hd, hpositive⟩ := amplification_first_moment_lower hSD hM hMP
  obtain ⟨K, hK, hloss⟩ := amplification_regularity_loss hFord hM
  refine ⟨d / 2, by positivity, ?_⟩
  intro L τ hL hτ
  obtain ⟨ε, _, hε, hlarge⟩ := hloss L τ hL hτ
  let C₀ := max 0 (10 * Real.log (4 * K / d))
  have hC₀ : 0 ≤ C₀ := le_max_left _ _
  have htail : ∀ C : ℝ, C₀ ≤ C → K * Real.exp (-(1 / 10 : ℝ) * C) ≤ d / 4 := by
    intro C hC
    have hlog : 10 * Real.log (4 * K / d) ≤ C := (le_max_right _ _).trans hC
    have harg : -(1 / 10 : ℝ) * C ≤ -Real.log (4 * K / d) := by linarith only [hlog]
    calc
      _ ≤ K * Real.exp (-Real.log (4 * K / d)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hK.le
      _ = d / 4 := by
        rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 4 * K / d)]
        field_simp
  refine ⟨C₀, hC₀, ?_⟩
  have hsmall := hε.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < d / (4 * K)))
  filter_upwards [hpositive, hlarge, hsmall] with B hp hl he
  intro C T hC hT hTsize
  have hpos := hp T hT hTsize
  have hlos := hl C T (hC₀.trans hC) hT hTsize
  have htails := htail C hC
  have heps : K * ε B ≤ d / 4 := by
    have hh := mul_le_mul_of_nonneg_left he hK.le
    have heq : K * (d / (4 * K)) = d / 4 := by field_simp
    rwa [heq] at hh
  have hc := congrArg (fun x : ℝ => (B : ℝ) * x) (fairRegularAmplificationMass_complement B L T τ C)
  rw [mul_add] at hc
  nlinarith only [hpos, hlos, htails, heps, hc]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ConditionalAdditionProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def conditionalAdditionParameter (A : Finset ℕ) (p : ℕ) : ℝ :=
  remainingPrimeParameter A p / 2

theorem conditionalAdditionParameter_bounds (A : Finset ℕ) {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ conditionalAdditionParameter A p ∧ conditionalAdditionParameter A p ≤ 1 := by
  obtain ⟨h0, h1⟩ := remainingPrimeParameter_mem_Icc A hp
  unfold conditionalAdditionParameter
  constructor <;> linarith only [h0, h1]

theorem conditionalAdditionParameter_error (A : Finset ℕ) {p : ℕ} (hp : 2 ≤ p) :
    |conditionalAdditionParameter A p - (1 / 4 : ℝ) / p| ≤
      1 / (p : ℝ)^2 + if p ∈ A then 1 / (p : ℝ) else 0 := by
  classical
  have hpR : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hp)
  by_cases ha : p ∈ A
  · simp only [conditionalAdditionParameter, remainingPrimeParameter, ha, ite_true, zero_div,
      zero_sub, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) / p)]
    have hd : (1 / 4 : ℝ) / p ≤ 1 / (p : ℝ) := div_le_div_of_nonneg_right (by norm_num) hpR.le
    linarith [show (0 : ℝ) ≤ 1 / (p : ℝ)^2 by positivity]
  · have heq : conditionalAdditionParameter A p - (1 / 4 : ℝ) / p =
        (1 / (2 * (p : ℝ) - 1) - (1 / 2 : ℝ) / p) / 2 := by
      simp only [conditionalAdditionParameter, remainingPrimeParameter, ha, ite_false]
      ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have he := unselected_parameter_error hp
    simp only [ha, ite_false, add_zero]
    linarith [show (0 : ℝ) ≤ 1 / (p : ℝ)^2 by positivity]

theorem selected_reciprocal_bound {B : ℕ} {A : Finset ℕ} {κ : ℝ}
    (hB : 1 < B) (hA : A ⊆ auxiliaryPrimes B)
    (hsize : (∏ p ∈ A, p : ℕ) ≤ Real.exp (κ * B)) :
    (∑ p ∈ A, 1 / (p : ℝ)) ≤ (κ / Real.log 2) * (B : ℝ) / auxiliaryCutoff B := by
  have hP0 : (0 : ℝ) < auxiliaryCutoff B := by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have hprime : ∀ p ∈ A, p.Prime := fun p hp => auxiliaryPrimes_prime B p (hA hp)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (A.card : ℝ) ≤ κ * B / Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    refine (selectedPrime_card_log_bound A hprime).trans ?_
    have hn0 : (0 : ℝ) < (∏ p ∈ A, p : ℕ) := by
      exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hsize
  calc
    _ ≤ ∑ _p ∈ A, 1 / (auxiliaryCutoff B : ℝ) := sum_le_sum (fun p hp =>
      one_div_le_one_div_of_le hP0 (mem_filter.mp (hA hp)).2.le)
    _ = (A.card : ℝ) / auxiliaryCutoff B := by simp [div_eq_mul_inv]
    _ ≤ (κ * B / Real.log 2) / auxiliaryCutoff B := div_le_div_of_nonneg_right hcard hP0.le
    _ = _ := by ring

theorem conditionalAdditionParameter_total_error {B : ℕ} {A P : Finset ℕ} {κ : ℝ}
    (hB : 1 < B) (hA : A ⊆ auxiliaryPrimes B) (hP : P ⊆ auxiliaryPrimes B)
    (hsize : (∏ p ∈ A, p : ℕ) ≤ Real.exp (κ * B)) :
    (∑ p ∈ P, |conditionalAdditionParameter A p - (1 / 4 : ℝ) / p|) ≤
      (1 + (κ / Real.log 2) * B) / auxiliaryCutoff B := by
  classical
  have hP0 : auxiliaryCutoff B ≠ 0 := pow_ne_zero _ (Nat.ne_of_gt (Nat.zero_lt_of_lt hB))
  have hsq := sum_reciprocal_square_tail P hP0 (fun p hp => by
    exact_mod_cast (mem_filter.mp (hP hp)).2)
  have hsum := sum_le_sum (fun p hp => conditionalAdditionParameter_error A
    (auxiliaryPrimes_prime B p (hP hp)).two_le)
  have hsub : P.filter (fun p => p ∈ A) ⊆ A := fun p hp => (mem_filter.mp hp).2
  have hsel : (∑ p ∈ P, if p ∈ A then 1 / (p : ℝ) else 0) ≤
      (κ / Real.log 2) * B / auxiliaryCutoff B := by
    rw [← sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans
      (selected_reciprocal_bound hB hA hsize)
  rw [sum_add_distrib] at hsum
  calc
    _ ≤ (∑ p ∈ P, 1 / (p : ℝ)^2) + (∑ p ∈ P, if p ∈ A then 1 / (p : ℝ) else 0) := hsum
    _ ≤ 1 / (auxiliaryCutoff B : ℝ) + (κ / Real.log 2) * B / auxiliaryCutoff B :=
      (add_le_add) hsq hsel
    _ = _ := by ring

open Classical in
theorem bernoulliSubsetMass_event_perturb {α : Type*} [DecidableEq α]
    (P : Finset α) (q r : α → ℝ) (E : Finset α → Prop)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1) (hr : ∀ p ∈ P, 0 ≤ r p ∧ r p ≤ 1) :
    (∑ S ∈ P.powerset, if E S then bernoulliSubsetMass P q S else 0) ≤
      (∑ S ∈ P.powerset, if E S then bernoulliSubsetMass P r S else 0) +
        2 * ∑ p ∈ P, |q p - r p| := by
  classical
  have hh : (∑ S ∈ P.powerset, if E S then bernoulliSubsetMass P q S else 0) -
      (∑ S ∈ P.powerset, if E S then bernoulliSubsetMass P r S else 0) ≤
        ∑ S ∈ P.powerset, |bernoulliSubsetMass P q S - bernoulliSubsetMass P r S| := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro S _
    split_ifs
    · exact le_abs_self _
    · simpa only [sub_self] using abs_nonneg (bernoulliSubsetMass P q S - bernoulliSubsetMass P r S)
  have hl := bernoulliSubsetMass_l1_perturb P q r hq hr
  linarith only [hh, hl]

theorem additionPrimes_subset_auxiliary (B : ℕ) (Y : ℝ) :
    additionPrimes B Y ⊆ auxiliaryPrimes B := by
  intro p hp
  obtain ⟨hpp, hrough⟩ := mem_filter.mp hp
  apply mem_filter.mpr
  refine ⟨Nat.mem_primesLE.mpr ⟨?_, (Nat.mem_primesLE.mp hpp).2⟩, hrough⟩
  exact (Nat.mem_primesLE.mp hpp).1.trans
    (Nat.floor_mono (Real.exp_le_exp.mpr (min_le_right Y (4 * (B : ℝ)))))

theorem conditionalAddition_error_small (κ : ℝ) :
    ∀ᶠ B : ℕ in atTop, 0 < (B : ℝ) ∧
      2 * ((1 + (κ / Real.log 2) * B) / auxiliaryCutoff B) ≤ 1 / (8 * B) := by
  have h1 := ((polynomial_div_primeCutoff_tendsto_zero (k := 1) (by norm_num)).comp
    tendsto_natCast_atTop_atTop).const_mul 16
  have h2 := ((polynomial_div_primeCutoff_tendsto_zero (k := 2) (by norm_num)).comp
    tendsto_natCast_atTop_atTop).const_mul (16 * (κ / Real.log 2))
  have ht : Tendsto (fun B : ℕ =>
      (16 * (B : ℝ) * (1 + (κ / Real.log 2) * B)) / auxiliaryCutoff B)
      atTop (𝓝 0) := by
    convert h1.add h2 using 1
    · ext B
      simp only [auxiliaryCutoff, Nat.cast_pow, pow_one, Function.comp_def]
      ring
    · simp only [mul_zero, add_zero]
  filter_upwards [ht.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 1] with B hb hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (Nat.zero_lt_of_lt hB)
  refine ⟨hB0, ?_⟩
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * B)).mpr
  convert hb using 1
  ring

open Classical in
noncomputable def conditionalAdditionLogIntervalMass (B : ℕ) (A : Finset ℕ) (Y v H : ℝ) : ℝ :=
  ∑ S ∈ (additionPrimes B Y).powerset,
    if v ≤ Real.log (∏ p ∈ S, p : ℕ) ∧ Real.log (∏ p ∈ S, p : ℕ) ≤ v + H ∧
        Y / 2 ≤ Real.log (∏ p ∈ S, p : ℕ) then
      bernoulliSubsetMass (additionPrimes B Y) (conditionalAdditionParameter A) S else 0


theorem conditional_addition_small_ball
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {H κ : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (A : Finset ℕ) (Y v : ℝ),
      A ⊆ auxiliaryPrimes B → (∏ p ∈ A, p : ℕ) ≤ Real.exp (κ * B) →
      Real.log (auxiliaryCutoff B) ≤ Y → Y ≤ 8 * B →
      conditionalAdditionLogIntervalMass B A Y v H ≤ K / Y := by
  obtain ⟨K, hK, hbound⟩ := manuscript_addition_small_ball hFord hM hH
  have hlog : Tendsto (fun B : ℕ => Real.log (auxiliaryCutoff B)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp auxiliaryCutoff_tendsto)
  refine ⟨K + 1, by linarith only [hK], ?_⟩
  filter_upwards [hbound, conditionalAddition_error_small κ, hlog.eventually_ge_atTop 1,
    eventually_gt_atTop 1] with B hb he hlogB hB
  intro A Y v hA hsize hY hYB
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one (hlogB.trans hY)
  have hP := additionPrimes_subset_auxiliary B Y
  have hq : ∀ p ∈ additionPrimes B Y, 0 ≤ conditionalAdditionParameter A p ∧
      conditionalAdditionParameter A p ≤ 1 :=
    fun p hp => conditionalAdditionParameter_bounds A (additionPrimes_prime B Y p hp).two_le
  have hr : ∀ p ∈ additionPrimes B Y, 0 ≤ (1 / 4 : ℝ) / p ∧ (1 / 4 : ℝ) / p ≤ 1 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (additionPrimes_prime B Y p hp).two_le
    refine ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  have hh := bernoulliSubsetMass_event_perturb (additionPrimes B Y)
    (conditionalAdditionParameter A) (fun p => (1 / 4 : ℝ) / p)
    (fun S => v ≤ Real.log (∏ p ∈ S, p : ℕ) ∧ Real.log (∏ p ∈ S, p : ℕ) ≤ v + H ∧
      Y / 2 ≤ Real.log (∏ p ∈ S, p : ℕ)) hq hr
  have hh' : conditionalAdditionLogIntervalMass B A Y v H ≤ additionLogIntervalMass B Y v H +
      2 * ∑ p ∈ additionPrimes B Y, |conditionalAdditionParameter A p - (1 / 4 : ℝ) / p| := by
    simpa only [conditionalAdditionLogIntervalMass, additionLogIntervalMass, Nat.cast_prod] using hh
  have herr := conditionalAdditionParameter_total_error hB hA hP hsize
  have htail : 1 / (8 * (B : ℝ)) ≤ 1 / Y := one_div_le_one_div_of_le hY0 hYB
  have hmain := hb Y v hY hYB
  have herr2 := mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 2)
  have hc : K / Y + 1 / Y = (K + 1) / Y := by ring
  rw [← hc]
  linarith only [hh', herr2, he.2, htail, hmain]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/DyadicChangeScales.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset


theorem dyadic_cover_endpoint {L X : ℝ} (hL : 0 < L) (hLX : L ≤ X) :
    ∃ N : ℕ, 0 < N ∧ X ≤ (2 : ℝ)^N * L ∧ (2 : ℝ)^N * L ≤ 2 * X := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hL).mpr hLX) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, by omega, ?_, ?_⟩
  · exact ((div_lt_iff₀ hL).mp hn').le
  · rw [pow_succ]
    have hh := (le_div_iff₀ hL).mp hn
    linarith only [hh]


theorem dyadic_shell_cover {L x : ℝ} {N : ℕ} (_hL : 0 < L) (hx : L < x)
    (hcap : x ≤ (2 : ℝ)^N * L) :
    ∃ i ∈ Icc 1 N, ((2 : ℝ)^i * L) / 2 < x ∧ x ≤ (2 : ℝ)^i * L := by
  have hex : ∃ i : ℕ, x ≤ (2 : ℝ)^i * L := ⟨N, hcap⟩
  let i := Nat.find hex
  have hi : x ≤ (2 : ℝ)^i * L := Nat.find_spec hex
  have hiN : i ≤ N := Nat.find_min' hex hcap
  have hi0 : 0 < i := by
    by_contra h
    have hz : i = 0 := by omega
    rw [hz, pow_zero, one_mul] at hi
    linarith only [hx, hi]
  refine ⟨i, mem_Icc.mpr ⟨hi0, hiN⟩, ?_, hi⟩
  have hprev : ¬ x ≤ (2 : ℝ)^(i - 1) * L := Nat.find_min hex (by omega)
  have heq : ((2 : ℝ)^i * L) / 2 = (2 : ℝ)^(i - 1) * L := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi0)
    rw [hj]
    simp only [Nat.succ_sub_one, pow_succ]
    ring
  rw [heq]
  exact lt_of_not_ge hprev

theorem dyadic_shell_unique {L x : ℝ} {i j : ℕ} (hL : 0 < L)
    (hi : ((2 : ℝ)^i * L) / 2 < x ∧ x ≤ (2 : ℝ)^i * L)
    (hj : ((2 : ℝ)^j * L) / 2 < x ∧ x ≤ (2 : ℝ)^j * L) : i = j := by
  have hle {m n : ℕ} (hmn : m < n) : (2 : ℝ)^m * L ≤ ((2 : ℝ)^n * L) / 2 := by
    have hp : (2 : ℝ)^(m + 1) ≤ (2 : ℝ)^n := pow_le_pow_right₀ (by norm_num) hmn
    rw [pow_succ] at hp
    nlinarith only [mul_le_mul_of_nonneg_right hp hL.le]
  rcases lt_trichotomy i j with h | h | h
  · have hh := hle h
    linarith only [hh, hi.2, hj.1]
  · exact h
  · have hh := hle h
    linarith only [hh, hj.2, hi.1]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/InteriorAmplificationMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def amplificationInteriorPairs (B T : ℕ) : Finset (ℕ × ℕ) :=
  (amplificationInteriorC B).biUnion fun c => (amplificationInteriorA T c).image fun a => (a, c)

theorem amplificationInteriorPairs_subset {B T : ℕ} (hB : 0 < B) (hT : 0 < T) :
    amplificationInteriorPairs B T ⊆ amplificationCoefficientPairs B T := by
  intro ac hac
  obtain ⟨c, hc, hca⟩ := mem_biUnion.mp hac
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hca
  exact amplificationInteriorPair_mem hB hT hc ha

theorem amplificationInteriorPairs_sum (B T : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ ac ∈ amplificationInteriorPairs B T, f ac) =
      ∑ c ∈ amplificationInteriorC B, ∑ a ∈ amplificationInteriorA T c, f (a, c) := by
  unfold amplificationInteriorPairs
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro c _
    apply sum_image
    intro a _ b _ hab
    exact (Prod.mk.inj hab).1
  · intro c _ d _ hcd
    apply disjoint_left.mpr
    intro ac hac hdc
    obtain ⟨a, _, rfl⟩ := mem_image.mp hac
    obtain ⟨b, _, hb⟩ := mem_image.mp hdc
    exact hcd (congrArg Prod.snd hb).symm

theorem amplification_interior_c_mass
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ B : ℕ in atTop,
      d ≤ ∑ c ∈ amplificationInteriorC B, primeProductMass (auxiliaryPrimes B) (1 / 2) c := by
  obtain ⟨d, E, hd, _, hbound⟩ := half_primeProduct_interval_lower hSD hM hMP
  refine ⟨d / 8, by positivity, ?_⟩
  have hlim : Tendsto (fun B : ℕ => E * (B : ℝ)^(-(80 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 80)).comp
        tendsto_natCast_atTop_atTop).const_mul E)
  filter_upwards [hbound, hlim.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < d / 8))]
    with B hb hs
  have hh := hb (5 / 4) (3 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [mul_comm (B : ℝ) (5 / 4), mul_comm (B : ℝ) (3 / 2), amplificationInteriorC] at hh ⊢
  nlinarith only [hh, hs]


theorem interior_amplification_first_moment_lower
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ B : ℕ in atTop, ∀ T : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B) →
      d ≤ (B : ℝ) * (∑ ac ∈ amplificationInteriorPairs B T,
        primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2) := by
  obtain ⟨da, hda, ha⟩ := amplification_interior_row_mass_lower hSD hM hMP
  obtain ⟨dc, hdc, hc⟩ := amplification_interior_c_mass hSD hM hMP
  refine ⟨da * dc, mul_pos hda hdc, ?_⟩
  filter_upwards [ha, hc, eventually_gt_atTop 0] with B haB hcB hB
  intro T hT hTsize
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hrows : da / (B : ℝ) *
      (∑ c ∈ amplificationInteriorC B, primeProductMass (auxiliaryPrimes B) (1 / 2) c) ≤
      ∑ ac ∈ amplificationInteriorPairs B T,
        primeProductMass (auxiliaryPrimes B) (1 / 2) ac.1 *
          primeProductMass (auxiliaryPrimes B) (1 / 2) ac.2 := by
    rw [mul_sum, amplificationInteriorPairs_sum]
    apply sum_le_sum
    intro c hc
    dsimp only
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (haB T c hT hTsize hc) (auxiliaryHalfMass_nonneg B c)
  calc
    da * dc = (B : ℝ) * (da / B * dc) := by field_simp
    _ ≤ (B : ℝ) * (da / B * (∑ c ∈ amplificationInteriorC B,
        primeProductMass (auxiliaryPrimes B) (1 / 2) c)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hrows hB0.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/InteriorRegularity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
noncomputable def fairRegularInteriorMass (B L T : ℕ) (τ C : ℝ) : ℝ :=
  ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
    if (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ amplificationInteriorPairs B T then
      fairRegularAmplificationAt B L τ C A D else 0

open Classical in
theorem fairFourSubsetFailureAt_nonneg (B L : ℕ) (τ C : ℝ) {A D : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B) :
    0 ≤ fairFourSubsetFailureAt B L τ C A D := by
  unfold fairFourSubsetFailureAt
  apply sum_nonneg
  intro R hR
  apply sum_nonneg
  intro Q hQ
  split_ifs
  · exact le_rfl
  · exact mul_nonneg
      (fairSelectedRemainingMass_nonneg (auxiliaryPrimes_prime B) hA (mem_powerset.mp hR))
      (fairSelectedRemainingMass_nonneg (auxiliaryPrimes_prime B) hD (mem_powerset.mp hQ))

open Classical in
theorem interior_mass_regular_loss {B L T : ℕ} (τ C : ℝ) (hB : 0 < B) (hT : 0 < T) :
    (∑ ac ∈ amplificationInteriorPairs B T,
      primeProductMass (auxiliaryPrimes B) (1/2) ac.1 *
        primeProductMass (auxiliaryPrimes B) (1/2) ac.2) ≤
      fairRegularInteriorMass B L T τ C + fairFourSubsetFailure B L T τ C := by
  rw [primeProductPair_sum_event]
  unfold fairRegularInteriorMass fairFourSubsetFailure
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro A hA
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro D hD
  have hfail := fairFourSubsetFailureAt_nonneg B L τ C (mem_powerset.mp hA) (mem_powerset.mp hD)
  by_cases hp : (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ amplificationInteriorPairs B T
  · have hp' := amplificationInteriorPairs_subset hB hT hp
    simp only [hp, hp', ite_true]
    exact (fairRegularAmplificationAt_complement B L τ C (mem_powerset.mp hA) (mem_powerset.mp hD)).symm.le
  · simp only [hp, ite_false, zero_add]
    split_ifs
    · exact hfail
    · exact le_rfl

theorem interior_regular_first_lower
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T : ℕ), C₀ ≤ C →
        0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
        d ≤ (B : ℝ)*fairRegularInteriorMass B L T τ C := by
  obtain ⟨d,hd,hpositive⟩ := interior_amplification_first_moment_lower hSD hM hMP
  obtain ⟨K,hK,hloss⟩ := amplification_regularity_loss hFord hM
  refine ⟨d/2, by positivity, ?_⟩
  intro L τ hL hτ
  obtain ⟨ε,_,hε,hlarge⟩ := hloss L τ hL hτ
  let C₀ := max 0 (10*Real.log (4*K/d))
  have hC₀ : 0 ≤ C₀ := le_max_left _ _
  have htail : ∀ C : ℝ, C₀ ≤ C → K*Real.exp (-(1/10 : ℝ)*C) ≤ d/4 := by
    intro C hC
    have hlog : 10*Real.log (4*K/d) ≤ C := (le_max_right _ _).trans hC
    have harg : -(1/10 : ℝ)*C ≤ -Real.log (4*K/d) := by linarith only [hlog]
    calc
      _ ≤ K*Real.exp (-Real.log (4*K/d)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hK.le
      _ = d/4 := by
        rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 4*K/d)]
        field_simp
  refine ⟨C₀,hC₀,?_⟩
  have hsmall := hε.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < d/(4*K)))
  filter_upwards [hpositive,hlarge,hsmall,eventually_gt_atTop 0] with B hp hl he hB
  intro C T hC hT hTsize
  have hpos := hp T hT hTsize
  have hlos := hl C T (hC₀.trans hC) hT hTsize
  have htails := htail C hC
  have heps : K*ε B ≤ d/4 := by
    have hh := mul_le_mul_of_nonneg_left he hK.le
    have heq : K*(d/(4*K)) = d/4 := by field_simp
    rwa [heq] at hh
  have hc := mul_le_mul_of_nonneg_left (interior_mass_regular_loss (L := L) τ C hB hT) (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
  rw [mul_add] at hc
  nlinarith only [hpos,hlos,htails,heps,hc]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/TiltedPrefixMeans.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem prefix_reciprocal_mean_tendsto
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {g : ℝ}
    (hg : 0 < g) (hg1 : g ≤ 1) :
    Tendsto (fun B : ℕ => (∑ p ∈ primePrefix B g (auxiliaryPrimes B), 1/(p : ℝ))/
      auxiliaryLogLength B) atTop (𝓝 g) := by
  have h := tilt_prefix_mass_tendsto hM (by norm_num : (0 : ℝ) < 4) (by norm_num) hg hg1
  apply h.congr'
  filter_upwards [auxiliaryCutoff_tendsto.eventually_ge_atTop 6] with B hB
  rw [full_cutoff_prime_mass B _ hB]
  congr 2
  apply inter_eq_right.mpr
  unfold primePrefix
  split_ifs
  · exact filter_subset _ _
  · exact subset_rfl

theorem remaining_parameter_restricted_sum (P E Q : Finset ℕ) :
    (∑ p ∈ P ∩ Q, remainingPrimeParameter E p) =
      ∑ p ∈ (P \ E) ∩ Q, 1/(2*(p : ℝ)-1) := by
  calc
    _ = ∑ p ∈ (P \ E) ∩ Q, remainingPrimeParameter E p := by
      symm
      apply sum_subset
      · exact inter_subset_inter sdiff_subset subset_rfl
      · intro p hp hn
        have hpE : p ∈ E := by
          by_contra he
          exact hn (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hp).1,he⟩,(mem_inter.mp hp).2⟩)
        simp [remainingPrimeParameter,hpE]
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      simp [remainingPrimeParameter,(mem_sdiff.mp (mem_inter.mp hp).1).2]


theorem tilted_prefix_mean_uniform
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {κ g : ℝ}
    (hκ : 0 < κ) (hg : 0 < g) (hg1 : g ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ E : Finset ℕ, E ⊆ auxiliaryPrimes B →
      (∏ p ∈ E, p : ℕ) ≤ Real.exp (κ*B) →
      |(∑ p ∈ (auxiliaryPrimes B \ E) ∩ primePrefix B g (auxiliaryPrimes B),
          1/(2*(p : ℝ)-1))/auxiliaryLogLength B-g/2| ≤ ε := by
  let m := fun B : ℕ => ∑ p ∈ primePrefix B g (auxiliaryPrimes B), 1/(p : ℝ)
  have hm : Tendsto (fun B : ℕ => m B/auxiliaryLogLength B) atTop (𝓝 g) :=
    prefix_reciprocal_mean_tendsto hM hg hg1
  have herr : Tendsto (fun B : ℕ => 2/auxiliaryLogLength B+
      (1/2 : ℝ)*|m B/auxiliaryLogLength B-g|) atTop (𝓝 0) := by
    have h₂ : Tendsto (fun B : ℕ => (2 : ℝ)/auxiliaryLogLength B) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop auxiliaryLogLength_tendsto
    simpa using h₂.add (((hm.sub_const g).abs).const_mul (1/2 : ℝ))
  filter_upwards [auxiliary_selected_reciprocal_sum_small hκ,
    auxiliaryLogLength_tendsto.eventually_gt_atTop 0,
    herr.eventually (Iio_mem_nhds hε)] with B hsmall hℓ heps
  intro E hE hprod
  have he := remaining_parameter_total_error (fun p hp => auxiliaryPrimes_prime B p hp) hE
  have he' := restricted_indicator_mean_error (D := 2) (auxiliaryPrimes B)
    (primePrefix B g (auxiliaryPrimes B)) (remainingPrimeParameter E)
    (he.trans (by linarith [hsmall E hE hprod]))
  rw [remaining_parameter_restricted_sum] at he'
  have hQ : auxiliaryPrimes B ∩ primePrefix B g (auxiliaryPrimes B) =
      primePrefix B g (auxiliaryPrimes B) := by
    apply inter_eq_right.mpr
    unfold primePrefix
    split_ifs
    · exact filter_subset _ _
    · exact subset_rfl
  rw [hQ] at he'
  let x := ∑ p ∈ (auxiliaryPrimes B \ E) ∩ primePrefix B g (auxiliaryPrimes B),
    1/(2*(p : ℝ)-1)
  have hdiv : |x/auxiliaryLogLength B-(1/2 : ℝ)*(m B/auxiliaryLogLength B)| ≤
      2/auxiliaryLogLength B := by
    rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hℓ]
    exact div_le_div_of_nonneg_right he' hℓ.le
  have htri := abs_sub_le (x/auxiliaryLogLength B) ((1/2 : ℝ)*(m B/auxiliaryLogLength B)) (g/2)
  have hmid : |(1/2 : ℝ)*(m B/auxiliaryLogLength B)-g/2| =
      (1/2 : ℝ)*|m B/auxiliaryLogLength B-g| := by
    rw [show (1/2 : ℝ)*(m B/auxiliaryLogLength B)-g/2 =
      (1/2 : ℝ)*(m B/auxiliaryLogLength B-g) by ring,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  rw [hmid] at htri
  dsimp only [x] at htri hdiv
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/UnoccupiedRootLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem root_site_uniform_restricted_mean {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} (root : ι → ZMod p) (hinj : Set.InjOn root I)
    (U : Finset (ZMod p)) (hU : 0 < U.card) (hroot : ∀ i ∈ I, root i ∈ U)
    (F : Finset ι → ℝ) :
    (∑ r ∈ U, F (rootHitSet I root r))/(U.card : ℝ) =
      ∑ S ∈ I.powerset, categoricalSubsetMass I (fun _ => 1/(U.card : ℝ)) S * F S := by
  classical
  simp_rw [rootHitSet_test_identity I root hinj F]
  rw [sum_add_distrib, sum_comm, categorical_mass_test]
  have he (i : ι) (hi : i ∈ I) : (∑ r ∈ U, if root i = r then F {i}-F ∅ else 0) =
      F {i}-F ∅ := by simp [eq_comm,hroot i hi]
  rw [sum_congr rfl he]
  simp only [sum_const, nsmul_eq_mul, sum_sub_distrib, ← mul_sum]
  have hc : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  field_simp
  ring

theorem root_site_uniform_outside_mean {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} [NeZero p] (root : ι → ZMod p)
    (hinj : Set.InjOn root I) (forbidden : Finset (ZMod p)) (hsize : forbidden.card < p)
    (havoid : ∀ i ∈ I, root i ∉ forbidden) (F : Finset ι → ℝ) :
    (∑ r ∈ univ \ forbidden, F (rootHitSet I root r))/((p-forbidden.card : ℕ) : ℝ) =
      ∑ S ∈ I.powerset,
        categoricalSubsetMass I (fun _ => 1/((p-forbidden.card : ℕ) : ℝ)) S * F S := by
  classical
  have hc : (univ \ forbidden).card = p-forbidden.card := by
    rw [card_sdiff_of_subset (subset_univ forbidden),card_univ,ZMod.card]
  have hpos : 0 < (univ \ forbidden).card := by rw [hc]; omega
  have h := root_site_uniform_restricted_mean I root hinj (univ \ forbidden) hpos
    (fun i hi => mem_sdiff.mpr ⟨mem_univ _,havoid i hi⟩) F
  simpa only [hc] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ConditionedRootComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem categorical_shift_l1 {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (q r : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) :
    (∑ S ∈ I.powerset, |categoricalSubsetMass I (fun _ => q) S -
      bernoulliSubsetMass I (fun _ => r) S|) ≤
        2*((I.card : ℝ)*q)^2+2*(I.card : ℝ)*|q-r| := by
  have h1 := categorical_bernoulli_l1_le I (fun _ => q) (fun _ _ => hq)
  have h2 := bernoulliSubsetMass_l1_perturb I (fun _ => q) (fun _ => r)
    (fun _ _ => hq) (fun _ _ => hr)
  have htri : (∑ S ∈ I.powerset, |categoricalSubsetMass I (fun _ => q) S -
      bernoulliSubsetMass I (fun _ => r) S|) ≤
      (∑ S ∈ I.powerset, |categoricalSubsetMass I (fun _ => q) S -
        bernoulliSubsetMass I (fun _ => q) S|)+
      ∑ S ∈ I.powerset, |bernoulliSubsetMass I (fun _ => q) S -
        bernoulliSubsetMass I (fun _ => r) S| := by
    rw [← sum_add_distrib]
    exact sum_le_sum (fun _ _ => abs_sub_le _ _ _)
  simp only [sum_const,nsmul_eq_mul] at h1 h2
  linarith only [htri,h1,h2]

theorem unoccupied_reciprocal_estimates (p M : ℕ) (hp : M < p) (hhalf : 2*M ≤ p) :
    1/((p-M : ℕ) : ℝ) ≤ 2/(p : ℝ) ∧
      |1/((p-M : ℕ) : ℝ)-1/(p : ℝ)| ≤ 2*(M : ℝ)/(p : ℝ)^2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_le M).trans_lt hp
  have hd0 : (0 : ℝ) < (p-M : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hp
  have hd : ((p-M : ℕ) : ℝ) = (p : ℝ)-M := Nat.cast_sub hp.le
  have hmreal : 2*(M : ℝ) ≤ (p : ℝ) := by exact_mod_cast hhalf
  have hden : (p : ℝ)/2 ≤ ((p-M : ℕ) : ℝ) := by rw [hd]; linarith only [hmreal]
  have hq : 1/((p-M : ℕ) : ℝ) ≤ 2/(p : ℝ) := by
    calc
      _ ≤ 1/((p : ℝ)/2) := one_div_le_one_div_of_le (by positivity) hden
      _ = _ := by ring
  refine ⟨hq,?_⟩
  have hdiff : 0 ≤ 1/((p-M : ℕ) : ℝ)-1/(p : ℝ) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le hd0
    rw [hd]
    exact sub_le_self _ (Nat.cast_nonneg M)
  have he : 1/((p-M : ℕ) : ℝ)-1/(p : ℝ) =
      (1/((p-M : ℕ) : ℝ))*((M : ℝ)/p) := by
    field_simp
    rw [hd]
    ring
  rw [abs_of_nonneg hdiff,he]
  calc
    _ ≤ (2/(p : ℝ))*((M : ℝ)/p) := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = _ := by ring

theorem unoccupied_categorical_l1 {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (p M : ℕ) (hp : M < p) (hhalf : 2*M ≤ p) :
    (∑ S ∈ I.powerset,
      |categoricalSubsetMass I (fun _ => 1/((p-M : ℕ) : ℝ)) S -
        bernoulliSubsetMass I (fun _ => 1/(p : ℝ)) S|) ≤
          8*((I.card : ℝ)+(M : ℝ))^2/(p : ℝ)^2 := by
  have hpd : 0 < p-M := Nat.sub_pos_of_lt hp
  have hp0 : 0 < p := (Nat.zero_le M).trans_lt hp
  have hq : 0 ≤ 1/((p-M : ℕ) : ℝ) ∧ 1/((p-M : ℕ) : ℝ) ≤ 1 := by
    refine ⟨by positivity,?_⟩
    apply (div_le_one (by exact_mod_cast hpd : (0 : ℝ) < (p-M : ℕ))).mpr
    exact_mod_cast hpd
  have hr : 0 ≤ 1/(p : ℝ) ∧ 1/(p : ℝ) ≤ 1 := by
    refine ⟨by positivity,?_⟩
    apply (div_le_one (by exact_mod_cast hp0 : (0 : ℝ) < p)).mpr
    exact_mod_cast hp0
  obtain ⟨h1,h2⟩ := unoccupied_reciprocal_estimates p M hp hhalf
  apply (categorical_shift_l1 I _ _ hq hr).trans
  have hcard : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  calc
    _ ≤ 2*((I.card : ℝ)*(2/(p : ℝ)))^2+
        2*(I.card : ℝ)*(2*(M : ℝ)/(p : ℝ)^2) := by gcongr
    _ ≤ 8*((I.card : ℝ)+(M : ℝ))^2/(p : ℝ)^2 := by
      have hnon : 0 ≤ (12*(I.card : ℝ)*(M : ℝ)+8*(M : ℝ)^2)/(p : ℝ)^2 := by positivity
      have he : 8*((I.card : ℝ)+(M : ℝ))^2/(p : ℝ)^2 =
          2*((I.card : ℝ)*(2/(p : ℝ)))^2+2*(I.card : ℝ)*(2*(M : ℝ)/(p : ℝ)^2)+
            (12*(I.card : ℝ)*(M : ℝ)+8*(M : ℝ)^2)/(p : ℝ)^2 := by ring
      rw [he]
      linarith only [hnon]

theorem unoccupied_roots_test_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} [NeZero p] (root : ι → ZMod p)
    (hinj : Set.InjOn root I) (forbidden : Finset (ZMod p))
    (hsize : forbidden.card < p) (hhalf : 2*forbidden.card ≤ p)
    (havoid : ∀ i ∈ I, root i ∉ forbidden)
    (F : Finset ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ S ∈ I.powerset, |F S| ≤ L) :
    |(∑ r ∈ univ \ forbidden, F (rootHitSet I root r))/((p-forbidden.card : ℕ) : ℝ) -
      ∑ S ∈ I.powerset, bernoulliSubsetMass I (fun _ => 1/(p : ℝ)) S * F S| ≤
        8*L*((I.card : ℝ)+(forbidden.card : ℝ))^2/(p : ℝ)^2 := by
  rw [root_site_uniform_outside_mean I root hinj forbidden hsize havoid F,
    ← sum_sub_distrib]
  simp_rw [← sub_mul]
  calc
    _ ≤ ∑ S ∈ I.powerset,
        |categoricalSubsetMass I (fun _ => 1/((p-forbidden.card : ℕ) : ℝ)) S -
          bernoulliSubsetMass I (fun _ => 1/(p : ℝ)) S| * L := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro S hS
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hF S hS) (abs_nonneg _)
    _ = L*(∑ S ∈ I.powerset,
        |categoricalSubsetMass I (fun _ => 1/((p-forbidden.card : ℕ) : ℝ)) S -
          bernoulliSubsetMass I (fun _ => 1/(p : ℝ)) S|) := by rw [← sum_mul]; ring
    _ ≤ L*(8*((I.card : ℝ)+(forbidden.card : ℝ))^2/(p : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (unoccupied_categorical_l1 I p forbidden.card hsize hhalf) hL
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RemainderFailureWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
theorem weighted_remainder_failure
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, ∀ τ : ℝ, 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ C : ℝ, 0 ≤ C → ∀ F : Finset ℕ → Finset ℕ → ℝ,
          (∀ A ∈ (auxiliaryPrimes B).powerset, ∀ D ∈ (auxiliaryPrimes B).powerset,
            0 ≤ F A D) →
          (∀ A ∈ (auxiliaryPrimes B).powerset, ∀ D ∈ (auxiliaryPrimes B).powerset,
            F A D ≠ 0 → (∏ p ∈ A,p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
              (∏ p ∈ D,p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B)) →
          (∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
            F A D*fairRemainingPairFailure B L τ C A D) ≤
          K*(ε B+Real.exp (-(1/10 : ℝ)*C))*
            (∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
              bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) A*
              bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) D*F A D) := by
  obtain ⟨K,hK,hloss⟩ := fair_remaining_pair_regularity_loss hM
    (by norm_num : (0 : ℝ) < 16/5)
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hloss⟩ := hloss L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hloss] with B hb
  intro C hC F hF hs
  simp_rw [mul_sum]
  apply sum_le_sum
  intro A hA
  apply sum_le_sum
  intro D hD
  by_cases hz : F A D = 0
  · simp only [hz,zero_mul,mul_zero]
    exact le_rfl
  · have hsize := hs A hA D hD hz
    have hh := mul_le_mul_of_nonneg_left
      (hb A D C hC (mem_powerset.mp hA) (mem_powerset.mp hD) hsize.1 hsize.2) (hF A hA D hD)
    convert hh using 1
    ring

end JointDickman

end OAI

end
