import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeKernelMeanBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AveragedRootFluctuation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.EgyptianFractions.FinitePowerSaving
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LowAlternativePairs
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphTripleSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogIntervalSquareError

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/OccupiedRootComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem bernoulli_l1_empty {α : Type*} [DecidableEq α] (I : Finset α)
    (p : ℕ) (hp : p.Prime) :
    (∑ S : I.powerset, |(if S.val = ∅ then 1 else 0)-
      bernoulliSubsetMass I (fun _ => 1/(p : ℝ)) S.val|) ≤ 2*(I.card : ℝ)/(p : ℝ) := by
  have hq (_i : α) (_hi : _i ∈ I) : 0 ≤ 1/(p : ℝ) ∧ 1/(p : ℝ) ≤ 1 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact ⟨by positivity,(div_le_one hp0).mpr (by exact_mod_cast hp.one_le)⟩
  have h := finiteHitMass_l1_point I
    (fun S : I.powerset => bernoulliSubsetMass I (fun _ => 1/(p : ℝ)) S.val)
    (fun S => bernoulliSubsetMass_nonneg (mem_powerset.mp S.property) hq)
    ((sum_coe_sort _ _).trans (bernoulliSubsetMass_sum _ _))
  have hh : (∑ i ∈ I, finiteProbability
      (fun S : I.powerset => bernoulliSubsetMass I (fun _ => 1/(p : ℝ)) S.val)
      (fun S => i ∈ S.val)) = (I.card : ℝ)/(p : ℝ) := by
    calc
      _ = ∑ _i ∈ I, 1/(p : ℝ) := sum_congr rfl (fun i hi => bernoulliSubsetMass_hit I _ hi)
      _ = _ := by simp [div_eq_mul_inv]
  rw [hh] at h
  simpa only [abs_sub_comm,mul_div_assoc] using h

open Classical in
noncomputable def siteConditionedRootPrimeMass {M : ℕ}
    (I : Finset (BlockCandidateIndex M)) (S : Fin M → Finset ℕ)
    (p : ℕ) [Fact p.Prime] (R : I.powerset) : ℝ :=
  if ∃ i, p ∈ S i then (if R.val = ∅ then 1 else 0) else outsideCandidatePrimeMass I p R

open Classical in
theorem siteConditionedRootPrimeMass_nonneg {M : ℕ}
    (I : Finset (BlockCandidateIndex M)) (S : Fin M → Finset ℕ)
    (p : ℕ) [Fact p.Prime] (R : I.powerset) : 0 ≤ siteConditionedRootPrimeMass I S p R := by
  unfold siteConditionedRootPrimeMass
  split_ifs <;> first | positivity | exact outsideCandidatePrimeMass_nonneg I p R

open Classical in
theorem siteConditionedRootPrimeMass_sum {M : ℕ}
    (I : Finset (BlockCandidateIndex M)) (S : Fin M → Finset ℕ)
    (p : ℕ) [Fact p.Prime] (hp : M < p) : (∑ R, siteConditionedRootPrimeMass I S p R) = 1 := by
  by_cases ho : ∃ i, p ∈ S i
  · simp only [siteConditionedRootPrimeMass,ho,ite_true]
    let empty : I.powerset := ⟨∅,by simp⟩
    have he (R : I.powerset) : R.val = ∅ ↔ R = empty :=
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    simp only [he]
    simp
  · simpa only [siteConditionedRootPrimeMass,ho,ite_false] using outsideCandidatePrimeMass_sum I p hp

open Classical in
theorem siteConditionedRootPrimeMass_l1 {B M p : ℕ} [Fact p.Prime]
    (I : Finset (BlockCandidateIndex M)) (S : Fin M → Finset ℕ)
    (hp : p ∈ auxiliaryPrimes B) (hsize : M < p) (hhalf : 2*M ≤ p) :
    (∑ R : I.powerset, |siteConditionedRootPrimeMass I S p R-
      bernoulliSubsetMass I (fun _ => 1/(p : ℝ)) R.val|) ≤
      8*((I.card : ℝ)+(M : ℝ))^2/(p : ℝ)^2+
      (if p ∈ candidateDefectPrimes B I then 6*(I.card : ℝ)/(p : ℝ) else 0)+
      (if ∃ i, p ∈ S i then 2*(I.card : ℝ)/(p : ℝ) else 0) := by
  by_cases ho : ∃ i, p ∈ S i
  · simp only [siteConditionedRootPrimeMass,ho,ite_true]
    apply (bernoulli_l1_empty I p Fact.out).trans
    have hn : 0 ≤ 8*((I.card : ℝ)+(M : ℝ))^2/(p : ℝ)^2+
        (if p ∈ candidateDefectPrimes B I then 6*(I.card : ℝ)/(p : ℝ) else 0) := by
      split_ifs <;> positivity
    exact le_add_of_nonneg_left hn
  · simpa only [siteConditionedRootPrimeMass,ho,ite_false,add_zero] using
      outsideCandidatePrimeMass_l1 I hp hsize hhalf

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SecondDerivativeTest.lean
Apache License 2.0.
-/

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FinitePowerSaving.lean
Apache License 2.0.
-/

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeCardinalityPartition.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def allLargeHighAlternativePairs (B L k j : ℕ) (τ C Δ : ℝ)
    (A U D V : Finset ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((regularSmallAlternatives B L k τ C A U).product
    (regularSmallAlternatives B L k τ C D V)).filter (fun XY =>
      Real.exp ((B : ℝ)^((k : ℝ)/L-Δ)) ≤ (∏ p ∈ XY.1 \ A, p : ℕ) ∧
      (∏ p ∈ XY.1, p : ℕ) ≤ 2*(∏ p ∈ XY.2, p : ℕ) ∧
      ((∏ p ∈ XY.1, p : ℕ) : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
      ((∏ p ∈ XY.2, p : ℕ) : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
      ∃ c : ℕ, 0 < c ∧ (∏ p ∈ XY.1, p) = (∏ p ∈ XY.2, p)+j*c ∧
        RegularPrimeSet B L τ C (coefficientPrimeSet B c))

theorem allLargeHighAlternativePairs_fiber (B L k j d f : ℕ) (τ C Δ : ℝ)
    (A U D V : Finset ℕ) :
    (allLargeHighAlternativePairs B L k j τ C Δ A U D V).filter
      (fun XY => ((XY.1 \ A).card,(XY.2 \ D).card) = (d,f)) =
        largeHighAlternativePairs B L k j d f τ C Δ A U D V := by
  ext XY
  simp only [allLargeHighAlternativePairs,largeHighAlternativePairs,mem_filter,Prod.mk.injEq]
  tauto

theorem regular_addition_card_le_logLength {B L k : ℕ} {τ C : ℝ} {A U X : Finset ℕ}
    (hk : k ∈ Icc 1 L) (hτ : τ ≤ 1/2) (hℓ : 0 ≤ auxiliaryLogLength B)
    (hU : RegularPrimeSet B L τ C U) (hX : X ∈ regularSmallAlternatives B L k τ C A U) :
    ((X \ A).card : ℝ) ≤ auxiliaryLogLength B := by
  have hkL := (mem_Icc.mp hk).2
  have hL : (0 : ℝ) < L := by exact_mod_cast (by have := (mem_Icc.mp hk).1; omega : 0 < L)
  have hg : (k : ℝ)/L ≤ 1 := (div_le_one hL).mpr (by exact_mod_cast hkL)
  have hsub := (mem_filter.mp hX).2.2.trans
    (primePrefix_mono B _ (alternative_additions_subset_remainder hX))
  have hc : ((X \ A).card : ℝ) ≤ (primePrefix B ((k : ℝ)/L) U).card := by
    exact_mod_cast card_le_card hsub
  have hbound := (hU.1 k hk).2
  have hh := mul_le_mul_of_nonneg_right (show ((k : ℝ)/L)/2+τ ≤ 1 by linarith) hℓ
  linarith

theorem allLargeHighAlternativePairs_card {B L k j : ℕ} {τ C Δ : ℝ}
    (A U D V : Finset ℕ) (hk : k ∈ Icc 1 L)
    (hτ : τ ≤ 1/2) (hℓ : 0 ≤ auxiliaryLogLength B)
    (hU : RegularPrimeSet B L τ C U) (hV : RegularPrimeSet B L τ C V) :
    (allLargeHighAlternativePairs B L k j τ C Δ A U D V).card =
      ∑ d ∈ range (⌊auxiliaryLogLength B⌋₊+1), ∑ f ∈ range (⌊auxiliaryLogLength B⌋₊+1),
        (largeHighAlternativePairs B L k j d f τ C Δ A U D V).card := by
  let N := ⌊auxiliaryLogLength B⌋₊+1
  have hmap (XY : Finset ℕ × Finset ℕ)
      (hXY : XY ∈ allLargeHighAlternativePairs B L k j τ C Δ A U D V) :
      ((XY.1 \ A).card,(XY.2 \ D).card) ∈ (range N).product (range N) := by
    obtain ⟨hX,hY⟩ := mem_product.mp (mem_filter.mp hXY).1
    apply mem_product.mpr
    constructor
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
        (regular_addition_card_le_logLength hk hτ hℓ hU hX)))
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
        (regular_addition_card_le_logLength hk hτ hℓ hV hY)))
  have hh := card_eq_sum_card_fiberwise hmap
  rw [Finset.product_eq_sprod,sum_product] at hh
  simpa only [allLargeHighAlternativePairs_fiber] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AllLargeHighExpectation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def tiltedAllLargeHighPairCount (B L k j : ℕ) (τ C Δ : ℝ)
    (A D V : Finset ℕ) : ℝ :=
  ∑ U ∈ (auxiliaryPrimes B \ A).powerset,
    bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) U *
      if RegularPrimeSet B L τ C U then
        ((allLargeHighAlternativePairs B L k j τ C Δ A U D V).card : ℝ) else 0

theorem tiltedAllLargeHighPairCount_eq_sum {B L k j : ℕ} {τ C Δ : ℝ}
    (A D V : Finset ℕ) (hk : k ∈ Icc 1 L)
    (hτ : τ ≤ 1/2) (hℓ : 0 ≤ auxiliaryLogLength B)
    (hV : RegularPrimeSet B L τ C V) :
    tiltedAllLargeHighPairCount B L k j τ C Δ A D V =
      ∑ d ∈ range (⌊auxiliaryLogLength B⌋₊+1), ∑ f ∈ range (⌊auxiliaryLogLength B⌋₊+1),
        tiltedLargeHighPairCount B L k j d f τ C Δ A D V := by
  unfold tiltedAllLargeHighPairCount tiltedLargeHighPairCount
  calc
    _ = ∑ U ∈ (auxiliaryPrimes B \ A).powerset,
        ∑ d ∈ range (⌊auxiliaryLogLength B⌋₊+1), ∑ f ∈ range (⌊auxiliaryLogLength B⌋₊+1),
          bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) U *
            if RegularPrimeSet B L τ C U then
              ((largeHighAlternativePairs B L k j d f τ C Δ A U D V).card : ℝ) else 0 := by
      apply sum_congr rfl
      intro U _
      by_cases hU : RegularPrimeSet B L τ C U
      · simp only [hU,ite_true,← mul_sum]
        have hc : ((allLargeHighAlternativePairs B L k j τ C Δ A U D V).card : ℝ) =
            ∑ d ∈ range (⌊auxiliaryLogLength B⌋₊+1), ∑ f ∈ range (⌊auxiliaryLogLength B⌋₊+1),
              ((largeHighAlternativePairs B L k j d f τ C Δ A U D V).card : ℝ) := by
          exact_mod_cast allLargeHighAlternativePairs_card A U D V hk hτ hℓ hU hV
        rw [hc]
      · simp [hU]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LowCardinalityPartition.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def allLargeLowAlternativePairs (B L k j : ℕ) (τ C Δ : ℝ)
    (A U D V : Finset ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((regularSmallAlternatives B L k τ C A U).product
    (regularSmallAlternatives B L k τ C D V)).filter (fun XY =>
      Real.exp ((B : ℝ)^((k : ℝ)/L-Δ)) ≤ (∏ p ∈ XY.1 \ A, p : ℕ) ∧
      (∏ p ∈ XY.2, p : ℕ) ≤ 2*(∏ p ∈ XY.1, p : ℕ) ∧
      ((∏ p ∈ XY.1, p : ℕ) : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
      ((∏ p ∈ XY.2, p : ℕ) : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
      ∃ c : ℕ, 0 < c ∧ (∏ p ∈ XY.1, p)+j*c = (∏ p ∈ XY.2, p) ∧
        RegularPrimeSet B L τ C (coefficientPrimeSet B c))

theorem allLargeLowAlternativePairs_fiber (B L k j d f : ℕ) (τ C Δ : ℝ)
    (A U D V : Finset ℕ) :
    (allLargeLowAlternativePairs B L k j τ C Δ A U D V).filter
      (fun XY => ((XY.1 \ A).card,(XY.2 \ D).card) = (d,f)) =
        largeLowAlternativePairs B L k j d f τ C Δ A U D V := by
  ext XY
  simp only [allLargeLowAlternativePairs,largeLowAlternativePairs,mem_filter,Prod.mk.injEq]
  tauto

theorem allLargeLowAlternativePairs_card {B L k j : ℕ} {τ C Δ : ℝ}
    (A U D V : Finset ℕ) (hk : k ∈ Icc 1 L)
    (hτ : τ ≤ 1/2) (hℓ : 0 ≤ auxiliaryLogLength B)
    (hU : RegularPrimeSet B L τ C U) (hV : RegularPrimeSet B L τ C V) :
    (allLargeLowAlternativePairs B L k j τ C Δ A U D V).card =
      ∑ d ∈ range (⌊auxiliaryLogLength B⌋₊+1), ∑ f ∈ range (⌊auxiliaryLogLength B⌋₊+1),
        (largeLowAlternativePairs B L k j d f τ C Δ A U D V).card := by
  let N := ⌊auxiliaryLogLength B⌋₊+1
  have hmap (XY : Finset ℕ × Finset ℕ)
      (hXY : XY ∈ allLargeLowAlternativePairs B L k j τ C Δ A U D V) :
      ((XY.1 \ A).card,(XY.2 \ D).card) ∈ (range N).product (range N) := by
    obtain ⟨hX,hY⟩ := mem_product.mp (mem_filter.mp hXY).1
    apply mem_product.mpr
    constructor
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
        (regular_addition_card_le_logLength hk hτ hℓ hU hX)))
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
        (regular_addition_card_le_logLength hk hτ hℓ hV hY)))
  have hh := card_eq_sum_card_fiberwise hmap
  rw [Finset.product_eq_sprod,sum_product] at hh
  simpa only [allLargeLowAlternativePairs_fiber] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AllLargeLowExpectation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def tiltedAllLargeLowPairCount (B L k j : ℕ) (τ C Δ : ℝ)
    (A D V : Finset ℕ) : ℝ :=
  ∑ U ∈ (auxiliaryPrimes B \ A).powerset,
    bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) U *
      if RegularPrimeSet B L τ C U then
        ((allLargeLowAlternativePairs B L k j τ C Δ A U D V).card : ℝ) else 0

theorem tiltedAllLargeLowPairCount_eq_sum {B L k j : ℕ} {τ C Δ : ℝ}
    (A D V : Finset ℕ) (hk : k ∈ Icc 1 L)
    (hτ : τ ≤ 1/2) (hℓ : 0 ≤ auxiliaryLogLength B)
    (hV : RegularPrimeSet B L τ C V) :
    tiltedAllLargeLowPairCount B L k j τ C Δ A D V =
      ∑ d ∈ range (⌊auxiliaryLogLength B⌋₊+1), ∑ f ∈ range (⌊auxiliaryLogLength B⌋₊+1),
        tiltedLargeLowPairCount B L k j d f τ C Δ A D V := by
  unfold tiltedAllLargeLowPairCount tiltedLargeLowPairCount
  calc
    _ = ∑ U ∈ (auxiliaryPrimes B \ A).powerset,
        ∑ d ∈ range (⌊auxiliaryLogLength B⌋₊+1), ∑ f ∈ range (⌊auxiliaryLogLength B⌋₊+1),
          bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) U *
            if RegularPrimeSet B L τ C U then
              ((largeLowAlternativePairs B L k j d f τ C Δ A U D V).card : ℝ) else 0 := by
      apply sum_congr rfl
      intro U _
      by_cases hU : RegularPrimeSet B L τ C U
      · simp only [hU,ite_true,← mul_sum]
        have hc : ((allLargeLowAlternativePairs B L k j τ C Δ A U D V).card : ℝ) =
            ∑ d ∈ range (⌊auxiliaryLogLength B⌋₊+1), ∑ f ∈ range (⌊auxiliaryLogLength B⌋₊+1),
              ((largeLowAlternativePairs B L k j d f τ C Δ A U D V).card : ℝ) := by
          exact_mod_cast allLargeLowAlternativePairs_card A U D V hk hτ hℓ hU hV
        rw [hc]
      · simp [hU]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ActualCandidateProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem block_prime_twice_sites {B M p : ℕ} (hB : 2 ≤ B) (hM : M ≤ B^2)
    (hp : p ∈ auxiliaryPrimes B) : M < p ∧ 2*M ≤ p := by
  have hcut : auxiliaryCutoff B < p := by exact_mod_cast (mem_filter.mp hp).2
  have hpow : 2*M ≤ auxiliaryCutoff B := by
    change 2*M ≤ B^1000
    have hmul : B*B^2 = B^3 := by rw [pow_succ]; exact Nat.mul_comm _ _
    have hpower : B^3 ≤ B^1000 :=
      pow_le_pow_right₀ (show 1 ≤ B from Nat.le_trans (by decide : 1 ≤ 2) hB)
        (show (3 : ℕ) ≤ 1000 by decide)
    exact (Nat.mul_le_mul_left 2 hM).trans
      ((Nat.mul_le_mul_right (B^2) hB).trans (hmul.le.trans hpower))
  exact ⟨by omega,(hpow.trans hcut.le)⟩

theorem actual_candidate_roots_inj {B L T H M : ℕ} {τ C : ℝ}
    {S : Fin M → Finset ℕ} (h : ¬ RepeatedCandidateRoot B L T H M τ C S) :
    Set.InjOn blockCandidateRoot (blockCandidates B L T H M τ C S : Set (BlockCandidateIndex M)) := by
  intro e he f hf hr
  by_contra hne
  exact h ⟨e,he,f,hf,hne,hr⟩

open Classical in
theorem actual_outside_candidate_product {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ) (S : Fin M → Finset ℕ),
      (T : ℝ) ≤ Real.exp B → (M : ℝ) ≤ Real.exp B → M ≤ B^2 →
      ¬ RepeatedCandidateRoot B L T H M τ C S →
      ∀ (Q : Finset ℕ) (hQ : Q ⊆ auxiliaryPrimes B),
      (∑ R, |outsideCandidateProductMass B (blockCandidates B L T H M τ C S) Q hQ R-
        bernoulliProductMass (blockCandidates B L T H M τ C S)
          (fun p : Q => fun _ => 1/(p.val : ℝ)) R|) ≤
        212*(B : ℝ)^19/(auxiliaryCutoff B : ℝ) := by
  filter_upwards [blockCandidates_card hL hτ hτsmall,eventually_ge_atTop 2] with B hcard hB
  intro C T H M S hT hMexp hM hroot Q hQ
  let I := blockCandidates B L T H M τ C S
  have hP : 0 < auxiliaryCutoff B := pow_pos (by omega) 1000
  have hs : (∑ p ∈ auxiliaryPrimes B, 1/(p : ℝ)^2) ≤ 1/(auxiliaryCutoff B : ℝ) :=
    sum_reciprocal_square_tail _ hP.ne' (fun p hp => by exact_mod_cast (mem_filter.mp hp).2)
  have hd := candidateDefectPrimes_mass hB hT hMexp hP I
    (fun _ he => (mem_blockCandidates.mp he).2) (actual_candidate_roots_inj hroot)
  exact (outsideCandidateProduct_l1 I Q hQ
    (fun p hp => (block_prime_twice_sites hB hM (hQ hp)).1)
    (fun p hp => (block_prime_twice_sites hB hM (hQ hp)).2)).trans
    (root_product_error_polynomial (by omega) hM (hcard C T H M S) hs hd)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AdditionScaleDichotomy.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem addition_product_large_of_not_prefix {B : ℕ} {g : ℝ} {Z : Finset ℕ}
    (hg : g < 1) (hZ : Z ⊆ auxiliaryPrimes B) (hnot : ¬ Z ⊆ primePrefix B g Z) :
    Real.exp ((B : ℝ)^g) ≤ (∏ p ∈ Z, p : ℕ) := by
  obtain ⟨p,hp,hout⟩ := Finset.not_subset.mp hnot
  have hprime := auxiliaryPrimes_prime B p (hZ hp)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hlog : (B : ℝ)^g < Real.log p := by
    apply lt_of_not_ge
    intro hh
    exact hout (by simpa only [primePrefix,ite_eq_left hg] using mem_filter.mpr ⟨hp,hh⟩)
  have hprodpos : 0 < (∏ q ∈ Z, q : ℕ) :=
    prod_pos (fun q hq => (auxiliaryPrimes_prime B q (hZ hq)).pos)
  have hpProd : p ≤ ∏ q ∈ Z, q := Nat.le_of_dvd hprodpos (dvd_prod_of_mem id hp)
  calc
    _ ≤ Real.exp (Real.log p) := (Real.exp_le_exp.mpr hlog.le)
    _ = (p : ℝ) := Real.exp_log hp0
    _ ≤ _ := by exact_mod_cast hpProd


theorem addition_scale_dichotomy {B L : ℕ} (hL : 3 ≤ L) {Z Y : Finset ℕ}
    (hZ : Z ⊆ auxiliaryPrimes B) (hY : Y ⊆ auxiliaryPrimes B) :
    (Z ⊆ primePrefix B ((3 : ℝ)/L) Z ∧ Y ⊆ primePrefix B ((3 : ℝ)/L) Y) ∨
      ∃ k ∈ Icc 4 L,
        Z ⊆ primePrefix B ((k : ℝ)/L) Z ∧ Y ⊆ primePrefix B ((k : ℝ)/L) Y ∧
          (Real.exp ((B : ℝ)^(((k : ℝ)-1)/L)) ≤ (∏ p ∈ Z, p : ℕ) ∨
            Real.exp ((B : ℝ)^(((k : ℝ)-1)/L)) ≤ (∏ p ∈ Y, p : ℕ)) := by
  by_cases hsmall : Z ⊆ primePrefix B ((3 : ℝ)/L) Z ∧ Y ⊆ primePrefix B ((3 : ℝ)/L) Y
  · exact Or.inl hsmall
  · right
    have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    let P := fun k : ℕ => 3 ≤ k ∧ k ≤ L ∧
      Z ⊆ primePrefix B ((k : ℝ)/L) Z ∧ Y ⊆ primePrefix B ((k : ℝ)/L) Y
    have hex : ∃ k, P k := by
      refine ⟨L,hL,le_rfl,?_,?_⟩ <;> simp [primePrefix,div_self hL0]
    let k := Nat.find hex
    have hk := Nat.find_spec hex
    change 3 ≤ k ∧ k ≤ L ∧ Z ⊆ primePrefix B ((k : ℝ)/L) Z ∧
      Y ⊆ primePrefix B ((k : ℝ)/L) Y at hk
    have hk4 : 4 ≤ k := by
      by_contra hn
      have hkeq : k = 3 := by omega
      rw [hkeq] at hk
      exact hsmall ⟨hk.2.2.1,hk.2.2.2⟩
    have hprev : ¬ (Z ⊆ primePrefix B (((k-1 : ℕ) : ℝ)/L) Z ∧
        Y ⊆ primePrefix B (((k-1 : ℕ) : ℝ)/L) Y) := by
      intro hh
      have hn := Nat.find_min hex (show k-1 < k by omega)
      apply hn
      exact ⟨by omega,by omega,hh⟩
    have hprevlt : (((k-1 : ℕ) : ℝ)/L) < 1 := by
      have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      apply (div_lt_one hLpos).mpr
      exact_mod_cast (by omega : k-1 < L)
    refine ⟨k,mem_Icc.mpr ⟨hk4,hk.2.1⟩,hk.2.2.1,hk.2.2.2,?_⟩
    have heq : ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      norm_num
    by_cases hz : Z ⊆ primePrefix B (((k-1 : ℕ) : ℝ)/L) Z
    · right
      have hy : ¬ Y ⊆ primePrefix B (((k-1 : ℕ) : ℝ)/L) Y := fun hh => hprev ⟨hz,hh⟩
      simpa only [heq] using addition_product_large_of_not_prefix hprevlt hY hy
    · left
      simpa only [heq] using addition_product_large_of_not_prefix hprevlt hZ hz

end JointDickman

end OAI

end
