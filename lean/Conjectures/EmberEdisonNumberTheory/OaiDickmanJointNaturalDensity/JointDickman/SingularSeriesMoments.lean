import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ConditionalFairSplit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RemainderFailureWeight
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientTripleBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SplitReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset


theorem first_split_reindex (P A : Finset ℕ) (hA : A ⊆ P) (F : Finset ℕ → ℝ) :
    (∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) S *
      subsetRetentionMass S A * F (S \ A)) =
      ∑ R ∈ P.powerset, fairSelectedRemainingMass P A R * F R := by
  classical
  calc
    _ = ∑ S ∈ P.powerset.filter (fun S => A ⊆ S),
        bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) S * (1 / 2 : ℝ)^S.card * F (S \ A) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro S _
      unfold subsetRetentionMass
      split_ifs <;> ring
    _ = ∑ R ∈ P.powerset.filter (fun R => Disjoint A R), fairSelectedRemainingMass P A R * F R := by
      apply sum_bij (fun S _ => S \ A)
      · intro S hS
        obtain ⟨hSP, _⟩ := mem_filter.mp hS
        exact mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp hSP)),
          disjoint_sdiff_self_right⟩
      · intro S hS T hT heq
        have hAS := (mem_filter.mp hS).2
        have hAT := (mem_filter.mp hT).2
        calc
          S = A ∪ (S \ A) := (union_sdiff_of_subset hAS).symm
          _ = A ∪ (T \ A) := congrArg (fun R => A ∪ R) heq
          _ = T := union_sdiff_of_subset hAT
      · intro R hR
        obtain ⟨hRP, hd⟩ := mem_filter.mp hR
        refine ⟨A ∪ R, mem_filter.mpr ⟨mem_powerset.mpr
          (union_subset hA (mem_powerset.mp hRP)), subset_union_left⟩, ?_⟩
        ext p
        have hn : p ∈ R → p ∉ A := fun hr ha => disjoint_left.mp hd ha hr
        simp only [mem_sdiff, mem_union]
        tauto
      · intro S hS
        have hAS := (mem_filter.mp hS).2
        have hd : Disjoint A (S \ A) := disjoint_sdiff_self_right
        rw [fairSelectedRemainingMass, ite_eq_left hd, union_sdiff_of_subset hAS]
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro R _
      by_cases hd : Disjoint A R
      · simp only [hd, ite_true]
      · simp only [hd, ite_false, fairSelectedRemainingMass, zero_mul]


theorem second_split_reindex (A R : Finset ℕ) (hd : Disjoint A R)
    (F : Finset ℕ → Finset ℕ → ℝ) :
    (∑ C ∈ (A ∪ R).powerset, subsetRetentionMass (A ∪ R) C * F C ((A ∪ R) \ C)) =
      ∑ I ∈ A.powerset, ∑ U ∈ R.powerset,
        subsetRetentionMass A I * subsetRetentionMass R U *
          F (I ∪ U) ((A \ I) ∪ (R \ U)) := by
  rw [sum_powerset_partition A R hd]
  apply sum_congr rfl
  intro I hI
  apply sum_congr rfl
  intro U hU
  have hIA := mem_powerset.mp hI
  have hUR := mem_powerset.mp hU
  rw [subsetRetentionMass_union hd (Subset.refl A) (Subset.refl R) hIA hUR]
  have hdiff : (A ∪ R) \ (I ∪ U) = (A \ I) ∪ (R \ U) := by
    ext p
    have hi := @hIA p
    have hu := @hUR p
    have hn : ¬(p ∈ A ∧ p ∈ R) := fun h => disjoint_left.mp hd h.1 h.2
    simp only [mem_sdiff, mem_union]
    tauto
  rw [hdiff]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SymmetricSplitLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def twoSplitSiteAverage (P : Finset ℕ)
    (F : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, ∑ A ∈ P.powerset, ∑ D ∈ P.powerset,
    bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) S *
      subsetRetentionMass S A * subsetRetentionMass S D * F A (S \ A) D (S \ D)

theorem twoSplitSiteAverage_swap (P : Finset ℕ)
    (F : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    twoSplitSiteAverage P F = twoSplitSiteAverage P (fun A R D Q => F D Q A R) := by
  unfold twoSplitSiteAverage
  apply sum_congr rfl
  intro S _
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro D _
  ring

theorem subsetRetentionMass_sum_support {P S : Finset ℕ} (hS : S ⊆ P)
    (F : Finset ℕ → ℝ) :
    (∑ D ∈ P.powerset, subsetRetentionMass S D * F D) =
      ∑ D ∈ S.powerset, subsetRetentionMass S D * F D := by
  classical
  symm
  apply sum_subset (powerset_mono.mpr hS)
  intro D _ hD
  have hn : ¬ D ⊆ S := fun h => hD (mem_powerset.mpr h)
  simp only [subsetRetentionMass, hn, ite_false, zero_mul]


theorem twoSplitSiteAverage_reindex (P : Finset ℕ)
    (F : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    twoSplitSiteAverage P F =
      ∑ A ∈ P.powerset, ∑ R ∈ P.powerset, fairSelectedRemainingMass P A R *
        ∑ I ∈ A.powerset, ∑ U ∈ R.powerset,
          subsetRetentionMass A I * subsetRetentionMass R U *
            F A R (I ∪ U) ((A \ I) ∪ (R \ U)) := by
  classical
  unfold twoSplitSiteAverage
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  have hAP := mem_powerset.mp hA
  let H : Finset ℕ → ℝ := fun R => ∑ D ∈ P.powerset,
    subsetRetentionMass (A ∪ R) D * F A R D ((A ∪ R) \ D)
  have hpoint (S : Finset ℕ) :
      (∑ D ∈ P.powerset, bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) S *
        subsetRetentionMass S A * subsetRetentionMass S D * F A (S \ A) D (S \ D)) =
      bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) S * subsetRetentionMass S A * H (S \ A) := by
    by_cases hAS : A ⊆ S
    · dsimp [H]
      rw [union_sdiff_of_subset hAS, mul_sum]
      apply sum_congr rfl
      intro D _
      ring
    · simp only [subsetRetentionMass, hAS, ite_false, mul_zero, zero_mul, sum_const_zero]
  simp_rw [hpoint]
  rw [first_split_reindex P A hAP H]
  apply sum_congr rfl
  intro R hR
  by_cases hd : Disjoint A R
  · have hARP : A ∪ R ⊆ P := union_subset hAP (mem_powerset.mp hR)
    dsimp [H]
    rw [subsetRetentionMass_sum_support hARP]
    rw [second_split_reindex A R hd]
  · simp only [fairSelectedRemainingMass, hd, ite_false, zero_mul]


theorem twoSplitSiteAverage_conditional (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    twoSplitSiteAverage P F =
      ∑ A ∈ P.powerset, bernoulliSubsetMass P (fun p => (1 / 2 : ℝ) / p) A *
        ∑ R ∈ P.powerset, bernoulliSubsetMass P (remainingPrimeParameter A) R *
          ∑ I ∈ A.powerset, ∑ U ∈ R.powerset,
            subsetRetentionMass A I * subsetRetentionMass R U *
              F A R (I ∪ U) ((A \ I) ∪ (R \ U)) := by
  rw [twoSplitSiteAverage_reindex]
  apply sum_congr rfl
  intro A hA
  rw [mul_sum]
  apply sum_congr rfl
  intro R hR
  rw [fairSelectedRemainingMass_factor hP (mem_powerset.mp hA) (mem_powerset.mp hR)]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/TwoSiteSplitModel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

structure TwoSiteSplit (P : Finset ℕ) where
  site₁ : P.powerset
  site₂ : P.powerset
  first₁ : P.powerset
  first₂ : P.powerset
  second₁ : P.powerset
  second₂ : P.powerset
  deriving Fintype, DecidableEq

noncomputable def twoSiteSplitMass (P : Finset ℕ) (x : TwoSiteSplit P) : ℝ :=
  bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) x.site₁.val *
  bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) x.site₂.val *
  subsetRetentionMass x.site₁.val x.first₁.val *
  subsetRetentionMass x.site₂.val x.first₂.val *
  subsetRetentionMass x.site₁.val x.second₁.val *
  subsetRetentionMass x.site₂.val x.second₂.val

def TwoSiteSplit.swap {P : Finset ℕ} (x : TwoSiteSplit P) : TwoSiteSplit P :=
  ⟨x.site₁, x.site₂, x.second₁, x.second₂, x.first₁, x.first₂⟩

theorem TwoSiteSplit.swap_swap {P : Finset ℕ} (x : TwoSiteSplit P) : x.swap.swap = x := by
  cases x
  rfl

def twoSiteSwapEquiv (P : Finset ℕ) : TwoSiteSplit P ≃ TwoSiteSplit P where
  toFun := TwoSiteSplit.swap
  invFun := TwoSiteSplit.swap
  left_inv := TwoSiteSplit.swap_swap
  right_inv := TwoSiteSplit.swap_swap

theorem twoSiteSplitMass_swap (P : Finset ℕ) (x : TwoSiteSplit P) :
    twoSiteSplitMass P x.swap = twoSiteSplitMass P x := by
  unfold twoSiteSplitMass TwoSiteSplit.swap
  ring

theorem subsetRetentionMass_nonneg (S T : Finset ℕ) : 0 ≤ subsetRetentionMass S T := by
  unfold subsetRetentionMass
  split_ifs <;> positivity

theorem twoSiteSplitMass_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (x : TwoSiteSplit P) :
    0 ≤ twoSiteSplitMass P x := by
  have hq : ∀ p ∈ P, 0 ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_le
    exact ⟨by positivity, (div_le_one hp0).mpr hp1⟩
  unfold twoSiteSplitMass
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (bernoulliSubsetMass_nonneg (mem_powerset.mp x.site₁.property) hq)
    (bernoulliSubsetMass_nonneg (mem_powerset.mp x.site₂.property) hq))
    (subsetRetentionMass_nonneg _ _)) (subsetRetentionMass_nonneg _ _))
    (subsetRetentionMass_nonneg _ _)) (subsetRetentionMass_nonneg _ _)

open Classical in
noncomputable def twoSiteSplitProbability (P : Finset ℕ) (E : TwoSiteSplit P → Prop) : ℝ :=
  ∑ x, if E x then twoSiteSplitMass P x else 0

theorem twoSiteSplitProbability_swap (P : Finset ℕ) (E : TwoSiteSplit P → Prop) :
    twoSiteSplitProbability P (fun x => E x.swap) = twoSiteSplitProbability P E := by
  classical
  unfold twoSiteSplitProbability
  have he := (twoSiteSwapEquiv P).sum_comp (fun x => if E x then twoSiteSplitMass P x else 0)
  convert he using 1
  apply sum_congr rfl
  intro x _
  change (if E x.swap then twoSiteSplitMass P x else 0) =
    if E x.swap then twoSiteSplitMass P x.swap else 0
  rw [twoSiteSplitMass_swap]

def amplificationSplitGood (B L T : ℕ) (τ C : ℝ) (S₁ S₂ A D : Finset ℕ) : Prop :=
  (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ amplificationCoefficientPairs B T ∧
    RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D ∧
    RegularPrimeSet B L τ C (S₁ \ A) ∧ RegularPrimeSet B L τ C (S₂ \ D)

def bothAmplificationSplitsGood (B L T : ℕ) (τ C : ℝ)
    (x : TwoSiteSplit (auxiliaryPrimes B)) : Prop :=
  amplificationSplitGood B L T τ C x.site₁.val x.site₂.val x.first₁.val x.first₂.val ∧
  amplificationSplitGood B L T τ C x.site₁.val x.site₂.val x.second₁.val x.second₂.val

theorem bothAmplificationSplitsGood_swap (B L T : ℕ) (τ C : ℝ)
    (x : TwoSiteSplit (auxiliaryPrimes B)) :
    bothAmplificationSplitsGood B L T τ C x.swap ↔ bothAmplificationSplitsGood B L T τ C x := by
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_comm

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/TwoSiteSplitSums.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

def twoSiteCoordinates (P : Finset ℕ) : TwoSiteSplit P ≃
    (P.powerset × P.powerset × P.powerset) × (P.powerset × P.powerset × P.powerset) where
  toFun x := ((x.site₁, x.first₁, x.second₁), (x.site₂, x.first₂, x.second₂))
  invFun x := ⟨x.1.1, x.2.1, x.1.2.1, x.2.2.1, x.1.2.2, x.2.2.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by rcases x with ⟨⟨s, a, d⟩, ⟨t, b, e⟩⟩; rfl

theorem twoSiteSplit_sum (P : Finset ℕ)
    (F : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    (∑ x : TwoSiteSplit P, F x.site₁.val x.first₁.val x.second₁.val x.site₂.val x.first₂.val x.second₂.val) =
      ∑ S ∈ P.powerset, ∑ A ∈ P.powerset, ∑ D ∈ P.powerset,
      ∑ T ∈ P.powerset, ∑ C ∈ P.powerset, ∑ E ∈ P.powerset, F S A D T C E := by
  classical
  have he := (twoSiteCoordinates P).symm.sum_comp
    (fun x => F x.site₁.val x.first₁.val x.second₁.val x.site₂.val x.first₂.val x.second₂.val)
  simp only [twoSiteCoordinates, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type] at he
  have h3 (G : Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
      (∑ A : P.powerset, ∑ D : P.powerset, ∑ E : P.powerset, G A.val D.val E.val) =
        ∑ A ∈ P.powerset, ∑ D ∈ P.powerset, ∑ E ∈ P.powerset, G A D E := by
    calc
      _ = ∑ A ∈ P.powerset, ∑ D : P.powerset, ∑ E : P.powerset, G A D.val E.val :=
        sum_coe_sort P.powerset (fun A => ∑ D : P.powerset, ∑ E : P.powerset, G A D.val E.val)
      _ = _ := by
        apply sum_congr rfl
        intro A _
        exact (sum_coe_sort P.powerset (fun D => ∑ E : P.powerset, G A D E.val)).trans
          (sum_congr rfl (fun D _ => sum_coe_sort P.powerset (fun E => G A D E)))
  calc
    _ = ∑ S : P.powerset, ∑ A : P.powerset, ∑ D : P.powerset,
        ∑ T : P.powerset, ∑ C : P.powerset, ∑ E : P.powerset,
          F S.val A.val D.val T.val C.val E.val := he.symm
    _ = ∑ S ∈ P.powerset, ∑ A ∈ P.powerset, ∑ D ∈ P.powerset,
        ∑ T : P.powerset, ∑ C : P.powerset, ∑ E : P.powerset, F S A D T.val C.val E.val :=
      h3 (fun S A D => ∑ T : P.powerset, ∑ C : P.powerset, ∑ E : P.powerset, F S A D T.val C.val E.val)
    _ = _ := by
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro A _
      apply sum_congr rfl
      intro D _
      exact h3 (F S A D)


theorem twoSiteSplit_expectation (P : Finset ℕ)
    (F : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ →
      Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    (∑ x : TwoSiteSplit P, twoSiteSplitMass P x *
      F x.first₁.val (x.site₁.val \ x.first₁.val) x.second₁.val (x.site₁.val \ x.second₁.val)
        x.first₂.val (x.site₂.val \ x.first₂.val) x.second₂.val (x.site₂.val \ x.second₂.val)) =
      twoSplitSiteAverage P (fun A R D Q => twoSplitSiteAverage P (fun C T E U => F A R D Q C T E U)) := by
  classical
  unfold twoSiteSplitMass
  rw [twoSiteSplit_sum P (fun S A D T C E =>
    bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) S *
      bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) T *
      subsetRetentionMass S A * subsetRetentionMass T C *
      subsetRetentionMass S D * subsetRetentionMass T E *
        F A (S \ A) D (S \ D) C (T \ C) E (T \ E))]
  unfold twoSplitSiteAverage
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro D _
  simp only [mul_sum]
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro C _
  apply sum_congr rfl
  intro E _
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/TwoSiteConditionalLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset


theorem twoSiteSplit_conditional (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ →
      Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    (∑ x : TwoSiteSplit P, twoSiteSplitMass P x *
      F x.first₁.val (x.site₁.val \ x.first₁.val) x.second₁.val (x.site₁.val \ x.second₁.val)
        x.first₂.val (x.site₂.val \ x.first₂.val) x.second₂.val (x.site₂.val \ x.second₂.val)) =
      ∑ A ∈ P.powerset, bernoulliSubsetMass P (fun p => (1 / 2 : ℝ) / p) A *
      ∑ R ∈ P.powerset, bernoulliSubsetMass P (remainingPrimeParameter A) R *
      ∑ I ∈ A.powerset, ∑ U ∈ R.powerset, subsetRetentionMass A I * subsetRetentionMass R U *
      (∑ D ∈ P.powerset, bernoulliSubsetMass P (fun p => (1 / 2 : ℝ) / p) D *
      ∑ Q ∈ P.powerset, bernoulliSubsetMass P (remainingPrimeParameter D) Q *
      ∑ J ∈ D.powerset, ∑ V ∈ Q.powerset, subsetRetentionMass D J * subsetRetentionMass Q V *
        F A R (I ∪ U) ((A \ I) ∪ (R \ U)) D Q (J ∪ V) ((D \ J) ∪ (Q \ V))) := by
  rw [twoSiteSplit_expectation]
  rw [twoSplitSiteAverage_conditional P hP]
  simp_rw [twoSplitSiteAverage_conditional P hP]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SplitChangeEvents.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def twoSiteChangeSet {P : Finset ℕ} (x : TwoSiteSplit P) : Finset ℕ :=
  (symmDiff x.first₁.val x.second₁.val) ∪ (symmDiff x.first₂.val x.second₂.val)

def twoSiteNoChange {P : Finset ℕ} (x : TwoSiteSplit P) : Prop :=
  x.first₁ = x.second₁ ∧ x.first₂ = x.second₂

def twoSiteNoHighChange {P : Finset ℕ} (x : TwoSiteSplit P) (Y : ℝ) : Prop :=
  ∀ p ∈ twoSiteChangeSet x, Real.log p ≤ Y

def twoSiteAddition {P : Finset ℕ} (x : TwoSiteSplit P) (Y : ℝ) (site : Bool) : Prop :=
  ∃ p ∈ (if site then x.second₂.val \ x.first₂.val else x.second₁.val \ x.first₁.val),
    Y / 2 < Real.log p

theorem twoSiteChangeSet_subset {P : Finset ℕ} (x : TwoSiteSplit P) : twoSiteChangeSet x ⊆ P := by
  intro p hp
  rcases mem_union.mp hp with h | h
  · rcases mem_symmDiff.mp h with h | h
    · exact mem_powerset.mp x.first₁.property h.1
    · exact mem_powerset.mp x.second₁.property h.1
  · rcases mem_symmDiff.mp h with h | h
    · exact mem_powerset.mp x.first₂.property h.1
    · exact mem_powerset.mp x.second₂.property h.1

theorem twoSiteChangeSet_eq_empty {P : Finset ℕ} (x : TwoSiteSplit P) :
    twoSiteChangeSet x = ∅ ↔ twoSiteNoChange x := by
  simp only [twoSiteChangeSet, union_eq_empty, symmDiff_eq_empty, twoSiteNoChange, Subtype.ext_iff]

theorem twoSiteChangeSet_swap {P : Finset ℕ} (x : TwoSiteSplit P) :
    twoSiteChangeSet x.swap = twoSiteChangeSet x := by
  simp only [twoSiteChangeSet, TwoSiteSplit.swap, symmDiff_comm]

theorem twoSiteNoHighChange_swap {P : Finset ℕ} (x : TwoSiteSplit P) (Y : ℝ) :
    twoSiteNoHighChange x.swap Y ↔ twoSiteNoHighChange x Y := by
  unfold twoSiteNoHighChange
  rw [twoSiteChangeSet_swap]


theorem twoSite_change_orientations {P : Finset ℕ} (x : TwoSiteSplit P) {p : ℕ} {Y : ℝ}
    (hp : p ∈ twoSiteChangeSet x) (hY : Y / 2 < Real.log p) :
    twoSiteAddition x Y false ∨ twoSiteAddition x Y true ∨
      twoSiteAddition x.swap Y false ∨ twoSiteAddition x.swap Y true := by
  rcases mem_union.mp hp with h | h
  · rcases mem_symmDiff.mp h with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨p, mem_sdiff.mpr h, hY⟩))
    · exact Or.inl ⟨p, mem_sdiff.mpr h, hY⟩
  · rcases mem_symmDiff.mp h with h | h
    · exact Or.inr (Or.inr (Or.inr ⟨p, mem_sdiff.mpr h, hY⟩))
    · exact Or.inr (Or.inl ⟨p, mem_sdiff.mpr h, hY⟩)


theorem largest_changed_prime_shell {B N : ℕ}
    (hB : 1 < B) (hcap : 4 * (B : ℝ) ≤ (2 : ℝ)^N * Real.log (auxiliaryCutoff B))
    (x : TwoSiteSplit (auxiliaryPrimes B)) (hx : ¬ twoSiteNoChange x) :
    ∃ i ∈ Icc 1 N, twoSiteNoHighChange x (primeTailEndpoint B i) ∧
      (twoSiteAddition x (primeTailEndpoint B i) false ∨ twoSiteAddition x (primeTailEndpoint B i) true ∨
        twoSiteAddition x.swap (primeTailEndpoint B i) false ∨ twoSiteAddition x.swap (primeTailEndpoint B i) true) := by
  classical
  have hne : (twoSiteChangeSet x).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    exact hx ((twoSiteChangeSet_eq_empty x).mp he)
  let p := (twoSiteChangeSet x).max' hne
  have hp : p ∈ twoSiteChangeSet x := max'_mem _ hne
  have hpP := twoSiteChangeSet_subset x hp
  have hprime := auxiliaryPrimes_prime B p hpP
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hP0 : (0 : ℝ) < auxiliaryCutoff B := by exact_mod_cast pow_pos (Nat.zero_lt_of_lt hB) 1000
  have hL : 0 < Real.log (auxiliaryCutoff B) := by
    rw [log_auxiliaryCutoff]
    exact mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hB))
  have hlo : Real.log (auxiliaryCutoff B) < Real.log p :=
    Real.log_lt_log hP0 (mem_filter.mp hpP).2
  have hhi : Real.log p ≤ 4 * (B : ℝ) := by
    apply (Real.log_le_iff_le_exp hp0).mpr
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp (Nat.mem_primesLE.mp (mem_filter.mp hpP).1).1
  obtain ⟨i, hi, hilow, hiup⟩ := dyadic_shell_cover hL hlo (hhi.trans hcap)
  refine ⟨i, hi, ?_, twoSite_change_orientations x hp hilow⟩
  intro q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (auxiliaryPrimes_prime B q (twoSiteChangeSet_subset x hq)).pos
  have hqp : q ≤ p := le_max' _ q hq
  exact (Real.log_le_log hq0 (by exact_mod_cast hqp)).trans hiup

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SplitProbabilityBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem twoSiteSplitProbability_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (E : TwoSiteSplit P → Prop) : 0 ≤ twoSiteSplitProbability P E := by
  classical
  apply sum_nonneg
  intro x _
  split_ifs
  · exact twoSiteSplitMass_nonneg P hP x
  · exact le_rfl

theorem twoSiteSplitProbability_congr (P : Finset ℕ) {E F : TwoSiteSplit P → Prop}
    (h : ∀ x, E x ↔ F x) : twoSiteSplitProbability P E = twoSiteSplitProbability P F := by
  classical
  unfold twoSiteSplitProbability
  apply sum_congr rfl
  intro x _
  simp only [h x]

theorem twoSiteSplitProbability_mono (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {E F : TwoSiteSplit P → Prop} (h : ∀ x, E x → F x) :
    twoSiteSplitProbability P E ≤ twoSiteSplitProbability P F := by
  classical
  apply sum_le_sum
  intro x _
  have hm := twoSiteSplitMass_nonneg P hP x
  by_cases he : E x
  · simp only [he, h x he, ite_true, le_refl]
  · simp only [he, ite_false]
    split_ifs <;> first | exact hm | exact le_rfl

theorem twoSiteSplitProbability_or (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (E F : TwoSiteSplit P → Prop) :
    twoSiteSplitProbability P (fun x => E x ∨ F x) ≤
      twoSiteSplitProbability P E + twoSiteSplitProbability P F := by
  classical
  unfold twoSiteSplitProbability
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hm := twoSiteSplitMass_nonneg P hP x
  by_cases he : E x <;> by_cases hf : F x <;> simp [he, hf]
  all_goals linarith only [hm]

theorem twoSiteSplitProbability_cover {ι : Type*} [DecidableEq ι]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (I : Finset ι)
    (E N : TwoSiteSplit P → Prop) (F : ι → TwoSiteSplit P → Prop)
    (hcover : ∀ x, E x → N x ∨ ∃ i ∈ I, F i x) :
    twoSiteSplitProbability P E ≤ twoSiteSplitProbability P N +
      ∑ i ∈ I, twoSiteSplitProbability P (F i) := by
  classical
  unfold twoSiteSplitProbability
  rw [← sum_comm, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hm := twoSiteSplitMass_nonneg P hP x
  have hsum : 0 ≤ ∑ i ∈ I, if F i x then twoSiteSplitMass P x else 0 := by
    apply sum_nonneg
    intro i _
    split_ifs <;> first | exact hm | exact le_rfl
  have hn : 0 ≤ if N x then twoSiteSplitMass P x else 0 := by
    split_ifs <;> first | exact hm | exact le_rfl
  by_cases he : E x
  · simp only [he, ite_true]
    rcases hcover x he with hN | ⟨i, hi, hFi⟩
    · simp only [hN, ite_true]
      linarith only [hsum]
    · have hterm : twoSiteSplitMass P x ≤ ∑ j ∈ I, if F j x then twoSiteSplitMass P x else 0 := by
        have hh := single_le_sum (fun j (_hj : j ∈ I) => show 0 ≤ if F j x then twoSiteSplitMass P x else 0 by
          split_ifs <;> first | exact hm | exact le_rfl) hi
        simpa only [hFi, ite_true] using hh
      linarith only [hn, hterm]
  · simp only [he, ite_false]
    exact add_nonneg hn hsum

theorem twoSiteSplitProbability_four_or (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (A B C D : TwoSiteSplit P → Prop) :
    twoSiteSplitProbability P (fun x => A x ∨ B x ∨ C x ∨ D x) ≤
      twoSiteSplitProbability P A + twoSiteSplitProbability P B +
        twoSiteSplitProbability P C + twoSiteSplitProbability P D := by
  calc
    _ ≤ twoSiteSplitProbability P A + twoSiteSplitProbability P (fun x => B x ∨ C x ∨ D x) :=
      twoSiteSplitProbability_or P hP A (fun x => B x ∨ C x ∨ D x)
    _ ≤ twoSiteSplitProbability P A +
        (twoSiteSplitProbability P B + twoSiteSplitProbability P (fun x => C x ∨ D x)) :=
      (add_le_add) le_rfl (twoSiteSplitProbability_or P hP B (fun x => C x ∨ D x))
    _ ≤ twoSiteSplitProbability P A +
        (twoSiteSplitProbability P B + (twoSiteSplitProbability P C + twoSiteSplitProbability P D)) :=
      (add_le_add) le_rfl (add_le_add le_rfl (twoSiteSplitProbability_or P hP C D))
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SplitOrientationCover.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

def splitOrientationEvent {P : Finset ℕ} (E : TwoSiteSplit P → Prop)
    (Y : ℝ) (site : Bool) (x : TwoSiteSplit P) : Prop :=
  E x ∧ twoSiteNoHighChange x Y ∧ twoSiteAddition x Y site


theorem split_orientation_cover {B N : ℕ} (hB : 1 < B)
    (hcap : 4 * (B : ℝ) ≤ (2 : ℝ)^N * Real.log (auxiliaryCutoff B))
    (E : TwoSiteSplit (auxiliaryPrimes B) → Prop) (hE : ∀ x, E x.swap ↔ E x) :
    twoSiteSplitProbability (auxiliaryPrimes B) E ≤
      twoSiteSplitProbability (auxiliaryPrimes B) (fun x => E x ∧ twoSiteNoChange x) +
        2 * ∑ i ∈ Icc 1 N,
          (twoSiteSplitProbability (auxiliaryPrimes B) (splitOrientationEvent E (primeTailEndpoint B i) false) +
           twoSiteSplitProbability (auxiliaryPrimes B) (splitOrientationEvent E (primeTailEndpoint B i) true)) := by
  classical
  let G (i : ℕ) (b : Bool) := splitOrientationEvent E (primeTailEndpoint B i) b
  let F (i : ℕ) (x : TwoSiteSplit (auxiliaryPrimes B)) :=
    G i false x ∨ G i true x ∨ G i false x.swap ∨ G i true x.swap
  have hc : ∀ x, E x → (E x ∧ twoSiteNoChange x) ∨ ∃ i ∈ Icc 1 N, F i x := by
    intro x hx
    by_cases hn : twoSiteNoChange x
    · exact Or.inl ⟨hx, hn⟩
    · obtain ⟨i, hi, hh, ho⟩ := largest_changed_prime_shell hB hcap x hn
      refine Or.inr ⟨i, hi, ?_⟩
      have hxs := (hE x).mpr hx
      have hhs := (twoSiteNoHighChange_swap x (primeTailEndpoint B i)).mpr hh
      rcases ho with h | h | h | h
      · exact Or.inl ⟨hx, hh, h⟩
      · exact Or.inr (Or.inl ⟨hx, hh, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hxs, hhs, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hxs, hhs, h⟩))
  have hcover := twoSiteSplitProbability_cover (auxiliaryPrimes B) (auxiliaryPrimes_prime B)
    (Icc 1 N) E (fun x => E x ∧ twoSiteNoChange x) F hc
  have hf (i : ℕ) : twoSiteSplitProbability (auxiliaryPrimes B) (F i) ≤
      2 * (twoSiteSplitProbability (auxiliaryPrimes B) (G i false) +
        twoSiteSplitProbability (auxiliaryPrimes B) (G i true)) := by
    have hh := twoSiteSplitProbability_four_or (auxiliaryPrimes B) (auxiliaryPrimes_prime B)
      (G i false) (G i true) (fun x => G i false x.swap) (fun x => G i true x.swap)
    rw [twoSiteSplitProbability_swap, twoSiteSplitProbability_swap] at hh
    change twoSiteSplitProbability (auxiliaryPrimes B) (F i) ≤ _ at hh
    convert hh using 1
    ring

  have hsum := sum_le_sum (fun i (_ : i ∈ Icc 1 N) => hf i)
  rw [← mul_sum] at hsum
  exact hcover.trans (add_le_add le_rfl hsum)

theorem amplification_orientation_cover {B N : ℕ} (L T : ℕ) (τ C : ℝ) (hB : 1 < B)
    (hcap : 4 * (B : ℝ) ≤ (2 : ℝ)^N * Real.log (auxiliaryCutoff B)) :
    twoSiteSplitProbability (auxiliaryPrimes B) (bothAmplificationSplitsGood B L T τ C) ≤
      twoSiteSplitProbability (auxiliaryPrimes B)
        (fun x => bothAmplificationSplitsGood B L T τ C x ∧ twoSiteNoChange x) +
      2 * ∑ i ∈ Icc 1 N,
        (twoSiteSplitProbability (auxiliaryPrimes B)
          (splitOrientationEvent (bothAmplificationSplitsGood B L T τ C) (primeTailEndpoint B i) false) +
         twoSiteSplitProbability (auxiliaryPrimes B)
          (splitOrientationEvent (bothAmplificationSplitsGood B L T τ C) (primeTailEndpoint B i) true)) :=
  split_orientation_cover hB hcap _ (bothAmplificationSplitsGood_swap B L T τ C)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/TwoSiteSplitProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def sitePairSplitAverage (P S T : Finset ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) : ℝ :=
  ∑ A ∈ P.powerset, ∑ C ∈ P.powerset,
    subsetRetentionMass S A * subsetRetentionMass T C * F A C

theorem twoSiteSplit_product (P : Finset ℕ)
    (F G : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    (∑ x : TwoSiteSplit P, twoSiteSplitMass P x *
      F x.site₁.val x.site₂.val x.first₁.val x.first₂.val *
      G x.site₁.val x.site₂.val x.second₁.val x.second₂.val) =
    ∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) S *
    ∑ T ∈ P.powerset, bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) T *
      (sitePairSplitAverage P S T (F S T) * sitePairSplitAverage P S T (G S T)) := by
  unfold twoSiteSplitMass
  rw [twoSiteSplit_sum P (fun S A D T C E =>
    bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) S *
    bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) T *
    subsetRetentionMass S A * subsetRetentionMass T C *
    subsetRetentionMass S D * subsetRetentionMass T E * F S T A C * G S T D E)]
  conv_rhs => arg 2; ext S; arg 2; arg 2; ext T; arg 2; rw [mul_comm]
  unfold sitePairSplitAverage
  simp only [sum_mul, mul_sum]
  apply sum_congr rfl
  intro S _
  conv_lhs => arg 2; ext A; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro A _
  rw [sum_comm]
  apply sum_congr rfl
  intro C _
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro E _
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SitePairFirstLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem sitePair_first_law (P : Finset ℕ)
    (H : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    (∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) S *
      ∑ T ∈ P.powerset, bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) T *
        sitePairSplitAverage P S T (fun A D => H A (S \ A) D (T \ D))) =
    ∑ A ∈ P.powerset, ∑ D ∈ P.powerset,
      ∑ R ∈ P.powerset, ∑ Q ∈ P.powerset,
        fairSelectedRemainingMass P A R * fairSelectedRemainingMass P D Q * H A R D Q := by
  unfold sitePairSplitAverage
  simp only [mul_sum]
  conv_lhs => arg 2; ext S; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => arg 2; ext A; arg 2; ext S; rw [sum_comm]
  conv_lhs => arg 2; ext A; rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro D hD
  calc
    _ = ∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) S *
        subsetRetentionMass S A * (∑ T ∈ P.powerset,
          bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) T * subsetRetentionMass T D * H A (S \ A) D (T \ D)) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro T _
      ring
    _ = ∑ R ∈ P.powerset, fairSelectedRemainingMass P A R *
        (∑ T ∈ P.powerset, bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) T *
          subsetRetentionMass T D * H A R D (T \ D)) :=
      first_split_reindex P A (mem_powerset.mp hA) (fun R =>
        ∑ T ∈ P.powerset, bernoulliSubsetMass P (fun p => 1 / (p : ℝ)) T *
          subsetRetentionMass T D * H A R D (T \ D))
    _ = ∑ R ∈ P.powerset, fairSelectedRemainingMass P A R *
        (∑ Q ∈ P.powerset, fairSelectedRemainingMass P D Q * H A R D Q) := by
      apply sum_congr rfl
      intro R _
      rw [first_split_reindex P D (mem_powerset.mp hD) (fun Q => H A R D Q)]
    _ = _ := by simp only [mul_sum, mul_assoc]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SignedSplitProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
noncomputable def splitProductMass (P S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ A ∈ P.powerset, subsetRetentionMass S A*(if (∏ p ∈ A, p) = n then 1 else 0)

noncomputable def signedSplitProductMass (P : Finset ℕ) (g : Finset ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S * g S *
    splitProductMass P S n

theorem splitProductMass_nonneg (P S : Finset ℕ) (n : ℕ) :
    0 ≤ splitProductMass P S n := by
  classical
  apply sum_nonneg
  intro A _
  unfold subsetRetentionMass
  split_ifs <;> positivity

theorem signedSplitProductMass_one (P : Finset ℕ) (n : ℕ) :
    signedSplitProductMass P (fun _ => 1) n = primeProductMass P (1/2) n := by
  classical
  unfold signedSplitProductMass splitProductMass
  simp only [mul_one]
  rw [subsetRetentionMass_expectation]
  unfold primeProductMass
  apply sum_congr rfl
  intro A _
  have hq : (fun p : ℕ => (1/(p : ℝ))/2) = (fun p : ℕ => (1/2 : ℝ)/(p : ℝ)) := by
    funext p
    ring
  rw [hq]
  split_ifs <;> simp

theorem signedSplitProductMass_abs_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : Finset ℕ → ℝ} (hg : ∀ S ⊆ P, |g S| ≤ 1) (n : ℕ) :
    |signedSplitProductMass P g n| ≤ primeProductMass P (1/2) n := by
  classical
  rw [← signedSplitProductMass_one]
  unfold signedSplitProductMass
  calc
    _ ≤ ∑ S ∈ P.powerset,
        |bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S * g S * splitProductMass P S n| :=
      abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro S hS
      have hmass : 0 ≤ bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S := by
        apply bernoulliSubsetMass_nonneg (mem_powerset.mp hS)
        intro p hp
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_le
        exact ⟨by positivity,(div_le_one (by linarith)).mpr hp1⟩
      rw [abs_mul,abs_mul,abs_of_nonneg hmass,abs_of_nonneg (splitProductMass_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hg S (mem_powerset.mp hS)) hmass)
        (splitProductMass_nonneg _ _ _)

theorem signedSplitProductMass_coefficient_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in Filter.atTop,
      ∀ (g : Finset ℕ → ℝ), (∀ S ⊆ auxiliaryPrimes B, |g S| ≤ 1) →
      ∀ n : ℕ, 0 < n → (n : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) →
      |signedSplitProductMass (auxiliaryPrimes B) g n| ≤
        C*coefficientWeight B n/((B : ℝ)*n) := by
  obtain ⟨C,hC,hbound⟩ := primeProductMass_coefficient_domination hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with B hboundB
  intro g hg n hn hsize
  exact (signedSplitProductMass_abs_le (auxiliaryPrimes_prime B) hg n).trans
    (hboundB n hn hsize)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SingularSeriesMoments.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem totient_ratio_le_singularFactor {j : ℕ} (hj : 0 < j) :
    (j : ℝ)/j.totient ≤ singularFactor 24 j := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hp (p : ℕ) (h : p ∈ j.primeFactors) : (2 : ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have hfactor (p : ℕ) (h : p ∈ j.primeFactors) : 0 < 1-1/(p : ℝ) := by
    have hpp := hp p h
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hprod : (0 : ℝ) < ∏ p ∈ j.primeFactors, (1-1/(p : ℝ)) := prod_pos hfactor
  have he : (j : ℝ)/j.totient = ∏ p ∈ j.primeFactors, (1-1/(p : ℝ))⁻¹ := by
    rw [totient_eq_prime_product_real,prod_inv_distrib]
    field_simp
  rw [he]
  apply prod_le_prod₀
  · intro p h
    exact inv_nonneg.mpr (hfactor p h).le
  · intro p h
    have hpp := hp p h
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (0 : ℝ) < p-1 := by linarith
    have heq : (1-1/(p : ℝ))⁻¹ = p/(p-1) := by field_simp
    rw [heq]
    apply (div_le_iff₀ hp1).mpr
    have hh : (1+24/(p : ℝ))*(p-1)-(p : ℝ) = (23*p-24)/p := by field_simp; ring
    have hnonneg : 0 ≤ (23*(p : ℝ)-24)/p := div_nonneg (by linarith) (by linarith)
    linarith

theorem singularSeries_le_singularFactor
    (hMP : PublishedInputs.PrimeProductMertensInput) {j : ℕ} (hj : 0 < j) :
    singularSeries j ≤ singularFactor 24 j :=
  (singularSeries_bounds hMP j).2.trans (totient_ratio_le_singularFactor hj)

theorem singularSeries_moment (hMP : PublishedInputs.PrimeProductMertensInput)
    (r U : ℕ) :
    (∑ j ∈ Ioc 0 U, singularSeries j^r) ≤
      Real.exp ((r : ℝ)*24*(1+24)^(r-1))*U := by
  refine (sum_le_sum (fun j hj => ?_)).trans
    (singularFactor_nat_moment (by norm_num : (0 : ℝ) ≤ 24) r U)
  exact pow_le_pow_left₀ (singularSeries_bounds hMP j).1
    (singularSeries_le_singularFactor hMP (mem_Ioc.mp hj).1) r

end JointDickman

end OAI

end
