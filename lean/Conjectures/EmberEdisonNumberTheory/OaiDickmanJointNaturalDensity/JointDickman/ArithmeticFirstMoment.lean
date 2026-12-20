import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AmplificationVolumeProducts
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RemainderFailureWeight

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ArithmeticMomentComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def arithmeticAmplificationMoment (B L : ℕ) (τ C : ℝ)
    (w : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ a : ZMod (auxiliarySquarePeriod B),
    (arithmeticSubsetAmplification B L τ C w a.val)^k) / (auxiliarySquarePeriod B : ℝ)

noncomputable def independentAmplificationMoment (B L : ℕ) (τ C : ℝ)
    (w : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (auxiliaryPrimes B).powerset,
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1 / (p : ℝ)) S *
    ∑ R ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1 / (p : ℝ)) R *
      (independentWeightedAmplification B L τ C w S R)^k

open Classical in
theorem arithmeticMoment_square_error {B L : ℕ} {τ C : ℝ}
    (hB : 1 < B) (w : ℕ → ℕ → ℝ) (hw : ∀ a c, 0 ≤ w a c ∧ w a c ≤ 1) (k : ℕ) :
    |arithmeticAmplificationMoment B L τ C w k -
      (∑ a : ZMod (auxiliarySquarePeriod B),
        (independentWeightedAmplification B L τ C w
          (coefficientPrimeSet B a.val) (coefficientPrimeSet B (a.val+1)))^k) /
            (auxiliarySquarePeriod B : ℝ)| ≤
      2*(B : ℝ)^k*∑ p ∈ auxiliaryPrimes B, 1 / (p : ℝ)^2 := by
  have hM : (0 : ℝ) < auxiliarySquarePeriod B := by exact_mod_cast auxiliarySquarePeriod_pos B
  unfold arithmeticAmplificationMoment
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hM]
  calc
    _ ≤ (∑ a : ZMod (auxiliarySquarePeriod B),
        |(arithmeticSubsetAmplification B L τ C w a.val)^k -
          (independentWeightedAmplification B L τ C w
            (coefficientPrimeSet B a.val) (coefficientPrimeSet B (a.val+1)))^k|) /
              (auxiliarySquarePeriod B : ℝ) :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hM.le
    _ ≤ ((B : ℝ)^k * ∑ a : ZMod (auxiliarySquarePeriod B),
        if AuxiliarySquareHit B a.val then (1 : ℝ) else 0) / (auxiliarySquarePeriod B : ℝ) := by
      apply div_le_div_of_nonneg_right _ hM.le
      rw [mul_sum]
      exact sum_le_sum (fun a _ => arithmetic_model_power_error hB w hw k)
    _ = (B : ℝ)^k * ((∑ a : ZMod (auxiliarySquarePeriod B),
        if AuxiliarySquareHit B a.val then (1 : ℝ) else 0) / (auxiliarySquarePeriod B : ℝ)) := by ring
    _ ≤ (B : ℝ)^k * (2 * ∑ p ∈ auxiliaryPrimes B, 1 / (p : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (residue_squareHit_mean_bound B) (by positivity)
    _ = _ := by ring

theorem siteMoment_independent_error {B L : ℕ} {τ C : ℝ}
    (w : ℕ → ℕ → ℝ) (hw : ∀ a c, 0 ≤ w a c ∧ w a c ≤ 1) (k : ℕ) :
    |(∑ a : ZMod (auxiliarySquarePeriod B),
        (independentWeightedAmplification B L τ C w
          (coefficientPrimeSet B a.val) (coefficientPrimeSet B (a.val+1)))^k) /
            (auxiliarySquarePeriod B : ℝ) -
      independentAmplificationMoment B L τ C w k| ≤
      4*(B : ℝ)^k*∑ p ∈ auxiliaryPrimes B, 1 / (p : ℝ)^2 := by
  classical
  let F (S R : Finset ℕ) := (independentWeightedAmplification B L τ C w S R)^k
  have hF (S : Finset ℕ) (hS : S ∈ (auxiliaryPrimes B).powerset)
      (R : Finset ℕ) (hR : R ∈ (auxiliaryPrimes B).powerset) : |F S R| ≤ (B : ℝ)^k := by
    have h0 := independentWeightedAmplification_nonneg B L τ C w (fun a c => (hw a c).1) S R
    have h1 := independentWeightedAmplification_le (B := B) (L := L) (τ := τ) (C := C) w (fun a c => (hw a c).2)
      (mem_powerset.mp hS) (mem_powerset.mp hR)
    rw [abs_of_nonneg (pow_nonneg h0 k)]
    exact pow_le_pow_left₀ h0 h1 k
  have hc := consecutive_site_mean_bound (auxiliaryPrimes B) (auxiliaryPrimes_prime B)
    F (by positivity : 0 ≤ (B : ℝ)^k) hF
  have hm := consecutive_site_mean_at_multiple (auxiliaryPrimes B) (auxiliaryPrimes_prime B)
    (auxiliaryProduct_dvd_period (Subset.refl (auxiliaryPrimes B))) F
  change |(∑ a : ZMod (auxiliarySquarePeriod B),
      F (coefficientPrimeSet B a.val) (coefficientPrimeSet B (a.val+1))) /
      (auxiliarySquarePeriod B : ℝ) - _| ≤ _
  rw [show ((∑ a : ZMod (auxiliarySquarePeriod B),
      F (coefficientPrimeSet B a.val) (coefficientPrimeSet B (a.val+1))) /
      (auxiliarySquarePeriod B : ℝ)) = _ from hm]
  convert hc using 2
  unfold independentAmplificationMoment
  congr 1
  apply sum_congr rfl
  intro S _
  rw [mul_sum]
  apply sum_congr rfl
  intro R _
  dsimp [F]
  ring

theorem arithmeticMoment_independent_error {B L : ℕ} {τ C : ℝ}
    (hB : 1 < B) (w : ℕ → ℕ → ℝ) (hw : ∀ a c, 0 ≤ w a c ∧ w a c ≤ 1) (k : ℕ) :
    |arithmeticAmplificationMoment B L τ C w k - independentAmplificationMoment B L τ C w k| ≤
      6*(B : ℝ)^k*∑ p ∈ auxiliaryPrimes B, 1 / (p : ℝ)^2 := by
  have h1 := arithmeticMoment_square_error (L := L) (τ := τ) (C := C) hB w hw k
  have h2 := siteMoment_independent_error (B := B) (L := L) (τ := τ) (C := C) w hw k
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ArithmeticMomentDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem amplification_quadratic_error_bound {B : ℕ} (hB : 1 < B) :
    6*(B : ℝ)^2*(∑ p ∈ auxiliaryPrimes B, 1 / (p : ℝ)^2) ≤ 6 / (B : ℝ) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hc0 : auxiliaryCutoff B ≠ 0 := pow_ne_zero _ (by omega)
  have ht := sum_reciprocal_square_tail (auxiliaryPrimes B) hc0 (by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2)
  have hp : (B : ℝ)^3 ≤ (auxiliaryCutoff B : ℝ) := by
    simp only [auxiliaryCutoff, Nat.cast_pow]
    exact pow_le_pow_right₀ hB1 (by norm_num : 3 ≤ 1000)
  have ht' := ht.trans (one_div_le_one_div_of_le (pow_pos hB0 3) hp)
  calc
    _ ≤ 6*(B : ℝ)^2*(1 / (B : ℝ)^3) :=
      mul_le_mul_of_nonneg_left ht' (by positivity)
    _ = _ := by field_simp

theorem amplification_quadratic_error_tendsto :
    Tendsto (fun B : ℕ => 6*(B : ℝ)^2*(∑ p ∈ auxiliaryPrimes B, 1 / (p : ℝ)^2))
      atTop (nhds 0) := by
  apply squeeze_zero'
    (Eventually.of_forall (fun _ => by positivity))
    ((eventually_gt_atTop 1).mono (fun _ h => amplification_quadratic_error_bound h))
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ArithmeticSecondMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem arithmeticAmplification_moment_tendsto (B L : ℕ) (τ C : ℝ)
    (w : ℕ → ℕ → ℝ) (k : ℕ) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, (arithmeticSubsetAmplification B L τ C w n)^k) / (N : ℝ))
      atTop (nhds (arithmeticAmplificationMoment B L τ C w k)) := by
  have h := real_periodic_moment_tendsto (q := auxiliarySquarePeriod B)
    (residueAmplification B L τ C w) k
  have he : (fun N : ℕ => (∑ n ∈ range N,
      (residueAmplification B L τ C w (n : ZMod (auxiliarySquarePeriod B)))^k) / (N : ℝ)) =
      (fun N : ℕ => (∑ n ∈ range N,
        (arithmeticSubsetAmplification B L τ C w n)^k) / (N : ℝ)) := by
    funext N
    congr 1
    apply sum_congr rfl
    intro n _
    rw [residueAmplification_natCast B L n τ C w]
  rw [he] at h
  exact h

theorem arithmeticAmplification_second_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∀ (L : ℕ) (τ C : ℝ), ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (T : ℕ) (w : ℕ → ℕ → ℝ), 0 < T → (T : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * B) →
      (∀ a c, 0 ≤ w a c ∧ w a c ≤ 1) →
      (∀ a c, (a, c) ∉ amplificationCoefficientPairs B T → w a c = 0) →
      arithmeticAmplificationMoment B L τ C w 2 ≤ K := by
  intro L τ C
  obtain ⟨K, hK, hb⟩ := weightedAmplification_second_bound hFord hM L τ C
  have he := amplification_quadratic_error_tendsto.eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  refine ⟨K+1, by linarith, ?_⟩
  filter_upwards [hb, he, eventually_gt_atTop 1] with B hB hE hB1
  intro T w hT hTsize hw hsupp
  have hi : independentAmplificationMoment B L τ C w 2 ≤ K := hB T w hT hTsize hw hsupp
  have hc := arithmeticMoment_independent_error (L := L) (τ := τ) (C := C) hB1 w hw 2
  have hu := (le_abs_self _).trans (hc.trans hE)
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/WeightedFirstMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
theorem fairRegularAmplificationAt_nonneg (B L : ℕ) (τ C : ℝ) {A D : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B) :
    0 ≤ fairRegularAmplificationAt B L τ C A D := by
  unfold fairRegularAmplificationAt
  apply sum_nonneg
  intro R hR
  apply sum_nonneg
  intro Q hQ
  split_ifs
  · exact mul_nonneg
      (fairSelectedRemainingMass_nonneg (auxiliaryPrimes_prime B) hA (mem_powerset.mp hR))
      (fairSelectedRemainingMass_nonneg (auxiliaryPrimes_prime B) hD (mem_powerset.mp hQ))
  · exact le_rfl

open Classical in
theorem independentWeighted_first_identity (B L : ℕ) (τ C : ℝ) (w : ℕ → ℕ → ℝ) :
    independentAmplificationMoment B L τ C w 1 = (B : ℝ) *
      ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
        fairRegularAmplificationAt B L τ C A D * w (∏ p ∈ A, p) (∏ p ∈ D, p) := by
  let H := fun A R D Q => if RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D ∧
    RegularPrimeSet B L τ C R ∧ RegularPrimeSet B L τ C Q then w (∏ p ∈ A, p) (∏ p ∈ D, p) else 0
  have he := sitePair_first_law (auxiliaryPrimes B) H
  have he' : (∑ S ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1 / (p : ℝ)) S *
      ∑ R ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1 / (p : ℝ)) R *
        sitePairSplitAverage (auxiliaryPrimes B) S R (fun A D => H A (S \ A) D (R \ D))) =
      ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
        fairRegularAmplificationAt B L τ C A D * w (∏ p ∈ A, p) (∏ p ∈ D, p) := by
    rw [he]
    unfold fairRegularAmplificationAt
    simp only [sum_mul]
    apply sum_congr rfl
    intro A _
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro R _
    apply sum_congr rfl
    intro Q _
    dsimp only [H]
    simp only [and_assoc]
    split_ifs <;> ring
  calc
    _ = (B : ℝ) * (∑ S ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1 / (p : ℝ)) S *
        ∑ R ∈ (auxiliaryPrimes B).powerset,
          bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1 / (p : ℝ)) R *
          sitePairSplitAverage (auxiliaryPrimes B) S R (fun A D => H A (S \ A) D (R \ D))) := by
      simp only [independentAmplificationMoment, pow_one, independentWeightedAmplification, mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro R _
      dsimp only [H]
      ac_rfl
    _ = _ := congrArg (fun x : ℝ => (B : ℝ)*x) he'

open Classical in
theorem interior_mass_le_weighted_first (B L T : ℕ) (τ C : ℝ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ a c, 0 ≤ w a c)
    (hi : ∀ a c, (a,c) ∈ amplificationInteriorPairs B T → 1 ≤ w a c) :
    (B : ℝ)*fairRegularInteriorMass B L T τ C ≤ independentAmplificationMoment B L τ C w 1 := by
  rw [independentWeighted_first_identity]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
  apply sum_le_sum
  intro A hA
  apply sum_le_sum
  intro D hD
  have hn := fairRegularAmplificationAt_nonneg B L τ C (mem_powerset.mp hA) (mem_powerset.mp hD)
  by_cases hp : (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ amplificationInteriorPairs B T
  · rw [ite_eq_left hp]
    exact le_mul_of_one_le_right hn (hi _ _ hp)
  · rw [ite_eq_right hp]
    exact mul_nonneg hn (hw _ _)

theorem independentWeighted_first_lower
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T : ℕ) (w : ℕ → ℕ → ℝ), C₀ ≤ C →
        0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
        (∀ a c, 0 ≤ w a c) → (∀ a c, (a,c) ∈ amplificationInteriorPairs B T → 1 ≤ w a c) →
        d ≤ independentAmplificationMoment B L τ C w 1 := by
  obtain ⟨d,hd,hl⟩ := interior_regular_first_lower hFord hSD hM hMP
  refine ⟨d,hd,?_⟩
  intro L τ hL hτ
  obtain ⟨C₀,hC₀,hb⟩ := hl L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [hb] with B hB
  intro C T w hC hT hTsize hw hi
  exact (hB C T hC hT hTsize).trans (interior_mass_le_weighted_first B L T τ C w hw hi)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ArithmeticFirstMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem arithmeticWeighted_first_lower
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T : ℕ) (w : ℕ → ℕ → ℝ), C₀ ≤ C →
        0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
        (∀ a c, 0 ≤ w a c ∧ w a c ≤ 1) →
        (∀ a c, (a,c) ∈ amplificationInteriorPairs B T → 1 ≤ w a c) →
        d ≤ arithmeticAmplificationMoment B L τ C w 1 := by
  obtain ⟨d,hd,hfirst⟩ := independentWeighted_first_lower hFord hSD hM hMP
  refine ⟨d/2, by positivity, ?_⟩
  intro L τ hL hτ
  obtain ⟨C₀,hC₀,hb⟩ := hfirst L τ hL hτ
  have he := amplification_quadratic_error_tendsto.eventually
    (eventually_le_nhds (by positivity : (0 : ℝ) < d/2))
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [hb,he,eventually_gt_atTop 1] with B hB hE hB1
  intro C T w hC hT hTsize hw hi
  have hpos := hB C T w hC hT hTsize (fun a c => (hw a c).1) hi
  have herr := arithmeticMoment_independent_error (L := L) (τ := τ) (C := C) hB1 w hw 1
  have hBN : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hpow : (B : ℝ) ≤ (B : ℝ)^2 := by nlinarith
  have htail : 0 ≤ ∑ p ∈ auxiliaryPrimes B, 1 / (p : ℝ)^2 := by positivity
  have hcompare : 6*(B : ℝ)^1*(∑ p ∈ auxiliaryPrimes B, 1 / (p : ℝ)^2) ≤
      6*(B : ℝ)^2*(∑ p ∈ auxiliaryPrimes B, 1 / (p : ℝ)^2) := by
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) htail
  have habs := herr.trans (hcompare.trans hE)
  have hl := neg_le_abs (arithmeticAmplificationMoment B L τ C w 1 -
    independentAmplificationMoment B L τ C w 1)
  linarith

end JointDickman

end OAI

end
