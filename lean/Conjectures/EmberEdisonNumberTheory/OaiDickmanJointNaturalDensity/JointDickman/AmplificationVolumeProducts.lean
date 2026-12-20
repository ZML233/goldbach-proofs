import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LowAdditionGeometry
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.QuotientSiteUnion
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PeriodicNonnegative
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SampledSiteResponse
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TotientProductTruncation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticAmplificationBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
noncomputable def arithmeticSiteWeight (B L : ℕ) (τ C : ℝ) (n : ℕ) : ℝ :=
  ∑ A ∈ (auxiliaryPrimes B).powerset,
    if (∏ p ∈ A, p) ∣ n then
      regularCoefficientWeight B L τ C (∏ p ∈ A, p) *
        regularResidueWeight B L τ C (coefficientPrimeSet B (n / (∏ p ∈ A, p)))
    else 0

open Classical in
theorem arithmeticSiteWeight_nonneg (B L n : ℕ) (τ C : ℝ) :
    0 ≤ arithmeticSiteWeight B L τ C n := by
  apply sum_nonneg
  intro A _
  split_ifs
  · exact mul_nonneg (regularCoefficientWeight_nonneg ..) (regularResidueWeight_nonneg ..)
  · exact le_rfl

open Classical in
theorem arithmeticSiteWeight_le {B L n : ℕ} (τ C : ℝ) (hB : 1 < B) :
    arithmeticSiteWeight B L τ C n ≤ B := by
  let S := coefficientPrimeSet B n
  have hS : S ⊆ auxiliaryPrimes B := filter_subset _ _
  have hf : (auxiliaryPrimes B).powerset.filter (fun A => A ⊆ S) = S.powerset := by
    ext A
    simp only [mem_filter, mem_powerset]
    exact and_iff_right_of_imp (fun h => h.trans hS)
  calc
    _ ≤ ∑ A ∈ (auxiliaryPrimes B).powerset,
        if A ⊆ S then (B : ℝ) * (1 / 2 : ℝ)^S.card else 0 := by
      apply sum_le_sum
      intro A hA
      have hAP := mem_powerset.mp hA
      have he : A ⊆ S ↔ (∏ p ∈ A, p) ∣ n := (primeProduct_dvd_site_iff hAP).symm
      simp only [he]
      split_ifs with ha
      · exact arithmetic_split_weight_le hB hAP ha
      · exact le_rfl
    _ = (2 : ℝ)^S.card * ((B : ℝ) * (1 / 2 : ℝ)^S.card) := by
      rw [← sum_filter, hf]
      simp
    _ = B := by
      calc
        _ = (B : ℝ) * ((2 : ℝ) * (1 / 2))^S.card := by rw [mul_pow]; ring
        _ = _ := by norm_num

open Classical in
theorem arithmeticSubsetAmplification_nonneg (B L n : ℕ) (τ C : ℝ)
    (w : ℕ → ℕ → ℝ) (hw : ∀ a c, 0 ≤ w a c) :
    0 ≤ arithmeticSubsetAmplification B L τ C w n := by
  unfold arithmeticSubsetAmplification
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro A _
  apply sum_nonneg
  intro D _
  split_ifs
  · exact mul_nonneg (mul_nonneg
      (mul_nonneg (regularCoefficientWeight_nonneg ..) (regularResidueWeight_nonneg ..))
      (mul_nonneg (regularCoefficientWeight_nonneg ..) (regularResidueWeight_nonneg ..))) (hw _ _)
  · exact le_rfl

open Classical in
theorem arithmeticSubsetAmplification_le {B L n : ℕ} (τ C : ℝ)
    (hB : 1 < B) (w : ℕ → ℕ → ℝ) (hw : ∀ a c, w a c ≤ 1) :
    arithmeticSubsetAmplification B L τ C w n ≤ B := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hs := arithmeticSiteWeight_nonneg B L n τ C
  have ht := arithmeticSiteWeight_nonneg B L (n + 1) τ C
  calc
    _ ≤ (1 / (B : ℝ)) * (arithmeticSiteWeight B L τ C n *
        arithmeticSiteWeight B L τ C (n + 1)) := by
      unfold arithmeticSubsetAmplification arithmeticSiteWeight
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sum_mul]
      simp only [mul_sum]
      apply sum_le_sum
      intro A _
      apply sum_le_sum
      intro D _
      split_ifs
      · exact mul_le_of_le_one_right (mul_nonneg
          (mul_nonneg (regularCoefficientWeight_nonneg ..) (regularResidueWeight_nonneg ..))
          (mul_nonneg (regularCoefficientWeight_nonneg ..) (regularResidueWeight_nonneg ..)))
          (hw _ _)
      all_goals simp_all only [and_self, and_true, and_false, mul_zero, zero_mul, not_true_eq_false, le_refl]
    _ ≤ (1 / (B : ℝ)) * ((B : ℝ) * B) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (arithmeticSiteWeight_le τ C hB) (arithmeticSiteWeight_le τ C hB)
          ht hB0.le) (by positivity)
    _ = B := by field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticPeriod.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def auxiliarySquarePeriod (B : ℕ) : ℕ :=
  (∏ p ∈ auxiliaryPrimes B, p)^2

theorem auxiliarySquarePeriod_pos (B : ℕ) : 0 < auxiliarySquarePeriod B := by
  unfold auxiliarySquarePeriod
  exact pow_pos (prod_pos (fun p hp => (auxiliaryPrimes_prime B p hp).pos)) _

instance (B : ℕ) : NeZero (auxiliarySquarePeriod B) :=
  ⟨(auxiliarySquarePeriod_pos B).ne'⟩

theorem auxiliaryProduct_dvd_period {B : ℕ} {A : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) : (∏ p ∈ A, p) ∣ auxiliarySquarePeriod B := by
  exact (prod_dvd_prod_of_subset A (auxiliaryPrimes B) id hA).trans (dvd_pow_self _ (by omega))

theorem auxiliaryProduct_mul_prime_dvd_period {B p : ℕ} {A : Finset ℕ}
    (hp : p ∈ auxiliaryPrimes B) (hA : A ⊆ auxiliaryPrimes B) :
    (∏ p ∈ A, p) * p ∣ auxiliarySquarePeriod B := by
  unfold auxiliarySquarePeriod
  rw [pow_two]
  exact Nat.mul_dvd_mul (prod_dvd_prod_of_subset A (auxiliaryPrimes B) id hA)
    (dvd_prod_of_mem id hp)

theorem coefficientPrimeSet_quotient_modEq {B n m : ℕ} {A : Finset ℕ}
    (h : n ≡ m [MOD auxiliarySquarePeriod B]) (hA : A ⊆ auxiliaryPrimes B)
    (ha : (∏ p ∈ A, p) ∣ n) (hb : (∏ p ∈ A, p) ∣ m) :
    coefficientPrimeSet B (n / (∏ p ∈ A, p)) =
      coefficientPrimeSet B (m / (∏ p ∈ A, p)) := by
  ext p
  simp only [coefficientPrimeSet, mem_filter]
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨hp, (Nat.dvd_div_iff_mul_dvd hb).mpr ?_⟩
    exact (h.dvd_iff (auxiliaryProduct_mul_prime_dvd_period hp hA)).mp
      ((Nat.dvd_div_iff_mul_dvd ha).mp hn)
  · rintro ⟨hp, hm⟩
    refine ⟨hp, (Nat.dvd_div_iff_mul_dvd ha).mpr ?_⟩
    exact (h.dvd_iff (auxiliaryProduct_mul_prime_dvd_period hp hA)).mpr
      ((Nat.dvd_div_iff_mul_dvd hb).mp hm)

open Classical in
theorem arithmeticSubsetAmplification_modEq {B L n m : ℕ} (τ C : ℝ)
    (w : ℕ → ℕ → ℝ) (h : n ≡ m [MOD auxiliarySquarePeriod B]) :
    arithmeticSubsetAmplification B L τ C w n =
      arithmeticSubsetAmplification B L τ C w m := by
  unfold arithmeticSubsetAmplification
  congr 1
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro D hD
  have hAP := mem_powerset.mp hA
  have hDP := mem_powerset.mp hD
  have ha := h.dvd_iff (auxiliaryProduct_dvd_period hAP)
  have hd := (h.add_right 1).dvd_iff (auxiliaryProduct_dvd_period hDP)
  by_cases hn : (∏ p ∈ A, p) ∣ n ∧ (∏ p ∈ D, p) ∣ n + 1
  · have hm := And.intro (ha.mp hn.1) (hd.mp hn.2)
    rw [ite_eq_left hn, ite_eq_left hm,
      coefficientPrimeSet_quotient_modEq h hAP hn.1 hm.1,
      coefficientPrimeSet_quotient_modEq (h.add_right 1) hDP hn.2 hm.2]
  · have hm : ¬ ((∏ p ∈ A, p) ∣ m ∧ (∏ p ∈ D, p) ∣ m + 1) :=
      fun hm => hn ⟨ha.mpr hm.1, hd.mpr hm.2⟩
    rw [ite_eq_right hn, ite_eq_right hm]

open Classical in
noncomputable def residueAmplification (B L : ℕ) (τ C : ℝ) (w : ℕ → ℕ → ℝ)
    (a : ZMod (auxiliarySquarePeriod B)) : ℝ :=
  arithmeticSubsetAmplification B L τ C w a.val

theorem residueAmplification_natCast (B L n : ℕ) (τ C : ℝ) (w : ℕ → ℕ → ℝ) :
    residueAmplification B L τ C w n = arithmeticSubsetAmplification B L τ C w n := by
  unfold residueAmplification
  rw [ZMod.val_natCast]
  exact arithmeticSubsetAmplification_modEq τ C w (Nat.mod_modEq _ _)

theorem arithmeticAmplification_mean_tendsto (B L : ℕ) (τ C : ℝ) (w : ℕ → ℕ → ℝ) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, arithmeticSubsetAmplification B L τ C w n) / (N : ℝ))
      Filter.atTop (nhds ((∑ a : ZMod (auxiliarySquarePeriod B),
        residueAmplification B L τ C w a) / (auxiliarySquarePeriod B : ℝ))) := by
  have h := periodicAverage_tendsto (fun a => (residueAmplification B L τ C w a : ℂ))
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h
  simpa only [Function.comp_def, periodicAverage, residueMean, residueAmplification_natCast,
    Complex.div_natCast_re, Complex.re_sum, Complex.ofReal_re] using hr

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticSquareHits.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
def AuxiliarySquareHit (B n : ℕ) : Prop :=
  ∃ p ∈ auxiliaryPrimes B, p^2 ∣ n ∨ p^2 ∣ n+1

theorem auxiliarySquare_dvd_period {B p : ℕ} (hp : p ∈ auxiliaryPrimes B) :
    p^2 ∣ auxiliarySquarePeriod B := by
  unfold auxiliarySquarePeriod
  exact pow_dvd_pow_of_dvd (dvd_prod_of_mem id hp) 2

open Classical in
theorem residue_square_divisor_mean {B p : ℕ} (hp : p ∈ auxiliaryPrimes B) (k : ℕ) :
    (∑ a : ZMod (auxiliarySquarePeriod B),
      if p^2 ∣ a.val+k then (1 : ℝ) else 0) / (auxiliarySquarePeriod B : ℝ) =
        1 / (p : ℝ)^2 := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ (auxiliaryPrimes_prime B p hp).ne_zero⟩
  have h := residue_quotient_mean (auxiliarySquare_dvd_period hp)
    (fun r : ZMod (p^2) => if r = -(k : ZMod (p^2)) then (1 : ℝ) else 0)
  have he (n : ℕ) :
      (if (n : ZMod (p^2)) = -(k : ZMod (p^2)) then (1 : ℝ) else 0) =
        if p^2 ∣ n+k then 1 else 0 := by
    congr 1
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add, add_eq_zero_iff_eq_neg]
  simp only [he, sum_ite_eq', mem_univ, ite_true, Nat.cast_pow] at h
  exact h

open Classical in
theorem squareHit_indicator_le (B n : ℕ) :
    (if AuxiliarySquareHit B n then (1 : ℝ) else 0) ≤
      ∑ p ∈ auxiliaryPrimes B,
        ((if p^2 ∣ n then (1 : ℝ) else 0) + (if p^2 ∣ n+1 then (1 : ℝ) else 0)) := by
  have hn (p : ℕ) : 0 ≤ (if p^2 ∣ n then (1 : ℝ) else 0) +
      (if p^2 ∣ n+1 then (1 : ℝ) else 0) := by positivity
  by_cases h : AuxiliarySquareHit B n
  · rw [ite_eq_left h]
    obtain ⟨p, hp, hd⟩ := h
    have ht : (1 : ℝ) ≤ (if p^2 ∣ n then (1 : ℝ) else 0) +
        (if p^2 ∣ n+1 then (1 : ℝ) else 0) := by
      rcases hd with hd | hd <;> simp only [hd, ite_true] <;> split_ifs <;> norm_num
    exact ht.trans (single_le_sum (fun p _ => hn p) hp)
  · rw [ite_eq_right h]
    exact sum_nonneg (fun p _ => hn p)

open Classical in
theorem residue_squareHit_mean_bound (B : ℕ) :
    (∑ a : ZMod (auxiliarySquarePeriod B),
      if AuxiliarySquareHit B a.val then (1 : ℝ) else 0) / (auxiliarySquarePeriod B : ℝ) ≤
        2 * ∑ p ∈ auxiliaryPrimes B, 1 / (p : ℝ)^2 := by
  calc
    _ ≤ (∑ a : ZMod (auxiliarySquarePeriod B), ∑ p ∈ auxiliaryPrimes B,
        ((if p^2 ∣ a.val then (1 : ℝ) else 0) +
          (if p^2 ∣ a.val+1 then (1 : ℝ) else 0))) / (auxiliarySquarePeriod B : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum (fun a _ => squareHit_indicator_le B a.val))
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [sum_comm, sum_div]
      simp_rw [sum_add_distrib, add_div]
      have h0 (p : ℕ) (hp : p ∈ auxiliaryPrimes B) := residue_square_divisor_mean hp 0
      simp only [add_zero] at h0
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [h0 p hp, residue_square_divisor_mean hp 1]
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticModelError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem independentWeightedAmplification_le {B L : ℕ} {τ C : ℝ}
    (w : ℕ → ℕ → ℝ) (hw : ∀ a c, w a c ≤ 1) {S R : Finset ℕ}
    (hS : S ⊆ auxiliaryPrimes B) (hR : R ⊆ auxiliaryPrimes B) :
    independentWeightedAmplification B L τ C w S R ≤ B := by
  have hh := sitePairSplitAverage_mono (auxiliaryPrimes B) S R
    (fun A D => if RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D ∧
      RegularPrimeSet B L τ C (S \ A) ∧ RegularPrimeSet B L τ C (R \ D)
      then w (∏ p ∈ A, p) (∏ p ∈ D, p) else 0)
    (fun _ _ => 1) (by intros; split_ifs; exact hw _ _; norm_num)
  rw [sitePairSplitAverage_const_one hS hR] at hh
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg B)).trans_eq (mul_one _)

open Classical in
theorem arithmetic_model_power_error {B L n : ℕ} {τ C : ℝ}
    (hB : 1 < B) (w : ℕ → ℕ → ℝ) (hw : ∀ a c, 0 ≤ w a c ∧ w a c ≤ 1) (k : ℕ) :
    |(arithmeticSubsetAmplification B L τ C w n)^k -
      (independentWeightedAmplification B L τ C w
        (coefficientPrimeSet B n) (coefficientPrimeSet B (n+1)))^k| ≤
      (B : ℝ)^k * (if AuxiliarySquareHit B n then 1 else 0) := by
  by_cases h : AuxiliarySquareHit B n
  · rw [ite_eq_left h, mul_one]
    have ha0 := arithmeticSubsetAmplification_nonneg B L n τ C w (fun a c => (hw a c).1)
    have ha1 := arithmeticSubsetAmplification_le (L := L) τ C hB w (fun a c => (hw a c).2) (n := n)
    have hb0 := independentWeightedAmplification_nonneg B L τ C w (fun a c => (hw a c).1)
      (coefficientPrimeSet B n) (coefficientPrimeSet B (n+1))
    have hb1 := independentWeightedAmplification_le (B := B) (L := L) (τ := τ) (C := C) w (fun a c => (hw a c).2)
      (S := coefficientPrimeSet B n) (R := coefficientPrimeSet B (n+1))
      (filter_subset _ _) (filter_subset _ _)
    have ha := pow_le_pow_left₀ ha0 ha1 k
    have hb := pow_le_pow_left₀ hb0 hb1 k
    have ha' := pow_nonneg ha0 k
    have hb' := pow_nonneg hb0 k
    rw [abs_le]
    constructor <;> linarith
  · have hn : ∀ p ∈ auxiliaryPrimes B, ¬p^2 ∣ n :=
      fun p hp hd => h ⟨p, hp, Or.inl hd⟩
    have hn' : ∀ p ∈ auxiliaryPrimes B, ¬p^2 ∣ n+1 :=
      fun p hp hd => h ⟨p, hp, Or.inr hd⟩
    rw [arithmeticSubsetAmplification_eq_model hB w hn hn', sub_self, abs_zero,
      ite_eq_right h, mul_zero]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationVolumeProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def baseArithmeticResidueWeight (B n : ℕ) : ℝ :=
  residueBaseWeight B (coefficientPrimeSet B n)

noncomputable def baseArithmeticResidueMean (B : ℕ) : ℝ :=
  auxiliaryRatio B ^ (1/2 : ℝ) * primeNormalizer (auxiliaryPrimes B) (1/2)

theorem baseArithmeticResidueWeight_product (B n : ℕ) :
    baseArithmeticResidueWeight B n = auxiliaryRatio B ^ (1/2 : ℝ) *
      ∏ p ∈ auxiliaryPrimes B, if p ∣ n then (1/2 : ℝ) else 1 := by
  unfold baseArithmeticResidueWeight residueBaseWeight coefficientPrimeSet
  rw [← prod_const, prod_filter]

theorem baseArithmeticResidueWeight_mean (B : ℕ) :
    (∑ a : ZMod (auxiliarySquarePeriod B), baseArithmeticResidueWeight B a.val) /
      (auxiliarySquarePeriod B : ℝ) = baseArithmeticResidueMean B := by
  have hd : (∏ p ∈ auxiliaryPrimes B, p) ∣ auxiliarySquarePeriod B := by
    unfold auxiliarySquarePeriod
    exact dvd_pow_self _ (by norm_num : 2 ≠ 0)
  have h := residue_divisor_product_mean (auxiliaryPrimes B) (auxiliaryPrimes_prime B) hd
    (fun _ => (-1/2 : ℝ))
  simp only [show (1 : ℝ) + -1/2 = 1/2 by norm_num] at h
  simp_rw [baseArithmeticResidueWeight_product]
  rw [← mul_sum, mul_div_assoc, h]
  unfold baseArithmeticResidueMean primeNormalizer
  congr 1
  apply prod_congr rfl
  intro p _
  ring

theorem coefficient_harmonic_product (B : ℕ) :
    (∑ D ∈ (auxiliaryPrimes B).powerset,
      coefficientWeight B (∏ p ∈ D, p) / (∏ p ∈ D, (p : ℝ))) =
      coefficientScale B * ∏ p ∈ auxiliaryPrimes B, (1 + (1/2 : ℝ)/p) := by
  rw [prod_one_add, mul_sum]
  apply sum_congr rfl
  intro D hD
  rw [coefficientWeight_primeProduct (mem_powerset.mp hD)]
  simp only [residueBaseWeight, coefficientScale, prod_div_distrib, prod_const, one_div]
  ring


theorem coefficient_harmonic_mul_residueMean_le {B : ℕ} (hB : 1 < B) :
    (∑ D ∈ (auxiliaryPrimes B).powerset,
      coefficientWeight B (∏ p ∈ D, p) / (∏ p ∈ D, (p : ℝ))) *
      baseArithmeticResidueMean B ≤ B := by
  rw [coefficient_harmonic_product, baseArithmeticResidueMean]
  have he : (coefficientScale B * ∏ p ∈ auxiliaryPrimes B, (1+(1/2 : ℝ)/p)) *
      (auxiliaryRatio B^(1/2 : ℝ) * primeNormalizer (auxiliaryPrimes B) (1/2)) =
      (B : ℝ) * ∏ p ∈ auxiliaryPrimes B, (1 - ((1/2 : ℝ)/p)^2) := by
    rw [mul_mul_mul_comm, coefficientScale_mul_sqrt_ratio hB]
    unfold primeNormalizer
    rw [← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro p _
    ring
  rw [he]
  apply mul_le_of_le_one_right (Nat.cast_nonneg B)
  apply prod_le_one₀
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hd : (1/2 : ℝ)/p ≤ 1 := (div_le_one hp0).mpr (by linarith)
    have hn : 0 ≤ (1/2 : ℝ)/p := by positivity
    nlinarith
  · intro p _
    exact sub_le_self _ (sq_nonneg _)

end JointDickman

end OAI

end
