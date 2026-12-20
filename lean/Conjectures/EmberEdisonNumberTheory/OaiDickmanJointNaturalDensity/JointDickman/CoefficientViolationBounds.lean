import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedCountTail
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FiniteProductTail

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientCountIndicators.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

def coefficientForm (k : Fin 3) (j b c : ℕ) : ℕ := ![b, c, b + j * c] k

theorem tripleCoefficientWeight_nonneg (B j b c : ℕ) : 0 ≤ tripleCoefficientWeight B j b c :=
  mul_nonneg (mul_nonneg (coefficientWeight_nonneg _ _) (coefficientWeight_nonneg _ _)) (coefficientWeight_nonneg _ _)

theorem tripleCoefficientWeight_eq_zero {k : Fin 3} {B j b c : ℕ}
    (h : coefficientForm k j b c = 0) : tripleCoefficientWeight B j b c = 0 := by
  fin_cases k <;> simp [coefficientForm] at h <;> simp [tripleCoefficientWeight, h]

open Classical in
theorem prefix_upper_indicator_le {B j b c : ℕ} (k : Fin 3) (g τ s : ℝ) (hs : 0 < s) :
    (if (g / 2 + τ) * auxiliaryLogLength B <
      ((primePrefix B g (coefficientPrimeSet B (coefficientForm k j b c))).card : ℝ)
      then tripleCoefficientWeight B j b c else 0) ≤
    (if s * ((g / 2 + τ) * auxiliaryLogLength B) ≤
      s * triplePrimeCount k (primePrefix B g (auxiliaryPrimes B)) j b c
      then tripleCoefficientWeight B j b c else 0) := by
  by_cases hn : coefficientForm k j b c = 0
  · simp only [tripleCoefficientWeight_eq_zero hn, ite_self, le_refl]
  · have hcount := coefficient_prefix_count (B := B) hn g
    by_cases hbad : (g / 2 + τ) * auxiliaryLogLength B <
        ((primePrefix B g (coefficientPrimeSet B (coefficientForm k j b c))).card : ℝ)
    · have hm : s * ((g / 2 + τ) * auxiliaryLogLength B) ≤
          s * triplePrimeCount k (primePrefix B g (auxiliaryPrimes B)) j b c := by
        change _ ≤ s * (primeDivisorCount (primePrefix B g (auxiliaryPrimes B)) (coefficientForm k j b c) : ℝ)
        rw [← hcount]
        exact mul_le_mul_of_nonneg_left hbad.le hs.le
      simp only [ite_eq_left hbad, ite_eq_left hm, le_refl]
    · rw [ite_eq_right hbad]
      split_ifs
      · exact tripleCoefficientWeight_nonneg _ _ _ _
      · rfl

open Classical in
theorem prefix_lower_indicator_le {B j b c : ℕ} (k : Fin 3) (g τ s : ℝ) (hs : 0 < s) :
    (if ((primePrefix B g (coefficientPrimeSet B (coefficientForm k j b c))).card : ℝ) <
      (g / 2 - τ) * auxiliaryLogLength B then tripleCoefficientWeight B j b c else 0) ≤
    (if (-s) * ((g / 2 - τ) * auxiliaryLogLength B) ≤
      (-s) * triplePrimeCount k (primePrefix B g (auxiliaryPrimes B)) j b c
      then tripleCoefficientWeight B j b c else 0) := by
  by_cases hn : coefficientForm k j b c = 0
  · simp only [tripleCoefficientWeight_eq_zero hn, ite_self, le_refl]
  · have hcount := coefficient_prefix_count (B := B) hn g
    by_cases hbad : ((primePrefix B g (coefficientPrimeSet B (coefficientForm k j b c))).card : ℝ) <
        (g / 2 - τ) * auxiliaryLogLength B
    · have hm : (-s) * ((g / 2 - τ) * auxiliaryLogLength B) ≤
          (-s) * triplePrimeCount k (primePrefix B g (auxiliaryPrimes B)) j b c := by
        change _ ≤ (-s) * (primeDivisorCount (primePrefix B g (auxiliaryPrimes B)) (coefficientForm k j b c) : ℝ)
        rw [← hcount]
        exact mul_le_mul_of_nonpos_left hbad.le (by linarith)
      simp only [ite_eq_left hbad, ite_eq_left hm, le_refl]
    · rw [ite_eq_right hbad]
      split_ifs
      · exact tripleCoefficientWeight_nonneg _ _ _ _
      · rfl

open Classical in
theorem tail_indicator_le {B j b c i : ℕ} (k : Fin 3) (C : ℝ) :
    (if (((coefficientPrimeSet B (coefficientForm k j b c)).filter
        (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card : ℝ) <
      (2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C
      then tripleCoefficientWeight B j b c else 0) ≤
    (if (-(1 / 10 : ℝ)) * ((2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C) ≤
      (-(1 / 10 : ℝ)) * triplePrimeCount k
        ((auxiliaryPrimes B).filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)) j b c
      then tripleCoefficientWeight B j b c else 0) := by
  by_cases hn : coefficientForm k j b c = 0
  · simp only [tripleCoefficientWeight_eq_zero hn, ite_self, le_refl]
  · have hcount := coefficient_tail_count (B := B) hn (primeTailEndpoint B i)
    by_cases hbad : (((coefficientPrimeSet B (coefficientForm k j b c)).filter
        (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card : ℝ) <
        (2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C
    · have hm : (-(1 / 10 : ℝ)) * ((2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C) ≤
          (-(1 / 10 : ℝ)) * triplePrimeCount k
            ((auxiliaryPrimes B).filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)) j b c := by
        change _ ≤ (-(1 / 10 : ℝ)) * (primeDivisorCount
          ((auxiliaryPrimes B).filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)) (coefficientForm k j b c) : ℝ)
        rw [← hcount]
        exact mul_le_mul_of_nonpos_left hbad.le (by norm_num)
      simp only [ite_eq_left hbad, ite_eq_left hm, le_refl]
    · rw [ite_eq_right hbad]
      split_ifs
      · exact tripleCoefficientWeight_nonneg _ _ _ _
      · rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientViolationBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def coefficientRectangleRemainder (B Z l₁ r₁ l₂ r₂ : ℕ) : ℝ :=
  coefficientScale B ^ 3 *
    (2 * (((r₁ : ℝ) - l₁) + ((r₂ : ℝ) - l₂) + 2 * Z) * (Z + 1 : ℝ) * (Z : ℝ) ^ 3)

theorem coefficientRectangleRemainder_nonneg (B Z l₁ r₁ l₂ r₂ : ℕ)
    (hI : l₁ ≤ r₁) (hJ : l₂ ≤ r₂) : 0 ≤ coefficientRectangleRemainder B Z l₁ r₁ l₂ r₂ := by
  have hI' : (0 : ℝ) ≤ (r₁ : ℝ) - l₁ := sub_nonneg.mpr (by exact_mod_cast hI)
  have hJ' : (0 : ℝ) ≤ (r₂ : ℝ) - l₂ := sub_nonneg.mpr (by exact_mod_cast hJ)
  unfold coefficientRectangleRemainder
  have hs := coefficientScale_nonneg B
  positivity

theorem coefficient_prefix_pair_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B j l₁ r₁ l₂ r₂ : ℕ,
      1 < B → 2 ≤ sieveCutoff (δ / 8) B → auxiliaryCutoff B ≤ sieveCutoff (δ / 8) B →
      (δ / 16) * B ≤ Real.log (sieveCutoff (δ / 8) B) → j ≠ 0 → l₁ ≤ r₁ → l₂ ≤ r₂ →
      ∀ (k : Fin 3) (g τ s : ℝ), 0 < s → Real.exp s ≤ 2 → Real.exp (-s) ≤ 2 →
      (∑ b ∈ Ico l₁ r₁, ∑ d ∈ Ico l₂ r₂,
        ((if ((primePrefix B g (coefficientPrimeSet B (coefficientForm k j b d))).card : ℝ) <
          (g / 2 - τ) * auxiliaryLogLength B then tripleCoefficientWeight B j b d else 0) +
        (if (g / 2 + τ) * auxiliaryLogLength B <
          ((primePrefix B g (coefficientPrimeSet B (coefficientForm k j b d))).card : ℝ)
          then tripleCoefficientWeight B j b d else 0))) ≤
      C * ((r₁ : ℝ) - l₁) * ((r₂ : ℝ) - l₂) * singularFactor 24 j *
        (prefixLowerFactor B (δ / 8) g τ s + prefixUpperFactor B (δ / 8) g τ s) +
      (Real.exp (s * ((g / 2 - τ) * auxiliaryLogLength B)) +
        Real.exp (-s * ((g / 2 + τ) * auxiliaryLogLength B))) *
          coefficientRectangleRemainder B (sieveCutoff (δ / 8) B) l₁ r₁ l₂ r₂ := by
  classical
  obtain ⟨C, hC, hb⟩ := coefficient_form_count_tail hFord hM (by linarith : 0 < δ / 16)
  refine ⟨C, hC, ?_⟩
  intro B j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k g τ s hs he hen
  have hlo := hb B (sieveCutoff (δ / 8) B) j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k
    (primePrefix B g (auxiliaryPrimes B)) (-s) ((g / 2 - τ) * auxiliaryLogLength B) hen
  have hup := hb B (sieveCutoff (δ / 8) B) j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k
    (primePrefix B g (auxiliaryPrimes B)) s ((g / 2 + τ) * auxiliaryLogLength B) he
  have hlow := (sum_le_sum (fun b _ => sum_le_sum (fun d _ => prefix_lower_indicator_le (B := B) (j := j) (b := b) (c := d) k g τ s hs))).trans hlo
  have hupp := (sum_le_sum (fun b _ => sum_le_sum (fun d _ => prefix_upper_indicator_le (B := B) (j := j) (b := b) (c := d) k g τ s hs))).trans hup
  simp only [neg_neg, mul_assoc] at hlow hupp
  simp only [sum_add_distrib]
  have h := add_le_add hlow hupp
  convert h using 1
  simp only [prefixLowerFactor, prefixUpperFactor, coefficientRectangleRemainder, mul_assoc]
  ring

theorem coefficient_tail_violation_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B j l₁ r₁ l₂ r₂ : ℕ,
      1 < B → 2 ≤ sieveCutoff (δ / 8) B → auxiliaryCutoff B ≤ sieveCutoff (δ / 8) B →
      (δ / 16) * B ≤ Real.log (sieveCutoff (δ / 8) B) → j ≠ 0 → l₁ ≤ r₁ → l₂ ≤ r₂ →
      ∀ (k : Fin 3) (i : ℕ) (C₀ : ℝ),
      (∑ b ∈ Ico l₁ r₁, ∑ d ∈ Ico l₂ r₂,
        if (((coefficientPrimeSet B (coefficientForm k j b d)).filter
          (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card : ℝ) <
            (2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C₀
          then tripleCoefficientWeight B j b d else 0) ≤
      C * ((r₁ : ℝ) - l₁) * ((r₂ : ℝ) - l₂) * singularFactor 24 j * tailChernoffFactor B i (δ / 8) C₀ +
      Real.exp ((1 / 10 : ℝ) * ((2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C₀)) *
        coefficientRectangleRemainder B (sieveCutoff (δ / 8) B) l₁ r₁ l₂ r₂ := by
  classical
  obtain ⟨C, hC, hb⟩ := coefficient_form_count_tail hFord hM (by linarith : 0 < δ / 16)
  refine ⟨C, hC, ?_⟩
  intro B j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k i C₀
  have hen : Real.exp (-(1 / 10 : ℝ)) ≤ 2 := by
    calc
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 2 := by norm_num
  have h := hb B (sieveCutoff (δ / 8) B) j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k
    ((auxiliaryPrimes B).filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)) (-(1 / 10 : ℝ))
    ((2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C₀) hen
  have hh := (sum_le_sum (fun b _ => sum_le_sum (fun d _ => tail_indicator_le (B := B) (j := j) (b := b) (c := d) k C₀))).trans h
  simpa only [tailChernoffFactor, coefficientRectangleRemainder, neg_neg, mul_assoc] using hh

end JointDickman

end OAI

end
