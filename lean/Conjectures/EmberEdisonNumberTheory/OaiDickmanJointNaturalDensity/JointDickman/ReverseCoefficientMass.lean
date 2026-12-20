import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeAgreementZeroDistance
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientTripleBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RegularPrefixChoices

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/TiltedCoefficientTriple.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem tilted_coefficient_triple_le_sieved (B Z j b c : ℕ)
    (Q₁ Q₂ Q₃ : Finset ℕ) {s₁ s₂ s₃ : ℝ}
    (h₁ : Real.exp s₁ ≤ 2) (h₂ : Real.exp s₂ ≤ 2) (h₃ : Real.exp s₃ ≤ 2) :
    tiltedCoefficientWeight B Q₁ s₁ b * tiltedCoefficientWeight B Q₂ s₂ c *
      tiltedCoefficientWeight B Q₃ s₃ (b + j * c) ≤
    coefficientScale B ^ 3 * mixedThreeFormSieveWeight (sievePrimes Z)
      (tiltedSieveTheta (auxiliaryCutoff B) Q₁ s₁)
      (tiltedSieveTheta (auxiliaryCutoff B) Q₂ s₂)
      (tiltedSieveTheta (auxiliaryCutoff B) Q₃ s₃) j b c := by
  have h := mul_le_mul
    (mul_le_mul (tiltedCoefficientWeight_le_sieved B Z Q₁ h₁ b)
      (tiltedCoefficientWeight_le_sieved B Z Q₂ h₂ c)
      (tiltedCoefficientWeight_nonneg B Q₂ s₂ c)
      (mul_nonneg (coefficientScale_nonneg B) (prod_nonneg (fun p _ =>
        residueWeight_nonneg _ _ (tiltedSieveTheta_bounds _ Q₁ h₁ p).1))))
    (tiltedCoefficientWeight_le_sieved B Z Q₃ h₃ (b + j * c))
    (tiltedCoefficientWeight_nonneg B Q₃ s₃ (b + j * c))
    (mul_nonneg
      (mul_nonneg (coefficientScale_nonneg B) (prod_nonneg (fun p _ =>
        residueWeight_nonneg _ _ (tiltedSieveTheta_bounds _ Q₁ h₁ p).1)))
      (mul_nonneg (coefficientScale_nonneg B) (prod_nonneg (fun p _ =>
        residueWeight_nonneg _ _ (tiltedSieveTheta_bounds _ Q₂ h₂ p).1))))
  apply h.trans_eq
  simp only [mixedThreeFormSieveWeight, Nat.cast_add, Nat.cast_mul, prod_mul_distrib]
  ring

theorem tilted_density_normalization
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ B Z : ℕ, 1 < B → auxiliaryCutoff B ≤ Z → δ * B ≤ Real.log Z →
      ∀ (Q₁ Q₂ Q₃ : Finset ℕ) (s₁ s₂ s₃ : ℝ),
      Real.exp s₁ ≤ 2 → Real.exp s₂ ≤ 2 → Real.exp s₃ ≤ 2 →
      coefficientScale B ^ 3 * (tiltedSieveDensity (auxiliaryCutoff B) Z Q₁ s₁ *
        tiltedSieveDensity (auxiliaryCutoff B) Z Q₂ s₂ * tiltedSieveDensity (auxiliaryCutoff B) Z Q₃ s₃) ≤
      M * Real.exp (((Real.exp s₁ - 1) / 2) * tiltPrimeReciprocalMass (auxiliaryCutoff B) Z Q₁ +
        ((Real.exp s₂ - 1) / 2) * tiltPrimeReciprocalMass (auxiliaryCutoff B) Z Q₂ +
        ((Real.exp s₃ - 1) / 2) * tiltPrimeReciprocalMass (auxiliaryCutoff B) Z Q₃) := by
  obtain ⟨M, hM0, hnorm⟩ := coefficient_sieve_density_bound hM hδ
  refine ⟨M ^ 3 * Real.exp 12, by positivity, ?_⟩
  intro B Z hB hPZ hlog Q₁ Q₂ Q₃ s₁ s₂ s₃ h₁ h₂ h₃
  let ρ := roughSieveDensity (auxiliaryCutoff B) Z
  let l₁ := ((Real.exp s₁ - 1) / 2) * tiltPrimeReciprocalMass (auxiliaryCutoff B) Z Q₁
  let l₂ := ((Real.exp s₂ - 1) / 2) * tiltPrimeReciprocalMass (auxiliaryCutoff B) Z Q₂
  let l₃ := ((Real.exp s₃ - 1) / 2) * tiltPrimeReciprocalMass (auxiliaryCutoff B) Z Q₃
  have hd (Q : Finset ℕ) {s : ℝ} (hs : Real.exp s ≤ 2) : 0 ≤ tiltedSieveDensity (auxiliaryCutoff B) Z Q s := by
    unfold tiltedSieveDensity
    apply prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    apply sub_nonneg.mpr
    apply (div_le_one hp0).mpr
    linarith [(tiltedSieveTheta_bounds (auxiliaryCutoff B) Q hs p).1]
  have hρ := roughSieveDensity_nonneg (auxiliaryCutoff B) Z
  have hb₁ := tilted_sieve_density_bound (auxiliaryCutoff B) Z Q₁ h₁
  have hb₂ := tilted_sieve_density_bound (auxiliaryCutoff B) Z Q₂ h₂
  have hb₃ := tilted_sieve_density_bound (auxiliaryCutoff B) Z Q₃ h₃
  have hprod : tiltedSieveDensity (auxiliaryCutoff B) Z Q₁ s₁ *
      tiltedSieveDensity (auxiliaryCutoff B) Z Q₂ s₂ * tiltedSieveDensity (auxiliaryCutoff B) Z Q₃ s₃ ≤
      (ρ * Real.exp (l₁ + 4)) * (ρ * Real.exp (l₂ + 4)) * (ρ * Real.exp (l₃ + 4)) :=
    mul_le_mul (mul_le_mul hb₁ hb₂ (hd Q₂ h₂) (mul_nonneg hρ (Real.exp_pos _).le)) hb₃
      (hd Q₃ h₃) (mul_nonneg (mul_nonneg hρ (Real.exp_pos _).le) (mul_nonneg hρ (Real.exp_pos _).le))
  have hn := pow_le_pow_left₀ (mul_nonneg (coefficientScale_nonneg B) hρ) (hnorm B Z hB hPZ hlog) 3
  calc
    _ ≤ coefficientScale B ^ 3 * ((ρ * Real.exp (l₁ + 4)) * (ρ * Real.exp (l₂ + 4)) * (ρ * Real.exp (l₃ + 4))) :=
      mul_le_mul_of_nonneg_left hprod (pow_nonneg (coefficientScale_nonneg B) _)
    _ = (coefficientScale B * ρ) ^ 3 * Real.exp (l₁ + l₂ + l₃ + 12) := by
      have h12 : Real.exp (12 : ℝ) = Real.exp (4 : ℝ) ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      simp only [Real.exp_add, h12]
      ring
    _ ≤ M ^ 3 * Real.exp (l₁ + l₂ + l₃ + 12) :=
      mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]; ring

theorem tilted_coefficient_three_form_with_remainder
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B Z j l₁ r₁ l₂ r₂ : ℕ,
      1 < B → 2 ≤ Z → auxiliaryCutoff B ≤ Z → δ * B ≤ Real.log Z →
      j ≠ 0 → l₁ ≤ r₁ → l₂ ≤ r₂ →
      ∀ (Q₁ Q₂ Q₃ : Finset ℕ) (s₁ s₂ s₃ : ℝ),
      Real.exp s₁ ≤ 2 → Real.exp s₂ ≤ 2 → Real.exp s₃ ≤ 2 →
      (∑ b ∈ Ico l₁ r₁, ∑ c ∈ Ico l₂ r₂,
        tiltedCoefficientWeight B Q₁ s₁ b * tiltedCoefficientWeight B Q₂ s₂ c *
          tiltedCoefficientWeight B Q₃ s₃ (b + j * c)) ≤
      C * ((r₁ : ℝ) - l₁) * ((r₂ : ℝ) - l₂) * singularFactor 24 j *
        Real.exp (((Real.exp s₁ - 1) / 2) * tiltPrimeReciprocalMass (auxiliaryCutoff B) Z Q₁ +
          ((Real.exp s₂ - 1) / 2) * tiltPrimeReciprocalMass (auxiliaryCutoff B) Z Q₂ +
          ((Real.exp s₃ - 1) / 2) * tiltPrimeReciprocalMass (auxiliaryCutoff B) Z Q₃) +
        coefficientScale B ^ 3 *
          (2 * (((r₁ : ℝ) - l₁) + ((r₂ : ℝ) - l₂) + 2 * Z) * (Z + 1 : ℝ) * (Z : ℝ) ^ 3) := by
  obtain ⟨C, hC, hsieve⟩ := mixed_three_form_rectangle_sieve hFord hM
  obtain ⟨M, hM0, hnorm⟩ := tilted_density_normalization hM hδ
  refine ⟨C * M, by positivity, ?_⟩
  intro B Z j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ Q₁ Q₂ Q₃ s₁ s₂ s₃ h₁ h₂ h₃
  have hP (p : ℕ) (hp : p ∈ sievePrimes Z) : p.Prime ∧ p ≤ Z ∧ 6 ≤ p := by
    obtain ⟨hpZ, hp6⟩ := mem_filter.mp hp
    obtain ⟨hpZ, hpp⟩ := Nat.mem_primesLE.mp hpZ
    exact ⟨hpp, hpZ, hp6⟩
  have hs := hsieve (sievePrimes Z) (tiltedSieveTheta (auxiliaryCutoff B) Q₁ s₁)
    (tiltedSieveTheta (auxiliaryCutoff B) Q₂ s₂) (tiltedSieveTheta (auxiliaryCutoff B) Q₃ s₃)
    j l₁ r₁ l₂ r₂ Z hj hI hJ hZ hP (fun p _ => tiltedSieveTheta_bounds _ Q₁ h₁ p)
      (fun p _ => tiltedSieveTheta_bounds _ Q₂ h₂ p) (fun p _ => tiltedSieveTheta_bounds _ Q₃ h₃ p)
  have hn := hnorm B Z hB hPZ hlog Q₁ Q₂ Q₃ s₁ s₂ s₃ h₁ h₂ h₃
  have ha : 0 ≤ C * ((r₁ : ℝ) - l₁) * ((r₂ : ℝ) - l₂) * singularFactor 24 j :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast hI)))
      (sub_nonneg.mpr (by exact_mod_cast hJ)))
      (zero_le_one.trans (singularFactor_one_le (by norm_num) j))
  calc
    _ ≤ ∑ b ∈ Ico l₁ r₁, ∑ c ∈ Ico l₂ r₂, coefficientScale B ^ 3 *
        mixedThreeFormSieveWeight (sievePrimes Z) (tiltedSieveTheta (auxiliaryCutoff B) Q₁ s₁)
          (tiltedSieveTheta (auxiliaryCutoff B) Q₂ s₂) (tiltedSieveTheta (auxiliaryCutoff B) Q₃ s₃) j b c :=
      sum_le_sum (fun b _ => sum_le_sum (fun c _ => tilted_coefficient_triple_le_sieved B Z j b c Q₁ Q₂ Q₃ h₁ h₂ h₃))
    _ = coefficientScale B ^ 3 * (∑ b ∈ Ico l₁ r₁, ∑ c ∈ Ico l₂ r₂,
        mixedThreeFormSieveWeight (sievePrimes Z) (tiltedSieveTheta (auxiliaryCutoff B) Q₁ s₁)
          (tiltedSieveTheta (auxiliaryCutoff B) Q₂ s₂) (tiltedSieveTheta (auxiliaryCutoff B) Q₃ s₃) j b c) := by
      simp_rw [mul_sum]
    _ ≤ coefficientScale B ^ 3 * _ := mul_le_mul_of_nonneg_left hs (pow_nonneg (coefficientScale_nonneg B) _)
    _ ≤ _ := by
      rw [mul_add]
      apply add_le_add (b := C * M * ((r₁ : ℝ) - l₁) * ((r₂ : ℝ) - l₂) * singularFactor 24 j * _) ?_ le_rfl
      have h := mul_le_mul_of_nonneg_left hn ha
      convert h using 1 <;> unfold tiltedSieveDensity at * <;> ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientPairBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology


theorem coefficient_two_form_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {δ : ℝ} (hδ : 0 < δ) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ j b u v : ℕ,
      j ≠ 0 → b ≠ 0 → (b : ℝ) ≤ Real.exp (κ * B) →
      Disjoint b.primeFactors (Nat.primesLE (auxiliaryCutoff B)) →
      u ≤ v → Real.exp (δ * B) ≤ (v : ℝ) - u →
      (∑ n ∈ Ico u v, coefficientWeight B n * coefficientWeight B (b + j * n)) ≤
        C * ((v : ℝ) - u) * singularFactor 24 j := by
  classical
  obtain ⟨C, hC, hsieve⟩ := two_form_interval_sieve hFord hM
  obtain ⟨M, hM0, hnorm⟩ := coefficient_sieve_density_bound hM
    (by linarith : 0 < (δ / 8) / 2)
  refine ⟨C * M ^ 2 * Real.exp 1 + 1, by positivity, ?_⟩
  filter_upwards [sieveCutoff_eventually (by linarith : 0 < δ / 8),
    good_sieve_density_bound κ, coefficient_interval_remainder_small hδ,
    eventually_gt_atTop 1] with B hcut hgood herror hB
  intro j b u v hj hb hbsize hbrough huv hL
  let Z := sieveCutoff (δ / 8) B
  let P := goodSievePrimes Z j b
  let θ := roughSieveTheta (auxiliaryCutoff B)
  have hP (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ p ≤ Z ∧ 4 ≤ p ∧ ¬p ∣ j ∧ ¬p ∣ b := by
    obtain ⟨hpS, hpj, hpb⟩ := mem_filter.mp hp
    obtain ⟨hpZ, hp6⟩ := mem_filter.mp hpS
    obtain ⟨hpZ, hpp⟩ := Nat.mem_primesLE.mp hpZ
    exact ⟨hpp, hpZ, by omega, hpj, hpb⟩
  have hs := hsieve P θ j b u v Z huv hcut.1 hP (fun p _ => roughSieveTheta_bounds _ p)
  have hg := hgood Z j b hj hb hbsize hbrough
  have hn := hnorm B Z hB hcut.2.1 hcut.2.2.1
  have hL0 : 0 ≤ (v : ℝ) - u := sub_nonneg.mpr (by exact_mod_cast huv)
  have hS0 : 0 ≤ singularFactor 24 j := zero_le_one.trans (singularFactor_one_le (by norm_num) j)
  have hscaled : coefficientScale B ^ 2 * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2 ≤
      M ^ 2 * singularFactor 24 j * Real.exp 1 := by
    calc
      _ ≤ coefficientScale B ^ 2 *
          (roughSieveDensity (auxiliaryCutoff B) Z ^ 2 * singularFactor 24 j * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ = (coefficientScale B * roughSieveDensity (auxiliaryCutoff B) Z) ^ 2 *
          singularFactor 24 j * Real.exp 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (coefficientScale_nonneg B) (roughSieveDensity_nonneg _ _)) hn 2) hS0)
        (Real.exp_pos _).le
  have herr := herror ((v : ℝ) - u) hL
  calc
    _ ≤ ∑ n ∈ Ico u v, coefficientScale B ^ 2 *
        ∏ p ∈ P, residueWeight (θ p) 0 (n : ZMod p) *
          residueWeight (θ p) 0 ((b : ZMod p) + j * n) :=
      sum_le_sum (fun n _ => coefficient_pair_le_good_primes B Z b j n)
    _ = coefficientScale B ^ 2 * (∑ n ∈ Ico u v,
        ∏ p ∈ P, residueWeight (θ p) 0 (n : ZMod p) *
          residueWeight (θ p) 0 ((b : ZMod p) + j * n)) := by rw [mul_sum]
    _ ≤ coefficientScale B ^ 2 *
        (C * ((v : ℝ) - u) * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2 +
          2 * (Z + 1 : ℝ) * (Z : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ C * ((v : ℝ) - u) * (M ^ 2 * singularFactor 24 j * Real.exp 1) + ((v : ℝ) - u) := by
      rw [mul_add]
      apply add_le_add (b := C * ((v : ℝ) - u) * (M ^ 2 * singularFactor 24 j * Real.exp 1)) ?_ herr
      calc
        _ = C * ((v : ℝ) - u) * (coefficientScale B ^ 2 * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (mul_nonneg hC.le hL0)
    _ ≤ C * ((v : ℝ) - u) * (M ^ 2 * singularFactor 24 j * Real.exp 1) +
        ((v : ℝ) - u) * singularFactor 24 j :=
      (add_le_add) le_rfl (le_mul_of_one_le_right hL0 (singularFactor_one_le (by norm_num) j))
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientSubtraction.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem coefficient_pair_sub_le_good_primes (B Z b j n : ℕ) :
    coefficientWeight B n * coefficientWeight B (b - j * n) ≤ coefficientScale B ^ 2 *
      ∏ p ∈ goodSievePrimes Z j b, residueWeight (roughSieveTheta (auxiliaryCutoff B) p) 0 (n : ZMod p) *
        residueWeight (roughSieveTheta (auxiliaryCutoff B) p) 0 ((b : ZMod p) - j * n) := by
  classical
  by_cases hn : j*n ≤ b
  ·
      let f := fun p => residueWeight (roughSieveTheta (auxiliaryCutoff B) p) 0 (n : ZMod p) *
        residueWeight (roughSieveTheta (auxiliaryCutoff B) p) 0 ((b : ZMod p) - j * n)
      have hf0 (p : ℕ) : 0 ≤ f p := mul_nonneg
        (residueWeight_nonneg _ _ (roughSieveTheta_bounds (auxiliaryCutoff B) p).1)
        (residueWeight_nonneg _ _ (roughSieveTheta_bounds (auxiliaryCutoff B) p).1)
      have hf1 (p : ℕ) : f p ≤ 1 := by
        have h := mul_le_mul (residueWeight_le_one (0 : ZMod p) n (roughSieveTheta_bounds (auxiliaryCutoff B) p).2)
          (residueWeight_le_one (0 : ZMod p) ((b : ZMod p) - j * n) (roughSieveTheta_bounds (auxiliaryCutoff B) p).2)
          (residueWeight_nonneg _ _ (roughSieveTheta_bounds (auxiliaryCutoff B) p).1) zero_le_one
        simpa only [mul_one] using h
      have hprod : (∏ p ∈ sievePrimes Z, f p) ≤ ∏ p ∈ goodSievePrimes Z j b, f p :=
        prod_le_prod_of_subset_of_le_one₀ (filter_subset _ _) (fun p _ => hf0 p) (fun p _ _ => hf1 p)
      calc
        _ ≤ (coefficientScale B * sievedCoefficientWeight (auxiliaryCutoff B) Z n) *
            (coefficientScale B * sievedCoefficientWeight (auxiliaryCutoff B) Z (b - j * n)) :=
          mul_le_mul (coefficientWeight_le_sieved B Z n) (coefficientWeight_le_sieved B Z (b - j * n))
            (coefficientWeight_nonneg _ _) (mul_nonneg (coefficientScale_nonneg _) (sievedCoefficientWeight_nonneg _ _ _))
        _ = coefficientScale B ^ 2 * ∏ p ∈ sievePrimes Z, f p := by
          simp only [sievedCoefficientWeight, f, prod_mul_distrib, Nat.cast_sub hn, Nat.cast_mul]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
  · rw [Nat.sub_eq_zero_of_le (by omega : b ≤ j*n),coefficientWeight_zero,mul_zero]
    apply mul_nonneg (sq_nonneg _)
    exact prod_nonneg (fun p _ => mul_nonneg
      (residueWeight_nonneg _ _ (roughSieveTheta_bounds _ p).1)
      (residueWeight_nonneg _ _ (roughSieveTheta_bounds _ p).1))

theorem coefficient_two_form_sub_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {δ : ℝ} (hδ : 0 < δ) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ j b u v : ℕ,
      j ≠ 0 → b ≠ 0 → (b : ℝ) ≤ Real.exp (κ * B) →
      Disjoint b.primeFactors (Nat.primesLE (auxiliaryCutoff B)) →
      u ≤ v → Real.exp (δ * B) ≤ (v : ℝ) - u →
      (∑ n ∈ Ico u v, coefficientWeight B n * coefficientWeight B (b - j * n)) ≤
        C * ((v : ℝ) - u) * singularFactor 24 j := by
  classical
  obtain ⟨C, hC, hsieve⟩ := two_form_interval_sieve_sub hFord hM
  obtain ⟨M, hM0, hnorm⟩ := coefficient_sieve_density_bound hM
    (by linarith : 0 < (δ / 8) / 2)
  refine ⟨C * M ^ 2 * Real.exp 1 + 1, by positivity, ?_⟩
  filter_upwards [sieveCutoff_eventually (by linarith : 0 < δ / 8),
    good_sieve_density_bound κ, coefficient_interval_remainder_small hδ,
    eventually_gt_atTop 1] with B hcut hgood herror hB
  intro j b u v hj hb hbsize hbrough huv hL
  let Z := sieveCutoff (δ / 8) B
  let P := goodSievePrimes Z j b
  let θ := roughSieveTheta (auxiliaryCutoff B)
  have hP (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ p ≤ Z ∧ 4 ≤ p ∧ ¬p ∣ j ∧ ¬p ∣ b := by
    obtain ⟨hpS, hpj, hpb⟩ := mem_filter.mp hp
    obtain ⟨hpZ, hp6⟩ := mem_filter.mp hpS
    obtain ⟨hpZ, hpp⟩ := Nat.mem_primesLE.mp hpZ
    exact ⟨hpp, hpZ, by omega, hpj, hpb⟩
  have hs := hsieve P θ j b u v Z huv hcut.1 hP (fun p _ => roughSieveTheta_bounds _ p)
  have hg := hgood Z j b hj hb hbsize hbrough
  have hn := hnorm B Z hB hcut.2.1 hcut.2.2.1
  have hL0 : 0 ≤ (v : ℝ) - u := sub_nonneg.mpr (by exact_mod_cast huv)
  have hS0 : 0 ≤ singularFactor 24 j := zero_le_one.trans (singularFactor_one_le (by norm_num) j)
  have hscaled : coefficientScale B ^ 2 * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2 ≤
      M ^ 2 * singularFactor 24 j * Real.exp 1 := by
    calc
      _ ≤ coefficientScale B ^ 2 *
          (roughSieveDensity (auxiliaryCutoff B) Z ^ 2 * singularFactor 24 j * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ = (coefficientScale B * roughSieveDensity (auxiliaryCutoff B) Z) ^ 2 *
          singularFactor 24 j * Real.exp 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (coefficientScale_nonneg B) (roughSieveDensity_nonneg _ _)) hn 2) hS0)
        (Real.exp_pos _).le
  have herr := herror ((v : ℝ) - u) hL
  calc
    _ ≤ ∑ n ∈ Ico u v, coefficientScale B ^ 2 *
        ∏ p ∈ P, residueWeight (θ p) 0 (n : ZMod p) *
          residueWeight (θ p) 0 ((b : ZMod p) - j * n) :=
      sum_le_sum (fun n _ => coefficient_pair_sub_le_good_primes B Z b j n)
    _ = coefficientScale B ^ 2 * (∑ n ∈ Ico u v,
        ∏ p ∈ P, residueWeight (θ p) 0 (n : ZMod p) *
          residueWeight (θ p) 0 ((b : ZMod p) - j * n)) := by rw [mul_sum]
    _ ≤ coefficientScale B ^ 2 *
        (C * ((v : ℝ) - u) * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2 +
          2 * (Z + 1 : ℝ) * (Z : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ C * ((v : ℝ) - u) * (M ^ 2 * singularFactor 24 j * Real.exp 1) + ((v : ℝ) - u) := by
      rw [mul_add]
      apply add_le_add (b := C * ((v : ℝ) - u) * (M ^ 2 * singularFactor 24 j * Real.exp 1)) ?_ herr
      calc
        _ = C * ((v : ℝ) - u) * (coefficientScale B ^ 2 * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (mul_nonneg hC.le hL0)
    _ ≤ C * ((v : ℝ) - u) * (M ^ 2 * singularFactor 24 j * Real.exp 1) +
        ((v : ℝ) - u) * singularFactor 24 j :=
      (add_le_add) le_rfl (le_mul_of_one_le_right hL0 (singularFactor_one_le (by norm_num) j))
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ReverseCoefficientMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem two_form_sub_harmonic_box
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) (κ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T q j b : ℕ,
      0 < T → Real.exp (δ*B) ≤ (q : ℝ) → T*q ≤ b → j ≠ 0 →
      (b : ℝ) ≤ Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (auxiliaryCutoff B)) →
      (∑ c ∈ Ico q (4*q), if T*q ≤ b-j*c then
        (coefficientWeight B c*coefficientWeight B (b-j*c))/(b-j*c : ℕ) else 0) ≤
          K/(T : ℝ)*singularFactor 24 j := by
  obtain ⟨K,hK,hbound⟩ := coefficient_two_form_sub_bound hFord hM hδ κ
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T q j b hT hq hTb hj hbsize hbrough
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hqr : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0 : 0 < q := by exact_mod_cast hqr
  have hb : b ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.mul_pos hT hq0) hTb)
  have hlen : Real.exp (δ*B) ≤ (4*q : ℕ)-(q : ℝ) := by push_cast; linarith
  have hsum := hB j b q (4*q) hj hb hbsize hbrough (by omega) hlen
  have hden0 : (0 : ℝ) < (T : ℝ)*q := mul_pos hTr hqr
  calc
    _ ≤ (∑ c ∈ Ico q (4*q), coefficientWeight B c*coefficientWeight B (b-j*c))/((T : ℝ)*q) := by
      rw [sum_div]
      apply sum_le_sum
      intro c _
      split_ifs with hc
      · have hden : (T : ℝ)*q ≤ (b-j*c : ℕ) := by exact_mod_cast hc
        exact div_le_div_of_nonneg_left
          (mul_nonneg (coefficientWeight_nonneg _ _) (coefficientWeight_nonneg _ _)) hden0 hden
      · exact div_nonneg (mul_nonneg (coefficientWeight_nonneg _ _)
          (coefficientWeight_nonneg _ _)) hden0.le
    _ ≤ (K*((4*q : ℕ)-(q : ℝ))*singularFactor 24 j)/((T : ℝ)*q) :=
      div_le_div_of_nonneg_right hsum hden0.le
    _ = _ := by push_cast; field_simp; ring

noncomputable def reverseCoefficientMass (B T b j q : ℕ) : ℝ :=
  ∑ c ∈ Ico q (4*q), if T*q ≤ b-j*c ∧ (b-j*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) then
    primeProductMass (auxiliaryPrimes B) (1/2) (b-j*c)*coefficientWeight B c else 0

theorem reverseCoefficientMass_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) (κ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T q j b : ℕ,
      0 < T → Real.exp (δ*B) ≤ (q : ℝ) → T*q ≤ b → j ≠ 0 →
      (b : ℝ) ≤ Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (auxiliaryCutoff B)) →
      reverseCoefficientMass B T b j q ≤ K/((B : ℝ)*T)*singularFactor 24 j := by
  obtain ⟨K,hK,harmonic⟩ := two_form_sub_harmonic_box hFord hM hδ κ
  obtain ⟨D,hD,hdom⟩ := primeProductMass_coefficient_domination hM
  refine ⟨D*K,by positivity,?_⟩
  filter_upwards [harmonic,hdom,eventually_gt_atTop 0] with B hB hmass hB0
  intro T q j b hT hq hTb hj hbsize hbrough
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  have hq0 : 0 < q := by exact_mod_cast lt_of_lt_of_le (Real.exp_pos _) hq
  have hs := hB T q j b hT hq hTb hj hbsize hbrough
  have hpoint (c : ℕ) : (if T*q ≤ b-j*c ∧ (b-j*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) then
      primeProductMass (auxiliaryPrimes B) (1/2) (b-j*c)*coefficientWeight B c else 0) ≤
      D/(B : ℝ)*(if T*q ≤ b-j*c then
        coefficientWeight B c*coefficientWeight B (b-j*c)/(b-j*c : ℕ) else 0) := by
    by_cases hc : T*q ≤ b-j*c
    · by_cases ha : (b-j*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B)
      · simp only [hc,ha,and_self,ite_true]
        have hh := mul_le_mul_of_nonneg_right (hmass (b-j*c)
          (lt_of_lt_of_le (Nat.mul_pos hT hq0) hc) ha) (coefficientWeight_nonneg B c)
        convert hh using 1; ring
      · simp only [hc,ha,and_false,ite_false,ite_true]
        exact mul_nonneg (div_nonneg hD.le hBr.le)
          (div_nonneg (mul_nonneg (coefficientWeight_nonneg _ _) (coefficientWeight_nonneg _ _))
            (Nat.cast_nonneg _))
    · simp only [hc,false_and,ite_false,mul_zero,le_refl]
  calc
    _ ≤ ∑ c ∈ Ico q (4*q), D/(B : ℝ)*(if T*q ≤ b-j*c then
        coefficientWeight B c*coefficientWeight B (b-j*c)/(b-j*c : ℕ) else 0) :=
      sum_le_sum (fun c _ => hpoint c)
    _ = D/(B : ℝ)*(∑ c ∈ Ico q (4*q), if T*q ≤ b-j*c then
        coefficientWeight B c*coefficientWeight B (b-j*c)/(b-j*c : ℕ) else 0) := (mul_sum _ _ _).symm
    _ ≤ D/(B : ℝ)*(K/(T : ℝ)*singularFactor 24 j) :=
      mul_le_mul_of_nonneg_left hs (div_nonneg hD.le hBr.le)
    _ = _ := by ring

end JointDickman

end OAI

end
