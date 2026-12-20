import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeDivisorReciprocals
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/TiltedCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def primeDivisorCount (Q : Finset ℕ) (n : ℕ) : ℕ :=
  (n.primeFactors ∩ Q).card

noncomputable def tiltedPrimeWeight (Q : Finset ℕ) (s : ℝ) (p : ℕ) : ℝ :=
  if p ∈ Q then (1 / 2 : ℝ) * Real.exp s else 1 / 2

noncomputable def tiltedCoefficientWeight (B : ℕ) (Q : Finset ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  coefficientWeight B n * Real.exp (s * primeDivisorCount Q n)

noncomputable def tiltedSieveTheta (P : ℕ) (Q : Finset ℕ) (s : ℝ) (p : ℕ) : ℝ :=
  if p ≤ P then 0 else tiltedPrimeWeight Q s p

theorem coefficient_prefix_count {B n : ℕ} (hn : n ≠ 0) (g : ℝ) :
    (primePrefix B g (coefficientPrimeSet B n)).card =
      primeDivisorCount (primePrefix B g (auxiliaryPrimes B)) n := by
  rw [coefficientPrimeSet_eq_inter hn, primePrefix_inter]
  rfl

theorem coefficient_tail_count {B n : ℕ} (hn : n ≠ 0) (Y : ℝ) :
    ((coefficientPrimeSet B n).filter (fun p : ℕ => Y < Real.log p)).card =
      primeDivisorCount ((auxiliaryPrimes B).filter (fun p : ℕ => Y < Real.log p)) n := by
  classical
  rw [coefficientPrimeSet_eq_inter hn]
  congr 1
  ext p
  simp only [mem_filter, mem_inter]
  tauto

@[simp] theorem coefficientWeight_zero (B : ℕ) : coefficientWeight B 0 = 0 := by
  simp [coefficientWeight, roughSquarefreeWeight, squarefreeWeight]

theorem tiltedPrimeWeight_bounds (Q : Finset ℕ) {s : ℝ} (hs : Real.exp s ≤ 2) (p : ℕ) :
    0 ≤ tiltedPrimeWeight Q s p ∧ tiltedPrimeWeight Q s p ≤ 1 := by
  unfold tiltedPrimeWeight
  split_ifs <;> constructor <;> nlinarith [Real.exp_pos s]

theorem tiltedSieveTheta_bounds (P : ℕ) (Q : Finset ℕ) {s : ℝ} (hs : Real.exp s ≤ 2) (p : ℕ) :
    0 ≤ tiltedSieveTheta P Q s p ∧ tiltedSieveTheta P Q s p ≤ 1 := by
  unfold tiltedSieveTheta
  split_ifs
  · norm_num
  · exact tiltedPrimeWeight_bounds Q hs p

theorem tilted_prime_product (S Q : Finset ℕ) (s : ℝ) :
    (∏ p ∈ S, tiltedPrimeWeight Q s p) =
      (1 / 2 : ℝ) ^ S.card * Real.exp (s * (S ∩ Q).card) := by
  classical
  have heq (p : ℕ) : tiltedPrimeWeight Q s p =
      (1 / 2 : ℝ) * (if p ∈ Q then Real.exp s else 1) := by
    by_cases hp : p ∈ Q <;> simp [tiltedPrimeWeight, hp]
  have hfilter : S.filter (fun p => p ∈ Q) = S ∩ Q := by ext p; simp
  simp_rw [heq]
  rw [prod_mul_distrib, prod_const, ← prod_filter, hfilter, prod_const, ← Real.exp_nat_mul]
  congr 2; ring

theorem tiltedCoefficientWeight_nonneg (B : ℕ) (Q : Finset ℕ) (s : ℝ) (n : ℕ) :
    0 ≤ tiltedCoefficientWeight B Q s n :=
  mul_nonneg (coefficientWeight_nonneg _ _) (Real.exp_pos _).le

theorem tiltedCoefficientWeight_le_sieved (B Z : ℕ) (Q : Finset ℕ) {s : ℝ}
    (hs : Real.exp s ≤ 2) (n : ℕ) :
    tiltedCoefficientWeight B Q s n ≤ coefficientScale B *
      ∏ p ∈ sievePrimes Z, residueWeight (tiltedSieveTheta (auxiliaryCutoff B) Q s p) 0 (n : ZMod p) := by
  classical
  have hnonneg : 0 ≤ coefficientScale B *
      ∏ p ∈ sievePrimes Z, residueWeight (tiltedSieveTheta (auxiliaryCutoff B) Q s p) 0 (n : ZMod p) :=
    mul_nonneg (coefficientScale_nonneg _) (prod_nonneg (fun p _ =>
      residueWeight_nonneg _ _ (tiltedSieveTheta_bounds _ Q hs p).1))
  by_cases hd : Disjoint n.primeFactors (Nat.primesLE (auxiliaryCutoff B))
  · by_cases hsq : Squarefree n
    · have hcard : ArithmeticFunction.cardFactors n = n.primeFactors.card := by
        calc
          _ = ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors, p) :=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _ := primeProduct_cardFactors _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have heq (p : ℕ) (hp : p ∈ sievePrimes Z) :
          residueWeight (tiltedSieveTheta (auxiliaryCutoff B) Q s p) 0 (n : ZMod p) =
            if p ∣ n then tiltedPrimeWeight Q s p else 1 := by
        have hpprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        by_cases hpn : p ∣ n
        · have hpP : ¬p ≤ auxiliaryCutoff B := by
            intro h
            exact disjoint_left.mp hd (hpprime.mem_primeFactors hpn hsq.ne_zero)
              (Nat.mem_primesLE.mpr ⟨h, hpprime⟩)
          simp [residueWeight, ZMod.natCast_eq_zero_iff, hpn, tiltedSieveTheta, hpP]
        · simp [residueWeight, ZMod.natCast_eq_zero_iff, hpn]
      have hsub : (sievePrimes Z).filter (fun p => p ∣ n) ⊆ n.primeFactors := by
        intro p hp
        have hmem := mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hmem.1).1).2.mem_primeFactors hmem.2 hsq.ne_zero
      have hprod : (∏ p ∈ n.primeFactors, tiltedPrimeWeight Q s p) ≤
          ∏ p ∈ (sievePrimes Z).filter (fun p => p ∣ n), tiltedPrimeWeight Q s p :=
        prod_le_prod_of_subset_of_le_one₀ hsub
          (fun p _ => (tiltedPrimeWeight_bounds Q hs p).1)
          (fun p _ _ => (tiltedPrimeWeight_bounds Q hs p).2)
      have htprod := tilted_prime_product n.primeFactors Q s
      rw [htprod] at hprod
      have hbound := mul_le_mul_of_nonneg_left hprod (coefficientScale_nonneg B)
      simpa only [tiltedCoefficientWeight, coefficientWeight, roughSquarefreeWeight,
        ArithmeticFunction.coe_mk, ite_eq_left hd, squarefreeWeight, ite_eq_left hsq,
        hcard, primeDivisorCount, mul_assoc, prod_congr rfl heq, ← prod_filter] using hbound
    · simpa [tiltedCoefficientWeight, coefficientWeight, roughSquarefreeWeight, squarefreeWeight, hd, hsq] using hnonneg
  · simpa [tiltedCoefficientWeight, coefficientWeight, roughSquarefreeWeight, hd] using hnonneg

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientDomination.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

open Classical in

theorem primeProductMass_coefficient_domination
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ n : ℕ, 0 < n →
      (n : ℝ) ≤ Real.exp ((16 / 5 : ℝ) * B) →
      primeProductMass (auxiliaryPrimes B) (1 / 2) n ≤
        C * coefficientWeight B n / ((B : ℝ) * n) := by
  obtain ⟨C, hC, hQ⟩ := primeNormalizer_coefficientScale_bound hM
  refine ⟨Real.exp 1 * C, mul_pos (Real.exp_pos _) hC, ?_⟩
  filter_upwards [hQ, auxiliary_selected_odds_bound, eventually_gt_atTop 1] with B hQB hodds hB
  intro n hn hsize
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ roughSquarefreeWeight (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) n := by
    unfold roughSquarefreeWeight squarefreeWeight
    simp only [ArithmeticFunction.coe_mk]
    split_ifs <;> positivity
  by_cases hs : n ∈ (auxiliaryPrimes B).powerset.image (fun S => ∏ p ∈ S, p)
  · obtain ⟨S, hSP, hSn⟩ := mem_image.mp hs
    have hS : S ⊆ auxiliaryPrimes B := mem_powerset.mp hSP
    have hprime : ∀ p ∈ auxiliaryPrimes B, p.Prime := by
      intro p hp
      exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have hnonzero : ∀ p ∈ S, 1 - (1 / 2 : ℝ) / p ≠ 0 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p (hS hp)).two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hf : (1 / 2 : ℝ) / p < 1 := (div_lt_one hp0).mpr (by linarith)
      linarith
    have hmass : primeProductMass (auxiliaryPrimes B) (1 / 2) n =
        uncorrectedSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) S *
          ∏ p ∈ S, (1 - (1 / 2 : ℝ) / p)⁻¹ := by
      rw [← hSn, primeProductMass_at_product (1 / 2) hprime hS,
        bernoulliSubsetMass_eq_uncorrected_odds _ hS hnonzero]
    have hnU : (n : ℝ) ≤ auxiliaryUpper B := by
      refine hsize.trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have hunc : uncorrectedSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) S =
        primeNormalizer (auxiliaryPrimes B) (1 / 2) *
          roughSquarefreeWeight (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) n / n := by
      rw [← uncorrectedPrimeProductMass_at_product (1 / 2) hprime hS, hSn]
      exact uncorrectedPrimeProductMass_harmonic hnU (1 / 2)
    have hunc0 : 0 ≤ uncorrectedSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) S := by
      unfold uncorrectedSubsetMass
      apply mul_nonneg
      · apply prod_nonneg
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
        have hf : (1 / 2 : ℝ) / p ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith)
        linarith
      · exact prod_nonneg (fun p _ => div_nonneg (by norm_num) (Nat.cast_nonneg p))
    rw [hmass]
    calc
      _ ≤ uncorrectedSubsetMass (auxiliaryPrimes B) (fun p => (1 / 2 : ℝ) / p) S * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (hodds S hS (by simpa only [hSn] using hsize)) hunc0
      _ = Real.exp 1 * primeNormalizer (auxiliaryPrimes B) (1 / 2) *
          roughSquarefreeWeight (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) n / n := by rw [hunc]; ring
      _ ≤ Real.exp 1 * (C * coefficientScale B / B) *
          roughSquarefreeWeight (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) n / n :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQB (Real.exp_pos _).le) hr) hn0.le
      _ = _ := by unfold coefficientWeight; ring
  · rw [primeProductMass_eq_zero (1 / 2) n hs]
    exact div_nonneg (mul_nonneg (mul_pos (Real.exp_pos _) hC).le (coefficientWeight_nonneg B n))
      (mul_nonneg hB0.le hn0.le)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientPairMajorant.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem coefficient_pair_le_good_primes (B Z b j n : ℕ) :
    coefficientWeight B n * coefficientWeight B (b + j * n) ≤ coefficientScale B ^ 2 *
      ∏ p ∈ goodSievePrimes Z j b, residueWeight (roughSieveTheta (auxiliaryCutoff B) p) 0 (n : ZMod p) *
        residueWeight (roughSieveTheta (auxiliaryCutoff B) p) 0 ((b : ZMod p) + j * n) := by
  classical
  let f := fun p => residueWeight (roughSieveTheta (auxiliaryCutoff B) p) 0 (n : ZMod p) *
    residueWeight (roughSieveTheta (auxiliaryCutoff B) p) 0 ((b : ZMod p) + j * n)
  have hf0 (p : ℕ) : 0 ≤ f p := mul_nonneg
    (residueWeight_nonneg _ _ (roughSieveTheta_bounds (auxiliaryCutoff B) p).1)
    (residueWeight_nonneg _ _ (roughSieveTheta_bounds (auxiliaryCutoff B) p).1)
  have hf1 (p : ℕ) : f p ≤ 1 := by
    have h := mul_le_mul (residueWeight_le_one (0 : ZMod p) n (roughSieveTheta_bounds (auxiliaryCutoff B) p).2)
      (residueWeight_le_one (0 : ZMod p) ((b : ZMod p) + j * n) (roughSieveTheta_bounds (auxiliaryCutoff B) p).2)
      (residueWeight_nonneg _ _ (roughSieveTheta_bounds (auxiliaryCutoff B) p).1) zero_le_one
    simpa only [mul_one] using h
  have hprod : (∏ p ∈ sievePrimes Z, f p) ≤ ∏ p ∈ goodSievePrimes Z j b, f p :=
    prod_le_prod_of_subset_of_le_one₀ (filter_subset _ _) (fun p _ => hf0 p) (fun p _ _ => hf1 p)
  calc
    _ ≤ (coefficientScale B * sievedCoefficientWeight (auxiliaryCutoff B) Z n) *
        (coefficientScale B * sievedCoefficientWeight (auxiliaryCutoff B) Z (b + j * n)) :=
      mul_le_mul (coefficientWeight_le_sieved B Z n) (coefficientWeight_le_sieved B Z (b + j * n))
        (coefficientWeight_nonneg _ _) (mul_nonneg (coefficientScale_nonneg _) (sievedCoefficientWeight_nonneg _ _ _))
    _ = coefficientScale B ^ 2 * ∏ p ∈ sievePrimes Z, f p := by
      simp only [sievedCoefficientWeight, f, prod_mul_distrib, Nat.cast_add, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientThreeForm.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem coefficient_three_form_with_remainder
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B Z j u v w x : ℕ, 1 < B → 2 ≤ Z →
      auxiliaryCutoff B ≤ Z → δ * B ≤ Real.log Z → j ≠ 0 → u ≤ v → w ≤ x →
      (∑ b ∈ Ico u v, ∑ c ∈ Ico w x,
        coefficientWeight B b * coefficientWeight B c * coefficientWeight B (b + j * c)) ≤
      C * ((v : ℝ) - u) * ((x : ℝ) - w) * singularFactor 24 j +
        coefficientScale B ^ 3 *
          (2 * (((v : ℝ) - u) + ((x : ℝ) - w) + 2 * Z) * (Z + 1 : ℝ) * (Z : ℝ) ^ 3) := by
  obtain ⟨C, hC, hsieve⟩ := three_form_rectangle_sieve hFord hM
  obtain ⟨M, hM0, hnorm⟩ := coefficient_sieve_density_bound hM hδ
  refine ⟨C * M ^ 3, by positivity, ?_⟩
  intro B Z j u v w x hB hZ hPZ hlog hj huv hwx
  have hnormal := hnorm B Z hB hPZ hlog
  have hpow := pow_le_pow_left₀
    (mul_nonneg (coefficientScale_nonneg B) (roughSieveDensity_nonneg _ _)) hnormal 3
  have hP (p : ℕ) (hp : p ∈ sievePrimes Z) : p.Prime ∧ p ≤ Z ∧ 6 ≤ p := by
    obtain ⟨hpZ, hp6⟩ := mem_filter.mp hp
    obtain ⟨hpZ, hpp⟩ := Nat.mem_primesLE.mp hpZ
    exact ⟨hpp, hpZ, hp6⟩
  have hs := hsieve (sievePrimes Z) (roughSieveTheta (auxiliaryCutoff B)) j u v w x Z hj
    huv hwx hZ hP (fun p _ => roughSieveTheta_bounds _ p)
  have hprod : (∏ p ∈ sievePrimes Z, (1 - (1 - roughSieveTheta (auxiliaryCutoff B) p) / p)) =
      roughSieveDensity (auxiliaryCutoff B) Z := rfl
  rw [hprod] at hs
  have harea : 0 ≤ ((v : ℝ) - u) * ((x : ℝ) - w) * singularFactor 24 j :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast huv))
      (sub_nonneg.mpr (by exact_mod_cast hwx)))
      (zero_le_one.trans (singularFactor_one_le (by norm_num) j))
  calc
    _ ≤ ∑ b ∈ Ico u v, ∑ c ∈ Ico w x,
        coefficientScale B ^ 3 *
          threeFormSieveWeight (sievePrimes Z) (roughSieveTheta (auxiliaryCutoff B)) j b c :=
      sum_le_sum (fun b _ => sum_le_sum (fun c _ => coefficient_triple_le_sieved B Z j b c))
    _ = coefficientScale B ^ 3 *
        (∑ b ∈ Ico u v, ∑ c ∈ Ico w x,
          threeFormSieveWeight (sievePrimes Z) (roughSieveTheta (auxiliaryCutoff B)) j b c) := by
      simp_rw [mul_sum]
    _ ≤ coefficientScale B ^ 3 *
        (C * ((v : ℝ) - u) * ((x : ℝ) - w) *
          roughSieveDensity (auxiliaryCutoff B) Z ^ 3 * singularFactor 24 j +
          2 * (((v : ℝ) - u) + ((x : ℝ) - w) + 2 * Z) * (Z + 1 : ℝ) * (Z : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hs (pow_nonneg (coefficientScale_nonneg B) _)
    _ ≤ _ := by
      rw [mul_add]
      apply add_le_add (b := C * M ^ 3 * ((v : ℝ) - u) * ((x : ℝ) - w) * singularFactor 24 j) ?_ le_rfl
      calc
        _ = C * (coefficientScale B * roughSieveDensity (auxiliaryCutoff B) Z) ^ 3 *
            (((v : ℝ) - u) * ((x : ℝ) - w) * singularFactor 24 j) := by ring
        _ ≤ C * M ^ 3 * (((v : ℝ) - u) * ((x : ℝ) - w) * singularFactor 24 j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) harea
        _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientTripleBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology


theorem coefficient_three_form_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ j u v w x : ℕ,
      j ≠ 0 → u ≤ v → w ≤ x →
      Real.exp (δ * B) ≤ (v : ℝ) - u → Real.exp (δ * B) ≤ (x : ℝ) - w →
      (∑ b ∈ Ico u v, ∑ c ∈ Ico w x,
        coefficientWeight B b * coefficientWeight B c * coefficientWeight B (b + j * c)) ≤
        C * ((v : ℝ) - u) * ((x : ℝ) - w) * singularFactor 24 j := by
  obtain ⟨C, hC, hbound⟩ := coefficient_three_form_with_remainder hFord hM
    (by linarith : 0 < (δ / 8) / 2)
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [sieveCutoff_eventually (by linarith : 0 < δ / 8),
    coefficient_rectangle_remainder_small hδ, eventually_gt_atTop 1] with B hcut herror hB
  intro j u v w x hj huv hwx hL hH
  have h := hbound B (sieveCutoff (δ / 8) B) j u v w x hB hcut.1 hcut.2.1 hcut.2.2.1 hj huv hwx
  have herr := herror ((v : ℝ) - u) ((x : ℝ) - w) hL hH
  have harea : 0 ≤ ((v : ℝ) - u) * ((x : ℝ) - w) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast huv)) (sub_nonneg.mpr (by exact_mod_cast hwx))
  calc
    _ ≤ C * ((v : ℝ) - u) * ((x : ℝ) - w) * singularFactor 24 j +
        ((v : ℝ) - u) * ((x : ℝ) - w) := h.trans (add_le_add le_rfl herr)
    _ ≤ C * ((v : ℝ) - u) * ((x : ℝ) - w) * singularFactor 24 j +
        (((v : ℝ) - u) * ((x : ℝ) - w)) * singularFactor 24 j :=
      (add_le_add) le_rfl (le_mul_of_one_le_right harea (singularFactor_one_le (by norm_num) j))
    _ = _ := by ring

end JointDickman

end OAI

end
