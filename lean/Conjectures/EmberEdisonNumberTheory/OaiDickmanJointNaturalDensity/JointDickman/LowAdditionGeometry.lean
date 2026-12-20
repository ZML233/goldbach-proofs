import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeSiteTranspose
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedAmplification
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticSplitWeights

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticAmplification.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
noncomputable def arithmeticSubsetAmplification (B L : ℕ) (τ C : ℝ)
    (w : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (B : ℝ)) * ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
    if (∏ p ∈ A, p) ∣ n ∧ (∏ p ∈ D, p) ∣ n + 1 then
      (regularCoefficientWeight B L τ C (∏ p ∈ A, p) *
        regularResidueWeight B L τ C (coefficientPrimeSet B (n / (∏ p ∈ A, p)))) *
      (regularCoefficientWeight B L τ C (∏ p ∈ D, p) *
        regularResidueWeight B L τ C (coefficientPrimeSet B ((n + 1) / (∏ p ∈ D, p)))) *
      w (∏ p ∈ A, p) (∏ p ∈ D, p) else 0

open Classical in
theorem arithmeticSubsetAmplification_eq_model {B L n : ℕ} {τ C : ℝ}
    (hB : 1 < B) (w : ℕ → ℕ → ℝ)
    (hno₁ : ∀ p ∈ auxiliaryPrimes B, ¬ p^2 ∣ n)
    (hno₂ : ∀ p ∈ auxiliaryPrimes B, ¬ p^2 ∣ n + 1) :
    arithmeticSubsetAmplification B L τ C w n =
      independentWeightedAmplification B L τ C w
        (coefficientPrimeSet B n) (coefficientPrimeSet B (n + 1)) := by
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have hS : coefficientPrimeSet B n ⊆ auxiliaryPrimes B := filter_subset _ _
  have hR : coefficientPrimeSet B (n + 1) ⊆ auxiliaryPrimes B := filter_subset _ _
  unfold arithmeticSubsetAmplification independentWeightedAmplification sitePairSplitAverage
  simp only [mul_sum]
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro D hD
  have hAP := mem_powerset.mp hA
  have hDP := mem_powerset.mp hD
  by_cases hd : (∏ p ∈ A, p) ∣ n ∧ (∏ p ∈ D, p) ∣ n + 1
  · rw [ite_eq_left hd,
      coefficientPrimeSet_quotient hAP hd.1 hno₁, coefficientPrimeSet_quotient hDP hd.2 hno₂]
    have hAS := (primeProduct_dvd_site_iff hAP).mp hd.1
    have hDR := (primeProduct_dvd_site_iff hDP).mp hd.2
    rw [regular_arithmetic_split_identity hB hS hAS, regular_arithmetic_split_identity hB hR hDR]
    by_cases h₁ : RegularPrimeSet B L τ C A <;>
    by_cases h₂ : RegularPrimeSet B L τ C D <;>
    by_cases h₃ : RegularPrimeSet B L τ C (coefficientPrimeSet B n \ A) <;>
    by_cases h₄ : RegularPrimeSet B L τ C (coefficientPrimeSet B (n + 1) \ D)
    all_goals simp only [h₁, h₂, h₃, h₄, and_self, and_false, and_true,
      ite_true, ite_false, mul_zero, zero_mul, mul_one]
    field_simp
  · rw [ite_eq_right hd, mul_zero]
    by_cases ha : A ⊆ coefficientPrimeSet B n
    · have hdn : ¬ D ⊆ coefficientPrimeSet B (n + 1) := fun hh =>
        hd ⟨(primeProduct_dvd_site_iff hAP).mpr ha, (primeProduct_dvd_site_iff hDP).mpr hh⟩
      simp only [subsetRetentionMass, hdn, ite_false, mul_zero, zero_mul]
    · simp only [subsetRetentionMass, ha, ite_false, mul_zero, zero_mul]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AdditionProgressionInterval.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def additionIntervalLower (W : ℝ) (j : ℕ) : ℕ := ⌊W/j⌋₊
noncomputable def additionIntervalUpper (W : ℝ) (j : ℕ) : ℕ := ⌊4*W/j⌋₊+1

theorem additionInterval_order {W : ℝ} {j : ℕ} (hW : 0 ≤ W) :
    additionIntervalLower W j ≤ additionIntervalUpper W j := by
  have hh : W/(j : ℝ) ≤ 4*W/j := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith
  exact (Nat.floor_mono hh).trans (Nat.le_succ _)

theorem additionInterval_contains {W : ℝ} {j z : ℕ} (hWz : W ≤ (z : ℝ))
    (hzW : (z : ℝ) ≤ 4*W) : z/j ∈ Ico (additionIntervalLower W j) (additionIntervalUpper W j) := by
  apply mem_Ico.mpr
  have hlo := Nat.floor_mono (div_le_div_of_nonneg_right hWz (Nat.cast_nonneg j))
  have hhi := Nat.floor_mono (div_le_div_of_nonneg_right hzW (Nat.cast_nonneg j))
  rw [Nat.floor_div_eq_div] at hlo hhi
  exact ⟨hlo,Nat.lt_succ_of_le hhi⟩

theorem additionInterval_denominator {W : ℝ} {j z₀ n : ℕ}
    (hj : 0 < j) (hW : 2*(j : ℝ) ≤ W)
    (hn : n ∈ Ico (additionIntervalLower W j) (additionIntervalUpper W j)) :
    W/2 ≤ (z₀ : ℝ)+(j : ℝ)*n := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hf := Nat.lt_floor_add_one (W/(j : ℝ))
  change W/(j : ℝ) < (additionIntervalLower W j : ℝ)+1 at hf
  have hmul := (div_lt_iff₀ hjr).mp hf
  have hnr : (additionIntervalLower W j : ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
  have hz₀ : (0 : ℝ) ≤ z₀ := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hnr hjr.le]

theorem additionInterval_length {W : ℝ} {j : ℕ} (hj : 0 < j) (hW : (j : ℝ) ≤ W) :
    (additionIntervalUpper W j : ℝ)-additionIntervalLower W j ≤ 5*W/j := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hW0 : 0 ≤ W := hjr.le.trans hW
  have hf := Nat.floor_le (div_nonneg (by linarith : 0 ≤ 4*W) hjr.le)
  have hlo : (0 : ℝ) ≤ additionIntervalLower W j := Nat.cast_nonneg _
  have hfrac : (1 : ℝ) ≤ W/j := (le_div_iff₀ hjr).mpr (by simpa using hW)
  dsimp only [additionIntervalUpper]
  push_cast
  linarith [show 5*W/j = 4*W/j+W/j by ring]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/NumericAdditionWeights.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem prime_product_weight_le_residue_product (S P : Finset ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hS : ∀ p ∈ S, p.Prime) (hP : ∀ p ∈ P, p.Prime) :
    q^S.card ≤ ∏ p ∈ P, residueWeight q 0 ((∏ r ∈ S, r : ℕ) : ZMod p) := by
  let n := ∏ r ∈ S, r
  have hn : n ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
  have hpf : n.primeFactors = S := Nat.primeFactors_prod hS
  have hdiv (p : ℕ) (hp : p ∈ P) : p ∣ n ↔ p ∈ S := by
    rw [← hpf,Nat.mem_primeFactors]
    simp only [hP p hp,hn,and_true,true_and,ne_eq,not_false_eq_true]
  have he (p : ℕ) (hp : p ∈ P) : residueWeight q 0 (n : ZMod p) = if p ∈ S then q else 1 := by
    simp only [residueWeight,ZMod.natCast_eq_zero_iff,hdiv p hp]
  have hs : P.filter (fun p => p ∈ S) ⊆ S := fun p hp => (mem_filter.mp hp).2
  have hh := prod_le_prod_of_subset_of_le_one₀ hs (f := fun _ : ℕ => q)
    (fun _ _ => hq) (fun _ _ _ => hq1)
  change q^S.card ≤ ∏ p ∈ P, residueWeight q 0 (n : ZMod p)
  rw [prod_congr rfl he,← prod_filter]
  simpa only [prod_const] using hh

theorem prefix_count_weight_le_residue_product (n : ℕ) (Q P : Finset ℕ)
    (hn : n ≠ 0) (hPQ : P ⊆ Q) (hP : ∀ p ∈ P, p.Prime) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    q^(n.primeFactors ∩ Q).card ≤ ∏ p ∈ P, residueWeight q 0 (n : ZMod p) := by
  let S := n.primeFactors ∩ Q
  have he (p : ℕ) (hp : p ∈ P) : residueWeight q 0 (n : ZMod p) = if p ∈ S then q else 1 := by
    have hd : p ∈ S ↔ p ∣ n := by
      simp only [S,mem_inter,Nat.mem_primeFactors,hP p hp,hn,hPQ hp,and_true,true_and,ne_eq,not_false_eq_true]
    simp only [residueWeight,ZMod.natCast_eq_zero_iff,hd]
  have hs : P.filter (fun p => p ∈ S) ⊆ S := fun p hp => (mem_filter.mp hp).2
  have hh := prod_le_prod_of_subset_of_le_one₀ hs (f := fun _ : ℕ => q)
    (fun _ _ => hq) (fun _ _ _ => hq1)
  rw [prod_congr rfl he,← prod_filter]
  simpa only [prod_const,S] using hh


theorem regular_numeric_addition_majorant {B L k n : ℕ} {τ C q : ℝ}
    (S P : Finset ℕ) (hn : n ≠ 0) (hk : k ∈ Icc 1 L)
    (hreg : RegularPrimeSet B L τ C (coefficientPrimeSet B n))
    (hP : P ⊆ primePrefix B ((k : ℝ)/L) (auxiliaryPrimes B))
    (hS : ∀ p ∈ S, p.Prime) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    q^S.card ≤ Real.exp (((((k : ℝ)/L)/2+τ)*auxiliaryLogLength B)*Real.log 2)*
      ∏ p ∈ P, residueWeight q 0 ((∏ r ∈ S, r : ℕ) : ZMod p)*residueWeight (1/2) 0 (n : ZMod p) := by
  let Q := primePrefix B ((k : ℝ)/L) (auxiliaryPrimes B)
  have hPprime (p : ℕ) (hp : p ∈ P) : p.Prime := by
    apply auxiliaryPrimes_prime B p
    have hsub : Q ⊆ auxiliaryPrimes B := by
      unfold Q primePrefix
      split_ifs
      · exact filter_subset _ _
      · exact subset_rfl
    exact hsub (hP hp)
  have hz := prime_product_weight_le_residue_product S P hq hq1 hS hPprime
  have hc := prefix_count_weight_le_residue_product n Q P hn hP hPprime (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have hncard : ((n.primeFactors ∩ Q).card : ℝ) ≤ (((k : ℝ)/L)/2+τ)*auxiliaryLogLength B := by
    have hh := (hreg.1 k hk).2
    rwa [coefficient_prefix_count hn] at hh
  have hweight : 1 ≤ Real.exp (((((k : ℝ)/L)/2+τ)*auxiliaryLogLength B)*Real.log 2)*
      (1/2 : ℝ)^(n.primeFactors ∩ Q).card := by
    have hp : (1/2 : ℝ)^(n.primeFactors ∩ Q).card =
        Real.exp (-((n.primeFactors ∩ Q).card : ℝ)*Real.log 2) := by
      rw [show -((n.primeFactors ∩ Q).card : ℝ)*Real.log 2 =
        ((n.primeFactors ∩ Q).card : ℝ)*(-Real.log 2) by ring,
        Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hp,← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  calc
    _ ≤ q^S.card*(Real.exp (((((k : ℝ)/L)/2+τ)*auxiliaryLogLength B)*Real.log 2)*
        (1/2 : ℝ)^(n.primeFactors ∩ Q).card) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hweight (pow_nonneg hq _)
    _ = Real.exp (((((k : ℝ)/L)/2+τ)*auxiliaryLogLength B)*Real.log 2)*
        (q^S.card*(1/2 : ℝ)^(n.primeFactors ∩ Q).card) := by ring
    _ ≤ Real.exp (((((k : ℝ)/L)/2+τ)*auxiliaryLogLength B)*Real.log 2)*
        ((∏ p ∈ P, residueWeight q 0 ((∏ r ∈ S, r : ℕ) : ZMod p))*
          (∏ p ∈ P, residueWeight (1/2) 0 (n : ZMod p))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact mul_le_mul hz hc (by positivity) (prod_nonneg (fun _ _ => residueWeight_nonneg _ _ hq))
    _ = _ := by rw [prod_mul_distrib]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LowAdditionGeometry.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem low_addition_equation_modEq {e j b z w c d : ℕ} (hej : e.Coprime j)
    (hz : e*z+j*c = b) (hw : e*w+j*d = b) : Nat.ModEq j z w := by
  have hez : (e*z) % j = b % j := by simpa [Nat.add_mod] using congrArg (fun n => n % j) hz
  have hew : (e*w) % j = b % j := by simpa [Nat.add_mod] using congrArg (fun n => n % j) hw
  exact Nat.ModEq.cancel_left_of_coprime hej.symm (hez.trans hew.symm)

theorem low_addition_equation_progression {e j b w d : ℕ} (hj : 0 < j) (hej : e.Coprime j)
    (hw : e*w+j*d = b) :
    ∃ (z₀ : ℕ) (c₀ : ℤ), z₀ < j ∧
      (e : ℤ)*z₀+(j : ℤ)*c₀ = b ∧
      ∀ (z c : ℕ), e*z+j*c = b →
        z = z₀+j*(z/j) ∧ (c : ℤ) = c₀-(e : ℤ)*((z/j : ℕ) : ℤ) := by
  let z₀ := w % j
  let c₀ : ℤ := (d : ℤ)+(e : ℤ)*((w/j : ℕ) : ℤ)
  have hwdecomp : w = z₀+j*(w/j) := (Nat.mod_add_div w j).symm
  have hwInt : (e : ℤ)*w+(j : ℤ)*d = b := by exact_mod_cast hw
  have hwdecInt : (w : ℤ) = z₀+(j : ℤ)*((w/j : ℕ) : ℤ) := by exact_mod_cast hwdecomp
  have hbase : (e : ℤ)*z₀+(j : ℤ)*c₀ = b := by
    dsimp only [c₀]
    simp only [Int.natCast_ediv] at hwdecInt ⊢
    linear_combination hwInt-(e : ℤ)*hwdecInt
  refine ⟨z₀,c₀,Nat.mod_lt _ hj,hbase,?_⟩
  intro z c hz
  have hmod : z % j = w % j := low_addition_equation_modEq hej hz hw
  have hzdec : z = z₀+j*(z/j) := by
    change z = w % j+j*(z/j)
    rw [← hmod]
    exact (Nat.mod_add_div z j).symm
  refine ⟨hzdec,?_⟩
  have hzInt : (e : ℤ)*z+(j : ℤ)*c = b := by exact_mod_cast hz
  have hzdecInt : (z : ℤ) = z₀+(j : ℤ)*((z/j : ℕ) : ℤ) := by exact_mod_cast hzdec
  apply mul_left_cancel₀ (show (j : ℤ) ≠ 0 by exact_mod_cast hj.ne')
  simp only [Int.natCast_ediv] at hzdecInt ⊢
  linear_combination hzInt-hbase-(e : ℤ)*hzdecInt

theorem low_addition_progression_good_primes {B e j b z₀ : ℕ} {g : ℝ}
    (he : 0 < e) (hb : 0 < b) (hj : 0 < j) (hcut : j ≤ auxiliaryCutoff B)
    {c : ℤ} (hbase : (e : ℤ)*z₀+(j : ℤ)*c = b) :
    ∀ p ∈ primePrefix B g (auxiliaryPrimes B) \ additionExcludedPrimes B e b,
      (j : ZMod p) ≠ 0 ∧ (-(e : ℤ) : ZMod p) ≠ 0 ∧
        (z₀ : ZMod p)*(-(e : ℤ) : ZMod p)-(c : ZMod p)*j ≠ 0 := by
  have hbase' : (e : ℤ)*z₀ = b+(j : ℤ)*(-c) := by linarith
  intro p hp
  obtain ⟨hj,he,hd⟩ := addition_progression_good_primes he hb hj hcut hbase' p hp
  refine ⟨hj,?_,?_⟩
  · simpa only [Int.cast_neg,Int.cast_natCast,neg_ne_zero] using he
  · have hid : (z₀ : ZMod p)*(-(e : ℤ) : ZMod p)-(c : ZMod p)*j =
        -((z₀ : ZMod p)*e-((-c : ℤ) : ZMod p)*j) := by
      simp only [Int.cast_neg,Int.cast_natCast]
      ring
    rw [hid]
    exact neg_ne_zero.mpr hd

end JointDickman

end OAI

end
