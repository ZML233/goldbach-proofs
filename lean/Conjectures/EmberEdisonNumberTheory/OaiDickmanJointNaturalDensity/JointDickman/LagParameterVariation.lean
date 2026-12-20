import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeTaylor
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeDigitCRT
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphEdgeSwap

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientDigitEvents.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs Classical

noncomputable def primeDigitMass (B : ℕ) [∀ p : auxiliaryPrimes B, NeZero p.val]
    (t : ∀ p : auxiliaryPrimes B, ZMod p.val) : ℝ :=
  finiteProductMass (fun (p : auxiliaryPrimes B) (_ : ZMod p.val) => 1/(p.val : ℝ)) t

theorem primeDigitMass_nonneg (B : ℕ) [∀ p : auxiliaryPrimes B, NeZero p.val]
    (t : ∀ p : auxiliaryPrimes B, ZMod p.val) : 0 ≤ primeDigitMass B t :=
  finiteProductMass_nonneg _ (fun _ _ => by positivity) t

theorem prime_digit_test_bound {B : ℕ} [∀ p : auxiliaryPrimes B, NeZero p.val]
    (p : auxiliaryPrimes B) (z c : ℤ) (hc : ¬ (p.val : ℤ) ∣ c) :
    finiteProbability (primeDigitMass B) (fun t =>
      (p.val : ℤ)^2 ∣ z+(p.val : ℤ)*c*((t p).val : ℤ)) ≤ 1/(p.val : ℝ) := by
  let : Fact p.val.Prime := ⟨auxiliaryPrimes_prime B p.val p.property⟩
  have hone (q : auxiliaryPrimes B) :
      (∑ _t : ZMod q.val, 1/(q.val : ℝ)) = 1 := by
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    have hq : (q.val : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q.val)
    field_simp
  let f := fun t : ZMod p.val =>
    if (p.val : ℤ)^2 ∣ z+(p.val : ℤ)*c*(t.val : ℤ) then (1 : ℝ) else 0
  have hb : finiteExpectation (fun _ : ZMod p.val => 1/(p.val : ℝ)) f ≤ 1/(p.val : ℝ) := by
    have h := prime_square_digit_probability_le z c hc
    convert h using 1
    simp only [finiteExpectation,f,mul_ite,mul_one,mul_zero,sum_div,ite_div,zero_div]
  have hh := (finiteProduct_expectation_coordinate _ hone p f).trans_le hb
  rw [finiteProbability_eq_indicator_mean]
  convert hh using 1
  apply congrArg (finiteExpectation (primeDigitMass B))
  funext t
  dsimp only [f]
  split_ifs <;> rfl

noncomputable def coefficientDigitTest {M : ℕ} (B : ℕ) (e : BlockCandidateIndex M)
    (r t : ∀ p : auxiliaryPrimes B, ZMod p.val) (p : ℕ) : Prop :=
  if hp : p ∈ auxiliaryPrimes B then
    p ∣ candidateLow e*candidateHigh e ∧
    (p : ℤ)^2 ∣ (candidateQuotient e : ℤ)*
      ((r ⟨p,hp⟩).val+(p : ℤ)*(t ⟨p,hp⟩).val+(e.1.1.val+1))-candidateLow e
  else False

theorem coefficient_digit_single_bound {B L T H M : ℕ} {τ C : ℝ}
    [∀ p : auxiliaryPrimes B, NeZero p.val]
    {e : BlockCandidateIndex M} (he : BlockCandidateAdmissible B L T H τ C e)
    (r : ∀ p : auxiliaryPrimes B, ZMod p.val) {p : ℕ} (hp : p ∈ auxiliaryPrimes B) :
    finiteProbability (primeDigitMass B) (fun t => coefficientDigitTest B e r t p) ≤ 1/(p : ℝ) := by
  by_cases hd : p ∣ candidateLow e*candidateHigh e
  · have hcop := he.2.2.2.2.2.2.1.mul_left he.2.2.2.2.2.2.2.1
    have hc : ¬ p ∣ candidateQuotient e :=
      (auxiliaryPrimes_prime B p hp).coprime_iff_not_dvd.mp (hcop.coprime_dvd_left hd)
    have hc' : ¬ (p : ℤ) ∣ (candidateQuotient e : ℤ) := by exact_mod_cast hc
    have hh := prime_digit_test_bound (B := B) ⟨p,hp⟩
      ((candidateQuotient e : ℤ)*((r ⟨p,hp⟩).val+(e.1.1.val+1))-candidateLow e)
      (candidateQuotient e) hc'
    convert hh using 1
    apply congrArg (finiteProbability (primeDigitMass B))
    funext t
    apply propext
    simp only [coefficientDigitTest,dite_eq_left hp,hd,true_and]
    ring_nf
  · have hz : finiteProbability (primeDigitMass B) (fun t => coefficientDigitTest B e r t p) = 0 := by
      simp [coefficientDigitTest,hp,hd,finiteProbability]
    rw [hz]
    positivity

def CoefficientDigitEvent {M : ℕ} (B : ℕ) (I : Finset (BlockCandidateIndex M))
    (r t : ∀ p : auxiliaryPrimes B, ZMod p.val) : Prop :=
  ∃ e ∈ I, ∃ p ∈ candidateCoefficientPrimes B e, coefficientDigitTest B e r t p


theorem coefficient_digit_event_bound {B L T H M : ℕ} {τ C : ℝ}
    [∀ p : auxiliaryPrimes B, NeZero p.val]
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    (hP : 0 < auxiliaryCutoff B) (I : Finset (BlockCandidateIndex M))
    (he : ∀ e ∈ I, BlockCandidateAdmissible B L T H τ C e)
    (r : ∀ p : auxiliaryPrimes B, ZMod p.val) :
    finiteProbability (primeDigitMass B) (CoefficientDigitEvent B I r) ≤
      12*(I.card : ℝ)*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) := by
  have hw := primeDigitMass_nonneg B
  calc
    _ ≤ ∑ e ∈ I, finiteProbability (primeDigitMass B)
        (fun t => ∃ p ∈ candidateCoefficientPrimes B e, coefficientDigitTest B e r t p) :=
      finiteProbability_exists_mem _ hw I _
    _ ≤ ∑ e ∈ I, ∑ p ∈ candidateCoefficientPrimes B e,
        finiteProbability (primeDigitMass B) (fun t => coefficientDigitTest B e r t p) :=
      sum_le_sum (fun e _ => finiteProbability_exists_mem _ hw _ _)
    _ ≤ ∑ e ∈ I, ∑ p ∈ candidateCoefficientPrimes B e, 1/(p : ℝ) := by
      apply sum_le_sum
      intro e hei
      apply sum_le_sum
      intro p hp
      exact coefficient_digit_single_bound (he e hei) r ((mem_candidateCoefficientPrimes e).mp hp).1
    _ ≤ ∑ _e ∈ I, 12*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) :=
      sum_le_sum (fun e hei => candidateCoefficientPrimes_mass hB hT hM hP (he e hei))
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ArithmeticCoefficientHits.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

def ArithmeticCoefficientHit {M : ℕ} (B : ℕ) (I : Finset (BlockCandidateIndex M))
    (m : BlockCandidateIndex M → ℕ) : Prop :=
  ∃ e ∈ I, ∃ p ∈ candidateCoefficientPrimes B e, p ∣ m e

noncomputable def arithmeticFirstDigits (B u : ℕ) : ∀ p : auxiliaryPrimes B, ZMod p.val :=
  fun p => (primeDigits p.val (u : ZMod (p.val^2))).1

noncomputable def arithmeticSecondDigits (B u : ℕ) : ∀ p : auxiliaryPrimes B, ZMod p.val :=
  fun p => (primeDigits p.val (u : ZMod (p.val^2))).2

theorem arithmetic_coefficient_hit_implies_digit {B L T H M u : ℕ} {τ C : ℝ}
    (I : Finset (BlockCandidateIndex M)) (m : BlockCandidateIndex M → ℕ)
    (he : ∀ e ∈ I, BlockCandidateAdmissible B L T H τ C e)
    (heq : ∀ e ∈ I, candidateHigh e*candidateLow e*m e+candidateLow e =
      candidateQuotient e*(u+(e.1.1.val+1)))
    (hhit : ArithmeticCoefficientHit B I m) :
    CoefficientDigitEvent B I (arithmeticFirstDigits B u) (arithmeticSecondDigits B u) := by
  obtain ⟨e,hei,p,hpc,hpm⟩ := hhit
  obtain ⟨hp,hl|hh|hc⟩ := (mem_candidateCoefficientPrimes e).mp hpc
  all_goals
    let : Fact p.Prime := ⟨auxiliaryPrimes_prime B p hp⟩
    have hpcop := he e hei
  case inr.inr =>
    have hpn : ¬ p ∣ candidateLow e :=
      (auxiliaryPrimes_prime B p hp).coprime_iff_not_dvd.mp
        (hpcop.2.2.2.2.2.2.1.symm.coprime_dvd_left hc)
    exact False.elim (affine_quotient_no_third_coefficient (heq e hei) hpn hc hpm)
  all_goals
    have hab : p ∣ candidateLow e*candidateHigh e := by
      first | exact dvd_mul_of_dvd_left hl _ | exact dvd_mul_of_dvd_right hh _
    refine ⟨e,hei,p,hpc,?_⟩
    simp only [coefficientDigitTest,dite_eq_left hp]
    refine ⟨hab,?_⟩
    have hd : (p : ℤ)^2 ∣ (candidateQuotient e : ℤ)*((u : ℤ)+(e.1.1.val+1))-candidateLow e := by
      have hm : p^2 ∣ candidateHigh e*candidateLow e*m e := by
        simpa only [pow_two,mul_comm (candidateLow e) (candidateHigh e)] using Nat.mul_dvd_mul hab hpm
      have hm' : (p : ℤ)^2 ∣ (candidateHigh e : ℤ)*candidateLow e*m e := by exact_mod_cast hm
      have heq' : (candidateHigh e : ℤ)*candidateLow e*m e+candidateLow e =
          (candidateQuotient e : ℤ)*((u : ℤ)+(e.1.1.val+1)) := by exact_mod_cast heq e hei
      have hz : (candidateQuotient e : ℤ)*((u : ℤ)+(e.1.1.val+1))-candidateLow e =
          (candidateHigh e : ℤ)*candidateLow e*m e := by linear_combination -heq'
      rwa [hz]
    exact (prime_square_affine_digits u (candidateQuotient e) (candidateLow e) (e.1.1.val+1)).mp hd

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/LagParameterVariation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

theorem reciprocal_lag_difference {T η x y : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hx : η*T ≤ x) (hy : η*T ≤ y) :
    |T/x-T/y| ≤ |x-y|/(η^2*T) := by
  have hx0 : 0 < x := (mul_pos hη hT).trans_le hx
  have hy0 : 0 < y := (mul_pos hη hT).trans_le hy
  have hxy : η^2*T^2 ≤ x*y := by
    have hh := mul_le_mul hx hy (mul_pos hη hT).le hx0.le
    nlinarith
  have he : T/x-T/y = T*(y-x)/(x*y) := by field_simp
  rw [he,abs_div,abs_mul,abs_of_pos hT,abs_of_pos (mul_pos hx0 hy0),abs_sub_comm y x]
  have hb := div_le_div_of_nonneg_left (mul_nonneg hT.le (abs_nonneg (x-y)))
    (by positivity : 0 < η^2*T^2) hxy
  refine hb.trans_eq ?_
  field_simp

end JointDickman

end OAI

end
