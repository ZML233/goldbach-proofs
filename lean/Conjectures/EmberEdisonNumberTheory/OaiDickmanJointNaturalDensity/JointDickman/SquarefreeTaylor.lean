import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidateExpectedDegree
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeDigitCRT
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphEdgeSwap
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorCutoff
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeCharacterEuler
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SignedLagMass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceTail
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FractionalPowerBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/CandidateCoefficientPrimes.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def candidateCoefficientPrimes {M : ℕ} (B : ℕ)
    (e : BlockCandidateIndex M) : Finset ℕ :=
  auxiliaryDivisors B (candidateLow e : ℤ) ∪
    auxiliaryDivisors B (candidateHigh e : ℤ) ∪
    auxiliaryDivisors B (candidateQuotient e : ℤ)

theorem mem_candidateCoefficientPrimes {B M p : ℕ} (e : BlockCandidateIndex M) :
    p ∈ candidateCoefficientPrimes B e ↔ p ∈ auxiliaryPrimes B ∧
      (p ∣ candidateLow e ∨ p ∣ candidateHigh e ∨ p ∣ candidateQuotient e) := by
  simp only [candidateCoefficientPrimes,auxiliaryDivisors,mem_union,mem_filter,
    Int.natAbs_natCast]
  tauto

theorem candidateCoefficientPrimes_mass {B L T H M : ℕ} {τ C : ℝ}
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    (hP : 0 < auxiliaryCutoff B) {e : BlockCandidateIndex M}
    (he : BlockCandidateAdmissible B L T H τ C e) :
    (∑ p ∈ candidateCoefficientPrimes B e, 1/(p : ℝ)) ≤
      12*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) := by
  have hl : (∑ p ∈ auxiliaryDivisors B (candidateLow e : ℤ), 1/(p : ℝ)) ≤
      5*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) := by
    have hh := auxiliaryDivisors_mass (candidateSiteValue_ne_zero hB he e.1.1)
      (candidateSiteValue_size hB hT hM he e.1.1) hP
    simpa only [candidateSiteValue_low] using hh
  have hh : (∑ p ∈ auxiliaryDivisors B (candidateHigh e : ℤ), 1/(p : ℝ)) ≤
      5*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) := by
    have hh := auxiliaryDivisors_mass (candidateSiteValue_ne_zero hB he e.1.2)
      (candidateSiteValue_size hB hT hM he e.1.2) hP
    simpa only [candidateSiteValue_high he] using hh
  have hc : (∑ p ∈ auxiliaryDivisors B (candidateQuotient e : ℤ), 1/(p : ℝ)) ≤
      2*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) := by
    apply auxiliaryDivisors_mass (by exact_mod_cast he.2.2.2.1.ne') _ hP
    simpa only [Int.natAbs_natCast] using (candidate_quotient_exp_bounds he).2
  unfold candidateCoefficientPrimes
  calc
    _ ≤ ((∑ p ∈ auxiliaryDivisors B (candidateLow e : ℤ), 1/(p : ℝ))+
        ∑ p ∈ auxiliaryDivisors B (candidateHigh e : ℤ), 1/(p : ℝ))+
        ∑ p ∈ auxiliaryDivisors B (candidateQuotient e : ℤ), 1/(p : ℝ) :=
      (sum_union_le_nonneg _ _ (fun p : ℕ => 1/(p : ℝ)) (fun _ => by positivity)).trans
        (add_le_add (sum_union_le_nonneg _ _ (fun p : ℕ => 1/(p : ℝ))
          (fun _ => by positivity)) le_rfl)
    _ ≤ 5*(B : ℝ)/(Real.log 2*auxiliaryCutoff B)+
        5*(B : ℝ)/(Real.log 2*auxiliaryCutoff B)+
        2*(B : ℝ)/(Real.log 2*auxiliaryCutoff B) := add_le_add (add_le_add hl hh) hc
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SmoothArithmeticTensor.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def geometricSmoothArithmeticSum (B j : ℕ) (a b l u T t : ℝ)
    (S : Finset ℤ) (W : ℤ → ℝ → ℝ → ℝ → ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) : ℝ :=
  B*∑ k ∈ S,
    ∑ c ∈ Ioc ⌊l*(Real.exp ((k : ℝ)*t)/T)⌋₊ ⌊u*(Real.exp ((k : ℝ)*t)/T)⌋₊,
    ∑ n₂ ∈ Ioc ⌊a*Real.exp ((k : ℝ)*t)⌋₊ ⌊b*Real.exp ((k : ℝ)*t)⌋₊,
    ∑ n₁ ∈ Ioc ⌊a*Real.exp ((k : ℝ)*t)⌋₊ ⌊b*Real.exp ((k : ℝ)*t)⌋₊,
      if n₁ = n₂+j*c then
        signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) n₁*
        signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) n₂*
        coefficientWeight B c*
        W k (n₁/Real.exp ((k : ℝ)*t)) (n₂/Real.exp ((k : ℝ)*t))
          (c/(Real.exp ((k : ℝ)*t)/T))
      else 0

theorem geometricSmoothArithmeticSum_separated (B j : ℕ) (a b l u T t : ℝ)
    (S : Finset ℤ) (r : ℤ → ℝ) (w₁ w₂ w₃ : ℝ → ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    geometricSmoothArithmeticSum B j a b l u T t S
      (fun k x y z => r k*w₁ x*w₂ y*w₃ z) g h =
      weightedGeometricArithmeticSum B j a b l u T t S r g h w₁ w₂ w₃ := by
  unfold geometricSmoothArithmeticSum weightedGeometricArithmeticSum
  simp only [mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro n₂ _
  apply sum_congr rfl
  intro n₁ _
  split_ifs <;> ring

theorem geometricSmoothArithmeticSum_sum {ι : Type*} (I : Finset ι)
    (B j : ℕ) (a b l u T t : ℝ) (S : Finset ℤ)
    (W : ι → ℤ → ℝ → ℝ → ℝ → ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    geometricSmoothArithmeticSum B j a b l u T t S
      (fun k x y z => ∑ d ∈ I, W d k x y z) g h =
      ∑ d ∈ I, geometricSmoothArithmeticSum B j a b l u T t S (W d) g h := by
  classical
  unfold geometricSmoothArithmeticSum
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro c _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro n₂ _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro n₁ _
  split_ifs <;> simp [mul_sum]

theorem geometricSmoothArithmeticSum_tensor (P : MvPolynomial (Fin 4) ℝ)
    (s : ℤ → ℝ) (B j : ℕ) (a b l u T t : ℝ) (S : Finset ℤ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    geometricSmoothArithmeticSum B j a b l u T t S
      (fun k x y z => MvPolynomial.eval ![x,y,z,s k] P*
        tensorBoxBump x*tensorBoxBump y*tensorBoxBump z) g h =
      ∑ d ∈ P.support, weightedGeometricArithmeticSum B j a b l u T t S
        (fun k => P.coeff d*(s k)^(d 3)) g h
        (tensorPowerFactor (d 0)) (tensorPowerFactor (d 1)) (tensorPowerFactor (d 2)) := by
  simp_rw [tensor_polynomial_expansion]
  rw [geometricSmoothArithmeticSum_sum]
  apply sum_congr rfl
  intro d _
  exact geometricSmoothArithmeticSum_separated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SmoothArithmeticError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem geometricSmoothArithmeticSum_sub (B j : ℕ) (a b l u T t : ℝ)
    (S : Finset ℤ) (W V : ℤ → ℝ → ℝ → ℝ → ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    geometricSmoothArithmeticSum B j a b l u T t S (fun k x y z => W k x y z-V k x y z) g h =
      geometricSmoothArithmeticSum B j a b l u T t S W g h-
        geometricSmoothArithmeticSum B j a b l u T t S V g h := by
  unfold geometricSmoothArithmeticSum
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n₂ _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n₁ _
  split_ifs <;> ring

theorem geometricSmoothArithmeticSum_smul (B j : ℕ) (a b l u T t : ℝ)
    (S : Finset ℤ) (W : ℤ → ℝ → ℝ → ℝ → ℝ) (r : ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    geometricSmoothArithmeticSum B j a b l u T t S (fun k x y z => r*W k x y z) g h =
      r*geometricSmoothArithmeticSum B j a b l u T t S W g h := by
  unfold geometricSmoothArithmeticSum
  simp only [mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro n₂ _
  apply sum_congr rfl
  intro n₁ _
  split_ifs <;> ring

theorem geometricSmoothArithmeticSum_abs_le (B j : ℕ) (a b l u T t : ℝ)
    (S : Finset ℤ) (W V : ℤ → ℝ → ℝ → ℝ → ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1)
    (hWV : ∀ k ∈ S, ∀ x y z, |W k x y z| ≤ V k x y z) :
    |geometricSmoothArithmeticSum B j a b l u T t S W g h| ≤
      geometricSmoothArithmeticSum B j a b l u T t S V (fun _ => 1) (fun _ => 1) := by
  have hmass (f : (auxiliaryPrimes B → Bool) → ℝ) (hf : ∀ x, |f x| ≤ 1) (n : ℕ) :
      |signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) f) n| ≤
        signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) (fun _ => 1)) n := by
    have hunit : subsetSiteTest (auxiliaryPrimes B) (fun _ => 1) = (fun _ => 1) := rfl
    rw [hunit,signedSplitProductMass_one]
    exact signedSplitProductMass_abs_le (auxiliaryPrimes_prime B) (fun _ _ => hf _) n
  have hmass0 (n : ℕ) :
      0 ≤ signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) (fun _ => 1)) n :=
    (abs_nonneg _).trans (hmass (fun _ => 1) (by simp) n)
  unfold geometricSmoothArithmeticSum
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg B)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro k hk
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro c _
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro n₂ _
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro n₁ _
  split_ifs
  · simp only [abs_mul,abs_of_nonneg (coefficientWeight_nonneg B c)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul (hmass g hg n₁) (hmass h hh n₂)
        (abs_nonneg _) (hmass0 _)) (coefficientWeight_nonneg B c))
      (hWV k hk _ _ _) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (hmass0 n₁) (hmass0 n₂)) (coefficientWeight_nonneg B c))
  · simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LogarithmicBoundaryWidths.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem logarithmic_boundary_widths {x η δ : ℝ} (hx : 0 ≤ x)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    x * (Real.exp (η * δ) - 1) ≤ 2 * η * δ * x ∧
      x * Real.exp δ - x * Real.exp ((1 - η) * δ) ≤ 6 * η * δ * x := by
  have ht : 0 ≤ η * δ := mul_nonneg hη hδ
  have ht1 : η * δ ≤ 1 := (mul_le_mul hη1 hδ1 hδ (by norm_num)).trans_eq (one_mul 1)
  have hp := Real.abs_exp_sub_one_le (show |η * δ| ≤ 1 by rwa [abs_of_nonneg ht])
  have hm := Real.abs_exp_sub_one_le (show |-(η * δ)| ≤ 1 by simpa only [abs_neg, abs_of_nonneg ht] using ht1)
  have hlo : Real.exp (η * δ) - 1 ≤ 2 * η * δ := by
    rw [abs_of_nonneg ht] at hp
    exact (le_abs_self _).trans (by simpa only [mul_assoc] using hp)
  have hhi : 1 - Real.exp (-(η * δ)) ≤ 2 * η * δ := by
    rw [abs_neg, abs_of_nonneg ht] at hm
    have hh := (neg_le_abs (Real.exp (-(η * δ)) - 1)).trans hm
    linarith
  have hexp : Real.exp δ ≤ 3 :=
    (Real.exp_le_exp.mpr hδ1).trans Real.exp_one_lt_three.le
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hlo hx]
  · have he : Real.exp ((1 - η) * δ) = Real.exp δ * Real.exp (-(η * δ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    have hmul := mul_le_mul_of_nonneg_left hhi (mul_nonneg hx (Real.exp_pos δ).le)
    have hcap := mul_le_mul_of_nonneg_right hexp (mul_nonneg hx ht)
    nlinarith

lemma nat_interval_card_le_length {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((Ioc ⌊a⌋₊ ⌊b⌋₊).card : ℝ) ≤ b - a + 1 := by
  have he : a + (b - a) = b := by ring
  simpa only [he] using mellin_short_interval_card_le ha (sub_nonneg.mpr hab)

theorem logarithmic_boundary_card {x η δ : ℝ} (hx : 0 ≤ x)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ((Ioc ⌊x⌋₊ ⌊x * Real.exp (η * δ)⌋₊).card : ℝ) +
      ((Ioc ⌊x * Real.exp ((1 - η) * δ)⌋₊ ⌊x * Real.exp δ⌋₊).card : ℝ) ≤
        8 * η * δ * x + 2 := by
  have hlo : x ≤ x * Real.exp (η * δ) := by
    have hh : 1 ≤ Real.exp (η * δ) := Real.one_le_exp_iff.mpr (mul_nonneg hη hδ)
    nlinarith
  have hhi : x * Real.exp ((1 - η) * δ) ≤ x * Real.exp δ := by
    apply mul_le_mul_of_nonneg_left _ hx
    apply Real.exp_le_exp.mpr
    nlinarith
  have hcount1 := nat_interval_card_le_length hx hlo
  have hcount2 := nat_interval_card_le_length
    (mul_nonneg hx (Real.exp_pos _).le) hhi
  obtain ⟨hw1, hw2⟩ := logarithmic_boundary_widths hx hη hη1 hδ hδ1
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LogarithmicWindowFreeze.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open PublishedInputs

theorem shortAverage_le_fixed_logarithmic_window (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {X H ε x : ℝ} (hX : 0 < X) (hH : 1 ≤ H)
    (hx : x ∈ Set.Icc X ((1 + ε) * X)) :
    ‖complexShortAverage f H x‖ ≤
      ‖logarithmicWindowAverage f (Real.log ((X + H) / X)) (Real.log x)‖ +
        (3 * ε + 3 / H + H / X + 1 / X) := by
  have hx0 : 0 < x := hX.trans_le hx.1
  have hH0 : 0 < H := by linarith
  let K : ℝ := H * x / X
  have hK0 : 0 < K := div_pos (mul_pos hH0 hx0) hX
  have hHK : H ≤ K := by
    apply (le_div_iff₀ hX).mpr
    nlinarith [mul_le_mul_of_nonneg_left hx.1 hH0.le]
  have hKupper : K ≤ (1 + ε) * H := by
    apply (div_le_iff₀ hX).mpr
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hH0.le]
  have hratio : (x + K) / x = (X + H) / X := by
    dsimp [K]
    field_simp
  have hlog := norm_shortAverage_le_logarithmic f hf hx0 hK0
  rw [hratio] at hlog
  have hdiff := shortAverage_length_difference f hf hx0.le hH hHK
  have herror : 3 * (K - H + 1) / H ≤ 3 * ε + 3 / H := by
    calc
      _ ≤ 3 * (ε * H + 1) / H := by gcongr; linarith
      _ = _ := by field_simp
  have hweight : (K + 1) / x = H / X + 1 / x := by
    dsimp [K]
    field_simp
  have hinv : 1 / x ≤ 1 / X := one_div_le_one_div_of_le hX hx.1
  calc
    _ = ‖(complexShortAverage f H x - complexShortAverage f K x) +
        complexShortAverage f K x‖ := by rw [sub_add_cancel]
    _ ≤ ‖complexShortAverage f H x - complexShortAverage f K x‖ +
        ‖complexShortAverage f K x‖ := norm_add_le _ _
    _ ≤ 3 * (K - H + 1) / H +
        (‖logarithmicWindowAverage f (Real.log ((X + H) / X)) (Real.log x)‖ +
          (K + 1) / x) := add_le_add hdiff hlog
    _ ≤ _ := by rw [hweight]; linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LogarithmicEnergyTransfer.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory
open scoped SchwartzMap

theorem schwartz_logarithmic_energy_le (P : 𝓢(ℝ, ℂ)) {X Y : ℝ}
    (hX : 0 < X) (hXY : X ≤ Y) (δ : ℝ) :
    (∫ x in X..Y, ‖P (Real.log x + δ)‖ ^ 2) ≤
      Y * ∫ v : ℝ, ‖P v‖ ^ 2 := by
  let Q : ℝ → ℝ := fun v => ‖P (v + δ)‖ ^ 2
  have hQ : Continuous Q := (P.continuous.comp (continuous_id.add_const δ)).norm.pow 2
  have hlog : ContinuousOn Real.log (Set.uIcc X Y) := by
    rw [Set.uIcc_of_le hXY]
    intro x hx
    exact (Real.continuousAt_log (hX.trans_le hx.1).ne').continuousWithinAt
  have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc X Y) := by
    apply continuousOn_id.inv₀
    intro x hx
    rw [Set.uIcc_of_le hXY] at hx
    exact (hX.trans_le hx.1).ne'
  have hG : ContinuousOn (fun x => Q (Real.log x)) (Set.uIcc X Y) :=
    hQ.comp_continuousOn hlog
  have hchange : (∫ x in X..Y, Q (Real.log x) * x⁻¹) =
      ∫ v in Real.log X..Real.log Y, Q v := by
    apply intervalIntegral.integral_comp_mul_deriv (f := Real.log) (f' := fun x => x⁻¹) (g := Q)
    · intro x hx
      rw [Set.uIcc_of_le hXY] at hx
      exact Real.hasDerivAt_log (hX.trans_le hx.1).ne'
    · exact hinv
    · exact hQ
  have hbound : (∫ x in X..Y, Q (Real.log x)) ≤
      Y * ∫ v in Real.log X..Real.log Y, Q v := by
    rw [← hchange, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hXY hG.intervalIntegrable
      ((continuousOn_const.mul (hG.mul hinv)).intervalIntegrable)
    intro x hx
    have hx0 : 0 < x := hX.trans_le hx.1
    have hratio : 1 ≤ Y * x⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (one_le_div hx0).mpr hx.2
    have hq : 0 ≤ Q (Real.log x) := sq_nonneg _
    change Q (Real.log x) ≤ Y * (Q (Real.log x) * x⁻¹)
    nlinarith [mul_le_mul_of_nonneg_left hratio hq]
  have hI : Integrable Q := by
    have hp := (P.memLp 2).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    exact hp.comp_add_right δ
  have hwhole : (∫ v in Real.log X..Real.log Y, Q v) ≤ ∫ v : ℝ, Q v := by
    rw [intervalIntegral.integral_of_le (Real.log_le_log hX hXY)]
    exact setIntegral_le_integral hI (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
  have heq : (∫ v : ℝ, Q v) = ∫ v : ℝ, ‖P v‖ ^ 2 :=
    integral_add_right_eq_self (fun v : ℝ => ‖P v‖ ^ 2) δ
  exact hbound.trans ((mul_le_mul_of_nonneg_left hwhole (hX.trans_le hXY).le).trans_eq
    (congrArg (Y * ·) heq))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeDamping.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma prime_reciprocal_damping {p δ : ℝ} (hp : 1 ≤ p) (_hδ : 0 ≤ δ) :
    p⁻¹ - p^(-(1+δ)) ≤ δ*(Real.log p/p) := by
  have hp0 : 0 < p := by linarith
  have he := Real.add_one_le_exp (-(δ*Real.log p))
  have hr : p^(-(1+δ)) = p⁻¹*Real.exp (-(δ*Real.log p)) := by
    rw [show -(1+δ) = -1 + -δ by ring,Real.rpow_add hp0,Real.rpow_neg_one,
      Real.rpow_def_of_pos hp0]
    congr 2
    ring
  rw [hr]
  have hm := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hp0.le)
  change p⁻¹ * (-(δ*Real.log p)+1) ≤ p⁻¹ * Real.exp (-(δ*Real.log p)) at hm
  rw [div_eq_mul_inv]
  nlinarith

lemma primeCutoff_log_reciprocal_bound {X : ℝ} (hX : 1 ≤ X) :
    (∑ p ∈ primeCutoff X, Real.log p.val/(p.val:ℝ)) ≤
      Real.log X + (Real.log 4+4) := by
  rw [primeCutoff_sum (fun p : ℕ => Real.log (p:ℝ)/(p:ℝ)),prime_filter_Icc_eq_Ioc,
    Erdos970.Mertens.sum_log_prime_div_eq]
  linarith [Erdos970.Mertens.E₁p.le hX]

lemma primeCutoff_damping_bound {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 ≤ δ) :
    (∑ p ∈ primeCutoff X, (p.val:ℝ)⁻¹) -
      (∑ p ∈ primeCutoff X, (p.val:ℝ)^(-(1+δ))) ≤
      δ*(Real.log X+(Real.log 4+4)) := by
  calc
    _ = ∑ p ∈ primeCutoff X, ((p.val:ℝ)⁻¹-(p.val:ℝ)^(-(1+δ))) := by
      rw [sum_sub_distrib]
    _ ≤ ∑ p ∈ primeCutoff X, δ*(Real.log p.val/(p.val:ℝ)) := by
      apply sum_le_sum
      intro p _
      exact prime_reciprocal_damping (by exact_mod_cast p.property.one_le) hδ
    _ = δ*∑ p ∈ primeCutoff X, Real.log p.val/(p.val:ℝ) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (primeCutoff_log_reciprocal_bound hX) hδ

lemma primeCutoff_log_scale_damping {X : ℝ} (hX : 2 ≤ X) :
    (∑ p ∈ primeCutoff X, (p.val:ℝ)⁻¹) -
      (∑ p ∈ primeCutoff X, (p.val:ℝ)^(-(1+1/Real.log X))) ≤
      1+(Real.log 4+4)/Real.log 2 := by
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ Real.log 4+4 := by positivity
  calc
    _ ≤ (1/Real.log X)*(Real.log X+(Real.log 4+4)) :=
      primeCutoff_damping_bound (by linarith) (by positivity)
    _ = 1+(Real.log 4+4)/Real.log X := by field_simp
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left hC hlog2
      (Real.log_le_log (by norm_num) hX)) _

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeEulerAtOne.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

 theorem squarefreePrimeLog_one {z : ℝ} (hz : 0 ≤ z) (p : Nat.Primes) :
    squarefreePrimeLog z 1 p = (Real.log (squarefreeEulerFactor z p.val) : ℂ) := by
  have hp0 : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hp1 : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hsub : 0 < 1-1/(p.val:ℝ) := by
    have := (div_lt_one hp0).mpr hp1
    linarith
  have hadd : 0 < 1+z/(p.val:ℝ) := by positivity
  rw [squarefreeEulerFactor,Real.log_mul hadd.ne' (Real.rpow_pos_of_pos hsub z).ne',Real.log_rpow hsub]
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_log hadd.le,Complex.ofReal_log hsub.le]
  simp only [squarefreePrimeLog,squarefreeEulerLog,Complex.cpow_neg_one]
  push_cast
  simp only [div_eq_mul_inv,one_mul]

 theorem squarefreeEuler_log_summable {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable (fun p : Nat.Primes => Real.log (squarefreeEulerFactor z p.val)) := by
  convert! (primeEulerFactor_log_summable hz hz1).subtype Nat.Prime using 1
  ext p
  simp only [Function.comp_def,primeEulerFactor,p.property,ite_true]

 theorem squarefreeAnalyticFactor_one {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    squarefreeAnalyticFactor z 1 = (∏' p : Nat.Primes, squarefreeEulerFactor z p.val : ℝ) := by
  have heq : squarefreeLogFactor z 1 = (∑' p : Nat.Primes, Real.log (squarefreeEulerFactor z p.val) : ℝ) := by
    rw [squarefreeLogFactor,Complex.ofReal_tsum]
    exact tsum_congr (squarefreePrimeLog_one hz)
  rw [squarefreeAnalyticFactor,heq,← Complex.ofReal_exp,
    Real.rexp_tsum_eq_tprod (fun p : Nat.Primes => squarefreeEulerFactor_pos hz p.property)
      (squarefreeEuler_log_summable hz hz1)]

 theorem squarefreeAnalyticFactor_one_gamma {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    squarefreeAnalyticFactor z 1 = (squarefreeLeadingConstant z * Real.Gamma z : ℝ) := by
  rw [squarefreeAnalyticFactor_one hz.le hz1,squarefreeLeadingConstant,
    div_mul_cancel₀ _ (Real.Gamma_pos_of_pos hz).ne']
  rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeEulerFactorization.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

noncomputable def primeZetaLog (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1-(p.val:ℂ)^(-s))

 theorem primeZetaLog_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => -Complex.log (1-(p.val:ℂ)^(-s))) := by
  convert! (summable_riemannZetaSummand hs).of_norm.clog_one_sub.neg.subtype Nat.Prime using 1

 theorem primeZetaLog_exp {s : ℂ} (hs : 1 < s.re) : Complex.exp (primeZetaLog s) = riemannZeta s := by
  exact (EulerProduct.exp_tsum_primes_log_eq_tsum (summable_riemannZetaSummand hs)).trans
    (tsum_riemannZetaSummand hs)

 theorem squarefreeDirichletSeries_factorization {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (squarefreeWeight z n : ℂ)) s =
      squarefreeAnalyticFactor z s * Complex.exp ((z:ℂ)*primeZetaLog s) := by
  have hG := squarefreePrimeLog_summable hz hz1 (show 1/2 < s.re by linarith)
  have hZ := (primeZetaLog_summable hs).mul_left (z:ℂ)
  have hsum := (hG.add hZ).hasSum.cexp
  rw [Summable.tsum_add hG hZ,tsum_mul_left,Complex.exp_add] at hsum
  have heq (p : Nat.Primes) : Complex.exp (squarefreePrimeLog z s p+
      (z:ℂ)*(-Complex.log (1-(p.val:ℂ)^(-s)))) = 1+(z:ℂ)*(p.val:ℂ)^(-s) := by
    have hnorm : ‖(z:ℂ)*(p.val:ℂ)^(-s)‖ < 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz1).trans_lt
        ((Complex.norm_prime_cpow_le_one_half p hs).trans_lt (by norm_num))
    have hn : 1+(z:ℂ)*(p.val:ℂ)^(-s) ≠ 0 := by
      intro he
      have hh : (z:ℂ)*(p.val:ℂ)^(-s) = -1 := by linear_combination he
      rw [hh,norm_neg,norm_one] at hnorm
      exact (lt_irrefl _ hnorm)
    have hcancel : squarefreePrimeLog z s p+(z:ℂ)*(-Complex.log (1-(p.val:ℂ)^(-s))) =
        Complex.log (1+(z:ℂ)*(p.val:ℂ)^(-s)) := by
      unfold squarefreePrimeLog squarefreeEulerLog
      ring
    rw [hcancel,Complex.exp_log hn]
  have hp : HasProd (fun p : Nat.Primes => 1+(z:ℂ)*(p.val:ℂ)^(-s))
      (squarefreeAnalyticFactor z s*Complex.exp ((z:ℂ)*primeZetaLog s)) := by
    have hf : (Complex.exp ∘ (fun p : Nat.Primes => squarefreePrimeLog z s p+
        (z:ℂ)*(-Complex.log (1-(p.val:ℂ)^(-s))))) =
        (fun p : Nat.Primes => 1+(z:ℂ)*(p.val:ℂ)^(-s)) := funext heq
    rw [hf] at hsum
    simpa only [squarefreeAnalyticFactor,squarefreeLogFactor,primeZetaLog] using hsum
  exact (squarefreeDirichletSeries_eulerProduct hz hz1 hs).unique hp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeEulerBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

theorem squarefreeAnalyticFactor_uniform_bound {z σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hσ : 1/2 < σ) : ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, σ ≤ s.re → ‖squarefreeAnalyticFactor z s‖ ≤ C := by
  let b : Nat.Primes → ℝ := fun p => (2/(1-(2:ℝ)^(-σ)))*(p.val:ℝ)^(-2*σ)
  have hb : Summable b := squarefreePrimeLog_bound_summable hσ
  refine ⟨Real.exp (∑' p, b p),Real.exp_pos _,fun s hs => ?_⟩
  have hf := squarefreePrimeLog_summable hz hz1 (hσ.trans_le hs)
  have hl : ‖squarefreeLogFactor z s‖ ≤ ∑' p, b p := by
    calc
      _ ≤ ∑' p, ‖squarefreePrimeLog z s p‖ := norm_tsum_le_tsum_norm hf.norm
      _ ≤ _ := hf.norm.tsum_le_tsum
        (fun p => squarefreePrimeLog_uniform_bound hz hz1 (by linarith) hs p) hb
  exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hl)

theorem squarefree_branch_norm_bound {z σ C : ℝ} {G : ℂ → ℂ}
    (hG : ∀ s : ℂ, σ ≤ s.re → ‖squarefreeAnalyticFactor z s‖ ≤ C)
    {s : ℂ} (hs : σ ≤ s.re) (hbranch : Complex.exp (G s) = riemannZeta s) :
    ‖squarefreeAnalyticFactor z s*Complex.exp ((z:ℂ)*G s)‖ ≤ C*‖riemannZeta s‖^z := by
  rw [norm_mul,norm_exp_real_mul_of_exp_eq z hbranch]
  exact mul_le_mul_of_nonneg_right (hG s hs) (Real.rpow_nonneg (norm_nonneg _) _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeSingularFactor.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

noncomputable def squarefreeSingularFactor (z : ℝ) (s : ℂ) : ℂ :=
  squarefreeAnalyticFactor z s * Complex.exp ((z:ℂ)*Complex.log (zetaPoleFactor s)) / s

 theorem squarefreeSingularFactor_analyticAt_one {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    AnalyticAt ℂ (squarefreeSingularFactor z) 1 := by
  have hG := squarefreeAnalyticFactor_analyticOnNhd hz hz1 (1:ℂ) (by norm_num)
  have hH : AnalyticAt ℂ (fun s => Complex.log (zetaPoleFactor s)) 1 :=
    zetaPoleFactor_analyticAt_one.clog (by simp only [zetaPoleFactor_one]; exact Complex.one_mem_slitPlane)
  exact (hG.mul ((analyticAt_const.mul hH).cexp')).div analyticAt_id (by norm_num)

 theorem squarefreeSingularFactor_one {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    squarefreeSingularFactor z 1 = (squarefreeLeadingConstant z * Real.Gamma z : ℝ) := by
  simpa only [squarefreeSingularFactor,zetaPoleFactor_one,Complex.log_one,mul_zero,Complex.exp_zero,
    mul_one,div_one] using squarefreeAnalyticFactor_one_gamma hz hz1

 theorem squarefreeSingularFactor_hasPowerSeries {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt (squarefreeSingularFactor z) p 1 :=
  squarefreeSingularFactor_analyticAt_one hz hz1

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeTaylor.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Finset Asymptotics
open scoped Topology

 theorem squarefreeSingularFactor_taylor {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    ∃ a : ℕ → ℂ, a 0 = (squarefreeLeadingConstant z * Real.Gamma z : ℝ) ∧
      ∀ H : ℕ, (fun w : ℂ => squarefreeSingularFactor z (1+w) -
        ∑ j ∈ range (H+1), a j*w^j) =O[𝓝 0] (fun w : ℂ => ‖w‖^(H+1)) := by
  obtain ⟨p,hp⟩ := squarefreeSingularFactor_hasPowerSeries hz.le hz1
  refine ⟨p.coeff,?_,?_⟩
  · exact (hp.coeff_zero (fun _ => 1)).trans (squarefreeSingularFactor_one hz hz1)
  · intro H
    simpa only [FormalMultilinearSeries.partialSum,FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_eq_mul,mul_comm] using hp.isBigO_sub_partialSum_pow (H+1)

end JointDickman

end OAI

end
