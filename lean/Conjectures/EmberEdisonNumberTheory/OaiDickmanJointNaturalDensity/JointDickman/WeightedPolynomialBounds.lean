import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BinGeneratingLimit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsquarePrimeSamples
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphEdgeSwap
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticKernelMass
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphTripleSupport

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinStateLimit.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem distinctBinGeneratingAverage_tendsto {J : ℕ} (hJ : 2 ≤ J)
    (z : Fin (J-1) → ℝ) (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1)
    {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x => distinctBinGeneratingAverage J z A x) atTop (𝓝 (binGeneratingLimit J z)) := by
  apply (primeGeneratingAverage_bin_tendsto hJ z hz hA).congr'
  have hN := (tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hA)).eventually
    (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop (1 : ℝ), distinctBinVector_val (by omega : 0 < J) A, hN] with x hx hv hn
  change 1 ≤ ⌊A*x⌋₊ at hn
  have hn0 : (⌊A*x⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  unfold distinctBinGeneratingAverage primeGeneratingAverage
  have he : (∑ n ∈ Ioc 0 ⌊A*x⌋₊,
      ∏ p ∈ largePrimeSet x (x^((1 : ℝ)/J)), if p ∣ n then primeBinWeight J z x p else 1) =
      ∑ n ∈ Ioc 0 ⌊A*x⌋₊, ∏ i, z i^(distinctBinVector J x n i).val := by
    apply sum_congr rfl
    intro n hmem
    rw [primeBin_generating_product hx hJ]
    apply prod_congr rfl
    intro i hi
    rw [hv n (mem_Ioc.mp hmem).1
      ((Nat.le_floor_iff (mul_nonneg hA.le (zero_le_one.trans hx))).mp (mem_Ioc.mp hmem).2) i]
  rw [he]
  field_simp

theorem binStateGeneratingAverage_tendsto {J : ℕ} (hJ : 2 ≤ J)
    (z : Fin (J-1) → ℝ) (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1)
    {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x => binStateGeneratingAverage J z A x) atTop (𝓝 (binGeneratingLimit J z)) := by
  have ht := (binGenerating_sub_distinct_tendsto (by omega : 0 < J) z hA).add
    (distinctBinGeneratingAverage_tendsto hJ z hz hA)
  simpa only [sub_add_cancel, zero_add] using ht

theorem finiteBinStateDistribution (J : ℕ) (hJ : 2 ≤ J) :
    ∃ ν : BinCountState J → ℝ,
      (∀ r, 0 ≤ ν r) ∧ (∑ r, ν r = 1) ∧
      (∀ A : ℝ, 0 < A → ∀ r,
        Tendsto (fun x => binStateDensity J A x r) atTop (𝓝 (ν r))) := by
  apply binStateDistribution_of_generating_limits J
    (fun a => binGeneratingLimit J (fun i => interpolationNode (a i)))
  intro A hA a
  exact binStateGeneratingAverage_tendsto hJ _ (fun i => interpolationNode_mem (a i)) hA

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinMarginalGenerating.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def highBinZeroWeight (J k : ℕ) (i : Fin (J-1)) : ℝ :=
  if k ≤ i.val+1 then 0 else 1

theorem highBinZeroWeight_mem (J k : ℕ) (i : Fin (J-1)) :
    highBinZeroWeight J k i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold highBinZeroWeight
  split_ifs <;> norm_num

theorem highBinZeroWeight_product (J k : ℕ) (r : BinCountState J) :
    (∏ i, highBinZeroWeight J k i ^ (r i).val) =
      if ∀ i : Fin (J-1), k ≤ i.val+1 → r i = 0 then 1 else 0 := by
  classical
  by_cases hr : ∀ i : Fin (J-1), k ≤ i.val+1 → r i = 0
  · rw [ite_eq_left hr]
    apply prod_eq_one
    intro i _
    unfold highBinZeroWeight
    split_ifs with hi
    · rw [hr i hi]
      simp
    · simp
  · rw [ite_eq_right hr]
    push Not at hr
    obtain ⟨i, hi, hri⟩ := hr
    apply prod_eq_zero (mem_univ i)
    have hval : (r i).val ≠ 0 := by
      intro he
      apply hri
      exact Fin.ext he
    simp [highBinZeroWeight, hi, hval]

theorem highBinMarginal_eq_generating {J : ℕ} (hJ : 2 ≤ J)
    (ν : BinCountState J → ℝ)
    (hν : ∀ r, Tendsto (fun x => binStateDensity J 1 x r) atTop (𝓝 (ν r)))
    (k : ℕ) :
    (∑ r with ∀ i : Fin (J-1), k ≤ i.val+1 → r i = 0, ν r) =
      binGeneratingLimit J (highBinZeroWeight J k) := by
  classical
  have ht := tendsto_finsetSum univ (fun r _ =>
    (hν r).mul_const (∏ i, highBinZeroWeight J k i^(r i).val))
  have hg := binStateGeneratingAverage_tendsto hJ (highBinZeroWeight J k)
    (highBinZeroWeight_mem J k) zero_lt_one
  rw [show (fun x => binStateGeneratingAverage J (highBinZeroWeight J k) 1 x) =
      (fun x => ∑ r : BinCountState J,
        binStateDensity J 1 x r * ∏ i, highBinZeroWeight J k i ^ (r i).val) by
    funext x; exact binStateGeneratingAverage_states _ _ _ _] at hg
  have he := tendsto_nhds_unique ht hg
  rw [← he]
  simp only [highBinZeroWeight_product, mul_ite, mul_one, mul_zero]
  exact sum_filter _ _

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedPolynomialFeatures.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap

noncomputable def weightedPolynomialTermKernel (P : MvPolynomial (Fin 4) ℝ)
    (d : Fin 4 →₀ ℕ) (m B j : ℕ) (c : ℕ → ℝ) (H : ℕ)
    (T t : ℝ) (S : Finset ℤ) (s r : ℤ → ℝ) :
    (auxiliaryPrimes B → Bool) → (auxiliaryPrimes B → Bool) → ℝ :=
  primeCoarseKernel m B
    (geometricWindowKernel m B t (Real.log (1/4)) (Real.log (17/4)) S
      (endpointSpatialWeight m B t (T/j)
        (fun k => (r k*(P.coeff d*(s k)^(d 3)))*
          coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B))
        (tensorPowerFactor (d 0)) (tensorPowerFactor (d 1)) (tensorPowerFactor (d 2))))

noncomputable def weightedPolynomialPrimeKernel (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B j : ℕ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H : (Fin 4 →₀ ℕ) → ℕ) (T t : ℝ) (S : Finset ℤ) (s r : ℤ → ℝ)
    (x y : auxiliaryPrimes B → Bool) : ℝ :=
  ∑ d ∈ P.support, weightedPolynomialTermKernel P d (m d) B j (c d) (H d) T t S s r x y

theorem weightedPolynomialPrimeKernel_test (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B j : ℕ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H : (Fin 4 →₀ ℕ) → ℕ) (T t : ℝ) (S : Finset ℤ) (s r : ℤ → ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    (∑ x, ∑ y, fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
      g x*h y*weightedPolynomialPrimeKernel P m B j c H T t S s r x y) =
    ∑ d ∈ P.support, ∑ x, ∑ y,
      fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
        g x*h y*weightedPolynomialTermKernel P d (m d) B j (c d) (H d) T t S s r x y := by
  classical
  simp only [weightedPolynomialPrimeKernel,mul_sum]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]

theorem weighted_polynomial_arithmetic_feature_comparison
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∃ c : (Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d, c d 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c d 0) ∧
      ∃ H : (Fin 4 →₀ ℕ) → ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m : (Fin 4 →₀ ℕ) → ℕ, (∀ d, 0 < m d) ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B → (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ s : ℤ → ℝ, (∀ k ∈ S, |s k| ≤ 3) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ 1) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*|geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun k x y z => r k*(MvPolynomial.eval ![x,y,z,s k] P*
          tensorBoxBump x*tensorBoxBump y*tensorBoxBump z)) g h-
        (singularSeries j/(j : ℝ))*(∑ x, ∑ y,
          fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
            g x*h y*weightedPolynomialPrimeKernel P m B j c H T t S s r x y)| ≤
        ε B+δ*(T/j)*singularSeries j := by
  classical
  let R := fun d : Fin 4 →₀ ℕ => |P.coeff d| *(3 : ℝ)^(d 3)
  have hex (d : Fin 4 →₀ ℕ) := schwartz_arithmetic_feature_comparison hSD hSW hM hMP
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (1/4 : ℝ) ≤ 17/4)
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (1/4 : ℝ) ≤ 17/4) ht hη
    (show 0 ≤ R d by positivity) (tensorPowerFactor (d 0)) (tensorPowerFactor (d 1))
    (tensorPowerFactor (d 2)) (tensorPowerFactor_support _) (tensorPowerFactor_support _)
    (tensorPowerFactor_support _)
  choose c hc hcpos H e he hcompare using hex
  refine ⟨c,fun d => ⟨hc d,hcpos d⟩,H,fun B => ∑ d ∈ P.support, e d B,?_,?_⟩
  · simpa using tendsto_finsetSum P.support (fun d _ => he d)
  intro δ hδ
  let δ₀ := δ/((P.support.card : ℝ)+1)
  have hδ₀ : 0 < δ₀ := div_pos hδ (by positivity)
  choose m hm hB using fun d => hcompare d δ₀ hδ₀
  refine ⟨m,hm,?_⟩
  filter_upwards [(eventually_all_finset P.support).mpr (fun d _ => hB d)] with B hB
  intro j _ Q hQ hscale hcut T hT hlag S hbox hlog s hs r hr g h hg hh
  let A := fun d : Fin 4 →₀ ℕ => weightedGeometricArithmeticSum B j (1/4) (17/4) (1/4) (17/4)
    T t S (fun k => r k*(P.coeff d*(s k)^(d 3))) g h
    (tensorPowerFactor (d 0)) (tensorPowerFactor (d 1)) (tensorPowerFactor (d 2))
  let K := fun d : Fin 4 →₀ ℕ => ∑ x, ∑ y,
    fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
      g x*h y*weightedPolynomialTermKernel P d (m d) B j (c d) (H d) T t S s r x y
  have hlocal : ∀ d ∈ P.support,
      T*|A d-(singularSeries j/(j : ℝ))*K d| ≤ e d B+δ₀*(T/j)*singularSeries j := by
    intro d hd
    apply hB d hd j Q hQ hscale hcut T hT hlag S hbox hlog
      (fun k => r k*(P.coeff d*(s k)^(d 3))) _ g h hg hh
    intro k hk
    rw [abs_mul,abs_mul,abs_pow]
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs k hk) (d 3)) (abs_nonneg (P.coeff d))
    exact (mul_le_mul (hr k hk) hp (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)) zero_le_one).trans_eq (one_mul _)
  rw [geometricSmoothArithmeticSum_weighted_tensor,weightedPolynomialPrimeKernel_test, mul_sum,← sum_sub_distrib]
  calc
    _ ≤ T*(∑ d ∈ P.support, |A d-(singularSeries j/(j : ℝ))*K d|) :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hT.le
    _ = ∑ d ∈ P.support, T*|A d-(singularSeries j/(j : ℝ))*K d| := mul_sum _ _ _
    _ ≤ ∑ d ∈ P.support, (e d B+δ₀*(T/j)*singularSeries j) := sum_le_sum hlocal
    _ = (∑ d ∈ P.support, e d B)+(P.support.card : ℝ)*δ₀*(T/j)*singularSeries j := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hcδ : (P.support.card : ℝ)*δ₀ ≤ δ := by
        change (P.support.card : ℝ)*(δ/((P.support.card : ℝ)+1)) ≤ δ
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity : (0 : ℝ) < (P.support.card : ℝ)+1)).mpr
        nlinarith
      have hSp := (singularSeries_bounds hMP j).1
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcδ (show 0 ≤ T/(j : ℝ) by positivity)) hSp
      linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedPolynomialBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem weightedPolynomialTermKernel_bounded
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (H : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ (j : ℕ) (T : ℝ) (S : Finset ℤ),
      (∀ k ∈ S, (9/10 : ℝ)*B ≤ Real.log (Real.exp ((k : ℝ)*t)/T)) →
      ∀ s : ℤ → ℝ, (∀ k ∈ S, |s k| ≤ 3) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ 1) → ∀ x y,
        |weightedPolynomialTermKernel P d m B j c H T t S s r x y| ≤ C := by
  obtain ⟨D,L,hD,_,hden⟩ := coefficientDensity_bounded_lipschitz hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) H
  obtain ⟨M₀,_,hM₀,_,hw₀,_,_⟩ := schwartz_value_derivative_bounds (tensorPowerFactor (d 0))
  obtain ⟨M₁,_,hM₁,_,hw₁,_,_⟩ := schwartz_value_derivative_bounds (tensorPowerFactor (d 1))
  obtain ⟨M₂,_,hM₂,_,hw₂,_,_⟩ := schwartz_value_derivative_bounds (tensorPowerFactor (d 2))
  let R := |P.coeff d| *(3 : ℝ)^(d 3)*D
  let C := (m : ℝ)^2*(2*((((1+Real.log (17/4)-Real.log (1/4))/t+1)*(R*M₀*M₁*M₂)))*
    (Real.log (17/4)-Real.log (1/4)+2))/channelMesh m
  have hR : 0 ≤ R := by positivity
  have hlogs : Real.log (1/4) ≤ Real.log (17/4) := Real.log_le_log (by norm_num) (by norm_num)
  have hw : 0 ≤ 1+Real.log (17/4)-Real.log (1/4) := by linarith
  have hw' : 0 ≤ Real.log (17/4)-Real.log (1/4)+2 := by linarith
  have hmesh := channelMesh_pos hm
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [hden,eventually_ge_atTop 1] with B hd hB
  intro j T S hlog s hs r hr x y
  have hcoeff : ∀ k ∈ S, |(r k*(P.coeff d*(s k)^(d 3)))*
      coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)| ≤ R := by
    intro k hk
    have hden' : |coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)| ≤ D := by
      apply hd.1
      apply (le_div_iff₀ (show (0 : ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
      nlinarith [hlog k hk]
    rw [abs_mul,abs_mul,abs_mul,abs_pow]
    apply mul_le_mul _ hden' (abs_nonneg _) (by positivity)
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs k hk) (d 3)) (abs_nonneg (P.coeff d))
    exact (mul_le_mul (hr k hk) hp (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)) zero_le_one).trans_eq (one_mul _)
  exact geometric_primeCoarseKernel_bound hm hB ht (by norm_num) (by norm_num)
    hR hM₀ hM₁ hM₂ S _ _ _ _ hcoeff hw₀ hw₁ hw₂ x y

theorem weightedPolynomialPrimeKernel_bounded
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d, 0 < m d)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2))
    (H : (Fin 4 →₀ ℕ) → ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ (j : ℕ) (T : ℝ) (S : Finset ℤ),
      (∀ k ∈ S, (9/10 : ℝ)*B ≤ Real.log (Real.exp ((k : ℝ)*t)/T)) →
      ∀ s : ℤ → ℝ, (∀ k ∈ S, |s k| ≤ 3) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ 1) → ∀ x y,
        |weightedPolynomialPrimeKernel P m B j c H T t S s r x y| ≤ C := by
  choose C hC hbound using fun d => weightedPolynomialTermKernel_bounded hM hMP P d (hm d) (c d) (hc d) (H d) ht
  refine ⟨∑ d ∈ P.support, C d,sum_nonneg (fun d _ => hC d),?_⟩
  filter_upwards [(eventually_all_finset P.support).mpr (fun d _ => hbound d)] with B hb
  intro j T S hlog s hs r hr x y
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d hd => hb d hd j T S hlog s hs r hr x y))

end JointDickman

end OAI

end
