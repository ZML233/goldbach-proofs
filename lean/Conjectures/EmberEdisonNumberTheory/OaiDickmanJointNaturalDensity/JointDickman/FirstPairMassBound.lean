import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AmplificationBoxFeatures
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BlockMatrixIndices
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeKernelMeanBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphTripleSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AdditionScaleDichotomy
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszDenominatorBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwistedBinDistance
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedSmoothFeatures
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortAffineLimit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTTypicalDensity
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.OscillatoryThetaError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTResolution
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AveragedRootFluctuation

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationDyadicIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def amplificationArithmeticSum (B j : ℕ) (T : ℝ) (U V : ℕ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) : ℝ :=
  B*∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
    amplificationArithmeticTerm B j T g h c b a

theorem sum_triple_interchange {ι α β : Type*} (S : Finset ι) (A : Finset α) (C : Finset β)
    (f : ι → β → α → α → ℝ) :
    (∑ k ∈ S, ∑ c ∈ C, ∑ b ∈ A, ∑ a ∈ A, f k c b a) =
      ∑ c ∈ C, ∑ b ∈ A, ∑ a ∈ A, ∑ k ∈ S, f k c b a := by
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_comm

theorem amplification_dyadic_identity {B : ℕ} (hB : 30 ≤ B) {T : ℝ}
    (hT : 1 ≤ T) (hlogT : Real.log T ≤ (B : ℝ)/10) (j U V : ℕ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (hU : ∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
      ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U)
    (hV : ∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
      ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊ ≤ V) :
    geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T (Real.log 2)
      (dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T))
      (fun k x y z => amplificationBoxWeight B (Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B) x y z)
      g h = amplificationArithmeticSum B j T U V g h := by
  have hTpos := lt_of_lt_of_le zero_lt_one hT
  let S := dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T)
  obtain ⟨hLU,_,hbracket⟩ := dyadic_scale_window hB hT hlogT
  unfold geometricSmoothArithmeticSum amplificationArithmeticSum
  congr 1
  change (∑ k ∈ S,
      ∑ c ∈ Ioc ⌊(1/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊
        ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊,
      ∑ b ∈ Ioc ⌊(1/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊
        ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊,
      ∑ a ∈ Ioc ⌊(1/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊
        ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊,
        amplificationBoxTerm B j T (Real.exp ((k : ℝ)*Real.log 2)) g h c b a) = _
  calc
    _ = ∑ k ∈ S, ∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
        amplificationBoxTerm B j T (Real.exp ((k : ℝ)*Real.log 2)) g h c b a := by
      apply sum_congr rfl
      intro k hk
      apply finite_triple_sum_extend
      · intro n hn
        obtain ⟨hnl,hnu⟩ := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hnl,hnu.trans (hU k hk)⟩
      · intro n hn
        obtain ⟨hnl,hnu⟩ := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hnl,hnu.trans (hV k hk)⟩
      · exact amplificationBoxTerm_support B j hTpos (Real.exp_pos _) g h
    _ = ∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
        ∑ k ∈ S, amplificationBoxTerm B j T (Real.exp ((k : ℝ)*Real.log 2)) g h c b a :=
      sum_triple_interchange S (Ioc 0 U) (Ioc 0 V) _
    _ = _ := by
      apply sum_congr rfl
      intro c hc
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      simp_rw [amplificationBoxTerm_eq B j hTpos (Real.exp_pos _) g h c b a,div_div_eq_mul_div]
      rw [← mul_sum]
      by_cases he : amplificationArithmeticTerm B j T g h c b a = 0
      · simp [he]
      · have hBp : 0 < B := lt_of_lt_of_le (by norm_num) hB
        obtain ⟨hlo,hhi⟩ := amplificationArithmeticTerm_log_support hBp j T g h c b a he
        have hcp : (0 : ℝ) < c := by exact_mod_cast (mem_Ioc.mp hc).1
        obtain ⟨hcl,hcu⟩ := hbracket c hcp hlo hhi
        rw [geometric_dyadic_partition hLU (c*T) hcl hcu,mul_one]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationArithmeticFeatures.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def amplificationPrimeKernel (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B j : ℕ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H : (Fin 4 →₀ ℕ) → ℕ) (T : ℝ) :
    (auxiliaryPrimes B → Bool) → (auxiliaryPrimes B → Bool) → ℝ :=
  polynomialPrimeKernel P m B j c H T (Real.log 2)
    (dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T))
    (fun k => Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B)

theorem amplification_arithmetic_feature_comparison
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {η : ℝ} (hη : 0 < η) :
    ∀ δ : ℝ, 0 < δ → ∃ P : MvPolynomial (Fin 4) ℝ,
      ∃ c : (Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d, c d 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c d 0) ∧
      ∃ H m : (Fin 4 →₀ ℕ) → ℕ, (∀ d, 0 < m d) ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B → (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 1 ≤ T → Real.log T ≤ (B : ℝ)/10 → η*T ≤ j →
      ∀ U V : ℕ,
      (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
        ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U) →
      (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
        ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊ ≤ V) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*|amplificationArithmeticSum B j T U V g h-
        (singularSeries j/(j : ℝ))*(∑ x, ∑ y,
          fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*g x*h y*
            amplificationPrimeKernel P m B j c H T x y)| ≤ ε B+δ*(T/j)*singularSeries j ∧
        ∀ x y, |amplificationPrimeKernel P m B j c H T x y| ≤ C₀ := by
  intro δ hδ
  obtain ⟨P,c,hc,H,m,hm,C₀,hC₀,ε,hε,hcompare⟩ := amplification_box_feature_comparison
    hSD hSW hM hMP (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hη δ hδ
  refine ⟨P,c,hc,H,m,hm,C₀,hC₀,ε,hε,?_⟩
  filter_upwards [hcompare,eventually_ge_atTop 30] with B hb hB
  intro j _ Q hQ hscale hcut T hT hlogT hlag U V hU hV g h hg hh
  obtain ⟨_,hwindow,_⟩ := dyadic_scale_window hB hT hlogT
  let S := dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T)
  let s := fun k : ℤ => Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 30) hB)
  have hs : ∀ k ∈ S, |s k| ≤ 3 := by
    intro k hk
    rw [abs_le]
    constructor
    · apply (le_div_iff₀ hBpos).mpr
      nlinarith [(hwindow k hk).2.1]
    · apply (div_le_iff₀ hBpos).mpr
      nlinarith [(hwindow k hk).2.2]
  have he := hb j Q hQ hscale hcut T (lt_of_lt_of_le zero_lt_one hT) hlag S
    (fun k hk => (hwindow k hk).1) (fun k hk => (hwindow k hk).2) s hs g h hg hh
  rw [amplification_dyadic_identity hB hT hlogT j U V g h hU hV] at he
  exact he

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationPositiveMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem amplification_positive_mass_bound
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ B : ℕ in atTop, ∀ j : ℕ, [NeZero j] →
        ∀ Q : ℕ, 0 < Q → j*Q ≤ B → (B : ℝ)^(2/5 : ℝ) ≤ Q →
        ∀ T : ℝ, 1 ≤ T → Real.log T ≤ (B : ℝ)/10 → η*T ≤ j →
        ∀ U V : ℕ,
          (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
            ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U) →
          (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
            ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊ ≤ V) →
          T*amplificationArithmeticSum B j T U V (fun _ => 1) (fun _ => 1) ≤
            ε B+K*(T/j)*singularSeries j := by
  obtain ⟨P,c,hc,H,m,hm,K,hK,ε,hε,hcomp⟩ :=
    amplification_arithmetic_feature_comparison hSD hSW hM hMP hη 1 (by norm_num)
  refine ⟨K+1,by linarith,ε,hε,?_⟩
  filter_upwards [hcomp] with B hb
  intro j _ Q hQ hscale hcut T hT hlog hlag U V hU hV
  obtain ⟨he,hkernel⟩ := hb j Q hQ hscale hcut T hT hlog hlag U V hU hV
    (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  let E := ∑ x, ∑ y, fullPrimeMass (auxiliaryPrimes B) x*
    fullPrimeMass (auxiliaryPrimes B) y*amplificationPrimeKernel P m B j c H T x y
  have hE : |E| ≤ K := primeKernel_mean_abs_le B _ hkernel
  have hSp := (singularSeries_bounds hMP j).1
  have hscalar : 0 ≤ singularSeries j/(j : ℝ) := div_nonneg hSp (Nat.cast_nonneg _)
  have hmodel : T*((singularSeries j/(j : ℝ))*E) ≤ T*((singularSeries j/(j : ℝ))*K) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((le_abs_self E).trans hE) hscalar)
      (lt_of_lt_of_le zero_lt_one hT).le
  have herr : T*(amplificationArithmeticSum B j T U V (fun _ => 1) (fun _ => 1)-
      (singularSeries j/(j : ℝ))*E) ≤ ε B+(T/j)*singularSeries j := by
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (lt_of_lt_of_le zero_lt_one hT).le).trans
      (by simpa only [mul_one,one_mul] using he)
  have hid : T*((singularSeries j/(j : ℝ))*K) = K*(T/j)*singularSeries j := by ring
  rw [hid] at hmodel
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticPatternMeans.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs Classical

theorem residuePrimePatterns_mean {B M : ℕ}
    [∀ p : auxiliaryPrimes B, NeZero p.val]
    (hsize : ∀ p ∈ auxiliaryPrimes B, M < p) (F : BlockPrimePatterns B M → ℝ) :
    finiteExpectation (primeDigitMass B) (fun r => F (residuePrimePatterns r)) =
      ∑ S : BlockPrimePatterns B M, categoricalProductMass univ
        (fun p : auxiliaryPrimes B => fun _ : Fin M => 1/(p.val : ℝ)) S * F S := by
  have ht := finiteProductMass_pushforward_test
    (fun (p : auxiliaryPrimes B) (_ : ZMod p.val) => 1/(p.val : ℝ))
    (fun p : auxiliaryPrimes B => blockPrimeHit M p.val) (fun S => (F S : ℂ))
  simp only [blockPrimeHit_pushMass M _ (hsize _ (Subtype.property _))] at ht
  exact_mod_cast ht.symm

theorem arithmeticSquareMean_patterns {B M : ℕ}
    (hsize : ∀ p ∈ auxiliaryPrimes B, M < p) (F : BlockPrimePatterns B M → ℝ) :
    arithmeticSquareMean B (fun u => F (arithmeticPrimePatterns B M u)) =
      ∑ S : BlockPrimePatterns B M, categoricalProductMass univ
        (fun p : auxiliaryPrimes B => fun _ : Fin M => 1/(p.val : ℝ)) S * F S := by
  let : ∀ p : auxiliaryPrimes B, NeZero p.val :=
    fun p => ⟨(auxiliaryPrimes_prime B p.val p.property).ne_zero⟩
  have hh := prime_square_crt_average B (fun r _ => F (residuePrimePatterns r))
  change arithmeticSquareMean B (fun u => F (residuePrimePatterns (arithmeticFirstDigits B u))) = _ at hh
  simp only [residuePrimePatterns_arithmetic,finiteExpectation_const _ (primeDigitMass_sum B)] at hh
  exact hh.trans (residuePrimePatterns_mean hsize F)

theorem arithmeticSquareMean_pattern_comparison {B M : ℕ}
    (hB : 1 < B) (hM : M ≤ B^2) (hsize : ∀ p ∈ auxiliaryPrimes B, M < p)
    (F : BlockPrimePatterns B M → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ S, |F S| ≤ C*(B : ℝ)^10) :
    |arithmeticSquareMean B (fun u => F (arithmeticPrimePatterns B M u))-
      finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun S => F ((blockPatternEquiv B M).symm S))| ≤ 2*C/(B : ℝ) := by
  have hc := block_sites_auxiliary_comparison hB hM F hC hF
  rw [block_sites_crt_mean M (auxiliaryPrimes B) (auxiliaryPrimes_prime B) hsize] at hc
  rw [← arithmeticSquareMean_patterns hsize F] at hc
  have ht := blockPatternEquiv_sum (fun S => F ((blockPatternEquiv B M).symm S))
  simp only [Equiv.symm_apply_apply] at ht
  rwa [ht] at hc

theorem arithmeticSquareMean_add (B : ℕ) (f g : ℕ → ℝ) :
    arithmeticSquareMean B (fun u => f u+g u) = arithmeticSquareMean B f+arithmeticSquareMean B g := by
  simp only [arithmeticSquareMean,sum_add_distrib,add_div]

theorem arithmeticSquareMean_const_mul (B : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    arithmeticSquareMean B (fun u => c*f u) = c*arithmeticSquareMean B f := by
  simp only [arithmeticSquareMean,← mul_sum,mul_div_assoc]

theorem arithmeticSquareMean_mono (B : ℕ) {f g : ℕ → ℝ} (h : ∀ u, f u ≤ g u) :
    arithmeticSquareMean B f ≤ arithmeticSquareMean B g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun u _ => h u)) (by positivity)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticForcedCost.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs Classical
open scoped Topology

theorem blockPatternEquiv_symm_sites {B M : ℕ}
    (S : Fin M → (auxiliaryPrimes B).powerset) :
    primePatternsSites ((blockPatternEquiv B M).symm S) = (fun i => (S i).val) := by
  have h := (blockPatternEquiv B M).apply_symm_apply S
  funext i
  exact congrArg Subtype.val (congrFun h i)

theorem arithmetic_forced_cost {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ),
      (T : ℝ) ≤ Real.exp B → (M : ℝ) ≤ Real.exp B → M ≤ B^2 →
      arithmeticSquareMean B (fun u => (B : ℝ)^10 *
        (if ForcedCandidateHit B L T H M τ C
          (fun i => coefficientPrimeSet B (u+(i.val+1))) then 1 else 0)) ≤
      (B : ℝ)^10 * (5*(M : ℝ)^3*(B : ℝ)^3/(Real.log 2*auxiliaryCutoff B))+2/(B : ℝ) := by
  filter_upwards [forcedCandidateHit_probability hL hτ hτsmall,eventually_ge_atTop 2]
    with B hprob hB
  intro C T H M hT hMexp hM
  let F := fun S : BlockPrimePatterns B M => (B : ℝ)^10 *
    (if ForcedCandidateHit B L T H M τ C (primePatternsSites S) then (1 : ℝ) else 0)
  have hcap S : |F S| ≤ 1*(B : ℝ)^10 := by
    dsimp only [F]
    split_ifs <;> simp [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) B) 10)]
  have hsize : ∀ p ∈ auxiliaryPrimes B, M < p :=
    fun _ hp => (block_prime_twice_sites hB hM hp).1
  have hc := arithmeticSquareMean_pattern_comparison (by omega : 1 < B) hM hsize F
    (C := 1) (by norm_num) hcap
  have hleft : arithmeticSquareMean B (fun u => F (arithmeticPrimePatterns B M u)) =
      arithmeticSquareMean B (fun u => (B : ℝ)^10 *
        (if ForcedCandidateHit B L T H M τ C
          (fun i => coefficientPrimeSet B (u+(i.val+1))) then 1 else 0)) := by
    apply congrArg (arithmeticSquareMean B)
    funext u
    have hs : primePatternsSites (arithmeticPrimePatterns B M u) =
        (fun i => coefficientPrimeSet B (u+(i.val+1))) :=
      funext (primePatternsSites_arithmetic B M u)
    dsimp only [F]
    rw [hs]
  have hright : finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
      (fun S => F ((blockPatternEquiv B M).symm S)) =
      (B : ℝ)^10 * finiteProbability (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun S => ForcedCandidateHit B L T H M τ C (fun i => (S i).val)) := by
    simp only [F,blockPatternEquiv_symm_sites,finiteProbability_eq_indicator_mean,
      finiteExpectation_const_mul]
  rw [hleft,hright] at hc
  have hp := mul_le_mul_of_nonneg_left (hprob C T H M hT hMexp)
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) B) 10)
  have hu := (le_abs_self _).trans hc
  simp only [mul_one] at hu
  linarith only [hp,hu]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinLowFrequency.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

lemma norm_binLabel_le_one_of_norm_le {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (n : ℕ) :
    ‖binLabel E z n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [binLabel_apply hn, norm_prod]
    apply Finset.prod_le_one₀
    · intro i _
      exact norm_nonneg _
    · intro i _
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hz i)

lemma binDistributionMean_norm_le_one_of_norm_le {J : ℕ}
    (ν : BinCountState J → ℝ) (hν : ∀ r, 0 ≤ ν r) (hνone : ∑ r, ν r = 1)
    (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ ≤ 1) :
    ‖binDistributionMean ν ζ‖ ≤ 1 := by
  unfold binDistributionMean
  calc
    _ ≤ ∑ r : BinCountState J, ‖(ν r : ℂ) * ∏ i, ζ i ^ (r i).val‖ := norm_sum_le _ _
    _ ≤ ∑ r : BinCountState J, ν r := by
      apply sum_le_sum
      intro r _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hν r)]
      apply mul_le_of_le_one_right (hν r)
      rw [norm_prod]
      apply Finset.prod_le_one₀
      · intro i _
        exact norm_nonneg _
      · intro i _
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hζ i)
    _ = 1 := hνone

noncomputable def centeredWeightedBinCoefficient (J : ℕ) (ζ : Fin (J-1) → ℂ)
    (μ : ℂ) (P : Finset ℕ) (t : ℕ → ℝ) (x : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ n - μ) *
    (finitePrimeWeight P t n : ℂ), by simp⟩

lemma centeredWeightedBinCoefficient_norm {J : ℕ} (ζ : Fin (J-1) → ℂ)
    (hζ : ∀ i, ‖ζ i‖ ≤ 1) {μ : ℂ} (hμ : ‖μ‖ ≤ 1)
    {P : Finset ℕ} (t : ℕ → ℝ) (ht : ∀ p ∈ P, 0 ≤ t p ∧ t p ≤ 1)
    (x : ℝ) (n : ℕ) : ‖centeredWeightedBinCoefficient J ζ μ P t x n‖ ≤ 2 := by
  change ‖(binLabel _ ζ n - μ) * (finitePrimeWeight P t n : ℂ)‖ ≤ 2
  have hl : ‖binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ n - μ‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [norm_binLabel_le_one_of_norm_le (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ hζ n])
  have hw : ‖(finitePrimeWeight P t n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (finitePrimeWeight_bounds ht n).1]
    exact (finitePrimeWeight_bounds ht n).2
  rw [norm_mul]
  exact (mul_le_mul hl hw (norm_nonneg _) (by norm_num)).trans_eq (mul_one 2)


theorem weightedBin_low_frequency {J : ℕ} (hJ : 2 ≤ J)
    (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ ≤ 1) :
    ∃ μ : ℂ, ‖μ‖ ≤ 1 ∧ ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      ∀ t : ℕ → ℝ, (∀ p ∈ P, 0 ≤ t p ∧ t p ≤ 1) →
      ∀ A T ε : ℝ, 0 < A → 0 ≤ T → 0 < ε →
      ∀ᶠ x : ℝ in atTop, ∀ τ : ℝ, |τ| ≤ T →
        ‖angularMellinPolynomial (Ioc ⌊A * x⌋₊ ⌊4 * (A * x)⌋₊)
          (centeredWeightedBinCoefficient J ζ μ P t x) τ‖ ≤ ε := by
  obtain ⟨ν, hν, hνone, hνmean, _⟩ := finiteBinDistributionInput J hJ
  let μ := binDistributionMean ν ζ
  have hμ : ‖μ‖ ≤ 1 := binDistributionMean_norm_le_one_of_norm_le ν hν hνone ζ hζ
  have hmean : ∀ A : ℝ, 0 < A → Tendsto (centeredBinPrefix J ζ μ A) atTop (𝓝 0) :=
    fun A hA => centeredBinPrefix_tendsto (by omega) ν hνmean ζ hA
  refine ⟨μ, hμ, ?_⟩
  intro P hP t ht A T ε hA hT hε
  apply angularMellin_uniform_bounded_frequency
    (fun x n => centeredWeightedBinCoefficient J ζ μ P t x n) (by norm_num : (0 : ℝ) ≤ 2)
    (centeredWeightedBinCoefficient_norm ζ hζ hμ t ht)
    (fun x => (centeredWeightedBinCoefficient J ζ μ P t x).map_zero) ?_ hA hT hε
  intro B hB
  have hh := (weightedCenteredBinPrefix_tendsto (by omega) ζ μ hmean hP t hB).const_mul (B : ℂ)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [weightedCenteredBinPrefix, centeredWeightedBinCoefficient, ArithmeticFunction.coe_mk]
  have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CanonicalTypicalDensity.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical

lemma canonical_typical_iff (P Q η : ℝ) (J n : ℕ) :
    mrtTypical (range J) (canonicalMellinBands P Q η).primes n ↔
      mrtTypical univ
        (fun j : {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)} =>
          mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) n := by
  constructor
  · intro h j _
    have hj : j.val-1 ∈ range J := mem_range.mpr (by have := mem_Icc.mp j.property; omega)
    have he : j.val-1+1 = j.val := by have := mem_Icc.mp j.property; omega
    simpa only [canonicalMellinBands, he] using h (j.val-1) hj
  · intro h j hj
    have hj' : j+1 ∈ Icc 1 J := mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩
    exact h ⟨j+1, hj'⟩ (mem_univ _)

lemma uniformFiniteLaw_nat_count (N : ℕ) [NeZero N] (E : ℕ → Prop) :
    (uniformFiniteLaw (Fin N)).probability (fun j => E j.val) =
      (((range N).filter E).card : ℝ) / N := by
  unfold TwoPointCorrelations.FiniteLaw.probability TwoPointCorrelations.FiniteLaw.average
    uniformFiniteLaw
  simp only [Fintype.card_fin]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun n : ℕ => if E n then (1 : ℝ) else 0) N]
  rw [sum_boole]
  ring

theorem canonical_typical_count : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ (P Q η : ℝ) (J N : ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      (∀ j ∈ range J, mrtBandUpper Q (j+1) ≤ Real.exp (L^(99/100 : ℝ))) →
      0 < N → (1/2 : ℝ)*Real.exp (L^(199/200 : ℝ)) ≤ N →
      (((range N).filter fun n =>
          ¬mrtTypical (range J) (canonicalMellinBands P Q η).primes n).card : ℝ) / N ≤
        C*Real.log P/Real.log Q := by
  obtain ⟨C, hC, hbound⟩ := mrt_typical_density
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with L hL
  intro P Q η J N hP hPQ hQ hmax hN hsize
  let : NeZero N := ⟨hN.ne'⟩
  have hmax' : ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (L^(99/100 : ℝ)) := by
    intro j hj
    have hj' : j-1 ∈ range J := mem_range.mpr (by have := mem_Icc.mp hj; omega)
    simpa only [show j-1+1 = j by have := mem_Icc.mp hj; omega] using hmax (j-1) hj'
  have hh := hL P Q J hP hPQ hQ hmax' 0 N hsize
  simp only [Nat.zero_add, ← canonical_typical_iff P Q η J] at hh
  rw [uniformFiniteLaw_nat_count N (fun n =>
    ¬mrtTypical (range J) (canonicalMellinBands P Q η).primes n)] at hh
  convert hh using 2
  apply congrArg (fun k : ℕ => (k : ℝ))
  apply congrArg Finset.card
  ext n
  simp only [mem_filter]

lemma restrictArithmetic_eq_typical (P Q η : ℝ) (J : ℕ) (f : ArithmeticFunction ℂ) :
    (restrictArithmetic (mrtTypical (range J) (canonicalMellinBands P Q η).primes) f : ℕ → ℂ) =
      mrtTypicalCoefficient (range J) (canonicalMellinBands P Q η).primes f := by
  funext n
  simp only [restrictArithmetic, ArithmeticFunction.coe_mk, mrtTypicalCoefficient]


theorem canonical_typical_prefix_count : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ (P Q η X : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q → 1 ≤ X →
      (∀ j ∈ range J, mrtBandUpper Q (j+1) ≤ Real.exp (L^(99/100 : ℝ))) →
      (1/2 : ℝ)*Real.exp (L^(199/200 : ℝ)) ≤ 3*X →
      (((range (⌊3*X⌋₊+1)).filter fun n =>
          ¬mrtTypical (range J) (canonicalMellinBands P Q η).primes n).card : ℝ) / X ≤
        C*Real.log P/Real.log Q := by
  obtain ⟨C, hC, hbound⟩ := canonical_typical_count
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [hbound] with L hL
  intro P Q η X J hP hPQ hQ hX hmax hsize
  have hX0 : 0 < X := by linarith
  have hfloor := Nat.lt_floor_add_one (3*X)
  have hsize' : (1/2 : ℝ)*Real.exp (L^(199/200 : ℝ)) ≤ (⌊3*X⌋₊+1 : ℕ) := by
    push_cast
    linarith
  have hh := hL P Q η J (⌊3*X⌋₊+1) hP hPQ hQ hmax (by omega) hsize'
  have hmaxN : (⌊3*X⌋₊+1 : ℕ) ≤ 4*X := by
    have hf := Nat.floor_le (by linarith : 0 ≤ 3*X)
    push_cast
    linarith
  have hR : 0 ≤ C*Real.log P/Real.log Q := by
    exact div_nonneg (mul_nonneg hC.le (Real.log_nonneg (by linarith))) (by linarith)
  have hn0 : (0 : ℝ) < (⌊3*X⌋₊+1 : ℕ) := by positivity
  apply (div_le_iff₀ hX0).mpr
  have hh' := (div_le_iff₀ hn0).mp hh
  calc
    _ ≤ (C*Real.log P/Real.log Q)*(⌊3*X⌋₊+1 : ℕ) := hh'
    _ ≤ (C*Real.log P/Real.log Q)*(4*X) := mul_le_mul_of_nonneg_left hmaxN hR
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryBandDensity.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology

theorem auxiliary_band_missing_bound : ∃ C M : ℝ, 0 < C ∧ 0 ≤ M ∧
    ∀ P Q R : ℝ, 2 ≤ P → P ≤ Q → 1 ≤ R → Real.log Q=R*Real.log P →
    ∀ (A N : ℕ) [NeZero N] (r : ℕ),
      (uniformFiniteLaw (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A+j.val)) ≤
        C/R+Real.exp (2*(Real.log R+M))/(2:ℝ)^(2*r+1)+
        ((2*r+1:ℕ):ℝ)*2^(2*r)*Q^(4*r)/(N:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := mrt_missing_band_probability
  obtain ⟨M,hM,hmass⟩ := mrt_prime_band_mertens
  refine ⟨C,M,hC,hM,?_⟩
  intro P Q R hP hPQ hR hrel A N _ r
  have hP0 : 0 < P := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hR0 : 0 < R := by linarith
  have hlP : 0 < Real.log P := Real.log_pos (by linarith)
  have he : Real.log (Real.log Q)-Real.log (Real.log P)=Real.log R := by
    rw [hrel,Real.log_mul hR0.ne' hlP.ne']
    ring
  have hm : (∑ p ∈ mrtPrimeBand P Q,1/(p:ℝ)) ≤ Real.log R+M := by
    have hh := (abs_le.mp (hmass P Q hP hPQ)).2
    rw [he] at hh
    linarith
  have hmain : C*Real.log P/Real.log Q=C/R := by
    rw [hrel]
    field_simp
  have hb : ((mrtPrimeBand P Q).card:ℝ)*Q+1 ≤ 2*Q^2 := by
    have hc := mrt_prime_band_card_le P Q (by linarith)
    have hh := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ Q)
    nlinarith [sq_nonneg (Q-1)]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ ((mrtPrimeBand P Q).card:ℝ)*Q+1) hb (2*r)
  have hpow' : (((mrtPrimeBand P Q).card:ℝ)*Q+1)^(2*r) ≤ 2^(2*r)*Q^(4*r) := by
    convert hpow using 1
    rw [mul_pow,← pow_mul]
    congr 2
    omega
  have hh := hbound P Q hP hPQ A N r
  rw [hmain] at hh
  apply hh.trans
  apply add_le_add
  · exact add_le_add le_rfl
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  · have hp := mul_le_mul_of_nonneg_left hpow'
      (by positivity : 0 ≤ 1/(N:ℝ)*((2*r+1:ℕ):ℝ))
    convert hp using 1; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryPowerDensity.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology

lemma auxiliary_power_boundary_tendsto {β : ℝ} (r : ℕ)
    (hβ : β*(4*r:ℕ)<1) :
    Tendsto (fun X : ℝ => ((2*r+1:ℕ):ℝ)*2^(2*r)*(X^β)^(4*r)/X)
      atTop (𝓝 0) := by
  have hpow := tendsto_rpow_neg_atTop (show 0 < 1-β*(4*r:ℕ) by linarith)
  have hh := hpow.const_mul (((2*r+1:ℕ):ℝ)*2^(2*r))
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  rw [← Real.rpow_mul_natCast hX.le,
    show -(1-β*(4*r:ℕ))=β*(4*r:ℕ)-1 by ring,Real.rpow_sub_one hX.ne']
  ring

theorem auxiliary_power_missing : ∃ C M : ℝ, 0 < C ∧ 0 ≤ M ∧
    ∀ R β : ℝ, 1 ≤ R → 0 < β → ∀ r : ℕ, β*(4*r:ℕ)<1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ (A N : ℕ) [NeZero N], X ≤ (N:ℝ) →
      (uniformFiniteLaw (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand (X^(β/R)) (X^β)) (A+j.val)) ≤
        C/R+Real.exp (2*(Real.log R+M))/(2:ℝ)^(2*r+1)+ε := by
  obtain ⟨C,M,hC,hM,hbound⟩ := auxiliary_band_missing_bound
  refine ⟨C,M,hC,hM,?_⟩
  intro R β hR hβ r hsmall ε hε
  have hR0 : 0 < R := by linarith
  have hleft := tendsto_rpow_atTop (div_pos hβ hR0)
  filter_upwards [hleft.eventually (eventually_ge_atTop 2),eventually_gt_atTop (1:ℝ),
    (auxiliary_power_boundary_tendsto r hsmall).eventually (eventually_lt_nhds hε)] with
    X hP hX herr
  intro A N _ hXN
  have hN0 : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hPQ : X^(β/R) ≤ X^β := by
    apply Real.rpow_le_rpow_of_exponent_le hX.le
    exact (div_le_self hβ.le hR)
  have hlog : Real.log (X^β)=R*Real.log (X^(β/R)) := by
    rw [Real.log_rpow (by linarith : 0<X),Real.log_rpow (by linarith : 0<X)]
    field_simp
  have hh := hbound (X^(β/R)) (X^β) R hP hPQ hR hlog A N r
  apply hh.trans
  apply add_le_add le_rfl
  calc
    _ ≤ ((2*r+1:ℕ):ℝ)*2^(2*r)*(X^β)^(4*r)/X :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hXN
    _ ≤ ε := herr.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryBandCount.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology

lemma uniformFiniteLaw_shifted_count (A N : ℕ) [NeZero N] (E : ℕ → Prop) :
    (uniformFiniteLaw (Fin N)).probability (fun j => E (A+j.val)) =
      (((Ico A (A+N)).filter E).card:ℝ)/N := by
  rw [uniformFiniteLaw_nat_count N (fun n => E (A+n))]
  have he : (((range N).filter (fun n => E (A+n))).image (fun n => A+n)) =
      (Ico A (A+N)).filter E := by
    ext n
    simp only [mem_image,mem_filter,mem_range,mem_Ico]
    constructor
    · rintro ⟨k,⟨hk,hEk⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,hEk⟩
    · rintro ⟨⟨hlo,hhi⟩,hEn⟩
      refine ⟨n-A,⟨by omega,?_⟩,by omega⟩
      simpa only [Nat.add_sub_of_le hlo] using hEn
  rw [← he,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]

lemma uniformFiniteLaw_dyadic_count (N : ℕ) [NeZero N] (E : ℕ → Prop) :
    (uniformFiniteLaw (Fin N)).probability (fun j => E (N+1+j.val)) =
      (((Ioc N (2*N)).filter E).card:ℝ)/N := by
  rw [uniformFiniteLaw_shifted_count]
  have he : Ico (N+1) (N+1+N)=Ioc N (2*N) := by
    ext n
    simp only [mem_Ico,mem_Ioc]
    omega
  rw [he]

theorem auxiliary_power_missing_count : ∃ C M : ℝ, 0 < C ∧ 0 ≤ M ∧
    ∀ R β : ℝ, 1 ≤ R → 0 < β → ∀ r : ℕ, β*(4*r:ℕ)<1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (((Ioc N (2*N)).filter fun n =>
        mrtPrimeAvoids (mrtPrimeBand ((N:ℝ)^(β/R)) ((N:ℝ)^β)) n).card:ℝ)/N ≤
        C/R+Real.exp (2*(Real.log R+M))/(2:ℝ)^(2*r+1)+ε := by
  obtain ⟨C,M,hC,hM,hbound⟩ := auxiliary_power_missing
  refine ⟨C,M,hC,hM,?_⟩
  intro R β hR hβ r hsmall ε hε
  have hh := (hbound R β hR hβ r hsmall ε hε).filter_mono tendsto_natCast_atTop_atTop
  filter_upwards [hh,eventually_gt_atTop (0:ℕ)] with N hN hN0
  let : NeZero N := ⟨hN0.ne'⟩
  have hb := hN (N+1) N le_rfl
  rwa [uniformFiniteLaw_dyadic_count] at hb

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryBandChoice.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology

theorem exists_auxiliary_power_band {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ β < d ∧
      ∀ᶠ N : ℕ in atTop,
        (((Ioc N (2*N)).filter fun n =>
          mrtPrimeAvoids (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)) n).card:ℝ)/N ≤ ε := by
  obtain ⟨C,M,hC,_hM,hbound⟩ := auxiliary_power_missing_count
  let R := max 1 (3*C/ε)
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hmain : C/R ≤ ε/3 := by
    apply (div_le_iff₀ hR0).mpr
    have hh := (div_le_iff₀ hε).mp (show 3*C/ε ≤ R from le_max_right _ _)
    nlinarith
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt
    (3*Real.exp (2*(Real.log R+M))/ε) (by norm_num : (1:ℝ)<2)
  have htail : Real.exp (2*(Real.log R+M))/(2:ℝ)^(2*r+1) ≤ ε/3 := by
    have hp : (2:ℝ)^r ≤ 2^(2*r+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hh := (div_lt_iff₀ hε).mp (hr.trans_le hp)
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^(2*r+1))).mpr
    nlinarith
  let β := min (d/2) (1/(8*((r:ℝ)+1)))
  have hβ : 0 < β := lt_min (by positivity) (by positivity)
  have hβd : β < d := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : β*(4*r:ℕ)<1 := by
    have hb := min_le_right (d/2) (1/(8*((r:ℝ)+1)))
    change β ≤ _ at hb
    have hh := (le_div_iff₀ (by positivity : 0<8*((r:ℝ)+1))).mp hb
    push_cast
    nlinarith [show (0:ℝ)≤r by positivity]
  refine ⟨β/R,β,div_pos hβ hR0,div_le_self hβ.le hR,hβd,?_⟩
  filter_upwards [hbound R β hR hβ r hsmall (ε/3) (by positivity)] with N hN
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CountMaskDistance.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical ComplexConjugate


theorem count_mask_distance_zero_le (F : ℕ → ℂ) (hF : OneBounded F)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {u : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (N : ℕ) :
    squaredDistance (mrtCountMaskedCoefficient F P u) (mrtArchimedeanTwist 0) N ≤
      squaredDistance F (mrtArchimedeanTwist 0) N + ∑ p ∈ P, 1/(p:ℝ) := by
  have hpoint (p : ℕ) (hp : p ∈ primesUpTo N) :
      (1-(mrtCountMaskedCoefficient F P u p * conj (mrtArchimedeanTwist 0 p)).re)/(p:ℝ) ≤
      (1-(F p * conj (mrtArchimedeanTwist 0 p)).re)/(p:ℝ) +
        (if p ∈ P then 1/(p:ℝ) else 0) := by
    have hprime := (mem_filter.mp hp).2
    simp only [mrtArchimedeanTwist, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
      map_one, mul_one, mrtCountMaskedCoefficient, mrtCountMask_prime P hP u hprime]
    by_cases hpP : p ∈ P
    · simp only [hpP, ite_true, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
      have hr := (Complex.re_le_norm (F p)).trans (hF p hprime.pos)
      have hm := mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hr)
      nlinarith
    · simp only [hpP, ite_false, Complex.ofReal_one, mul_one, add_zero, le_refl]
  have hs := sum_le_sum hpoint
  simp only [sum_add_distrib] at hs
  change squaredDistance (mrtCountMaskedCoefficient F P u) (mrtArchimedeanTwist 0) N ≤
    squaredDistance F (mrtArchimedeanTwist 0) N + _ at hs
  apply hs.trans
  apply add_le_add le_rfl
  calc
    (∑ p ∈ primesUpTo N, if p ∈ P then 1/(p:ℝ) else 0) =
        ∑ p ∈ (primesUpTo N) ∩ P, 1/(p:ℝ) := by
      rw [sum_ite_mem]
    _ ≤ ∑ p ∈ P, 1/(p:ℝ) := sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun p _ _ => by positivity)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/NearCofactorMean.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology ComplexConjugate

lemma halasz_phase_factor_decay (t x : ℝ) :
    ‖halaszPowerPhase t x / (1+(-t:ℂ)*Complex.I)‖ ≤ 2/(1+|t|) := by
  have h1 : 1 ≤ ‖(1:ℂ)+(-t:ℂ)*Complex.I‖ := by
    simpa [Complex.mul_re] using Complex.re_le_norm ((1:ℂ)+(-t:ℂ)*Complex.I)
  have ht : |t| ≤ ‖(1:ℂ)+(-t:ℂ)*Complex.I‖ := by
    simpa [Complex.mul_im] using Complex.abs_im_le_norm ((1:ℂ)+(-t:ℂ)*Complex.I)
  rw [norm_div, halasz_power_phase_norm]
  apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
  linarith

lemma halasz_phase_mean_norm (F : ℕ → ℂ) (hF : OneBounded F) (t : ℝ) (N : ℕ) :
    ‖halaszPhaseMean F t N‖ ≤ N := by
  unfold halaszPhaseMean
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖F n * halaszPowerPhase t n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 N, (1:ℝ) := by
      apply sum_le_sum
      intro n hn
      simpa only [norm_mul, halasz_power_phase_norm, mul_one] using hF n (mem_Icc.mp hn).1
    _ = _ := by simp


theorem near_zero_masked_mean : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ F : ℕ → ℂ,
      F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      squaredDistance F (mrtArchimedeanTwist 0) N ≤ Real.log (Real.log N)/8 →
      ∀ t : ℝ, |t| ≤ (Real.log N)^((1:ℝ)/16) →
      ‖halaszPhaseMean (mrtMissingCoefficient F Q) t N‖ ≤
        (2/(1+|t|)+C*(Real.log N)^(-(1:ℝ)/16))*N := by
  let C := 36*(halaszPrimePowerLogConstant+1)*Real.exp 8
  have hC : 0 < C := by dsimp [C, halaszPrimePowerLogConstant]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [halasz_near_renormalization] with N hN
  intro F hF1 hFm hFb Q hQ hcut hdist t ht
  have hh := hN F hF1 hFm hFb Q hQ hcut 0 hdist t ht
  have hzero : halaszTwistedFunction (mrtMissingCoefficient F Q) 0 =
      mrtMissingCoefficient F Q := by
    funext n
    simp only [halaszTwistedFunction, mrtArchimedeanTwist, zero_mul,
      Complex.ofReal_zero, Complex.exp_zero, map_one, mul_one]
  dsimp only at hh
  rw [hzero] at hh
  have hm := halasz_phase_mean_norm (mrtMissingCoefficient F Q)
    (mrtMissingCoefficient_oneBounded F hFb Q) 0 N
  have hmain : ‖(halaszPowerPhase t N/(1+(-t:ℂ)*Complex.I))*
      halaszPhaseMean (mrtMissingCoefficient F Q) 0 N‖ ≤ 2/(1+|t|)*N := by
    rw [norm_mul]
    exact mul_le_mul (halasz_phase_factor_decay t N) hm (norm_nonneg _) (by positivity)
  have hnorm := norm_sub_le_norm_sub_add_norm_sub
    (halaszPhaseMean (mrtMissingCoefficient F Q) t N)
    ((halaszPowerPhase t N/(1+(-t:ℂ)*Complex.I))*
      halaszPhaseMean (mrtMissingCoefficient F Q) 0 N) 0
  simp only [sub_zero] at hnorm
  change ‖halaszPhaseMean (mrtMissingCoefficient F Q) t N - _‖ ≤
    C*N*(Real.log N)^(-(1:ℝ)/16) at hh
  nlinarith


theorem near_zero_count_prefix : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ F : ℕ → ℂ,
      F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ Q P : Finset ℕ, (∀ p ∈ Q, p.Prime) → (∀ p ∈ P, p.Prime) →
      (∀ p ∈ Q, (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      squaredDistance F (mrtArchimedeanTwist 0) N +
        (∑ p ∈ P, 1/(p:ℝ)) ≤ Real.log (Real.log N)/8 →
      ∀ t : ℝ, |t| ≤ (Real.log N)^((1:ℝ)/16) →
      ‖∑ n ∈ Icc 1 N,
        (mrtMissingCoefficient F Q n * conj (mrtArchimedeanTwist t n))/
          ((finitePrimeDivisorCount P n:ℂ)+1)‖ ≤
        (2/(1+|t|)+C*(Real.log N)^(-(1:ℝ)/16))*N := by
  obtain ⟨C,hC,hmean⟩ := near_zero_masked_mean
  refine ⟨C,hC,?_⟩
  filter_upwards [hmean] with N hN
  intro F hF1 hFm hFb Q P hQ hP hcut hdist t ht
  apply mrt_reciprocal_count_polynomial_bound (Icc 1 N) P
    (fun n => mrtMissingCoefficient F Q n * conj (mrtArchimedeanTwist t n))
  intro u hu hu1
  let G := mrtCountMaskedCoefficient F P u
  have hG1 : G 1 = 1 := by
    simp only [G,mrtCountMaskedCoefficient,hF1,mrtCountMask_one P hP,Complex.ofReal_one,mul_one]
  have hGm : Multiplicative G := hFm.mrtCountMaskedCoefficient P hP u
  have hGb : OneBounded G := hFb.mrtCountMaskedCoefficient P hu hu1
  have hd : squaredDistance G (mrtArchimedeanTwist 0) N ≤ Real.log (Real.log N)/8 :=
    (count_mask_distance_zero_le F hFb P hP hu hu1 N).trans hdist
  have hh := hN G hG1 hGm hGb Q hQ hcut hd t ht
  convert hh using 1
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [G, mrtCountMaskedCoefficient, mrtMissingCoefficient,
    halaszPowerPhase, mrtArchimedeanTwist, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FirstRepresentationSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical


theorem candidateSiteKernel_unrestricted_sum {B L T H M : ℕ} {τ C : ℝ}
    (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) (hit : i < t)
    (S R : Finset ℕ) (hS : S ⊆ auxiliaryPrimes B) (hR : R ⊆ auxiliaryPrimes B) :
    candidateSiteKernel B L T H M τ C χ i t S R =
      ∑ ab ∈ (auxiliaryPrimes B).powerset.product (auxiliaryPrimes B).powerset,
        if BlockCandidateAdmissible B L T H τ C ((i,t),ab) ∧ ab.1 ⊆ S ∧ ab.2 ⊆ R then
          candidateCoefficientFactor B L τ C χ ((i,t),ab)*
            regularResidueWeight B L τ C (S \ ab.1)*regularResidueWeight B L τ C (R \ ab.2)
        else 0 := by
  rw [candidateSiteKernel_factor_sum χ i t hit S R]
  let J := (auxiliaryPrimes B).powerset.product (auxiliaryPrimes B).powerset
  have hsub : candidatePairRepresentations B L T H τ C i t S R ⊆ J := by
    intro ab hab
    obtain ⟨ha,hd⟩ := mem_product.mp (mem_filter.mp hab).1
    exact mem_product.mpr ⟨mem_powerset.mpr ((mem_endpointSplits.mp ha).1.trans hS),
      mem_powerset.mpr ((mem_endpointSplits.mp hd).1.trans hR)⟩
  let w := fun ab : Finset ℕ × Finset ℕ =>
    if BlockCandidateAdmissible B L T H τ C ((i,t),ab) ∧ ab.1 ⊆ S ∧ ab.2 ⊆ R then
      candidateCoefficientFactor B L τ C χ ((i,t),ab)*
        regularResidueWeight B L τ C (S \ ab.1)*regularResidueWeight B L τ C (R \ ab.2)
    else 0
  calc
    _ = ∑ ab ∈ candidatePairRepresentations B L T H τ C i t S R, w ab := by
      apply sum_congr rfl
      intro ab hab
      obtain ⟨hp,he⟩ := mem_filter.mp hab
      obtain ⟨ha,hd⟩ := mem_product.mp hp
      exact (ite_eq_left ⟨he,(mem_endpointSplits.mp ha).1,(mem_endpointSplits.mp hd).1⟩).symm
    _ = ∑ ab ∈ J, w ab := by
      apply sum_subset hsub
      intro ab hab hnot
      dsimp only [w]
      split_ifs with hc
      · have hpair := mem_product.mp hab
        have hA := mem_powerset.mp hpair.1
        have hD := mem_powerset.mp hpair.2
        by_cases ha : RegularPrimeSet B L τ C ab.1
        · by_cases hd : RegularPrimeSet B L τ C ab.2
          · by_cases hs : RegularPrimeSet B L τ C (S \ ab.1)
            · by_cases hr : RegularPrimeSet B L τ C (R \ ab.2)
              · exact False.elim (hnot (mem_filter.mpr ⟨mem_product.mpr
                  ⟨mem_endpointSplits.mpr ⟨hc.2.1,ha,hs⟩,
                   mem_endpointSplits.mpr ⟨hc.2.2,hd,hr⟩⟩,hc.1⟩))
              · simp only [regularResidueWeight,hr,ite_false,mul_zero]
            · simp only [regularResidueWeight,hs,ite_false,mul_zero,zero_mul]
          · rw [candidateCoefficientFactor_zero_right χ i t hD hd]
            simp
        · rw [candidateCoefficientFactor_zero_left χ i t hA ha]
          simp
      · rfl


theorem candidateSiteKernel_weighted_expectation {B L T H M : ℕ} {τ C : ℝ}
    (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) (hit : i < t)
    (F : Finset ℕ → Finset ℕ → ℝ) :
    (∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*F S R*
        candidateSiteKernel B L T H M τ C χ i t S R) =
    ∑ ab ∈ (auxiliaryPrimes B).powerset.product (auxiliaryPrimes B).powerset,
      if BlockCandidateAdmissible B L T H τ C ((i,t),ab) then
        candidateCoefficientFactor B L τ C χ ((i,t),ab)*
        (remainderTiltNormalizer B ab.1/(∏ p ∈ ab.1, p : ℕ))*
        (remainderTiltNormalizer B ab.2/(∏ p ∈ ab.2, p : ℕ))*
        regularTiltAverage B L τ C ab.1 (fun U => regularTiltAverage B L τ C ab.2
          (fun V => F (ab.1 ∪ U) (ab.2 ∪ V))) else 0 := by
  let J := (auxiliaryPrimes B).powerset.product (auxiliaryPrimes B).powerset
  let W := fun (ab : Finset ℕ × Finset ℕ) (S R : Finset ℕ) =>
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*F S R*
      if BlockCandidateAdmissible B L T H τ C ((i,t),ab) ∧ ab.1 ⊆ S ∧ ab.2 ⊆ R then
        candidateCoefficientFactor B L τ C χ ((i,t),ab)*
        regularResidueWeight B L τ C (S \ ab.1)*regularResidueWeight B L τ C (R \ ab.2)
      else 0
  have hexpand : (∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*F S R*
        candidateSiteKernel B L T H M τ C χ i t S R) =
      ∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset,
        ∑ ab ∈ J, W ab S R := by
    apply sum_congr rfl
    intro S hS
    apply sum_congr rfl
    intro R hR
    rw [candidateSiteKernel_unrestricted_sum χ i t hit S R (mem_powerset.mp hS) (mem_powerset.mp hR),mul_sum]
  rw [hexpand]
  calc
    _ = ∑ ab ∈ J, ∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset,
        W ab S R := by
      simp_rw [sum_comm (s := (auxiliaryPrimes B).powerset) (t := J)]
    _ = _ := by
      apply sum_congr rfl
      intro ab hab
      have hp := mem_product.mp hab
      have hA := mem_powerset.mp hp.1
      have hD := mem_powerset.mp hp.2
      by_cases he : BlockCandidateAdmissible B L T H τ C ((i,t),ab)
      · rw [ite_eq_left he]
        have hpoint (S R : Finset ℕ) : W ab S R =
            candidateCoefficientFactor B L τ C χ ((i,t),ab)*
              (if ab.1 ⊆ S ∧ ab.2 ⊆ R then
                bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
                bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
                regularResidueWeight B L τ C (S \ ab.1)*regularResidueWeight B L τ C (R \ ab.2)*F S R
              else 0) := by
          dsimp only [W]
          simp only [he,true_and]
          split_ifs <;> ring
        simp_rw [hpoint,← mul_sum]
        rw [regular_pair_change_of_measure hA hD F]
        ring
      · simp only [W,he,false_and,ite_false,mul_zero,sum_const_zero]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FirstPairMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def candidateFirstPairMass (B L T H : ℕ) (τ C : ℝ)
    {M : ℕ} (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) : ℝ :=
  ∑ ab ∈ (auxiliaryPrimes B).powerset.product (auxiliaryPrimes B).powerset,
    if BlockCandidateAdmissible B L T H τ C ((i,t),ab) then
      candidateCoefficientFactor B L τ C χ ((i,t),ab)*
      (remainderTiltNormalizer B ab.1/(∏ p ∈ ab.1, p : ℕ))*
      (remainderTiltNormalizer B ab.2/(∏ p ∈ ab.2, p : ℕ)) else 0

theorem candidateFirstPairMass_term_le {B L T H M : ℕ} {τ C : ℝ}
    (hB : 10 ≤ B) (hT : 0 < T) (hTs : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) (A D : Finset ℕ)
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B)
    (he : BlockCandidateAdmissible B L T H τ C ((i,t),(A,D))) (hχ : χ ((i,t),(A,D)) ≤ 1) :
    candidateCoefficientFactor B L τ C χ ((i,t),(A,D))*
      (remainderTiltNormalizer B A/(∏ p ∈ A, p : ℕ))*
      (remainderTiltNormalizer B D/(∏ p ∈ D, p : ℕ)) ≤
    (B : ℝ)*independentRootMean B L τ C*
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) A*
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) D*
      supportedEndpointTest B T (∏ p ∈ A, p) (t.val-i.val) (∏ p ∈ D, p) := by
  let e : BlockCandidateIndex M := ((i,t),(A,D))
  let QA := remainderTiltNormalizer B A/(∏ p ∈ A, p : ℕ)
  let QD := remainderTiltNormalizer B D/(∏ p ∈ D, p : ℕ)
  have hQA : 0 ≤ QA := div_nonneg (remainderTiltNormalizer_nonneg B A) (Nat.cast_nonneg _)
  have hQD : 0 ≤ QD := div_nonneg (remainderTiltNormalizer_nonneg B D) (Nat.cast_nonneg _)
  have hroot : 0 ≤ independentRootMean B L τ C/(B : ℝ) :=
    div_nonneg (independentRootMean_nonneg _ _ _ _) (Nat.cast_nonneg B)
  obtain ⟨_,_,_,hc,hrel,_,_,_,_,_,hclo,hchi,hblo,hbhi,_,hahi⟩ := he
  have htest := (regularCoefficientWeight_le B L τ C (candidateQuotient e)).trans
    (supportedEndpointTest_ge hB hT hTs hc hclo hchi hblo hbhi hrel hahi)
  let W := independentRootMean B L τ C/(B : ℝ)*
    (regularCoefficientWeight B L τ C (∏ p ∈ A, p)*QA)*
    (regularCoefficientWeight B L τ C (∏ p ∈ D, p)*QD)
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg hroot
    (mul_nonneg (regularCoefficientWeight_nonneg _ _ _ _ _) hQA))
    (mul_nonneg (regularCoefficientWeight_nonneg _ _ _ _ _) hQD)
  have hbase : W ≤ independentRootMean B L τ C/(B : ℝ)*
      (coefficientWeight B (∏ p ∈ A, p)*QA)*(coefficientWeight B (∏ p ∈ D, p)*QD) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (regularCoefficientWeight_le _ _ _ _ _) hQA) hroot)
      (mul_le_mul_of_nonneg_right (regularCoefficientWeight_le _ _ _ _ _) hQD)
      (mul_nonneg (regularCoefficientWeight_nonneg _ _ _ _ _) hQD)
      (mul_nonneg hroot (mul_nonneg (coefficientWeight_nonneg _ _) hQA))
  calc
    _ = W*regularCoefficientWeight B L τ C (candidateQuotient e)*χ e := by
      dsimp only [W,QA,QD,e,candidateCoefficientFactor,candidateLow,candidateHigh]
      ring
    _ ≤ W*regularCoefficientWeight B L τ C (candidateQuotient e) :=
      mul_le_of_le_one_right (mul_nonneg hW (regularCoefficientWeight_nonneg _ _ _ _ _)) hχ
    _ ≤ (independentRootMean B L τ C/(B : ℝ)*
          (coefficientWeight B (∏ p ∈ A, p)*QA)*(coefficientWeight B (∏ p ∈ D, p)*QD))*
        supportedEndpointTest B T (∏ p ∈ A, p) (t.val-i.val) (∏ p ∈ D, p) := by
      exact mul_le_mul hbase htest (regularCoefficientWeight_nonneg _ _ _ _ _)
        (mul_nonneg (mul_nonneg hroot (mul_nonneg (coefficientWeight_nonneg _ _) hQA))
          (mul_nonneg (coefficientWeight_nonneg _ _) hQD))
    _ = _ := by
      dsimp only [QA,QD]
      rw [coefficient_tilt_mass (by omega) hA,coefficient_tilt_mass (by omega) hD]
      have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
      field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FirstPairMassBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem halfPrimeSubsetMass_nonneg {B : ℕ} {A : Finset ℕ}
    (hA : A ∈ (auxiliaryPrimes B).powerset) :
    0 ≤ bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) A := by
  apply bernoulliSubsetMass_nonneg (mem_powerset.mp hA)
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).two_le
  exact ⟨div_nonneg (by norm_num) (by linarith),
    (div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith)⟩

theorem supportedEndpointTest_half_mean_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (T b j : ℕ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      Disjoint b.primeFactors (Nat.primesLE (auxiliaryCutoff B)) →
      (∑ A ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) A*
        supportedEndpointTest B T b j (∏ p ∈ A, p)) ≤
        K/((B : ℝ)*T)*singularFactor 24 j := by
  obtain ⟨K,hK,hbound⟩ := endpointCoefficientMass_bound hFord hM
    (show (0 : ℝ) < 1/2 by norm_num) (16/5)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hmass hB
  intro T b j hT hTs hj hbrough
  by_cases hw : EndpointCoefficientWindow B T b
  · obtain ⟨c,hc,hlog,_,hlo,hhi⟩ := hw
    have hscale := endpointRowScale_window (by omega) hT hc hlog hlo hhi
    have hsize := endpointCoefficientWindow_size hB hTs
      (show EndpointCoefficientWindow B T b from ⟨c,hc,hlog,by assumption,hlo,hhi⟩)
    simp only [supportedEndpointTest,show EndpointCoefficientWindow B T b from
      ⟨c,hc,hlog,by assumption,hlo,hhi⟩,ite_true,endpointCoefficientTest_mean]
    exact hmass T _ j b hT hscale.1 hscale.2.2 hj hsize hbrough
  · simp only [supportedEndpointTest,hw,ite_false,mul_zero,sum_const_zero]
    exact mul_nonneg (div_nonneg hK.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (zero_le_one.trans (singularFactor_one_le (by norm_num) j))


theorem candidateFirstPairMass_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H M : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ (χ : BlockCandidateIndex M → ℝ), (∀ e, χ e ≤ 1) →
      ∀ (i t : Fin M), i < t →
        candidateFirstPairMass B L T H τ C χ i t ≤ K/(T : ℝ)*singularFactor 24 (t.val-i.val) := by
  obtain ⟨K,hK,hmass⟩ := supportedEndpointTest_half_mean_bound hFord hM
  obtain ⟨D,hD,hroot⟩ := independentRootMean_bounded hM
  refine ⟨D*K,by positivity,?_⟩
  filter_upwards [hmass,hroot,eventually_ge_atTop 10] with B hmass hroot hB
  intro L T H M τ C hT hTs χ hχ i t hit
  have hj : t.val-i.val ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hit)
  have hBr : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  let μ := bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p)
  have hμ (A : Finset ℕ) (hA : A ∈ (auxiliaryPrimes B).powerset) : 0 ≤ μ A := halfPrimeSubsetMass_nonneg hA
  have hs : 0 ≤ singularFactor 24 (t.val-i.val) :=
    zero_le_one.trans (singularFactor_one_le (by norm_num) _)
  have hfixed (A : Finset ℕ) (hA : A ∈ (auxiliaryPrimes B).powerset) :
      (∑ E ∈ (auxiliaryPrimes B).powerset, μ E*
        supportedEndpointTest B T (∏ p ∈ A, p) (t.val-i.val) (∏ p ∈ E, p)) ≤
        K/((B : ℝ)*T)*singularFactor 24 (t.val-i.val) := by
    apply hmass T _ _ hT hTs hj
    rw [Nat.primeFactors_prod (fun p hp => auxiliaryPrimes_prime B p (mem_powerset.mp hA hp))]
    exact auxiliarySubset_disjoint_small (mem_powerset.mp hA)
  calc
    _ ≤ ∑ ab ∈ (auxiliaryPrimes B).powerset.product (auxiliaryPrimes B).powerset,
        (B : ℝ)*independentRootMean B L τ C*μ ab.1*μ ab.2*
          supportedEndpointTest B T (∏ p ∈ ab.1, p) (t.val-i.val) (∏ p ∈ ab.2, p) := by
      apply sum_le_sum
      intro ab hab
      have hp := mem_product.mp hab
      split_ifs with he
      · exact candidateFirstPairMass_term_le hB hT hTs χ i t ab.1 ab.2
          (mem_powerset.mp hp.1) (mem_powerset.mp hp.2) he (hχ _)
      · exact mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (independentRootMean_nonneg _ _ _ _))
          (hμ _ hp.1)) (hμ _ hp.2)) (supportedEndpointTest_nonneg _ _ _ _ _)
    _ = (B : ℝ)*independentRootMean B L τ C*
        ∑ A ∈ (auxiliaryPrimes B).powerset, μ A*
          ∑ E ∈ (auxiliaryPrimes B).powerset, μ E*
            supportedEndpointTest B T (∏ p ∈ A, p) (t.val-i.val) (∏ p ∈ E, p) := by
      rw [Finset.product_eq_sprod,sum_product]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro A _
      apply sum_congr rfl
      intro E _
      ring
    _ ≤ (B : ℝ)*independentRootMean B L τ C*
        ∑ A ∈ (auxiliaryPrimes B).powerset, μ A*
          (K/((B : ℝ)*T)*singularFactor 24 (t.val-i.val)) := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (Nat.cast_nonneg B) (independentRootMean_nonneg _ _ _ _))
      apply sum_le_sum
      intro A hA
      exact mul_le_mul_of_nonneg_left (hfixed A hA) (hμ A hA)
    _ = independentRootMean B L τ C*K/(T : ℝ)*singularFactor 24 (t.val-i.val) := by
      rw [← sum_mul,bernoulliSubsetMass_sum,one_mul]
      field_simp
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hroot L τ C) hK.le) hTr.le) hs

end JointDickman

end OAI

end
