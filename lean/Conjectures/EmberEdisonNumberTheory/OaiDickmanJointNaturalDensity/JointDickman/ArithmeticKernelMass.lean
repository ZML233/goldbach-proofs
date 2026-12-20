import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeTaylor
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BinMarginalMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphTripleSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticGraphSymmetry
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsquarePrimeSamples
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SignedLagMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/UniformTensorApproximation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open scoped Topology

noncomputable def tensorCutoff (x y z : ℝ) : ℝ :=
  tensorBoxBump x*tensorBoxBump y*tensorBoxBump z

noncomputable def tensorParameterBox : Set (Fin 4 → ℝ) :=
  Set.Icc ![1/4,1/4,1/4,-3] ![17/4,17/4,17/4,3]

theorem tensorCutoff_nonneg (x y z : ℝ) : 0 ≤ tensorCutoff x y z := by
  exact mul_nonneg (mul_nonneg tensorBoxBump.nonneg tensorBoxBump.nonneg)
    tensorBoxBump.nonneg

theorem tensorParameterBox_mem {x y z s : ℝ}
    (hx : x ∈ Set.Icc (1/4 : ℝ) (17/4)) (hy : y ∈ Set.Icc (1/4 : ℝ) (17/4))
    (hz : z ∈ Set.Icc (1/4 : ℝ) (17/4)) (hs : |s| ≤ 3) :
    ![x,y,z,s] ∈ tensorParameterBox := by
  constructor
  · intro i
    fin_cases i
    · exact hx.1
    · exact hy.1
    · exact hz.1
    · exact (abs_le.mp hs).1
  · intro i
    fin_cases i
    · exact hx.2
    · exact hy.2
    · exact hz.2
    · exact (abs_le.mp hs).2

theorem tensorBoxBump_zero_outside {x : ℝ} (hx : x ∉ Set.Icc (1/4 : ℝ) (17/4)) :
    tensorBoxBump x = 0 := by
  apply tensorBoxBump_zero
  by_cases h : x ≤ 1/4
  · exact Or.inl h
  · exact Or.inr (lt_of_not_ge (fun h' => hx ⟨by linarith,h'⟩))

theorem uniform_tensor_approximation (F : (Fin 4 → ℝ) → ℝ)
    (hF : ContinuousOn F tensorParameterBox) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin 4) ℝ, ∀ s : ℝ, |s| ≤ 3 → ∀ x y z : ℝ,
      |F ![x,y,z,s]*tensorCutoff x y z-
        MvPolynomial.eval ![x,y,z,s] P*tensorCutoff x y z| ≤ ε*tensorCutoff x y z := by
  let f : C(tensorParameterBox,ℝ) :=
    ⟨fun p => F p,continuousOn_iff_continuous_domRestrict.mp hF⟩
  obtain ⟨P,hP⟩ := compact_support_polynomial_approximation tensorParameterBox isCompact_Icc f hε
  refine ⟨P,?_⟩
  intro s hs x y z
  by_cases hx : x ∈ Set.Icc (1/4 : ℝ) (17/4)
  · by_cases hy : y ∈ Set.Icc (1/4 : ℝ) (17/4)
    · by_cases hz : z ∈ Set.Icc (1/4 : ℝ) (17/4)
      · have hp := (hP ⟨![x,y,z,s],tensorParameterBox_mem hx hy hz hs⟩).le
        change |MvPolynomial.eval ![x,y,z,s] P-F ![x,y,z,s]| ≤ ε at hp
        rw [← sub_mul,abs_mul,abs_of_nonneg (tensorCutoff_nonneg _ _ _),abs_sub_comm]
        exact mul_le_mul_of_nonneg_right hp (tensorCutoff_nonneg _ _ _)
      · simp [tensorCutoff,tensorBoxBump_zero_outside hz]
    · simp [tensorCutoff,tensorBoxBump_zero_outside hy]
  · simp [tensorCutoff,tensorBoxBump_zero_outside hx]

theorem smooth_arithmetic_tensor_approximation (F : (Fin 4 → ℝ) → ℝ)
    (hF : ContinuousOn F tensorParameterBox) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin 4) ℝ, ∀ (B j : ℕ) (a b l u T t : ℝ) (S : Finset ℤ)
      (s : ℤ → ℝ), (∀ k ∈ S, |s k| ≤ 3) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      |geometricSmoothArithmeticSum B j a b l u T t S
          (fun k x y z => F ![x,y,z,s k]*tensorCutoff x y z) g h-
        geometricSmoothArithmeticSum B j a b l u T t S
          (fun k x y z => MvPolynomial.eval ![x,y,z,s k] P*tensorCutoff x y z) g h| ≤
        ε*geometricSmoothArithmeticSum B j a b l u T t S
          (fun _ x y z => tensorCutoff x y z) (fun _ => 1) (fun _ => 1) := by
  obtain ⟨P,hP⟩ := uniform_tensor_approximation F hF hε
  refine ⟨P,?_⟩
  intro B j a b l u T t S s hs g h hg hh
  rw [← geometricSmoothArithmeticSum_sub,← geometricSmoothArithmeticSum_smul]
  exact geometricSmoothArithmeticSum_abs_le B j a b l u T t S _ _ g h hg hh
    (fun k hk x y z => hP (s k) (hs k hk) x y z)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/WeightedPolynomialTensor.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset
open scoped Topology

theorem geometricSmoothArithmeticSum_weighted_tensor (P : MvPolynomial (Fin 4) ℝ)
    (s r : ℤ → ℝ) (B j : ℕ) (a b l u T t : ℝ) (S : Finset ℤ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    geometricSmoothArithmeticSum B j a b l u T t S
      (fun k x y z => r k*(MvPolynomial.eval ![x,y,z,s k] P*
        tensorBoxBump x*tensorBoxBump y*tensorBoxBump z)) g h =
      ∑ d ∈ P.support, weightedGeometricArithmeticSum B j a b l u T t S
        (fun k => r k*(P.coeff d*(s k)^(d 3))) g h
        (tensorPowerFactor (d 0)) (tensorPowerFactor (d 1)) (tensorPowerFactor (d 2)) := by
  simp_rw [tensor_polynomial_expansion,mul_sum]
  rw [geometricSmoothArithmeticSum_sum]
  apply sum_congr rfl
  intro d _
  have he (k : ℤ) (x y z : ℝ) :
      r k*(P.coeff d*(s k)^(d 3)*tensorPowerFactor (d 0) x*
        tensorPowerFactor (d 1) y*tensorPowerFactor (d 2) z) =
      (r k*(P.coeff d*(s k)^(d 3)))*tensorPowerFactor (d 0) x*
        tensorPowerFactor (d 1) y*tensorPowerFactor (d 2) z := by ring
  simp_rw [he]
  exact geometricSmoothArithmeticSum_separated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem weighted_smooth_tensor_approximation (F : (Fin 4 → ℝ) → ℝ)
    (hF : ContinuousOn F tensorParameterBox) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin 4) ℝ, ∀ (B j : ℕ) (a b l u T t : ℝ) (S : Finset ℤ)
      (s : ℤ → ℝ), (∀ k ∈ S, |s k| ≤ 3) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ 1) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      |geometricSmoothArithmeticSum B j a b l u T t S
          (fun k x y z => r k*(F ![x,y,z,s k]*tensorCutoff x y z)) g h-
        geometricSmoothArithmeticSum B j a b l u T t S
          (fun k x y z => r k*(MvPolynomial.eval ![x,y,z,s k] P*tensorCutoff x y z)) g h| ≤
        ε*geometricSmoothArithmeticSum B j a b l u T t S
          (fun _ x y z => tensorCutoff x y z) (fun _ => 1) (fun _ => 1) := by
  obtain ⟨P,hP⟩ := uniform_tensor_approximation F hF hε
  refine ⟨P,?_⟩
  intro B j a b l u T t S s hs r hr g h hg hh
  rw [← geometricSmoothArithmeticSum_sub,← geometricSmoothArithmeticSum_smul]
  apply geometricSmoothArithmeticSum_abs_le B j a b l u T t S _ _ g h hg hh
  intro k hk x y z
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul (hr k hk) (hP (s k) (hs k hk) x y z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/PolynomialKernelBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem polynomialTermKernel_bounded
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (H : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ (j : ℕ) (T : ℝ) (S : Finset ℤ),
      (∀ k ∈ S, (9/10 : ℝ)*B ≤ Real.log (Real.exp ((k : ℝ)*t)/T)) →
      ∀ s : ℤ → ℝ, (∀ k ∈ S, |s k| ≤ 3) → ∀ x y,
        |polynomialTermKernel P d m B j c H T t S s x y| ≤ C := by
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
  intro j T S hlog s hs x y
  have hcoeff : ∀ k ∈ S, |(P.coeff d*(s k)^(d 3))*
      coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)| ≤ R := by
    intro k hk
    have hden' : |coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)| ≤ D := by
      apply hd.1
      apply (le_div_iff₀ (show (0 : ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
      nlinarith [hlog k hk]
    rw [abs_mul,abs_mul,abs_pow]
    apply mul_le_mul _ hden' (abs_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs k hk) _) (abs_nonneg _)
  exact geometric_primeCoarseKernel_bound hm hB ht (by norm_num) (by norm_num)
    hR hM₀ hM₁ hM₂ S _ _ _ _ hcoeff hw₀ hw₁ hw₂ x y

theorem polynomialPrimeKernel_bounded
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d, 0 < m d)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2))
    (H : (Fin 4 →₀ ℕ) → ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ (j : ℕ) (T : ℝ) (S : Finset ℤ),
      (∀ k ∈ S, (9/10 : ℝ)*B ≤ Real.log (Real.exp ((k : ℝ)*t)/T)) →
      ∀ s : ℤ → ℝ, (∀ k ∈ S, |s k| ≤ 3) → ∀ x y,
        |polynomialPrimeKernel P m B j c H T t S s x y| ≤ C := by
  choose C hC hbound using fun d => polynomialTermKernel_bounded hM hMP P d (hm d) (c d) (hc d) (H d) ht
  refine ⟨∑ d ∈ P.support, C d,sum_nonneg (fun d _ => hC d),?_⟩
  filter_upwards [(eventually_all_finset P.support).mpr (fun d _ => hbound d)] with B hb
  intro j T S hlog s hs x y
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d hd => hb d hd j T S hlog s hs x y))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ArithmeticCandidateKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def candidateArithmeticQuotient {M : ℕ} (u : ℕ)
    (e : BlockCandidateIndex M) : ℕ :=
  divisorEdgeInverse (candidateHigh e) (candidateLow e) (candidateQuotient e)
    (u+(e.1.1.val+1))


theorem candidateArithmeticQuotient_equation {B L T H M u : ℕ} {τ C : ℝ}
    (hT : T ≤ auxiliaryCutoff B) {e : BlockCandidateIndex M}
    (he : e ∈ blockCandidates B L T H M τ C
      (fun i => coefficientPrimeSet B (u+(i.val+1)))) :
    candidateHigh e*candidateLow e*candidateArithmeticQuotient u e+candidateLow e =
      candidateQuotient e*(u+(e.1.1.val+1)) := by
  obtain ⟨hs,ha⟩ := mem_blockCandidates.mp he
  have hlo := (mem_endpointSplits.mp hs.1).1
  have hhi := (mem_endpointSplits.mp hs.2).1
  have hloP := hlo.trans (show coefficientPrimeSet B (u+(e.1.1.val+1)) ⊆ auxiliaryPrimes B
    from filter_subset _ _)
  have hhiP := hhi.trans (show coefficientPrimeSet B (u+(e.1.2.val+1)) ⊆ auxiliaryPrimes B
    from filter_subset _ _)
  have hloD : candidateLow e ∣ u+(e.1.1.val+1) := (primeProduct_dvd_site_iff hloP).mpr hlo
  have hhiD : candidateHigh e ∣ u+(e.1.2.val+1) := (primeProduct_dvd_site_iff hhiP).mpr hhi
  have hapos : 0 < candidateHigh e :=
    prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hhiP hp)).pos)
  have hj := candidateLag_pos ha
  have heq : (candidateHigh e : ℤ)-candidateLow e = (candidateLag e : ℤ)*candidateQuotient e := by
    have h : (candidateHigh e : ℤ) = candidateLow e+(candidateLag e : ℤ)*candidateQuotient e :=
      by exact_mod_cast ha.2.2.2.2.1
    linarith
  have hcop : (candidateHigh e).Coprime (Int.natAbs (candidateLag e : ℤ)) := by
    rw [Int.natAbs_natCast]
    exact auxiliaryProduct_coprime_small hhiP hj (ha.2.2.1.le.trans hT)
  have hshift : ((u+(e.1.1.val+1) : ℕ) : ℤ)+(candidateLag e : ℤ) =
      (u+(e.1.2.val+1) : ℕ) := by
    rw [show (candidateLag e : ℤ) = (e.1.2.val : ℤ)-e.1.1.val from Int.ofNat_sub ha.1.le]
    push_cast
    ring
  obtain ⟨m,hm,_⟩ := natural_divisor_edge_inverse hapos ha.2.2.2.1
    (by omega : 0 < u+(e.1.1.val+1)) hloD heq hcop
    (by rw [hshift]; exact_mod_cast hhiD)
  have hinv : candidateArithmeticQuotient u e = m := divisorEdgeInverse_eq hapos hm
  rw [hinv]
  calc
    _ = candidateLow e*(candidateHigh e*m+1) := by ring
    _ = candidateLow e*(candidateQuotient e*((u+(e.1.1.val+1))/candidateLow e)) := by rw [hm]
    _ = candidateQuotient e*(candidateLow e*((u+(e.1.1.val+1))/candidateLow e)) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' hloD]

theorem arithmeticCandidatePrimeFamily_transpose {M B : ℕ}
    (I : Finset (BlockCandidateIndex M)) (m : BlockCandidateIndex M → ℕ) (e : I) :
    (primeSiteTranspose I (auxiliaryPrimes B) (arithmeticCandidatePrimeFamily B I m) e).val =
      coefficientPrimeSet B (m e.val) := by
  ext p
  by_cases hp : p ∈ auxiliaryPrimes B
  · rw [primeSiteTranspose_mem I (auxiliaryPrimes B)
      (arithmeticCandidatePrimeFamily B I m) e ⟨p,hp⟩]
    simp [arithmeticCandidatePrimeFamily,arithmeticCandidateHit,coefficientPrimeSet,hp,e.property]
  · have hleft : p ∉ (primeSiteTranspose I (auxiliaryPrimes B)
        (arithmeticCandidatePrimeFamily B I m) e).val :=
      fun h => hp (mem_powerset.mp
        (primeSiteTranspose I (auxiliaryPrimes B) (arithmeticCandidatePrimeFamily B I m) e).property h)
    simp [coefficientPrimeSet,hp,hleft]

noncomputable def actualCandidateKernel (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (u : ℕ) : Fin M → Fin M → ℝ :=
  let I := blockCandidates B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1)))
  independentCandidateKernel B L T H M τ C
    (fun i => coefficientPrimeSet B (u+(i.val+1))) χ
    (primeSiteTranspose I (auxiliaryPrimes B)
      (arithmeticCandidatePrimeFamily B I (candidateArithmeticQuotient u)))


theorem actualCandidateKernel_eq_masked {B L T H M u : ℕ} {τ C : ℝ}
    (hT : T ≤ auxiliaryCutoff B) (χ : BlockCandidateIndex M → ℝ)
    (hforce : ∀ e ∈ blockCandidates B L T H M τ C
      (fun i => coefficientPrimeSet B (u+(i.val+1))),
      ¬ CandidateForcedWitness B e (fun i => coefficientPrimeSet B (u+(i.val+1))))
    (hactual : ¬ ArithmeticCoefficientHit B
      (blockCandidates B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1))))
      (candidateArithmeticQuotient u))
    (hmasked : ¬ MaskedCoefficientEvent
      (blockCandidates B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1))))
      (arithmeticPrimePatterns B M u) (fun p => (u : ZMod p.val))) :
    actualCandidateKernel B L T H M τ C χ u =
      independentCandidateKernel B L T H M τ C
        (fun i => coefficientPrimeSet B (u+(i.val+1))) χ
        (primeSiteTranspose _ (auxiliaryPrimes B)
          (maskedPrimeRootFamily _ (arithmeticPrimePatterns B M u) (fun p => (u : ZMod p.val)))) := by
  have heq := arithmetic_roots_eq_masked
    (blockCandidates B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1))))
    (candidateArithmeticQuotient u) (fun _ he => (mem_blockCandidates.mp he).2)
    (fun _ he => candidateArithmeticQuotient_equation hT he) hforce hactual hmasked
  unfold actualCandidateKernel
  dsimp only
  rw [heq]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/GrowingMomentParameters.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical

noncomputable def growingPrimeMoment (X M : ℝ) : ℕ := ⌊Real.log X/Real.log M⌋₊

lemma growingPrimeMoment_bounds {X M : ℝ} (hX : 1 ≤ X) (hM : 1 ≤ Real.log M)
    (hM0 : 0 < M) :
    M^(growingPrimeMoment X M) ≤ X ∧
      X ≤ M^(growingPrimeMoment X M+1) ∧
      (growingPrimeMoment X M:ℝ) ≤ Real.log X := by
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlogM : 0 < Real.log M := by linarith
  have hX0 : 0 < X := by linarith
  have hfloor := Nat.floor_le (div_nonneg hlogX hlogM.le)
  have hceil := Nat.lt_floor_add_one (Real.log X/Real.log M)
  refine ⟨?_,?_,?_⟩
  · rw [← Real.rpow_natCast,Real.rpow_def_of_pos hM0]
    calc
      _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr (by
        have hh := (le_div_iff₀ hlogM).mp hfloor
        dsimp [growingPrimeMoment]
        nlinarith)
      _ = X := Real.exp_log hX0
  · rw [← Real.rpow_natCast,Real.rpow_def_of_pos hM0]
    calc
      X = Real.exp (Real.log X) := (Real.exp_log hX0).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hh := (div_lt_iff₀ hlogM).mp hceil
        dsimp [growingPrimeMoment]
        push_cast
        linarith)
  · exact hfloor.trans (div_le_self hlogX hM)

lemma growing_moment_mass {X M V : ℝ} {r : ℕ}
    (hlog : 3 ≤ Real.log X) (hM : 0 < M) (hlarge : (Real.log X)^100 ≤ M)
    (hr : (r:ℝ) ≤ Real.log X) (hV : M^(-1/6:ℝ) ≤ V)
    {A : ℝ} (hA : A ≤ 9/M) :
    (r:ℝ)*A ≤ M^(-5/8:ℝ)*V^2 := by
  have hl0 : 0 < Real.log X := by linarith
  have hroot : (Real.log X)^(25/6:ℝ) ≤ M^(1/24:ℝ) := by
    have hh := Real.rpow_le_rpow (pow_nonneg hl0.le 100) hlarge (by norm_num : (0:ℝ)≤1/24)
    rw [← Real.rpow_natCast,← Real.rpow_mul hl0.le] at hh
    norm_num at hh
    exact hh
  have hcube : (Real.log X)^3 ≤ (Real.log X)^(25/6:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlow : 9*Real.log X ≤ M^(1/24:ℝ) := by
    have hp : 0 ≤ (Real.log X)*((Real.log X)-3)*((Real.log X)+3) := by positivity
    have hh : 9*Real.log X ≤ (Real.log X)^3 := by nlinarith
    exact hh.trans (hcube.trans hroot)
  have hnum : (r:ℝ)*9 ≤ M^(1/24:ℝ) := by linarith
  have hpow : M^(-1/3:ℝ) ≤ V^2 := by
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hM.le (-1/6:ℝ)) hV 2
    rw [← Real.rpow_mul_natCast hM.le] at hh
    norm_num at hh
    simpa only [neg_div] using hh
  calc
    (r:ℝ)*A ≤ (r:ℝ)*(9/M) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg r)
    _ ≤ M^(1/24:ℝ)/M := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hnum hM.le
    _ = M^(-5/8:ℝ)*M^(-1/3:ℝ) := by
      rw [← Real.rpow_sub_one hM.ne',← Real.rpow_add hM]
      norm_num
    _ ≤ M^(-5/8:ℝ)*V^2 := mul_le_mul_of_nonneg_left hpow (by positivity)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ArithmeticKernelMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem arithmeticLagMass_eq_kernel (B L : ℕ) (τ C : ℝ) (T N : ℕ) (j : ℤ) :
    arithmeticLagMass B L τ C T N j =
      (∑ n ∈ Icc 1 (arithmeticGraphVertexCap B N),
        rawArithmeticGraphKernel B L τ C T N j n)/(N : ℝ) := by
  classical
  unfold arithmeticLagMass rawArithmeticGraphKernel
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  by_cases hj : graphTripleLag i = j
  · simp only [hj, true_and, ite_true]
    rw [← sum_filter]
    have hfilter : (Icc 1 (arithmeticGraphVertexCap B N)).filter
        (fun n => n ∈ graphTripleEdges N i) = graphTripleEdges N i := by
      ext n
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hn => graphTriple_edges_subset hi hn)
    rw [hfilter]
  · simp only [hj, false_and, ite_false, sum_const_zero]


theorem arithmeticKernelMass_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T : ℕ, ∀ j : ℤ,
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      j.natAbs ≤ auxiliaryCutoff B → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, ∀ τ C : ℝ,
        (∑ n ∈ Icc 1 (arithmeticGraphVertexCap B N),
          rawArithmeticGraphKernel B L τ C T N j n)/((B : ℝ)*T*N) ≤
          K*singularFactor 24 j.natAbs/(T : ℝ)+ε := by
  obtain ⟨K,hK,hbound⟩ := arithmeticLagMass_signed_bound hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_gt_atTop 0] with B hB hB0
  intro T j hT hTs hj hjB ε hε
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  filter_upwards [hB T j hT hTs hj hjB (ε*((B : ℝ)*T)) (by positivity)] with N hN
  intro L τ C
  have h := hN L τ C
  rw [arithmeticLagMass_eq_kernel] at h
  have hh := div_le_div_of_nonneg_right h (mul_pos hBr hTr).le
  convert hh using 1
  · ring
  · field_simp

end JointDickman

end OAI

end
