import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeTaylor
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BinCounts
import Conjectures.EmberEdisonNumberTheory.OaiDickmanDecay.JointDickman.Arithmetic.DickmanDistribution
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphEdgeSwap
import Mathlib.Analysis.SpecificLimits.Basic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/TrimmedCandidateRoots.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def arithmeticCandidateHit {M : ℕ} (I : Finset (BlockCandidateIndex M))
    (p : ℕ) (m : BlockCandidateIndex M → ℕ) : I.powerset :=
  ⟨I.filter (fun e => p ∣ m e),mem_powerset.mpr (filter_subset _ _)⟩

noncomputable def trimmedCandidatePrimeHit {M : ℕ} (B : ℕ)
    (I : Finset (BlockCandidateIndex M)) (p : ℕ) [Fact p.Prime]
    (H : (univ : Finset (Fin M)).powerset) (r : ZMod p) : I.powerset :=
  ⟨(maskedCandidatePrimeHit I p H r).val.filter (fun e => p ∉ candidateCoefficientPrimes B e),
    mem_powerset.mpr ((filter_subset _ _).trans (mem_powerset.mp (maskedCandidatePrimeHit I p H r).property))⟩


theorem arithmetic_candidate_hit_eq_trimmed {B L T H M p u : ℕ} {τ C : ℝ}
    [Fact p.Prime] (I : Finset (BlockCandidateIndex M))
    (m : BlockCandidateIndex M → ℕ) (hp : p ∈ auxiliaryPrimes B)
    (he : ∀ e ∈ I, BlockCandidateAdmissible B L T H τ C e)
    (heq : ∀ e ∈ I, candidateHigh e*candidateLow e*m e+candidateLow e =
      candidateQuotient e*(u+(e.1.1.val+1)))
    (hforce : ∀ e ∈ I, ¬ CandidateForcedWitness B e
      (fun i => coefficientPrimeSet B (u+(i.val+1))))
    (hcoeff : ∀ e ∈ I, p ∈ candidateCoefficientPrimes B e → ¬ p ∣ m e) :
    arithmeticCandidateHit I p m = trimmedCandidatePrimeHit B I p
      (blockPrimeHit M p (u : ZMod p)) (u : ZMod p) := by
  apply Subtype.ext
  ext e
  by_cases hei : e ∈ I
  · by_cases hc : p ∈ candidateCoefficientPrimes B e
    · have hn := hcoeff e hei hc
      simp [arithmeticCandidateHit,trimmedCandidatePrimeHit,hei,hc,hn]
    · have hn : ¬ p ∣ candidateLow e ∧ ¬ p ∣ candidateHigh e ∧ ¬ p ∣ candidateQuotient e := by
        have hh : ¬ (p ∣ candidateLow e ∨ p ∣ candidateHigh e ∨ p ∣ candidateQuotient e) :=
          fun h => hc ((mem_candidateCoefficientPrimes e).mpr ⟨hp,h⟩)
        tauto
      have hr := arithmetic_quotient_masked_hit I hei (he e hei) hp (heq e hei)
        hn.2.1 hn.1 hn.2.2 (hforce e hei)
      simpa only [arithmeticCandidateHit,trimmedCandidatePrimeHit,mem_filter,hei,true_and,
        hc,not_false_eq_true,and_true] using hr
  · have hm : e ∉ (maskedCandidatePrimeHit I p (blockPrimeHit M p (u : ZMod p))
        (u : ZMod p)).val := fun h => hei (mem_powerset.mp
          (maskedCandidatePrimeHit I p (blockPrimeHit M p (u : ZMod p)) (u : ZMod p)).property h)
    simp [arithmeticCandidateHit,trimmedCandidatePrimeHit,hei,hm]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinMarginalInput.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

abbrev BinCountState (J : ℕ) := Fin (J-1) → Fin (J+1)

noncomputable def canonicalBinVector (J : ℕ) (x : ℝ) (n : ℕ) : BinCountState J :=
  fun i => ⟨min (binCount (primeBin x J (i.val+1)) n) J,
    (min_le_right _ _).trans_lt (Nat.lt_succ_self J)⟩

noncomputable def binStateDensity (J : ℕ) (A x : ℝ) (r : BinCountState J) : ℝ :=
  (((Ioc 0 ⌊A*x⌋₊).filter (fun n => canonicalBinVector J x n = r)).card : ℝ)/(A*x)

namespace PublishedInputs


def FiniteBinDistributionInput : Prop :=
  ∀ J : ℕ, 2 ≤ J → ∃ ν : BinCountState J → ℝ,
    (∀ r, 0 ≤ ν r) ∧ (∑ r, ν r = 1) ∧
    (∀ A : ℝ, 0 < A → ∀ r,
      Tendsto (fun x : ℝ => binStateDensity J A x r) atTop (𝓝 (ν r))) ∧
    (∀ k : ℕ, 0 < k → k < J →
      (∑ r with ∀ i : Fin (J-1), k ≤ i.val+1 → r i = 0, ν r) =
        dickmanCDF ((k : ℝ)/J))

end PublishedInputs

theorem canonicalBinVector_val {J : ℕ} (hJ : 0 < J) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ A*x →
      ∀ i : Fin (J-1), (canonicalBinVector J x n i).val =
        binCount (primeBin x J (i.val+1)) n := by
  filter_upwards [primeBin_count_eventually_le J hJ A] with x hx n hn hnx i
  exact min_eq_left (hx (i.val+1) (by omega) n hn hnx)

theorem finite_state_sum {G R : Type*} [Fintype G] [DecidableEq G]
    [CommSemiring R] (S : Finset ℕ) (v : ℕ → G) (f : G → R) :
    (∑ n ∈ S, f (v n)) = ∑ r : G, ((S.filter (fun n => v n = r)).card : R)*f r := by
  classical
  calc
    _ = ∑ n ∈ S, ∑ r : G, if v n = r then f r else 0 := by simp
    _ = ∑ r : G, ∑ n ∈ S, if v n = r then f r else 0 := sum_comm
    _ = _ := by simp only [← sum_filter,sum_const,nsmul_eq_mul]

theorem canonical_binLabel_mean
    {J : ℕ} (hJ : 0 < J) (ν : BinCountState J → ℝ)
    (hν : ∀ A : ℝ, 0 < A → ∀ r,
      Tendsto (fun x : ℝ => binStateDensity J A x r) atTop (𝓝 (ν r)))
    (ζ : Fin (J-1) → ℂ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x : ℝ =>
      (∑ n ∈ Ioc 0 ⌊A*x⌋₊, binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ n)/
        (A*x : ℂ)) atTop
      (𝓝 (∑ r : BinCountState J, (ν r : ℂ)*∏ i, ζ i^(r i).val)) := by
  have ht := tendsto_finsetSum univ (fun r _ =>
    ((Complex.continuous_ofReal.tendsto _).comp (hν A hA r)).mul_const
      (∏ i : Fin (J-1), ζ i^(r i).val))
  apply ht.congr'
  filter_upwards [canonicalBinVector_val hJ A] with x hx
  symm
  have he : ∀ n ∈ Ioc 0 ⌊A*x⌋₊,
      binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ n =
        ∏ i, ζ i^(canonicalBinVector J x n i).val := by
    intro n hn
    have hn0 : 1 ≤ n := (mem_Ioc.mp hn).1
    rw [binLabel_apply (by omega : n ≠ 0)]
    apply prod_congr rfl
    intro i _
    rw [hx n hn0 ((Nat.le_floor_iff' (by omega : n ≠ 0)).mp (mem_Ioc.mp hn).2) i]
  rw [sum_congr rfl he,finite_state_sum (Ioc 0 ⌊A*x⌋₊) (canonicalBinVector J x)
    (fun r : BinCountState J => ∏ i, ζ i^(r i).val)]
  simp only [sum_div,Function.comp_apply,binStateDensity,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_mul]
  apply sum_congr rfl
  intro r _
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinStateExtraction.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem exists_bounded_real_count_interpolation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (v : Fin m → ℝ) (hv : Function.Injective v) (F : (ι → Fin m) → ℝ) :
    ∃ c : (ι → Fin m) → ℝ, ∀ t : ι → Fin m,
      F t = ∑ a : ι → Fin m, c a * ∏ i, v (a i)^(t i).val := by
  obtain ⟨c,hc⟩ := exists_bounded_count_interpolation v hv (fun t => (F t : ℂ))
  refine ⟨fun a => (c a).re, fun t => ?_⟩
  have h := congrArg Complex.re (hc t)
  simpa only [Complex.ofReal_re, Complex.re_sum, ← Complex.ofReal_pow,
    ← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] using h

noncomputable def binStateGeneratingAverage (J : ℕ) (z : Fin (J-1) → ℝ) (A x : ℝ) : ℝ :=
  (∑ n ∈ Ioc 0 ⌊A*x⌋₊, ∏ i, z i^(canonicalBinVector J x n i).val)/(A*x)

theorem binStateDensity_interpolation {J : ℕ} (r : BinCountState J)
    (c : BinCountState J → ℝ)
    (hc : ∀ t : BinCountState J, (if t = r then (1 : ℝ) else 0) =
      ∑ a : BinCountState J, c a * ∏ i, interpolationNode (a i)^(t i).val)
    (A x : ℝ) :
    binStateDensity J A x r = ∑ a : BinCountState J,
      c a * binStateGeneratingAverage J (fun i => interpolationNode (a i)) A x := by
  classical
  have he : (((Ioc 0 ⌊A*x⌋₊).filter (fun n => canonicalBinVector J x n = r)).card : ℝ) =
      ∑ n ∈ Ioc 0 ⌊A*x⌋₊, if canonicalBinVector J x n = r then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp
  unfold binStateDensity binStateGeneratingAverage
  rw [he]
  simp_rw [hc]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro a ha
  rw [← mul_sum]
  ring

theorem binStateDensity_sum (J : ℕ) (A x : ℝ) :
    (∑ r : BinCountState J, binStateDensity J A x r) = (⌊A*x⌋₊ : ℝ)/(A*x) := by
  classical
  have he := finite_state_sum (Ioc 0 ⌊A*x⌋₊) (canonicalBinVector J x) (fun _ => (1 : ℝ))
  simp only [mul_one, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.sub_zero] at he
  simp only [binStateDensity, ← sum_div, ← he]

theorem binStateDistribution_of_generating_limits (J : ℕ) (L : BinCountState J → ℝ)
    (hL : ∀ A : ℝ, 0 < A → ∀ a : BinCountState J,
      Tendsto (fun x => binStateGeneratingAverage J (fun i => interpolationNode (a i)) A x)
        atTop (𝓝 (L a))) :
    ∃ ν : BinCountState J → ℝ,
      (∀ r, 0 ≤ ν r) ∧ (∑ r, ν r = 1) ∧
      (∀ A : ℝ, 0 < A → ∀ r, Tendsto (fun x => binStateDensity J A x r) atTop (𝓝 (ν r))) := by
  classical
  have hc (r : BinCountState J) : ∃ c : BinCountState J → ℝ,
      ∀ t : BinCountState J, (if t = r then (1 : ℝ) else 0) =
        ∑ a : BinCountState J, c a * ∏ i, interpolationNode (a i)^(t i).val :=
    exists_bounded_real_count_interpolation (@interpolationNode (J+1)) (interpolationNode_injective _)
      (fun t => if t = r then 1 else 0)
  choose c hc using hc
  let ν (r : BinCountState J) : ℝ := ∑ a, c r a * L a
  have hν (A : ℝ) (hA : 0 < A) (r : BinCountState J) :
      Tendsto (fun x => binStateDensity J A x r) atTop (𝓝 (ν r)) := by
    have ht := tendsto_finsetSum univ (fun a _ => (hL A hA a).const_mul (c r a))
    convert ht using 1
    funext x
    exact binStateDensity_interpolation r (c r) (hc r) A x
  refine ⟨ν, ?_, ?_, hν⟩
  · intro r
    apply ge_of_tendsto (hν 1 zero_lt_one r)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (by simpa using hx.le)
  · have hsum := tendsto_finsetSum univ (fun r _ => hν 1 zero_lt_one r)
    have hfloor := tendsto_nat_floor_div_atTop (R := ℝ)
    simp only [binStateDensity_sum, one_mul] at hsum
    exact tendsto_nhds_unique hsum hfloor

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/PolynomialArithmeticFeatures.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap

noncomputable def polynomialTermKernel (P : MvPolynomial (Fin 4) ℝ)
    (d : Fin 4 →₀ ℕ) (m B j : ℕ) (c : ℕ → ℝ) (H : ℕ)
    (T t : ℝ) (S : Finset ℤ) (s : ℤ → ℝ) :
    (auxiliaryPrimes B → Bool) → (auxiliaryPrimes B → Bool) → ℝ :=
  primeCoarseKernel m B
    (geometricWindowKernel m B t (Real.log (1/4)) (Real.log (17/4)) S
      (endpointSpatialWeight m B t (T/j)
        (fun k => (P.coeff d*(s k)^(d 3))*
          coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B))
        (tensorPowerFactor (d 0)) (tensorPowerFactor (d 1)) (tensorPowerFactor (d 2))))

noncomputable def polynomialPrimeKernel (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B j : ℕ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H : (Fin 4 →₀ ℕ) → ℕ) (T t : ℝ) (S : Finset ℤ) (s : ℤ → ℝ)
    (x y : auxiliaryPrimes B → Bool) : ℝ :=
  ∑ d ∈ P.support, polynomialTermKernel P d (m d) B j (c d) (H d) T t S s x y

theorem polynomialPrimeKernel_test (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B j : ℕ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H : (Fin 4 →₀ ℕ) → ℕ) (T t : ℝ) (S : Finset ℤ) (s : ℤ → ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    (∑ x, ∑ y, fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
      g x*h y*polynomialPrimeKernel P m B j c H T t S s x y) =
    ∑ d ∈ P.support, ∑ x, ∑ y,
      fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
        g x*h y*polynomialTermKernel P d (m d) B j (c d) (H d) T t S s x y := by
  classical
  simp only [polynomialPrimeKernel,mul_sum]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]

theorem polynomial_arithmetic_feature_comparison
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
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*|geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun k x y z => MvPolynomial.eval ![x,y,z,s k] P*
          tensorBoxBump x*tensorBoxBump y*tensorBoxBump z) g h-
        (singularSeries j/(j : ℝ))*(∑ x, ∑ y,
          fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
            g x*h y*polynomialPrimeKernel P m B j c H T t S s x y)| ≤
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
  intro j _ Q hQ hscale hcut T hT hlag S hbox hlog s hs g h hg hh
  let A := fun d : Fin 4 →₀ ℕ => weightedGeometricArithmeticSum B j (1/4) (17/4) (1/4) (17/4)
    T t S (fun k => P.coeff d*(s k)^(d 3)) g h
    (tensorPowerFactor (d 0)) (tensorPowerFactor (d 1)) (tensorPowerFactor (d 2))
  let K := fun d : Fin 4 →₀ ℕ => ∑ x, ∑ y,
    fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
      g x*h y*polynomialTermKernel P d (m d) B j (c d) (H d) T t S s x y
  have hlocal : ∀ d ∈ P.support,
      T*|A d-(singularSeries j/(j : ℝ))*K d| ≤ e d B+δ₀*(T/j)*singularSeries j := by
    intro d hd
    apply hB d hd j Q hQ hscale hcut T hT hlag S hbox hlog
      (fun k => P.coeff d*(s k)^(d 3)) _ g h hg hh
    intro k hk
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs k hk) _) (abs_nonneg _)
  rw [geometricSmoothArithmeticSum_tensor,polynomialPrimeKernel_test, mul_sum,← sum_sub_distrib]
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
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/UniformPrefixGrid.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

lemma norm_prefix_interval_le (f : ℕ → ℂ) {C a b : ℝ}
    (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n‖ ≤ C * (b - a + 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, C := sum_le_sum (fun n _ => hf n)
    _ = C * ((Ioc ⌊a⌋₊ ⌊b⌋₊).card : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (nat_interval_card_le_length ha hab) hC


theorem prefix_grid_uniform_bound (f : ℕ → ℂ) {C d D : ℝ} (N : ℕ)
    (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) (hd : 0 < d)
    (hgrid : ∀ j ≤ N, ‖∑ n ∈ Ioc 0 ⌊(j : ℝ) * d⌋₊, f n‖ ≤ D)
    {u : ℝ} (hu : u ∈ Set.Icc 0 ((N : ℝ) * d)) :
    ‖∑ n ∈ Ioc 0 ⌊u⌋₊, f n‖ ≤ D + C * (d + 1) := by
  let j := ⌊u / d⌋₊
  have hur : 0 ≤ u / d := div_nonneg hu.1 hd.le
  have hjN : j ≤ N := by
    apply Nat.floor_le_of_le
    exact (div_le_iff₀ hd).mpr hu.2
  have hjlo : (j : ℝ) * d ≤ u := by
    have hh := Nat.floor_le hur
    exact (le_div_iff₀ hd).mp hh
  have hjhi : u ≤ (j : ℝ) * d + d := by
    have hh := Nat.lt_floor_add_one (u / d)
    have hh' := (div_lt_iff₀ hd).mp hh
    linarith
  have hj0 : 0 ≤ (j : ℝ) * d := by positivity
  have hsplit : (∑ n ∈ Ioc 0 ⌊u⌋₊, f n) =
      (∑ n ∈ Ioc 0 ⌊(j : ℝ) * d⌋₊, f n) +
        (∑ n ∈ Ioc ⌊(j : ℝ) * d⌋₊ ⌊u⌋₊, f n) := by
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hjlo),
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  rw [hsplit]
  calc
    _ ≤ ‖∑ n ∈ Ioc 0 ⌊(j : ℝ) * d⌋₊, f n‖ +
        ‖∑ n ∈ Ioc ⌊(j : ℝ) * d⌋₊ ⌊u⌋₊, f n‖ := norm_add_le _ _
    _ ≤ D + C * (u - (j : ℝ) * d + 1) :=
      (add_le_add) (hgrid j hjN) (norm_prefix_interval_le f hC hf hj0 hjlo)
    _ ≤ _ := by gcongr; linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/UniformPrefixLimit.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology


theorem uniform_prefix_of_marginal_means (f : ℝ → ℕ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x n, ‖f x n‖ ≤ C)
    (hmean : ∀ A : ℝ, 0 < A → Tendsto
      (fun x : ℝ => (∑ n ∈ Ioc 0 ⌊A * x⌋₊, f x n) / (x : ℂ)) atTop (𝓝 0))
    (R : ℝ) (_hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ u ∈ Set.Icc (0 : ℝ) (R * x),
      ‖∑ n ∈ Ioc 0 ⌊u⌋₊, f x n‖ ≤ ε * x := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (4 * C / ε))
  have hm1 : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hmpos : 0 < m := by exact_mod_cast hm0
  have hCm : C / (m : ℝ) ≤ ε / 4 := by
    apply (div_le_iff₀ hm0).mpr
    have hh := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hm)
    nlinarith
  let N := ⌈R * (m : ℝ)⌉₊
  have hgrid (j : ℕ) : ∀ᶠ x : ℝ in atTop,
      ‖∑ n ∈ Ioc 0 ⌊((j : ℝ) / m) * x⌋₊, f x n‖ ≤ (ε / 2) * x := by
    by_cases hj : j = 0
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simp only [hj, Nat.cast_zero, zero_div, zero_mul, Nat.floor_zero, Ioc_self, sum_empty, norm_zero]
      exact mul_nonneg (by positivity) hx
    · have hjr : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
      have hh := ((hmean ((j : ℝ) / m) (div_pos hjr hm0)).norm).eventually
        (gt_mem_nhds (show ‖(0 : ℂ)‖ < ε / 2 by simpa using (show 0 < ε / 2 by positivity)))
      filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with x hx hx0
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] at hx
      exact ((div_lt_iff₀ hx0).mp hx).le
  have hall : ∀ᶠ x : ℝ in atTop, ∀ j ∈ range (N + 1),
      ‖∑ n ∈ Ioc 0 ⌊((j : ℝ) / m) * x⌋₊, f x n‖ ≤ (ε / 2) * x :=
    (eventually_all_finset (range (N + 1))).mpr (fun j _ => hgrid j)
  filter_upwards [hall, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (4 * C / ε)]
    with x hx hx0 hxlarge
  intro u hu
  have hcover : R * x ≤ (N : ℝ) * (x / m) := by
    have hh := mul_le_mul_of_nonneg_right (Nat.le_ceil (R * (m : ℝ)))
      (show 0 ≤ x / m by positivity)
    change R * (m : ℝ) * (x / m) ≤ (N : ℝ) * (x / m) at hh
    simpa only [mul_assoc, mul_div_cancel₀ _ hm0.ne'] using hh
  have hmesh := prefix_grid_uniform_bound (f x) N hC (hf x) (div_pos hx0 hm0)
    (fun j hj => by
      have hh := hx j (mem_range.mpr (by omega))
      have he : (j : ℝ) * (x / m) = ((j : ℝ) / m) * x := by ring
      simpa only [he] using hh)
    (show u ∈ Set.Icc (0 : ℝ) ((N : ℝ) * (x / m)) from ⟨hu.1, hu.2.trans hcover⟩)
  have hCsmall : C ≤ (ε / 4) * x := by
    have hh := (div_le_iff₀ hε).mp hxlarge
    nlinarith
  have hCmesh : C * (x / m) ≤ (ε / 4) * x := by
    have hh := mul_le_mul_of_nonneg_right hCm hx0.le
    convert hh using 1
    ring
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinMarginalMean.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def binDistributionMean {J : ℕ} (ν : BinCountState J → ℝ)
    (ζ : Fin (J-1) → ℂ) : ℂ := ∑ r, (ν r : ℂ)*∏ i, ζ i^(r i).val

noncomputable def centeredBinPrefix (J : ℕ) (ζ : Fin (J-1) → ℂ) (μ : ℂ)
    (A x : ℝ) : ℂ :=
  (∑ n ∈ Ioc 0 ⌊A*x⌋₊,
    (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ n-μ))/(A*x : ℂ)

theorem binDistributionMean_norm_le_one {J : ℕ} (ν : BinCountState J → ℝ)
    (hν : ∀ r, 0 ≤ ν r) (hνone : ∑ r, ν r = 1)
    (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1) :
    ‖binDistributionMean ν ζ‖ ≤ 1 := by
  unfold binDistributionMean
  calc
    _ ≤ ∑ r : BinCountState J, ‖(ν r : ℂ)*∏ i, ζ i^(r i).val‖ := norm_sum_le _ _
    _ = ∑ r : BinCountState J, ν r := by
      apply sum_congr rfl
      intro r _
      simp [norm_prod,norm_pow,hζ,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hν r)]
    _ = 1 := hνone

theorem centeredBinPrefix_tendsto {J : ℕ} (hJ : 0 < J)
    (ν : BinCountState J → ℝ)
    (hν : ∀ A : ℝ, 0 < A → ∀ r,
      Tendsto (fun x : ℝ => binStateDensity J A x r) atTop (𝓝 (ν r)))
    (ζ : Fin (J-1) → ℂ) {A : ℝ} (hA : 0 < A) :
    Tendsto (centeredBinPrefix J ζ (binDistributionMean ν ζ) A) atTop (𝓝 0) := by
  have hmean := canonical_binLabel_mean hJ ν hν ζ hA
  have hfloor := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp
    ((tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_id.const_mul_atTop hA))
  have hh := hmean.sub (hfloor.const_mul (binDistributionMean ν ζ))
  convert hh using 1
  · funext x
    simp only [centeredBinPrefix,binDistributionMean,sum_sub_distrib,sum_const,
      nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,sub_div,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_mul,Function.comp_apply,id_eq]
    ring
  · simp [binDistributionMean]

theorem centeredBinPrefix_of_published
    (hBill : PublishedInputs.FiniteBinDistributionInput)
    {J : ℕ} (hJ : 2 ≤ J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1) :
    ∃ μ : ℂ, ‖μ‖ ≤ 1 ∧ ∀ A : ℝ, 0 < A →
      Tendsto (centeredBinPrefix J ζ μ A) atTop (𝓝 0) := by
  obtain ⟨ν,hν,hνone,hmeans,_⟩ := hBill J hJ
  exact ⟨binDistributionMean ν ζ,binDistributionMean_norm_le_one ν hν hνone ζ hζ,
    fun A hA => centeredBinPrefix_tendsto (by omega) ν hmeans ζ hA⟩

end JointDickman

end OAI

end
