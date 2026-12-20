import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RemainderKernel
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleBigO
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedCandidateMultiplicity
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SignedRemainderError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FixedDivisorWeights

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/RemainderKernelEstimate.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def subsetKernelBilinear (B : ℕ) (g h : Finset ℕ → ℝ)
    (K : Finset ℕ → Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset,
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*g S*h R*K S R

open Classical in
theorem remainderKernel_regularity_estimate
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, ∀ τ : ℝ, 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ C : ℝ, 0 ≤ C → ∀ F : Finset ℕ → Finset ℕ → ℝ,
          (∀ A ∈ (auxiliaryPrimes B).powerset, ∀ D ∈ (auxiliaryPrimes B).powerset,
            0 ≤ F A D) →
          (∀ A ∈ (auxiliaryPrimes B).powerset, ∀ D ∈ (auxiliaryPrimes B).powerset,
            F A D ≠ 0 → (∏ p ∈ A,p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
              (∏ p ∈ D,p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B)) →
          ∀ g h : Finset ℕ → ℝ, (∀ S, |g S| ≤ 1) → (∀ R, |h R| ≤ 1) →
          |subsetKernelBilinear B g h (retainedSubsetKernel (auxiliaryPrimes B) F)-
            subsetKernelBilinear B g h (regularRemainderKernel B L τ C F)| ≤
          K*(ε B+Real.exp (-(1/10 : ℝ)*C))*
            (∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
              bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) A*
              bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) D*F A D) := by
  obtain ⟨K,hK,hloss⟩ := weighted_remainder_failure hM
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hloss⟩ := hloss L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hloss] with B hb
  intro C hC F hF hs g h hg hh
  calc
    _ ≤ ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
        |F A D| *fairRemainingPairFailure B L τ C A D :=
      retentionKernel_remaining_error B L τ C F g h hg hh
    _ = ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
        F A D*fairRemainingPairFailure B L τ C A D := by
      apply sum_congr rfl
      intro A hA
      apply sum_congr rfl
      intro D hD
      rw [abs_of_nonneg (hF A hA D hD)]
    _ ≤ _ := hb C hC F hF hs

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CandidateRetentionKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
noncomputable def candidateRetainedWeight (B L j : ℕ) (τ C : ℝ) (T V : ℕ)
    (A D : Finset ℕ) : ℝ :=
  if RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D then
    B*∑ c ∈ Ioc 0 V, regularArithmeticScalar B L j τ C T c (∏ p ∈ A,p) (∏ p ∈ D,p)
  else 0

open Classical in
theorem regularRetainedArithmeticKernel_eq (B L j : ℕ) (τ C : ℝ) (T V : ℕ)
    (S R : Finset ℕ) :
    regularRetainedArithmeticKernel B L j τ C T V S R =
      regularRemainderKernel B L τ C (candidateRetainedWeight B L j τ C T V) S R := by
  unfold regularRetainedArithmeticKernel regularRemainderKernel candidateRetainedWeight
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro D _
  have he : ((RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C (S \ A)) ∧
      (RegularPrimeSet B L τ C D ∧ RegularPrimeSet B L τ C (R \ D))) =
      ((RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D) ∧
      (RegularPrimeSet B L τ C (S \ A) ∧ RegularPrimeSet B L τ C (R \ D))) := by
    apply propext
    tauto
  simp_rw [he]
  by_cases hs : RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D
  all_goals by_cases hr : RegularPrimeSet B L τ C (S \ A) ∧ RegularPrimeSet B L τ C (R \ D)
  all_goals simp only [hs,hr,and_self,and_false,false_and,ite_true,ite_false,
    mul_zero,sum_const_zero]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro c _
  ring

open Classical in
theorem candidateRetainedWeight_bounds (B L j : ℕ) (τ C : ℝ) (T V : ℕ) (A D : Finset ℕ) :
    0 ≤ candidateRetainedWeight B L j τ C T V A D ∧
      candidateRetainedWeight B L j τ C T V A D ≤
        amplificationProductWeight B j T V (∏ p ∈ D,p) (∏ p ∈ A,p) := by
  have hscalar (c : ℕ) :
      0 ≤ regularArithmeticScalar B L j τ C T c (∏ p ∈ A,p) (∏ p ∈ D,p) ∧
      regularArithmeticScalar B L j τ C T c (∏ p ∈ A,p) (∏ p ∈ D,p) ≤
        amplificationScalarWeight B j T c (∏ p ∈ A,p) (∏ p ∈ D,p) := by
    unfold regularArithmeticScalar
    split_ifs
    · exact ⟨(amplificationScalarWeight_bounds ..).1,le_rfl⟩
    · exact ⟨le_rfl,(amplificationScalarWeight_bounds ..).1⟩
  unfold candidateRetainedWeight amplificationProductWeight
  split_ifs
  · exact ⟨mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun c _ => (hscalar c).1)),
      mul_le_mul_of_nonneg_left (sum_le_sum (fun c _ => (hscalar c).2)) (Nat.cast_nonneg _)⟩
  · exact ⟨le_rfl,mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg (fun c _ => (amplificationScalarWeight_bounds ..).1))⟩

open Classical in
theorem candidateRetainedWeight_support {B L j T V : ℕ} {τ C : ℝ}
    (hB : 30 ≤ B) (hT : 0 < T) (hlogT : Real.log T ≤ (B : ℝ)/10)
    {A D : Finset ℕ} (hw : candidateRetainedWeight B L j τ C T V A D ≠ 0) :
    (∏ p ∈ A,p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
      (∏ p ∈ D,p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) := by
  have hweight := candidateRetainedWeight_bounds B L j τ C T V A D
  have hprod : amplificationProductWeight B j T V (∏ p ∈ D,p) (∏ p ∈ A,p) ≠ 0 := by
    intro hz
    exact hw (le_antisymm (hweight.2.trans_eq hz) hweight.1)
  unfold amplificationProductWeight at hprod
  obtain ⟨c,hc,hcne⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hprod)
  obtain ⟨_,_,_,hclog,hlo,hhi,ha,had,_⟩ := amplificationScalarWeight_support
    (show 0 < B by omega) hT (mem_Ioc.mp hc).1 hcne
  have hBr : (30 : ℝ) ≤ B := by exact_mod_cast hB
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hcr : (0 : ℝ) < c := by exact_mod_cast (mem_Ioc.mp hc).1
  have hTexp : (T : ℝ) ≤ Real.exp ((B : ℝ)/10) := by
    rw [← Real.exp_log hTr]
    exact Real.exp_le_exp.mpr hlogT
  have hcexp : (c : ℝ) ≤ Real.exp (2*(B : ℝ)) := by
    rw [← Real.exp_log hcr]
    exact Real.exp_le_exp.mpr hclog
  have htwo : (2 : ℝ) ≤ Real.exp ((11/10 : ℝ)*B) := by
    have hh := Real.add_one_le_exp ((11/10 : ℝ)*B)
    linarith
  have hupper : (2*T*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) := by
    have hh : (2 : ℝ)*T*c ≤
        Real.exp ((11/10 : ℝ)*B)*Real.exp ((B : ℝ)/10)*Real.exp (2*(B : ℝ)) :=
      mul_le_mul (mul_le_mul htwo hTexp (Nat.cast_nonneg _) (Real.exp_pos _).le)
        hcexp (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have he : Real.exp ((11/10 : ℝ)*B)*Real.exp ((B : ℝ)/10)*Real.exp (2*(B : ℝ)) =
        Real.exp ((16/5 : ℝ)*B) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    rw [he] at hh
    exact_mod_cast hh
  exact ⟨(by exact_mod_cast hhi : ((∏ p ∈ A,p : ℕ) : ℝ) ≤ (2*T*c : ℕ)).trans hupper,
    (by exact_mod_cast had : ((∏ p ∈ D,p : ℕ) : ℝ) ≤ (2*T*c : ℕ)).trans hupper⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ArithmeticKernelPeriod.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem actualCandidateKernel_explicit (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (u : ℕ) :
    actualCandidateKernel B L T H M τ C χ u =
      candidateMatrix
        (fun e : blockCandidates B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1))) => e.val.1.1)
        (fun e => e.val.1.2)
        (fun e => candidateRootWeight B L τ C (fun i => coefficientPrimeSet B (u+(i.val+1))) χ e.val
          (coefficientPrimeSet B (candidateArithmeticQuotient u e.val))) := by
  funext i k
  unfold actualCandidateKernel independentCandidateKernel candidateMatrix
  simp only [arithmeticCandidatePrimeFamily_transpose]

theorem actualCandidateKernel_modEq {B L T H M u v : ℕ} {τ C : ℝ}
    (hT : T ≤ auxiliaryCutoff B) (h : u ≡ v [MOD auxiliarySquarePeriod B])
    (χ : BlockCandidateIndex M → ℝ) :
    actualCandidateKernel B L T H M τ C χ u = actualCandidateKernel B L T H M τ C χ v := by
  rw [actualCandidateKernel_explicit,actualCandidateKernel_explicit]
  have hs := blockPrimeSites_modEq (M := M) h
  rw [hs]
  funext i k
  unfold candidateMatrix
  apply sum_congr rfl
  intro e _
  have he : e.val ∈ blockCandidates B L T H M τ C
      (fun i => coefficientPrimeSet B (u+(i.val+1))) := by
    rw [hs]
    exact e.property
  dsimp only
  rw [candidateArithmeticQuotient_modEq hT h he]

theorem actualCandidateCutError_modEq {B L T H M u v : ℕ} {τ C : ℝ}
    (hT : T ≤ auxiliaryCutoff B) (h : u ≡ v [MOD auxiliarySquarePeriod B])
    (χ : BlockCandidateIndex M → ℝ) :
    actualCandidateCutError B L T H M τ C χ u = actualCandidateCutError B L T H M τ C χ v := by
  unfold actualCandidateCutError
  rw [actualCandidateKernel_modEq hT h χ,blockPrimeSites_modEq h]

noncomputable def residueCandidateCutError (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (a : ZMod (auxiliarySquarePeriod B)) : ℝ :=
  actualCandidateCutError B L T H M τ C χ a.val

theorem residueCandidateCutError_natCast {B L T H M : ℕ} {τ C : ℝ}
    (hT : T ≤ auxiliaryCutoff B) (χ : BlockCandidateIndex M → ℝ) (u : ℕ) :
    residueCandidateCutError B L T H M τ C χ u = actualCandidateCutError B L T H M τ C χ u := by
  unfold residueCandidateCutError
  rw [ZMod.val_natCast]
  exact actualCandidateCutError_modEq hT (Nat.mod_modEq u _) χ

theorem actualCandidateCutError_mean_tendsto {B L T H M : ℕ} {τ C : ℝ}
    (hT : T ≤ auxiliaryCutoff B) (χ : BlockCandidateIndex M → ℝ) :
    Tendsto (fun N : ℕ => (∑ u ∈ range N, actualCandidateCutError B L T H M τ C χ u)/(N : ℝ))
      atTop (𝓝 (arithmeticSquareMean B (actualCandidateCutError B L T H M τ C χ))) := by
  let f := residueCandidateCutError B L T H M τ C χ
  have hf (u : ℕ) : f u = actualCandidateCutError B L T H M τ C χ u :=
    residueCandidateCutError_natCast hT χ u
  have ht := real_periodic_moment_tendsto f 1
  simp only [pow_one,hf] at ht
  have hs := residue_sum_eq_range (fun a : ZMod (auxiliarySquarePeriod B) => (f a : ℂ))
  have hs' : (∑ a : ZMod (auxiliarySquarePeriod B), f a) =
      ∑ u ∈ range (auxiliarySquarePeriod B), actualCandidateCutError B L T H M τ C χ u := by
    simp only [hf] at hs
    exact_mod_cast hs
  have hQ : auxiliarySquarePeriod B = ∏ p ∈ auxiliaryPrimes B, p^2 := by
    unfold auxiliarySquarePeriod
    exact (prod_pow _ _ _).symm
  have hQr : (auxiliarySquarePeriod B : ℝ) = ∏ p ∈ auxiliaryPrimes B, (p : ℝ)^2 := by
    rw [hQ]
    simp only [Nat.cast_prod,Nat.cast_pow]
  rw [hs',hQr,hQ] at ht
  exact ht

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SubsetKernelProductLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem subsetKernel_product_mean (B : ℕ) (g h : Finset ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    subsetKernelBilinear B g h (retainedSubsetKernel (auxiliaryPrimes B)
      (fun A D => f (∏ p ∈ A,p) (∏ p ∈ D,p))) =
    ∑ a ∈ primeSplitProductSupport (auxiliaryPrimes B),
      ∑ b ∈ primeSplitProductSupport (auxiliaryPrimes B),
        signedSplitProductMass (auxiliaryPrimes B) g a*
        signedSplitProductMass (auxiliaryPrimes B) h b*f a b := by
  let P := auxiliaryPrimes B
  let μ := bernoulliSubsetMass P (fun p => 1/(p : ℝ))
  have hone (a : ℕ) :
      (∑ b ∈ primeSplitProductSupport P, signedSplitProductMass P h b*f a b) =
      ∑ R ∈ P.powerset, μ R*h R*∑ D ∈ P.powerset, subsetRetentionMass R D*f a (∏ p ∈ D,p) :=
    signedSplitProductMass_sum P h (f a)
  symm
  calc
    _ = ∑ a ∈ primeSplitProductSupport P, signedSplitProductMass P g a*
        (∑ b ∈ primeSplitProductSupport P, signedSplitProductMass P h b*f a b) := by
      simp only [P,mul_sum,mul_assoc]
    _ = ∑ a ∈ primeSplitProductSupport P, signedSplitProductMass P g a*
        (∑ R ∈ P.powerset, μ R*h R*
          ∑ D ∈ P.powerset, subsetRetentionMass R D*f a (∏ p ∈ D,p)) := by
      simp_rw [hone]
    _ = ∑ S ∈ P.powerset, μ S*g S*
        ∑ A ∈ P.powerset, subsetRetentionMass S A*
          (∑ R ∈ P.powerset, μ R*h R*
            ∑ D ∈ P.powerset, subsetRetentionMass R D*f (∏ p ∈ A,p) (∏ p ∈ D,p)) :=
      signedSplitProductMass_sum P g (fun a =>
        ∑ R ∈ P.powerset, μ R*h R*
          ∑ D ∈ P.powerset, subsetRetentionMass R D*f a (∏ p ∈ D,p))
    _ = _ := by
      unfold subsetKernelBilinear retainedSubsetKernel
      simp_rw [mul_sum]
      conv_lhs => arg 2; ext S; rw [sum_comm]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro R _
      apply sum_congr rfl
      intro A _
      apply sum_congr rfl
      intro D _
      dsimp only [μ]
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/FixedResidueReduction.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def residueBinAverage {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} (r : ZMod q) (H z : ℝ) : ℂ :=
  (∑ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊, if (n : ZMod q) = r then
    (binLabel E ζ n-μ)*(w n : ℂ) else 0)/(H : ℂ)

theorem residueBinAverage_unit {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} (r : (ZMod q)ˣ) (H z : ℝ) :
    residueBinAverage E ζ μ w (r : ZMod q) H z = unitProgressionBinAverage E ζ μ w r H z := rfl

theorem natCast_fixed_residue_iff {d e a n : ℕ} (hd : d ≠ 0) :
    (n : ZMod (d*e)) = ((d*a : ℕ) : ZMod (d*e)) ↔
      d ∣ n ∧ (n/d : ℕ) ≡ a [MOD e] := by
  rw [ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    have hm := h.of_dvd (dvd_mul_right d e)
    have hdn : d ∣ n := (hm.dvd_iff (dvd_refl d)).mpr (dvd_mul_right d a)
    refine ⟨hdn,?_⟩
    have hh : d*(n/d) ≡ d*a [MOD d*e] := by simpa only [Nat.mul_div_cancel' hdn] using h
    exact hh.mul_left_cancel' hd
  · rintro ⟨hdn,h⟩
    have hh := h.mul_left' d
    simpa only [Nat.mul_div_cancel' hdn] using hh

theorem sum_fixed_residue {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) (l u d e a : ℕ) (hd : 0 < d) :
    (∑ n ∈ Ioc l u, if (n : ZMod (d*e)) = ((d*a : ℕ) : ZMod (d*e)) then f n else 0) =
      ∑ k ∈ Ioc (l/d) (u/d), if (k : ZMod e) = (a : ZMod e) then f (d*k) else 0 := by
  have he (n : ℕ) : (if (n : ZMod (d*e)) = ((d*a : ℕ) : ZMod (d*e)) then f n else 0) =
      if d ∣ n then (if (n/d : ℕ) ≡ a [MOD e] then f n else 0) else 0 := by
    simp only [natCast_fixed_residue_iff hd.ne']
    split_ifs <;> simp_all
  simp_rw [he]
  rw [sum_divisible_interval (fun n => if (n/d : ℕ) ≡ a [MOD e] then f n else 0) l u d hd]
  apply sum_congr rfl
  intro k _
  simp only [Nat.mul_div_cancel_left k hd,ZMod.natCast_eq_natCast_iff]

theorem residueBinAverage_dilate {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ)
    (w v : ArithmeticFunction ℝ) (c : ℝ)
    {d : ℕ} (hd : 0 < d) (e a : ℕ)
    (hweight : ∀ k, w (d*k) = c*v k)
    (hbin : ∀ k, binLabel E ζ (d*k) = binLabel E ζ k)
    {H : ℝ} (hH : 0 < H) (z : ℝ) :
    residueBinAverage E ζ μ w ((d*a : ℕ) : ZMod (d*e)) H z =
      (c : ℂ)/(d : ℂ)*
        residueBinAverage E ζ μ v
          (a : ZMod e) (H/d) (z/d) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  unfold residueBinAverage
  rw [sum_fixed_residue _ _ _ _ _ _ hd]
  simp_rw [hweight,hbin,Complex.ofReal_mul]
  rw [show z/(d : ℝ)+H/d = (z+H)/d by ring,Nat.floor_div_natCast,Nat.floor_div_natCast]
  simp only [Complex.ofReal_div,Complex.ofReal_natCast]
  have he (k : ℕ) : (if (k : ZMod e) = a then
      (binLabel E ζ k-μ)*((c : ℂ)*
        (v k : ℂ)) else 0) =
      (c : ℂ)*
        (if (k : ZMod e) = a then (binLabel E ζ k-μ)*
          (v k : ℂ) else 0) := by
    split_ifs <;> ring
  simp_rw [he]
  rw [← mul_sum]
  field_simp

theorem residueBinAverage_fixed_divisor {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (t : ℕ → ℝ)
    {d : ℕ} (hd : 0 < d) (e a : ℕ)
    (hbin : ∀ k, binLabel E ζ (d*k) = binLabel E ζ k)
    {H : ℝ} (hH : 0 < H) (z : ℝ) :
    residueBinAverage E ζ μ (finitePrimeWeight P t) ((d*a : ℕ) : ZMod (d*e)) H z =
      ((finitePrimeWeight P t d : ℝ) : ℂ)/(d : ℂ)*
        residueBinAverage E ζ μ (finitePrimeWeight P (fun p => if p ∣ d then 1 else t p))
          (a : ZMod e) (H/d) (z/d) := by
  exact residueBinAverage_dilate E ζ μ _ _ (finitePrimeWeight P t d) hd e a
    (finitePrimeWeight_mul_fixed hP t hd.ne') hbin hH z

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CandidateSquareMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def candidateSquareMoment (B L T H : ℕ) (τ C : ℝ)
    {M : ℕ} (χ : BlockCandidateIndex M → ℝ) (i t : Fin M) : ℝ :=
  ∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset,
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
      (candidateSiteKernel B L T H M τ C χ i t S R)^2

theorem independentSubsetMass_nonneg {B : ℕ} {S : Finset ℕ}
    (hS : S ∈ (auxiliaryPrimes B).powerset) :
    0 ≤ bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S :=
  independentPrimeSetMass_nonneg B ⟨S,hS⟩

theorem candidateSquareMoment_le_multiplicity
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (T H M : ℕ) (C : ℝ)
      (χ : BlockCandidateIndex M → ℝ), (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      ∀ (i t : Fin M), i < t →
        candidateSquareMoment B L T H τ C χ i t ≤
          (B : ℝ)^(-(22/100 : ℝ))*candidateMultiplicityMoment B L T H τ C χ i t := by
  filter_upwards [latentCandidateKernel_square_multiplicity hM hL hτ hτsmall] with B hB
  intro T H M C χ hχ i t hit
  have hpoint (S R : Finset ℕ) : (candidateSiteKernel B L T H M τ C χ i t S R)^2 ≤
      (B : ℝ)^(-(22/100 : ℝ))*(candidatePairRepresentations B L T H τ C i t S R).card*
        candidateSiteKernel B L T H M τ C χ i t S R := by
    have hh := hB C T H M (Function.update (fun _ => S) t R) χ hχ i t hit
    change (candidateSiteKernel B L T H M τ C χ i t S R)^2 ≤
      (B : ℝ)^(-(22/100 : ℝ))*
      (candidatePairRepresentations B L T H τ C i t
        ((Function.update (fun _ => S) t R) i) ((Function.update (fun _ => S) t R) t)).card*
      candidateSiteKernel B L T H M τ C χ i t S R at hh
    simpa only [Function.update_of_ne (ne_of_lt hit),Function.update_self] using hh
  unfold candidateSquareMoment candidateMultiplicityMoment
  rw [mul_sum]
  apply sum_le_sum
  intro S hS
  rw [mul_sum]
  apply sum_le_sum
  intro R hR
  have hh := mul_le_mul_of_nonneg_left (hpoint S R)
    (mul_nonneg (independentSubsetMass_nonneg hS) (independentSubsetMass_nonneg hR))
  convert hh using 1; ring

end JointDickman

end OAI

end
