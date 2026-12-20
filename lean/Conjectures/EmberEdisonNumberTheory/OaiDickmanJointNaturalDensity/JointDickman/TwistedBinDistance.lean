import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AmplificationBoxFeatures
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GridMultiplicityBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticSplitWeights
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FixedDivisorWeights
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BinMarginalMean
import Mathlib.Algebra.Order.Floor.Semifield
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceTail
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortIntervalConsequences

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateMultiplicityBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology


theorem tiltedCandidatePairCount_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 10000 ≤ L) {η cap : ℝ} (hη : 0 < η) (hcap : 0 < cap) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ cap ∧ τ ≤ samplingTau ∧
      ∀ᶠ B : ℕ in atTop, ∀ (T H M : ℕ) (C : ℝ) (i t : Fin M) (A D : Finset ℕ),
        (T : ℝ) ≤ Real.exp B →
        A ⊆ auxiliaryPrimes B → D ⊆ auxiliaryPrimes B →
        RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C D →
        (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
        (∏ p ∈ D, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
        0 < t.val-i.val → t.val-i.val ≤ auxiliaryCutoff B →
        ((t.val-i.val : ℕ) : ℝ) ≤ (B : ℝ)^2 →
        η*(B : ℝ)^(32/100 : ℝ) ≤ ((t.val-i.val : ℕ) : ℝ) →
        tiltedCandidatePairCount B L T H τ C i t A D ≤ 2*(B : ℝ)^(8/1000 : ℝ) := by
  obtain ⟨τ,hτ,hτcap,hτsampling,hsmall,E,hEnn,hElim,hbound⟩ :=
    exists_grid_multiplicity_bounds hFord hM hL hη hcap
  let Etot := fun B => 2*∑ k ∈ Icc 4 L, E k B
  have hEtot : Tendsto Etot atTop (𝓝 0) := by
    have hh := (tendsto_finsetSum (Icc 4 L) hElim).const_mul 2
    simpa only [sum_const_zero,mul_zero] using hh
  have hL3 : 3 ≤ L := by omega
  refine ⟨τ,hτ,hτcap,hτsampling,?_⟩
  filter_upwards [hbound,smallCandidateAlternatives_power_bound hL3 hτ hτsampling hsmall.le,
    hEtot.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),eventually_ge_atTop 5]
    with B hB hsmallB hE hB5
  intro T H M C i t A D hT hA hD hAr hDr hAsize hDsize hj hcut hjB hjlow
  have hp : (1 : ℝ) ≤ (B : ℝ)^(8/1000 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ B)) (by norm_num)
  calc
    _ ≤ (B : ℝ)^(8/1000 : ℝ)+
        ∑ k ∈ Icc 4 L,
          (regularTiltAverage B L τ C D (fun V =>
            tiltedAllLargeLowPairCount B L k (t.val-i.val) τ C (1/(L : ℝ)) A D V) +
          regularTiltAverage B L τ C A (fun U =>
            tiltedAllLargeHighPairCount B L k (t.val-i.val) τ C (1/(L : ℝ)) D A U)) :=
      tiltedCandidatePairCount_le_classes hB5 hL3 hT i t A D hA hD
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (fun U V hUr hVr => hsmallB T H M C i t A D U V hAr hDr hUr hVr)
    _ ≤ (B : ℝ)^(8/1000 : ℝ)+Etot B := by
      apply add_le_add le_rfl
      dsimp only [Etot]
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      have hlo : regularTiltAverage B L τ C D (fun V =>
          tiltedAllLargeLowPairCount B L k (t.val-i.val) τ C (1/(L : ℝ)) A D V) ≤ E k B := by
        apply regularTiltAverage_bound (hEnn k B)
        intro V hV hVr
        exact (hB k hk C A D V (t.val-i.val) hA hD
          ((mem_powerset.mp hV).trans sdiff_subset) hAr hDr hVr hAsize hj hcut hjB hjlow).1
      have hhi : regularTiltAverage B L τ C A (fun U =>
          tiltedAllLargeHighPairCount B L k (t.val-i.val) τ C (1/(L : ℝ)) D A U) ≤ E k B := by
        apply regularTiltAverage_bound (hEnn k B)
        intro U hU hUr
        exact (hB k hk C D A U (t.val-i.val) hD hA
          ((mem_powerset.mp hU).trans sdiff_subset) hDr hAr hUr hDsize hj hcut hjB hjlow).2
      linarith
    _ ≤ 2*(B : ℝ)^(8/1000 : ℝ) := by linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RegularPairChangeOfMeasure.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical


theorem coefficient_tilt_mass {B : ℕ} (hB : 1 < B) {A : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) :
    coefficientWeight B (∏ p ∈ A, p)*(remainderTiltNormalizer B A/(∏ p ∈ A, p : ℕ)) =
      (B : ℝ)*bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) A := by
  rw [coefficientWeight_primeProduct hA]
  have hR := auxiliaryRatio_pos hB
  have hs : (auxiliaryRatio B)^(1/2 : ℝ)*(auxiliaryRatio B)^(1/2 : ℝ) = auxiliaryRatio B := by
    rw [← Real.rpow_add hR]
    norm_num
  have hp : (1/2 : ℝ)^A.card/(∏ p ∈ A, p : ℕ) = ∏ p ∈ A, (1/2 : ℝ)/p := by
    rw [prod_div_distrib,prod_const,Nat.cast_prod]
  unfold residueBaseWeight remainderTiltNormalizer bernoulliSubsetMass primeNormalizer
  calc
    _ = (auxiliaryRatio B^(1/2 : ℝ)*auxiliaryRatio B^(1/2 : ℝ))*
        Real.log (auxiliaryCutoff B)*((1/2 : ℝ)^A.card/(∏ p ∈ A, p : ℕ))*
        ∏ p ∈ auxiliaryPrimes B \ A, (1-(1/2 : ℝ)/p) := by ring
    _ = _ := by rw [hs,auxiliaryRatio_mul_log hB,hp]; ring


theorem regular_pair_change_of_measure {B L : ℕ} {τ C : ℝ} {A D : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B)
    (F : Finset ℕ → Finset ℕ → ℝ) :
    (∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset,
      if A ⊆ S ∧ D ⊆ R then
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
        regularResidueWeight B L τ C (S \ A)*regularResidueWeight B L τ C (R \ D)*F S R
      else 0) =
      (remainderTiltNormalizer B A/(∏ p ∈ A, p : ℕ))*
      (remainderTiltNormalizer B D/(∏ p ∈ D, p : ℕ))*
      regularTiltAverage B L τ C A (fun U => regularTiltAverage B L τ C D
        (fun V => F (A ∪ U) (D ∪ V))) := by
  let G := fun S R => if RegularPrimeSet B L τ C (S \ A) ∧ RegularPrimeSet B L τ C (R \ D)
    then F S R else 0
  have hpoint (S R : Finset ℕ) :
      regularResidueWeight B L τ C (S \ A)*regularResidueWeight B L τ C (R \ D)*F S R =
        residueBaseWeight B (S \ A)*residueBaseWeight B (R \ D)*G S R := by
    dsimp only [G]
    unfold regularResidueWeight
    split_ifs <;> simp_all
  have hpoint2 (S R : Finset ℕ) :
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
        regularResidueWeight B L τ C (S \ A)*regularResidueWeight B L τ C (R \ D)*F S R =
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
        residueBaseWeight B (S \ A)*residueBaseWeight B (R \ D)*G S R := by
    have hh := congrArg (fun x =>
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*x) (hpoint S R)
    convert hh using 1 <;> ring
  simp_rw [hpoint2]
  rw [weighted_endpoint_pair_change_of_measure hA hD G]
  congr 1
  unfold regularTiltAverage
  apply sum_congr rfl
  intro U hU
  have hu : (A ∪ U) \ A = U := by
    ext p
    have hh : p ∈ U → p ∉ A := fun hp => (mem_sdiff.mp (mem_powerset.mp hU hp)).2
    simp only [mem_sdiff,mem_union]
    tauto
  have hpoint' (V : Finset ℕ) (hV : V ∈ (auxiliaryPrimes B \ D).powerset) :
      G (A ∪ U) (D ∪ V) = if RegularPrimeSet B L τ C U then
        if RegularPrimeSet B L τ C V then F (A ∪ U) (D ∪ V) else 0 else 0 := by
    have hv : (D ∪ V) \ D = V := by
      ext p
      have hh : p ∈ V → p ∉ D := fun hp => (mem_sdiff.mp (mem_powerset.mp hV hp)).2
      simp only [mem_sdiff,mem_union]
      tauto
    simp only [G,hu,hv]
    split_ifs <;> simp_all
  by_cases hr : RegularPrimeSet B L τ C U
  · simp only [hr,ite_true]
    rw [mul_sum]
    apply sum_congr rfl
    intro V hV
    rw [hpoint' V hV,ite_eq_left hr]
    ring
  · rw [ite_eq_right hr,mul_zero]
    apply sum_eq_zero
    intro V hV
    rw [hpoint' V hV,ite_eq_right hr,mul_zero]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteWeightAverages.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem finitePrimeWeight_sum_expansion {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (t : ℕ → ℝ) (f : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, f n*(finitePrimeWeight P t n : ℂ)) =
      ∑ S ∈ P.powerset, ((∏ p ∈ S, (t p-1) : ℝ) : ℂ)*
        ∑ k ∈ Ioc 0 (N/(∏ p ∈ S,p)), f ((∏ p ∈ S,p)*k) := by
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ S ∈ P.powerset,
        ((∏ p ∈ S, (t p-1) : ℝ) : ℂ)*(if (∏ p ∈ S,p) ∣ n then f n else 0) := by
      apply sum_congr rfl
      intro n hn
      rw [finitePrimeWeight_expansion hP t (by have hh := (mem_Ioc.mp hn).1; omega)]
      simp only [Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
      apply sum_congr rfl
      intro S _
      by_cases hd : (∏ p ∈ S,p) ∣ n <;> simp [hd,mul_comm]
    _ = ∑ S ∈ P.powerset, ((∏ p ∈ S, (t p-1) : ℝ) : ℂ)*
        ∑ n ∈ Ioc 0 N, if (∏ p ∈ S,p) ∣ n then f n else 0 := by
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      apply sum_congr rfl
      intro S hS
      rw [sum_divisible_Ioc f N _ (prod_pos (fun p hp => (hP p (mem_powerset.mp hS hp)).pos))]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinWeightedMarginal.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def weightedCenteredBinPrefix (J : ℕ) (ζ : Fin (J-1) → ℂ) (μ : ℂ)
    (P : Finset ℕ) (t : ℕ → ℝ) (A x : ℝ) : ℂ :=
  (∑ n ∈ Ioc 0 ⌊A*x⌋₊,
    (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ n-μ)*
      (finitePrimeWeight P t n : ℂ))/(A*x : ℂ)

theorem centeredBin_divisor_prefix_tendsto {J : ℕ} (hJ : 0 < J)
    (ζ : Fin (J-1) → ℂ) (μ : ℂ)
    (hmean : ∀ A : ℝ, 0 < A → Tendsto (centeredBinPrefix J ζ μ A) atTop (𝓝 0))
    {A : ℝ} (hA : 0 < A) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun x : ℝ =>
      (∑ n ∈ Ioc 0 ⌊A*x⌋₊, if d ∣ n then
        binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ n-μ else 0)/(A*x : ℂ))
      atTop (𝓝 0) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have ht := (hmean (A/d) (div_pos hA hdr)).const_mul (1/(d : ℂ))
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [binLabel_eventually_mul_invariant J hJ
    (fun i : Fin (J-1) => i.val+1) (fun _ => by omega) ζ hd.ne',
    eventually_gt_atTop (0 : ℝ)] with x hinv hx
  rw [sum_divisible_Ioc _ _ d hd]
  simp_rw [hinv]
  have hf : ⌊A*x⌋₊/d = ⌊(A/(d : ℝ))*x⌋₊ := by
    rw [← Nat.floor_div_natCast]
    congr 1
    ring
  rw [hf]
  dsimp only [centeredBinPrefix]
  simp only [Complex.ofReal_div,Complex.ofReal_natCast]
  have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

theorem weightedCenteredBinPrefix_tendsto {J : ℕ} (hJ : 0 < J)
    (ζ : Fin (J-1) → ℂ) (μ : ℂ)
    (hmean : ∀ A : ℝ, 0 < A → Tendsto (centeredBinPrefix J ζ μ A) atTop (𝓝 0))
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (t : ℕ → ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (weightedCenteredBinPrefix J ζ μ P t A) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum P.powerset (fun S hS =>
    (centeredBin_divisor_prefix_tendsto hJ ζ μ hmean hA
      (prod_pos (fun p hp => (hP p (mem_powerset.mp hS hp)).pos))).const_mul
        (((∏ p ∈ S, (t p-1) : ℝ) : ℂ)))
  simp only [mul_zero,sum_const_zero] at ht
  apply ht.congr'
  filter_upwards [] with x
  dsimp only [weightedCenteredBinPrefix]
  rw [finitePrimeWeight_sum_expansion hP]
  rw [sum_div]
  apply sum_congr rfl
  intro S hS
  rw [sum_divisible_Ioc _ _ _ (prod_pos (fun p hp => (hP p (mem_powerset.mp hS hp)).pos))]
  ring

theorem weightedBinAverage_eq_prefix {J : ℕ} (ζ : Fin (J-1) → ℂ) (μ : ℂ)
    (P : Finset ℕ) (t : ℕ → ℝ) {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    weightedBinAverage (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ μ
      (finitePrimeWeight P t) (A*x) (A*x) =
      2*weightedCenteredBinPrefix J ζ μ P t (2*A) x-
        weightedCenteredBinPrefix J ζ μ P t A x := by
  let f := fun n => (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ n-μ)*
    (finitePrimeWeight P t n : ℂ)
  have hAx : 0 < A*x := mul_pos hA hx
  have hfl : ⌊A*x⌋₊ ≤ ⌊(2*A)*x⌋₊ := Nat.floor_mono (by nlinarith)
  have hs := sum_Ioc_consecutive f (Nat.zero_le ⌊A*x⌋₊) hfl
  have hs' : (∑ n ∈ Ioc ⌊A*x⌋₊ ⌊(2*A)*x⌋₊, f n) =
      (∑ n ∈ Ioc 0 ⌊(2*A)*x⌋₊, f n)-(∑ n ∈ Ioc 0 ⌊A*x⌋₊, f n) := by
    linear_combination hs
  unfold weightedBinAverage
  simp only [Complex.ofReal_mul]
  change (∑ n ∈ Ioc ⌊A*x⌋₊ ⌊A*x+A*x⌋₊, f n)/(A*x : ℂ) = _
  rw [show A*x+A*x = (2*A)*x by ring,hs']
  unfold weightedCenteredBinPrefix
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  field_simp
  ring

theorem weightedBinAverage_long_tendsto {J : ℕ} (hJ : 0 < J)
    (ζ : Fin (J-1) → ℂ) (μ : ℂ)
    (hmean : ∀ A : ℝ, 0 < A → Tendsto (centeredBinPrefix J ζ μ A) atTop (𝓝 0))
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (t : ℕ → ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x : ℝ =>
      weightedBinAverage (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ μ
        (finitePrimeWeight P t) (A*x) (A*x)) atTop (𝓝 0) := by
  have ht := ((weightedCenteredBinPrefix_tendsto hJ ζ μ hmean hP t
    (show 0 < 2*A by positivity)).const_mul 2).sub
      (weightedCenteredBinPrefix_tendsto hJ ζ μ hmean hP t hA)
  simp only [mul_zero,sub_self] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (weightedBinAverage_eq_prefix ζ μ P t hA hx).symm

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/TwistedBinInterpolants.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def twistedWeightedBinInterpolant {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (w : ArithmeticFunction ℝ) {m : ℕ} (a : ι → Fin m)
    {q : ℕ} (χ : DirichletCharacter ℂ q) : ArithmeticFunction ℂ :=
  ⟨fun n => (weightedBinInterpolant E w a n : ℂ)*characterArithmetic χ n,by simp⟩

theorem twistedWeightedBinInterpolant_multiplicative {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (w : ArithmeticFunction ℝ) (hw : w.IsMultiplicative)
    {m : ℕ} (a : ι → Fin m) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (twistedWeightedBinInterpolant E w a χ).IsMultiplicative := by
  have hf := weightedBinInterpolant_isMultiplicative E w hw a
  have hg := characterArithmetic_multiplicative χ
  refine ⟨?_,?_⟩
  · simp only [twistedWeightedBinInterpolant,ArithmeticFunction.coe_mk,hf.1,hg.1,
      Complex.ofReal_one,mul_one]
  · intro n k hnk
    simp only [twistedWeightedBinInterpolant,ArithmeticFunction.coe_mk,
      hf.2 hnk,hg.2 hnk,Complex.ofReal_mul]
    ring

theorem twistedWeightedBinInterpolant_norm_le {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (w : ArithmeticFunction ℝ) (hw : ∀ n, |w n| ≤ 1)
    {m : ℕ} (a : ι → Fin m) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖twistedWeightedBinInterpolant E w a χ n‖ ≤ 1 := by
  change ‖(weightedBinInterpolant E w a n : ℂ)*characterArithmetic χ n‖ ≤ 1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (abs_weightedBinInterpolant_le_one E w hw a n)
    (characterArithmetic_norm_le_one χ n) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)

theorem small_prime_binLabel_eq_one {ι R : Type*} [Fintype ι] [CommMonoidWithZero R]
    {J : ℕ} (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (z : ι → R) {x : ℝ} (hx : 1 ≤ x) {p : ℕ} (hp : p.Prime)
    (hpx : (p : ℝ) ≤ x^(1/(J : ℝ))) :
    binLabel (fun i => primeBin x J (k i)) z p = 1 := by
  apply binLabel_eq_one_of_no_factor _ z hp.ne_zero
  intro i r hr hrdvd
  have hrprime : r.Prime := (mem_filter.mp hr).2
  have hrp : r = p := ((Nat.dvd_prime hp).mp hrdvd).resolve_left hrprime.ne_one
  have hrlower : x^((k i : ℝ)/J) < (r : ℝ) :=
    Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hr).1).1
  have hmono : x^(1/(J : ℝ)) ≤ x^((k i : ℝ)/J) :=
    Real.rpow_le_rpow_of_exponent_le hx
      (div_le_div_of_nonneg_right (by exact_mod_cast hk i)
        (by exact_mod_cast hJ.le : (0 : ℝ) ≤ J))
  subst r
  linarith

theorem finitePrimeWeight_prime_eq_one {P : Finset ℕ} (hP : ∀ r ∈ P, r.Prime)
    (t : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (hpP : p ∉ P) : finitePrimeWeight P t p = 1 := by
  simp only [finitePrimeWeight,ArithmeticFunction.coe_mk,hp.ne_zero,ite_false]
  apply prod_eq_one
  intro r hr
  apply ite_eq_right
  intro hd
  have hrp : r = p := ((Nat.dvd_prime hp).mp hd).resolve_left (hP r hr).ne_one
  exact hpP (hrp ▸ hr)

theorem twistedWeightedBinInterpolant_small_prime {ι : Type*} [Fintype ι]
    {J : ℕ} (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    {P : Finset ℕ} (hP : ∀ r ∈ P, r.Prime) (t : ℕ → ℝ)
    {m : ℕ} (a : ι → Fin m) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 1 ≤ x) {p : ℕ} (hp : p.Prime) (hpP : p ∉ P)
    (hpx : (p : ℝ) ≤ x^(1/(J : ℝ))) :
    twistedWeightedBinInterpolant (fun i => primeBin x J (k i)) (finitePrimeWeight P t) a χ p =
      χ (p : ZMod q) := by
  simp only [twistedWeightedBinInterpolant,ArithmeticFunction.coe_mk,weightedBinInterpolant,
    ArithmeticFunction.pmul_apply,small_prime_binLabel_eq_one hJ k hk _ hx hp hpx,
    finitePrimeWeight_prime_eq_one hP t hp hpP,one_mul,Complex.ofReal_one,
    characterArithmetic_prime χ hp]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/TwistedBinDistance.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem fixed_scale_small_power {J : ℕ} (hJ : 0 < J) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, (A*x)^(1/(2*(J : ℝ))) ≤ x^(1/(J : ℝ)) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop A] with x hx hAx
  have hx0 : 0 ≤ x := by linarith
  calc
    _ ≤ (x^2)^(1/(2*(J : ℝ))) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
    _ = x^(1/(J : ℝ)) := by
      rw [← Real.rpow_two,← Real.rpow_mul hx0]
      congr 1
      field_simp

theorem twistedWeightedBinInterpolant_distance
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    {ι : Type*} [Fintype ι] {J : ℕ} (hJ : 0 < J)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (t : ℕ → ℝ)
    (ht : ∀ p ∈ P, 0 ≤ t p ∧ t p ≤ 1)
    {m : ℕ} (a : ι → Fin m) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {A : ℝ} (hA : 0 < A) (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop) :
    Tendsto (fun n => minimumDistance
      (twistedWeightedBinInterpolant (fun i => primeBin (scale n) J (k i))
        (finitePrimeWeight P t) a χ) (A*scale n)) atTop atTop := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hc1 : 1/(2*(J : ℝ)) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    apply (div_le_one (by positivity : (0 : ℝ) < 2*(J : ℝ))).mpr
    linarith
  have hnorm (n v : ℕ) :
      ‖twistedWeightedBinInterpolant (fun i => primeBin (scale n) J (k i))
        (finitePrimeWeight P t) a χ v‖ ≤ 1 := by
    apply twistedWeightedBinInterpolant_norm_le _ _ _ a χ v
    intro v
    rw [abs_of_nonneg (finitePrimeWeight_bounds ht v).1]
    exact (finitePrimeWeight_bounds ht v).2
  apply minimumDistance_tendsto_of_prime_agreement hKMT hM χ hχ
    (by positivity : 0 < 1/(2*(J : ℝ))) hc1 P _ hnorm _ (hscale.const_mul_atTop hA)
  filter_upwards [hscale.eventually (fixed_scale_small_power hJ hA),
    hscale.eventually_ge_atTop 1] with n hpow h1
  intro p hp hpP hpX
  exact twistedWeightedBinInterpolant_small_prime hJ k hk hP t a χ h1 hp hpP (hpX.trans hpow)

theorem twistedWeightedBinInterpolant_short_averages
    (hMRT : ComplexShortIntervalInput) (hKMT : CharacterDistanceDivergence)
    (hM : PrimeReciprocalMertensInput)
    {ι : Type*} [Fintype ι] {J : ℕ} (hJ : 0 < J)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (P : ℕ → Finset ℕ) (hP : ∀ B p, p ∈ P B → p.Prime) (t : ℕ → ℕ → ℝ)
    (ht : ∀ B p, p ∈ P B → 0 ≤ t B p ∧ t B p ≤ 1)
    {m : ℕ} (a : ι → Fin m) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (A scale H : ℕ → ℝ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖complexShortAverage
          (twistedWeightedBinInterpolant (fun i => primeBin (scale n) J (k i))
            (finitePrimeWeight (P B) (t B)) a χ) (H B) z‖^2) < ε := by
  apply complexShortAverage_eventually_eventually hMRT
  · intro B n
    exact twistedWeightedBinInterpolant_multiplicative _ _
      (finitePrimeWeight_multiplicative (hP B) (t B)) a χ
  · intro B n v
    apply twistedWeightedBinInterpolant_norm_le _ _ _ a χ v
    intro v
    rw [abs_of_nonneg (finitePrimeWeight_bounds (ht B) v).1]
    exact (finitePrimeWeight_bounds (ht B) v).2
  · exact hH
  · intro B
    exact hscale.const_mul_atTop (hA B)
  · intro B
    exact twistedWeightedBinInterpolant_distance hKMT hM hJ k hk (hP B) (t B)
      (ht B) a χ hχ (hA B) scale hscale

end JointDickman

end OAI

end
