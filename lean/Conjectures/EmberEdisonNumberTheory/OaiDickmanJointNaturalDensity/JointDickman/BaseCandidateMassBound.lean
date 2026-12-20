import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingLagSmoothing
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingKernelBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LagEnvelopeTests
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleBigO
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceMovingCutoff
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CutNormParameter
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstPairMassBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidateExpectedDegree

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteWeightedSquare.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem finite_weighted_square_bound {ι : Type*} (S : Finset ι) (a b : ι → ℂ)
    {C : ℝ} (ha : ∀ i ∈ S, ‖a i‖ ≤ C) :
    ‖∑ i ∈ S, a i*b i‖^2 ≤ (S.card : ℝ)*C^2*∑ i ∈ S, ‖b i‖^2 := by
  have hs := norm_sum_le S (fun i => a i*b i)
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖a i*b i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  apply ((pow_le_pow_left₀ (norm_nonneg _) hs 2).trans hc).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i hi) 2) (sq_nonneg _)

theorem finite_weighted_square_mean {ι κ : Type*} (I : Finset ι) (S : Finset κ)
    (a b : ι → κ → ℂ) {C X ε : ℝ} (hX : 0 < X)
    (ha : ∀ u ∈ I, ∀ j ∈ S, ‖a u j‖ ≤ C)
    (hb : ∀ j ∈ S, (1/X)*(∑ u ∈ I, ‖b u j‖^2) ≤ ε) :
    (1/X)*(∑ u ∈ I, ‖∑ j ∈ S, a u j*b u j‖^2) ≤ (S.card : ℝ)^2*C^2*ε := by
  calc
    _ ≤ (1/X)*(∑ u ∈ I, (S.card : ℝ)*C^2*∑ j ∈ S, ‖b u j‖^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun u hu =>
        finite_weighted_square_bound S (a u) (b u) (ha u hu))) (by positivity)
    _ = (S.card : ℝ)*C^2*∑ j ∈ S, (1/X)*(∑ u ∈ I, ‖b u j‖^2) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro u _
      ring
    _ ≤ (S.card : ℝ)*C^2*∑ _j ∈ S, ε :=
      mul_le_mul_of_nonneg_left (sum_le_sum hb) (by positivity)
    _ = _ := by simp; ring

theorem norm_square_le_twice_difference (a b : ℂ) :
    ‖a‖^2 ≤ 2*‖a-b‖^2+2*‖b‖^2 := by
  have ht : ‖a‖ ≤ ‖a-b‖+‖b‖ := by
    simpa only [sub_add_cancel] using norm_add_le (a-b) b
  nlinarith [norm_nonneg a,norm_nonneg (a-b),norm_nonneg b,sq_nonneg (‖a-b‖-‖b‖)]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinAwaySpectral.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology

theorem bin_away_spectral {J : ℕ} (hJ : 0 < J)
    : ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop,
    ∀ (E : Finset ℕ), (∀ p ∈ E, p.Prime) → ∀ A : ℝ, 0 < A →
    ∃ T₀ : ℝ, 0 < T₀ ∧
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, (N:ℝ)/A ≤ x →
      ∀ ζ : Fin (J-1) → ℂ, (∀ i, ‖ζ i‖ ≤ 1) →
      ∀ w : ℕ → ℝ, (∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1) →
      ∀ S : Set ℝ, MeasurableSet S → ∀ T : ℝ, 0 < T → T ≤ N →
      S ⊆ Set.Ioc (-T) T → (∀ t ∈ S, T₀ ≤ |t|) →
      (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
        (finiteWeightedCoefficient
          (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ) E w) t‖^2) ≤
        4/H+canonicalAffineBase C H+canonicalAffineSlope C H*T/N := by
  obtain ⟨C,hC,hcanonical⟩ := canonical_affine_energy
  refine ⟨C,hC,?_⟩
  filter_upwards [hcanonical,eventually_mellin_application_scales,
    eventually_gt_atTop (0:ℝ)] with H hcan hscale hH
  obtain ⟨hP,hPQ,hlogP,hQ,hbudget,hR⟩ := hscale
  intro E hE A hA
  obtain ⟨T₀,hT₀,hex⟩ := bin_exceptional_energy (mellinFirstPrime H) (mellinLastPrime H)
    hP hPQ (by linarith) hQ hR hJ E hE hA (by positivity : 0<(1:ℝ)/H)
  refine ⟨T₀,hT₀,?_⟩
  filter_upwards [hcan hQ,hex] with N hcan hex
  dsimp only at hcan hex
  intro x hx ζ hζ w hw S hSm T hT hTN hS hST
  let F := finiteWeightedCoefficient
    (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ) E w
  let B := canonicalMellinBands (mellinFirstPrime H) (mellinLastPrime H) (1/12)
  let L := mellinBandCount (mellinLastPrime H) (Real.sqrt (Real.log (N:ℝ))) hQ
  let R := S ∩ mrtNoSmallBand B.bins (B.polynomial F) B.threshold L
  have hRm : MeasurableSet R := hSm.inter
    (mrt_no_small_band_measurable _ _ _ (B.polynomial_continuous F) L)
  have hRN : R ⊆ Set.Ioc (-(N:ℝ)) N := by
    intro t ht
    have hh := hS ht.1
    exact ⟨by linarith [hh.1],hh.2.trans hTN⟩
  have he := hex x hx ζ hζ w hw R hRm hRN Set.inter_subset_right
    (fun t ht => hST t ht.1)
  have hm := finiteWeightedCoefficient_multiplicative
    (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ)
    (binLabel_isMultiplicative _ _) hE w
  have hn : ∀ n, ‖F n‖ ≤ 1 := finiteWeightedCoefficient_norm _
    (norm_binLabel_le_one_of_norm_le _ ζ hζ) hw
  have hc := hcan F (fun _ _ _ _ hcop => hm.2 hcop) hn S T hSm hT hS
  dsimp only [R,B,L] at he
  linear_combination hc + 4*he

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CenteredBinSpectral.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Classical Topology

lemma centeredWeightedBinCoefficient_sub {J : ℕ} (ζ : Fin (J-1) → ℂ)
    (μ : ℂ) (E : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) :
    (centeredWeightedBinCoefficient J ζ μ E w x : ℕ → ℂ) = fun n =>
      finiteWeightedCoefficient (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ) E w n-
      μ*finiteWeightedCoefficient
        (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) (fun _ => (1:ℂ))) E w n := by
  funext n
  by_cases hn : n=0
  · subst n
    simp
  · simp only [centeredWeightedBinCoefficient,finiteWeightedCoefficient,ArithmeticFunction.coe_mk,
      binLabel_apply hn,one_pow,prod_const_one]
    ring

theorem centered_bin_spectral {J : ℕ} (hJ : 0<J)
    (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖≤1) (μ : ℂ) (hμ : ‖μ‖≤1)
    (hmean : ∀ D : ℝ, 0<D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ H : ℝ in atTop,
    ∀ (E : Finset ℕ), (∀ p∈E, p.Prime) → ∀ w : ℕ → ℝ,
    (∀ p∈E, 0≤w p ∧ w p≤1) → ∀ A : ℝ, 0<A →
    ∀ᶠ x : ℝ in atTop, ∀ N : ℕ, (A/2)*x≤N → (N:ℝ)≤(2*A)*x →
    ∀ T : ℝ, 1≤T →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N))
        (centeredWeightedBinCoefficient J ζ μ E w x) t‖^2) ≤
        17/H+4*canonicalAffineBase C H+(4*canonicalAffineSlope C H+128*Real.exp 1)*T/N := by
  obtain ⟨C,hC,haw⟩ := bin_away_spectral hJ
  refine ⟨C,hC,?_⟩
  filter_upwards [haw,canonical_affine_nonneg hC.le,eventually_gt_atTop (0:ℝ)] with H haw hpos hH
  intro E hE w hw A hA
  obtain ⟨U,hU,haw⟩ := haw E hE (2*A) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (haw.and (eventually_gt_atTop (0:ℕ)))
  have hlo := centered_weighted_bin_dyadic_low hJ ζ hζ μ hμ hmean E hE w hw
    (show 0<A/2 by positivity) (show 0<2*A by positivity) hU (show 0<(1:ℝ)/H by positivity)
  filter_upwards [hlo,eventually_ge_atTop ((M:ℝ)/(A/2)),eventually_gt_atTop (0:ℝ)]
    with x hlo hx hx0
  intro N hNx hxN
  have hMN : M≤N := by
    have hh := (div_le_iff₀ (show 0<A/2 by positivity)).mp hx
    have hh' : (M:ℝ)≤N := hh.trans (by nlinarith only [hNx])
    exact_mod_cast hh'
  obtain ⟨haw,hN⟩ := hM N hMN
  have hbound : (N:ℝ)/(2*A)≤x := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hxN])
  let f := centeredWeightedBinCoefficient J ζ μ E w x
  have hfn : ∀ n, ‖f n‖≤2 := centeredWeightedBinCoefficient_norm ζ hζ hμ w hw x
  suffices hall : ∀ T : ℝ, 1≤T →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤
        17/H+4*canonicalAffineBase C H+
        (4*canonicalAffineSlope C H+32*Real.exp 1*(2:ℝ)^2)*T/N by
    intro T hT
    have hh := hall T hT
    dsimp only [f] at hh
    convert hh using 1; ring
  apply (angularMellin_extend_affine f (by norm_num : (0:ℝ)≤2) hfn
    (add_nonneg (by positivity) (mul_nonneg (by norm_num) hpos.1))
    (mul_nonneg (by norm_num) hpos.2) hN ?_)
  intro T hT hTN
  let S := Set.Ioc (-T) T \ Set.Ioc (-U) U
  have hSm : MeasurableSet S := measurableSet_Ioc.diff measurableSet_Ioc
  have hST : ∀ t∈S, U≤|t| := by
    intro t ht
    by_contra hh
    have ha := abs_lt.mp (lt_of_not_ge hh)
    exact ht.2 ⟨ha.1,ha.2.le⟩
  have he (z : Fin (J-1) → ℂ) (hz : ∀ i, ‖z i‖≤1) :=
    haw x hbound z hz w hw S hSm T (by linarith) hTN Set.sdiff_subset hST
  have hc := angularMellin_centered_energy (Ioc N (2*N))
    (finiteWeightedCoefficient (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ) E w)
    (finiteWeightedCoefficient (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) (fun _ => (1:ℂ))) E w)
    hμ (show 0≤T by linarith) (Set.sdiff_subset : S ⊆ Set.Ioc (-T) T)
  rw [←centeredWeightedBinCoefficient_sub ζ μ E w x] at hc
  have hs := angularMellin_frequency_split (Ioc N (2*N)) f (show 0≤T by linarith) hU.le
  have hl := hlo N hNx hxN
  have h1 := he ζ hζ
  have h2 := he (fun _ => 1) (by intro i; simp)
  change (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤ _
  dsimp only [f,S] at hs ⊢
  linear_combination hs + hc + hl + 2*h1 + 2*h2

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CoarseCenteredWeight.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem norm_centered_coarse_weight_le {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1) {m : ℕ} (hm : 0 < m)
    (B : ℕ) (b : Fin m) (n : ℕ) :
    ‖(binLabel E ζ n-μ)*(primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b) n : ℂ)‖ ≤
      2/channelMesh m := by
  by_cases hn : n = 0
  · subst n
    simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,mul_zero,norm_zero]
    exact div_nonneg (by norm_num) (channelMesh_pos hm).le
  · rw [norm_mul,primeSiteWeight_apply _ _ hn,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (primeCoarseFeature_bounds hm b _).1]
    exact (mul_le_mul (norm_centered_binLabel_le_two E ζ hζ μ hμ n)
      (primeCoarseFeature_bounds hm b _).2 (primeCoarseFeature_bounds hm b _).1
      (by norm_num)).trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/TwistedBinSpectral.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology

theorem twisted_bin_spectral
    {ι : Type*} [Fintype ι] {J : ℕ} (hJ : 0 < J) (j : ι → ℕ) (hj : ∀ i, 1 ≤ j i)
    : ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop,
      ∀ (E : Finset ℕ), (∀ p ∈ E, p.Prime) →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ A : ℝ, 0 < A → ∀ᶠ N : ℕ in atTop,
      ∀ x : ℝ, (N:ℝ)/A ≤ x → ∀ (m : ℕ) (a : ι → Fin m) (w : ℕ → ℝ),
      (∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1) → ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N))
        (twistedWeightedBinInterpolant (fun i => primeBin x J (j i))
          (finitePrimeWeight E w) a χ) t‖^2) ≤
        4/H+canonicalAffineBase C H+(canonicalAffineSlope C H+32*Real.exp 1)*T/N := by
  obtain ⟨C,hC,hcanonical⟩ := canonical_affine_energy
  refine ⟨C,hC,?_⟩
  filter_upwards [hcanonical,canonical_affine_nonneg hC.le,
    eventually_mellin_application_scales,eventually_gt_atTop (0:ℝ)] with H hcan hpos hscale hH
  obtain ⟨hP,hPQ,hlogP,hQ,hbudget,hR⟩ := hscale
  intro E hE q _ χ hχ A hA
  have hex := twisted_exceptional_energy (mellinFirstPrime H) (mellinLastPrime H)
    hP hPQ (by linarith) hQ hR hJ j hj E hE χ hχ hA (by positivity : 0<(1:ℝ)/H)
  filter_upwards [hcan hQ,hex,eventually_gt_atTop (0:ℕ)] with N hcan hex hN
  dsimp only at hcan hex
  intro x hx m a w hw
  let F := twistedWeightedBinInterpolant (fun i => primeBin x J (j i))
    (finitePrimeWeight E w) a χ
  let B := canonicalMellinBands (mellinFirstPrime H) (mellinLastPrime H) (1/12)
  let L := mellinBandCount (mellinLastPrime H) (Real.sqrt (Real.log (N:ℝ))) hQ
  have hmult := twistedWeightedBinInterpolant_multiplicative (fun i => primeBin x J (j i)) (finitePrimeWeight E w)
    (finitePrimeWeight_multiplicative hE w) a χ
  have hnorm : ∀ n, ‖F n‖ ≤ 1 := by
    apply twistedWeightedBinInterpolant_norm_le
    intro n
    rw [abs_of_nonneg (finitePrimeWeight_bounds hw n).1]
    exact (finitePrimeWeight_bounds hw n).2
  have hall := angularMellin_extend_affine F (by norm_num : (0:ℝ)≤1) hnorm
    (show 0 ≤ 4/H+canonicalAffineBase C H from add_nonneg (by positivity) hpos.1)
    hpos.2 hN ?_
  · simpa only [one_pow,mul_one] using hall
  intro T hT hTN
  have hT0 : 0<T := by linarith
  let S := Set.Ioc (-T) T ∩ mrtNoSmallBand B.bins (B.polynomial F) B.threshold L
  have hSm : MeasurableSet S := measurableSet_Ioc.inter
    (mrt_no_small_band_measurable _ _ _ (B.polynomial_continuous F) L)
  have hSN : S ⊆ Set.Ioc (-(N:ℝ)) N := by
    intro t ht
    exact ⟨by linarith [ht.1.1],ht.1.2.trans hTN⟩
  have he := hex x hx m a w hw S hSm hSN Set.inter_subset_right
  have hc := hcan F (fun _ _ _ _ hcop => hmult.2 hcop) hnorm
    (Set.Ioc (-T) T) T measurableSet_Ioc hT0 (Set.Subset.refl _)
  rw [←intervalIntegral.integral_of_le (by linarith : -T≤T)] at hc
  change (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤ 1/H at he
  change (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤ _
  dsimp only [S,B,L] at he
  linear_combination hc + 4*he

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateCutoffNorm.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem candidateMatrix_abs_le {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (row col : ι → κ) (v : ι → ℝ) (i k : κ) :
    |candidateMatrix row col v i k| ≤ candidateMatrix row col (fun e => |v e|) i k := by
  unfold candidateMatrix
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e _
  split_ifs <;> simp_all
  exact abs_add_le _ _

theorem candidateMatrix_cutNorm_sub {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col : ι → κ) (v w : ι → ℝ) :
    kernelCutNorm (fun i k => candidateMatrix row col v i k-candidateMatrix row col w i k) ≤
      (2*∑ e, |v e-w e|)/(Fintype.card κ : ℝ) := by
  apply (kernelCutNorm_le_absolute_mass _).trans
  unfold kernelAbsoluteMass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp_rw [← candidateMatrix_sub]
  calc
    _ ≤ ∑ i, ∑ k, candidateMatrix row col (fun e => |v e-w e|) i k :=
      sum_le_sum (fun i _ => sum_le_sum (fun k _ => candidateMatrix_abs_le row col _ i k))
    _ = _ := candidateMatrix_total row col _

theorem latentCandidateKernel_cutNorm_sub (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ ψ : BlockCandidateIndex M → ℝ) :
    kernelCutNorm (fun i k => latentCandidateKernel B L T H M τ C S χ i k-
      latentCandidateKernel B L T H M τ C S ψ i k) ≤
        (2*∑ e : blockCandidates B L T H M τ C S,
          |candidateMeanWeight B L τ C S χ e.val-candidateMeanWeight B L τ C S ψ e.val|)/(M : ℝ) := by
  unfold latentCandidateKernel
  simpa only [Fintype.card_fin] using candidateMatrix_cutNorm_sub
    (fun e : blockCandidates B L T H M τ C S => e.val.1.1) (fun e => e.val.1.2)
    (fun e => candidateMeanWeight B L τ C S χ e.val) (fun e => candidateMeanWeight B L τ C S ψ e.val)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteRampWeights.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

 theorem candidateMeanWeight_cutoff_factor {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ) (e : BlockCandidateIndex M) :
    candidateMeanWeight B L τ C S χ e =
      candidateMeanWeight B L τ C S (fun _ => 1) e*χ e := by
  rw [candidateMeanWeight_eq,candidateMeanWeight_eq]
  ring

theorem candidateMeanWeight_cutoff_error {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ ψ : BlockCandidateIndex M → ℝ) (e : BlockCandidateIndex M) :
    |candidateMeanWeight B L τ C S χ e-candidateMeanWeight B L τ C S ψ e| =
      candidateMeanWeight B L τ C S (fun _ => 1) e*|χ e-ψ e| := by
  rw [candidateMeanWeight_cutoff_factor B L τ C S χ e,
    candidateMeanWeight_cutoff_factor B L τ C S ψ e,← mul_sub,abs_mul,
    abs_of_nonneg (candidateMeanWeight_nonneg B L τ C S (fun _ => 1) (fun _ => zero_le_one) e)]

open Classical in
theorem finite_endpoint_weight_error {B L T H M N u : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) (e : BlockCandidateIndex M)
    (he : e ∈ blockCandidates B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1)))) :
    |candidateMeanWeight B L τ C (fun i => coefficientPrimeSet B (u+(i.val+1)))
        (finiteCandidateCutoff B T N u) e-
      candidateMeanWeight B L τ C (fun i => coefficientPrimeSet B (u+(i.val+1)))
        (endpointRampedCutoff B T N u δ) e| =
    baseCandidateContribution B L T H M τ C e u*
      |(if ((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)) <
          (candidateLow e : ℝ)/(T*candidateQuotient e) then 1 else 0)-
        countingRamp δ (((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)))
          ((candidateLow e : ℝ)/(T*candidateQuotient e))| := by
  have hc := (mem_blockCandidates.mp he).2.2.2.2.1
  rw [candidateMeanWeight_cutoff_error,baseCandidateContribution,ite_eq_left he,
    candidateMeanWeight_cutoff_factor B L τ C _ (smoothCandidateCutoff B T) e,
    finiteCandidateCutoff_threshold hT e hc]
  unfold endpointRampedCutoff rampedCandidateCutoff
  let s := (((u+(e.1.1.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1)))
  let x := (candidateLow e : ℝ)/(T*candidateQuotient e)
  have hs : s = ((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)) := by dsimp [s]; push_cast; rfl
  have hd : (if s < x then smoothCandidateCutoff B T e else 0)-
      smoothCandidateCutoff B T e*countingRamp δ s x =
      smoothCandidateCutoff B T e*((if s < x then 1 else 0)-countingRamp δ s x) := by
    split_ifs <;> ring
  change _*|(if s < x then smoothCandidateCutoff B T e else 0)-
    smoothCandidateCutoff B T e*countingRamp δ s x| = _
  rw [hd,abs_mul,abs_of_nonneg (smoothCandidateCutoff_nonneg B T e),hs]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteRampMean.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
noncomputable def endpointRampErrorMass (B L T H M N u : ℕ) (τ C δ : ℝ) : ℝ :=
  ∑ e ∈ primeCandidatePool B M, baseCandidateContribution B L T H M τ C e u*
    |(if ((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)) <
        (candidateLow e : ℝ)/(T*candidateQuotient e) then 1 else 0)-
      countingRamp δ (((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)))
        ((candidateLow e : ℝ)/(T*candidateQuotient e))|

noncomputable def baseCandidateMassMean (B L T H M : ℕ) (τ C : ℝ) : ℝ :=
  ∑ e ∈ primeCandidatePool B M,
    (∑ r, residueBaseContribution B L T H M τ C e r)/(auxiliarySquarePeriod B : ℝ)

open Classical in
theorem endpointRampErrorMass_mean {B L T H M : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℕ,
      (∑ u ∈ range K, endpointRampErrorMass B L T H M N u τ C δ)/(N : ℝ) <
        (T : ℝ)*δ*baseCandidateMassMean B L T H M τ C+ε := by
  let I := primeCandidatePool B M
  let e0 := ε/((I.card : ℝ)+1)
  have he0 : 0 < e0 := div_pos hε (by positivity)
  have hb (e : BlockCandidateIndex M) :=
    baseCandidateContribution_ramp_error (B := B) (L := L) (H := H) (τ := τ) (C := C) hT hδ e he0
  filter_upwards [(eventually_all_finset I).mpr (fun e _ => hb e)] with N hN
  intro K
  unfold endpointRampErrorMass
  rw [sum_comm,sum_div]
  calc
    _ ≤ ∑ e ∈ I, ((T : ℝ)*δ*
        ((∑ r, residueBaseContribution B L T H M τ C e r)/(auxiliarySquarePeriod B : ℝ))+e0) :=
      sum_le_sum (fun e he => (hN e he K).le)
    _ = (T : ℝ)*δ*baseCandidateMassMean B L T H M τ C+(I.card : ℝ)*e0 := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      simp only [baseCandidateMassMean,I,mul_sum]
    _ < _ := by
      have hc : (I.card : ℝ)*e0 < ε := by
        dsimp [e0]
        rw [← mul_div_assoc]
        apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (I.card : ℝ)+1)).mpr
        nlinarith
      linarith

open Classical in
theorem finite_endpoint_cutNorm_bound {B L T H M N u : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) :
    kernelCutNorm (fun i k =>
      latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
        (finiteCandidateCutoff B T N u) i k-
      latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
        (endpointRampedCutoff B T N u δ) i k) ≤
      (2*endpointRampErrorMass B L T H M N u τ C δ)/(M : ℝ) := by
  apply (latentCandidateKernel_cutNorm_sub B L T H M τ C _ _ _).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  rw [sum_coe_sort (blockCandidates B L T H M τ C
    (fun j => coefficientPrimeSet B (u+(j.val+1))))
    (fun e => |candidateMeanWeight B L τ C
      (fun j => coefficientPrimeSet B (u+(j.val+1))) (finiteCandidateCutoff B T N u) e-
      candidateMeanWeight B L τ C
      (fun j => coefficientPrimeSet B (u+(j.val+1))) (endpointRampedCutoff B T N u δ) e|)]
  let S := fun j : Fin M => coefficientPrimeSet B (u+(j.val+1))
  have hsub := blockCandidates_subset_primePool (B := B) (L := L) (T := T) (H := H)
    (τ := τ) (C := C) (S := S) (fun _ => filter_subset _ _)
  calc
    _ = ∑ e ∈ blockCandidates B L T H M τ C S,
        baseCandidateContribution B L T H M τ C e u*
          |(if ((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)) <
              (candidateLow e : ℝ)/(T*candidateQuotient e) then 1 else 0)-
            countingRamp δ (((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)))
              ((candidateLow e : ℝ)/(T*candidateQuotient e))| := by
      apply sum_congr rfl
      intro e he
      exact finite_endpoint_weight_error hT e he
    _ = endpointRampErrorMass B L T H M N u τ C δ := by
      unfold endpointRampErrorMass
      apply sum_subset hsub
      intro e _ he
      dsimp only [S] at he
      simp only [baseCandidateContribution,ite_eq_right he,zero_mul]
    _ ≤ _ := le_rfl

open Classical in
theorem finite_endpoint_cutNorm_mean {B L T H M : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) (hM : 0 < M) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℕ,
      (∑ u ∈ range K, kernelCutNorm (fun i k =>
        latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
          (finiteCandidateCutoff B T N u) i k-
        latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
          (endpointRampedCutoff B T N u δ) i k))/(N : ℝ) <
        (2*(T : ℝ)*δ/(M : ℝ))*baseCandidateMassMean B L T H M τ C+ε := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  filter_upwards [endpointRampErrorMass_mean (B := B) (L := L) (H := H) (M := M)
    (τ := τ) (C := C) hT hδ (mul_pos hε (div_pos hMr (by norm_num : (0 : ℝ) < 2)))] with N hN
  intro K
  have hh := mul_lt_mul_of_pos_left (hN K) (div_pos (by norm_num : (0 : ℝ) < 2) hMr)
  calc
    _ ≤ (2/(M : ℝ))*((∑ u ∈ range K, endpointRampErrorMass B L T H M N u τ C δ)/(N : ℝ)) := by
      have hh := sum_le_sum (fun u (_ : u ∈ range K) =>
        finite_endpoint_cutNorm_bound (B := B) (L := L) (H := H) (M := M) (N := N)
          (u := u) (τ := τ) (C := C) (δ := δ) hT)
      apply (div_le_div_of_nonneg_right hh (Nat.cast_nonneg N)).trans_eq
      simp only [div_eq_mul_inv,mul_sum,sum_mul]
      apply sum_congr rfl
      intro u _
      ring
    _ < _ := by
      convert hh using 1
      field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BaseCandidateMass.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem baseCandidateContribution_sum (B L T H M u : ℕ) (τ C : ℝ) :
    (∑ e ∈ primeCandidatePool B M, baseCandidateContribution B L T H M τ C e u) =
      (∑ i, ∑ k, latentCandidateKernel B L T H M τ C
        (fun j => coefficientPrimeSet B (u+(j.val+1))) (smoothCandidateCutoff B T) i k)/2 := by
  let S := fun j : Fin M => coefficientPrimeSet B (u+(j.val+1))
  have hs : (∑ e ∈ primeCandidatePool B M, baseCandidateContribution B L T H M τ C e u) =
      ∑ e ∈ blockCandidates B L T H M τ C S,
        candidateMeanWeight B L τ C S (smoothCandidateCutoff B T) e := by
    symm
    calc
      _ = ∑ e ∈ blockCandidates B L T H M τ C S,
          baseCandidateContribution B L T H M τ C e u := by
        apply sum_congr rfl
        intro e he
        dsimp only [S] at he ⊢
        simp only [baseCandidateContribution,he,ite_true]
      _ = _ := by
        apply sum_subset (blockCandidates_subset_primePool (fun _ => filter_subset _ _))
        intro e _ he
        change e ∉ blockCandidates B L T H M τ C S at he
        dsimp only [S] at he
        simp only [baseCandidateContribution,he,ite_false]
  rw [hs]
  have ht := candidateMatrix_total
    (fun e : blockCandidates B L T H M τ C S => e.val.1.1)
    (fun e => e.val.1.2)
    (fun e => candidateMeanWeight B L τ C S (smoothCandidateCutoff B T) e.val)
  change (∑ e ∈ blockCandidates B L T H M τ C S,
    candidateMeanWeight B L τ C S (smoothCandidateCutoff B T) e) = _
  rw [sum_coe_sort (blockCandidates B L T H M τ C S)
    (fun e => candidateMeanWeight B L τ C S (smoothCandidateCutoff B T) e)] at ht
  change (∑ i, ∑ k, latentCandidateKernel B L T H M τ C S (smoothCandidateCutoff B T) i k) = _ at ht
  rw [ht]
  ring

theorem baseCandidateMassMean_eq (B L T H M : ℕ) (τ C : ℝ) :
    baseCandidateMassMean B L T H M τ C =
      arithmeticSquareMean B (fun u => (∑ i, ∑ k,
        latentCandidateKernel B L T H M τ C
          (fun j => coefficientPrimeSet B (u+(j.val+1))) (smoothCandidateCutoff B T) i k)/2) := by
  unfold baseCandidateMassMean
  rw [← sum_div,sum_comm]
  simp_rw [residueBaseContribution,baseCandidateContribution_sum]
  have hs := residue_sum_eq_range (q := auxiliarySquarePeriod B) (fun r =>
    (((∑ i, ∑ k, latentCandidateKernel B L T H M τ C
      (fun j => coefficientPrimeSet B (r.val+(j.val+1))) (smoothCandidateCutoff B T) i k)/2 : ℝ) : ℂ))
  have hs' : (∑ r : ZMod (auxiliarySquarePeriod B), (∑ i, ∑ k,
      latentCandidateKernel B L T H M τ C
        (fun j => coefficientPrimeSet B (r.val+(j.val+1))) (smoothCandidateCutoff B T) i k)/2) =
      ∑ u ∈ range (auxiliarySquarePeriod B), (∑ i, ∑ k,
      latentCandidateKernel B L T H M τ C
        (fun j => coefficientPrimeSet B (u+(j.val+1))) (smoothCandidateCutoff B T) i k)/2 := by
    simp only [ZMod.val_natCast] at hs
    have hp (u : ℕ) : (fun j : Fin M => coefficientPrimeSet B
        (u % auxiliarySquarePeriod B+(j.val+1))) =
        (fun j => coefficientPrimeSet B (u+(j.val+1))) :=
      blockPrimeSites_modEq (Nat.mod_modEq u _)
    simp only [hp] at hs
    exact_mod_cast hs
  rw [hs']
  simp only [arithmeticSquareMean,auxiliarySquarePeriod,Nat.cast_prod,Nat.cast_pow,← prod_pow]

theorem latentCandidateKernel_mean_total_le {B L T H M : ℕ} {τ C K : ℝ}
    (χ : BlockCandidateIndex M → ℝ)
    (hrow : ∀ (i : Fin M) (a : (auxiliaryPrimes B).powerset),
      (∑ k : Fin M, finiteExpectation (independentPrimeSetMass B)
        (fun R => candidateSiteKernel B L T H M τ C χ i k a.val R.val)) ≤ K) :
    finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
      (fun S => ∑ i, ∑ k, latentCandidateKernel B L T H M τ C (fun j => (S j).val) χ i k) ≤
      (M : ℝ)*K := by
  let p := fun _ : Fin M => independentPrimeSetMass B
  have hp : ∀ i, ∑ a, p i a = 1 := fun _ => independentPrimeSetMass_sum B
  simp_rw [← latentPrimeSiteKernel_realizes,realizedSiteKernel]
  rw [finiteExpectation_sum]
  calc
    _ ≤ ∑ _i : Fin M, K := by
      apply sum_le_sum
      intro i _
      rw [finiteExpectation_sum]
      change (∑ k : Fin M, finiteExpectation (siteProductMass p)
        (fun S => latentPrimeSiteKernel B L T H M τ C χ i k (S i) (S k))) ≤ K
      have he (k : Fin M) : finiteExpectation (siteProductMass p)
          (fun S => latentPrimeSiteKernel B L T H M τ C χ i k (S i) (S k)) =
          finiteExpectation (p i) (fun a => finiteExpectation (p k)
            (fun b => latentPrimeSiteKernel B L T H M τ C χ i k a b)) := by
        by_cases hik : i = k
        · subst k
          simp only [latentPrimeSiteKernel,candidateSiteKernel_diag,finiteExpectation,mul_zero,sum_const_zero]
        · exact siteProduct_expectation_two p hp hik _
      simp_rw [he]
      rw [← finiteExpectation_sum]
      exact (finiteExpectation_mono (p i) (independentPrimeSetMass_nonneg B) (hrow i)).trans_eq
        (finiteExpectation_const (p i) (hp i) K)
    _ = _ := by simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BaseCandidateMassBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem baseCandidateMassMean_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput)
    {L : ℕ} (hL : 1 ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (T H M : ℕ) (C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → 0 < M → M ≤ B^2 →
      baseCandidateMassMean B L T H M τ C ≤ K*(M : ℝ) := by
  obtain ⟨K,hK,hrow⟩ := candidateSiteKernel_expected_degree hFord hMertens
  refine ⟨K+4,by positivity,?_⟩
  filter_upwards [hrow,candidate_kernels_polynomial_mass hL hτ hτsmall,eventually_ge_atTop 2]
    with B hrow hmass hB
  intro T H M C hT hTs hM hM2
  let χ : BlockCandidateIndex M → ℝ := smoothCandidateCutoff B T
  have hχ : ∀ e, 0 ≤ χ e ∧ χ e ≤ 1 := by
    intro e
    refine ⟨smoothCandidateCutoff_nonneg B T e,?_⟩
    change amplificationBump _*amplificationBump _*amplificationBump _ ≤ 1
    exact (mul_le_mul
      (mul_le_mul (amplificationBump_bounds _).2 (amplificationBump_bounds _).2
        (amplificationBump_bounds _).1 (by norm_num))
      (amplificationBump_bounds _).2 (amplificationBump_bounds _).1 (by norm_num)).trans_eq
      (by norm_num)
  let F (S : BlockPrimePatterns B M) : ℝ :=
    ∑ i, ∑ k, latentCandidateKernel B L T H M τ C (primePatternsSites S) χ i k
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hF : ∀ S, |F S| ≤ 2*(B : ℝ)^10 := by
    intro S
    calc
      _ ≤ ∑ i : Fin M, ∑ k : Fin M,
          |latentCandidateKernel B L T H M τ C (primePatternsSites S) χ i k| :=
        (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _))
      _ ≤ 2*(M : ℝ)^2*(B : ℝ)^2 := (hmass C T H M (primePatternsSites S) χ hχ).1
      _ ≤ 2*((B : ℝ)^2)^2*(B : ℝ)^2 := by
        gcongr
        exact_mod_cast hM2
      _ = 2*(B : ℝ)^6 := by ring
      _ ≤ 2*(B : ℝ)^10 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hB1 (by norm_num : 6 ≤ 10)) (by norm_num)
  have hsize : ∀ p ∈ auxiliaryPrimes B, M < p :=
    fun p hp => (block_prime_twice_sites hB hM2 hp).1
  have hc := arithmeticSquareMean_pattern_comparison (by omega : 1 < B) hM2 hsize
    F (by norm_num : (0 : ℝ) ≤ 2) hF
  have he : finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
      (fun S => F ((blockPatternEquiv B M).symm S)) ≤ (M : ℝ)*K := by
    have hv (S : Fin M → (auxiliaryPrimes B).powerset) :
        primePatternsSites ((blockPatternEquiv B M).symm S) = (fun j => (S j).val) := by
      funext j
      rw [← blockPatternEquiv_val,Equiv.apply_symm_apply]
    simp_rw [F,hv]
    exact latentCandidateKernel_mean_total_le χ (fun i a =>
      hrow L T H M τ C hT hTs χ (fun e => (hχ e).2) i a.val (mem_powerset.mp a.property))
  have ha : arithmeticSquareMean B (fun u => F (arithmeticPrimePatterns B M u)) ≤
      (M : ℝ)*K+4/(B : ℝ) := by
    have hh := (le_abs_self _).trans hc
    linarith
  have hb : baseCandidateMassMean B L T H M τ C =
      arithmeticSquareMean B (fun u => F (arithmeticPrimePatterns B M u))/2 := by
    rw [baseCandidateMassMean_eq]
    have hv (u : ℕ) : primePatternsSites (arithmeticPrimePatterns B M u) =
        (fun j => coefficientPrimeSet B (u+(j.val+1))) :=
      funext (primePatternsSites_arithmetic B M u)
    simp only [F,hv,χ,arithmeticSquareMean,div_eq_mul_inv,mul_sum,mul_comm,mul_left_comm]
  rw [hb]
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hfrac : 4/(B : ℝ) ≤ 4 := div_le_self (by norm_num) hB1
  nlinarith

end JointDickman

end OAI

end
