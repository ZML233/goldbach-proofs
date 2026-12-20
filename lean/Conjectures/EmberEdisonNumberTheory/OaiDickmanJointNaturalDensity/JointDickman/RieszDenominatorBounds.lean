import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MellinPrimeSamplingArithmetic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BinMarginalMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeCharacterEuler
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTGeneralSmallEnergy
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTResolution
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTTypicalDensity
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.OscillatoryThetaError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeZetaPoleLog
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FixedDivisorWeights
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeWindowError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimePairCorrelations
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogIntervalSquareError
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinBoundedFrequencyLimit.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology


theorem angularMellin_uniform_bounded_frequency (f : ℝ → ℕ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x n, ‖f x n‖ ≤ C) (hf0 : ∀ x, f x 0 = 0)
    (hmean : ∀ A : ℝ, 0 < A → Tendsto
      (fun x : ℝ => (∑ n ∈ Ioc 0 ⌊A * x⌋₊, f x n) / (x : ℂ)) atTop (𝓝 0))
    {A T ε : ℝ} (hA : 0 < A) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖angularMellinPolynomial (Ioc ⌊A * x⌋₊ ⌊4 * (A * x)⌋₊) (f x) t‖ ≤ ε := by
  let δ := ε * A / (5 + 3 * T)
  have hden : 0 < 5 + 3 * T := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpref := uniform_prefix_of_marginal_means f hC hf hmean (4 * A) (by positivity) hδ
  filter_upwards [hpref, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  intro t ht
  have hAx : 0 < A * x := mul_pos hA hx0
  have hprefix (u : ℝ) (hu : u ∈ Set.Icc (A * x) (4 * (A * x))) :
      ‖∑ n ∈ Icc 0 ⌊u⌋₊, f x n‖ ≤ δ * x := by
    have he : (∑ n ∈ Icc 0 ⌊u⌋₊, f x n) = ∑ n ∈ Ioc 0 ⌊u⌋₊, f x n := by
      rw [← Ioc_insert_left (Nat.zero_le ⌊u⌋₊), sum_insert (by simp), hf0, zero_add]
    rw [he]
    exact hx u ⟨hAx.le.trans hu.1, by nlinarith [hu.2]⟩
  have hb := angularMellinPolynomial_le_of_prefix (f x) hAx hT (mul_nonneg hδ.le hx0.le) ht hprefix
  apply hb.trans_eq
  dsimp [δ]
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MultiscaleMellinEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open TwoPointCorrelations

structure MellinPrimeBands where
  primes : ℕ → Finset ℕ
  bins : ℕ → Finset ℕ
  bin : ℕ → ℕ → ℕ
  lower : ℕ → ℕ → ℝ
  resolution : ℕ → ℝ
  threshold : ℕ → ℕ → ℝ

namespace MellinPrimeBands

noncomputable def polynomial (D : MellinPrimeBands) (f : ℕ → ℂ)
    (j k : ℕ) (t : ℝ) : ℂ :=
  mrtExponentialPolynomial ((D.primes j).filter (fun p => D.bin j p = k))
    (fun p => f p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t

structure Valid (D : MellinPrimeBands) (J N : ℕ) : Prop where
  prime : ∀ j ∈ range J, ∀ p ∈ D.primes j, p.Prime
  disjoint : Set.PairwiseDisjoint (range J : Set ℕ) D.primes
  bin_mem : ∀ j ∈ range J, ∀ p ∈ D.primes j, D.bin j p ∈ D.bins j
  resolution_one : ∀ j ∈ range J, 1 ≤ D.resolution j
  resolution_two : ∀ j ∈ range J, D.resolution j ≤ 2
  prime_bounds : ∀ j ∈ range J, ∀ p ∈ D.primes j,
    D.lower j (D.bin j p) ≤ p ∧ (p : ℝ) ≤ D.resolution j * D.lower j (D.bin j p)
  lower_two : ∀ j ∈ range J, ∀ k ∈ D.bins j, 2 ≤ D.lower j k
  upper : ∀ j ∈ range J, ∀ k ∈ D.bins j, 2 ≤ (N : ℝ) / D.lower j k
  threshold_pos : ∀ j ∈ range J, ∀ k ∈ D.bins j, 0 < D.threshold j k

noncomputable def extractionCost (D : MellinPrimeBands) (j N : ℕ) (T : ℝ) : ℝ :=
  2816 * Real.exp 1 * (T / N + 1) *
    ((∑ p ∈ D.primes j, 1 / (p : ℝ)^2) +
      (∑ p ∈ D.primes j, 1 / (p : ℝ)^2)^2 + (D.resolution j - 1))

noncomputable def initialCost (D : MellinPrimeBands) (N : ℕ) (T : ℝ) : ℝ :=
  64 * Real.exp 1 * ((D.bins 0).card : ℝ) *
    ∑ k ∈ D.bins 0, (D.threshold 0 k)^2 * (T * D.lower 0 k / N + 1)

noncomputable def laterCost (D : MellinPrimeBands) (j N : ℕ) (T : ℝ) : ℝ :=
  2 * ∑ b ∈ D.bins (j-1), ((D.bins j).card : ℝ) *
    ∑ k ∈ D.bins j, (D.threshold j k)^2 *
      ((16 * Real.exp 10 *
        (T / N + (2 : ℝ)^(mrtAmplificationOrder ⌈D.lower (j-1) b⌉₊ (D.lower j k)+1) *
          ⌈D.lower (j-1) b⌉₊) *
        ((mrtAmplificationOrder ⌈D.lower (j-1) b⌉₊ (D.lower j k)).factorial : ℝ)^2) /
        (D.threshold (j-1) b)^(2*mrtAmplificationOrder ⌈D.lower (j-1) b⌉₊ (D.lower j k)))

lemma angular_eq_dyadic (f : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    angularMellinPolynomial (Ioc N (2*N)) f t = mrtDyadicPolynomial f N t := rfl

lemma polynomial_continuous (D : MellinPrimeBands) (f : ℕ → ℂ) (j k : ℕ) :
    Continuous (D.polynomial f j k) := mrtExponentialPolynomial_continuous _ _ _

theorem firstSmallBand_energy_le (D : MellinPrimeBands) {J N : ℕ}
    (hD : D.Valid J N) (hJ : 0 < J) (hN : 0 < N)
    (f : ℕ → ℂ) (hf : Multiplicative f) (hb : OneBounded f)
    {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S ∩ mrtFirstSmallBand D.bins (D.polynomial f) D.threshold 0,
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient (range J) D.primes f) N t‖^2) ≤
      D.extractionCost 0 N T + D.initialCost N T := by
  have hj : 0 ∈ range J := mem_range.mpr hJ
  apply mrt_general_typical_small_prime_energy (range J) D.primes hD.prime hD.disjoint hj
    (D.bins 0) (D.bin 0) (hD.bin_mem 0 hj) (D.lower 0) hN
    (hD.resolution_one 0 hj) (hD.resolution_two 0 hj) (hD.prime_bounds 0 hj)
    (fun k hk => le_trans (by norm_num) (hD.lower_two 0 hj k hk))
    (hD.upper 0 hj) f hf hb hT _ (Set.inter_subset_left.trans hS)
  intro k hk t ht
  exact ht.2.1 k hk

theorem laterSmallBand_energy_le (D : MellinPrimeBands) {J N j : ℕ}
    (hD : D.Valid J N) (hj : j ∈ range J) (hj0 : 0 < j) (hN : 0 < N)
    (f : ℕ → ℂ) (hf : Multiplicative f) (hb : OneBounded f)
    {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S ∩ mrtFirstSmallBand D.bins (D.polynomial f) D.threshold j,
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient (range J) D.primes f) N t‖^2) ≤
      D.extractionCost j N T + D.laterCost j N T := by
  have hp : j-1 ∈ range J := mem_range.mpr (by have := mem_range.mp hj; omega)
  apply mrt_general_typical_witnessed_energy (range J) D.primes hD.prime hD.disjoint hj
    (D.bins j) (D.bin j) (hD.bin_mem j hj) (D.lower j) hN
    (hD.resolution_one j hj) (hD.resolution_two j hj) (hD.prime_bounds j hj)
    (fun k hk => le_trans (by norm_num) (hD.lower_two j hj k hk)) f hf hb
    (D.bins (j-1)) (fun b => (D.primes (j-1)).filter (fun p => D.bin (j-1) p = b))
    (D.lower (j-1)) (fun b hb => lt_of_lt_of_le (by norm_num) (hD.lower_two _ hp b hb))
    (fun b _ p hpb => hD.prime _ hp p (mem_filter.mp hpb).1) ?_
    (D.threshold (j-1)) (hD.threshold_pos _ hp) hT
    (hSm.inter (mrt_first_small_band_measurable _ _ _ (D.polynomial_continuous f) j))
    (Set.inter_subset_left.trans hS) (D.threshold j) ?_ ?_
  · intro b _ p hpb
    obtain ⟨hmem, heq⟩ := mem_filter.mp hpb
    have hbounds := hD.prime_bounds (j-1) hp p hmem
    rw [heq] at hbounds
    exact ⟨hbounds.1, hbounds.2.trans (mul_le_mul_of_nonneg_right
      (hD.resolution_two _ hp) (by have := hD.lower_two _ hp b (heq ▸ hD.bin_mem _ hp p hmem); linarith))⟩
  · intro k hk t ht
    exact ht.2.1 k hk
  · intro t ht
    obtain ⟨b, hb, hlarge⟩ := mrt_later_band_large_witness D.bins (D.polynomial f)
      D.threshold hj0 ht.2
    exact ⟨b, hb, hlarge.le⟩


theorem partition_energy_le (D : MellinPrimeBands) {J N : ℕ}
    (hD : D.Valid J N) (hN : 0 < N)
    (f : ℕ → ℂ) (hf : Multiplicative f) (hb : OneBounded f)
    {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
      (mrtTypicalCoefficient (range J) D.primes f) t‖^2) ≤
    (∫ t in S ∩ mrtNoSmallBand D.bins (D.polynomial f) D.threshold J,
      ‖angularMellinPolynomial (Ioc N (2*N))
        (mrtTypicalCoefficient (range J) D.primes f) t‖^2) +
    ∑ j ∈ range J, (D.extractionCost j N T +
      if j = 0 then D.initialCost N T else D.laterCost j N T) := by
  simp_rw [angular_eq_dyadic]
  rw [mrt_frequency_partition_integral D.bins (D.polynomial f) D.threshold
    (D.polynomial_continuous f) J hSm
    (fun t => ‖mrtDyadicPolynomial (mrtTypicalCoefficient (range J) D.primes f) N t‖^2)
    (mrt_continuous_square_integrable (mrtExponentialPolynomial_continuous _ _ _) hT.le hS)]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j hj
  split_ifs with hj0
  · subst j
    exact D.firstSmallBand_energy_le hD (mem_range.mp hj) hN f hf hb hT hS
  · exact D.laterSmallBand_energy_le hD hj (Nat.pos_of_ne_zero hj0) hN f hf hb hT hSm hS

end MellinPrimeBands
end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CanonicalMellinBands.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset TwoPointCorrelations

noncomputable def canonicalMellinBands (P Q η : ℝ) : MellinPrimeBands where
  primes j := mrtPrimeBand (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1))
  bins j := mrtLogBins (mrtResolution P Q η (j+1))
    (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1))
  bin j := mrtPrimeLogBin (mrtResolution P Q η (j+1))
  lower j := mrtPrimeLogLower (mrtResolution P Q η (j+1))
  resolution j := Real.exp (1 / mrtResolution P Q η (j+1))
  threshold j k := Real.exp (-mrtFrequencyExponent η j *
    Real.log (mrtPrimeLogLower (mrtResolution P Q η (j+1)) k))

lemma canonical_resolution_ge_two {P Q η : ℝ}
    (hH : 2 ≤ mrtBaseResolution P Q η) (j : ℕ) :
    2 ≤ mrtResolution P Q η (j+1) := by
  have hj : (1 : ℝ) ≤ (j+1 : ℕ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
  have hp := one_le_pow₀ (n := 2) hj
  unfold mrtResolution
  nlinarith [mrtBaseResolution_pos P Q η]

lemma canonical_band_lower_ge {P Q : ℝ} (hP : 2 ≤ P) (hPQ : P ≤ Q)
    (hlogP : 1 < Real.log P) (j : ℕ) : P ≤ mrtBandLower P Q (j+1) := by
  have hh := mrt_band_lower_monotone P Q 1 (j+1) (by omega) (by omega) hP hPQ hlogP
  simpa only [mrtBandLower_one P Q (by linarith)] using hh


theorem canonicalMellinBands_valid {P Q η : ℝ} {J N : ℕ}
    (hP : 2 * Real.exp 1 ≤ P) (hPQ : P ≤ Q)
    (hlogP : 1 < Real.log P) (hH : 2 ≤ mrtBaseResolution P Q η)
    (hN : ∀ j ∈ range J, 2 * mrtBandUpper Q (j+1) ≤ N) :
    (canonicalMellinBands P Q η).Valid J N := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hP2 : 2 ≤ P := by nlinarith
  have hP0 : 0 < P := by linarith
  have hlogQ : 1 ≤ Real.log Q :=
    hlogP.le.trans (Real.log_le_log hP0 hPQ)
  have hHj (j : ℕ) := canonical_resolution_ge_two hH j
  have hL (j : ℕ) := canonical_band_lower_ge hP2 hPQ hlogP j
  have hU (j : ℕ) : 1 ≤ mrtBandUpper Q (j+1) :=
    (show 1 ≤ (2:ℝ) by norm_num).trans
      ((mrt_band_endpoints P Q (j+1) (by omega) hP2 hPQ hlogQ).1.trans
        (mrt_band_endpoints P Q (j+1) (by omega) hP2 hPQ hlogQ).2)
  constructor
  · intro j _ p hp
    exact mrtPrimeBand_prime hp
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro p hpi hpj
    have hip := mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hpi
    have hjp := mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hpj
    change mrtBandLower P Q (i+1) < (p : ℝ) ∧ (p : ℝ) ≤ mrtBandUpper Q (i+1) at hip
    change mrtBandLower P Q (j+1) < (p : ℝ) ∧ (p : ℝ) ≤ mrtBandUpper Q (j+1) at hjp
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hh := mrt_band_gap P Q (i+1) (j+1) (by omega) (by omega) hP2 hPQ hlogP
      linarith
    · have hh := mrt_band_gap P Q (j+1) (i+1) (by omega) (by omega) hP2 hPQ hlogP
      linarith
  · intro j _ p hp
    have hb := mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hp
    exact mrt_prime_log_bin_range (by linarith [hHj j]) (Real.exp_pos _) hb.1.le hb.2
  · intro j _
    exact (mrt_prime_log_width (hHj j)).1
  · intro j _
    exact (mrt_prime_log_width (hHj j)).2.1
  · intro j _ p hp
    exact mrt_prime_log_bin_bounds (by linarith [hHj j]) (mrtPrimeBand_prime hp).one_le
  · intro j _ k hk
    have hh := mrt_log_bin_lower_endpoint (by linarith [hHj j])
      (Real.exp_pos ((j+1 : ℕ) ^ (4*(j+1)) * Real.log Q ^ j * Real.log P))
      (mem_Icc.mp hk).1
    have heq : Real.exp (-1) * (2 * Real.exp 1) = 2 := by
      rw [mul_left_comm, ← Real.exp_add]
      norm_num
    calc
      2 = Real.exp (-1) * (2 * Real.exp 1) := heq.symm
      _ ≤ Real.exp (-1) * mrtBandLower P Q (j+1) :=
        mul_le_mul_of_nonneg_left (hP.trans (hL j)) (Real.exp_pos _).le
      _ ≤ _ := hh
  · intro j hj k hk
    have hh := mrt_prime_log_lower_le_upper (by linarith [hHj j]) (hU j) (mem_Icc.mp hk).2
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans (hN j hj)
  · intro j _ k _
    exact Real.exp_pos _

theorem canonical_initialCost_le {P Q η : ℝ} (N : ℕ) {T : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1/12) (hP : 1 ≤ P) (hQ0 : 0 < Q)
    (hQ : 1 ≤ Real.log Q) (hH : 2 ≤ mrtBaseResolution P Q η)
    (hN : 0 < (N : ℝ)) (hT : 0 ≤ T) :
    (canonicalMellinBands P Q η).initialCost N T ≤
      1024 * Real.exp 2 * (T * Q / N + 1) * (mrtBaseResolution P Q η)⁻¹ := by
  simpa only [MellinPrimeBands.initialCost, canonicalMellinBands,
    Nat.zero_add, mrtResolution_one, mrtBandLower_one P Q (by linarith),
    mrtBandUpper_one Q hQ0] using mrt_first_bin_moment_sum hη hη' hP hQ0 hQ hH hN hT

lemma canonical_laterCost_eq (P Q η : ℝ) (j N : ℕ) (T : ℝ) :
    (canonicalMellinBands P Q η).laterCost (j+1) N T =
      2 * ∑ b ∈ mrtLogBins (mrtResolution P Q η (j+1))
        (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1)),
      ((mrtLogBins (mrtResolution P Q η (j+2))
        (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2))).card : ℝ) *
        ∑ k ∈ mrtLogBins (mrtResolution P Q η (j+2))
          (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2)),
        mrtMixedBinCost η j (T / N)
          (mrtPrimeLogLower (mrtResolution P Q η (j+1)) b)
          (mrtPrimeLogLower (mrtResolution P Q η (j+2)) k) := by
  dsimp only [MellinPrimeBands.laterCost, canonicalMellinBands]
  simp only [Nat.add_sub_cancel, show j+1+1 = j+2 by omega]
  congr 1

theorem canonical_laterCost_le {P Q η : ℝ} (j N : ℕ) {T : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1/6) (hP0 : 0 < P) (hP : 2 ≤ Real.log P)
    (hQ : 1 ≤ Real.log Q) (hPQ : Real.log P ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hH : 2 ≤ mrtBaseResolution P Q η) (hT : 0 ≤ T) :
    (canonicalMellinBands P Q η).laterCost (j+1) N T ≤
      (T / N + 1) * P⁻¹ * (((j : ℝ)+2)^2)⁻¹ := by
  rw [canonical_laterCost_eq]
  exact mrt_later_bin_moment_sum hη hη' j hP0 hP hQ hPQ hbudget hH
    (div_nonneg hT (Nat.cast_nonneg N))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinSieveBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Finset
open scoped Topology

lemma prime_survival_eventually_le : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x : ℝ in atTop,
      (∏ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime, (1-1/(p:ℝ))) ≤ C/Real.log x := by
  let C := Real.exp (-Real.eulerMascheroniConstant)+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have hh := primeProductMertensInput.eventually
    (eventually_lt_nhds (lt_add_one (Real.exp (-Real.eulerMascheroniConstant))))
  filter_upwards [hh, eventually_gt_atTop (1:ℝ)] with x hx hx1
  rw [le_div_iff₀ (Real.log_pos hx1)]
  simpa only [mul_comm] using hx.le

lemma logarithmic_power_decay (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => (Real.log x)^k*x^(-a)) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_rpow_atTop (k:ℝ) ha).tendsto_div_nhds_zero
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Real.rpow_natCast, Real.rpow_neg hx.le, div_eq_mul_inv]

noncomputable def mellinSparseBudget (A δ κ q : ℝ) : ℝ :=
  132*q^(2*κ-1)*Real.log q + 176*A*q^(2*κ-10*δ)*(Real.log q)^2

lemma mellinSparseBudget_tendsto (A : ℝ) {δ κ : ℝ} (hδ : 0 < δ)
    (hκ : κ ≤ 1/8) (hκδ : κ ≤ δ) :
    Tendsto (mellinSparseBudget A δ κ) atTop (𝓝 0) := by
  have h1 : 0 < 1-2*κ := by linarith
  have h2 : 0 < 10*δ-2*κ := by linarith
  have ha := (logarithmic_power_decay 1 h1).const_mul 132
  have hb := (logarithmic_power_decay 2 h2).const_mul (176*A)
  have hh := ha.add hb
  simp only [mul_zero, add_zero] at hh
  apply hh.congr
  intro q
  dsimp [mellinSparseBudget]
  rw [show -(1-2*κ) = 2*κ-1 by ring, show -(10*δ-2*κ) = 2*κ-10*δ by ring]
  ring

lemma mellin_dyadic_count_le {q : ℕ} (hq : 2 ≤ q) :
    ((Nat.log 2 (q^3)+1:ℕ):ℝ) ≤ 8*Real.log q := by
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hlog : (1/2:ℝ) ≤ Real.log q := hlog2.trans
    (Real.log_le_log (by norm_num) hqR)
  have hh := dyadic_block_count_le (q^3)
  rw [Nat.cast_pow, Real.log_pow] at hh
  have hd : Real.log ((q:ℝ)) * 3 / Real.log 2 ≤ 6*Real.log q := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith
  have hd' : 3*Real.log (q:ℝ)/Real.log 2 ≤ 6*Real.log q := by simpa only [mul_comm] using hd
  norm_num only [Nat.cast_ofNat] at hh
  linarith

lemma mellin_sieve_remainder_ratio {q N A δ κ z s j : ℝ}
    (hq : 2 ≤ q) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hNlo : q^10 ≤ N) (hNhi : N ≤ q^11)
    (_hz : 0 ≤ z) (hzq : z ≤ 2*q^κ) (hs : 0 ≤ s) (hsq : s ≤ q^κ)
    (hj : 0 ≤ j) (hjq : j ≤ 8*Real.log q) :
    z*(6*q^9+j*A*N^(1-δ))*s/N*Real.log N ≤ mellinSparseBudget A δ κ q := by
  have hq0 : 0 < q := by linarith
  have hN : 0 < N := (pow_pos hq0 10).trans_le hNlo
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg ((one_le_pow₀ (by linarith : 1 ≤ q)).trans hNlo)
  have hl : Real.log N ≤ 11*Real.log q := by
    have hh := Real.log_le_log hN hNhi
    rwa [Real.log_pow] at hh
  have hf : q^9/N ≤ q^(-1:ℝ) := by
    calc
      _ ≤ q^9/q^10 := div_le_div_of_nonneg_left (by positivity) (by positivity) hNlo
      _ = _ := by rw [← Real.rpow_natCast q 9, ← Real.rpow_natCast q 10, ← Real.rpow_sub hq0]; norm_num
  have hn : N^(1-δ)/N ≤ q^(-10*δ) := by
    have he : N^(1-δ)/N = N^(-δ) := by
      calc
        _ = N^(1-δ)/N^(1:ℝ) := by rw [Real.rpow_one]
        _ = N^((1-δ)-1) := (Real.rpow_sub hN _ _).symm
        _ = _ := by congr 1; ring
    rw [he]
    apply (Real.rpow_le_rpow_of_nonpos (pow_pos hq0 10) hNlo (by linarith)).trans_eq
    rw [← Real.rpow_natCast q 10, ← Real.rpow_mul hq0.le]
    congr 1
    ring
  have he : (6*q^9+j*A*N^(1-δ))/N ≤ 6*q^(-1:ℝ)+8*Real.log q*A*q^(-10*δ) := by
    calc
      _ = 6*(q^9/N)+(j*A)*(N^(1-δ)/N) := by ring
      _ ≤ 6*q^(-1:ℝ)+(8*Real.log q*A)*q^(-10*δ) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num))
        exact mul_le_mul (mul_le_mul_of_nonneg_right hjq hA) hn
          (by positivity) (by positivity)
      _ = _ := by ring
  have hzs : z*s ≤ 2*q^(2*κ) := by
    calc
      _ ≤ (2*q^κ)*q^κ := mul_le_mul hzq hsq hs (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hq0]; congr 2; ring
  have hE : 0 ≤ (6*q^9+j*A*N^(1-δ))/N := by positivity
  have hp1 : q^(2*κ)*q^(-1:ℝ) = q^(2*κ-1) := by rw [← Real.rpow_add hq0]; congr 1
  have hp2 : q^(2*κ)*q^(-10*δ) = q^(2*κ-10*δ) := by rw [← Real.rpow_add hq0]; congr 1; ring
  calc
    _ = (z*s)*((6*q^9+j*A*N^(1-δ))/N)*Real.log N := by ring
    _ ≤ (2*q^(2*κ))*(6*q^(-1:ℝ)+8*Real.log q*A*q^(-10*δ))*(11*Real.log q) :=
      mul_le_mul (mul_le_mul hzs he hE (by positivity)) hl hlogN (by positivity)
    _ = 132*(q^(2*κ)*q^(-1:ℝ))*Real.log q+
        176*A*(q^(2*κ)*q^(-10*δ))*(Real.log q)^2 := by ring
    _ = _ := by rw [hp1,hp2]; rfl


theorem mellin_sieve_remainder_absorption (A : ℝ) (hA : 0 ≤ A)
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : κ ≤ 1/8) (hκδ : κ ≤ δ) :
    ∀ᶠ q : ℝ in atTop, ∀ N z s j : ℝ,
      q^10 ≤ N → N ≤ q^11 →
      0 ≤ z → z ≤ 2*q^κ → 0 ≤ s → s ≤ q^κ →
      0 ≤ j → j ≤ 8*Real.log q →
      z*(6*q^9+j*A*N^(1-δ))*s ≤ N/Real.log N := by
  have hlim := mellinSparseBudget_tendsto A hδ hκ hκδ
  filter_upwards [eventually_ge_atTop (2:ℝ), hlim.eventually (eventually_lt_nhds zero_lt_one)] with q hq hb
  intro N z s j hNlo hNhi hz hzq hs hsq hj hjq
  have hN1 : 1 < N := (one_lt_pow₀ (by linarith : 1 < q) (by norm_num : 10 ≠ 0)).trans_le hNlo
  have hratio := (mellin_sieve_remainder_ratio hq hA hδ hNlo hNhi hz hzq hs hsq hj hjq).trans hb.le
  apply (le_div_iff₀ (Real.log_pos hN1)).mpr
  apply (div_le_one (by linarith : 0 < N)).mp
  convert hratio using 1; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinSieveLevel.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

lemma mellin_small_sieve_level {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∀ᶠ q : ℝ in atTop,
      2 ≤ ⌊q^κ⌋₊ ∧ (⌊q^κ⌋₊ : ℝ) ≤ q ∧
      ((⌊q^κ⌋₊+1:ℕ):ℝ) ≤ 2*q^κ ∧
      (κ/2)*Real.log q ≤ Real.log (⌊q^κ⌋₊ : ℝ) := by
  have hp := (tendsto_rpow_atTop (show 0 < κ/2 by positivity)).eventually_ge_atTop 2
  filter_upwards [eventually_gt_atTop (1:ℝ),hp] with q hq hpow
  have hq0 : 0 < q := by linarith
  have he : (q^(κ/2))^2 = q^κ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq0.le]
    congr 1
    ring
  have hfloor : q^(κ/2) ≤ (⌊q^κ⌋₊ : ℝ) := by
    have hh := Nat.lt_floor_add_one (q^κ)
    nlinarith [sq_nonneg (q^(κ/2)-1)]
  have hfloor2 : 2 ≤ ⌊q^κ⌋₊ := by exact_mod_cast hpow.trans hfloor
  have hle := Nat.floor_le (Real.rpow_nonneg hq0.le κ)
  refine ⟨hfloor2, hle.trans ?_, ?_, ?_⟩
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq.le hκ1
  · push_cast
    have hp1 : 1 ≤ q^κ := by
      rw [← he]
      nlinarith
    linarith
  · have hh := Real.log_le_log (Real.rpow_pos_of_pos hq0 _) hfloor
    rwa [Real.log_rpow hq0] at hh

lemma mellin_sieve_level_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun q : ℝ => (⌊q^κ⌋₊ : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hκ))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SparsePrimeMellin.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology Classical


theorem sparse_prime_mellin_sampling (B : ℝ) (hB : 1 ≤ B) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ᶠ q : ℕ in atTop, ∀ (N : ℝ) (Q : Finset ℕ) (S : Finset ℝ),
      (q:ℝ)^10 ≤ N → N ≤ (q:ℝ)^11 →
      (∀ p ∈ Q, p.Prime ∧ N ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*N) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) →
      (∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ (q:ℝ)^B) →
      (S.card:ℝ) ≤ (q:ℝ)^κ →
      ∀ a : ℕ → ℂ,
      (∑ t ∈ S, ‖mrtExponentialPolynomial Q a (fun n => -Real.log (n:ℝ)) t‖^2) ≤
        C*N/Real.log N * ∑ p ∈ Q, ‖a p‖^2 := by
  obtain ⟨C,A,δ,V,hC,hA,hδ,hδ1,hbound⟩ := mellin_prime_sampling_arithmetic B hB
  obtain ⟨D,hD,hprod⟩ := prime_survival_eventually_le
  let κ : ℝ := min (1/8) δ
  have hκ : 0 < κ := lt_min (by norm_num) hδ
  have hκ8 : κ ≤ 1/8 := min_le_left _ _
  have hκδ : κ ≤ δ := min_le_right _ _
  have hκ1 : κ ≤ 1 := hκ8.trans (by norm_num)
  let E : ℝ := 8*(32*C*(22*D/κ)+1)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨E,κ,hE,hκ,?_⟩
  have hlevel := tendsto_natCast_atTop_atTop.eventually (mellin_small_sieve_level hκ hκ1)
  have herr := tendsto_natCast_atTop_atTop.eventually
    (mellin_sieve_remainder_absorption A hA.le hδ hκ8 hκδ)
  have hp := ((mellin_sieve_level_tendsto hκ).comp tendsto_natCast_atTop_atTop).eventually hprod
  have hv := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop V
  filter_upwards [eventually_ge_atTop 16,hlevel,herr,hp,hv] with q hq hlevel herr hp hv
  simp only [Function.comp_apply, Real.rpow_ofNat] at hv
  simp only [Function.comp_apply, Nat.floor_natCast] at hp
  intro N Q S hNlo hNhi hQ hsep hdiam hcard a
  let Z := ⌊(q:ℝ)^κ⌋₊
  let P := (Icc 2 Z).filter Nat.Prime
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hq0 : (0:ℝ) < q := by linarith
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hN1 : 1 < N := (one_lt_pow₀ (by linarith : (1:ℝ) < q) (by norm_num : 10 ≠ 0)).trans_le hNlo
  have hN0 : 0 < N := by linarith
  have hZ : 2 ≤ Z := hlevel.1
  have hZq : Z ≤ q := by exact_mod_cast hlevel.2.1
  have hP : ∀ p ∈ P, p.Prime ∧ p ≤ Z := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2, (mem_Icc.mp (mem_filter.mp hp).1).2⟩
  have hQN : ∀ p ∈ Q, p.Prime ∧ Z < p ∧ N ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*N := by
    intro p hp
    have hpow : (q:ℝ) < (q:ℝ)^10 := by
      have hh := pow_le_pow_right₀ hq1 (show 2 ≤ 10 by norm_num)
      nlinarith
    have hZp : (Z:ℝ) < p := hlevel.2.1.trans_lt (hpow.trans_le (hNlo.trans (hQ p hp).2.1))
    exact ⟨(hQ p hp).1, by exact_mod_cast hZp, (hQ p hp).2⟩
  have hs := hbound q Z P Q N S hq hZ hZq hv hNlo hNhi hP hQN hsep hdiam a
  have herror := herr N (↑(Z+1)) S.card (↑(Nat.log 2 (q^3)+1)) hNlo hNhi
    (by positivity) hlevel.2.2.1 (by positivity) hcard (by positivity)
    (mellin_dyadic_count_le (by omega))
  have hlogZ : (κ/22)*Real.log N ≤ Real.log (Z:ℝ) := by
    have hl := Real.log_le_log hN0 hNhi
    rw [Real.log_pow] at hl
    have hzlog : (κ/2)*Real.log (q:ℝ) ≤ Real.log (Z:ℝ) := hlevel.2.2.2
    norm_num only [Nat.cast_ofNat] at hl
    nlinarith
  have hlogZ0 : 0 < Real.log (Z:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hlogN0 := Real.log_pos hN1
  have hPbound : (∏ p ∈ P, (1-1/(p:ℝ))) ≤ (22*D/κ)/Real.log N := by
    have hp' : (∏ p ∈ P, (1-1/(p:ℝ))) ≤ D/Real.log (Z:ℝ) := by
      simpa only [Nat.floor_natCast] using hp
    apply hp'.trans
    apply (div_le_div_iff₀ hlogZ0 hlogN0).mpr
    have hh := mul_le_mul_of_nonneg_left hlogZ (show 0 ≤ 22*D/κ by positivity)
    have he : (22*D/κ)*((κ/22)*Real.log N) = D*Real.log N := by field_simp
    rw [he] at hh
    exact hh
  apply hs.trans
  have hmain : 32*C*N*(∏ p ∈ P, (1-1/(p:ℝ))) ≤ 32*C*(22*D/κ)*(N/Real.log N) := by
    apply (mul_le_mul_of_nonneg_left hPbound (by positivity : 0 ≤ 32*C*N)).trans_eq
    ring
  have htotal : 8*(32*C*N*(∏ p ∈ P, (1-1/(p:ℝ))) + (Z+1:ℕ)*
      (6*(q:ℝ)^9+(Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ))*S.card) ≤ E*N/Real.log N := by
    dsimp only [E]
    calc
      _ ≤ 8*(32*C*(22*D/κ)*(N/Real.log N)+N/Real.log N) :=
        mul_le_mul_of_nonneg_left (add_le_add hmain herror) (by norm_num)
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_right htotal (sum_nonneg (fun _ _ => sq_nonneg _))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterFrequencyScales.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

theorem character_frequency_scales {B : ℝ} (hB : 2 ≤ B) (U₀ : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∃ N K : ℕ,
      1 ≤ N ∧ U₀ ≤ (N:ℝ) ∧ (N:ℝ) ≤ T ∧
      Real.log N ≤ Real.log 2 + (1/B)*Real.log T ∧
      T ≤ (2:ℝ)^K*(N:ℝ) ∧ (2:ℝ)^K*(N:ℝ) ≤ 2*T ∧
      ((2:ℝ)^K*(N:ℝ))^(1/2:ℝ) ≤ T/(2*Real.pi) ∧
      T/(2*Real.pi) ≤ (N:ℝ)^B := by
  have hB0 : 0 < B := by linarith
  have hε : 0 < 1/B := one_div_pos.mpr hB0
  have hε1 : 1/B < 1 := (div_lt_one hB0).mpr (by linarith)
  have hpower := (tendsto_rpow_atTop hε).eventually_ge_atTop U₀
  have hgap := (tendsto_rpow_atTop (show 0 < 1-1/B by linarith)).eventually_ge_atTop 2
  filter_upwards [hpower,hgap,eventually_ge_atTop (max 1 (8*Real.pi^2))] with T hp hg hT
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hx : 1 ≤ T^(1/B) := Real.one_le_rpow hT1 hε.le
  let N : ℕ := ⌈T^(1/B)⌉₊
  have hNl : T^(1/B) ≤ (N:ℝ) := Nat.le_ceil _
  have hNu : (N:ℝ) ≤ 2*T^(1/B) := by
    have hh := Nat.ceil_lt_add_one (Real.rpow_nonneg hT0.le (1/B))
    dsimp [N]
    linarith
  have hpow : T^(1/B)*T^(1-1/B) = T := by
    rw [←Real.rpow_add hT0]
    simp
  have hNT : (N:ℝ) ≤ T := hNu.trans (by nlinarith [Real.rpow_pos_of_pos hT0 (1/B)])
  have hN0 : (0:ℝ) < N := lt_of_lt_of_le (by positivity : 0 < T^(1/B)) hNl
  have hN1 : 1 ≤ N := by exact_mod_cast hx.trans hNl
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hN0).mpr hNT) (by norm_num : (1:ℝ) < 2)
  have hcap : (2:ℝ)^(k+1)*(N:ℝ) ≤ 2*T := by
    rw [pow_succ]
    have hh := (le_div_iff₀ hN0).mp hk
    linarith
  have hcover : T ≤ (2:ℝ)^(k+1)*(N:ℝ) := ((div_lt_iff₀ hN0).mp hk').le
  refine ⟨N,k+1,hN1,hp.trans hNl,hNT,?_,hcover,hcap,?_,?_⟩
  · calc
      Real.log N ≤ Real.log (2*T^(1/B)) := Real.log_le_log hN0 hNu
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hT0]
  · rw [←Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hlarge : 8*Real.pi^2 ≤ T := (le_max_right _ _).trans hT
    have hsq : 2*T ≤ (T/(2*Real.pi))^2 := by
      have hpi := Real.pi_pos
      rw [div_pow]
      apply (le_div_iff₀ (sq_pos_of_pos (show 0 < 2*Real.pi by positivity))).mpr
      nlinarith [mul_nonneg hT0.le (sub_nonneg.mpr hlarge)]
    exact hcap.trans hsq
  · calc
      T/(2*Real.pi) ≤ T := div_le_self hT0.le (by nlinarith [Real.pi_gt_three])
      _ = (T^(1/B))^B := by rw [←Real.rpow_mul hT0.le, one_div_mul_cancel hB0.ne', Real.rpow_one]
      _ ≤ (N:ℝ)^B := Real.rpow_le_rpow (by positivity) hNl hB0.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterLogarithmicBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter Finset
open scoped Topology

theorem character_LFunction_logarithmic_bound {B : ℝ} (hB : 2 ≤ B)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ t σ : ℝ,
      |t| = T → 1 ≤ σ → σ ≤ 2 →
      ‖χ.LFunction ((σ:ℂ)+(t:ℂ)*I)‖ ≤ (1/B)*Real.log T+C := by
  obtain ⟨A,δ,U₀,hA,hδ,hU₀,hmid⟩ := character_middle_sum_bound B (by linarith)
  have hden : 0 < 1-(2:ℝ)^(-δ) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  let C : ℝ := 1+Real.log 2+4*((q:ℝ)+1)+((q:ℝ)*A)/(1-(2:ℝ)^(-δ))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [character_frequency_scales hB U₀] with T hscale
  intro t σ ht hσ hσ2
  obtain ⟨N,K,hN,hNU,hNT,hlog,hcover,hcap,hlo,hhi⟩ := hscale
  let M : ℕ := 2^K*N
  have hNM : N ≤ M := by
    dsimp [M]
    nlinarith [one_le_pow₀ (by norm_num : (1:ℕ) ≤ 2) (n := K)]
  have hM : 1 ≤ M := hN.trans hNM
  have hMR : (M:ℝ) = (2:ℝ)^K*(N:ℝ) := by simp [M]
  have hMI : (M:ℤ) = (2:ℤ)^K*(N:ℤ) := by simp [M]
  have hN0 : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hfreq : |t/(2*Real.pi)| = T/(2*Real.pi) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi),ht]
  have hsre : ((σ:ℂ)+(t:ℂ)*I).re = σ := by simp
  have hsim : ((σ:ℂ)+(t:ℂ)*I).im = t := by simp
  have htail := character_LFunction_cutoff_bound χ hχ ((σ:ℂ)+(t:ℂ)*I)
    (by simpa only [hsre] using hσ) (by simpa only [hsre] using hσ2) M hM
    (by simpa only [hsim,ht,hMR] using hcover)
  have hmiddle := hmid q χ σ t (N:ℤ) K (by exact_mod_cast hNU) hσ
    (by simpa only [Int.cast_natCast,hfreq] using hlo)
    (by simpa only [Int.cast_natCast,hfreq] using hhi)
  have hpow : (N:ℝ)^(-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hN) (by linarith)
  have hmiddle' : ‖∑ n ∈ Ioc (N:ℤ) (M:ℤ),
      χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤ ((q:ℝ)*A)/(1-(2:ℝ)^(-δ)) := by
    rw [hMI]
    exact hmiddle.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hpow) hden.le)
  let f : ℤ → ℂ := fun n => χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))
  have hsplit : (∑ n ∈ Icc 1 N, χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))+
      (∑ n ∈ Ioc (N:ℤ) (M:ℤ), f n) =
      ∑ n ∈ Icc 1 M, χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)) := by
    have hh := sum_int_Ioc_consecutive f (a := 0) (b := N) (c := M)
      (by exact_mod_cast (Nat.zero_le N)) (by exact_mod_cast hNM)
    rw [int_Ioc_eq_Icc_succ 0, int_Ioc_eq_Icc_succ 0] at hh
    simp only [zero_add] at hh
    have heN := sum_nat_Icc_int_cast f 1 N
    have heM := sum_nat_Icc_int_cast f 1 M
    simp only [Nat.cast_one] at heN heM
    rw [←heN,←heM] at hh
    simpa [f] using hh
  have hhead := character_LFunction_head_bound χ ((σ:ℂ)+(t:ℂ)*I)
    (by simpa only [hsre] using hσ) N
  have hfull := norm_add_le
    (χ.LFunction ((σ:ℂ)+(t:ℂ)*I)-∑ n ∈ Icc 1 M, χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
    (∑ n ∈ Icc 1 M, χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
  rw [sub_add_cancel] at hfull
  have htail' : ‖χ.LFunction ((σ:ℂ)+(t:ℂ)*I) -
      ((∑ n ∈ Icc 1 N, χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))) +
      ∑ n ∈ Ioc (N:ℤ) (M:ℤ), f n)‖ ≤ 4*((q:ℝ)+1) := by
    rw [hsplit]
    exact htail
  rw [←hsplit] at hfull
  have hsum := norm_add_le
    (∑ n ∈ Icc 1 N, χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
    (∑ n ∈ Ioc (N:ℤ) (M:ℤ), f n)
  change ‖∑ n ∈ Ioc (N:ℤ) (M:ℤ), f n‖ ≤ _ at hmiddle'
  dsimp only [C]
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/FairLaplaceFeature.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def primeLaplaceFeature (Q : Finset ℕ) (B v : ℝ) (x : Q → Bool) : ℝ :=
  ∏ p : Q, if x p then (1+(p.val : ℝ)^(-v/B))/2 else 1

theorem retainedPrimeProduct_rpow (Q : Finset ℕ)
    (r : ℝ) (y : Q → Bool) :
    (retainedPrimeProduct Q y : ℝ)^r = ∏ p : Q, if y p then (p.val : ℝ)^r else 1 := by
  unfold retainedPrimeProduct
  push_cast
  rw [← Real.finsetProd_rpow]
  · apply prod_congr rfl
    intro p _
    cases y p <;> simp
  · intro p _
    cases y p <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · norm_num
    · exact Nat.cast_nonneg _

theorem fairSplitAverage_laplace (Q : Finset ℕ)
    (B v : ℝ) (x : Q → Bool) :
    fairSplitAverage x (fun y => (retainedPrimeProduct Q y : ℝ)^(-v/B)) =
      primeLaplaceFeature Q B v x := by
  unfold fairSplitAverage
  simp_rw [retainedPrimeProduct_rpow Q]
  rw [show fairRetentionMass x = finiteProductMass (fun p => fairRetentionBitMass (x p)) from rfl,
    finiteProductMass_product_expectation (fun p => fairRetentionBitMass (x p))
      (fun p b => if b then (p.val : ℝ)^(-v/B) else 1)]
  unfold primeLaplaceFeature
  apply prod_congr rfl
  intro p _
  cases x p
  · simp [fairRetentionBitMass]
  · simp [fairRetentionBitMass,bernoulliBitMass]
    ring

theorem primeLaplaceFeature_at_integer (Q : Finset ℕ) (B v : ℝ) {n : ℕ} (hn : n ≠ 0) :
    primeLaplaceFeature Q B v (fun p => decide (p.val ∣ n)) =
      finitePrimeWeight Q (fun p => (1+(p : ℝ)^(-v/B))/2) n := by
  simp only [finitePrimeWeight,ArithmeticFunction.coe_mk,hn,ite_false,primeLaplaceFeature,
    decide_eq_true_eq]
  exact prod_coe_sort Q (fun p => if p ∣ n then (1+(p : ℝ)^(-v/B))/2 else 1)

theorem primeLaplaceWeight_bounds {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    {B v : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v) (p : ℕ) (hp : p ∈ Q) :
    0 ≤ (1+(p : ℝ)^(-v/B))/2 ∧ (1+(p : ℝ)^(-v/B))/2 ≤ 1 := by
  have hpow : (p : ℝ)^(-v/B) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (hQ p hp).one_lt.le)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hB)
  exact ⟨by positivity,by linarith⟩

theorem fairSplitAverage_laplace_sum (Q : Finset ℕ)
    (B : ℝ) (V : Finset ℕ) (a : ℕ → ℝ) (x : Q → Bool) :
    fairSplitAverage x (fun y => ∑ v ∈ V, a v*(retainedPrimeProduct Q y : ℝ)^(-(v : ℝ)/B)) =
      ∑ v ∈ V, a v*primeLaplaceFeature Q B v x := by
  unfold fairSplitAverage
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← fairSplitAverage_laplace Q B v x]
  unfold fairSplitAverage
  simp only [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/PolynomialLaplaceFeature.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem polynomial_log_expansion (P : Polynomial ℝ) {r : ℝ} (hr : 0 < r) (B : ℝ) :
    P.eval (Real.exp (-(Real.log r/B))) =
      ∑ v ∈ range (P.natDegree+1), P.coeff v*r^(-(v : ℝ)/B) := by
  rw [Polynomial.eval_eq_sum_range]
  apply sum_congr rfl
  intro v _
  rw [← Real.exp_nat_mul,Real.rpow_def_of_pos hr]
  congr 2
  ring

theorem fairSplitAverage_polynomial (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (P : Polynomial ℝ) (B : ℝ) (x : Q → Bool) :
    fairSplitAverage x (fun y =>
      P.eval (Real.exp (-(Real.log (retainedPrimeProduct Q y)/B)))) =
      ∑ v ∈ range (P.natDegree+1), P.coeff v*primeLaplaceFeature Q B v x := by
  have he (y : Q → Bool) := polynomial_log_expansion P
    (by exact_mod_cast retainedPrimeProduct_pos Q hQ y : (0 : ℝ) < (retainedPrimeProduct Q y : ℝ)) B
  simp_rw [he]
  exact fairSplitAverage_laplace_sum Q B _ _ x

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ZetaCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Finset LargePrimeGaps

lemma regularSeries_constant_eq {s : ℂ} (hs : 1 < s.re) :
    regularSeries (positiveCoefficients (fun _ => 1)) 1 s =
      riemannZeta s - 1 / (s - 1) := by
  rw [regularSeries_eq_LSeries_sub
    (positiveCoefficients_norm_le (by intro n; simp)) (by norm_num : (0 : ℝ) ≤ 1)
    (fun t ht => discrepancy_constant_bound ht.le) hs,
    LSeries_positiveCoefficients]
  change LSeries (1 : ℕ → ℂ) s - 1 / (s - 1) = _
  rw [LSeries_one_eq_riemannZeta hs]

lemma zeta_cutoff_bound {s : ℂ} (hs : 1 < s.re) (hs2 : s.re ≤ 2)
    {N : ℕ} (hN : 1 ≤ N) (htlo : 1 ≤ |s.im|) (hthi : |s.im| ≤ N) :
    ‖riemannZeta s - ∑ n ∈ Icc 1 N, (n : ℂ)^(-s)‖ ≤ 5 := by
  have hs0 : 0 < s.re := by linarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hsne : s - 1 ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [sub_re, one_re, zero_re] at hr
    linarith
  let A := seriesDiscrepancy (positiveCoefficients (fun _ => 1)) 1
  have he := regularSeries_cutoff (positiveCoefficients_zero (fun _ => 1))
    (D := 1) (by norm_num) (fun t ht => discrepancy_constant_bound ht.le) hN hs0
  rw [regularSeries_constant_eq hs] at he
  have hp : (∑ n ∈ Icc 1 N, positiveCoefficients (fun _ => 1) n * (n : ℂ)^(-s)) =
      ∑ n ∈ Icc 1 N, (n : ℂ)^(-s) := by
    apply sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    simp [positiveCoefficients, hn0]
  rw [hp, one_mul] at he
  have hi : (1 / (s - 1) : ℂ) - (∫ t in (1 : ℝ)..N, (t : ℂ)^(-s)) =
      (N : ℂ)^(1-s)/(s-1) := by
    have hc := cpow_sub_eq_mul_intervalIntegral hNR s
    simp only [Complex.ofReal_natCast] at hc
    apply (eq_div_iff hsne).mpr
    calc
      _ = 1 + (1-s)*(∫ t in (1 : ℝ)..N, (t : ℂ)^(-s)) := by field_simp; ring
      _ = _ := by rw [←hc]; ring
  have herr : riemannZeta s - ∑ n ∈ Icc 1 N, (n : ℂ)^(-s) =
      -(A N * (N : ℂ)^(-s)) + s * discrepancyTail A N s + (N : ℂ)^(1-s)/(s-1) := by
    dsimp [A]
    rw [←hi]
    linear_combination he
  have hpow : (N : ℝ)^(-s.re) ≤ (N : ℝ)⁻¹ := by
    simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hNR
      (show -s.re ≤ -1 by linarith)
  have htail : ‖discrepancyTail A N s‖ ≤ (N : ℝ)⁻¹ := by
    have hh := discrepancyTail_norm_le hN0 (by norm_num : (0 : ℝ) ≤ 1)
      (measurable_seriesDiscrepancy _ (1 : ℂ))
      (fun t (ht : (N : ℝ) < t) => discrepancy_constant_bound (hNR.trans ht.le)) hs0
    apply hh.trans
    simp only [one_mul]
    exact (div_le_self (by positivity) hs.le).trans hpow
  have hc : ‖A N * (N : ℂ)^(-s)‖ ≤ (N : ℝ)⁻¹ := by
    rw [norm_mul, show (N : ℂ) = ((N : ℝ) : ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos hN0, neg_re]
    exact (mul_le_of_le_one_left (by positivity) (discrepancy_constant_bound hNR)).trans hpow
  have hnorm : ‖s‖ ≤ 2 + (N : ℝ) := by
    have hh := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs0] at hh
    linarith
  have hpole : ‖(N : ℂ)^(1-s)/(s-1)‖ ≤ 1 := by
    rw [norm_div, show (N : ℂ) = ((N : ℝ) : ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos hN0]
    apply (div_le_one (norm_pos_iff.mpr hsne)).mpr
    have hnum : (N : ℝ)^((1-s).re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hNR (by simp only [sub_re, one_re]; linarith)
    have him : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s-1)
    linarith
  rw [herr]
  calc
    _ ≤ (‖A N * (N : ℂ)^(-s)‖ + ‖s‖ * ‖discrepancyTail A N s‖) +
        ‖(N : ℂ)^(1-s)/(s-1)‖ := by
      simpa only [norm_neg, norm_mul] using
        (norm_add_le (-(A N * (N : ℂ)^(-s)) + s * discrepancyTail A N s)
          ((N : ℂ)^(1-s)/(s-1))).trans
          (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (N : ℝ)⁻¹ + (2 + (N : ℝ)) * (N : ℝ)⁻¹ + 1 :=
      (add_le_add) (add_le_add hc (mul_le_mul hnorm htail (norm_nonneg _) (by positivity))) hpole
    _ ≤ 5 := by
      have hNi : (N : ℝ)*(N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN0.ne'
      have hile : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNR
      nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ZetaLogFrequency.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Complex

lemma zeta_log_frequency_norm {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, Real.exp 1 ≤ X → ∀ t : ℝ,
      1 ≤ |t| → |t| ≤ (Real.log X)^A →
      ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤
        K*(Real.log X)^(1/4:ℝ) := by
  let ε : ℝ := 1/(8*(A+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1/2 := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity : 0<8*(A+1))).mpr
    linarith
  have hAε : A*(2*ε) ≤ (1/4:ℝ) := by
    dsimp [ε]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    have he : A*(2*(1/(8*(A+1))))*4 = A/(A+1) := by
      field_simp
      ring
    rw [he]
    exact (div_le_one (by positivity : 0<A+1)).mpr (by linarith)
  obtain ⟨K,hK,hbound⟩ := LargePrimeGaps.regularSeries_norm_small_power hε hε1
  refine ⟨(K+1)*(10:ℝ)^(2*ε),by positivity,?_⟩
  intro X hX t htlo ht
  have hlog1 : 1 ≤ Real.log X := by
    simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hlog : 0 < Real.log X := by linarith
  have hp : 1 ≤ (Real.log X)^A := Real.one_le_rpow hlog1 hA
  have hσ : 0 < 1+1/Real.log X := by positivity
  have hσ2 : 1+1/Real.log X ≤ 2 := by
    have h := (div_le_one hlog).mpr hlog1
    linarith
  have hs : 1-ε ≤ (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re := by
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
    linarith [one_div_pos.mpr hlog]
  have hnorm : ‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2 ≤ 5*(Real.log X)^A := by
    have h := norm_add_le (((1+1/Real.log X:ℝ):ℂ)) ((t:ℂ)*I)
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hσ,Complex.norm_real,Real.norm_eq_abs] at h
    linarith
  have hs1 : 1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re := by
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
      mul_zero, sub_zero, zero_mul, add_zero]
    linarith [one_div_pos.mpr hlog]
  have hreg := hbound (LargePrimeGaps.positiveCoefficients (fun _ => 1)) 1 1
    (LargePrimeGaps.positiveCoefficients_zero _)
    (LargePrimeGaps.positiveCoefficients_norm_le (by intro n; simp))
    (by simp) (by norm_num) (fun u hu => LargePrimeGaps.discrepancy_constant_bound hu)
    (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I) hs
  have hpole : ‖(1 : ℂ) / ((((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)-1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have hh := Complex.abs_im_le_norm ((((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)-1)
    have hn : 1 ≤ ‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)-1‖ :=
      htlo.trans (by simpa using hh)
    exact (div_le_one (lt_of_lt_of_le zero_lt_one hn)).mpr hn
  have hpower : 1 ≤ (2*(‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2))^(2*ε) :=
    Real.one_le_rpow (by nlinarith [norm_nonneg (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)])
      (by positivity)
  have hzeta : ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤
      (K+1)*(2*(‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2))^(2*ε) := by
    have he := regularSeries_constant_eq hs1
    have htri := norm_add_le
      (LargePrimeGaps.regularSeries (LargePrimeGaps.positiveCoefficients (fun _ => 1)) 1
        (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I))
      (1 / ((((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)-1))
    rw [he, sub_add_cancel] at htri
    norm_num only [one_add_one_eq_two] at hreg
    rw [he] at hreg
    nlinarith
  calc
    _ ≤ (K+1)*(2*(‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2))^(2*ε) := hzeta
    _ ≤ (K+1)*((10:ℝ)*(Real.log X)^A)^(2*ε) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      linarith
    _ = ((K+1)*(10:ℝ)^(2*ε))*(Real.log X)^(A*(2*ε)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hlog.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlog1 hAε) (by positivity)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ZetaLogarithmicBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter Finset
open scoped Topology

theorem zeta_logarithmic_bound {B : ℝ} (hB : 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ t σ : ℝ,
      |t| = T → 1 < σ → σ ≤ 2 →
      ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I)‖ ≤ (1/B)*Real.log T+C := by
  obtain ⟨A,δ,U₀,hA,hδ,hU₀,hmid⟩ := character_middle_sum_bound B (by linarith)
  have hden : 0 < 1-(2:ℝ)^(-δ) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  let C : ℝ := 1+Real.log 2+5+A/(1-(2:ℝ)^(-δ))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  let χ : DirichletCharacter ℂ 1 := 1
  filter_upwards [character_frequency_scales hB U₀, eventually_ge_atTop (1 : ℝ)] with T hscale hT
  intro t σ ht hσ hσ2
  obtain ⟨N,K,hN,hNU,hNT,hlog,hcover,hcap,hlo,hhi⟩ := hscale
  let M : ℕ := 2^K*N
  have hNM : N ≤ M := by
    dsimp [M]
    nlinarith [one_le_pow₀ (by norm_num : (1:ℕ) ≤ 2) (n := K)]
  have hM : 1 ≤ M := hN.trans hNM
  have hMR : (M:ℝ) = (2:ℝ)^K*(N:ℝ) := by simp [M]
  have hMI : (M:ℤ) = (2:ℤ)^K*(N:ℤ) := by simp [M]
  have hN0 : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hfreq : |t/(2*Real.pi)| = T/(2*Real.pi) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi),ht]
  have hsre : ((σ:ℂ)+(t:ℂ)*I).re = σ := by simp
  have hsim : ((σ:ℂ)+(t:ℂ)*I).im = t := by simp
  have htail₀ := zeta_cutoff_bound (s := (σ:ℂ)+(t:ℂ)*I)
    (by simpa only [hsre] using hσ) (by simpa only [hsre] using hσ2) hM
    (by simpa only [hsim, ht] using hT)
    (by simpa only [hsim,ht,hMR] using hcover)
  have hχn (n : ZMod 1) : χ n = 1 := by
    rw [show n = 1 from Subsingleton.elim _ _]; exact map_one χ
  have htail : ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I) -
      ∑ n ∈ Icc 1 M, χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤ 5 := by
    simpa only [hχn, one_mul] using htail₀
  have hmiddle := hmid 1 χ σ t (N:ℤ) K (by exact_mod_cast hNU) hσ.le
    (by simpa only [Int.cast_natCast,hfreq] using hlo)
    (by simpa only [Int.cast_natCast,hfreq] using hhi)
  have hpow : (N:ℝ)^(-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hN) (by linarith)
  have hmiddle' : ‖∑ n ∈ Ioc (N:ℤ) (M:ℤ),
      χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤ A/(1-(2:ℝ)^(-δ)) := by
    rw [hMI]
    have hm : ‖∑ n ∈ Ioc (N:ℤ) ((2:ℤ)^K*(N:ℤ)),
        χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤ A*(N:ℝ)^(-δ)/(1-(2:ℝ)^(-δ)) := by
      simpa only [Nat.cast_one, Int.cast_natCast, one_mul] using hmiddle
    exact hm.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hpow) hden.le)
  let f : ℤ → ℂ := fun n => χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))
  have hsplit : (∑ n ∈ Icc 1 N, χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))+
      (∑ n ∈ Ioc (N:ℤ) (M:ℤ), f n) =
      ∑ n ∈ Icc 1 M, χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)) := by
    have hh := sum_int_Ioc_consecutive f (a := 0) (b := N) (c := M)
      (by exact_mod_cast (Nat.zero_le N)) (by exact_mod_cast hNM)
    rw [int_Ioc_eq_Icc_succ 0, int_Ioc_eq_Icc_succ 0] at hh
    simp only [zero_add] at hh
    have heN := sum_nat_Icc_int_cast f 1 N
    have heM := sum_nat_Icc_int_cast f 1 M
    simp only [Nat.cast_one] at heN heM
    rw [←heN,←heM] at hh
    simpa [f] using hh
  have hhead := character_LFunction_head_bound χ ((σ:ℂ)+(t:ℂ)*I)
    (by simpa only [hsre] using hσ.le) N
  have hfull := norm_add_le
    (riemannZeta ((σ:ℂ)+(t:ℂ)*I)-∑ n ∈ Icc 1 M, χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
    (∑ n ∈ Icc 1 M, χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
  rw [sub_add_cancel] at hfull
  have htail' : ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I) -
      ((∑ n ∈ Icc 1 N, χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))) +
      ∑ n ∈ Ioc (N:ℤ) (M:ℤ), f n)‖ ≤ 5 := by
    rw [hsplit]
    exact htail
  rw [←hsplit] at hfull
  have hsum := norm_add_le
    (∑ n ∈ Icc 1 N, χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
    (∑ n ∈ Ioc (N:ℤ) (M:ℤ), f n)
  change ‖∑ n ∈ Ioc (N:ℤ) (M:ℤ), f n‖ ≤ _ at hmiddle'
  dsimp only [C]
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ZetaUniformSublog.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter
open scoped Topology

theorem zeta_uniform_sublog {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ 2*X →
      ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ η*Real.log X := by
  let B : ℝ := 2+4/η
  have hB : 2 ≤ B := by dsimp [B]; linarith [div_pos (show (0:ℝ) < 4 by norm_num) hη]
  have hB0 : 0 < B := by linarith
  have hBcoef : 1/B ≤ η/4 := by
    apply (div_le_iff₀ hB0).mpr
    have he : (η/4)*B = η/2+1 := by dsimp [B]; field_simp; ring
    rw [he]
    linarith
  obtain ⟨C,hC,hlarge⟩ := zeta_logarithmic_bound hB
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hlarge
  obtain ⟨K,hK,hsmall⟩ := zeta_log_frequency_norm (show (0:ℝ) ≤ 1 by norm_num)
  have hlog := Real.tendsto_log_atTop
  have hpower := (tendsto_rpow_atTop (show (0:ℝ) < 3/4 by norm_num)).comp hlog
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (2 : ℝ),hlog.eventually_ge_atTop T₀,
    hlog.eventually_ge_atTop (2*C/η),hpower.eventually_ge_atTop (K/η)]
    with X hX hX2 hXT hXC hXK
  intro t htlo ht
  have hlog1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hlog0 : 0 < Real.log X := by linarith
  have hσ1 : 1 < 1+1/Real.log X := by linarith [one_div_pos.mpr hlog0]
  have hσ2 : 1+1/Real.log X ≤ 2 := by
    have hh := (div_le_one hlog0).mpr hlog1
    linarith
  by_cases htlog : |t| ≤ Real.log X
  · have hb := hsmall X hX t htlo (by simpa using htlog)
    have hKbound : K ≤ η*(Real.log X)^(3/4:ℝ) := by
      simpa only [Function.comp_def, mul_comm] using (div_le_iff₀ hη).mp hXK
    have he : (Real.log X)^(3/4:ℝ)*(Real.log X)^(1/4:ℝ) = Real.log X := by
      rw [←Real.rpow_add hlog0]
      norm_num
    exact hb.trans (by
      calc
        _ ≤ (η*(Real.log X)^(3/4:ℝ))*(Real.log X)^(1/4:ℝ) :=
          mul_le_mul_of_nonneg_right hKbound (by positivity)
        _ = _ := by rw [mul_assoc,he])
  · have ht0 : 0 < |t| := hlog0.trans (lt_of_not_ge htlog)
    have hb := hT₀ |t| (hXT.trans (lt_of_not_ge htlog).le) t (1+1/Real.log X) rfl hσ1 hσ2
    have hCbound : C ≤ (η/2)*Real.log X := by
      have hh := (div_le_iff₀ hη).mp hXC
      nlinarith
    have hlt₀ := Real.log_le_log ht0 ht
    have hlt : Real.log |t| ≤ 2*Real.log X := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : X ≠ 0)] at hlt₀
      have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX2
      linarith
    calc
      _ ≤ (1/B)*Real.log |t|+C := hb
      _ ≤ (1/B)*(2*Real.log X)+C := add_le_add (mul_le_mul_of_nonneg_left hlt (by positivity : 0 ≤ 1/B)) le_rfl
      _ ≤ (η/4)*(2*Real.log X)+(η/2)*Real.log X :=
        (add_le_add) (mul_le_mul_of_nonneg_right hBcoef (by positivity)) hCbound
      _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinPrefixInterval.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Complex

theorem angularMellinPolynomial_le_of_prefix_interval (a : ℕ → ℂ) {X Y T D t : ℝ}
    (hX : 0 < X) (hXY : X ≤ Y) (hY : Y ≤ 4*X) (hT : 0 ≤ T) (hD : 0 ≤ D) (ht : |t| ≤ T)
    (hprefix : ∀ u ∈ Set.Icc X Y, ‖∑ n ∈ Icc 0 ⌊u⌋₊, a n‖ ≤ D) :
    ‖angularMellinPolynomial (Ioc ⌊X⌋₊ ⌊Y⌋₊) a t‖ ≤
      (5 + 3 * T) * D / X := by
  let s : ℂ := 1 + (t : ℂ) * I
  let φ : ℝ → ℂ := fun u => (u : ℂ) ^ (-s)
  let φ' : ℝ → ℂ := fun u => (-s) * (u : ℂ) ^ (-(s + 1))
  have hs : s.re = 1 := by simp [s]
  have hs0 : s ≠ 0 := by intro hh; rw [hh] at hs; simp at hs
  have hsnorm : ‖s‖ ≤ 1 + T := by
    have hh := norm_add_le (1 : ℂ) ((t : ℂ) * I)
    simp only [norm_one, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hh
    exact hh.trans (by linarith)
  have hd (u : ℝ) (hu : u ∈ Set.Icc X Y) : HasDerivAt φ (φ' u) u := by
    have hu0 : 0 < u := hX.trans_le hu.1
    dsimp [φ, φ']
    rw [show -(s + 1) = -s - 1 by ring]
    exact hasDerivAt_ofReal_cpow_const hu0.ne' (neg_ne_zero.mpr hs0)
  have hc : ContinuousOn φ' (Set.Icc X Y) := by
    intro u hu
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (hX.trans_le hu.1).ne'))).continuousWithinAt
  have hv (u : ℝ) (hu : u ∈ Set.Icc X Y) : ‖φ u‖ ≤ 1 / X := by
    have hu0 : 0 < u := hX.trans_le hu.1
    dsimp [φ]
    rw [norm_cpow_eq_rpow_re_of_pos hu0, neg_re, hs]
    simpa only [Real.rpow_neg_one, one_div] using one_div_le_one_div_of_le hX hu.1
  have hv' (u : ℝ) (hu : u ∈ Set.Icc X Y) : ‖φ' u‖ ≤ (1 + T) / X ^ 2 := by
    have hu0 : 0 < u := hX.trans_le hu.1
    have hp : X ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hX.le hu.1 2
    dsimp [φ']
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hu0]
    have he : (-(s + 1)).re = (-2 : ℝ) := by norm_num [hs]
    rw [he]
    have hpow : u ^ (-2 : ℝ) = 1 / u ^ 2 := by
      rw [Real.rpow_neg hu0.le, Real.rpow_two, one_div]
    rw [hpow, one_div, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hsnorm (sq_nonneg u)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hX) hp)
  have hb := complex_partial_summation_bound a φ φ' hX.le hXY hD
    (show 0 ≤ 1 / X by positivity) (show 0 ≤ (1 + T) / X ^ 2 by positivity)
    hd hc hv hv' hprefix
  rw [angularMellinPolynomial_cpow _ _ (by
    intro n hn
    exact (Nat.zero_le ⌊X⌋₊).trans_lt (mem_Ioc.mp hn).1)]
  change ‖∑ n ∈ Ioc ⌊X⌋₊ ⌊Y⌋₊, φ n * a n‖ ≤ _
  apply hb.trans
  calc
    _ ≤ D*(2*(1/X)+(1+T)/X^2*(4*X-X)) := by gcongr
    _ = _ := by field_simp; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/RieszDenominatorBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

theorem rieszDenominator_im_lower_bound (s : ℂ) :
    s.im^2 ≤ ‖s‖*‖s+1‖ := by
  have h1 := Complex.abs_im_le_norm s
  have h2 : |s.im| ≤ ‖s+1‖ := by simpa using Complex.abs_im_le_norm (s+1)
  have h := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  nlinarith [sq_abs s.im]

theorem rieszDenominator_lower_bound {s : ℂ} (hs : 1/2 ≤ s.re) :
    (1+s.im^2)/5 ≤ ‖s‖*‖s+1‖ := by
  have h1 : (1/2:ℝ) ≤ ‖s‖ := hs.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have h2 : (1/2:ℝ) ≤ ‖s+1‖ := by
    have h := Complex.abs_re_le_norm (s+1)
    have hle := le_abs_self (s+1).re
    simp only [Complex.add_re,Complex.one_re] at h hle
    linarith
  have hprod : (1/2:ℝ)*(1/2) ≤ ‖s‖*‖s+1‖ :=
    mul_le_mul h1 h2 (by norm_num) (norm_nonneg _)
  nlinarith [rieszDenominator_im_lower_bound s]

theorem rieszDenominator_inv_bound {s : ℂ} (hs : 1/2 ≤ s.re) :
    1/(‖s‖*‖s+1‖) ≤ 5/(1+s.im^2) := by
  have hp : 0 < (1+s.im^2)/5 := by positivity
  have h := one_div_le_one_div_of_le hp (rieszDenominator_lower_bound hs)
  convert h using 1; field_simp

end JointDickman

end OAI

end
