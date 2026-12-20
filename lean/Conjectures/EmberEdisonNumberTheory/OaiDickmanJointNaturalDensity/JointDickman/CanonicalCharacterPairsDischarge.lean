import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EmpiricalRangeTransfer
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BinDecorrelationDischarge

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/BinCharacterPairs.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem star_binLabel_star {ι : Type*} [Fintype ι] (E : ι → Finset ℕ) (z : ι → ℂ) (n : ℕ) :
    star (binLabel E (fun i => star (z i)) n) = binLabel E z n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [binLabel_apply hn,star_prod,star_pow,star_star]

theorem bin_character_pair_limit
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hM : PrimeReciprocalMertensInput) (hMP : PrimeProductMertensInput)
    (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    {J : ℕ} (hJ : 0 < J) (ν : BinCountState J → ℝ)
    (hν : ∀ r, 0 ≤ ν r) (hνone : ∑ r, ν r = 1)
    (hνmean : ∀ A : ℝ, 0 < A → ∀ r,
      Tendsto (fun x : ℝ => binStateDensity J A x r) atTop (𝓝 (ν r)))
    (χ ψ : AddChar (BinCountState J) ℂ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      binLabel (fun i : Fin (J-1) => primeBin (N : ℝ) J (i.val+1)) (binCharacterNodes χ) n *
      binLabel (fun i : Fin (J-1) => primeBin (N : ℝ) J (i.val+1)) (binCharacterNodes ψ) (n+1))/(N : ℂ))
      atTop (𝓝 ((∑ r, (ν r : ℂ)*χ r)*(∑ r, (ν r : ℂ)*ψ r))) := by
  let μ := binDistributionMean ν (binCharacterNodes ψ)
  have hμ : ‖μ‖ ≤ 1 := binDistributionMean_norm_le_one ν hν hνone _ (binCharacterNodes_norm ψ)
  have hcenter (A : ℝ) (hA : 0 < A) := centeredBinPrefix_tendsto hJ ν hνmean (binCharacterNodes ψ) hA
  have hcor := centeredBinCorrelation_tendsto hMR hMRT hKMT hFord hSD hSW hM hMP hMC
    J hJ (fun i : Fin (J-1) => i.val+1) (fun _ => by omega)
    (fun i => star (binCharacterNodes χ i))
    (fun i => by simpa only [norm_star] using binCharacterNodes_norm χ i)
    hJ (binCharacterNodes ψ) (binCharacterNodes_norm ψ) μ hμ hcenter
  have hfirst := binLabel_prefix_mean hJ ν hνmean (binCharacterNodes χ) (binCharacterNodes_norm χ)
  have hh := hcor.add (hfirst.mul_const μ)
  convert hh using 1
  · funext N
    simp only [centeredBinCorrelation,movingBinLabel,star_binLabel_star]
    rw [div_mul_eq_mul_div,sum_mul,← add_div,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro n _
    ring
  · simp only [zero_add,μ,binCharacter_mean]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CanonicalCharacterPairs.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem canonicalBinVector_zero (J : ℕ) (x : ℝ) : canonicalBinVector J x 0 = 0 := by
  funext i
  apply Fin.ext
  simp [canonicalBinVector,binCount]

theorem canonicalBinVector_one (J : ℕ) (x : ℝ) : canonicalBinVector J x 1 = 0 := by
  funext i
  apply Fin.ext
  simp [canonicalBinVector,binCount]

theorem canonical_character_pair_limit
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hM : PrimeReciprocalMertensInput) (hMP : PrimeProductMertensInput)
    (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    {J : ℕ} (hJ : 0 < J) (ν : BinCountState J → ℝ)
    (hν : ∀ r, 0 ≤ ν r) (hνone : ∑ r, ν r = 1)
    (hνmean : ∀ A : ℝ, 0 < A → ∀ r,
      Tendsto (fun x : ℝ => binStateDensity J A x r) atTop (𝓝 (ν r)))
    (χ ψ : AddChar (BinCountState J) ℂ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      χ (canonicalBinVector J (N : ℝ) n)*ψ (canonicalBinVector J (N : ℝ) (n+1)))/(N : ℂ))
      atTop (𝓝 ((∑ r, (ν r : ℂ)*χ r)*(∑ r, (ν r : ℂ)*ψ r))) := by
  have hl := bin_character_pair_limit hMR hMRT hKMT hFord hSD hSW hM hMP hMC hJ ν hν hνone hνmean χ ψ
  have hsmall := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℂ) (1 : ℂ)
  have hfull := hl.add hsmall
  rw [add_zero] at hfull
  apply hfull.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (canonicalBinVector_val hJ 2),
    eventually_gt_atTop 0] with N hcounts hN
  have hp (n : ℕ) (hn : n ∈ range N) :
      χ (canonicalBinVector J (N : ℝ) n)*ψ (canonicalBinVector J (N : ℝ) (n+1)) =
      binLabel (fun i : Fin (J-1) => primeBin (N : ℝ) J (i.val+1)) (binCharacterNodes χ) n *
        binLabel (fun i : Fin (J-1) => primeBin (N : ℝ) J (i.val+1)) (binCharacterNodes ψ) (n+1)+
      (if n = 0 then (1 : ℂ) else 0) := by
    have hnN := mem_range.mp hn
    by_cases hn0 : n = 0
    · subst n
      simp [canonicalBinVector_zero,canonicalBinVector_one]
    · have hle : (n : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast (by omega : n ≤ 2*N)
      have hle' : (n+1 : ℕ) ≤ 2*N := by have := mem_range.mp hn; omega
      rw [binCharacter_canonical χ hn0 (hcounts n (by omega) hle),
        binCharacter_canonical ψ (by omega) (hcounts (n+1) (by omega) (by exact_mod_cast hle')),
        ite_eq_right hn0,add_zero]
  have he := sum_congr rfl hp
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr hN)] at he
  rw [he,add_div]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/BinCharacterPairsDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem bin_character_pair_limit_proved
    (hKMT : CharacterDistanceDivergence) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hM : PrimeReciprocalMertensInput) (hMP : PrimeProductMertensInput)
    (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    {J : ℕ} (hJ : 0 < J) (ν : BinCountState J → ℝ)
    (hν : ∀ r, 0 ≤ ν r) (hνone : ∑ r, ν r = 1)
    (hνmean : ∀ A : ℝ, 0 < A → ∀ r,
      Tendsto (fun x : ℝ => binStateDensity J A x r) atTop (𝓝 (ν r)))
    (χ ψ : AddChar (BinCountState J) ℂ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      binLabel (fun i : Fin (J-1) => primeBin (N : ℝ) J (i.val+1)) (binCharacterNodes χ) n *
      binLabel (fun i : Fin (J-1) => primeBin (N : ℝ) J (i.val+1)) (binCharacterNodes ψ) (n+1))/(N : ℂ))
      atTop (𝓝 ((∑ r, (ν r : ℂ)*χ r)*(∑ r, (ν r : ℂ)*ψ r))) := by
  let μ := binDistributionMean ν (binCharacterNodes ψ)
  have hμ : ‖μ‖ ≤ 1 := binDistributionMean_norm_le_one ν hν hνone _ (binCharacterNodes_norm ψ)
  have hcenter (A : ℝ) (hA : 0 < A) := centeredBinPrefix_tendsto hJ ν hνmean (binCharacterNodes ψ) hA
  have hcor := centeredBinCorrelation_tendsto_proved hKMT hFord hSD hSW hM hMP hMC
    J hJ (fun i : Fin (J-1) => i.val+1) (fun _ => by omega)
    (fun i => star (binCharacterNodes χ i))
    (fun i => by simpa only [norm_star] using binCharacterNodes_norm χ i)
    hJ (binCharacterNodes ψ) (binCharacterNodes_norm ψ) μ hμ hcenter
  have hfirst := binLabel_prefix_mean hJ ν hνmean (binCharacterNodes χ) (binCharacterNodes_norm χ)
  have hh := hcor.add (hfirst.mul_const μ)
  convert hh using 1
  · funext N
    simp only [centeredBinCorrelation,movingBinLabel,star_binLabel_star]
    rw [div_mul_eq_mul_div,sum_mul,← add_div,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro n _
    ring
  · simp only [zero_add,μ,binCharacter_mean]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CanonicalCharacterPairsDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem canonical_character_pair_limit_proved
    (hKMT : CharacterDistanceDivergence) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hM : PrimeReciprocalMertensInput) (hMP : PrimeProductMertensInput)
    (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    {J : ℕ} (hJ : 0 < J) (ν : BinCountState J → ℝ)
    (hν : ∀ r, 0 ≤ ν r) (hνone : ∑ r, ν r = 1)
    (hνmean : ∀ A : ℝ, 0 < A → ∀ r,
      Tendsto (fun x : ℝ => binStateDensity J A x r) atTop (𝓝 (ν r)))
    (χ ψ : AddChar (BinCountState J) ℂ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      χ (canonicalBinVector J (N : ℝ) n)*ψ (canonicalBinVector J (N : ℝ) (n+1)))/(N : ℂ))
      atTop (𝓝 ((∑ r, (ν r : ℂ)*χ r)*(∑ r, (ν r : ℂ)*ψ r))) := by
  have hl := bin_character_pair_limit_proved hKMT hFord hSD hSW hM hMP hMC hJ ν hν hνone hνmean χ ψ
  have hsmall := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℂ) (1 : ℂ)
  have hfull := hl.add hsmall
  rw [add_zero] at hfull
  apply hfull.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (canonicalBinVector_val hJ 2),
    eventually_gt_atTop 0] with N hcounts hN
  have hp (n : ℕ) (hn : n ∈ range N) :
      χ (canonicalBinVector J (N : ℝ) n)*ψ (canonicalBinVector J (N : ℝ) (n+1)) =
      binLabel (fun i : Fin (J-1) => primeBin (N : ℝ) J (i.val+1)) (binCharacterNodes χ) n *
        binLabel (fun i : Fin (J-1) => primeBin (N : ℝ) J (i.val+1)) (binCharacterNodes ψ) (n+1)+
      (if n = 0 then (1 : ℂ) else 0) := by
    have hnN := mem_range.mp hn
    by_cases hn0 : n = 0
    · subst n
      simp [canonicalBinVector_zero,canonicalBinVector_one]
    · have hle : (n : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast (by omega : n ≤ 2*N)
      have hle' : (n+1 : ℕ) ≤ 2*N := by have := mem_range.mp hn; omega
      rw [binCharacter_canonical χ hn0 (hcounts n (by omega) hle),
        binCharacter_canonical ψ (by omega) (hcounts (n+1) (by omega) (by exact_mod_cast hle')),
        ite_eq_right hn0,add_zero]
  have he := sum_congr rfl hp
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr hN)] at he
  rw [he,add_div]

end JointDickman

end OAI

end
