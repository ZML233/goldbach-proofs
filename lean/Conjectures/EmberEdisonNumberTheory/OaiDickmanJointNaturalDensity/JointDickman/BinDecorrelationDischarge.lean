import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticBlockMeanDischarge
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BlockOriginSum

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinCorrelationLimit.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem bin_correlation_limit_zero
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hM : PrimeReciprocalMertensInput) (hMP : PrimeProductMertensInput)
    (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    {ι : Type*} [Fintype ι]
    (J₁ : ℕ) (hJ₁ : 0 < J₁) (k₁ : ι → ℕ) (hk₁ : ∀ i, 1 ≤ k₁ i)
    (z₁ : ι → ℂ) (hz₁ : ∀ i, ‖z₁ i‖ = 1)
    {J₂ : ℕ} (hJ₂ : 0 < J₂) (z₂ : Fin (J₂-1) → ℂ) (hz₂ : ∀ i, ‖z₂ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hcenter : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J₂ z₂ μ D) atTop (𝓝 0))
    (r : ℕ → ℕ) (hr : StrictMono r) {β : ℂ}
    (hlimit : Tendsto (fun N => (∑ n ∈ range (r N),
      star (movingBinLabel J₁ k₁ z₁ (r N) n) *
        (movingBinLabel J₂ (fun i : Fin (J₂-1) => i.val+1) z₂ (r N) (n+1)-μ))/(r N : ℂ))
      atTop (𝓝 β)) : β = 0 := by
  by_contra hβ
  obtain ⟨s,hs,e,A,he,hA,hpositive⟩ := nonzero_binLabel_correlation_along_forces_blocks
    hFord hSD hM hMP J₁ hJ₁ k₁ hk₁ z₁ hz₁ J₂ hJ₂ (fun i : Fin (J₂-1) => i.val+1)
    (fun _ => by omega) z₂ hz₂ μ hμ r hr hβ hlimit
  obtain ⟨τ,hτ,_,hτsmall,hzero⟩ := arithmetic_block_centered_mean hMR hMRT hKMT hFord hSD hSW hM hMP hMC
    hJ₂ z₂ hz₂ μ hμ hcenter hA (by norm_num : 10000 ≤ (10000 : ℕ)) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨C₀,hC₀,hpos⟩ := hpositive 10000 τ (by norm_num) hτ hτsmall
  obtain ⟨C₁,hC₁,hneg⟩ := hzero (e/2) (half_pos he)
  have hp := hpos (max C₀ C₁) (le_max_left _ _)
  have hn := hneg (max C₀ C₁) (le_max_right _ _)
  have hfalse : ∀ᶠ B : ℕ in atTop, False := by
    filter_upwards [hp,hn] with B hb hsmall
    have hsmall' := (hr.comp hs).tendsto_atTop.eventually hsmall
    obtain ⟨N,hN,hNsmall⟩ := (hb.and hsmall').exists
    have hh : e ≤ |arithmeticBlockAverage B 10000 τ (max C₀ C₁) (amplificationMultiplier B)
        (r (s N)) (amplificationMultiplier B/A) (A*amplificationMultiplier B)
        (fun n => movingBinLabel J₂ (fun i : Fin (J₂-1) => i.val+1) z₂ (r (s N)) n-μ)| :=
      hN.trans (le_abs_self _)
    change _ < e/2 at hNsmall
    simp only [movingBinLabel,Function.comp_apply] at hh hNsmall
    linarith only [hh,hNsmall,he]
  exact hfalse.exists.elim (fun _ h => h)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinDecorrelation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

noncomputable def centeredBinCorrelation {ι : Type*} [Fintype ι]
    (J₁ : ℕ) (k₁ : ι → ℕ) (z₁ : ι → ℂ) (J₂ : ℕ)
    (z₂ : Fin (J₂-1) → ℂ) (μ : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ range N, star (movingBinLabel J₁ k₁ z₁ N n) *
    (movingBinLabel J₂ (fun i : Fin (J₂-1) => i.val+1) z₂ N (n+1)-μ))/(N : ℂ)

theorem centeredBinCorrelation_norm_le_two {ι : Type*} [Fintype ι]
    (J₁ : ℕ) (k₁ : ι → ℕ) (z₁ : ι → ℂ) (hz₁ : ∀ i, ‖z₁ i‖ = 1)
    (J₂ : ℕ) (z₂ : Fin (J₂-1) → ℂ) (hz₂ : ∀ i, ‖z₂ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (N : ℕ) :
    ‖centeredBinCorrelation J₁ k₁ z₁ J₂ z₂ μ N‖ ≤ 2 := by
  have hterm (n : ℕ) : ‖star (movingBinLabel J₁ k₁ z₁ N n) *
      (movingBinLabel J₂ (fun i : Fin (J₂-1) => i.val+1) z₂ N (n+1)-μ)‖ ≤ 2 := by
    rw [norm_mul,norm_star]
    have h₁ := norm_binLabel_le_one (fun i => primeBin (N : ℝ) J₁ (k₁ i)) z₁ hz₁ n
    have h₂ := norm_centered_binLabel_le_two (fun i : Fin (J₂-1) => primeBin (N : ℝ) J₂ (i.val+1))
      z₂ hz₂ μ hμ (n+1)
    exact (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  unfold centeredBinCorrelation
  rw [norm_div,Complex.norm_natCast]
  by_cases hN : N = 0
  · simp [hN]
  have hs := norm_sum_le_of_le (range N) (fun n _ => hterm n)
  simp only [sum_const,nsmul_eq_mul,Finset.card_range] at hs
  exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hN : (0 : ℝ) < N)).mpr (by simpa only [mul_comm] using hs)

theorem centeredBinCorrelation_tendsto
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hM : PrimeReciprocalMertensInput) (hMP : PrimeProductMertensInput)
    (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    {ι : Type*} [Fintype ι]
    (J₁ : ℕ) (hJ₁ : 0 < J₁) (k₁ : ι → ℕ) (hk₁ : ∀ i, 1 ≤ k₁ i)
    (z₁ : ι → ℂ) (hz₁ : ∀ i, ‖z₁ i‖ = 1)
    {J₂ : ℕ} (hJ₂ : 0 < J₂) (z₂ : Fin (J₂-1) → ℂ) (hz₂ : ∀ i, ‖z₂ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hcenter : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J₂ z₂ μ D) atTop (𝓝 0)) :
    Tendsto (centeredBinCorrelation J₁ k₁ z₁ J₂ z₂ μ) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨r,hr,hnr⟩ := strictMono_subseq_of_tendsto_atTop hns
  have hbound (n : ℕ) : centeredBinCorrelation J₁ k₁ z₁ J₂ z₂ μ (ns (r n)) ∈
      Metric.closedBall (0 : ℂ) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact centeredBinCorrelation_norm_le_two J₁ k₁ z₁ hz₁ J₂ z₂ hz₂ μ hμ _
  obtain ⟨β,_,s,hs,hlim⟩ := (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq hbound
  have hzero : β = 0 := bin_correlation_limit_zero hMR hMRT hKMT hFord hSD hSW hM hMP hMC
    J₁ hJ₁ k₁ hk₁ z₁ hz₁ hJ₂ z₂ hz₂ μ hμ hcenter (ns ∘ r ∘ s) (hnr.comp hs) hlim
  exact ⟨r ∘ s,by simpa only [hzero,Function.comp_def] using hlim⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinCorrelationLimitDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem bin_correlation_limit_zero_proved
    (hKMT : CharacterDistanceDivergence) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hM : PrimeReciprocalMertensInput) (hMP : PrimeProductMertensInput)
    (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    {ι : Type*} [Fintype ι]
    (J₁ : ℕ) (hJ₁ : 0 < J₁) (k₁ : ι → ℕ) (hk₁ : ∀ i, 1 ≤ k₁ i)
    (z₁ : ι → ℂ) (hz₁ : ∀ i, ‖z₁ i‖ = 1)
    {J₂ : ℕ} (hJ₂ : 0 < J₂) (z₂ : Fin (J₂-1) → ℂ) (hz₂ : ∀ i, ‖z₂ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hcenter : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J₂ z₂ μ D) atTop (𝓝 0))
    (r : ℕ → ℕ) (hr : StrictMono r) {β : ℂ}
    (hlimit : Tendsto (fun N => (∑ n ∈ range (r N),
      star (movingBinLabel J₁ k₁ z₁ (r N) n) *
        (movingBinLabel J₂ (fun i : Fin (J₂-1) => i.val+1) z₂ (r N) (n+1)-μ))/(r N : ℂ))
      atTop (𝓝 β)) : β = 0 := by
  by_contra hβ
  obtain ⟨s,hs,e,A,he,hA,hpositive⟩ := nonzero_binLabel_correlation_along_forces_blocks
    hFord hSD hM hMP J₁ hJ₁ k₁ hk₁ z₁ hz₁ J₂ hJ₂ (fun i : Fin (J₂-1) => i.val+1)
    (fun _ => by omega) z₂ hz₂ μ hμ r hr hβ hlimit
  obtain ⟨τ,hτ,_,hτsmall,hzero⟩ := arithmetic_block_centered_mean_proved hKMT hFord hSD hSW hM hMP hMC
    hJ₂ z₂ hz₂ μ hμ hcenter hA (by norm_num : 10000 ≤ (10000 : ℕ)) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨C₀,hC₀,hpos⟩ := hpositive 10000 τ (by norm_num) hτ hτsmall
  obtain ⟨C₁,hC₁,hneg⟩ := hzero (e/2) (half_pos he)
  have hp := hpos (max C₀ C₁) (le_max_left _ _)
  have hn := hneg (max C₀ C₁) (le_max_right _ _)
  have hfalse : ∀ᶠ B : ℕ in atTop, False := by
    filter_upwards [hp,hn] with B hb hsmall
    have hsmall' := (hr.comp hs).tendsto_atTop.eventually hsmall
    obtain ⟨N,hN,hNsmall⟩ := (hb.and hsmall').exists
    have hh : e ≤ |arithmeticBlockAverage B 10000 τ (max C₀ C₁) (amplificationMultiplier B)
        (r (s N)) (amplificationMultiplier B/A) (A*amplificationMultiplier B)
        (fun n => movingBinLabel J₂ (fun i : Fin (J₂-1) => i.val+1) z₂ (r (s N)) n-μ)| :=
      hN.trans (le_abs_self _)
    change _ < e/2 at hNsmall
    simp only [movingBinLabel,Function.comp_apply] at hh hNsmall
    linarith only [hh,hNsmall,he]
  exact hfalse.exists.elim (fun _ h => h)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinDecorrelationDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem centeredBinCorrelation_tendsto_proved
    (hKMT : CharacterDistanceDivergence) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hM : PrimeReciprocalMertensInput) (hMP : PrimeProductMertensInput)
    (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    {ι : Type*} [Fintype ι]
    (J₁ : ℕ) (hJ₁ : 0 < J₁) (k₁ : ι → ℕ) (hk₁ : ∀ i, 1 ≤ k₁ i)
    (z₁ : ι → ℂ) (hz₁ : ∀ i, ‖z₁ i‖ = 1)
    {J₂ : ℕ} (hJ₂ : 0 < J₂) (z₂ : Fin (J₂-1) → ℂ) (hz₂ : ∀ i, ‖z₂ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hcenter : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J₂ z₂ μ D) atTop (𝓝 0)) :
    Tendsto (centeredBinCorrelation J₁ k₁ z₁ J₂ z₂ μ) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨r,hr,hnr⟩ := strictMono_subseq_of_tendsto_atTop hns
  have hbound (n : ℕ) : centeredBinCorrelation J₁ k₁ z₁ J₂ z₂ μ (ns (r n)) ∈
      Metric.closedBall (0 : ℂ) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact centeredBinCorrelation_norm_le_two J₁ k₁ z₁ hz₁ J₂ z₂ hz₂ μ hμ _
  obtain ⟨β,_,s,hs,hlim⟩ := (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq hbound
  have hzero : β = 0 := bin_correlation_limit_zero_proved hKMT hFord hSD hSW hM hMP hMC
    J₁ hJ₁ k₁ hk₁ z₁ hz₁ hJ₂ z₂ hz₂ μ hμ hcenter (ns ∘ r ∘ s) (hnr.comp hs) hlim
  exact ⟨r ∘ s,by simpa only [hzero,Function.comp_def] using hlim⟩

end JointDickman

end OAI

end
