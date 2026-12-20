import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingOriginParameter
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RampedKernelVariation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LagEnvelopeTests
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedCandidateMultiplicity
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FiniteRampApproximation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseCountingConvolution

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingErrorParameter.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem countingError_parameter_bound (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C w : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ)
    {A K : ℝ} (_hA : 0 ≤ A) (hK : 0 ≤ K) (hw : 0 < w) (hM : 0 < M)
    (hcap : ∀ x : Fin M → (auxiliaryPrimes B).powerset,
      kernelAbsoluteMass (latentCandidateKernel B L T H M τ C (fun i => (x i).val)
        (smoothCandidateCutoff B T)) ≤ A)
    (hkernel : ∀ (j : ℕ) (s t : ℝ), H < j → j < T → |s| ≤ 3 → |t| ≤ 3 → ∀ x y,
      |countingPrimeKernel P m B j c D T s x y-countingPrimeKernel P m B j c D T t x y| ≤ K*|s-t|) :
    ∀ (s t : ℝ), |s| ≤ 3 → |t| ≤ 3 → ∀ x : Fin M → (auxiliaryPrimes B).powerset,
      |kernelCutNorm (realizedSiteKernel (countingSiteError P m B L T H M τ C w c D s) x)-
        kernelCutNorm (realizedSiteKernel (countingSiteError P m B L T H M τ C w c D t) x)| ≤
      (A/w+(M : ℝ)*(∑ j ∈ range (T+1), |independentRootMean B L τ C*(singularSeries j/(j : ℝ))| *K))*|s-t| := by
  intro s t hs ht x
  let V := ∑ j ∈ range (T+1), |independentRootMean B L τ C*(singularSeries j/(j : ℝ))| *K
  let R := fun a => latentCandidateKernel B L T H M τ C (fun i => (x i).val)
    (rampedCandidateCutoff B T w a)
  let J := fun a => realizedSiteKernel (countingSiteModel P m B L T H M τ C c D a) x
  have he (a : ℝ) : realizedSiteKernel (countingSiteError P m B L T H M τ C w c D a) x =
      fun i k => R a i k-J a i k := by
    funext i k
    change realizedSiteKernel (latentPrimeSiteKernel B L T H M τ C (rampedCandidateCutoff B T w a)) x i k-
      J a i k = _
    rw [latentPrimeSiteKernel_realizes]
  rw [he,he]
  have hR : kernelAbsoluteMass (fun i k => R s i k-R t i k) ≤ (A/w)*|s-t| := by
    apply (rampedKernel_absolute_variation hw (fun i => (x i).val)).trans
    exact (mul_le_mul_of_nonneg_left (hcap x) (by positivity)).trans_eq (by ring)
  have hJ : kernelAbsoluteMass (fun i k => J s i k-J t i k) ≤ (M : ℝ)*V*|s-t| := by
    apply (kernelAbsoluteMass_entry_bound hM _ (fun i k => ?_)).trans_eq (mul_assoc _ _ _).symm
    exact countingSiteWithSeries_entry_variation singularSeries P m B L T H M τ C c D hK
      (fun j hj hjT => hkernel j s t hj hjT hs ht) i k (x i) (x k)
  exact (kernel_error_parameter_bound (R s) (R t) (J s) (J t) hR hJ).trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingSlowMean.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def countingArithmeticCutError (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C w : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ) (u : ℕ) : ℝ :=
  kernelCutNorm (realizedSiteKernel (countingSiteError P m B L T H M τ C w c D σ)
    (blockPatternEquiv B M (arithmeticPrimePatterns B M u)))

theorem arithmeticSiteCutMean_period_bound {B M : ℕ}
    (K : Fin M → Fin M → (auxiliaryPrimes B).powerset → (auxiliaryPrimes B).powerset → ℝ)
    {E : ℝ} (hE : arithmeticSiteCutMean K ≤ E) :
    (∑ u ∈ range (auxiliarySquarePeriod B), kernelCutNorm
      (realizedSiteKernel K (blockPatternEquiv B M (arithmeticPrimePatterns B M u)))) ≤
        (auxiliarySquarePeriod B : ℝ)*E := by
  have hq : auxiliarySquarePeriod B = ∏ p ∈ auxiliaryPrimes B, p^2 := by
    simp only [auxiliarySquarePeriod,prod_pow]
  have hqr : (auxiliarySquarePeriod B : ℝ) = ∏ p ∈ auxiliaryPrimes B, (p : ℝ)^2 := by
    rw [hq]
    simp only [Nat.cast_prod,Nat.cast_pow]
  have hqp : (0 : ℝ) < auxiliarySquarePeriod B := by exact_mod_cast auxiliarySquarePeriod_pos B
  unfold arithmeticSiteCutMean arithmeticSquareMean at hE
  rw [← hq,← hqr] at hE
  exact (div_le_iff₀ hqp).mp hE |>.trans_eq (mul_comm _ _)

theorem blockPatternEquiv_arithmetic_modEq {B M u v : ℕ}
    (h : u ≡ v [MOD auxiliarySquarePeriod B]) :
    blockPatternEquiv B M (arithmeticPrimePatterns B M u) =
      blockPatternEquiv B M (arithmeticPrimePatterns B M v) := by
  funext i
  apply Subtype.ext
  simpa only [blockPatternEquiv_val,primePatternsSites_arithmetic] using
    congrFun (blockPrimeSites_modEq (M := M) h) i

theorem counting_slow_mean (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C w : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ)
    {A K E : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hw : 0 < w) (hT : 0 < T) (hM : 0 < M)
    (hcap : ∀ x : Fin M → (auxiliaryPrimes B).powerset,
      kernelAbsoluteMass (latentCandidateKernel B L T H M τ C (fun i => (x i).val)
        (smoothCandidateCutoff B T)) ≤ A)
    (hkernel : ∀ (j : ℕ) (s t : ℝ), H < j → j < T → |s| ≤ 3 → |t| ≤ 3 → ∀ x y,
      |countingPrimeKernel P m B j c D T s x y-countingPrimeKernel P m B j c D T t x y| ≤ K*|s-t|)
    (hmean : ∀ σ : ℝ, |σ| ≤ 3 → arithmeticSiteCutMean
      (countingSiteError P m B L T H M τ C w c D σ) ≤ E)
    (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ σ : ℕ → ℝ, (∀ u, |σ u| ≤ 3) →
      (∀ b r, r < auxiliarySquarePeriod B →
        |σ (b*auxiliarySquarePeriod B+r)-σ (b*auxiliarySquarePeriod B)| ≤
          (auxiliarySquarePeriod B : ℝ)/((T : ℝ)*(N+1))) →
      (∑ u ∈ range (J*N), countingArithmeticCutError P m B L T H M τ C w c D (σ u) u)/(N : ℝ) <
        (J : ℝ)*E+ε := by
  let V := A/w+(M : ℝ)*(∑ j ∈ range (T+1),
    |independentRootMean B L τ C*(singularSeries j/(j : ℝ))| *K)
  have hV : 0 ≤ V := add_nonneg (div_nonneg hA hw.le) (mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) hK)))
  apply slow_periodic_mean_bound (auxiliarySquarePeriod_pos B) hT
    (fun u s => countingArithmeticCutError P m B L T H M τ C w c D s u) hE hV
    (fun _ _ _ => kernelCutNorm_nonneg _) _ _ _ J hε
  · intro b r s
    unfold countingArithmeticCutError
    rw [blockPatternEquiv_arithmetic_modEq (show b*auxiliarySquarePeriod B+r ≡ r [MOD auxiliarySquarePeriod B] by
      unfold Nat.ModEq
      simp)]
  · intro s hs
    exact arithmeticSiteCutMean_period_bound _ (hmean s hs)
  · intro u s t hs ht
    exact countingError_parameter_bound P m B L T H M τ C w c D hA hK hw hM hcap hkernel
      s t hs ht _

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/FiniteCountingComparison.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem countingArithmeticCutError_eq
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L T H M u : ℕ) (τ C w σ : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) :
    countingArithmeticCutError P m B L T H M τ C w c D σ u =
      kernelCutNorm (fun i k =>
        latentCandidateKernel B L T H M τ C
          (fun j => coefficientPrimeSet B (u+(j.val+1))) (rampedCandidateCutoff B T w σ) i k-
        countingArithmeticKernel singularSeries P m B L T H M u τ C c D σ i k) := by
  let S : Fin M → (auxiliaryPrimes B).powerset := fun i =>
    ⟨coefficientPrimeSet B (u+(i.val+1)),by simp [coefficientPrimeSet]⟩
  have hS : blockPatternEquiv B M (arithmeticPrimePatterns B M u) = S := by
    funext i
    apply Subtype.ext
    exact primePatternsSites_arithmetic B M u i
  unfold countingArithmeticCutError
  rw [hS]
  apply congrArg kernelCutNorm
  funext i k
  change realizedSiteKernel (latentPrimeSiteKernel B L T H M τ C (rampedCandidateCutoff B T w σ)) S i k-
      countingSiteModel P m B L T H M τ C c D σ i k (S i) (S k) = _
  rw [latentPrimeSiteKernel_realizes]
  rfl

theorem finite_graph_counting_energy_compare
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L T H M N u : ℕ) (τ C w : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ)
    (hT : 0 < T) (hM : 0 < M) (hw : 0 < w)
    (z : Fin M → ℂ) (hz : ∀ i, ‖z i‖ ≤ 2) :
    |(complexEnergy (finiteGraphKernel B L T H M N u τ C) z).re|/(M : ℝ) ≤
      |(complexEnergy (countingArithmeticKernel singularSeries P m B L T H M u τ C c D
        (countingOriginParameter T N u)) z).re|/(M : ℝ)+
      16*(finiteGraphLatentError B L T H M N u τ C+
        finiteRampCutError B L T H M N u τ C w+
        countingArithmeticCutError P m B L T H M τ C w c D (countingOriginParameter T N u) u) := by
  apply (normalized_energy_comparison hM (finiteGraphKernel B L T H M N u τ C)
    (countingArithmeticKernel singularSeries P m B L T H M u τ C c D
      (countingOriginParameter T N u)) z hz).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh := (kernelCutNorm_sub_triangle
    (finiteGraphKernel B L T H M N u τ C)
    (latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
      (finiteCandidateCutoff B T N u))
    (countingArithmeticKernel singularSeries P m B L T H M u τ C c D
      (countingOriginParameter T N u)))
  have hr := kernelCutNorm_sub_triangle
    (latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
      (finiteCandidateCutoff B T N u))
    (latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
      (rampedCandidateCutoff B T w (countingOriginParameter T N u)))
    (countingArithmeticKernel singularSeries P m B L T H M u τ C c D
      (countingOriginParameter T N u))
  have he : rampedCandidateCutoff (M := M) B T w (countingOriginParameter T N u) =
      rampedCandidateCutoff B T w ((u : ℝ)/((T : ℝ)*(N+1))) :=
    funext (rampedCandidateCutoff_originParameter hT hw B N u)
  rw [← countingArithmeticCutError_eq] at hr
  rw [he] at hr
  simpa only [finiteGraphLatentError,finiteRampCutError,add_assoc] using
    hh.trans (add_le_add le_rfl hr)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingPrefixMean.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem counting_model_prefix_mean
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d, 0 < m d)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2)) (D : (Fin 4 →₀ ℕ) → ℕ)
    {η K : ℝ} (hη : 0 < η) (hK : 0 < K)
    (scale : ℕ → ℝ) (T H R M : ℕ → ℕ) (L : ℕ) (τ C : ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hRT : Tendsto (fun B => (R B : ℝ)/(T B : ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop, 0 < T B ∧ Real.log (T B) ≤ (B : ℝ)/10 ∧ η*T B ≤ H B)
    (hMpos : ∀ᶠ B in atTop, 0 < M B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ (σ : ℕ → ℝ), (∀ u, |σ u| ≤ 3) →
      let z := fun k => binLabel (fun j : Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ k-μ
      (∑ u ∈ range ⌊K*T B*scale n⌋₊,
        |(complexEnergy (countingArithmeticKernel singularSeries P m B L
          (T B) (H B) (M B) u τ C c D (σ u))
          (fun i => z (u+(i.val+1)))).re|/(M B : ℝ))/(T B*scale n) < ε := by
  let f := fun (B n : ℕ) (σ : ℕ → ℝ) (u : ℕ) =>
    |(complexEnergy (countingArithmeticKernel singularSeries P m B L
      (T B) (H B) (M B) u τ C c D (σ u))
      (fun i => binLabel (fun j : Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ
        (u+(i.val+1))-μ)).re|/(M B : ℝ)
  obtain ⟨V,hV,hbound⟩ := counting_model_uniform_energy_bound hM hMP P m hm c hc D hη
  obtain ⟨W,hW,hroot⟩ := independentRootMean_bounded hM
  have hcap : ∀ᶠ B in atTop, ∀ n σ, (∀ u, |σ u| ≤ 3) → ∀ u, f B n σ u ≤ V := by
    filter_upwards [hbound,hvalid,hMpos] with B hb hv hp
    intro n σ hσ u
    exact hb L (T B) (H B) (M B) u τ C (σ u) hv.1 hp hv.2.1 hv.2.2 (hσ u) _
      (fun i => norm_centered_binLabel_le_two _ ζ hζ μ hμ _)
  have hlocal (a : ℝ) (ha : 0 < a) := counting_model_energy_mean hMR hMRT hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean P m hm c hc D hη (fun B => a*((T B : ℝ)+1)) scale T H R M L τ C
    (fun B => by positivity) hscale hR hRT hvalid hMpos hW.le (hroot.mono fun _ h => h L τ C)
  exact prefix_mean_from_scaled_intervals T scale (hvalid.mono fun _ h => h.1) hscale f hK hV
    (fun _ _ _ _ _ => by dsimp [f]; positivity) hcap hlocal

end JointDickman

end OAI

end
