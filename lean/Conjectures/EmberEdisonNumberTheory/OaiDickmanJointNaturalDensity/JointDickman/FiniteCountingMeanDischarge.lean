import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LagEnvelopeTests
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingOriginParameter
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LatentMassMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingKernelBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingPrefixMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FiniteRampApproximation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseCountingConvolution
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseResidueSmoothingDischarge

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingSampling.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem counting_sampling
    (hFord : FordUpperSieveInput) (hSD : SquarefreeSelbergDelangeInput)
    (hSW : SquarefreeCharacterEstimateInput) (hM : PrimeReciprocalMertensInput)
    (hMP : PrimeProductMertensInput) {L : ℕ} {η cap : ℝ} (hL : 10000 ≤ L) (hη : 0 < η) (hcap : 0 < cap) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ cap ∧ τ ≤ samplingTau ∧
      ∀ w c₁ U₁ ε : ℝ, 0 < w → 0 < c₁ → 0 ≤ U₁ → 0 < ε →
      ∃ P : MvPolynomial (Fin 4) ℝ, ∃ c : (Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d, c d 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c d 0) ∧
      ∃ D m : (Fin 4 →₀ ℕ) → ℕ, (∀ d, 0 < m d) ∧
      ∃ Cmin : ℝ, 0 ≤ Cmin ∧
      ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (H M U V Q : ℕ),
        Cmin ≤ C →
        (∏ p ∈ auxiliaryPrimes B,p) ≤ U → ⌊Real.exp (2*(B : ℝ))⌋₊ ≤ V →
        (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B (amplificationMultiplier B))
            (dyadicBoxUpper B (amplificationMultiplier B)),
          ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U) →
        (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B (amplificationMultiplier B))
            (dyadicBoxUpper B (amplificationMultiplier B)),
          ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/amplificationMultiplier B)⌋₊ ≤ V) →
        0 < Q → (B : ℝ)^(2/5 : ℝ) ≤ Q → amplificationMultiplier B*Q ≤ B →
        η*amplificationMultiplier B ≤ H → amplificationMultiplier B ≤ M →
        c₁*(B : ℝ)^(0.32 : ℝ) ≤ M → (M : ℝ) ≤ U₁*(B : ℝ)^(0.32 : ℝ) →
        FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset →
        ∀ σ : ℝ, |σ| ≤ 3 →
        finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
          (fun x => kernelCutNorm (realizedSiteKernel
            (countingSiteError P m B L (amplificationMultiplier B) H M τ C w c D σ) x)) ≤ ε := by
  obtain ⟨τ,q,hτ,hτcap,hτsmall,hq,hquad⟩ :=
    latentPrimeSiteKernel_row_square_mass hFord hM hL (show 0 < η/2 by positivity) hcap
  obtain ⟨R,hR,hroot⟩ := independentRootMean_bounded hM
  obtain ⟨J,hJ,hrow⟩ := latentPrimeSiteKernel_row_mean hFord hM
  refine ⟨τ,hτ,hτcap,hτsmall,?_⟩
  intro w c₁ U₁ ε hw hc₁ hU₁ hε
  let δ := ε/(12*Real.exp 24)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K,hK,P,c,hc,D,m,hm,C₀,hC₀,e,he0,he,hblock⟩ :=
    counting_block_test hFord hSD hSW hM hMP (by omega : 0 < L) hτ hη hw hδ
  let Cmin := max 0 (10*Real.log ((K+1)/δ))
  have hCmin : 0 ≤ Cmin := le_max_left _ _
  have htail : ∀ C : ℝ, Cmin ≤ C → K*Real.exp (-(1/10 : ℝ)*C) ≤ δ := by
    intro C hC
    have hh : 10*Real.log ((K+1)/δ) ≤ C := (le_max_right _ _).trans hC
    have hexp := Real.exp_le_exp.mpr (show -(1/10 : ℝ)*C ≤ -Real.log ((K+1)/δ) by linarith)
    calc
      _ ≤ (K+1)*Real.exp (-(1/10 : ℝ)*C) := by gcongr; linarith
      _ ≤ (K+1)*Real.exp (-Real.log ((K+1)/δ)) :=
        mul_le_mul_of_nonneg_left hexp (by linarith)
      _ = δ := by
        rw [Real.exp_neg,Real.exp_log (by positivity : 0 < (K+1)/δ)]
        field_simp
  have hsample := sampling_lag_model hJ.le hq.le
    (show 0 ≤ R*C₀/η by positivity) hc₁ hU₁ (show 0 ≤ ε/2 by positivity)
    (show 0 < ε/2 by positivity)
  refine ⟨P,c,hc,D,m,hm,Cmin,hCmin,?_⟩
  filter_upwards [hquad,hroot,hrow,hblock,hsample,amplification_sampling_scale,
    he.eventually (eventually_le_nhds hδ)] with B hquad hroot hrow hblock hsample hscale heB
  intro C H M U V Q hC hU hV hdyU hdyV hQ hcut hTQ hH hTM hMlo hMhi hMC σ hσ
  let T := amplificationMultiplier B
  have hT : 0 < T := hscale.1
  have hTs : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) := hscale.2.1
  have hH' : (η/2)*(B : ℝ)^(32/100 : ℝ) ≤ H := by
    calc
      _ = η*((B : ℝ)^(32/100 : ℝ)/2) := by ring
      _ ≤ η*(T : ℝ) := mul_le_mul_of_nonneg_left hscale.2.2.2.2.2 hη.le
      _ ≤ _ := hH
  have hMpos : 0 < M := hT.trans_le hTM
  have hχ := rampedCandidateCutoff_bounds hw B T σ (M := M)
  obtain ⟨hbound,htest⟩ := hblock C T H M U V Q (hCmin.trans hC) hT le_rfl
    hscale.2.2.2.2.1 hU hV hdyU hdyV hQ hcut hTQ hH hTM σ hσ
  have htestsmall : 2*(e B+K*Real.exp (-(1/10 : ℝ)*C)+δ)*Real.exp 24 ≤ ε/2 := by
    calc
      _ ≤ 2*(δ+δ+δ)*Real.exp 24 := by gcongr; exact htail C hC
      _ = _ := by dsimp [δ]; field_simp; ring
  have hs := hsample M (auxiliaryPrimes B).powerset hMpos hMC
    (fun _ : Fin M => independentPrimeSetMass B)
    (fun _ => independentPrimeSetMass_nonneg B) (fun _ => independentPrimeSetMass_sum B)
    (latentPrimeSiteKernel B L T H M τ C (rampedCandidateCutoff B T w σ))
    (countingSiteModel P m B L T H M τ C c D σ)
    (fun i j a b => candidateSiteKernel_symm _ _ _ _ _ _ _ _ _ _ _ _)
    (countingSiteModel_symm P m B L T H M τ C c D σ)
    (fun i a => candidateSiteKernel_diag _ _ _ _ _ _ _ _ _ _ _)
    (fun i a => countingSiteModel_diag P m B L T H M τ C c D σ i a a)
    (fun i j a b => candidateSiteKernel_nonneg _ _ _ _ _ _ _ _
      (fun e => (hχ e).1) _ _ _ _)
    (countingSiteModel_uniform_envelope hMP P m B L T H M τ C c D hT hη hC₀
      (hroot L τ C) hH hbound) hMlo hMhi
    (hrow L T H M τ C hT hTs _ hχ)
    (by simpa only [show -(21/100 : ℝ) = (-0.21 : ℝ) by norm_num] using
      hquad T H M C hT hTs hscale.2.2.1 hscale.2.2.2.1 hH' _ hχ)
    (fun g h hg hh => (htest g h hg hh).trans
      (mul_le_mul_of_nonneg_left htestsmall (Nat.cast_nonneg M)))
  change finiteExpectation _ (fun x => kernelCutNorm
    (realizedSiteKernel (countingSiteError P m B L T H M τ C w c D σ) x)) ≤ ε/2+ε/2 at hs
  rw [add_halves] at hs
  exact hs

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingSamplingMean.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem counting_sampling_slow_mean
    (hFord : FordUpperSieveInput) (hSD : SquarefreeSelbergDelangeInput)
    (hSW : SquarefreeCharacterEstimateInput) (hM : PrimeReciprocalMertensInput)
    (hMP : PrimeProductMertensInput) {L : ℕ} {η cap : ℝ} (hL : 10000 ≤ L) (hη : 0 < η) (hcap : 0 < cap) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ cap ∧ τ ≤ samplingTau ∧
      ∀ w c₁ U₁ ε : ℝ, 0 < w → 0 < c₁ → 0 ≤ U₁ → 0 < ε →
      ∃ P : MvPolynomial (Fin 4) ℝ, ∃ c : (Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d, c d 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c d 0) ∧
      ∃ D m : (Fin 4 →₀ ℕ) → ℕ, (∀ d, 0 < m d) ∧
      ∃ Cmin Kerror : ℝ, 0 ≤ Cmin ∧ 0 ≤ Kerror ∧
      ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (H M U V Q : ℕ),
        Cmin ≤ C →
        (∏ p ∈ auxiliaryPrimes B,p) ≤ U → ⌊Real.exp (2*(B : ℝ))⌋₊ ≤ V →
        (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B (amplificationMultiplier B))
            (dyadicBoxUpper B (amplificationMultiplier B)),
          ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U) →
        (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B (amplificationMultiplier B))
            (dyadicBoxUpper B (amplificationMultiplier B)),
          ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/amplificationMultiplier B)⌋₊ ≤ V) →
        0 < Q → (B : ℝ)^(2/5 : ℝ) ≤ Q → amplificationMultiplier B*Q ≤ B →
        η*amplificationMultiplier B ≤ H → amplificationMultiplier B ≤ M →
        c₁*(B : ℝ)^(0.32 : ℝ) ≤ M → (M : ℝ) ≤ U₁*(B : ℝ)^(0.32 : ℝ) →
        M ≤ B^2 →
        FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset →
        ∀ (J : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ N : ℕ in atTop,
        ∀ σ : ℕ → ℝ, (∀ u, |σ u| ≤ 3) →
        (∀ b r, r < auxiliarySquarePeriod B →
          |σ (b*auxiliarySquarePeriod B+r)-σ (b*auxiliarySquarePeriod B)| ≤
            (auxiliarySquarePeriod B : ℝ)/((amplificationMultiplier B : ℝ)*(N+1))) →
        (∑ u ∈ range (J*N), countingArithmeticCutError P m B L (amplificationMultiplier B)
          H M τ C w c D (σ u) u)/(N : ℝ) < (J : ℝ)*(ε+Kerror/(B : ℝ))+δ := by
  obtain ⟨τ,hτ,hτcap,hτsmall,hsample⟩ := counting_sampling hFord hSD hSW hM hMP hL hη hcap
  refine ⟨τ,hτ,hτcap,hτsmall,?_⟩
  intro w c₁ U₁ ε hw hc₁ hU₁ hε
  obtain ⟨P,c,hc,D,m,hm,Cmin,hCmin,hmodel⟩ := hsample w c₁ U₁ ε hw hc₁ hU₁ hε
  obtain ⟨V,hV,hbound⟩ := countingPrimeKernel_bounded hM hMP P m hm c (fun d => (hc d).1) D
  obtain ⟨K,hK,hvariation⟩ := countingPrimeKernel_parameter_variation hM hMP P m hm c
    (fun d => (hc d).1) D hη
  obtain ⟨R,hR,hroot⟩ := independentRootMean_bounded hM
  let E := R*V/η
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let Kerror := 2*(2+2*E*Real.exp 24)
  refine ⟨P,c,hc,D,m,hm,Cmin,Kerror,hCmin,by dsimp [Kerror]; positivity,?_⟩
  filter_upwards [hmodel,hbound,hvariation,hroot,amplification_sampling_scale,
    latent_model_arithmetic_comparison (by omega : 1 ≤ L) hτ.le hτsmall hE,
    candidate_kernels_polynomial_mass (by omega : 1 ≤ L) hτ.le hτsmall]
    with B hmodel hbound hvariation hroot hscale hcompare hmass
  intro C H M U V₀ Q hC hU hV₀ hdyU hdyV hQ hcut hTQ hH hTM hMlo hMhi hM2 hMC J δ hδ
  let T := amplificationMultiplier B
  have hT : 0 < T := hscale.1
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog : Real.log (T : ℝ) ≤ (B : ℝ)/10 := hscale.2.2.2.2.1
  have hMp : 0 < M := hT.trans_le hTM
  have hmean (σ : ℝ) (hσ : |σ| ≤ 3) : arithmeticSiteCutMean
      (countingSiteError P m B L T H M τ C w c D σ) ≤ ε+Kerror/(B : ℝ) := by
    have he := hmodel C H M U V₀ Q hC hU hV₀ hdyU hdyV hQ hcut hTQ hH hTM hMlo hMhi hMC σ hσ
    have hc' := hcompare C T H M hT hMp hM2 (rampedCandidateCutoff B T w σ)
      (rampedCandidateCutoff_bounds hw B T σ) (countingSiteModel P m B L T H M τ C c D σ)
      (countingSiteModel_uniform_envelope hMP P m B L T H M τ C c D hT hη hV
        (hroot L τ C) hH (fun j _ _ => hbound j T σ hT1 hlog hσ))
    have hdiff := le_abs_self (arithmeticSiteCutMean
      (countingSiteError P m B L T H M τ C w c D σ)-
      finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun x => kernelCutNorm (realizedSiteKernel
          (countingSiteError P m B L T H M τ C w c D σ) x)))
    change |arithmeticSiteCutMean (countingSiteError P m B L T H M τ C w c D σ)-
      finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun x => kernelCutNorm (realizedSiteKernel
          (countingSiteError P m B L T H M τ C w c D σ) x))| ≤ Kerror/(B : ℝ) at hc'
    linarith
  have hmass' (x : Fin M → (auxiliaryPrimes B).powerset) :
      kernelAbsoluteMass (latentCandidateKernel B L T H M τ C (fun i => (x i).val)
        (smoothCandidateCutoff B T)) ≤ 2*(M : ℝ)*(B : ℝ)^2 := by
    have hχ : ∀ e : BlockCandidateIndex M, 0 ≤ smoothCandidateCutoff B T e ∧ smoothCandidateCutoff B T e ≤ 1 := by
      intro e
      refine ⟨smoothCandidateCutoff_nonneg B T e,?_⟩
      unfold smoothCandidateCutoff candidateCutoff amplificationOuterWeight amplificationInnerWeight
      exact (mul_le_mul (mul_le_mul (amplificationBump_bounds _).2 (amplificationBump_bounds _).2
        (amplificationBump_bounds _).1 (by norm_num)) (amplificationBump_bounds _).2
        (amplificationBump_bounds _).1 (by norm_num)).trans_eq (by norm_num)
    have hh := (hmass C T H M (fun i => (x i).val) (smoothCandidateCutoff B T) hχ).1
    unfold kernelAbsoluteMass
    simp only [Fintype.card_fin]
    apply (div_le_div_of_nonneg_right hh (Nat.cast_nonneg M)).trans_eq
    have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hMp.ne'
    field_simp
  exact counting_slow_mean P m B L T H M τ C w c D (by positivity) hK
    (by positivity : 0 ≤ ε+Kerror/(B : ℝ)) hw hT hMp hmass'
    (fun j s t hj hjT hs ht => hvariation j T s t hT1 hlog
      (hH.trans (by exact_mod_cast hj.le)) hs ht) hmean J hδ

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingSamplingScale.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem counting_sampling_actual_scale
    (hFord : FordUpperSieveInput) (hSD : SquarefreeSelbergDelangeInput)
    (hSW : SquarefreeCharacterEstimateInput) (hM : PrimeReciprocalMertensInput)
    (hMP : PrimeProductMertensInput) (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    {L A : ℕ} {cap : ℝ} (hL : 10000 ≤ L) (hA : 0 < A) (hcap : 0 < cap) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ cap ∧ τ ≤ samplingTau ∧
      ∀ w ε : ℝ, 0 < w → 0 < ε →
      ∃ P : MvPolynomial (Fin 4) ℝ, ∃ c : (Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d, c d 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c d 0) ∧
      ∃ D m : (Fin 4 →₀ ℕ) → ℕ, (∀ d, 0 < m d) ∧
      ∃ Cmin Kerror : ℝ, 0 ≤ Cmin ∧ 0 ≤ Kerror ∧
      ∀ᶠ B : ℕ in atTop, ∀ C : ℝ, Cmin ≤ C →
      ∀ J : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
        (∑ u ∈ range (J*N), countingArithmeticCutError P m B L (amplificationMultiplier B)
          (amplificationMultiplier B/A) (A*amplificationMultiplier B) τ C w c D
          (countingOriginParameter (amplificationMultiplier B) N u) u)/(N : ℝ) <
          (J : ℝ)*(ε+Kerror/(B : ℝ))+δ := by
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  obtain ⟨τ,hτ,hτcap,hτsmall,hsample⟩ := counting_sampling_slow_mean hFord hSD hSW hM hMP
    hL (by positivity : 0 < 1/(2*(A : ℝ))) hcap
  refine ⟨τ,hτ,hτcap,hτsmall,?_⟩
  intro w ε hw hε
  obtain ⟨P,c,hc,D,m,hm,Cmin,Kerror,hCmin,hKerror,hs⟩ :=
    hsample w ((A : ℝ)/2) A ε hw (by positivity) (Nat.cast_nonneg _) hε
  refine ⟨P,c,hc,D,m,hm,Cmin,Kerror,hCmin,hKerror,?_⟩
  filter_upwards [hs,countingMajorDenominator_valid,counting_block_scale hA,
    amplificationMultiplier_comparable] with B hb hQ hscale hT
  intro C hC J δ hδ
  let S := dyadicBoxIndices (dyadicBoxLower B (amplificationMultiplier B))
    (dyadicBoxUpper B (amplificationMultiplier B))
  let f := fun k : ℤ => ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊
  let g := fun k : ℤ => ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/amplificationMultiplier B)⌋₊
  let U := max (∏ p ∈ auxiliaryPrimes B,p) (S.sup f)
  let V := max ⌊Real.exp (2*(B : ℝ))⌋₊ (S.sup g)
  have hh := hb C (amplificationMultiplier B/A) (A*amplificationMultiplier B) U V
    (countingMajorDenominator B) hC (le_max_left _ _) (le_max_left _ _)
    (fun k hk => (le_sup (f := f) hk).trans (le_max_right _ _))
    (fun k hk => (le_sup (f := g) hk).trans (le_max_right _ _))
    hQ.1 hQ.2.1 hQ.2.2 hscale.1 hscale.2.1 (by simpa only [Nat.cast_mul] using hscale.2.2.1) hscale.2.2.2.1 hscale.2.2.2.2
    (hMC B _) J δ hδ
  filter_upwards [hh] with N hN
  exact hN (countingOriginParameter (amplificationMultiplier B) N)
    (countingOriginParameter_bound _ _)
    (countingOriginParameter_step hT.1 N _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/FiniteCountingMean.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem finite_graph_centered_mean
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hM : PrimeReciprocalMertensInput) (hMP : PrimeProductMertensInput)
    (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    {A L : ℕ} {cap : ℝ} (hA : 0 < A) (hL : 10000 ≤ L) (hcap : 0 < cap) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ cap ∧ τ ≤ samplingTau ∧
    ∀ ε : ℝ, 0 < ε → ∃ Cmin : ℝ, 0 ≤ Cmin ∧ ∀ C : ℝ, Cmin ≤ C →
    ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      let T := amplificationMultiplier B
      let z := fun n => binLabel (fun j : Fin (J-1) => primeBin (N : ℝ) J (j.val+1)) ζ n-μ
      (∑ u ∈ range (4*T*N), |(complexEnergy
        (finiteGraphKernel B L T (T/A) (A*T) N u τ C) (fun i => z (u+(i.val+1)))).re|/(A*T : ℕ)) /
          ((T : ℝ)*N) < ε := by
  obtain ⟨τ,hτ,hτcap,hτsmall,hsample⟩ := counting_sampling_actual_scale hFord hSD hSW hM hMP hMC hL hA hcap
  obtain ⟨E,hE,hfluct⟩ := finite_graph_arithmetic_fluctuation hFord hM (by omega : 1 ≤ L) hτ.le hτsmall
  obtain ⟨a,ha,hramp⟩ := finite_ramp_approximation hFord hM (by omega : 1 ≤ L) hτ.le hτsmall
  refine ⟨τ,hτ,hτcap,hτsmall,?_⟩
  intro ε hε
  let d := ε/1024
  have hd : 0 < d := by dsimp [d]; positivity
  let w := d/(a+1)
  have hw : 0 < w := by dsimp [w]; positivity
  have haw : a*w ≤ d := by
    apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : a ≤ a+1) hw.le).trans_eq
    dsimp [w]
    field_simp
  obtain ⟨P,c,hc,D,m,hm,Cmin,Kerror,hCmin,hKerror,hs⟩ := hsample w d hw hd
  refine ⟨Cmin,hCmin,?_⟩
  intro C hC
  have hvalid : ∀ᶠ B : ℕ in atTop, 0 < amplificationMultiplier B ∧
      Real.log (amplificationMultiplier B : ℝ) ≤ (B : ℝ)/10 ∧
      (1/(2*(A : ℝ)))*amplificationMultiplier B ≤ ((amplificationMultiplier B/A : ℕ) : ℝ) := by
    filter_upwards [amplification_sampling_scale,counting_block_scale hA] with B ht hb
    exact ⟨ht.1,ht.2.2.2.2.1,hb.1⟩
  have hMp : ∀ᶠ B : ℕ in atTop, 0 < A*amplificationMultiplier B :=
    (amplification_sampling_scale).mono fun _ h => Nat.mul_pos hA h.1
  have hmodel := counting_model_prefix_mean hMR hMRT hKMT hM hSD hSW hMP hJ ζ hζ μ hμ hmean
    P m hm c (fun d => (hc d).1) D (by positivity : 0 < 1/(2*(A : ℝ))) (by norm_num : (0 : ℝ) < 4)
    (fun N : ℕ => (N : ℝ)) amplificationMultiplier (fun B => amplificationMultiplier B/A)
    countingSmoothingLength (fun B => A*amplificationMultiplier B) L τ C
    tendsto_natCast_atTop_atTop countingSmoothingLength_tendsto countingSmoothingLength_div_tendsto
    hvalid hMp d hd
  have hKlim := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) Kerror
  filter_upwards [hs,hfluct,hramp,hmodel,amplification_sampling_scale,
    amplification_block_size_le_square A,hMp,
    hE.eventually (Iio_mem_nhds hd),hKlim.eventually (Iio_mem_nhds hd),
    (show ∀ᶠ B : ℕ in atTop, (B : ℝ)^2 ≤ Real.exp B from by
      have hh := ((isLittleO_rpow_exp_pos_mul_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      filter_upwards [hh.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with B hb
      have hb' : (B : ℝ)^2/Real.exp B ≤ 1 := by simpa only [Function.comp_apply,one_mul,Real.rpow_two] using hb
      exact (div_le_one (Real.exp_pos (B : ℝ))).mp hb')] with B hs hf hr hmod ht hM2 hM0 he hk hMexp
  let T := amplificationMultiplier B
  have hT : 0 < T := ht.1
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hMb : ((A*T : ℕ) : ℝ) ≤ Real.exp B := (by exact_mod_cast hM2 : ((A*T : ℕ) : ℝ) ≤ (B : ℝ)^2).trans hMexp
  have hfl := hf C T (T/A) (A*T) hT ht.2.1 ht.2.2.1 hM0 hM2 hMb d hd
  have hfl' := (tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N (by omega : 0 < 4*T)) tendsto_id).eventually hfl
  filter_upwards [hs C hC (4*T) d hd,hr T (T/A) (A*T) C w hT ht.2.1 hM0 hM2 hw (4*T) d hd,
    hmod,hfl',eventually_gt_atTop 0] with N hsampleN hrampN hmodelN hflN hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hTN : 0 < (T : ℝ)*N := mul_pos hTr hNr
  let z := fun n => binLabel (fun j : Fin (J-1) => primeBin (N : ℝ) J (j.val+1)) ζ n-μ
  let S := range (4*T*N)
  let f := fun u => finiteGraphLatentError B L T (T/A) (A*T) N u τ C
  let r := fun u => finiteRampCutError B L T (T/A) (A*T) N u τ C w
  let s := fun u => countingArithmeticCutError P m B L T (T/A) (A*T) τ C w c D
    (countingOriginParameter T N u) u
  let q := fun u => |(complexEnergy (countingArithmeticKernel singularSeries P m B L T (T/A) (A*T) u τ C c D
    (countingOriginParameter T N u)) (fun i => z (u+(i.val+1)))).re|/((A*T : ℕ) : ℝ)
  have hfmean : (∑ u ∈ S, f u)/((T : ℝ)*N) < 8*d := by
    have hh := hflN N
    have heq : (∑ u ∈ S, f u)/((T : ℝ)*N) = 4*((∑ u ∈ S, f u)/((4*T*N : ℕ) : ℝ)) := by
      push_cast
      field_simp
    rw [heq]
    exact (mul_lt_mul_of_pos_left hh (by norm_num : (0 : ℝ) < 4)).trans_le (by linarith)
  have hrmean : (∑ u ∈ S, r u)/((T : ℝ)*N) < 2*d := by
    have hh := hrampN (4*T*N) le_rfl
    rw [show (∑ u ∈ S, r u)/((T : ℝ)*N) = ((∑ u ∈ S, r u)/(N : ℝ))/(T : ℝ) by ring]
    apply (div_lt_iff₀ hTr).mpr
    have hawT := mul_le_mul_of_nonneg_right haw hTr.le
    have hdT := mul_le_mul_of_nonneg_left hT1 hd.le
    change (∑ u ∈ S, r u)/(N : ℝ) < a*(T : ℝ)*w+d at hh
    nlinarith
  have hsmean : (∑ u ∈ S, s u)/((T : ℝ)*N) < 9*d := by
    rw [show (∑ u ∈ S, s u)/((T : ℝ)*N) = ((∑ u ∈ S, s u)/(N : ℝ))/(T : ℝ) by ring]
    apply (div_lt_iff₀ hTr).mpr
    have hh := mul_lt_mul_of_pos_left hk (mul_pos (by norm_num : (0 : ℝ) < 4) hTr)
    have hdT := mul_le_mul_of_nonneg_left hT1 hd.le
    change (∑ u ∈ S, s u)/(N : ℝ) < ((4*T : ℕ) : ℝ)*(d+Kerror/(B : ℝ))+d at hsampleN
    push_cast at hsampleN
    nlinarith
  have hqmean : (∑ u ∈ S, q u)/((T : ℝ)*N) < d := by
    have hh := hmodelN (countingOriginParameter T N) (countingOriginParameter_bound T N)
    have hfloor : ⌊(4 : ℝ)*T*N⌋₊ = 4*T*N := by
      have heq : (4 : ℝ)*T*N = ((4*T*N : ℕ) : ℝ) := by push_cast; ring
      rw [heq,Nat.floor_natCast]
    change (∑ u ∈ range ⌊(4 : ℝ)*T*N⌋₊, q u)/((T : ℝ)*N) < d at hh
    rwa [hfloor] at hh
  have hpoint (u : ℕ) := finite_graph_counting_energy_compare P m B L T (T/A) (A*T) N u τ C w c D
    hT hM0 hw (fun i => z (u+(i.val+1))) (fun i => norm_centered_binLabel_le_two _ ζ hζ μ hμ _)
  have hsum := div_le_div_of_nonneg_right (sum_le_sum (fun u (_ : u ∈ S) => hpoint u)) hTN.le
  have hsum' : (∑ u ∈ S, |(complexEnergy (finiteGraphKernel B L T (T/A) (A*T) N u τ C)
      (fun i => z (u+(i.val+1)))).re|/((A*T : ℕ) : ℝ))/((T : ℝ)*N) ≤
      (∑ u ∈ S, q u)/((T : ℝ)*N)+16*((∑ u ∈ S, f u)/((T : ℝ)*N)+
        (∑ u ∈ S, r u)/((T : ℝ)*N)+(∑ u ∈ S, s u)/((T : ℝ)*N)) := by
    change (∑ u ∈ S, |(complexEnergy (finiteGraphKernel B L T (T/A) (A*T) N u τ C)
      (fun i => z (u+(i.val+1)))).re|/((A*T : ℕ) : ℝ))/((T : ℝ)*N) ≤
      (∑ u ∈ S, (q u+16*(f u+r u+s u)))/((T : ℝ)*N) at hsum
    apply hsum.trans_eq
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib]
    ring
  change _ < ε
  have hdε : 305*d < ε := by dsimp [d]; linarith
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoarseCountingRowsDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem coarse_counting_row_energy_proved
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (D : ℕ) (b₀ : Fin m) {η : ℝ} (hη : 0 < η)
    {q : ℕ} [NeZero q] (F : ZMod q → ℝ) (W : ℝ) (hF : ∀ r, |F r| ≤ W)
    (A scale : ℕ → ℝ) (T H R M : ℕ → ℕ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hR : Tendsto R atTop atTop)
    (hRT : Tendsto (fun B => (R B : ℝ)/(T B : ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop, 0 < T B ∧ Real.log (T B) ≤ (B : ℝ)/10 ∧ η*T B ≤ H B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ (a b : Fin m) (σ : ℕ → ℝ) (U : ℕ → ℕ), (∀ u, |σ u| ≤ 3) →
      (∀ u, 0 < U u ∧ U u ≤ T B) → ∀ v : ℕ, v ≤ M B →
      let g := fun k =>
        (binLabel (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ k-μ)*
          (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b₀) k : ℂ)
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        ‖∑ j ∈ range (T B+1),
          ((cutLagWeight (H B) (U u) (fun k =>
            countingTermCoefficient P d m B k c D (T B) (σ u) a b/(k : ℝ)) j : ℝ) : ℂ)*
              (F (j : ZMod q) : ℂ)*g (u+v+j)‖^2) < ε := by
  obtain ⟨C,hC,hsmooth⟩ := counting_lag_upper_smoothing hM hMP P d hm c hc D hη
  obtain ⟨V,hV,hweight⟩ := counting_lag_upper_weight_bound hM hMP P d hm c hc D hη
  let G : ℝ := 2/channelMesh m
  have hG : 0 < G := div_pos (by norm_num) (channelMesh_pos hm)
  have hW : 0 ≤ W := (abs_nonneg (F 0)).trans (hF 0)
  let err := fun B => (W*G*C*(q : ℝ))*((R B : ℝ)/(T B : ℝ))
  have herr : Tendsto err atTop (𝓝 0) := by simpa only [mul_zero] using hRT.const_mul (W*G*C*(q : ℝ))
  have herrsq : Tendsto (fun B => 4*(err B)^2) atTop (𝓝 0) := by
    simpa using (herr.pow 2).const_mul 4
  intro ε hε
  let ν := ε/(16*(V*W)^2+1)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hνsmall : 8*(V*W)^2*ν < ε/2 := by
    dsimp [ν]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 16*(V*W)^2+1)).mpr
    nlinarith
  have hshort := coarse_residue_smoothing_energy_proved hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean hm b₀ (q := q) A scale R (fun B => M B+T B) hA hscale hR ν hν
  filter_upwards [hsmooth,hweight,hshort,hvalid,hR.eventually_gt_atTop 0,
    herrsq.eventually (eventually_lt_nhds (half_pos hε))]
    with B hsm hwt hshort hvalidB hRB herrB
  filter_upwards [hshort,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0] with n hn hX
  intro a b σ U hσ hU v hv g
  let X := A B*scale n
  let I := Ico ⌈X⌉₊ ⌊2*X⌋₊
  let S := range (T B+1)
  let K := fun u => cutLagWeight (H B) (U u) (fun k =>
    countingTermCoefficient P d m B k c D (T B) (σ u) a b/(k : ℝ))
  let α := fun u j => (K u j : ℂ)*(F (j : ZMod q) : ℂ)
  let β := fun u j => residueSmoothed g q (R B) (u+v+j)
  let f := fun u => ∑ j ∈ S, α u j*g (u+v+j)
  have hg : ∀ k, ‖g k‖ ≤ G := fun k => norm_centered_coarse_weight_le _ ζ hζ μ hμ hm B b₀ k
  have happrox (u : ℕ) (_ : u ∈ I) : ‖f u-∑ j ∈ S, α u j*β u j‖ ≤ err B := by
    have hh := hsm (T B) (H B) (U u) (σ u) hvalidB.1 (hU u).1 (hU u).2 hvalidB.2.1 hvalidB.2.2 (hσ u) a b q (R B) (u+v) F g G W hRB hg hF
    change ‖f u-∑ j ∈ S, α u j*β u j‖ ≤ _ at hh
    exact hh.trans_eq (by dsimp [err]; push_cast; ring)
  have hα (u : ℕ) (_ : u ∈ I) (j : ℕ) (_ : j ∈ S) : ‖α u j‖ ≤ V*W/(T B : ℝ) := by
    dsimp only [α]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    have hh := mul_le_mul (hwt (T B) (H B) (U u) (σ u) hvalidB.1 hvalidB.2.1 hvalidB.2.2 (hσ u) a b j)
      (hF (j : ZMod q)) (abs_nonneg _) (by positivity : 0 ≤ V/(T B : ℝ))
    exact hh.trans_eq (by ring)
  have hβ (j : ℕ) (hj : j ∈ S) : (1/X)*(∑ u ∈ I, ‖β u j‖^2) ≤ ν := by
    simpa only [β,I,X,Nat.add_assoc] using
      (hn (v+j) (by have hh := mem_range.mp hj; omega)).le
  have hcard : (I.card : ℝ) ≤ 2*X := by
    dsimp only [I]
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hh := finite_approximation_square_mean I S f α β hX hcard happrox hα hβ
  change (1/X)*(∑ u ∈ I, ‖f u‖^2) < ε
  apply hh.trans_lt
  have hfac : (S.card : ℝ)^2*(V*W/(T B : ℝ))^2 ≤ 4*(V*W)^2 := by
    simpa only [S,card_range,Nat.cast_add,Nat.cast_one] using succ_card_scaled_square hvalidB.1 (V*W)
  have hmul := mul_le_mul_of_nonneg_right hfac hν.le
  have hbound : 4*(err B)^2+2*(S.card : ℝ)^2*(V*W/(T B : ℝ))^2*ν ≤
      4*(err B)^2+8*(V*W)^2*ν := by nlinarith
  exact hbound.trans_lt (by linarith)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoarseCountingConvolutionDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem coarse_counting_convolution_energy_proved
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (D : ℕ) (b₀ : Fin m) {η : ℝ} (hη : 0 < η)
    {q : ℕ} [NeZero q] (F : ZMod q → ℝ) (W : ℝ) (hF : ∀ r, |F r| ≤ W)
    (A scale : ℕ → ℝ) (T H R : ℕ → ℕ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hR : Tendsto R atTop atTop)
    (hRT : Tendsto (fun B => (R B : ℝ)/(T B : ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop, 0 < T B ∧ Real.log (T B) ≤ (B : ℝ)/10 ∧ η*T B ≤ H B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ (a b : Fin m) (σ : ℕ → ℝ), (∀ u, |σ u| ≤ 3) →
      let g := fun k =>
        (binLabel (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ k-μ)*
          (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b₀) k : ℂ)
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        ‖∑ j ∈ range (T B+1),
          ((cutLagWeight (H B) (T B) (fun k =>
            countingTermCoefficient P d m B k c D (T B) (σ u) a b/(k : ℝ)) j : ℝ) : ℂ)*
              (F (j : ZMod q) : ℂ)*g (u+j)‖^2) < ε := by
  obtain ⟨C,hC,hsmooth⟩ := counting_lag_smoothing hM hMP P d hm c hc D hη
  obtain ⟨V,hV,hweight⟩ := counting_lag_weight_bound hM hMP P d hm c hc D hη
  let G : ℝ := 2/channelMesh m
  have hG : 0 < G := div_pos (by norm_num) (channelMesh_pos hm)
  have hW : 0 ≤ W := (abs_nonneg (F 0)).trans (hF 0)
  let err := fun B => (W*G*C*(q : ℝ))*((R B : ℝ)/(T B : ℝ))
  have herr : Tendsto err atTop (𝓝 0) := by simpa only [mul_zero] using hRT.const_mul (W*G*C*(q : ℝ))
  have herrsq : Tendsto (fun B => 4*(err B)^2) atTop (𝓝 0) := by
    simpa using (herr.pow 2).const_mul 4
  intro ε hε
  let ν := ε/(16*(V*W)^2+1)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hνsmall : 8*(V*W)^2*ν < ε/2 := by
    dsimp [ν]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 16*(V*W)^2+1)).mpr
    nlinarith
  have hshort := coarse_residue_smoothing_energy_proved hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean hm b₀ (q := q) A scale R T hA hscale hR ν hν
  filter_upwards [hsmooth,hweight,hshort,hvalid,hR.eventually_gt_atTop 0,
    herrsq.eventually (eventually_lt_nhds (half_pos hε))]
    with B hsm hwt hshort hv hRB herrB
  filter_upwards [hshort,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0] with n hn hX
  intro a b σ hσ g
  let X := A B*scale n
  let I := Ico ⌈X⌉₊ ⌊2*X⌋₊
  let S := range (T B+1)
  let K := fun u => cutLagWeight (H B) (T B) (fun k =>
    countingTermCoefficient P d m B k c D (T B) (σ u) a b/(k : ℝ))
  let α := fun u j => (K u j : ℂ)*(F (j : ZMod q) : ℂ)
  let β := fun u j => residueSmoothed g q (R B) (u+j)
  let f := fun u => ∑ j ∈ S, α u j*g (u+j)
  have hg : ∀ k, ‖g k‖ ≤ G := fun k => norm_centered_coarse_weight_le _ ζ hζ μ hμ hm B b₀ k
  have happrox (u : ℕ) (_ : u ∈ I) : ‖f u-∑ j ∈ S, α u j*β u j‖ ≤ err B := by
    have hh := hsm (T B) (H B) (σ u) hv.1 hv.2.1 hv.2.2 (hσ u) a b q (R B) u F g G W hRB hg hF
    change ‖f u-∑ j ∈ S, α u j*β u j‖ ≤ _ at hh
    exact hh.trans_eq (by dsimp [err]; push_cast; ring)
  have hα (u : ℕ) (_ : u ∈ I) (j : ℕ) (_ : j ∈ S) : ‖α u j‖ ≤ V*W/(T B : ℝ) := by
    dsimp only [α]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    have hh := mul_le_mul (hwt (T B) (H B) (σ u) hv.1 hv.2.1 hv.2.2 (hσ u) a b j)
      (hF (j : ZMod q)) (abs_nonneg _) (by positivity : 0 ≤ V/(T B : ℝ))
    exact hh.trans_eq (by ring)
  have hβ (j : ℕ) (hj : j ∈ S) : (1/X)*(∑ u ∈ I, ‖β u j‖^2) ≤ ν :=
    (hn j (by have hh := mem_range.mp hj; omega)).le
  have hcard : (I.card : ℝ) ≤ 2*X := by
    dsimp only [I]
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hh := finite_approximation_square_mean I S f α β hX hcard happrox hα hβ
  change (1/X)*(∑ u ∈ I, ‖f u‖^2) < ε
  apply hh.trans_lt
  have hfac : (S.card : ℝ)^2*(V*W/(T B : ℝ))^2 ≤ 4*(V*W)^2 := by
    simpa only [S,card_range,Nat.cast_add,Nat.cast_one] using succ_card_scaled_square hv.1 (V*W)
  have hmul := mul_le_mul_of_nonneg_right hfac hν.le
  have hbound : 4*(err B)^2+2*(S.card : ℝ)^2*(V*W/(T B : ℝ))^2*ν ≤
      4*(err B)^2+8*(V*W)^2*ν := by nlinarith
  exact hbound.trans_lt (by linarith)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingForwardEnergyDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem counting_forward_row_energy_proved
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d, 0 < m d)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2)) (D : (Fin 4 →₀ ℕ) → ℕ)
    {η : ℝ} (hη : 0 < η) {q : ℕ} [NeZero q]
    (F : ZMod q → ℝ) (W : ℝ) (hF : ∀ r, |F r| ≤ W)
    (A scale : ℕ → ℝ) (T H R M : ℕ → ℕ) (L : ℕ) (τ C : ℝ)
    (hA : ∀ B, 0 < A B) (hscale : Tendsto scale atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hRT : Tendsto (fun B => (R B : ℝ)/(T B : ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop, 0 < T B ∧ Real.log (T B) ≤ (B : ℝ)/10 ∧ η*T B ≤ H B)
    {V : ℝ} (hV : 0 ≤ V) (hroot : ∀ᶠ B in atTop, independentRootMean B L τ C ≤ V) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ (σ : ℕ → ℝ), (∀ u, |σ u| ≤ 3) → ∀ i : Fin (M B),
      let z := fun k => binLabel (fun j : Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ k-μ
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        ‖countingForwardRow (fun j => F (j : ZMod q)) P m B L (T B) (H B) (M B) u
          τ C c D (σ u) z i‖^2) < ε := by
  let I := CountingFeatureIndex P m
  let K : ℝ := ∑ e : I, V*(2/channelMesh (m e.1.val))
  have hK : 0 ≤ K := sum_nonneg (fun e _ => mul_nonneg hV (by
    exact div_nonneg (by norm_num) (channelMesh_pos (hm e.1.val)).le))
  intro ε hε
  let ν := ε/((Fintype.card I : ℝ)^2*K^2+1)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hsmall : (Fintype.card I : ℝ)^2*K^2*ν < ε := by
    dsimp [ν]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < (Fintype.card I : ℝ)^2*K^2+1)).mpr
    nlinarith
  have hshort (e : I) := coarse_counting_row_energy_proved hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean P e.1.val (hm e.1.val) (c e.1.val) (hc e.1.val)
    (D e.1.val) e.2.1 hη (q := q) F W hF A scale T H R M hA hscale hR hRT hvalid ν hν
  filter_upwards [eventually_all.mpr hshort,hroot,hvalid] with B hshort hrootB hvalidB
  filter_upwards [eventually_all.mpr hshort,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0]
    with n hn hX
  intro σ hσ i z
  let X := A B*scale n
  let S := Ico ⌈X⌉₊ ⌊2*X⌋₊
  let α := fun u (e : I) => (independentRootMean B L τ C : ℂ)*
    (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature (m e.1.val) B e.2.2)
      (u+(i.val+1)) : ℂ)*star (z (u+(i.val+1)))
  let β := fun u (e : I) => countingTermRow (fun j => F (j : ZMod q)) P e.1.val
    (m e.1.val) B (T B) (H B) (M B) u (c e.1.val) (D e.1.val) (σ u) z i e.2.1 e.2.2
  have hα (u : ℕ) (_ : u ∈ S) (e : I) (_ : e ∈ univ) : ‖α u e‖ ≤ K := by
    have hb := norm_centered_coarse_weight_le
      (fun j : Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ hζ μ hμ
      (hm e.1.val) B e.2.2 (u+(i.val+1))
    change ‖z (u+(i.val+1))*
      (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature (m e.1.val) B e.2.2)
        (u+(i.val+1)) : ℂ)‖ ≤ _ at hb
    rw [norm_mul] at hb
    have hn : ‖α u e‖ ≤ V*(2/channelMesh (m e.1.val)) := by
      dsimp only [α]
      rw [mul_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (independentRootMean_nonneg B L τ C),norm_mul,norm_star,mul_comm _ ‖z _‖]
      exact mul_le_mul hrootB hb (by positivity) hV
    exact hn.trans (single_le_sum (fun f _ => mul_nonneg hV
      (div_nonneg (by norm_num) (channelMesh_pos (hm f.1.val)).le)) (mem_univ e))
  have hβ (e : I) (_ : e ∈ univ) : (1/X)*(∑ u ∈ S, ‖β u e‖^2) ≤ ν := by
    have hU : 0 < min (T B) (M B-i.val) ∧ min (T B) (M B-i.val) ≤ T B :=
      ⟨lt_min hvalidB.1 (by omega),min_le_left _ _⟩
    simpa only [X,S,β,countingTermRow,Nat.add_assoc] using
      (hn e e.2.1 e.2.2 σ (fun _ => min (T B) (M B-i.val)) hσ (fun _ => hU)
        (i.val+1) (by omega)).le
  have hh := finite_weighted_square_mean S (univ : Finset I) α β hX hα hβ
  simp only [card_univ] at hh
  have heq (u : ℕ) : countingForwardRow (fun j => F (j : ZMod q)) P m B L
      (T B) (H B) (M B) u τ C c D (σ u) z i = ∑ e : I, α u e*β u e :=
    countingForwardRow_features_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  simp_rw [heq]
  exact hh.trans_lt hsmall

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingPeriodicEnergyDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem counting_periodic_energy_proved
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d, 0 < m d)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2)) (D : (Fin 4 →₀ ℕ) → ℕ)
    {η : ℝ} (hη : 0 < η) {q : ℕ} [NeZero q]
    (F : ZMod q → ℝ) (W : ℝ) (hF : ∀ r, |F r| ≤ W)
    (A scale : ℕ → ℝ) (T H R M : ℕ → ℕ) (L : ℕ) (τ C : ℝ)
    (hA : ∀ B, 0 < A B) (hscale : Tendsto scale atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hRT : Tendsto (fun B => (R B : ℝ)/(T B : ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop, 0 < T B ∧ Real.log (T B) ≤ (B : ℝ)/10 ∧ η*T B ≤ H B)
    (hMpos : ∀ᶠ B in atTop, 0 < M B)
    {V : ℝ} (hV : 0 ≤ V) (hroot : ∀ᶠ B in atTop, independentRootMean B L τ C ≤ V) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ (σ : ℕ → ℝ), (∀ u, |σ u| ≤ 3) →
      let z := fun k => binLabel (fun j : Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ k-μ
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        (‖complexEnergy (countingArithmeticKernel (fun j => F (j : ZMod q)) P m B L
          (T B) (H B) (M B) u τ C c D (σ u))
          (fun i => z (u+(i.val+1)))‖/(M B : ℝ))^2) < ε := by
  intro ε hε
  have hrows := counting_forward_row_energy_proved hKMT hM hSD hSW hMP hJ ζ hζ μ hμ
    hmean P m hm c hc D hη F W hF A scale T H R M L τ C hA hscale hR hRT hvalid hV hroot
    (ε/8) (by positivity)
  filter_upwards [hrows,hMpos] with B hB hMB
  filter_upwards [hB,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0] with n hn hX
  intro σ hσ z
  let S := Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊
  apply (symmetric_energy_square_mean hMB S
    (fun u => countingArithmeticKernel (fun j => F (j : ZMod q)) P m B L
      (T B) (H B) (M B) u τ C c D (σ u))
    (fun u i => z (u+(i.val+1)))
    (fun u i k => countingArithmeticKernel_symm ..)
    (fun u i => countingArithmeticKernel_diag ..) hX
    (fun i => (hn σ hσ i).le)).trans_lt
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingModelMeanDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem counting_model_energy_mean_proved
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d, 0 < m d)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2)) (D : (Fin 4 →₀ ℕ) → ℕ)
    {η : ℝ} (hη : 0 < η)
    (A scale : ℕ → ℝ) (T H R M : ℕ → ℕ) (L : ℕ) (τ C : ℝ)
    (hA : ∀ B, 0 < A B) (hscale : Tendsto scale atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hRT : Tendsto (fun B => (R B : ℝ)/(T B : ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop, 0 < T B ∧ Real.log (T B) ≤ (B : ℝ)/10 ∧ η*T B ≤ H B)
    (hMpos : ∀ᶠ B in atTop, 0 < M B)
    {V : ℝ} (hV : 0 ≤ V) (hroot : ∀ᶠ B in atTop, independentRootMean B L τ C ≤ V) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ (σ : ℕ → ℝ), (∀ u, |σ u| ≤ 3) →
      let z := fun k => binLabel (fun j : Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ k-μ
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        (|(complexEnergy (countingArithmeticKernel singularSeries P m B L
          (T B) (H B) (M B) u τ C c D (σ u))
          (fun i => z (u+(i.val+1)))).re|/(M B : ℝ))) < ε := by
  obtain ⟨K,hK,hbound⟩ := countingPrimeKernel_bounded hM hMP P m hm c hc D
  intro ε hε
  let δ := ε/128
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨q,hq,F,happrox⟩ := countingSiteModel_periodic_approximation hMP hV hK hη hδ
  let : NeZero q := hq
  let W := ∑ r : ZMod q, |F r|
  have hF (r : ZMod q) : |F r| ≤ W := single_le_sum (fun s _ => abs_nonneg (F s)) (mem_univ r)
  let t := ε/8
  have ht : 0 < t := by dsimp [t]; positivity
  have henergy := counting_periodic_energy_proved hKMT hM hSD hSW hMP hJ ζ hζ μ hμ hmean
    P m hm c hc D hη F W hF A scale T H R M L τ C hA hscale hR hRT hvalid hMpos hV hroot
    (t^2) (sq_pos_of_pos ht)
  filter_upwards [henergy,hbound,hvalid,hMpos,hroot] with B henergy hbound hvalidB hMB hrootB
  filter_upwards [henergy,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0] with n hn hX
  intro σ hσ z
  let X := A B*scale n
  let S := Ico ⌈X⌉₊ ⌊2*X⌋₊
  let K₁ := fun u => countingArithmeticKernel singularSeries P m B L (T B) (H B) (M B) u τ C c D (σ u)
  let K₂ := fun u => countingArithmeticKernel (fun j => F (j : ZMod q)) P m B L (T B) (H B) (M B) u τ C c D (σ u)
  let zs := fun u (i : Fin (M B)) => z (u+(i.val+1))
  let f := fun u => complexEnergy (K₂ u) (zs u)/(M B : ℂ)
  have hcard : (S.card : ℝ) ≤ 2*X := by
    dsimp only [S]
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hf : (1/X)*(∑ u ∈ S, ‖f u‖^2) ≤ t^2 := by
    simpa only [f,K₂,zs,norm_div,Complex.norm_natCast] using (hn σ hσ).le
  have hfmean := finite_norm_mean_of_square S f hX ht hcard hf
  have hcut (u : ℕ) : kernelCutNorm (fun i k => K₁ u i k-K₂ u i k) ≤ δ := by
    have hh := happrox P m B L (T B) (H B) (M B) τ C c D (σ u) hvalidB.1 hMB hrootB
      hvalidB.2.2 (fun j _ _ => hbound j (T B) (σ u) (by exact_mod_cast hvalidB.1)
        hvalidB.2.1 (hσ u))
      (fun i => ⟨coefficientPrimeSet B (u+(i.val+1)),by simp [coefficientPrimeSet]⟩)
    exact hh
  have hpoint (u : ℕ) : |(complexEnergy (K₁ u) (zs u)).re|/(M B : ℝ) ≤ ‖f u‖+16*δ := by
    apply (normalized_energy_comparison hMB (K₁ u) (K₂ u) (zs u)
      (fun i => norm_centered_binLabel_le_two _ ζ hζ μ hμ _)).trans
    apply add_le_add
    · simpa only [f,norm_div,Complex.norm_natCast] using
        div_le_div_of_nonneg_right (Complex.abs_re_le_norm (complexEnergy (K₂ u) (zs u))) (Nat.cast_nonneg (M B))
    · exact mul_le_mul_of_nonneg_left (hcut u) (by norm_num)
  change (1/X)*(∑ u ∈ S, |(complexEnergy (K₁ u) (zs u)).re|/(M B : ℝ)) < ε
  calc
    _ ≤ (1/X)*(∑ u ∈ S, (‖f u‖+16*δ)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ => hpoint u)) (by positivity)
    _ = (1/X)*(∑ u ∈ S, ‖f u‖)+(S.card : ℝ)/X*(16*δ) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      ring
    _ ≤ 2*t+(t^2)/(4*t)+2*(16*δ) := by
      apply add_le_add hfmean
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hX).mpr hcard) (by positivity)
    _ < ε := by
      have hdiv : t^2/(4*t) = t/4 := by field_simp
      rw [hdiv]
      dsimp [t,δ]
      linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingPrefixMeanDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem counting_model_prefix_mean_proved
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
  have hlocal (a : ℝ) (ha : 0 < a) := counting_model_energy_mean_proved hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean P m hm c hc D hη (fun B => a*((T B : ℝ)+1)) scale T H R M L τ C
    (fun B => by positivity) hscale hR hRT hvalid hMpos hW.le (hroot.mono fun _ h => h L τ C)
  exact prefix_mean_from_scaled_intervals T scale (hvalid.mono fun _ h => h.1) hscale f hK hV
    (fun _ _ _ _ _ => by dsimp [f]; positivity) hcap hlocal

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/FiniteCountingMeanDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem finite_graph_centered_mean_proved
    (hKMT : CharacterDistanceDivergence) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hM : PrimeReciprocalMertensInput) (hMP : PrimeProductMertensInput)
    (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    {A L : ℕ} {cap : ℝ} (hA : 0 < A) (hL : 10000 ≤ L) (hcap : 0 < cap) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ cap ∧ τ ≤ samplingTau ∧
    ∀ ε : ℝ, 0 < ε → ∃ Cmin : ℝ, 0 ≤ Cmin ∧ ∀ C : ℝ, Cmin ≤ C →
    ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      let T := amplificationMultiplier B
      let z := fun n => binLabel (fun j : Fin (J-1) => primeBin (N : ℝ) J (j.val+1)) ζ n-μ
      (∑ u ∈ range (4*T*N), |(complexEnergy
        (finiteGraphKernel B L T (T/A) (A*T) N u τ C) (fun i => z (u+(i.val+1)))).re|/(A*T : ℕ)) /
          ((T : ℝ)*N) < ε := by
  obtain ⟨τ,hτ,hτcap,hτsmall,hsample⟩ := counting_sampling_actual_scale hFord hSD hSW hM hMP hMC hL hA hcap
  obtain ⟨E,hE,hfluct⟩ := finite_graph_arithmetic_fluctuation hFord hM (by omega : 1 ≤ L) hτ.le hτsmall
  obtain ⟨a,ha,hramp⟩ := finite_ramp_approximation hFord hM (by omega : 1 ≤ L) hτ.le hτsmall
  refine ⟨τ,hτ,hτcap,hτsmall,?_⟩
  intro ε hε
  let d := ε/1024
  have hd : 0 < d := by dsimp [d]; positivity
  let w := d/(a+1)
  have hw : 0 < w := by dsimp [w]; positivity
  have haw : a*w ≤ d := by
    apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : a ≤ a+1) hw.le).trans_eq
    dsimp [w]
    field_simp
  obtain ⟨P,c,hc,D,m,hm,Cmin,Kerror,hCmin,hKerror,hs⟩ := hsample w d hw hd
  refine ⟨Cmin,hCmin,?_⟩
  intro C hC
  have hvalid : ∀ᶠ B : ℕ in atTop, 0 < amplificationMultiplier B ∧
      Real.log (amplificationMultiplier B : ℝ) ≤ (B : ℝ)/10 ∧
      (1/(2*(A : ℝ)))*amplificationMultiplier B ≤ ((amplificationMultiplier B/A : ℕ) : ℝ) := by
    filter_upwards [amplification_sampling_scale,counting_block_scale hA] with B ht hb
    exact ⟨ht.1,ht.2.2.2.2.1,hb.1⟩
  have hMp : ∀ᶠ B : ℕ in atTop, 0 < A*amplificationMultiplier B :=
    (amplification_sampling_scale).mono fun _ h => Nat.mul_pos hA h.1
  have hmodel := counting_model_prefix_mean_proved hKMT hM hSD hSW hMP hJ ζ hζ μ hμ hmean
    P m hm c (fun d => (hc d).1) D (by positivity : 0 < 1/(2*(A : ℝ))) (by norm_num : (0 : ℝ) < 4)
    (fun N : ℕ => (N : ℝ)) amplificationMultiplier (fun B => amplificationMultiplier B/A)
    countingSmoothingLength (fun B => A*amplificationMultiplier B) L τ C
    tendsto_natCast_atTop_atTop countingSmoothingLength_tendsto countingSmoothingLength_div_tendsto
    hvalid hMp d hd
  have hKlim := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) Kerror
  filter_upwards [hs,hfluct,hramp,hmodel,amplification_sampling_scale,
    amplification_block_size_le_square A,hMp,
    hE.eventually (Iio_mem_nhds hd),hKlim.eventually (Iio_mem_nhds hd),
    (show ∀ᶠ B : ℕ in atTop, (B : ℝ)^2 ≤ Real.exp B from by
      have hh := ((isLittleO_rpow_exp_pos_mul_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      filter_upwards [hh.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with B hb
      have hb' : (B : ℝ)^2/Real.exp B ≤ 1 := by simpa only [Function.comp_apply,one_mul,Real.rpow_two] using hb
      exact (div_le_one (Real.exp_pos (B : ℝ))).mp hb')] with B hs hf hr hmod ht hM2 hM0 he hk hMexp
  let T := amplificationMultiplier B
  have hT : 0 < T := ht.1
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hMb : ((A*T : ℕ) : ℝ) ≤ Real.exp B := (by exact_mod_cast hM2 : ((A*T : ℕ) : ℝ) ≤ (B : ℝ)^2).trans hMexp
  have hfl := hf C T (T/A) (A*T) hT ht.2.1 ht.2.2.1 hM0 hM2 hMb d hd
  have hfl' := (tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N (by omega : 0 < 4*T)) tendsto_id).eventually hfl
  filter_upwards [hs C hC (4*T) d hd,hr T (T/A) (A*T) C w hT ht.2.1 hM0 hM2 hw (4*T) d hd,
    hmod,hfl',eventually_gt_atTop 0] with N hsampleN hrampN hmodelN hflN hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hTN : 0 < (T : ℝ)*N := mul_pos hTr hNr
  let z := fun n => binLabel (fun j : Fin (J-1) => primeBin (N : ℝ) J (j.val+1)) ζ n-μ
  let S := range (4*T*N)
  let f := fun u => finiteGraphLatentError B L T (T/A) (A*T) N u τ C
  let r := fun u => finiteRampCutError B L T (T/A) (A*T) N u τ C w
  let s := fun u => countingArithmeticCutError P m B L T (T/A) (A*T) τ C w c D
    (countingOriginParameter T N u) u
  let q := fun u => |(complexEnergy (countingArithmeticKernel singularSeries P m B L T (T/A) (A*T) u τ C c D
    (countingOriginParameter T N u)) (fun i => z (u+(i.val+1)))).re|/((A*T : ℕ) : ℝ)
  have hfmean : (∑ u ∈ S, f u)/((T : ℝ)*N) < 8*d := by
    have hh := hflN N
    have heq : (∑ u ∈ S, f u)/((T : ℝ)*N) = 4*((∑ u ∈ S, f u)/((4*T*N : ℕ) : ℝ)) := by
      push_cast
      field_simp
    rw [heq]
    exact (mul_lt_mul_of_pos_left hh (by norm_num : (0 : ℝ) < 4)).trans_le (by linarith)
  have hrmean : (∑ u ∈ S, r u)/((T : ℝ)*N) < 2*d := by
    have hh := hrampN (4*T*N) le_rfl
    rw [show (∑ u ∈ S, r u)/((T : ℝ)*N) = ((∑ u ∈ S, r u)/(N : ℝ))/(T : ℝ) by ring]
    apply (div_lt_iff₀ hTr).mpr
    have hawT := mul_le_mul_of_nonneg_right haw hTr.le
    have hdT := mul_le_mul_of_nonneg_left hT1 hd.le
    change (∑ u ∈ S, r u)/(N : ℝ) < a*(T : ℝ)*w+d at hh
    nlinarith
  have hsmean : (∑ u ∈ S, s u)/((T : ℝ)*N) < 9*d := by
    rw [show (∑ u ∈ S, s u)/((T : ℝ)*N) = ((∑ u ∈ S, s u)/(N : ℝ))/(T : ℝ) by ring]
    apply (div_lt_iff₀ hTr).mpr
    have hh := mul_lt_mul_of_pos_left hk (mul_pos (by norm_num : (0 : ℝ) < 4) hTr)
    have hdT := mul_le_mul_of_nonneg_left hT1 hd.le
    change (∑ u ∈ S, s u)/(N : ℝ) < ((4*T : ℕ) : ℝ)*(d+Kerror/(B : ℝ))+d at hsampleN
    push_cast at hsampleN
    nlinarith
  have hqmean : (∑ u ∈ S, q u)/((T : ℝ)*N) < d := by
    have hh := hmodelN (countingOriginParameter T N) (countingOriginParameter_bound T N)
    have hfloor : ⌊(4 : ℝ)*T*N⌋₊ = 4*T*N := by
      have heq : (4 : ℝ)*T*N = ((4*T*N : ℕ) : ℝ) := by push_cast; ring
      rw [heq,Nat.floor_natCast]
    change (∑ u ∈ range ⌊(4 : ℝ)*T*N⌋₊, q u)/((T : ℝ)*N) < d at hh
    rwa [hfloor] at hh
  have hpoint (u : ℕ) := finite_graph_counting_energy_compare P m B L T (T/A) (A*T) N u τ C w c D
    hT hM0 hw (fun i => z (u+(i.val+1))) (fun i => norm_centered_binLabel_le_two _ ζ hζ μ hμ _)
  have hsum := div_le_div_of_nonneg_right (sum_le_sum (fun u (_ : u ∈ S) => hpoint u)) hTN.le
  have hsum' : (∑ u ∈ S, |(complexEnergy (finiteGraphKernel B L T (T/A) (A*T) N u τ C)
      (fun i => z (u+(i.val+1)))).re|/((A*T : ℕ) : ℝ))/((T : ℝ)*N) ≤
      (∑ u ∈ S, q u)/((T : ℝ)*N)+16*((∑ u ∈ S, f u)/((T : ℝ)*N)+
        (∑ u ∈ S, r u)/((T : ℝ)*N)+(∑ u ∈ S, s u)/((T : ℝ)*N)) := by
    change (∑ u ∈ S, |(complexEnergy (finiteGraphKernel B L T (T/A) (A*T) N u τ C)
      (fun i => z (u+(i.val+1)))).re|/((A*T : ℕ) : ℝ))/((T : ℝ)*N) ≤
      (∑ u ∈ S, (q u+16*(f u+r u+s u)))/((T : ℝ)*N) at hsum
    apply hsum.trans_eq
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib]
    ring
  change _ < ε
  have hdε : 305*d < ε := by dsimp [d]; linarith
  linarith

end JointDickman

end OAI

end
