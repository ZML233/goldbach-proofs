import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SmallArcEnergy
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMajorant
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientRationalArc
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HistogramProductError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesTruncation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointFourierReflection

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/HyperbolaBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

lemma rectangle_budget_uniform (Q U q : ℕ) (N Z L : ℝ)
    (hN : 0 < N) (hZ : 0 < Z) (hq : 0 < q) (_hL : 0 ≤ L)
    (hlog : Real.log Q ≤ L) (hQU : (Q:ℝ)*U ≤ 2*N)
    (hU : (U:ℝ) ≤ N/Z) (hQ : (Q:ℝ) ≤ 2*N/Z) :
    (Q:ℝ)*Real.log Q*(U:ℝ)^2 + Q*(U:ℝ)^2*Q*(1+Real.log q)/q +
      Q*U*Q + Q*U*q*(1+Real.log Q) ≤
    N^2*(2*L/Z+4*(1+Real.log q)/q+4/Z+2*q*(1+L)/N) := by
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hlogQ : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
  have hN0 := hN.le
  have hZ0 := hZ.le
  have hquad : ((Q:ℝ)*U)^2 ≤ (2*N)^2 :=
    pow_le_pow_left₀ (by positivity) hQU 2
  calc
    _ = ((Q:ℝ)*U)*U*Real.log Q + ((Q:ℝ)*U)^2*(1+Real.log q)/q +
        ((Q:ℝ)*U)*Q + ((Q:ℝ)*U)*q*(1+Real.log Q) := by ring
    _ ≤ (2*N)*(N/Z)*L+(2*N)^2*(1+Real.log q)/q+
        (2*N)*(2*N/Z)+(2*N)*q*(1+L) := by
      gcongr
    _ = _ := by field_simp; ring

lemma rounding_budget_uniform (U H Q : ℕ) (N Z : ℝ)
    (hH : 0 < H) (_hN : 0 ≤ N) (_hZ : 0 < Z)
    (hQU : (Q:ℝ)*U ≤ 2*N) (hQ : (Q:ℝ) ≤ 2*N/Z) :
    ((U/H+1:ℕ):ℝ)*Real.log 4*Q ≤
      N*Real.log 4*(2/(H:ℝ)+2/Z) := by
  have hHR : (0:ℝ) < H := by exact_mod_cast hH
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hwidth := quotient_cell_width U H hH
  calc
    _ ≤ ((U:ℝ)/H+1)*Real.log 4*Q := by gcongr
    _ = Real.log 4*(((Q:ℝ)*U)/H+Q) := by ring
    _ ≤ Real.log 4*((2*N)/(H:ℝ)+2*N/Z) := by gcongr
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticOffDiagonalGraph.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
noncomputable def arithmeticOffDiagonalGraph (B L : ℕ) (τ C : ℝ)
    (T N : ℕ) (F : ℕ → ℂ) : ℝ :=
  (∑ D ∈ (auxiliaryPrimes B).powerset, ∑ A ∈ (auxiliaryPrimes B).powerset,
    ∑ E ∈ (auxiliaryPrimes B).powerset, if GraphCoefficientAdmissible T D A E then
      ∑ n ∈ divisorEdgeNew (∏ p ∈ A, p) (∏ p ∈ E, p) (∏ p ∈ D, p) N (coefficientPairLag D A E),
        arithmeticGraphPairWeight B L τ C (amplificationOuterWeight B) (amplificationInnerWeight T)
          (∏ p ∈ A, p) (∏ p ∈ E, p) (∏ p ∈ D, p) (coefficientPairLag D A E) n *
          (star (F n) * F ((n : ℤ)+coefficientPairLag D A E).toNat).re
      else 0) / (N : ℝ)


theorem firstFormOffDiagonal_graph (B L : ℕ) (τ C : ℝ) (T N : ℕ)
    (hT : T ≤ auxiliaryCutoff B) (F : ℕ → ℂ)
    (hF : ∀ A ∈ (auxiliaryPrimes B).powerset, ∀ n, F ((∏ p ∈ A, p)*n) = F n) :
    firstFormOffDiagonal B L τ C (amplificationOuterWeight B) (amplificationInnerWeight T)
      (fun m => F (m+1)) N = arithmeticOffDiagonalGraph B L τ C T N F := by
  classical
  rw [firstFormOffDiagonal_eq_pairSum]
  unfold arithmeticOffDiagonalGraph
  congr 1
  apply sum_congr rfl
  intro D hD
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro E hE
  have hp (S : Finset ℕ) (hS : S ∈ (auxiliaryPrimes B).powerset) : 0 < ∏ p ∈ S, p :=
    prod_pos (fun p hp => (auxiliaryPrimes_prime B p (mem_powerset.mp hS hp)).pos)
  by_cases hg : GraphCoefficientAdmissible T D A E
  · rw [ite_eq_left hg,ite_eq_right hg.1]
    exact firstFormPairEnergy_graph τ C (amplificationOuterWeight B) (amplificationInnerWeight T)
      (hp A hA) (hp E hE) (hp D hD) hg.2.2.2.1 hg.2.2.2.2 N F (hF A hA) (hF E hE) (hF D hD)
  · rw [ite_eq_right hg]
    by_cases hAE : A = E
    · rw [ite_eq_left hAE]
    · rw [ite_eq_right hAE]
      by_contra hn
      exact hg (nonzero_pairEnergy_admissible τ C (amplificationOuterWeight B)
        (fun m => F (m+1)) N (mem_powerset.mp hD) (mem_powerset.mp hA) (mem_powerset.mp hE) hAE hT hn)

theorem centered_binLabel_offDiagonal_graph {ι : Type*} [Fintype ι]
    (J : ℕ) (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (z : ι → ℂ) (μ : ℂ) (B L : ℕ) (τ C : ℝ) (T : ℕ) (hT : T ≤ auxiliaryCutoff B) :
    ∀ᶠ N : ℕ in atTop,
      firstFormOffDiagonal B L τ C (amplificationOuterWeight B) (amplificationInnerWeight T)
        (fun m => movingBinLabel J k z N (m+1)-μ) N =
      arithmeticOffDiagonalGraph B L τ C T N (fun n => movingBinLabel J k z N n-μ) := by
  filter_upwards [centered_movingBinLabel_invariant J hJ k hk z μ B] with N hN
  exact firstFormOffDiagonal_graph B L τ C T N hT
    (fun n => movingBinLabel J k z N n-μ) hN

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteGraphRegroup.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem finite_graph_regroup {ι κ ν : Type*} [DecidableEq κ] [DecidableEq ν]
    (s : Finset ι) (t : Finset κ) (v : Finset ν) (lag : ι → κ)
    (edge : ι → Finset ν) (w : ι → ν → ℝ) (h : κ → ν → ℝ)
    (hlag : ∀ i ∈ s, lag i ∈ t) (hedge : ∀ i ∈ s, edge i ⊆ v) :
    (∑ i ∈ s, ∑ n ∈ edge i, w i n * h (lag i) n) =
      ∑ n ∈ v, ∑ j ∈ t, (∑ i ∈ s, if lag i = j ∧ n ∈ edge i then w i n else 0) * h j n := by
  symm
  simp_rw [sum_mul]
  calc
    _ = ∑ n ∈ v, ∑ i ∈ s, ∑ j ∈ t,
        (if lag i = j ∧ n ∈ edge i then w i n else 0) * h j n := by
      apply sum_congr rfl
      intro n _
      rw [sum_comm]
    _ = ∑ i ∈ s, ∑ n ∈ v, ∑ j ∈ t,
        (if lag i = j ∧ n ∈ edge i then w i n else 0) * h j n := by rw [sum_comm]
    _ = ∑ i ∈ s, ∑ n ∈ v, if n ∈ edge i then w i n * h (lag i) n else 0 := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro n _
      by_cases hn : n ∈ edge i
      · simp only [hn,and_true,ite_mul,zero_mul]
        simp [hlag i hi]
      · simp [hn]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      calc
        _ = ∑ n ∈ edge i, if n ∈ edge i then w i n * h (lag i) n else 0 := by
          apply (sum_subset (hedge i hi) _).symm
          intro n _ hn
          simp [hn]
        _ = _ := sum_congr rfl (fun n hn => by simp [hn])

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SchwartzFourierProfile.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory
open scoped FourierTransform SchwartzMap

theorem testFourierTransform_eq_fourier (w : ℝ → ℝ) :
    testFourierTransform w = 𝓕 (fun s => (w s : ℂ)) := by
  funext ξ
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun s => by
    dsimp [additivePhase]
    have he : ((2*Real.pi*(-ξ*s) : ℝ) : ℂ)*Complex.I =
        ((-2*Real.pi*s*ξ : ℝ) : ℂ)*Complex.I := by push_cast; ring
    rw [he]
    ring)

theorem schwartz_testFourier_moment (w : 𝓢(ℝ, ℝ)) (k : ℕ) :
    Integrable (fun ξ : ℝ => |ξ|^k*‖testFourierTransform w ξ‖) := by
  let f : 𝓢(ℝ, ℂ) := w.postcompCLM Complex.ofRealCLM
  have he : testFourierTransform w = (⇑(𝓕 f : 𝓢(ℝ, ℂ))) := by
    rw [testFourierTransform_eq_fourier,SchwartzMap.fourier_coe]
    rfl
  rw [he]
  simpa only [Real.norm_eq_abs] using (𝓕 f : 𝓢(ℝ, ℂ)).integrable_pow_mul volume k

theorem schwartz_testFourier_integrable (w : 𝓢(ℝ, ℝ)) :
    Integrable (testFourierTransform w) := by
  let f : 𝓢(ℝ, ℂ) := w.postcompCLM Complex.ofRealCLM
  have he : testFourierTransform w = (⇑(𝓕 f : 𝓢(ℝ, ℂ))) := by
    rw [testFourierTransform_eq_fourier,SchwartzMap.fourier_coe]
    rfl
  rw [he]
  exact (𝓕 f : 𝓢(ℝ, ℂ)).integrable

theorem schwartz_testFourier_inversion (w : 𝓢(ℝ, ℝ)) (s : ℝ) :
    (∫ ξ : ℝ, testFourierTransform w ξ*additivePhase (ξ*s)) = (w s : ℂ) := by
  let f : 𝓢(ℝ, ℂ) := w.postcompCLM Complex.ofRealCLM
  have he : testFourierTransform w = (⇑(𝓕 f : 𝓢(ℝ, ℂ))) := by
    rw [testFourierTransform_eq_fourier,SchwartzMap.fourier_coe]
    rfl
  have hh := congrFun (f.continuous.fourierInv_fourier_eq f.integrable
    (show Integrable (𝓕 (f : ℝ → ℂ)) from (𝓕 f : 𝓢(ℝ, ℂ)).integrable)) s
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at hh
  calc
    _ = ∫ ξ : ℝ, Complex.exp (((-2*Real.pi*ξ*(-s) : ℝ) : ℂ)*Complex.I)*
        (𝓕 (f : ℝ → ℂ)) ξ := by
      rw [he]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun ξ => by
        dsimp [additivePhase]
        have harg : ((2*Real.pi*(ξ*s) : ℝ) : ℂ)*Complex.I =
            ((-2*Real.pi*ξ*(-s) : ℝ) : ℂ)*Complex.I := by push_cast; ring
        rw [harg]
        have hff := congrFun (SchwartzMap.fourier_coe f) ξ
        rw [hff]
        ring)
    _ = _ := by simpa only [smul_eq_mul,f,SchwartzMap.postcompCLM_apply,Complex.ofRealCLM_apply] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FourierProfileTail.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory
open scoped SchwartzMap

theorem norm_integral_tail_le_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) (k : ℕ)
    (hk : Integrable (fun x : ℝ => |x|^k*‖f x‖)) {R : ℝ} (hR : 0 < R) :
    (∫ x in {x : ℝ | R < |x|}, ‖f x‖) ≤ (R^k)⁻¹*(∫ x : ℝ, |x|^k*‖f x‖) := by
  let S : Set ℝ := {x | R < |x|}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hpoint (x : ℝ) (hx : x ∈ S) : ‖f x‖ ≤ (R^k)⁻¹*(|x|^k*‖f x‖) := by
    have hp : R^k ≤ |x|^k := pow_le_pow_left₀ hR.le hx.le k
    calc
      _ = (R^k)⁻¹*(R^k*‖f x‖) := by rw [inv_mul_cancel_left₀ (pow_pos hR k).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (inv_nonneg.mpr (pow_nonneg hR.le k))
  calc
    _ ≤ ∫ x in S, (R^k)⁻¹*(|x|^k*‖f x‖) :=
      setIntegral_mono_on hf.norm.integrableOn (hk.const_mul _).integrableOn hS hpoint
    _ = (R^k)⁻¹*(∫ x in S, |x|^k*‖f x‖) := integral_const_mul _ _
    _ ≤ (R^k)⁻¹*(∫ x : ℝ, |x|^k*‖f x‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact setIntegral_le_integral hk (Filter.Eventually.of_forall (fun x => by positivity))

theorem schwartz_testFourier_tail (w : 𝓢(ℝ, ℝ)) (k : ℕ) {R : ℝ} (hR : 0 < R) :
    (∫ ξ in {ξ : ℝ | R < |ξ|}, ‖testFourierTransform w ξ‖) ≤
      (R^k)⁻¹*(∫ ξ : ℝ, |ξ|^k*‖testFourierTransform w ξ‖) :=
  norm_integral_tail_le_moment (schwartz_testFourier_integrable w) k
    (schwartz_testFourier_moment w k) hR

theorem schwartz_testFourier_linear_moment (w : 𝓢(ℝ, ℝ)) :
    Integrable (fun ξ : ℝ => ‖testFourierTransform w ξ‖*(1+|ξ|)) := by
  have h0 := schwartz_testFourier_moment w 0
  have h1 := schwartz_testFourier_moment w 1
  apply (h0.add h1).congr
  exact Filter.Eventually.of_forall (fun ξ => by
    simp only [Pi.add_apply,pow_zero,one_mul,pow_one]
    ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/IntegratedSampledError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap

theorem schwartz_weighted_linear_error (w : 𝓢(ℝ,ℝ)) (H : ℝ → ℂ)
    {A D : ℝ} (hD : 0 ≤ D) (hH : ∀ ξ, ‖H ξ‖ ≤ A*(1+|ξ|)+D) :
    ‖∫ ξ : ℝ, testFourierTransform w ξ*H ξ‖ ≤
      (A+D)*(∫ ξ : ℝ, ‖testFourierTransform w ξ‖*(1+|ξ|)) := by
  calc
    _ ≤ ∫ ξ : ℝ, (A+D)*(‖testFourierTransform w ξ‖*(1+|ξ|)) := by
      apply norm_integral_le_of_norm_le ((schwartz_testFourier_linear_moment w).const_mul (A+D))
      filter_upwards [] with ξ
      rw [norm_mul]
      have he : A*(1+|ξ|)+D ≤ (A+D)*(1+|ξ|) := by
        nlinarith [mul_nonneg hD (abs_nonneg ξ)]
      exact (mul_le_mul_of_nonneg_left ((hH ξ).trans he) (norm_nonneg _)).trans_eq (by ring)
    _ = _ := integral_const_mul _ _

theorem manuscript_to_sampled_integral_error {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J₁ J₂ : Finset (Fin (channelFineCount m B)))
    (g₁ g₂ : (auxiliaryPrimes B → Bool) → ℝ)
    (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1)
    (F₁ F₂ : ℝ → ℝ → ℂ) {M₁ M₂ L₁ L₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hF₁ : ∀ ξ, ∀ i ∈ J₁, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₁ ξ x‖ ≤ M₁)
    (hF₂ : ∀ ξ, ∀ i ∈ J₂, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₂ ξ x‖ ≤ M₂)
    (hI₁ : ∀ ξ, ∀ i ∈ J₁, IntervalIntegrable (F₁ ξ) volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hI₂ : ∀ ξ, ∀ i ∈ J₂, IntervalIntegrable (F₂ ξ) volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hLip₁ : ∀ ξ, ∀ i ∈ J₁, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F₁ ξ u-F₁ ξ v‖ ≤ (L₁*(1+|ξ|))*|u-v|)
    (hLip₂ : ∀ ξ, ∀ i ∈ J₂, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F₂ ξ u-F₂ ξ v‖ ≤ (L₂*(1+|ξ|))*|u-v|)
    (P : ZMod q → Prop) [DecidablePred P] (w : 𝓢(ℝ,ℝ)) :
    ‖∫ ξ : ℝ, testFourierTransform w ξ*
      (oppositeProductSum P (manuscriptFourier m B q J₁ g₁ (F₁ ξ))
          (manuscriptFourier m B q J₂ g₂ (F₂ ξ))-
        oppositeProductSum P
          (sampledProjectedFourier m B q J₁ g₁ (fun i => F₁ ξ (channelLower (channelFineCount m B) i)))
          (sampledProjectedFourier m B q J₂ g₂ (fun i => F₂ ξ (channelLower (channelFineCount m B) i))))‖ ≤
      (2*Real.sqrt (manuscriptAmplitudeEnergy m B q J₁)*Real.sqrt (manuscriptAmplitudeEnergy m B q J₂)*
          channelMesh (channelFineCount m B)*(L₁*M₂+M₁*L₂)+
        M₁*M₂*(Real.sqrt (manuscriptResidueEnergy m B q J₁ g₁)*Real.sqrt (manuscriptAmplitudeEnergy m B q J₂)+
          Real.sqrt (manuscriptAmplitudeEnergy m B q J₁)*Real.sqrt (manuscriptResidueEnergy m B q J₂ g₂)))*
        (∫ ξ : ℝ, ‖testFourierTransform w ξ‖*(1+|ξ|)) := by
  apply schwartz_weighted_linear_error w
  · positivity
  · intro ξ
    have hh := manuscript_to_sampled_product_error hm hB J₁ J₂ g₁ g₂ hg₁ hg₂ (F₁ ξ) (F₂ ξ)
      hM₁ hM₂ (mul_nonneg hL₁ (by positivity)) (mul_nonneg hL₂ (by positivity))
      (hF₁ ξ) (hF₂ ξ) (hI₁ ξ) (hI₂ ξ) (hLip₁ ξ) (hLip₂ ξ) P
    exact hh.trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/EndpointSupportSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem signedSplitProductMass_eq_zero_of_not_mem (P : Finset ℕ) (g : Finset ℕ → ℝ)
    {n : ℕ} (hn : n ∉ primeSplitProductSupport P) : signedSplitProductMass P g n = 0 := by
  classical
  have hp : ∀ A ∈ P.powerset, (∏ p ∈ A, p) ≠ n := by
    intro A hA hprod
    exact hn (mem_image.mpr ⟨A,hA,hprod⟩)
  have hz (S : Finset ℕ) : splitProductMass P S n = 0 := by
    unfold splitProductMass
    apply sum_eq_zero
    intro A hA
    simp only [hp A hA,ite_false,mul_zero]
  simp only [signedSplitProductMass,hz,mul_zero,sum_const_zero]

theorem endpointFourierSum_eq_support {B : ℕ} {a b N : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hN : 0 < N)
    (g : Finset ℕ → ℝ) (w : ℝ → ℝ)
    (hsupp : ∀ x, x ≤ a ∨ b < x → w x = 0) (θ : ℝ) :
    endpointFourierSum B a b N g w θ =
      ∑ n ∈ primeSplitProductSupport (auxiliaryPrimes B),
        (signedSplitProductMass (auxiliaryPrimes B) g n*w (n/N) : ℝ)*additivePhase ((n : ℝ)*θ) := by
  classical
  let S := Ioc ⌊a*N⌋₊ ⌊b*N⌋₊
  let P := primeSplitProductSupport (auxiliaryPrimes B)
  let f := fun n : ℕ => (signedSplitProductMass (auxiliaryPrimes B) g n*w (n/N) : ℝ)*
    additivePhase ((n : ℝ)*θ)
  have hzero (n : ℕ) (hn : n ∉ S) : w (n/N) = 0 := by
    apply hsupp
    by_contra! hc
    apply hn
    have hb := ha.trans_le hab
    exact mem_Ioc.mpr ⟨(Nat.floor_lt (mul_pos ha hN).le).mpr ((lt_div_iff₀ hN).mp hc.1),
      (Nat.le_floor_iff (mul_pos hb hN).le).mpr ((div_le_iff₀ hN).mp hc.2)⟩
  change (∑ n ∈ S, f n) = ∑ n ∈ P, f n
  calc
    _ = ∑ n ∈ S ∩ P, f n := by
      symm
      apply sum_subset inter_subset_left
      intro n hn hnot
      have hnP : n ∉ P := fun hnP => hnot (mem_inter.mpr ⟨hn,hnP⟩)
      simp [f,signedSplitProductMass_eq_zero_of_not_mem _ _ hnP]
    _ = ∑ n ∈ P, f n := by
      apply sum_subset inter_subset_right
      intro n hn hnot
      have hnS : n ∉ S := fun hnS => hnot (mem_inter.mpr ⟨hnS,hn⟩)
      simp [f,hzero n hnS]

theorem endpointFourierSum_histogram {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (hcut : q ≤ auxiliaryCutoff B)
    {a b N : ℝ} (ha : 0 < a) (hab : a ≤ b) (hN : 0 < N)
    (g : (auxiliaryPrimes B → Bool) → ℝ) (w : ℝ → ℝ)
    (hsupp : ∀ x, x ≤ a ∨ b < x → w x = 0)
    (hlog : ∀ k ∈ primeSplitProductSupport (auxiliaryPrimes B), w (k/N) ≠ 0 →
      Real.log k/B ∈ Set.Ioc (1/2 : ℝ) 3)
    (h : ZMod q) (ν : ℝ) :
    endpointFourierSum B a b N (subsetSiteTest (auxiliaryPrimes B) g) w (h.val/(q : ℝ)+ν) =
      manuscriptFourier m B q
        (histogramWindowCells (channelFineCount m B) (Real.log (a*N)/B) (Real.log (b*N)/B))
        g (logOscillatoryTest w B N (ν*N)) h := by
  rw [endpointFourierSum_eq_support ha hab hN _ w hsupp]
  apply endpoint_histogram_window_identity hm hB hcut hN
  intro k hk hw
  refine ⟨hlog k hk hw,?_⟩
  have hb := ha.trans_le hab
  have hx : a < (k : ℝ)/N ∧ (k : ℝ)/N ≤ b := by
    constructor
    · by_contra he
      exact hw (hsupp _ (Or.inl (le_of_not_gt he)))
    · by_contra he
      exact hw (hsupp _ (Or.inr (lt_of_not_ge he)))
  have hk0 : (0 : ℝ) < k := (mul_pos ha hN).trans ((lt_div_iff₀ hN).mp hx.1)
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  exact ⟨div_le_div_of_nonneg_right
    (Real.log_le_log (mul_pos ha hN) ((lt_div_iff₀ hN).mp hx.1).le) hB0.le,
    div_le_div_of_nonneg_right
      (Real.log_le_log hk0 ((div_le_iff₀ hN).mp hx.2)) hB0.le⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SmallArcModel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory Function Finset
open scoped Topology

noncomputable def smallMajorArcModel (B j : ℕ) [NeZero j] (X : ℝ) (Q : ℕ)
    (F W : ℝ → ℂ) (a : ℕ+ → ℂ) : ℂ :=
  (1/(j : ℂ))*∑ q ∈ positiveDenominators (B^12), if (q : ℕ) ≤ Q then
    ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then a q*
      ∫ ξ in -(B : ℝ)^13..(B : ℝ)^13,
        F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*W ξ
    else 0 else 0

theorem smallArcSum_fourierModel (B j : ℕ) [NeZero j] {X : ℝ} (hX : 0 < X)
    (Q : ℕ) (F W : ℝ → ℂ) (a : ℕ+ → ℂ) :
    smallArcSum B j X Q (fun q h x => F x*((X : ℂ)*a q*
      W ((j : ℝ)*X*(x-(h.val : ℝ)/(j*(q : ℕ) : ℕ))))) =
      smallMajorArcModel B j X Q F W a := by
  have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne j
  have hjC : (j : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne j
  have hXC : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  unfold smallArcSum smallMajorArcModel
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  split_ifs with hq
  · rw [mul_sum]
    apply sum_congr rfl
    intro h _
    split_ifs
    · dsimp only
      have hc := local_arc_change_variables hjR hX.ne'
        ((h.val : ℝ)/(j*(q : ℕ) : ℕ)) ((B : ℝ)^13)
        (fun x => F x*((X : ℂ)*a q*W ((j : ℝ)*X*(x-(h.val : ℝ)/(j*(q : ℕ) : ℕ)))))
      have he (ξ : ℝ) : (j : ℝ)*X*
          ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X)-
            (h.val : ℝ)/(j*(q : ℕ) : ℕ)) = ξ := by field_simp; ring
      simp_rw [he] at hc
      have hm : (fun ξ : ℝ => F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*
          ((X : ℂ)*a q*W ξ)) = fun ξ => ((X : ℂ)*a q)*
            (F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*W ξ) := by
        funext ξ
        ring
      rw [hm,intervalIntegral.integral_const_mul] at hc
      push_cast at hc ⊢
      have hs := congrArg (fun z : ℂ => (X : ℂ)⁻¹*z) hc
      simp only [← mul_assoc,inv_mul_cancel₀ hXC,one_mul] at hs
      have hz : (X : ℂ)⁻¹*(j : ℂ)*X = j := by field_simp
      rw [hz] at hs
      simp only [mul_assoc] at hs ⊢
      rw [one_div,hs,inv_mul_cancel_left₀ hjC]
    · simp
  · simp

theorem smallMajorArc_energy_approximation :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X →
      ∀ j : ℕ, ∀ (_ : NeZero j), ∀ Q : ℕ,
      ∀ F G H W : ℝ → ℂ, Continuous F → Continuous G → Continuous H → Continuous W →
      Periodic F 1 → Periodic G 1 → Periodic (fun x => F x*G x*H x) 1 →
      ∀ a : ℕ+ → ℂ, ∀ E : ℝ, 0 ≤ E →
      (∀ q ∈ positiveDenominators (B^12), (q : ℕ) ≤ Q →
        ∀ h : ZMod (j*(q : ℕ)), h.val.Coprime (q : ℕ) →
        ∀ ξ : ℝ, |ξ| ≤ (B : ℝ)^13 →
        ‖H ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))-(X : ℂ)*a q*W ξ‖ ≤ E) →
      ‖(∫ x in smallMajorArcRegion B j X Q, F x*G x*H x)-
        smallMajorArcModel B j X Q (fun x => F x*G x) W a‖ ≤
        E/2*((∫ x in (0 : ℝ)..1, ‖F x‖^2)+(∫ x in (0 : ℝ)..1, ‖G x‖^2)) := by
  filter_upwards [smallArcSum_error_bound] with B hB
  intro X hX hlog j hj Q F G H W hF hG hH hW hpF hpG hp a E hE he
  let : NeZero j := hj
  have hjX : 0 < (j : ℝ)*X := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne j)) hX
  have hh := hB X hX hlog j hj Q F G H hF hG hH hpF hpG hp
    (fun q h x => (X : ℂ)*a q*W ((j : ℝ)*X*(x-(h.val : ℝ)/(j*(q : ℕ) : ℕ))))
    (fun q h => continuous_const.mul (hW.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))) E hE (by
      intro q hq hqQ h hcop x hx
      let ξ := (j : ℝ)*X*(x-(h.val : ℝ)/(j*(q : ℕ) : ℕ))
      have hξ : |ξ| ≤ (B : ℝ)^13 := by
        apply abs_le.mpr
        constructor
        · dsimp [ξ]
          have ht := mul_le_mul_of_nonneg_left hx.1 hjX.le
          have hc : (j : ℝ)*X*((B : ℝ)^13/(j*X)) = (B : ℝ)^13 :=
            mul_div_cancel₀ _ hjX.ne'
          nlinarith
        · dsimp [ξ]
          have ht := mul_le_mul_of_nonneg_left hx.2 hjX.le
          have hc : (j : ℝ)*X*((B : ℝ)^13/(j*X)) = (B : ℝ)^13 :=
            mul_div_cancel₀ _ hjX.ne'
          nlinarith
      have hxξ : (h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X) = x := by
        dsimp [ξ]
        rw [mul_div_cancel_left₀ _ hjX.ne']
        ring
      simpa only [hxξ] using he q hq hqQ h hcop ξ hξ)
  rw [smallArcSum_fourierModel B j hX Q (fun x => F x*G x) W a] at hh
  exact hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FrozenSmallArcIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory Function
open scoped Topology ArithmeticFunction.Moebius SchwartzMap FourierTransform

theorem schwartz_testFourier_continuous (w : 𝓢(ℝ,ℝ)) : Continuous (testFourierTransform w) := by
  let f : 𝓢(ℝ,ℂ) := w.postcompCLM Complex.ofRealCLM
  have he : testFourierTransform w = (⇑(𝓕 f : 𝓢(ℝ,ℂ))) := by
    rw [testFourierTransform_eq_fourier,SchwartzMap.fourier_coe]
    rfl
  rw [he]
  exact (𝓕 f : 𝓢(ℝ,ℂ)).continuous

theorem coefficient_frozen_smallMajorArc_integral_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X →
      Real.log X ∈ Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B) →
      ∀ j : ℕ, ∀ (_ : NeZero j), ∀ Q : ℕ,
      ∀ (w : 𝓢(ℝ,ℝ)) (w' : ℝ → ℝ) (M N : ℝ), 0 ≤ M → 0 ≤ N →
      (∀ x, HasDerivAt w (w' x) x) → Continuous w' →
      (∀ x, |w x| ≤ M) → (∀ x, |w' x| ≤ N) →
      (∀ x, x ≤ a ∨ b < x → w x = 0) →
      ∀ F G : ℝ → ℂ, Continuous F → Continuous G → Periodic F 1 → Periodic G 1 →
      ‖(∫ x in smallMajorArcRegion B j X Q,
          F x*G x*smoothCoefficientAdditiveSum B X (-(j : ℝ)*x) w)-
        smallMajorArcModel B j X Q (fun x => F x*G x) ((fun ξ => (coefficientDensity c H B (Real.log X/B) : ℂ)*testFourierTransform w ξ))
          (fun q => (μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))‖ ≤
        (X*((K*b*(2*M+(N+2*Real.pi*M)*(b-a)))*(B : ℝ)^(-50 : ℝ)+C*M/B))/2*
          ((∫ x in (0 : ℝ)..1, ‖F x‖^2)+(∫ x in (0 : ℝ)..1, ‖G x‖^2)) := by
  obtain ⟨c,hc,hcpos,H,K,hK,hcoeff⟩ := coefficient_frozen_majorArc_law hSD hSW hM hMP
  refine ⟨c,hc,hcpos,H,K,hK,?_⟩
  intro a b ha hab
  obtain ⟨C,hC,hcoeff⟩ := hcoeff a b ha hab
  refine ⟨C,hC,?_⟩
  filter_upwards [hcoeff,smallMajorArc_energy_approximation,eventually_ge_atTop 1]
    with B hcoeffB happrox hB
  intro X hX hlog j hj Q w w' M N hM0 hN0 hw hw' hwb hw'b hsupp F G hF hG hpF hpG
  let : NeZero j := hj
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hCoeff : Continuous (fun x => smoothCoefficientAdditiveSum B X (-(j : ℝ)*x) w) :=
    (smoothCoefficientAdditiveSum_continuous B ha.le hab hX hsupp).comp
      (continuous_const.mul continuous_id)
  have hW : Continuous (fun ξ => (coefficientDensity c H B (Real.log X/B) : ℂ)*testFourierTransform w ξ) :=
    continuous_const.mul (schwartz_testFourier_continuous w)
  let D : ℝ := K*b*(2*M+(N+2*Real.pi*M)*(b-a))
  have hD : 0 ≤ D := by dsimp [D]; have hb := ha.trans_le hab; positivity
  have hbound := happrox X hX hlog.1 j hj Q F G
    (fun x => smoothCoefficientAdditiveSum B X (-(j : ℝ)*x) w)
    ((fun ξ => (coefficientDensity c H B (Real.log X/B) : ℂ)*testFourierTransform w ξ)) hF hG hCoeff hW hpF hpG
    ((hpF.mul hpG).mul (smoothCoefficientAdditiveSum_periodic B j X w))
    (fun q => (μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))
    (X*(D*(B : ℝ)^(-50 : ℝ)+C*M/B)) (by positivity) (by
      intro q hq _hqQ h hh ξ hξ
      have hq12 : (q : ℝ) ≤ (B : ℝ)^12 := by
        exact_mod_cast (mem_positiveDenominators (B^12) q).mp hq
      have hq15 : (q : ℝ) ≤ (B : ℝ)^(15 : ℝ) := by
        rw [Real.rpow_ofNat]
        exact hq12.trans (pow_le_pow_right₀ hB1 (by norm_num : 12 ≤ 15))
      have hξ14 : |ξ| ≤ (B : ℝ)^(14 : ℝ) := by
        rw [Real.rpow_ofNat]
        exact hξ.trans (pow_le_pow_right₀ hB1 (by norm_num : 13 ≤ 14))
      let p := (arcLiftEquiv j (q : ℕ)).symm h
      have he : arcLiftEquiv j (q : ℕ) p = h := (arcLiftEquiv j (q : ℕ)).apply_symm_apply h
      have hr : p.2.val.Coprime (q : ℕ) :=
        (arcLiftEquiv_coprime p.1 p.2).mp (by rw [he]; exact hh)
      have ht := hcoeffB X hX hlog j (q : ℕ) hq15 p.1 p.2 hr
        w w' M N ξ hM0 hN0 hw hw' hwb hw'b hsupp hξ14
      rw [he] at ht
      exact ht)
  exact hbound

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedFourierTruncation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory Set
open scoped SchwartzMap

theorem schwartz_weighted_truncation (w : 𝓢(ℝ,ℝ)) (F : ℝ → ℂ)
    (hF : Continuous F) {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    (hbound : ∀ ξ, ‖F ξ‖ ≤ M) (k : ℕ) :
    ‖(∫ ξ : ℝ, testFourierTransform w ξ*F ξ)-
      (∫ ξ in -R..R, testFourierTransform w ξ*F ξ)‖ ≤
      M*(R^k)⁻¹*(∫ ξ : ℝ, |ξ|^k*‖testFourierTransform w ξ‖) := by
  let f := fun ξ : ℝ => testFourierTransform w ξ*F ξ
  have hf : Integrable f := (schwartz_testFourier_integrable w).mul_bdd
    hF.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hsplit := integral_add_compl (s := Icc (-R) R) measurableSet_Icc hf
  have hi : (∫ ξ in -R..R, f ξ) = ∫ ξ in Icc (-R) R, f ξ := by
    rw [intervalIntegral.integral_of_le (by linarith),integral_Icc_eq_integral_Ioc]
  have hs : (Icc (-R) R)ᶜ = {ξ : ℝ | R < |ξ|} := by
    ext ξ
    simp only [mem_compl_iff,mem_Icc,mem_ofPred_eq,not_and_or,not_le,lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
  change ‖(∫ ξ : ℝ, f ξ)-(∫ ξ in -R..R, f ξ)‖ ≤ _
  rw [hi,← hsplit,add_sub_cancel_left,hs]
  calc
    _ ≤ ∫ ξ in {ξ : ℝ | R < |ξ|}, M*‖testFourierTransform w ξ‖ := by
      apply norm_integral_le_of_norm_le ((schwartz_testFourier_integrable w).norm.const_mul M).integrableOn
      filter_upwards [] with ξ
      dsimp [f]
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hbound ξ) (norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = M*(∫ ξ in {ξ : ℝ | R < |ξ|}, ‖testFourierTransform w ξ‖) := integral_const_mul _ _
    _ ≤ M*((R^k)⁻¹*(∫ ξ : ℝ, |ξ|^k*‖testFourierTransform w ξ‖)) :=
      mul_le_mul_of_nonneg_left (schwartz_testFourier_tail w k hR) hM
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FullSmallArcModel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap

noncomputable def fullSmallMajorArcModel (B j : ℕ) [NeZero j] (X : ℝ) (Q : ℕ)
    (F W : ℝ → ℂ) (a : ℕ+ → ℂ) : ℂ :=
  (1/(j : ℂ))*∑ q ∈ positiveDenominators (B^12), if (q : ℕ) ≤ Q then
    ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then a q*
      ∫ ξ : ℝ, F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*W ξ
    else 0 else 0

theorem smallArcModel_full_error {B j : ℕ} [NeZero j] (hB : 0 < B)
    (X : ℝ) (Q : ℕ) (F : ℝ → ℂ) (hF : Continuous F)
    (w : 𝓢(ℝ,ℝ)) (a : ℕ+ → ℂ) (ha : ∀ q, ‖a q‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, ‖F x‖ ≤ M) (k : ℕ) :
    ‖fullSmallMajorArcModel B j X Q F (testFourierTransform w) a-
      smallMajorArcModel B j X Q F (testFourierTransform w) a‖ ≤
      ((B^12 : ℕ) : ℝ)*((B^12 : ℕ)+1)*
        (M*(((B : ℝ)^13)^k)⁻¹*(∫ ξ : ℝ, |ξ|^k*‖testFourierTransform w ξ‖)) := by
  classical
  let E := M*(((B : ℝ)^13)^k)⁻¹*(∫ ξ : ℝ, |ξ|^k*‖testFourierTransform w ξ‖)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let I := fun q : ℕ+ => fun h : ZMod (j*(q : ℕ)) =>
    ∫ ξ : ℝ, F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*testFourierTransform w ξ
  let J := fun q : ℕ+ => fun h : ZMod (j*(q : ℕ)) =>
    ∫ ξ in -(B : ℝ)^13..(B : ℝ)^13,
      F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*testFourierTransform w ξ
  have hlocal (q : ℕ+) (h : ZMod (j*(q : ℕ))) : ‖I q h-J q h‖ ≤ E := by
    have hh := schwartz_weighted_truncation w
      (fun ξ : ℝ => F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X)))
      (hF.comp (continuous_const.add (continuous_id.div_const _))) hM
      (pow_pos (show (0 : ℝ) < B by exact_mod_cast hB) 13) (fun ξ => hbound _) k
    simpa only [I,J,E,mul_comm] using hh
  have hsum := reducedArc_sum_error (B^12) j
    (fun q h => if (q : ℕ) ≤ Q then a q*I q h else 0)
    (fun q h => if (q : ℕ) ≤ Q then a q*J q h else 0) hE (by
      intro q _ h _
      by_cases hq : (q : ℕ) ≤ Q
      · simp only [hq,ite_true,← mul_sub,norm_mul]
        exact (mul_le_mul (ha q) (hlocal q h) (norm_nonneg _) (by norm_num)).trans_eq (one_mul E)
      · simp only [hq,ite_false,sub_self,norm_zero]
        exact hE)
  have hnormalize (V : (q : ℕ+) → ZMod (j*(q : ℕ)) → ℂ) :
      (∑ q ∈ positiveDenominators (B^12), if (q : ℕ) ≤ Q then
        ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then a q*V q h else 0 else 0) =
      ∑ q ∈ positiveDenominators (B^12),
        ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then
          (if (q : ℕ) ≤ Q then a q*V q h else 0) else 0 := by
    apply sum_congr rfl
    intro q _
    by_cases hq : (q : ℕ) ≤ Q <;> simp [hq]
  change ‖(1/(j : ℂ))*(∑ q ∈ positiveDenominators (B^12), if (q : ℕ) ≤ Q then
      ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then a q*I q h else 0 else 0)-
    (1/(j : ℂ))*(∑ q ∈ positiveDenominators (B^12), if (q : ℕ) ≤ Q then
      ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then a q*J q h else 0 else 0)‖ ≤ _
  rw [hnormalize I,hnormalize J,← mul_sub,norm_mul,norm_div,norm_one,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  have hj : (j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne j
  dsimp [E]
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FullArcDenominators.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

theorem fullSmallMajorArcModel_denominators {B j Q : ℕ} [NeZero j]
    (hQ : Q ≤ B^12) (X : ℝ) (F W : ℝ → ℂ) (a : ℕ+ → ℂ) :
    fullSmallMajorArcModel B j X Q F W a =
      (1/(j : ℂ))*∑ q ∈ positiveDenominators Q, a q*
        ∑ r : ZMod (j*(q : ℕ)), if r.val.Coprime (q : ℕ) then
          ∫ ξ : ℝ, F ((r.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*W ξ else 0 := by
  classical
  have hf : (positiveDenominators (B^12)).filter (fun q : ℕ+ => (q : ℕ) ≤ Q) = positiveDenominators Q := by
    ext q
    simp only [mem_filter,mem_positiveDenominators]
    exact ⟨And.right,fun h => ⟨h.trans hQ,h⟩⟩
  unfold fullSmallMajorArcModel
  rw [← sum_filter,hf]
  congr 1
  apply sum_congr rfl
  intro q _
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  split_ifs <;> simp only [mul_zero]

theorem fullSmallMajorArcModel_scalar_denominators {B j Q : ℕ} [NeZero j]
    (hQ : Q ≤ B^12) (X : ℝ) (F W : ℝ → ℂ) (a : ℕ+ → ℂ) (c : ℂ) :
    fullSmallMajorArcModel B j X Q F (fun ξ => c*W ξ) a =
      (c/(j : ℂ))*∑ q ∈ positiveDenominators Q, a q*
        ∑ r : ZMod (j*(q : ℕ)), if r.val.Coprime (q : ℕ) then
          ∫ ξ : ℝ, W ξ*F ((r.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X)) else 0 := by
  rw [fullSmallMajorArcModel_denominators hQ]
  have hi (q : ℕ+) (r : ZMod (j*(q : ℕ))) :
      (∫ ξ : ℝ, F ((r.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*(c*W ξ)) =
        c*(∫ ξ : ℝ, W ξ*F ((r.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ξ => by ring)
  simp_rw [hi]
  simp only [div_eq_mul_inv,mul_sum,mul_ite,mul_zero]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro r _
  split_ifs <;> ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RetainedErrorSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology ArithmeticFunction.Moebius

theorem sum_positiveDenominators_Icc {E : Type*} [AddCommMonoid E] (Q : ℕ)
    (f : ℕ → E) :
    (∑ q ∈ positiveDenominators Q, f (q : ℕ)) = ∑ q ∈ Icc 1 Q, f q := by
  classical
  calc
    _ = ∑ q ∈ (range (Q+1)).filter (fun n => 0 < n), f q := sum_subtype_eq_sum_filter f
    _ = _ := by congr 1; ext n; simp; omega

noncomputable def retainedErrorSum (B j Q : ℕ) (E : ℕ+ → ℂ) : ℂ :=
  ((B : ℂ)/j)*∑ q ∈ positiveDenominators Q, ((μ (q : ℕ) : ℂ)/(q : ℕ).totient)*E q

theorem retainedErrorSum_bound (B j Q : ℕ) (E : ℕ+ → ℂ)
    {A : ℝ} (_hA : 0 ≤ A)
    (hE : ∀ q ∈ positiveDenominators Q,
      ‖E q‖ ≤ ((j*(q : ℕ) : ℕ)/(Nat.totient (j*(q : ℕ)) : ℝ))*A) :
    ‖retainedErrorSum B j Q E‖ ≤ ((B : ℝ)/j)*kernelDenominatorSum j Q*A := by
  have hw (q : ℕ+) : ‖(μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ)‖ ≤ 1/((q : ℕ).totient : ℝ) := by
    rw [norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (q : ℕ))
  have hs : (∑ q ∈ positiveDenominators Q, ‖((μ (q : ℕ) : ℂ)/(q : ℕ).totient)*E q‖) ≤
      kernelDenominatorSum j Q*A := by
    calc
      _ ≤ ∑ q ∈ positiveDenominators Q,
          (1/((q : ℕ).totient : ℝ))*(((j*(q : ℕ) : ℕ)/(Nat.totient (j*(q : ℕ)) : ℝ))*A) := by
        apply sum_le_sum
        intro q hq
        rw [norm_mul]
        exact mul_le_mul (hw q) (hE q hq) (norm_nonneg _) (by positivity)
      _ = kernelDenominatorSum j Q*A := by
        simp_rw [← mul_assoc]
        rw [← sum_mul,sum_positiveDenominators_Icc Q
          (fun n : ℕ => (1/(n.totient : ℝ))*((j*n : ℕ)/(Nat.totient (j*n) : ℝ)))]
        rfl
  unfold retainedErrorSum
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hs) (by positivity)).trans_eq (by ring)

theorem retainedErrorSum_vanishing
    (hMP : PublishedInputs.PrimeProductMertensInput) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ j Q : ℕ, 0 < j → 0 < Q → j*Q ≤ B^15 →
      ∀ T C : ℝ, 0 ≤ T → 0 ≤ C → η*T ≤ j → ∀ E : ℕ+ → ℂ,
      (∀ q ∈ positiveDenominators Q,
        ‖E q‖ ≤ ((j*(q : ℕ) : ℕ)/(Nat.totient (j*(q : ℕ)) : ℝ))*(C/B)*
          ((B : ℝ)*channelMesh (channelFineCount m B)+(B : ℝ)^(-(1/200 : ℝ)))) →
      T*‖retainedErrorSum B j Q E‖ ≤ C*ε B := by
  obtain ⟨ε,hε,he⟩ := histogram_residue_denominator_decay hMP hη
  refine ⟨ε,hε,?_⟩
  intro m hm
  filter_upwards [he m hm,eventually_ge_atTop 1] with B hb hB
  intro j Q hj hQ hscale T C hT hC hlag E hE
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hlocal : ∀ q ∈ positiveDenominators Q,
      ‖E q‖ ≤ ((j*(q : ℕ) : ℕ)/(Nat.totient (j*(q : ℕ)) : ℝ))*
        ((C/B)*((B : ℝ)*channelMesh (channelFineCount m B)+(B : ℝ)^(-(1/200 : ℝ)))) := by
    intro q hq
    exact (hE q hq).trans_eq (by ring)
  have hbound := retainedErrorSum_bound B j Q E
    (show 0 ≤ (C/B)*((B : ℝ)*channelMesh (channelFineCount m B)+(B : ℝ)^(-(1/200 : ℝ))) by
      unfold channelMesh; positivity) hlocal
  calc
    _ ≤ T*(((B : ℝ)/j)*kernelDenominatorSum j Q*
        ((C/B)*((B : ℝ)*channelMesh (channelFineCount m B)+(B : ℝ)^(-(1/200 : ℝ))))) :=
      mul_le_mul_of_nonneg_left hbound hT
    _ = C*((T/j)*kernelDenominatorSum j Q*
        ((B : ℝ)*channelMesh (channelFineCount m B)+(B : ℝ)^(-(1/200 : ℝ)))) := by
      field_simp
    _ ≤ C*ε B := mul_le_mul_of_nonneg_left (hb j Q T hj hQ hT hlag hscale) hC

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ScaledFourierTail.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap

theorem testFourierTransform_smul (c : ℝ) (w : 𝓢(ℝ,ℝ)) (ξ : ℝ) :
    testFourierTransform (⇑(c • w : 𝓢(ℝ,ℝ))) ξ = (c : ℂ)*testFourierTransform w ξ := by
  unfold testFourierTransform
  change (∫ s : ℝ, ((c*w s : ℝ) : ℂ)*additivePhase (-ξ*s)) =
    (c : ℂ)*(∫ s : ℝ, (w s : ℂ)*additivePhase (-ξ*s))
  simp only [Complex.ofReal_mul,mul_assoc]
  exact integral_const_mul _ _

theorem frozen_model_tail_error {B j : ℕ} [NeZero j] (hB : 0 < B)
    (X : ℝ) (Q : ℕ) (F : ℝ → ℂ) (hF : Continuous F)
    (w : 𝓢(ℝ,ℝ)) (d : ℝ) (a : ℕ+ → ℂ) (ha : ∀ q, ‖a q‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, ‖F x‖ ≤ M) (k : ℕ) :
    ‖fullSmallMajorArcModel B j X Q F (fun ξ => (d : ℂ)*testFourierTransform w ξ) a-
      smallMajorArcModel B j X Q F (fun ξ => (d : ℂ)*testFourierTransform w ξ) a‖ ≤
      ((B^12 : ℕ) : ℝ)*((B^12 : ℕ)+1)*
        (M*(((B : ℝ)^13)^k)⁻¹*|d| *(∫ ξ : ℝ, |ξ|^k*‖testFourierTransform w ξ‖)) := by
  have he := smallArcModel_full_error (j := j) hB X Q F hF (d • w) a ha hM hbound k
  have hscale : testFourierTransform (⇑(d • w : 𝓢(ℝ,ℝ))) = fun ξ => (d : ℂ)*testFourierTransform w ξ :=
    funext (testFourierTransform_smul d w)
  rw [hscale] at he
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at he
  have hi : (∫ ξ : ℝ, |ξ|^k*(|d| *‖testFourierTransform w ξ‖)) =
      |d| *(∫ ξ : ℝ, |ξ|^k*‖testFourierTransform w ξ‖) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ξ => by ring)
  rw [hi] at he
  exact he.trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FrozenFullArcIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory Function
open scoped Topology ArithmeticFunction.Moebius SchwartzMap

theorem coefficient_frozen_fullArc_integral_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X →
      Real.log X ∈ Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B) →
      ∀ j : ℕ, ∀ (_ : NeZero j), ∀ Q : ℕ,
      ∀ (w : 𝓢(ℝ,ℝ)) (w' : ℝ → ℝ) (M N : ℝ), 0 ≤ M → 0 ≤ N →
      (∀ x, HasDerivAt w (w' x) x) → Continuous w' →
      (∀ x, |w x| ≤ M) → (∀ x, |w' x| ≤ N) →
      (∀ x, x ≤ a ∨ b < x → w x = 0) →
      ∀ F G : ℝ → ℂ, Continuous F → Continuous G → Periodic F 1 → Periodic G 1 →
      ∀ MF MG : ℝ, 0 ≤ MF → 0 ≤ MG → (∀ x, ‖F x‖ ≤ MF) → (∀ x, ‖G x‖ ≤ MG) →
      ‖(∫ x in smallMajorArcRegion B j X Q,
          F x*G x*smoothCoefficientAdditiveSum B X (-(j : ℝ)*x) w)-
        fullSmallMajorArcModel B j X Q (fun x => F x*G x) ((fun ξ => (coefficientDensity c H B (Real.log X/B) : ℂ)*testFourierTransform w ξ))
          (fun q => (μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))‖ ≤
        (X*((K*b*(2*M+(N+2*Real.pi*M)*(b-a)))*(B : ℝ)^(-50 : ℝ)+C*M/B))/2*
          ((∫ x in (0 : ℝ)..1, ‖F x‖^2)+(∫ x in (0 : ℝ)..1, ‖G x‖^2))+
        ((B^12 : ℕ) : ℝ)*((B^12 : ℕ)+1)*
          ((MF*MG)*(((B : ℝ)^13)^10)⁻¹*|coefficientDensity c H B (Real.log X/B)| *
            (∫ ξ : ℝ, |ξ|^10*‖testFourierTransform w ξ‖)) := by
  obtain ⟨c,hc,hcpos,H,K,hK,hsmall⟩ := coefficient_frozen_smallMajorArc_integral_law hSD hSW hM hMP
  refine ⟨c,hc,hcpos,H,K,hK,?_⟩
  intro a b ha hab
  obtain ⟨C,hC,hsmall⟩ := hsmall a b ha hab
  refine ⟨C,hC,?_⟩
  filter_upwards [hsmall,eventually_ge_atTop 1] with B hs hB
  intro X hX hlog j hj Q w w' M N hM0 hN0 hw hw' hwb hw'b hsupp F G hF hG hpF hpG
    MF MG hMF hMG hFb hGb
  let : NeZero j := hj
  have hBpos : 0 < B := by omega
  have he := hs X hX hlog j hj Q w w' M N hM0 hN0 hw hw' hwb hw'b hsupp F G hF hG hpF hpG
  have ht := frozen_model_tail_error (j := j) hBpos X Q (fun x => F x*G x) (hF.mul hG) w
    (coefficientDensity c H B (Real.log X/B))
    (fun q => (μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))
    (fun q => moebius_totient_complex_norm_le_one (q : ℕ))
    (mul_nonneg hMF hMG) (fun x => by
      rw [norm_mul]
      exact mul_le_mul (hFb x) (hGb x) (norm_nonneg _) hMF) 10
  rw [norm_sub_rev] at ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he ht)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/EndpointFullArcLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter MeasureTheory Function
open scoped Topology SchwartzMap ArithmeticFunction.Moebius

theorem endpointFourierSum_periodic (B : ℕ) (a b N : ℝ)
    (g : Finset ℕ → ℝ) (w : ℝ → ℝ) :
    Periodic (endpointFourierSum B a b N g w) 1 := finiteAdditiveSum_periodic _ _

theorem endpointFourierSum_negative_periodic (B : ℕ) (a b N : ℝ)
    (g : Finset ℕ → ℝ) (w : ℝ → ℝ) :
    Periodic (fun θ => endpointFourierSum B a b N g w (-θ)) 1 := by
  intro θ
  change finiteAdditiveSum _ _ (-(θ+1)) = finiteAdditiveSum _ _ (-θ)
  have he : -(θ+1) = -θ+((-1 : ℤ) : ℝ) := by push_cast; ring
  rw [he,finiteAdditiveSum_add_int]

theorem endpoint_fullArc_coefficient_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {a b l u : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ K C C₁ C₂ : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ᶠ B : ℕ in atTop, ∀ T X : ℝ, 0 < T → 0 < X →
      Real.log X ∈ Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B) →
      Real.log (T*X) ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B) →
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ,
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      ∀ (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) (w' : ℝ → ℝ) (M M₀ D₀ : ℝ),
      0 ≤ M → 0 ≤ M₀ → 0 ≤ D₀ →
      (∀ x, |w₁ x| ≤ M) → (∀ x, |w₂ x| ≤ M) →
      (∀ x, HasDerivAt w (w' x) x) → Continuous w' →
      (∀ x, |w x| ≤ M₀) → (∀ x, |w' x| ≤ D₀) →
      (∀ x, x ≤ l ∨ u < x → w x = 0) →
      let F := endpointFourierSum B a b (T*X) (subsetSiteTest (auxiliaryPrimes B) g) w₁
      let G := fun θ => endpointFourierSum B a b (T*X) (subsetSiteTest (auxiliaryPrimes B) h) w₂ (-θ)
      ‖(∫ θ in smallMajorArcRegion B j X Q,
          F θ*G θ*smoothCoefficientAdditiveSum B X (-(j : ℝ)*θ) w)-
        fullSmallMajorArcModel B j X Q (fun θ => F θ*G θ)
          (fun ξ => (coefficientDensity c H B (Real.log X/B) : ℂ)*testFourierTransform w ξ)
          (fun q => (μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))‖ ≤
        (X*((K*u*(2*M₀+(D₀+2*Real.pi*M₀)*(u-l)))*(B : ℝ)^(-50 : ℝ)+C*M₀/B))*
          (C₂*M^2*(B : ℝ)^(-(3/2 : ℝ))/(T*X))+
        ((B^12 : ℕ) : ℝ)*((B^12 : ℕ)+1)*
          (((C₁*M/B)^2)*(((B : ℝ)^13)^10)⁻¹*|coefficientDensity c H B (Real.log X/B)| *
            (∫ ξ : ℝ, |ξ|^10*‖testFourierTransform w ξ‖)) := by
  obtain ⟨c,hc,hcpos,H,K,hK,he⟩ := coefficient_frozen_fullArc_integral_law hSD hSW hM hMP
  obtain ⟨C,hC,hcoef⟩ := he l u hl hlu
  obtain ⟨C₁,C₂,hC₁,hC₂,hmom⟩ := endpoint_fourier_moments hSD hM hMP ha hab
    (by norm_num : (0 : ℝ) < 1/4)
  refine ⟨c,hc,hcpos,H,K,C,C₁,C₂,hK,hC,hC₁,hC₂,?_⟩
  filter_upwards [hcoef,hmom,eventually_ge_atTop 1] with B hcB hmB hB
  intro T X hT hX hlogX hlogN j _ Q g h hg hh w₁ w₂ w w' M M₀ D₀ hM0 hM₀ hD₀
    hw₁ hw₂ hw hw' hwb hwd hsupp
  dsimp only
  let F := endpointFourierSum B a b (T*X) (subsetSiteTest (auxiliaryPrimes B) g) w₁
  let G := fun θ => endpointFourierSum B a b (T*X) (subsetSiteTest (auxiliaryPrimes B) h) w₂ (-θ)
  have hf := hmB (T*X) (mul_pos hT hX) hlogN.1 hlogN.2 (subsetSiteTest (auxiliaryPrimes B) g) (fun _ _ => hg _) w₁ M hM0 hw₁
  have hh' := hmB (T*X) (mul_pos hT hX) hlogN.1 hlogN.2 (subsetSiteTest (auxiliaryPrimes B) h) (fun _ _ => hh _) w₂ M hM0 hw₂
  norm_num only [show (-7/4+(1/4 : ℝ)) = -3/2 by norm_num] at hf hh'
  have hGint : (∫ θ in (0 : ℝ)..1, ‖G θ‖^2) ≤ C₂*M^2*(B : ℝ)^(-(3/2 : ℝ))/(T*X) := by
    simpa only [G,endpointFourierSum_neg_norm] using hh'.2
  have hFb : ∀ θ, ‖F θ‖ ≤ C₁*M/B := hf.1
  have hGb : ∀ θ, ‖G θ‖ ≤ C₁*M/B := fun θ => hh'.1 (-θ)
  have hF : Continuous F := endpointFourierSum_continuous _ _ _ _ _ _
  have hG : Continuous G := (endpointFourierSum_continuous _ _ _ _ _ _).comp continuous_neg
  have hP : 0 ≤ X*((K*u*(2*M₀+(D₀+2*Real.pi*M₀)*(u-l)))*(B : ℝ)^(-50 : ℝ)+C*M₀/B) := by
    have hu := hl.trans_le hlu
    positivity
  have he' := hcB X hX hlogX j inferInstance Q w w' M₀ D₀ hM₀ hD₀ hw hw' hwb hwd hsupp
    F G hF hG (endpointFourierSum_periodic _ _ _ _ _ _) (endpointFourierSum_negative_periodic _ _ _ _ _ _)
    (C₁*M/B) (C₁*M/B) (by positivity) (by positivity) hFb hGb
  refine he'.trans ?_
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (add_le_add hf.2 hGint) (div_nonneg hP (by norm_num))).trans_eq (by ring)
  · exact le_of_eq (by ring)

end JointDickman

end OAI

end
