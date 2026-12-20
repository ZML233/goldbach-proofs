import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SampledLogKernelBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PositiveArithmeticGraph
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeLowNumericAddition
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidatePairSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeAdditionWindow
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsequencePositiveEnergy
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueNormalization
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointSplitAverage
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTBoundaryMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FractionalPowerBoundary
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortIntervalConsequences
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeAgreementZeroDistance

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GeometricSampledIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap

noncomputable def manuscriptSampledIntegralError (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (F G : ℝ → ℝ → ℂ)
    (P : ZMod q → Prop) [DecidablePred P] (w : 𝓢(ℝ,ℝ)) : ℂ :=
  ∫ ξ : ℝ, testFourierTransform w ξ*
    (oppositeProductSum P (manuscriptFourier m B q J g (F ξ))
        (manuscriptFourier m B q J h (G ξ))-
      oppositeProductSum P
        (sampledProjectedFourier m B q J g (fun i => F ξ (channelLower (channelFineCount m B) i)))
        (sampledProjectedFourier m B q J h (fun i => G ξ (channelLower (channelFineCount m B) i))))

theorem geometric_sampled_integral_error_sum
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ q : ℕ, [NeZero q] → q ≤ B → ∀ a b t : ℝ, 0 < a → a ≤ b → 0 < t →
      ∀ S : Finset ℤ, ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      ∀ (w₁ w₂ w₁' w₂' : ℝ → ℝ) (M₁ M₂ D₁ D₂ β : ℝ),
      0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ D₁ → 0 ≤ D₂ →
      (∀ x, HasDerivAt w₁ (w₁' x) x) → (∀ x, HasDerivAt w₂ (w₂' x) x) →
      (∀ x, |w₁ x| ≤ M₁) → (∀ x, |w₂ x| ≤ M₂) →
      (∀ x, |w₁' x| ≤ D₁) → (∀ x, |w₂' x| ≤ D₂) →
      ∀ (P : ZMod q → Prop) [DecidablePred P], ∀ w : 𝓢(ℝ,ℝ),
      let J := geometricHistogramWindow m B t (Real.log a) (Real.log b)
      let F := fun k ξ => logOscillatoryTest w₁ B (Real.exp ((k : ℝ)*t)) (β*ξ)
      let G := fun k ξ => logOscillatoryTest w₂ B (Real.exp ((k : ℝ)*t)) (-β*ξ)
      let L₁ := (D₁+2*Real.pi*|β| * M₁)*((B : ℝ)*(b*Real.exp 1))
      let L₂ := (D₂+2*Real.pi*|β| * M₂)*((B : ℝ)*(b*Real.exp 1))
      (∑ k ∈ S, ‖manuscriptSampledIntegralError m B q (J k) g h (F k) (G k) P w‖) ≤
        ((q : ℝ)/(q.totient : ℝ))*((Real.log b-Real.log a+2)/B)*C*
          ((1+Real.log b-Real.log a)/t+1)*
          (2*channelMesh (channelFineCount m B)*(L₁*M₂+M₁*L₂)+
            2*M₁*M₂*(B : ℝ)^(-(1/80 : ℝ)))*
          (∫ ξ : ℝ, ‖testFourierTransform w ξ‖*(1+|ξ|)) := by
  obtain ⟨C,hC,hmajorant⟩ := geometric_histogram_error_sum hSD hSW hM hMP
  refine ⟨C,hC,?_⟩
  intro m hm
  filter_upwards [hmajorant m hm,eventually_ge_atTop 1] with B hmajor hB
  intro q _ hq a b t ha hab ht S g h hg hh w₁ w₂ w₁' w₂' M₁ M₂ D₁ D₂ β
    hM₁ hM₂ hD₁ hD₂ hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂ P _ w
  dsimp only
  let J := geometricHistogramWindow m B t (Real.log a) (Real.log b)
  let F := fun k ξ => logOscillatoryTest w₁ B (Real.exp ((k : ℝ)*t)) (β*ξ)
  let G := fun k ξ => logOscillatoryTest w₂ B (Real.exp ((k : ℝ)*t)) (-β*ξ)
  let L₁ := (D₁+2*Real.pi*|β| * M₁)*((B : ℝ)*(b*Real.exp 1))
  let L₂ := (D₂+2*Real.pi*|β| * M₂)*((B : ℝ)*(b*Real.exp 1))
  let A := fun k => manuscriptAmplitudeEnergy m B q (J k)
  let R := fun k => manuscriptResidueEnergy m B q (J k) g
  let T := fun k => manuscriptResidueEnergy m B q (J k) h
  let E := fun k => 2*A k*channelMesh (channelFineCount m B)*(L₁*M₂+M₁*L₂)+
    M₁*M₂*(Real.sqrt (R k)*Real.sqrt (A k)+Real.sqrt (A k)*Real.sqrt (T k))
  let W := ∫ ξ : ℝ, ‖testFourierTransform w ξ‖*(1+|ξ|)
  have hW : 0 ≤ W := integral_nonneg (fun ξ => by positivity)
  have hb := ha.trans_le hab
  have hBpos : 0 < B := by omega
  have hJ (k : ℤ) : J k = histogramWindowCells (channelFineCount m B)
      (Real.log (a*Real.exp ((k : ℝ)*t))/B) (Real.log (b*Real.exp ((k : ℝ)*t))/B) := by
    simp only [J,geometricHistogramWindow,Real.log_mul ha.ne' (Real.exp_ne_zero _),
      Real.log_mul hb.ne' (Real.exp_ne_zero _),Real.log_exp]
    congr 2 <;> ring
  have hlocal (k : ℤ) :
      ‖manuscriptSampledIntegralError m B q (J k) g h (F k) (G k) P w‖ ≤ E k*W := by
    obtain ⟨hf,hi,hl⟩ := logOscillatoryTest_frequency_bounds (a := a) hm hB hb
      (Real.exp_pos ((k : ℝ)*t)) hM₁ hD₁ w₁ w₁' hw₁ hwb₁ hwd₁ β
    obtain ⟨hf',hi',hl'⟩ := logOscillatoryTest_frequency_bounds (a := a) hm hB hb
      (Real.exp_pos ((k : ℝ)*t)) hM₂ hD₂ w₂ w₂' hw₂ hwb₂ hwd₂ (-β)
    rw [← hJ k] at hf hi hl hf' hi' hl'
    simp only [abs_neg] at hl'
    have he := manuscript_to_sampled_integral_error hm hBpos (J k) (J k) g h hg hh
      (F k) (G k) (show 0 ≤ M₁ from hM₁) (show 0 ≤ M₂ from hM₂)
      (show 0 ≤ L₁ by dsimp [L₁]; positivity) (show 0 ≤ L₂ by dsimp [L₂]; positivity)
      hf hf' hi hi' hl hl' P w
    have hs : Real.sqrt (A k)*Real.sqrt (A k) = A k := by
      nlinarith [Real.sq_sqrt (manuscriptAmplitudeEnergy_nonneg (q := q) hm hBpos (J k))]
    refine he.trans_eq ?_
    change (2*Real.sqrt (A k)*Real.sqrt (A k)*channelMesh (channelFineCount m B)*(L₁*M₂+M₁*L₂)+
      M₁*M₂*(Real.sqrt (R k)*Real.sqrt (A k)+Real.sqrt (A k)*Real.sqrt (T k)))*W = E k*W
    dsimp [E]
    rw [mul_assoc 2 (Real.sqrt (A k)),hs]
  have he := hmajor q hq t (Real.log a) (Real.log b) ht (Real.log_le_log ha hab) S
    g h hg hh M₁ M₂ L₁ L₂ hM₁ hM₂ (by dsimp [L₁]; positivity) (by dsimp [L₂]; positivity)
  calc
    _ ≤ ∑ k ∈ S, E k*W := sum_le_sum (fun k _ => hlocal k)
    _ = (∑ k ∈ S, E k)*W := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right he hW

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeLowAdditionAvailability.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def availableLowNumericAdditionClass (B L k : ℕ) (τ C : ℝ)
    (A : Finset ℕ) (e j b d : ℕ) (W : ℝ) : Finset (Finset ℕ) :=
  (lowNumericAdditionClass B L τ C e j b d W).filter (fun Z =>
    Z ⊆ auxiliaryPrimes B \ A ∧
    (∏ p ∈ Z, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
    Z ⊆ primePrefix B ((k : ℝ)/L) Z)


theorem large_low_addition_availability_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {g κ Δ δ τ ε : ℝ}
    (hkg : (k : ℝ)/L = g) (hg : 0 < g) (hg1 : g ≤ 1)
    (hκ : 0 < κ) (hΔ : 0 < Δ) (hgap : 2*Δ < g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (C : ℝ) (A : Finset ℕ) (e j b d : ℕ) (W : ℝ),
        A ⊆ auxiliaryPrimes B → (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
        0 < e → 0 < b → 0 < j → j ≤ auxiliaryCutoff B → e.Coprime j →
        (e*b : ℕ) ≤ Real.exp (κ*B) → (j : ℝ) ≤ (B : ℝ)^2 →
        2*(j : ℝ) ≤ W → Real.exp ((B : ℝ)^(g-Δ))/4 ≤ W →
        tiltedRegularSubsetCount B L τ C A
          (availableLowNumericAdditionClass B L k τ C A e j b d W) ≤
          K/(j : ℝ)*Real.exp
            (largeAvailabilityExponent g Δ δ τ ε (auxiliaryLogLength B) d*auxiliaryLogLength B) := by
  obtain ⟨K,hK,hnumeric⟩ := large_low_numeric_addition_bound hFord hM hk hkg hg hg1 hκ hΔ hgap hδ hδ1 hε
  refine ⟨Real.exp 1*K,by positivity,?_⟩
  filter_upwards [hnumeric,tilted_addition_rate_bound hM hk hτ hδ hδ1 hε] with B hn hp
  intro C A e j b d W hA hAsize he hb hj hcut hej hsize hjB hW hWlarge
  let ℓ := auxiliaryLogLength B
  let r := min ((d : ℝ)/(g*ℓ)) (1/2)
  let E := -g*halfPoissonRate (1/2-r)+g*δ+(-Real.log (2*δ))*τ+ε
  let F := availableLowNumericAdditionClass B L k τ C A e j b d W
  have hpoint (Z : Finset ℕ) (hZ : Z ∈ F) :
      (∑ R ∈ (auxiliaryPrimes B \ A).powerset,
        if Z ⊆ R ∧ RegularPrimeSet B L τ C R then
          bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) R else 0) ≤
        (Real.exp 1*Real.exp (E*ℓ))*((1/2 : ℝ)^d/(∏ p ∈ Z, p : ℕ)) := by
    obtain ⟨hZ,hsub,hprod,hpre⟩ := mem_filter.mp hZ
    have hd := (mem_lowNumericAdditionClass.mp hZ).2.1
    have hh := hp C A Z hA hsub hAsize hprod hpre
    rw [hkg] at hh
    simp only [clippedAdditionDensity,hd] at hh
    convert hh using 1; dsimp only [E,r,ℓ]; ring
  have hsub : F ⊆ lowNumericAdditionClass B L τ C e j b d W := filter_subset _ _
  have hsum : tiltedRegularSubsetCount B L τ C A F ≤
      (Real.exp 1*Real.exp (E*ℓ))*
        ∑ Z ∈ lowNumericAdditionClass B L τ C e j b d W,
          (1/2 : ℝ)^d/(∏ p ∈ Z, p : ℕ) := by
    rw [tiltedRegularSubsetCount_eq_sum]
    calc
      _ ≤ ∑ Z ∈ F, (Real.exp 1*Real.exp (E*ℓ))*((1/2 : ℝ)^d/(∏ p ∈ Z, p : ℕ)) :=
        sum_le_sum hpoint
      _ = (Real.exp 1*Real.exp (E*ℓ))*∑ Z ∈ F, (1/2 : ℝ)^d/(∏ p ∈ Z, p : ℕ) :=
        (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) (by positivity)
  have hnum := hn τ C e j b d W hτ hτ1 he hb hj hcut hej hsize hjB hW hWlarge
  refine hsum.trans ((mul_le_mul_of_nonneg_left hnum (by positivity)).trans_eq ?_)
  have heq : E+largeAdditionExponent g Δ δ τ ε ℓ d =
      largeAvailabilityExponent g Δ δ τ ε ℓ d := by
    have hh := halfRankin_sub_halfPoisson r
    dsimp only [E,largeAdditionExponent,largeAvailabilityExponent,r] at *
    nlinarith
  calc
    _ = (Real.exp 1*K)/(j : ℝ)*
        Real.exp ((E+largeAdditionExponent g Δ δ τ ε ℓ d)*ℓ) := by
      have hexp : Real.exp ((E+largeAdditionExponent g Δ δ τ ε ℓ d)*ℓ) =
          Real.exp (E*ℓ)*Real.exp (largeAdditionExponent g Δ δ τ ε ℓ d*ℓ) := by
        rw [add_mul,Real.exp_add]
      rw [hexp]
      ring
    _ = _ := by rw [heq]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeLowClass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def activeLowAdditionClass (B L k : ℕ) (τ C Δ : ℝ)
    (A : Finset ℕ) (e j b d : ℕ) : Finset (Finset ℕ) :=
  if (b : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
      Real.exp ((B : ℝ)^((k : ℝ)/L-Δ))/4 ≤ highAdditionWindow e b then
    availableLowNumericAdditionClass B L k τ C A e j b d (highAdditionWindow e b)
  else ∅

theorem active_low_addition_class_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {g Δ δ τ ε : ℝ}
    (hkg : (k : ℝ)/L = g) (hg : 0 < g) (hg1 : g ≤ 1)
    (hΔ : 0 < Δ) (hgap : 2*Δ < g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (C : ℝ) (A : Finset ℕ) (e j b d : ℕ),
        A ⊆ auxiliaryPrimes B → (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
        0 < e → 0 < b → 0 < j → j ≤ auxiliaryCutoff B → e.Coprime j →
        (e : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) → (j : ℝ) ≤ (B : ℝ)^2 →
        tiltedRegularSubsetCount B L τ C A (activeLowAdditionClass B L k τ C Δ A e j b d) ≤
          K/(j : ℝ)*Real.exp
            (largeAvailabilityExponent g Δ δ τ ε (auxiliaryLogLength B) d*auxiliaryLogLength B) := by
  obtain ⟨K,hK,hbound⟩ := large_low_addition_availability_bound hFord hM hk hkg hg hg1
    (by norm_num : (0 : ℝ) < 32/5) hΔ hgap hδ hδ1 hτ hτ1 hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,large_addition_window_lag (by linarith : 0 < g-Δ)] with B hB hwindow
  intro C A e j b d hA hAsize he hb hj hcut hej hesize hjB
  unfold activeLowAdditionClass
  split_ifs with hactive
  · have hbsize := hactive.1
    have hW := hactive.2
    rw [hkg] at hW
    have hsize : (e*b : ℕ) ≤ Real.exp ((32/5 : ℝ)*B) := by
      push_cast
      calc
        _ ≤ Real.exp ((16/5 : ℝ)*B)*Real.exp ((16/5 : ℝ)*B) :=
          mul_le_mul hesize hbsize (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    exact hB C A e j b d (highAdditionWindow e b) hA hAsize he hb hj hcut hej hsize hjB
      (hwindow j _ hjB hW) hW
  · simp only [tiltedRegularSubsetCount,filter_empty,card_empty,Nat.cast_zero,ite_self,mul_zero,sum_const_zero]
    exact mul_nonneg (div_nonneg hK.le (Nat.cast_nonneg _)) (Real.exp_pos _).le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GraphPairMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem graphResidueEnvelope_nonneg (B a b c : ℕ) (j : ℤ) (n : ℕ) :
    0 ≤ graphResidueEnvelope B a b c j n := by
  unfold graphResidueEnvelope
  apply mul_nonneg
  · have hR : 0 ≤ auxiliaryRatio B := by unfold auxiliaryRatio; positivity
    exact pow_nonneg (Real.rpow_nonneg hR _) _
  · exact prod_nonneg (fun p _ => mul_nonneg
      (mul_nonneg (residueWeight_nonneg _ _ (by norm_num))
        (residueWeight_nonneg _ _ (by norm_num))) (residueWeight_nonneg _ _ (by norm_num)))

theorem graphEdgeEnvelope_nonneg (B a b c : ℕ) (j : ℤ) (n : ℕ) :
    0 ≤ graphEdgeEnvelope B a b c j n := by
  classical
  unfold graphEdgeEnvelope
  split_ifs
  · exact graphResidueEnvelope_nonneg B a b c j n
  · rfl

theorem graphPair_mass_le_prefix {B L T a b c : ℕ} (τ C : ℝ)
    (u : ℕ → ℝ) (hu : ∀ d, u d ∈ Set.Icc (0 : ℝ) 1)
    {j : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : (a : ℤ)-b = j*c) (hcop : a.Coprime j.natAbs) (N : ℕ) :
    (∑ n ∈ divisorEdgeNew a b c N j,
      arithmeticGraphPairWeight B L τ C u (amplificationInnerWeight T) a b c j n) ≤
    (coefficientWeight B c * coefficientWeight B a * coefficientWeight B b) *
      ∑ n ∈ range (2*T*N), graphEdgeEnvelope B a b c j n := by
  classical
  let w := arithmeticGraphPairWeight B L τ C u (amplificationInnerWeight T) a b c j
  let E := divisorEdgeNew a b c N j
  have hsupport (n : ℕ) (hn : n ∈ E) (hw : w n ≠ 0) : n < 2*T*N := by
    have hv : amplificationInnerWeight T b c ≠ 0 := by
      intro hv
      apply hw
      simp only [w, arithmeticGraphPairWeight, hv, mul_zero]
    exact divisorEdge_small_endpoint ha hc he hcop (amplificationInnerWeight_support hv).2 hn
  have hfilter : (∑ n ∈ E, w n) = ∑ n ∈ E.filter (fun n => n < 2*T*N), w n := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hsupport n hn hne)
  rw [show (∑ n ∈ divisorEdgeNew a b c N j,
      arithmeticGraphPairWeight B L τ C u (amplificationInnerWeight T) a b c j n) =
      ∑ n ∈ E.filter (fun n => n < 2*T*N), w n from hfilter]
  rw [mul_sum]
  apply (sum_le_sum (fun n hn => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.mpr (mem_filter.mp hn).2)
      (fun n _ _ => mul_nonneg (mul_nonneg (mul_nonneg (coefficientWeight_nonneg B c)
        (coefficientWeight_nonneg B a)) (coefficientWeight_nonneg B b))
        (graphEdgeEnvelope_nonneg B a b c j n)))
  have hn' := (mem_filter.mp hn).1
  have hbnd := arithmeticGraphPairWeight_residue_bound (B := B) (L := L) τ C u (amplificationInnerWeight T)
    hu (fun _ _ => amplificationBump_bounds _) ha hb hc he hcop hn'
  have hcong := (mem_filter.mp hn').2
  have hcong' : b ∣ n ∧ (a : ℤ) ∣ (n : ℤ)+j := ⟨hcong.1,hcong.2.1⟩
  simpa only [w, graphEdgeEnvelope, ite_eq_left hcong'] using hbnd

theorem mean_scaled_multiple {f : ℕ → ℝ} {μ : ℝ}
    (h : Tendsto (fun N => (∑ n ∈ range N, f n)/(N : ℝ)) atTop (𝓝 μ))
    {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N => (∑ n ∈ range (k*N), f n)/(N : ℝ)) atTop (𝓝 ((k : ℝ)*μ)) := by
  have htop : Tendsto (fun N : ℕ => k*N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hk) tendsto_id
  have ht := (h.comp htop).const_mul (k : ℝ)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  dsimp only [Function.comp_def]
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp

theorem graphPair_majorant_tendsto {a b T : ℕ} [NeZero a] [NeZero b]
    (hT : 0 < T) (hab : a.Coprime b) (B c : ℕ) (j : ℤ)
    (hj : ∀ p ∈ graphGoodPrimes B a b c, (j : ZMod p) ≠ 0)
    (he : (a : ℤ) = b+j*c) :
    Tendsto (fun N : ℕ =>
      (coefficientWeight B c * coefficientWeight B a * coefficientWeight B b) *
        (∑ n ∈ range (2*T*N), graphEdgeEnvelope B a b c j n)/(N : ℝ))
      atTop (𝓝 ((coefficientWeight B c * coefficientWeight B a * coefficientWeight B b) *
        (2*(T : ℝ))*graphEdgeMean B a b c)) := by
  have h := (mean_scaled_multiple (graphEdgeEnvelope_average_tendsto hab B c j hj he)
    (Nat.mul_pos (by norm_num : 0 < 2) hT)).const_mul
      (coefficientWeight B c * coefficientWeight B a * coefficientWeight B b)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_assoc] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RemainderNormalization.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem remainderTiltNormalizer_nonneg (B : ℕ) (A : Finset ℕ) :
    0 ≤ remainderTiltNormalizer B A := by
  apply mul_nonneg (Real.rpow_nonneg (by unfold auxiliaryRatio; positivity) _)
  apply prod_nonneg
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by
    exact_mod_cast (auxiliaryPrimes_prime B p (mem_sdiff.mp hp).1).two_le
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))


theorem remainderTiltNormalizer_bounded
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ A ⊆ auxiliaryPrimes B, (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
        remainderTiltNormalizer B A ≤ K := by
  let C : ℝ := (4 : ℝ)^(-(1/2 : ℝ))+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C*Real.exp 1,by positivity,?_⟩
  have ht := auxiliary_primeNormalizer_tendsto hM (z := 1/2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4 : ℝ)^(-(1/2 : ℝ)) < C by
      dsimp [C]; linarith)),auxiliary_selected_odds_bound] with B hbase hodds
  intro A hA hsize
  unfold remainderTiltNormalizer
  rw [primeNormalizer_sdiff hA (auxiliaryPrimes_prime B),← mul_assoc]
  exact mul_le_mul (by simpa only [mul_comm] using hbase.le) (hodds A hA hsize)
    (prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p (hA hp)).two_le
      apply inv_nonneg.mpr
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))) hC.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedEndpointPair.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem weighted_endpoint_change_of_measure {B : ℕ} {A : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (F : Finset ℕ → ℝ) :
    (∑ S ∈ (auxiliaryPrimes B).powerset, if A ⊆ S then
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
        residueBaseWeight B (S \ A)*F S else 0) =
      remainderTiltNormalizer B A/(∏ p ∈ A, p : ℕ)*
        ∑ R ∈ (auxiliaryPrimes B \ A).powerset,
          bernoulliSubsetMass (auxiliaryPrimes B \ A)
            (fun p => 1/(2*(p : ℝ)-1)) R*F (A ∪ R) := by
  have hh := weighted_remainder_change_of_measure hA (fun R => F (A ∪ R))
  rw [← hh]
  apply sum_congr rfl
  intro S _
  split_ifs with hs
  · rw [union_sdiff_of_subset hs]
  · rfl


theorem weighted_endpoint_pair_change_of_measure {B : ℕ} {A D : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (hD : D ⊆ auxiliaryPrimes B)
    (F : Finset ℕ → Finset ℕ → ℝ) :
    (∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset,
      if A ⊆ S ∧ D ⊆ R then
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
        residueBaseWeight B (S \ A)*residueBaseWeight B (R \ D)*F S R else 0) =
      (remainderTiltNormalizer B A/(∏ p ∈ A, p : ℕ))*
      (remainderTiltNormalizer B D/(∏ p ∈ D, p : ℕ))*
        ∑ U ∈ (auxiliaryPrimes B \ A).powerset,
          ∑ V ∈ (auxiliaryPrimes B \ D).powerset,
            bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) U*
            bernoulliSubsetMass (auxiliaryPrimes B \ D) (fun p => 1/(2*(p : ℝ)-1)) V*
            F (A ∪ U) (D ∪ V) := by
  let G (S : Finset ℕ) := ∑ R ∈ (auxiliaryPrimes B).powerset, if D ⊆ R then
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
      residueBaseWeight B (R \ D)*F S R else 0
  have hfirst : (∑ S ∈ (auxiliaryPrimes B).powerset, ∑ R ∈ (auxiliaryPrimes B).powerset,
      if A ⊆ S ∧ D ⊆ R then
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
        residueBaseWeight B (S \ A)*residueBaseWeight B (R \ D)*F S R else 0) =
      ∑ S ∈ (auxiliaryPrimes B).powerset, if A ⊆ S then
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
          residueBaseWeight B (S \ A)*G S else 0 := by
    apply sum_congr rfl
    intro S _
    by_cases hs : A ⊆ S
    · rw [ite_eq_left hs]
      dsimp [G]
      rw [mul_sum]
      apply sum_congr rfl
      intro R _
      by_cases hr : D ⊆ R <;> simp only [hs,hr,and_self,true_and,ite_true,ite_false,mul_zero]
      ring
    · simp only [hs,false_and,ite_false,sum_const_zero]
  rw [hfirst,weighted_endpoint_change_of_measure hA G]
  have hsecond (S : Finset ℕ) : G S =
      remainderTiltNormalizer B D/(∏ p ∈ D, p : ℕ)*
        ∑ V ∈ (auxiliaryPrimes B \ D).powerset,
          bernoulliSubsetMass (auxiliaryPrimes B \ D) (fun p => 1/(2*(p : ℝ)-1)) V*
            F S (D ∪ V) := weighted_endpoint_change_of_measure hD (F S)
  simp_rw [hsecond,mul_sum]
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro V _
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RegularTiltAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def regularTiltAverage (B L : ℕ) (τ C : ℝ) (A : Finset ℕ)
    (F : Finset ℕ → ℝ) : ℝ :=
  ∑ U ∈ (auxiliaryPrimes B \ A).powerset,
    bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) U *
      if RegularPrimeSet B L τ C U then F U else 0

theorem remainderTiltMass_nonneg (B : ℕ) (A U : Finset ℕ)
    (hU : U ∈ (auxiliaryPrimes B \ A).powerset) :
    0 ≤ bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) U := by
  apply bernoulliSubsetMass_nonneg (mem_powerset.mp hU)
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by
    exact_mod_cast (auxiliaryPrimes_prime B p (mem_sdiff.mp hp).1).two_le
  exact ⟨div_nonneg (by norm_num) (by linarith), (div_le_one (by linarith : (0 : ℝ) < 2*p-1)).mpr (by linarith)⟩

theorem regularTiltAverage_mono {B L : ℕ} {τ C : ℝ} {A : Finset ℕ}
    {F G : Finset ℕ → ℝ}
    (h : ∀ U ∈ (auxiliaryPrimes B \ A).powerset,
      RegularPrimeSet B L τ C U → F U ≤ G U) :
    regularTiltAverage B L τ C A F ≤ regularTiltAverage B L τ C A G := by
  apply sum_le_sum
  intro U hU
  apply mul_le_mul_of_nonneg_left _ (remainderTiltMass_nonneg B A U hU)
  split_ifs with hr
  · exact h U hU hr
  · rfl

theorem regularTiltAverage_nonneg {B L : ℕ} {τ C : ℝ} {A : Finset ℕ}
    {F : Finset ℕ → ℝ}
    (h : ∀ U ∈ (auxiliaryPrimes B \ A).powerset,
      RegularPrimeSet B L τ C U → 0 ≤ F U) :
    0 ≤ regularTiltAverage B L τ C A F := by
  apply sum_nonneg
  intro U hU
  apply mul_nonneg (remainderTiltMass_nonneg B A U hU)
  split_ifs with hr
  · exact h U hU hr
  · rfl

theorem regularTiltAverage_bound {B L : ℕ} {τ C K : ℝ} {A : Finset ℕ}
    (hK : 0 ≤ K) {F : Finset ℕ → ℝ}
    (h : ∀ U ∈ (auxiliaryPrimes B \ A).powerset,
      RegularPrimeSet B L τ C U → F U ≤ K) :
    regularTiltAverage B L τ C A F ≤ K := by
  calc
    _ ≤ ∑ U ∈ (auxiliaryPrimes B \ A).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) U*K := by
      apply sum_le_sum
      intro U hU
      apply mul_le_mul_of_nonneg_left _ (remainderTiltMass_nonneg B A U hU)
      split_ifs with hr
      · exact h U hU hr
      · exact hK
    _ = K := by rw [← sum_mul,bernoulliSubsetMass_sum,one_mul]

theorem regularTiltAverage_add (B L : ℕ) (τ C : ℝ) (A : Finset ℕ)
    (F G : Finset ℕ → ℝ) :
    regularTiltAverage B L τ C A (fun U => F U+G U) =
      regularTiltAverage B L τ C A F+regularTiltAverage B L τ C A G := by
  unfold regularTiltAverage
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro U _
  split_ifs <;> ring

theorem regularTiltAverage_sum {ι : Type*} (B L : ℕ) (τ C : ℝ) (A : Finset ℕ)
    (s : Finset ι) (F : ι → Finset ℕ → ℝ) :
    regularTiltAverage B L τ C A (fun U => ∑ i ∈ s, F i U) =
      ∑ i ∈ s, regularTiltAverage B L τ C A (F i) := by
  unfold regularTiltAverage
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [← mul_sum]
  congr 1
  split_ifs <;> simp_all

theorem regularTiltAverage_comm (B L : ℕ) (τ C : ℝ) (A D : Finset ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) :
    regularTiltAverage B L τ C A (fun U => regularTiltAverage B L τ C D (F U)) =
      regularTiltAverage B L τ C D (fun V => regularTiltAverage B L τ C A (fun U => F U V)) := by
  unfold regularTiltAverage
  have he (A D : Finset ℕ) (F : Finset ℕ → Finset ℕ → ℝ) :
      (∑ U ∈ (auxiliaryPrimes B \ A).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) U *
          if RegularPrimeSet B L τ C U then
            ∑ V ∈ (auxiliaryPrimes B \ D).powerset,
              bernoulliSubsetMass (auxiliaryPrimes B \ D) (fun p => 1/(2*(p : ℝ)-1)) V *
                if RegularPrimeSet B L τ C V then F U V else 0
          else 0) =
      ∑ U ∈ (auxiliaryPrimes B \ A).powerset, ∑ V ∈ (auxiliaryPrimes B \ D).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) U *
        bernoulliSubsetMass (auxiliaryPrimes B \ D) (fun p => 1/(2*(p : ℝ)-1)) V *
          if RegularPrimeSet B L τ C U ∧ RegularPrimeSet B L τ C V then F U V else 0 := by
    apply sum_congr rfl
    intro U _
    by_cases hU : RegularPrimeSet B L τ C U
    · simp only [hU,ite_true,true_and,mul_sum]
      apply sum_congr rfl
      intro V _
      ring
    · simp [hU]
  rw [he,he,sum_comm]
  apply sum_congr rfl
  intro V _
  apply sum_congr rfl
  intro U _
  simp only [and_comm]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateRootErrorCap.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem kernelCutNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ι → ι → ℝ) :
    0 ≤ kernelCutNorm K := div_nonneg (kernelCutMaximum_nonneg K) (Nat.cast_nonneg _)

theorem kernel_difference_absolute_mass {ι : Type*} [Fintype ι] (K L : ι → ι → ℝ) :
    (∑ i, ∑ j, |K i j-L i j|) ≤ (∑ i, ∑ j, |K i j|)+(∑ i, ∑ j, |L i j|) := by
  simp only [← sum_add_distrib]
  exact sum_le_sum (fun i _ => sum_le_sum (fun j _ => abs_sub (K i j) (L i j)))

theorem candidate_root_error_cap {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ), 0 < M → M ≤ B^2 →
      ∀ (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ),
      (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) → ∀ R,
      |kernelCutNorm (fun i k => independentCandidateKernel B L T H M τ C S χ R i k-
        latentCandidateKernel B L T H M τ C S χ i k)| ≤ (B : ℝ)^10 := by
  filter_upwards [candidate_kernels_polynomial_mass hL hτ hτsmall,eventually_ge_atTop 2]
    with B hmass hB
  intro C T H M hM0 hM S χ hχ R
  obtain ⟨hlat,hind⟩ := hmass C T H M S χ hχ
  let K := fun i k => independentCandidateKernel B L T H M τ C S χ R i k-
    latentCandidateKernel B L T H M τ C S χ i k
  have habs : (∑ i, ∑ k, |K i k|) ≤ 4*(M : ℝ)^2*(B : ℝ)^2 :=
    (kernel_difference_absolute_mass _ _).trans (by linarith [hind R,hlat])
  have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hm2 : (M : ℝ) ≤ (B : ℝ)^2 := by exact_mod_cast hM
  have hb2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hb1 : (1 : ℝ) ≤ B := by linarith
  have hb4 : (4 : ℝ) ≤ (B : ℝ)^4 := by
    have hsq : (4 : ℝ) ≤ (B : ℝ)^2 := by nlinarith
    exact hsq.trans (pow_le_pow_right₀ hb1 (by norm_num : 2 ≤ 4))
  rw [abs_of_nonneg (kernelCutNorm_nonneg _)]
  calc
    kernelCutNorm K ≤ kernelAbsoluteMass K := kernelCutNorm_le_absolute_mass K
    _ ≤ (4*(M : ℝ)^2*(B : ℝ)^2)/(M : ℝ) := by
      simpa only [kernelAbsoluteMass,Fintype.card_fin] using
        div_le_div_of_nonneg_right habs (Nat.cast_nonneg M)
    _ ≤ 4*(M : ℝ)^2*(B : ℝ)^2 := div_le_self (by positivity) hm1
    _ ≤ 4*((B : ℝ)^2)^2*(B : ℝ)^2 := by gcongr
    _ = 4*(B : ℝ)^6 := by ring
    _ ≤ (B : ℝ)^4*(B : ℝ)^6 := mul_le_mul_of_nonneg_right hb4 (by positivity)
    _ = (B : ℝ)^10 := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/HalaszArithmetic.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Finset PublishedInputs
open scoped ComplexConjugate

lemma halasz_distance_eq (f : ArithmeticFunction ℂ) (N : ℕ) (t : ℝ) :
    TwoPointCorrelations.squaredDistance f (TwoPointCorrelations.mrtArchimedeanTwist t) N =
      primeDistanceSquared f N t := by
  have hS : TwoPointCorrelations.primesUpTo N = (Icc 2 N).filter Nat.Prime := by
    ext p
    simp only [TwoPointCorrelations.primesUpTo, mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨hp, hprime⟩
      exact ⟨⟨hprime.two_le, by omega⟩, hprime⟩
    · rintro ⟨⟨_, hp⟩, hprime⟩
      exact ⟨by omega, hprime⟩
  unfold TwoPointCorrelations.squaredDistance primeDistanceSquared
  rw [hS, Nat.floor_natCast]
  apply sum_congr rfl
  intro p _
  unfold TwoPointCorrelations.mrtArchimedeanTwist
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [neg_mul]


theorem halasz_arithmetic_mean_value : ∃ C X₀ : ℝ, 0 < C ∧
    ∀ N : ℕ, X₀ ≤ N → ∀ f : ArithmeticFunction ℂ,
      f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) → ∀ M : ℝ, 0 ≤ M →
      (∀ t : ℝ, |t| ≤ Real.log (N : ℝ)^8 → M ≤ primeDistanceSquared f N t) →
      ‖∑ n ∈ Icc 1 N, f n‖ ≤ C*N*
        ((M+1)*Real.exp (-M) + Real.log (Real.log N)/Real.log N) := by
  obtain ⟨C, X₀, hC, hbound⟩ := TwoPointCorrelations.halasz_general_mean_value
  refine ⟨C, X₀, hC, ?_⟩
  intro N hN f hf hnorm M hM hdist
  apply hbound N hN f hf.1 (fun m n _ _ hmn => hf.2 hmn)
    (fun n _ => hnorm n) M hM
  intro t ht
  rw [halasz_distance_eq]
  exact hdist t (abs_le.mpr ht)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/HalaszMeanLimit.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Finset Filter PublishedInputs
open scoped Topology

lemma primeDistanceSquared_nonneg (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (X t : ℝ) : 0 ≤ primeDistanceSquared f X t := by
  unfold primeDistanceSquared
  apply sum_nonneg
  intro p _
  apply div_nonneg _ (Nat.cast_nonneg p)
  apply sub_nonneg.mpr
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, primeDistance_phase_norm, mul_one]
  exact hf p

lemma minimumDistance_le_primeDistance (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {X t : ℝ} (ht : |t| ≤ X) :
    minimumDistance f X ≤ primeDistanceSquared f X t := by
  unfold minimumDistance
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro y ⟨u, _, rfl⟩
    exact primeDistanceSquared_nonneg f hf X u
  · exact ⟨t, abs_le.mp ht, rfl⟩


theorem halasz_mean_tendsto_zero {ι : Type*} (l : Filter ι)
    (N : ι → ℕ) (hN : Tendsto N l atTop)
    (f : ι → ArithmeticFunction ℂ) (hf : ∀ i, (f i).IsMultiplicative)
    (hnorm : ∀ i n, ‖f i n‖ ≤ 1)
    (hd : ∀ R : ℝ, ∀ᶠ i in l, ∀ t : ℝ, |t| ≤ (N i : ℝ) →
      R ≤ primeDistanceSquared (f i) (N i) t) :
    Tendsto (fun i => (∑ n ∈ Icc 1 (N i), f i n) / (N i : ℂ)) l (𝓝 0) := by
  obtain ⟨C, X₀, hC, hmean⟩ := halasz_arithmetic_mean_value
  have hNr : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hheight : ∀ᶠ i in l, Real.log (N i : ℝ)^8 ≤ (N i : ℝ) := by
    have hp := (log_power_div_power_tendsto_zero 8 (by norm_num : (0 : ℝ) < 1)).comp hNr
    filter_upwards [hp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hN.eventually_ge_atTop 1] with i hi hNi
    simp only [Function.comp_apply, Real.rpow_ofNat, Real.rpow_one] at hi
    exact ((div_le_one (by exact_mod_cast (show 0 < N i by omega) : (0 : ℝ) < N i)).mp hi.le)
  have herr : Tendsto (fun i => Real.log (Real.log (N i : ℝ)) / Real.log (N i : ℝ)) l (𝓝 0) := by
    have hlog : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hlog.comp (Real.tendsto_log_atTop.comp hNr)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmallR : ∀ᶠ R : ℝ in atTop, C * distanceError R < ε/2 :=
    (tendsto_distanceError.const_mul C).eventually (gt_mem_nhds (by simpa using (show 0 < ε/2 by positivity)))
  obtain ⟨R, hR0, hRsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and hsmallR).exists
  have hsmallN : ∀ᶠ i in l, C * (Real.log (Real.log (N i : ℝ)) / Real.log (N i : ℝ)) < ε/2 :=
    (herr.const_mul C).eventually (gt_mem_nhds (by simpa using (show 0 < ε/2 by positivity)))
  filter_upwards [hd R, hheight, hsmallN, hNr.eventually_ge_atTop X₀,
    hN.eventually_ge_atTop 1] with i hi hhi herri hXi hNi
  have hNi0 : (0 : ℝ) < N i := by exact_mod_cast (show 0 < N i by omega)
  have hb := hmean (N i) hXi (f i) (hf i) (hnorm i) R hR0
    (fun t ht => hi t (ht.trans hhi))
  rw [dist_eq_norm, sub_zero, norm_div, Complex.norm_natCast]
  have hdiv : ‖∑ n ∈ Icc 1 (N i), f i n‖ / (N i : ℝ) ≤
      C * (distanceError R + Real.log (Real.log (N i : ℝ))/Real.log (N i : ℝ)) := by
    apply (div_le_iff₀ hNi0).mpr
    convert hb using 1
    dsimp [distanceError]
    ring
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SubsequencePositiveGraph.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem nonzero_binLabel_correlation_along_forces_graph
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J₁ : ℕ) (hJ₁ : 0 < J₁) (k₁ : ι → ℕ) (hk₁ : ∀ i, 1 ≤ k₁ i)
    (z₁ : ι → ℂ) (hz₁ : ∀ i, ‖z₁ i‖ = 1)
    (J₂ : ℕ) (hJ₂ : 0 < J₂) (k₂ : κ → ℕ) (hk₂ : ∀ i, 1 ≤ k₂ i)
    (z₂ : κ → ℂ) (hz₂ : ∀ i, ‖z₂ i‖ = 1) (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (r : ℕ → ℕ) (hr : StrictMono r) {β : ℂ} (hβ : β ≠ 0)
    (hmean : Tendsto (fun N => (∑ n ∈ range (r N),
      star (movingBinLabel J₁ k₁ z₁ (r N) n) * (movingBinLabel J₂ k₂ z₂ (r N) (n+1)-μ)) /
        (r N : ℂ)) atTop (nhds β)) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ e : ℝ, 0 < e ∧
      ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ → τ ≤ samplingTau →
        ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
          ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
            e ≤ arithmeticOffDiagonalGraph B L τ C (amplificationMultiplier B) (r (s N))
              (fun n => movingBinLabel J₂ k₂ z₂ (r (s N)) n-μ) /
                ((B : ℝ)*amplificationMultiplier B) := by
  let H : ℕ → ℕ → ℂ := fun N n => movingBinLabel J₂ k₂ z₂ N (n+1)-μ
  have hH : ∀ N n, ‖H N n‖ ≤ 2 := fun N n =>
    norm_centered_binLabel_le_two (fun i => primeBin (N : ℝ) J₂ (k₂ i)) z₂ hz₂ μ hμ (n+1)
  obtain ⟨s,hs,e,he,hE⟩ := nonzero_binLabel_correlation_along_forces_energy
    hFord hSD hM hMP J₁ hJ₁ k₁ hk₁ z₁ hz₁ H hH r hr hβ hmean
  refine ⟨s,hs,e/2,half_pos he,?_⟩
  intro L τ hL hτ hτsmall
  obtain ⟨C₀,hC₀,hC⟩ := hE L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  intro C hCC
  have hOff := positive_offDiagonal_of_energy hFord hM hL hτ.le hτsmall C H hH (r ∘ s) (hr.comp hs) he (hC C hCC)
  filter_upwards [hOff,amplificationMultiplier_le_cutoff] with B hB hT
  have hgraph := centered_binLabel_offDiagonal_graph J₂ hJ₂ k₂ hk₂ z₂ μ B L τ C
    (amplificationMultiplier B) hT
  filter_upwards [hB,(hr.comp hs).tendsto_atTop.eventually hgraph] with N hN hGN
  simp only [Function.comp_apply] at hGN
  change e/2 ≤ firstFormOffDiagonal B L τ C (amplificationOuterWeight B)
    (amplificationInnerWeight (amplificationMultiplier B))
    (fun m => movingBinLabel J₂ k₂ z₂ (r (s N)) (m+1)-μ) (r (s N)) / _ at hN
  rwa [hGN] at hN

end JointDickman

end OAI

end
