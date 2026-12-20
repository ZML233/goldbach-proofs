import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeCoarseFeatures
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeLogMeasure
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueNormalization
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CutNormParameter
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointFullArcLaw
import Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve.JointDickman.Arithmetic.RequiredPrimeSubset
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointSplitAverage
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TotientProductTruncation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesTruncation

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateCollisionGeometry.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem equal_candidate_roots_denominator {B L T H M : ℕ} {τ C : ℝ}
    {e f : BlockCandidateIndex M}
    (he : BlockCandidateAdmissible B L T H τ C e)
    (hf : BlockCandidateAdmissible B L T H τ C f)
    (hr : blockCandidateRoot e = blockCandidateRoot f) :
    candidateQuotient e = candidateQuotient f ∧
      (candidateLow f : ℤ) = candidateLow e+
        ((f.1.1.val : ℤ)-e.1.1.val)*candidateQuotient e := by
  have hh := shiftedCandidateRoot_injective he.2.2.2.1 hf.2.2.2.1
    he.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.1 hr
  refine ⟨hh.1,?_⟩
  convert hh.2 using 1; ring

theorem equal_candidate_roots_values {B L T H M : ℕ} {τ C : ℝ}
    {e f : BlockCandidateIndex M}
    (he : BlockCandidateAdmissible B L T H τ C e)
    (hf : BlockCandidateAdmissible B L T H τ C f)
    (hr : blockCandidateRoot e = blockCandidateRoot f) :
    candidateSiteValue e f.1.1 = candidateLow f ∧
      candidateSiteValue e f.1.2 = candidateHigh f := by
  obtain ⟨hc,hl⟩ := equal_candidate_roots_denominator he hf hr
  refine ⟨hl.symm,?_⟩
  have hrel := hf.2.2.2.2.1
  have horder : f.1.1.val ≤ f.1.2.val := le_of_lt hf.1
  have hcast : (candidateHigh f : ℤ) = candidateLow f+
      ((f.1.2.val : ℤ)-f.1.1.val)*candidateQuotient f := by
    exact_mod_cast hrel
  dsimp [candidateSiteValue]
  rw [hcast,← hc,hl]
  ring

theorem distinct_ordered_pairs_third {M : ℕ} {e f : BlockCandidateIndex M}
    (he : e.1.1 < e.1.2) (hf : f.1.1 < f.1.2) (hp : e.1 ≠ f.1) :
    (f.1.1 ≠ e.1.1 ∧ f.1.1 ≠ e.1.2) ∨ (f.1.2 ≠ e.1.1 ∧ f.1.2 ≠ e.1.2) := by
  by_contra hn
  push Not at hn
  have hvals : e.1.1 = f.1.1 ∧ e.1.2 = f.1.2 := by
    rcases eq_or_ne f.1.1 e.1.1 with hl | hl
    · refine ⟨hl.symm,?_⟩
      by_contra hr
      have hx := hn.2 (by intro hx; rw [hl,hx] at hf; exact lt_irrefl _ hf)
      exact hr hx.symm
    · have hl' := hn.1 hl
      have hr : f.1.2 ≠ e.1.2 := by intro hr; rw [hl',hr] at hf; exact lt_irrefl _ hf
      have hx := hn.2 (by intro hx; rw [hl',hx] at hf; exact lt_asymm he hf)
      exact False.elim (hr hx)
  exact hp (Prod.ext hvals.1 hvals.2)


theorem coincident_candidate_has_third_coefficient {B L T H M : ℕ} {τ C : ℝ}
    {S : Fin M → Finset ℕ} {e f : BlockCandidateIndex M}
    (he : e ∈ blockCandidates B L T H M τ C S)
    (hf : f ∈ blockCandidates B L T H M τ C S)
    (hp : e.1 ≠ f.1) (hr : blockCandidateRoot e = blockCandidateRoot f) :
    ∃ s : Fin M, s ≠ e.1.1 ∧ s ≠ e.1.2 ∧
      PrimeProductAvailable (candidateSiteValue e s).natAbs (S s) ∧
      T*candidateQuotient e ≤ (candidateSiteValue e s).natAbs := by
  obtain ⟨hes,hea⟩ := mem_blockCandidates.mp he
  obtain ⟨hfs,hfa⟩ := mem_blockCandidates.mp hf
  have hval := equal_candidate_roots_values hea hfa hr
  have hc := (equal_candidate_roots_denominator hea hfa hr).1
  rcases distinct_ordered_pairs_third hea.1 hfa.1 hp with hs | hs
  · refine ⟨f.1.1,hs.1,hs.2,?_,?_⟩
    · rw [hval.1,Int.natAbs_natCast]
      exact ⟨f.2.1,(mem_endpointSplits.mp hfs.1).1,rfl⟩
    · rw [hval.1,Int.natAbs_natCast,hc]
      exact hfa.2.2.2.2.2.2.2.2.2.2.2.2.1
  · refine ⟨f.1.2,hs.1,hs.2,?_,?_⟩
    · rw [hval.2,Int.natAbs_natCast]
      exact ⟨f.2.2,(mem_endpointSplits.mp hfs.2).1,rfl⟩
    · rw [hval.2,Int.natAbs_natCast,hc]
      exact hfa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/EndpointIntegralReplacement.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap

theorem endpoint_integral_replacement {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (hcut : q ≤ auxiliaryCutoff B)
    {a b N : ℝ} (ha : 0 < a) (hab : a ≤ b) (hN : 0 < N)
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1)
    (w₁ w₂ : ℝ → ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hw₁ : ∀ x, |w₁ x| ≤ M₁) (hw₂ : ∀ x, |w₂ x| ≤ M₂)
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0)
    (hl₁ : ∀ k ∈ primeSplitProductSupport (auxiliaryPrimes B), w₁ (k/N) ≠ 0 →
      Real.log k/B ∈ Set.Ioc (1/2 : ℝ) 3)
    (hl₂ : ∀ k ∈ primeSplitProductSupport (auxiliaryPrimes B), w₂ (k/N) ≠ 0 →
      Real.log k/B ∈ Set.Ioc (1/2 : ℝ) 3)
    (β : ℝ) (P : ZMod q → Prop) [DecidablePred P] (w : 𝓢(ℝ,ℝ)) :
    let J := histogramWindowCells (channelFineCount m B) (Real.log (a*N)/B) (Real.log (b*N)/B)
    let F := fun ξ => logOscillatoryTest w₁ B N (β*ξ)
    let G := fun ξ => logOscillatoryTest w₂ B N (-β*ξ)
    (∑ r : ZMod q, if P r then ∫ ξ : ℝ, testFourierTransform w ξ*
      (endpointFourierSum B a b N (subsetSiteTest (auxiliaryPrimes B) g) w₁
          (r.val/(q : ℝ)+β*ξ/N)*
        endpointFourierSum B a b N (subsetSiteTest (auxiliaryPrimes B) h) w₂
          (-(r.val/(q : ℝ)+β*ξ/N))) else 0)-
    (∑ r : ZMod q, if P r then ∫ ξ : ℝ, testFourierTransform w ξ*
      (sampledProjectedFourier m B q J g (fun i => F ξ (channelLower (channelFineCount m B) i)) r*
        sampledProjectedFourier m B q J h (fun i => G ξ (channelLower (channelFineCount m B) i)) (-r)) else 0) =
      manuscriptSampledIntegralError m B q J g h F G P w := by
  dsimp only
  let J := histogramWindowCells (channelFineCount m B) (Real.log (a*N)/B) (Real.log (b*N)/B)
  let F := fun ξ => logOscillatoryTest w₁ B N (β*ξ)
  let G := fun ξ => logOscillatoryTest w₂ B N (-β*ξ)
  have hid (ξ : ℝ) (r : ZMod q) :
      endpointFourierSum B a b N (subsetSiteTest (auxiliaryPrimes B) g) w₁
          (r.val/(q : ℝ)+β*ξ/N) = manuscriptFourier m B q J g (F ξ) r := by
    have he := endpointFourierSum_histogram (m := m) (B := B) (q := q) hm hB hcut ha hab hN g w₁ hs₁ hl₁ r (β*ξ/N)
    rw [div_mul_cancel₀ _ hN.ne'] at he
    exact he
  have hid' (ξ : ℝ) (r : ZMod q) :
      endpointFourierSum B a b N (subsetSiteTest (auxiliaryPrimes B) h) w₂
          (-(r.val/(q : ℝ)+β*ξ/N)) = manuscriptFourier m B q J h (G ξ) (-r) := by
    have he := endpointFourierSum_histogram_neg (m := m) (B := B) (q := q) hm hB hcut ha hab hN h w₂ hs₂ hl₂ r (β*ξ/N)
    rw [div_mul_cancel₀ _ hN.ne',← neg_mul] at he
    exact he
  simp_rw [hid,hid']
  symm
  exact manuscriptSampledIntegralError_eq J g h F G P w
    (fun r => (logarithmic_histogram_integrals hm hB J g h hg hh w₁ w₂ hM₁ hM₂ hw₁ hw₂ N β w r).1)
    (fun r => (logarithmic_histogram_integrals hm hB J g h hg hh w₁ w₂ hM₁ hM₂ hw₁ hw₂ N β w r).2)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/EndpointFullModel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap ArithmeticFunction.Moebius

theorem endpoint_full_model_replacement {m B j Q : ℕ} [NeZero j]
    (hm : 0 < m) (hB : 0 < B) (hQ : Q ≤ B^12) (hcut : j*Q ≤ auxiliaryCutoff B)
    {a b N X : ℝ} (ha : 0 < a) (hab : a ≤ b) (hN : 0 < N) (hX : 0 < X)
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1)
    (w₁ w₂ : ℝ → ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hw₁ : ∀ x, |w₁ x| ≤ M₁) (hw₂ : ∀ x, |w₂ x| ≤ M₂)
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0)
    (hl₁ : ∀ k ∈ primeSplitProductSupport (auxiliaryPrimes B), w₁ (k/N) ≠ 0 →
      Real.log k/B ∈ Set.Ioc (1/2 : ℝ) 3)
    (hl₂ : ∀ k ∈ primeSplitProductSupport (auxiliaryPrimes B), w₂ (k/N) ≠ 0 →
      Real.log k/B ∈ Set.Ioc (1/2 : ℝ) 3)
    (w : 𝓢(ℝ,ℝ)) (c : ℂ) :
    let J := histogramWindowCells (channelFineCount m B) (Real.log (a*N)/B) (Real.log (b*N)/B)
    let β := N/((j : ℝ)*X)
    let F := fun ξ => logOscillatoryTest w₁ B N (β*ξ)
    let G := fun ξ => logOscillatoryTest w₂ B N (-β*ξ)
    fullSmallMajorArcModel B j X Q
      (fun θ => endpointFourierSum B a b N (subsetSiteTest (auxiliaryPrimes B) g) w₁ θ*
        endpointFourierSum B a b N (subsetSiteTest (auxiliaryPrimes B) h) w₂ (-θ))
      (fun ξ => c*testFourierTransform w ξ) (fun q => (μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))-
      (c/j)*sampledEndpointKernel m B j Q J g h w₁ w₂ N β w =
      (c/j)*∑ q ∈ positiveDenominators Q, ((μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))*
        manuscriptSampledIntegralError m B (j*(q : ℕ)) J g h F G
          (fun r => r.val.Coprime (q : ℕ)) w := by
  dsimp only
  let J := histogramWindowCells (channelFineCount m B) (Real.log (a*N)/B) (Real.log (b*N)/B)
  let β := N/((j : ℝ)*X)
  let F := fun ξ => logOscillatoryTest w₁ B N (β*ξ)
  let G := fun ξ => logOscillatoryTest w₂ B N (-β*ξ)
  rw [fullSmallMajorArcModel_scalar_denominators hQ,sampledEndpointKernel_eq,
    ← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro q hq
  rw [← mul_sub]
  congr 1
  have hd : j*(q : ℕ) ≤ auxiliaryCutoff B :=
    (Nat.mul_le_mul_left j ((mem_positiveDenominators Q q).mp hq)).trans hcut
  have he := endpoint_integral_replacement (m := m) (q := j*(q : ℕ)) hm hB hd
    ha hab hN g h hg hh w₁ w₂ hM₁ hM₂ hw₁ hw₂ hs₁ hs₂ hl₁ hl₂ β
    (fun r => r.val.Coprime (q : ℕ)) w
  have hfreq (ξ : ℝ) : β*ξ/N = ξ/((j : ℝ)*X) := by
    dsimp [β]
    field_simp
  simp only [hfreq] at he
  exact he

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GeometricRetainedError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap

noncomputable def geometricDenominatorError (m B j : ℕ) [NeZero j] (q : ℕ+)
    (a b t β : ℝ) (S : Finset ℤ) (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) : ℂ :=
  ∑ k ∈ S, manuscriptSampledIntegralError m B (j*(q : ℕ))
    (geometricHistogramWindow m B t (Real.log a) (Real.log b) k) g h
    (fun ξ => logOscillatoryTest w₁ B (Real.exp ((k : ℝ)*t)) (β*ξ))
    (fun ξ => logOscillatoryTest w₂ B (Real.exp ((k : ℝ)*t)) (-β*ξ))
    (fun r => r.val.Coprime (q : ℕ)) w

theorem geometric_retained_error_vanishing
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {a b t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ w₁' w₂' : ℝ → ℝ) (w : 𝓢(ℝ,ℝ))
    {M₁ M₂ D₁ D₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hw₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (hw₂ : ∀ x, HasDerivAt w₂ (w₂' x) x)
    (hwb₁ : ∀ x, |w₁ x| ≤ M₁) (hwb₂ : ∀ x, |w₂ x| ≤ M₂)
    (hwd₁ : ∀ x, |w₁' x| ≤ D₁) (hwd₂ : ∀ x, |w₂' x| ≤ D₂) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      ∀ T : ℝ, 0 ≤ T → η*T ≤ j → ∀ S : Finset ℤ,
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*‖retainedErrorSum B j Q
        (fun q => geometricDenominatorError m B j q a b t (T/j) S g h w₁ w₂ w)‖ ≤ ε B := by
  obtain ⟨C,hC,hgeo⟩ := geometric_sampled_integral_error_sum hSD hSW hM hMP
  obtain ⟨ε,hε,hden⟩ := retainedErrorSum_vanishing hMP hη
  let R := 1/η
  let K := 2*(b*Real.exp 1)*((D₁+2*Real.pi*R*M₁)*M₂+M₁*(D₂+2*Real.pi*R*M₂))+2*M₁*M₂
  let W := ∫ ξ : ℝ, ‖testFourierTransform w ξ‖*(1+|ξ|)
  let C₀ := (Real.log b-Real.log a+2)*C*((1+Real.log b-Real.log a)/t+1)*K*W
  have hb : 0 < b := ha.trans_le hab
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  have hK : 0 ≤ K := by dsimp [K,R]; positivity
  have hW : 0 ≤ W := integral_nonneg (fun ξ => by positivity)
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ Real.log b-Real.log a+2 := by linarith
    have : 0 ≤ 1+Real.log b-Real.log a := by linarith
    positivity
  refine ⟨fun B => C₀*ε B,by simpa using hε.const_mul C₀,?_⟩
  intro m hm
  filter_upwards [hgeo m hm,hden m hm,eventually_ge_atTop 1] with B hgeoB hdenB hB
  intro j _ Q hQ hscale T hT hlag S g h hg hh
  have hj : 0 < j := NeZero.pos j
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hβ : |T/(j : ℝ)| ≤ R := by
    rw [abs_of_nonneg (div_nonneg hT hj0.le)]
    apply (div_le_div_iff₀ hj0 hη).mpr
    simpa only [one_mul,mul_one,mul_comm] using hlag
  have hBpow : B ≤ B^15 := Nat.le_pow (by omega)
  apply hdenB j Q hj hQ (hscale.trans hBpow) T C₀ hT hC₀ hlag
  intro q hq
  have hjq : j*(q : ℕ) ≤ B := (Nat.mul_le_mul_left j ((mem_positiveDenominators Q q).mp hq)).trans hscale
  have he := hgeoB (j*(q : ℕ)) hjq a b t ha hab ht S g h hg hh
    w₁ w₂ w₁' w₂' M₁ M₂ D₁ D₂ (T/j) hM₁ hM₂ hD₁ hD₂
    hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂ (fun r => r.val.Coprime (q : ℕ)) w
  have hloss := histogram_frequency_loss_bound (m := m) hB hM₁ hM₂ hD₁ hD₂ hb.le
    (show 0 ≤ R by dsimp [R]; positivity) hβ
  let P := ((j*(q : ℕ) : ℕ)/(Nat.totient (j*(q : ℕ)) : ℝ))*
    ((Real.log b-Real.log a+2)/B)*C*((1+Real.log b-Real.log a)/t+1)
  have hP : 0 ≤ P := by
    dsimp [P]
    have : 0 ≤ Real.log b-Real.log a+2 := by linarith
    have : 0 ≤ 1+Real.log b-Real.log a := by linarith
    positivity
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hloss hP) hW
  exact ((norm_sum_le _ _).trans (he.trans hs)).trans_eq (by dsimp [P,C₀,K,W,R]; ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedGeometricError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap

noncomputable def weightedGeometricDenominatorError (m B j : ℕ) [NeZero j] (q : ℕ+)
    (a b t β : ℝ) (S : Finset ℤ) (d : ℤ → ℂ) (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) : ℂ :=
  ∑ k ∈ S, d k*manuscriptSampledIntegralError m B (j*(q : ℕ))
    (geometricHistogramWindow m B t (Real.log a) (Real.log b) k) g h
    (fun ξ => logOscillatoryTest w₁ B (Real.exp ((k : ℝ)*t)) (β*ξ))
    (fun ξ => logOscillatoryTest w₂ B (Real.exp ((k : ℝ)*t)) (-β*ξ))
    (fun r => r.val.Coprime (q : ℕ)) w

theorem weighted_geometric_retained_error_vanishing
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {a b t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ w₁' w₂' : ℝ → ℝ) (w : 𝓢(ℝ,ℝ))
    {M₁ M₂ D₁ D₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hw₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (hw₂ : ∀ x, HasDerivAt w₂ (w₂' x) x)
    (hwb₁ : ∀ x, |w₁ x| ≤ M₁) (hwb₂ : ∀ x, |w₂ x| ≤ M₂)
    (hwd₁ : ∀ x, |w₁' x| ≤ D₁) (hwd₂ : ∀ x, |w₂' x| ≤ D₂)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      ∀ T : ℝ, 0 ≤ T → η*T ≤ j → ∀ S : Finset ℤ,
      ∀ d : ℤ → ℂ, (∀ k ∈ S, ‖d k‖ ≤ D) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*‖retainedErrorSum B j Q
        (fun q => weightedGeometricDenominatorError m B j q a b t (T/j) S d g h w₁ w₂ w)‖ ≤ ε B := by
  obtain ⟨C,hC,hgeo⟩ := geometric_sampled_integral_error_sum hSD hSW hM hMP
  obtain ⟨ε,hε,hden⟩ := retainedErrorSum_vanishing hMP hη
  let R := 1/η
  let K := 2*(b*Real.exp 1)*((D₁+2*Real.pi*R*M₁)*M₂+M₁*(D₂+2*Real.pi*R*M₂))+2*M₁*M₂
  let W := ∫ ξ : ℝ, ‖testFourierTransform w ξ‖*(1+|ξ|)
  let C₀ := D*((Real.log b-Real.log a+2)*C*((1+Real.log b-Real.log a)/t+1)*K*W)
  have hb : 0 < b := ha.trans_le hab
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  have hK : 0 ≤ K := by dsimp [K,R]; positivity
  have hW : 0 ≤ W := integral_nonneg (fun ξ => by positivity)
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ Real.log b-Real.log a+2 := by linarith
    have : 0 ≤ 1+Real.log b-Real.log a := by linarith
    positivity
  refine ⟨fun B => C₀*ε B,by simpa using hε.const_mul C₀,?_⟩
  intro m hm
  filter_upwards [hgeo m hm,hden m hm,eventually_ge_atTop 1] with B hgeoB hdenB hB
  intro j _ Q hQ hscale T hT hlag S d hd g h hg hh
  have hj : 0 < j := NeZero.pos j
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hβ : |T/(j : ℝ)| ≤ R := by
    rw [abs_of_nonneg (div_nonneg hT hj0.le)]
    apply (div_le_div_iff₀ hj0 hη).mpr
    simpa only [one_mul,mul_one,mul_comm] using hlag
  have hBpow : B ≤ B^15 := Nat.le_pow (by omega)
  apply hdenB j Q hj hQ (hscale.trans hBpow) T C₀ hT hC₀ hlag
  intro q hq
  have hjq : j*(q : ℕ) ≤ B := (Nat.mul_le_mul_left j ((mem_positiveDenominators Q q).mp hq)).trans hscale
  have he := hgeoB (j*(q : ℕ)) hjq a b t ha hab ht S g h hg hh
    w₁ w₂ w₁' w₂' M₁ M₂ D₁ D₂ (T/j) hM₁ hM₂ hD₁ hD₂
    hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂ (fun r => r.val.Coprime (q : ℕ)) w
  have hloss := histogram_frequency_loss_bound (m := m) hB hM₁ hM₂ hD₁ hD₂ hb.le
    (show 0 ≤ R by dsimp [R]; positivity) hβ
  let P := ((j*(q : ℕ) : ℕ)/(Nat.totient (j*(q : ℕ)) : ℝ))*
    ((Real.log b-Real.log a+2)/B)*C*((1+Real.log b-Real.log a)/t+1)
  have hP : 0 ≤ P := by
    dsimp [P]
    have : 0 ≤ Real.log b-Real.log a+2 := by linarith
    have : 0 ≤ 1+Real.log b-Real.log a := by linarith
    positivity
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hloss hP) hW
  have hweighted : ‖weightedGeometricDenominatorError m B j q a b t (T/j) S d g h w₁ w₂ w‖ ≤
      D*(∑ k ∈ S, ‖manuscriptSampledIntegralError m B (j*(q : ℕ))
        (geometricHistogramWindow m B t (Real.log a) (Real.log b) k) g h
        (fun ξ => logOscillatoryTest w₁ B (Real.exp ((k : ℝ)*t)) ((T/j)*ξ))
        (fun ξ => logOscillatoryTest w₂ B (Real.exp ((k : ℝ)*t)) (-(T/j)*ξ))
        (fun r => r.val.Coprime (q : ℕ)) w‖) := by
    unfold weightedGeometricDenominatorError
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hd k hk) (norm_nonneg _)
  exact (hweighted.trans (mul_le_mul_of_nonneg_left (he.trans hs) hD)).trans_eq
    (by dsimp [P,C₀,K,W,R]; ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GeometricFullModel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap ArithmeticFunction.Moebius

noncomputable def geometricFullModelDifference (m B j Q : ℕ) [NeZero j]
    (a b T t : ℝ) (S : Finset ℤ) (d : ℤ → ℂ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) : ℂ :=
  (B : ℂ)*(∑ k ∈ S,
      (fullSmallMajorArcModel B j (Real.exp ((k : ℝ)*t)/T) Q
        (fun θ => endpointFourierSum B a b (Real.exp ((k : ℝ)*t)) (subsetSiteTest (auxiliaryPrimes B) g) w₁ θ*
          endpointFourierSum B a b (Real.exp ((k : ℝ)*t)) (subsetSiteTest (auxiliaryPrimes B) h) w₂ (-θ))
        (fun ξ => d k*testFourierTransform w ξ) (fun q => (μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))-
      (d k/j)*sampledEndpointKernel m B j Q
        (geometricHistogramWindow m B t (Real.log a) (Real.log b) k)
        g h w₁ w₂ (Real.exp ((k : ℝ)*t)) (T/j) w))

theorem geometric_full_model_replacement {m B j Q : ℕ} [NeZero j]
    (hm : 0 < m) (hB : 0 < B) (hQ : Q ≤ B^12) (hcut : j*Q ≤ auxiliaryCutoff B)
    {a b T t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T)
    (S : Finset ℤ) (d : ℤ → ℂ) (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1)
    (w₁ w₂ : ℝ → ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hw₁ : ∀ x, |w₁ x| ≤ M₁) (hw₂ : ∀ x, |w₂ x| ≤ M₂)
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0)
    (hl₁ : ∀ k ∈ S, ∀ n ∈ primeSplitProductSupport (auxiliaryPrimes B),
      w₁ (n/Real.exp ((k : ℝ)*t)) ≠ 0 → Real.log n/B ∈ Set.Ioc (1/2 : ℝ) 3)
    (hl₂ : ∀ k ∈ S, ∀ n ∈ primeSplitProductSupport (auxiliaryPrimes B),
      w₂ (n/Real.exp ((k : ℝ)*t)) ≠ 0 → Real.log n/B ∈ Set.Ioc (1/2 : ℝ) 3)
    (w : 𝓢(ℝ,ℝ)) :
    geometricFullModelDifference m B j Q a b T t S d g h w₁ w₂ w =
      retainedErrorSum B j Q (fun q => weightedGeometricDenominatorError m B j q
        a b t (T/j) S d g h w₁ w₂ w) := by
  unfold geometricFullModelDifference
  have hj : (j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne j
  have hβ (k : ℤ) : Real.exp ((k : ℝ)*t)/((j : ℝ)*(Real.exp ((k : ℝ)*t)/T)) = T/j := by
    field_simp
  have hJ (k : ℤ) : histogramWindowCells (channelFineCount m B)
      (Real.log (a*Real.exp ((k : ℝ)*t))/B) (Real.log (b*Real.exp ((k : ℝ)*t))/B) =
      geometricHistogramWindow m B t (Real.log a) (Real.log b) k := by
    simp only [geometricHistogramWindow,Real.log_mul ha.ne' (Real.exp_ne_zero _),
      Real.log_mul (ha.trans_le hab).ne' (Real.exp_ne_zero _),Real.log_exp]
    congr 2 <;> ring
  have he (k : ℤ) (hk : k ∈ S) := endpoint_full_model_replacement hm hB hQ hcut ha hab
    (Real.exp_pos ((k : ℝ)*t)) (div_pos (Real.exp_pos ((k : ℝ)*t)) hT) g h hg hh w₁ w₂ hM₁ hM₂
    hw₁ hw₂ hs₁ hs₂ (hl₁ k hk) (hl₂ k hk) w (d k)
  simp only [hβ,hJ] at he
  rw [sum_congr rfl he]
  unfold retainedErrorSum weightedGeometricDenominatorError
  simp only [div_eq_mul_inv,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro k _
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BoundedBoxFullModel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap

theorem bounded_box_full_model_vanishing
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {D : ℝ} (hD : 0 ≤ D)
    {a b t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ w₁' w₂' : ℝ → ℝ) (w : 𝓢(ℝ,ℝ))
    {M₁ M₂ D₁ D₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hw₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (hw₂ : ∀ x, HasDerivAt w₂ (w₂' x) x)
    (hwb₁ : ∀ x, |w₁ x| ≤ M₁) (hwb₂ : ∀ x, |w₂ x| ≤ M₂)
    (hwd₁ : ∀ x, |w₁' x| ≤ D₁) (hwd₂ : ∀ x, |w₂' x| ≤ D₂)
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      ∀ d : ℤ → ℂ, (∀ k ∈ S, ‖d k‖ ≤ D) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*‖geometricFullModelDifference m B j Q a b T t S d g h w₁ w₂ w‖ ≤ ε B := by
  obtain ⟨ε,hε,he⟩ := weighted_geometric_retained_error_vanishing hSD hSW hM hMP
    ha hab ht hη w₁ w₂ w₁' w₂' w hM₁ hM₂ hD₁ hD₂ hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂ hD
  refine ⟨ε,hε,?_⟩
  intro m hm
  filter_upwards [he m hm,endpoint_support_log_bounds ha hab,eventually_ge_atTop 1]
    with B heB hsupport hB
  intro j _ Q hQ hscale T hT hlag S hbox d hd g h hg hh
  have hBpos : 0 < B := by omega
  have hQbound : Q ≤ B^12 :=
    ((Nat.le_mul_of_pos_left Q (NeZero.pos j)).trans hscale).trans (Nat.le_pow (by norm_num))
  have hpow : B ≤ B^1000 := le_self_pow₀ hB (by decide : (1000 : ℕ) ≠ 0)
  have hcut : j*Q ≤ auxiliaryCutoff B := by
    change j*Q ≤ B^1000
    exact Nat.le_trans hscale hpow
  have hlocal (v : ℝ → ℝ) (hs : ∀ x, x ≤ a ∨ b < x → v x = 0)
      (k : ℤ) (hk : k ∈ S) (n : ℕ) (_hn : n ∈ primeSplitProductSupport (auxiliaryPrimes B))
      (hw : v (n/Real.exp ((k : ℝ)*t)) ≠ 0) : Real.log n/B ∈ Set.Ioc (1/2 : ℝ) 3 := by
    have hinside : a < (n : ℝ)/Real.exp ((k : ℝ)*t) ∧
        (n : ℝ)/Real.exp ((k : ℝ)*t) ≤ b := by
      constructor
      · by_contra h
        exact hw (hs _ (Or.inl (le_of_not_gt h)))
      · by_contra h
        exact hw (hs _ (Or.inr (lt_of_not_ge h)))
    apply hsupport _ (Real.exp_pos _) (by simpa only [Real.log_exp] using hbox k hk) n
      hinside.1 hinside.2
  rw [geometric_full_model_replacement hm hBpos hQbound hcut ha hab hT S _ g h hg hh
    w₁ w₂ hM₁ hM₂ hwb₁ hwb₂ hs₁ hs₂ (hlocal w₁ hs₁) (hlocal w₂ hs₂) w]
  exact heB j Q hQ hscale T hT.le hlag S d hd g h hg hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/IndependentForcedHits.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem independent_subset_intersects_bound {α : Type*} [DecidableEq α]
    (P Q : Finset α) (q : α → ℝ) (hQ : Q ⊆ P)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1) :
    (∑ S ∈ P.powerset, if ∃ p ∈ Q, p ∈ S then bernoulliSubsetMass P q S else 0) ≤
      ∑ p ∈ Q, q p := by
  have hpoint (S : Finset α) (hS : S ∈ P.powerset) :
      (if ∃ p ∈ Q, p ∈ S then bernoulliSubsetMass P q S else 0) ≤
        ∑ p ∈ Q, if p ∈ S then bernoulliSubsetMass P q S else 0 := by
    have hm := bernoulliSubsetMass_nonneg (mem_powerset.mp hS) hq
    by_cases hh : ∃ p ∈ Q, p ∈ S
    · obtain ⟨p,hpQ,hpS⟩ := hh
      rw [ite_eq_left ⟨p,hpQ,hpS⟩]
      calc
        _ = (if p ∈ S then bernoulliSubsetMass P q S else 0) := by rw [ite_eq_left hpS]
        _ ≤ _ := single_le_sum (f := fun r => if r ∈ S then bernoulliSubsetMass P q S else 0)
          (fun r _ => by split_ifs <;> first | exact hm | exact le_rfl) hpQ
    · rw [ite_eq_right hh]
      exact sum_nonneg (fun p _ => by split_ifs; exact hm; rfl)
  calc
    _ ≤ ∑ S ∈ P.powerset, ∑ p ∈ Q, if p ∈ S then bernoulliSubsetMass P q S else 0 :=
      sum_le_sum hpoint
    _ = ∑ p ∈ Q, ∑ S ∈ P.powerset, if p ∈ S then bernoulliSubsetMass P q S else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      simpa only [singleton_subset_iff,prod_singleton] using
        bernoulliSubsetMass_required P {p} q (singleton_subset_iff.mpr (hQ hp))

open Classical in
noncomputable def candidateForcedPrimes {M : ℕ} (B : ℕ) (e : BlockCandidateIndex M)
    (s : Fin M) : Finset ℕ :=
  (auxiliaryPrimes B).filter (fun p => p ∣ (candidateSiteValue e s).natAbs)


theorem candidate_forced_hit_bound {B L T H M : ℕ} {τ C : ℝ}
    (hB : 2 ≤ B) (hT : (T : ℝ) ≤ Real.exp B) (hM : (M : ℝ) ≤ Real.exp B)
    (hP : 0 < auxiliaryCutoff B) {e : BlockCandidateIndex M}
    (he : BlockCandidateAdmissible B L T H τ C e) (s : Fin M) :
    finiteExpectation (independentPrimeSetMass B) (fun R =>
      if ∃ p ∈ candidateForcedPrimes B e s, p ∈ R.val then 1 else 0) ≤
        (5*(B : ℝ))/(Real.log 2*auxiliaryCutoff B) := by
  classical
  have hsub : candidateForcedPrimes B e s ⊆ auxiliaryPrimes B := filter_subset _ _
  have hq (p : ℕ) (hp : p ∈ auxiliaryPrimes B) :
      0 ≤ 1/(p : ℝ) ∧ 1/(p : ℝ) ≤ 1 := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).one_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr hp1⟩
  have hhit := independent_subset_intersects_bound (auxiliaryPrimes B)
    (candidateForcedPrimes B e s) (fun p => 1/(p : ℝ)) hsub hq
  have heq : finiteExpectation (independentPrimeSetMass B) (fun R =>
      if ∃ p ∈ candidateForcedPrimes B e s, p ∈ R.val then 1 else 0) =
      ∑ S ∈ (auxiliaryPrimes B).powerset,
        if ∃ p ∈ candidateForcedPrimes B e s, p ∈ S then
          bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S else 0 := by
    unfold finiteExpectation independentPrimeSetMass
    simp_rw [mul_ite,mul_one,mul_zero]
    exact sum_coe_sort (auxiliaryPrimes B).powerset
      (fun S : Finset ℕ => if ∃ p ∈ candidateForcedPrimes B e s, p ∈ S then
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S else 0)
  rw [heq]
  apply hhit.trans
  apply candidateSiteValue_prime_mass hB hT hM he s (auxiliaryCutoff B)
    (by exact_mod_cast hP) (candidateForcedPrimes B e s)
  · intro p hp
    have hh := mem_filter.mp hp
    exact (auxiliaryPrimes_prime B p hh.1).mem_primeFactors hh.2
      (Int.natAbs_ne_zero.mpr (candidateSiteValue_ne_zero hB he s))
  · intro p hp
    exact (mem_filter.mp (hsub hp)).2.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateModularRoots.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

noncomputable def candidateModRoot {M : ℕ} (p : ℕ) [Fact p.Prime]
    (e : BlockCandidateIndex M) : ZMod p :=
  (candidateRootNumerator e : ZMod p)/(candidateQuotient e : ZMod p)

theorem candidateModRoot_collision {M p : ℕ} [Fact p.Prime]
    (e f : BlockCandidateIndex M)
    (he : ¬ p ∣ candidateQuotient e) (hf : ¬ p ∣ candidateQuotient f)
    (hroot : candidateModRoot p e = candidateModRoot p f) :
    p ∣ (candidateRootDifference e f).natAbs := by
  have he0 : (candidateQuotient e : ZMod p) ≠ 0 :=
    fun h => he ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hf0 : (candidateQuotient f : ZMod p) ≠ 0 :=
    fun h => hf ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hh := (div_eq_div_iff he0 hf0).mp hroot
  apply Int.natCast_dvd.mp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  simpa only [candidateRootDifference,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    sub_eq_zero] using hh

theorem candidateModRoot_site_collision {M p : ℕ} [Fact p.Prime]
    (e : BlockCandidateIndex M) (s : Fin M) (he : ¬ p ∣ candidateQuotient e)
    (hroot : candidateModRoot p e = blockSiteRoot M p s) :
    p ∣ (candidateSiteValue e s).natAbs := by
  have he0 : (candidateQuotient e : ZMod p) ≠ 0 :=
    fun h => he ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hh := (div_eq_iff he0).mp hroot
  have hv : candidateSiteValue e s =
      candidateRootNumerator e + (s.val+1)*candidateQuotient e := by
    unfold candidateSiteValue candidateRootNumerator
    ring
  apply Int.natCast_dvd.mp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  rw [hv,Int.cast_add,Int.cast_mul]
  rw [hh]
  simp only [blockSiteRoot,Int.cast_add,Int.cast_one,Int.cast_natCast,
    Nat.cast_add,Nat.cast_one,neg_mul]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticCandidateRoots.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset


theorem divisorEdgeInverse_equation {a b c N : ℕ} {j : ℤ}
    (ha : 0 < a) (hc : 0 < c) (he : (a : ℤ)-b = j*c)
    (hcop : a.Coprime j.natAbs) {n : ℕ}
    (hn : n ∈ divisorEdgeNew a b c N j) :
    a*b*divisorEdgeInverse a b c n+b = c*n := by
  obtain ⟨hm,hback⟩ := divisorEdge_inverse_mem ha hc he hcop hn
  obtain ⟨_,_,_,hca,_⟩ := mem_filter.mp hm
  calc
    _ = b*(a*divisorEdgeInverse a b c n+1) := by ring
    _ = b*(c*((a*divisorEdgeInverse a b c n+1)/c)) := by
      rw [Nat.mul_div_cancel' hca]
    _ = c*(b*((a*divisorEdgeInverse a b c n+1)/c)) := by ring
    _ = _ := by rw [hback]


theorem affine_quotient_prime_root {a b c m n p : ℕ} [Fact p.Prime]
    (he : a*b*m+b = c*n) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b)
    (hc : ¬ p ∣ c) :
    p ∣ m ↔ (n : ZMod p) = (b : ZMod p)/(c : ZMod p) := by
  have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hb0 : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hc0 : (c : ZMod p) ≠ 0 := fun h => hc ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hz : (a : ZMod p)*b*m+b = (c : ZMod p)*n := by
    simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (fun t : ℕ => (t : ZMod p)) he
  rw [← ZMod.natCast_eq_zero_iff, eq_div_iff hc0]
  constructor
  · intro hm
    simpa only [hm,mul_zero,zero_add,mul_comm] using hz.symm
  · intro hn
    have hm : (a : ZMod p)*b*m = 0 := by linear_combination hz + hn
    exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero ha0 hb0)

theorem affine_quotient_no_third_coefficient {a b c m n p : ℕ} [Fact p.Prime]
    (he : a*b*m+b = c*n) (hb : ¬ p ∣ b) (hc : p ∣ c) : ¬ p ∣ m := by
  intro hm
  have hleft : p ∣ a*b*m+b := by
    rw [he]
    exact dvd_mul_of_dvd_left hc n
  have habm : p ∣ a*b*m := dvd_mul_of_dvd_right hm (a*b)
  exact hb ((Nat.dvd_add_iff_right habm).mpr hleft)


theorem prime_square_product_iff {p d m : ℕ} (hp : p.Prime)
    (hd : p ∣ d) (hdd : ¬ p^2 ∣ d) : p^2 ∣ d*m ↔ p ∣ m := by
  obtain ⟨k,rfl⟩ := hd
  have hk : ¬ p ∣ k := by
    intro h
    apply hdd
    simpa only [pow_two] using Nat.mul_dvd_mul_left p h
  rw [pow_two,mul_assoc,Nat.mul_dvd_mul_iff_left hp.pos]
  exact ⟨fun h => (hp.dvd_mul.mp h).resolve_left hk, fun h => dvd_mul_of_dvd_right h k⟩

theorem affine_quotient_coefficient_root {a b c m n p : ℕ} (hp : p.Prime)
    (he : a*b*m+b = c*n) (hpab : p ∣ a*b) (hpab2 : ¬ p^2 ∣ a*b) :
    p ∣ m ↔ p^2 ∣ c*n-b := by
  have hsub : c*n-b = a*b*m := by omega
  rw [hsub]
  exact (prime_square_product_iff hp hpab hpab2).symm


theorem candidate_affine_quotient_root {M p u m : ℕ} [Fact p.Prime]
    (e : BlockCandidateIndex M)
    (he : candidateHigh e*candidateLow e*m+candidateLow e =
      candidateQuotient e*(u+(e.1.1.val+1)))
    (ha : ¬ p ∣ candidateHigh e) (hb : ¬ p ∣ candidateLow e)
    (hc : ¬ p ∣ candidateQuotient e) :
    p ∣ m ↔ (u : ZMod p) = candidateModRoot p e := by
  rw [affine_quotient_prime_root he ha hb hc]
  have hc0 : (candidateQuotient e : ZMod p) ≠ 0 :=
    fun h => hc ((ZMod.natCast_eq_zero_iff _ _).mp h)
  unfold candidateModRoot candidateRootNumerator
  simp only [Nat.cast_add,Nat.cast_one,Int.cast_sub,Int.cast_natCast,Int.cast_mul,
    Int.cast_add,Int.cast_one]
  rw [eq_div_iff hc0,eq_div_iff hc0]
  constructor <;> intro h <;> linear_combination h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CoarseFeatureBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem groupedKernelCoefficient_bound {D R : Type*} [Fintype D] [Fintype R]
    (δ : ℝ) (K : D × R → D × R → ℝ) {C : ℝ} (hδ : 0 ≤ δ)
    (hrow : ∀ a, (∑ b, δ*|K a b|) ≤ C) (d e : D) :
    |groupedKernelCoefficient δ K d e| ≤ δ*(Fintype.card R : ℝ)*C := by
  have hpart (r : R) : (∑ s, δ*|K (d,r) (e,s)|) ≤ C := by
    have hh := single_le_sum (s := univ) (f := fun b : D => ∑ s, δ*|K (d,r) (b,s)|)
      (fun b _ => sum_nonneg (fun s _ => mul_nonneg hδ (abs_nonneg _))) (mem_univ e)
    exact hh.trans (by simpa only [Fintype.sum_prod_type] using hrow (d,r))
  calc
    _ = δ^2*|∑ r, ∑ s, K (d,r) (e,s)| := by
      rw [groupedKernelCoefficient,abs_mul,abs_of_nonneg (sq_nonneg δ)]
    _ ≤ δ^2*(∑ r, ∑ s, |K (d,r) (e,s)|) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun r _ => abs_sum_le_sum_abs _ _))
    _ = δ*(∑ r, ∑ s, δ*|K (d,r) (e,s)|) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      ring
    _ ≤ δ*(∑ _r : R, C) := mul_le_mul_of_nonneg_left (sum_le_sum (fun r _ => hpart r)) hδ
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

theorem primeCoarseCoefficient_bound {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ)
    {C : ℝ} (hrow : ∀ i, (∑ j, channelMesh (channelFineCount m B)*|K i j|) ≤ C)
    (d e : Fin m) : |primeCoarseCoefficient m B K d e| ≤ channelMesh m*C := by
  have hr (a : Fin m × Fin (channelBlockCount m B)) :
      (∑ b, channelMesh (channelFineCount m B)*
        |K (channelIndexEquiv m B a) (channelIndexEquiv m B b)|) ≤ C := by
    rw [(channelIndexEquiv m B).sum_comp
      (fun j => channelMesh (channelFineCount m B)*|K (channelIndexEquiv m B a) j|)]
    exact hrow _
  have hh := groupedKernelCoefficient_bound (channelMesh (channelFineCount m B))
    (fun a b => K (channelIndexEquiv m B a) (channelIndexEquiv m B b))
    (channelMesh_pos (channelFineCount_pos hm hB)).le hr d e
  simpa only [primeCoarseCoefficient,Fintype.card_fin,channelMesh_block_normalization hm hB] using hh

theorem primeCoarseKernel_bound {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i, (∑ j, channelMesh (channelFineCount m B)*|K i j|) ≤ C)
    (x y : auxiliaryPrimes B → Bool) :
    |primeCoarseKernel m B K x y| ≤ (m : ℝ)^2*C/channelMesh m := by
  have hμ := channelMesh_pos hm
  have hterm (d e : Fin m) :
      |primeCoarseCoefficient m B K d e*primeCoarseFeature m B d x*primeCoarseFeature m B e y| ≤
        C/channelMesh m := by
    rw [abs_mul,abs_mul,
      abs_of_nonneg (primeCoarseFeature_bounds hm d x).1,
      abs_of_nonneg (primeCoarseFeature_bounds hm e y).1]
    have hh := mul_le_mul
      (mul_le_mul (primeCoarseCoefficient_bound hm hB K hrow d e)
        (primeCoarseFeature_bounds hm d x).2 (primeCoarseFeature_bounds hm d x).1
        (mul_nonneg hμ.le hC))
      (primeCoarseFeature_bounds hm e y).2 (primeCoarseFeature_bounds hm e y).1
      (by positivity : 0 ≤ channelMesh m*C*(1/channelMesh m))
    exact hh.trans_eq (by field_simp)
  unfold primeCoarseKernel
  calc
    _ ≤ ∑ d : Fin m, ∑ e : Fin m,
        |primeCoarseCoefficient m B K d e*primeCoarseFeature m B d x*primeCoarseFeature m B e y| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _d : Fin m, ∑ _e : Fin m, C/channelMesh m :=
      sum_le_sum (fun d _ => sum_le_sum (fun e _ => hterm d e))
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end JointDickman

end OAI

end
