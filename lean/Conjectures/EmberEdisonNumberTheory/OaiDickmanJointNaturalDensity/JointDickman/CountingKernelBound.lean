import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BlockOriginSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleBigO
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LatentRowSquareMass
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstFormMass
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedSmoothFeatures
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AmplificationTensorProfile
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstPairMassBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedCandidateMultiplicity
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BlockMatrixIndices
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidateSquareMoment
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceMovingCutoff

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/AuxiliaryExceptionalEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology

noncomputable def auxiliarySampleCost (C H₀ X : ℝ) (N : ℕ) (T a b : ℝ) : ℝ :=
  (((Real.log a)^10)⁻¹)^2*
    (48000*(2*(1+Real.log (2*T+1))+
      ((H₀*(Real.log X)^2+1)*X^(5/12:ℝ))*Real.sqrt (2*T)*a/N))+
    b^2*(C/(Real.log a)^2)

theorem auxiliary_exceptional_energy (P₀ Q₀ B : ℝ)
    (hP₀ : 2*Real.exp 1 ≤ P₀) (hPQ : P₀ ≤ Q₀)
    (hlogP : 1 ≤ Real.log P₀) (hQ₀ : 1 ≤ Real.log Q₀)
    (hH : 2 ≤ mrtBaseResolution P₀ Q₀ (1/12)) (hB : 1 ≤ B) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ᶠ X : ℝ in atTop,
      let J := mellinBandCount Q₀ (Real.sqrt (Real.log X)) hQ₀
      let D := canonicalMellinBands P₀ Q₀ (1/12)
      ∀ (N : ℕ) (P K : Finset ℕ) (bin : ℕ → ℕ) (lower : ℕ → ℝ) (δ : ℝ),
      0 < N → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, bin p ∈ K) →
      1 ≤ δ → δ ≤ 2 →
      (∀ p ∈ P, lower (bin p) ≤ p ∧ (p:ℝ) ≤ δ*lower (bin p)) →
      (∀ k ∈ K, A ≤ lower k ∧ 2 ≤ (N:ℝ)/lower k) →
      ∀ (F : ℕ → ℂ), Multiplicative F → (∀ n, ‖F n‖ ≤ 1) →
      ∀ (E : Set ℝ) (T b : ℝ), MeasurableSet E → 0 < T → T ≤ X →
      E ⊆ Set.Ioc (-T) T → E ⊆ mrtNoSmallBand D.bins (D.polynomial F) D.threshold J →
      (∀ k ∈ K, 2*T ≤ (lower k)^B) →
      (∀ k ∈ K, ∀ t ∈ E, ‖mrtCofactorPolynomial P F N (lower k) t‖ ≤ b) →
      (∫ t in E, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤
        5632*Real.exp 1*(T/N+1)*
          ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2+(δ-1))+
        8*(K.card:ℝ)*(∑ k ∈ K,
          auxiliarySampleCost C (mrtBaseResolution P₀ Q₀ (1/12)) X N T (lower k) b)+
        16*Real.exp 1*(T/N+2)*
          (((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N := by
  obtain ⟨C,hC,hbound⟩ := ramare_product_integral_bound B hB
  obtain ⟨A,hA⟩ := eventually_atTop.mp hbound
  refine ⟨C,max 1 A,hC,le_max_left _ _,?_⟩
  filter_upwards [canonical_exceptional_samples P₀ Q₀ hP₀ hPQ hlogP hQ₀ hH] with X hX
  dsimp only at hX ⊢
  intro N P K bin lower δ hN hP hbin hδ hδ2 hL hlow F hF hFb E T b
    hEm hT hTX hET hEres hTB hb
  have hfull := auxiliary_band_full_energy P hP K bin hbin lower hN hδ hδ2 hL
    F hF hFb hT hET
  have hsum := sum_le_sum (s := K) (fun k hk => show
      (∫ t in E, ‖mrtExponentialPolynomial (P.filter (fun p => bin p=k))
        (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t*
        mrtCofactorPolynomial P F N (lower k) t‖^2) ≤
      2*auxiliarySampleCost C (mrtBaseResolution P₀ Q₀ (1/12)) X N T (lower k) b from by
    apply hA (lower k) ((le_max_right 1 A).trans (hlow k hk).1)
      N P (P.filter (fun p => bin p=k)) F F
      ((le_max_left 1 A).trans (hlow k hk).1) (hlow k hk).2
      (fun n _ => hFb n) (fun n _ => hFb n) ?_ E T b
      ((mrtBaseResolution P₀ Q₀ (1/12)*(Real.log X)^2+1)*X^(5/12:ℝ))
      hEm hT.le hET (hTB k hk) ?_ (hb k hk)
    · intro p hp
      obtain ⟨hp,hpk⟩ := mem_filter.mp hp
      have hl := hL p hp
      rw [hpk] at hl
      exact ⟨hP p hp,hl.1,hl.2.trans
        (mul_le_mul_of_nonneg_right hδ2 (by linarith [(hlow k hk).1,le_max_left 1 A]))⟩
    · intro U hUE hsep
      refine hX F (fun n _ => hFb n) U ?_ hsep ?_
      · intro t ht
        obtain ⟨hlo,hhi⟩ := hET (hUE t ht)
        exact (abs_le.mpr ⟨by linarith,by linarith⟩).trans hTX
      · intro t ht
        exact hEres (hUE t ht))
  rw [← mul_sum] at hsum
  have hc : (0:ℝ) ≤ K.card := Nat.cast_nonneg _
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingRamp.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def countingRamp (δ s x : ℝ) : ℝ := averagingRamp s (s+δ) x

theorem countingRamp_bounds {δ : ℝ} (hδ : 0 < δ) (s x : ℝ) :
    0 ≤ countingRamp δ s x ∧ countingRamp δ s x ≤ 1 :=
  averagingRamp_bounds (by linarith) x

theorem countingRamp_zero {δ s x : ℝ} (hδ : 0 < δ) (hx : x ≤ s) :
    countingRamp δ s x = 0 := averagingRamp_zero (by linarith) hx

theorem countingRamp_one {δ s x : ℝ} (hδ : 0 < δ) (hx : s+δ ≤ x) :
    countingRamp δ s x = 1 := averagingRamp_one (by linarith) hx

theorem countingRamp_continuous {δ : ℝ} (_hδ : 0 < δ) :
    Continuous (fun q : ℝ × ℝ => countingRamp δ q.1 q.2) := by
  have he (s x : ℝ) : countingRamp δ s x = (min (s+δ) (max s x)-s)/δ := by
    unfold countingRamp averagingRamp
    congr 1
    ring
  simp_rw [he]
  exact (((continuous_fst.add continuous_const).min (continuous_fst.max continuous_snd)).sub
    continuous_fst).div_const δ

open Classical in
theorem countingRamp_sharp_error {δ : ℝ} (hδ : 0 < δ) (s x : ℝ) :
    0 ≤ (if s < x then (1 : ℝ) else 0)-countingRamp δ s x ∧
      (if s < x then (1 : ℝ) else 0)-countingRamp δ s x ≤
        (if s < x ∧ x < s+δ then (1 : ℝ) else 0) := by
  by_cases hx : s < x
  · rw [ite_eq_left hx]
    by_cases hhi : x < s+δ
    · rw [ite_eq_left ⟨hx,hhi⟩]
      have hh := countingRamp_bounds hδ s x
      constructor <;> linarith
    · rw [ite_eq_right (fun hh => hhi hh.2),countingRamp_one hδ (le_of_not_gt hhi)]
      norm_num
  · rw [ite_eq_right hx,ite_eq_right (fun hh => hx hh.1),
      countingRamp_zero hδ (le_of_not_gt hx)]
    norm_num

open Classical in
theorem finiteCandidateCutoff_threshold {B T N u M : ℕ} (hT : 0 < T)
    (e : BlockCandidateIndex M) (hc : 0 < candidateQuotient e) :
    finiteCandidateCutoff B T N u e =
      (if ((u+(e.1.1.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1)) <
          (candidateLow e : ℝ)/((T : ℝ)*candidateQuotient e) then
        candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e else 0) := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hcr : (0 : ℝ) < candidateQuotient e := by exact_mod_cast hc
  have hden : (0 : ℝ) < (T : ℝ)*(N+1) := by positivity
  have he : (candidateQuotient e*(u+(e.1.1.val+1)) < candidateLow e*(N+1)) ↔
      ((u+(e.1.1.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1)) <
        (candidateLow e : ℝ)/((T : ℝ)*candidateQuotient e) := by
    rw [div_lt_div_iff₀ hden (mul_pos hTr hcr)]
    constructor
    · intro h
      have hh : (candidateQuotient e : ℝ)*(u+(e.1.1.val+1)) < (candidateLow e : ℝ)*(N+1) := by
        exact_mod_cast h
      have hm := mul_lt_mul_of_pos_left hh hTr
      convert hm using 1 <;> push_cast <;> ring
    · intro h
      have hm : (T : ℝ)*((candidateQuotient e : ℝ)*(u+(e.1.1.val+1))) <
          (T : ℝ)*((candidateLow e : ℝ)*(N+1)) := by convert h using 1 <;> push_cast <;> ring
      have hh := (mul_lt_mul_iff_right₀ hTr).mp hm
      exact_mod_cast hh
  unfold finiteCandidateCutoff
  by_cases h : candidateQuotient e*(u+(e.1.1.val+1)) < candidateLow e*(N+1)
  · rw [ite_eq_left h,ite_eq_left (he.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun hh => h (he.mpr hh))]

noncomputable def countingBand (δ s x : ℝ) : ℝ :=
  countingRamp δ (s-δ) x*(1-countingRamp δ (s+δ) x)

theorem countingBand_bounds {δ : ℝ} (hδ : 0 < δ) (s x : ℝ) :
    0 ≤ countingBand δ s x ∧ countingBand δ s x ≤ 1 := by
  have ha := countingRamp_bounds hδ (s-δ) x
  have hb := countingRamp_bounds hδ (s+δ) x
  unfold countingBand
  constructor
  · exact mul_nonneg ha.1 (by linarith)
  · nlinarith

theorem countingBand_continuous {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun q : ℝ × ℝ => countingBand δ q.1 q.2) := by
  have ha := (countingRamp_continuous hδ).comp
    (((continuous_fst.sub continuous_const).prodMk continuous_snd) :
      Continuous (fun q : ℝ × ℝ => (q.1-δ,q.2)))
  have hb := (countingRamp_continuous hδ).comp
    (((continuous_fst.add continuous_const).prodMk continuous_snd) :
      Continuous (fun q : ℝ × ℝ => (q.1+δ,q.2)))
  exact ha.mul (continuous_const.sub hb)

open Classical in
theorem countingRamp_error_le_band {δ : ℝ} (hδ : 0 < δ) (s x : ℝ) :
    |(if s < x then (1 : ℝ) else 0)-countingRamp δ s x| ≤ countingBand δ s x := by
  obtain ⟨hpos,hle⟩ := countingRamp_sharp_error hδ s x
  rw [abs_of_nonneg hpos]
  by_cases hx : s < x ∧ x < s+δ
  · have ha : countingRamp δ (s-δ) x = 1 :=
      countingRamp_one hδ (by linarith [hx.1])
    have hb : countingRamp δ (s+δ) x = 0 := countingRamp_zero hδ hx.2.le
    simp only [countingBand,ha,hb,sub_zero,mul_one]
    exact (countingRamp_bounds hδ s x).1 |> fun hh => by
      rw [ite_eq_left hx.1]; linarith
  · rw [ite_eq_right hx] at hle
    exact hle.trans (countingBand_bounds hδ s x).1

theorem countingBand_zero {δ s x : ℝ} (hδ : 0 < δ)
    (hx : x ≤ s-δ ∨ s+2*δ ≤ x) : countingBand δ s x = 0 := by
  rcases hx with hx | hx
  · simp only [countingBand,countingRamp_zero hδ hx,zero_mul]
  · have hh : countingRamp δ (s+δ) x = 1 := countingRamp_one hδ (by linarith)
    simp only [countingBand,hh,sub_self,mul_zero]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingTensorProfile.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open scoped Topology

noncomputable def countingTensorProfile (δ : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  amplificationSpatialProfile (v 0) (v 1) (v 2)*countingRamp δ (v 3) (v 1/v 2)

noncomputable def countingBoxWeight (B : ℕ) (δ s σ x y z : ℝ) : ℝ :=
  amplificationBoxWeight B s x y z*countingRamp δ σ (y/z)

set_option maxHeartbeats 4000000 in
theorem countingTensorProfile_continuous {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (countingTensorProfile δ) tensorParameterBox := by
  have hv (i : Fin 4) : ContinuousOn (fun v : Fin 4 → ℝ => v i) tensorParameterBox :=
    (continuous_apply i).continuousOn
  have hz : ∀ v ∈ tensorParameterBox, v 2 ≠ 0 := by
    intro v h
    have hh : (1/4 : ℝ) ≤ v 2 := h.1 (2 : Fin 4)
    exact ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hh)
  have hxz : ContinuousOn (fun v : Fin 4 → ℝ => v 0 / v 2) tensorParameterBox :=
    (hv 0).div (hv 2) hz
  have hyz : ContinuousOn (fun v : Fin 4 → ℝ => v 1 / v 2) tensorParameterBox :=
    (hv 1).div (hv 2) hz
  have hb₀ : ContinuousOn (fun v : Fin 4 → ℝ => amplificationBump (v 0 / v 2))
      tensorParameterBox := amplificationBump.continuous.comp_continuousOn hxz
  have hb₁ : ContinuousOn (fun v : Fin 4 → ℝ => amplificationBump (v 1 / v 2))
      tensorParameterBox := amplificationBump.continuous.comp_continuousOn hyz
  have hw : ContinuousOn (fun v : Fin 4 → ℝ => dyadicPartitionWeight (v 2))
      tensorParameterBox := dyadicPartitionWeight_smooth.continuous.comp_continuousOn (hv 2)
  have hp := (hv 3).prodMk hyz
  have hr := (countingRamp_continuous hδ).comp_continuousOn hp
  have hs := (hb₀.mul hb₁).mul hw
  have hprod := hs.mul hr
  exact hprod.congr (fun _ _ => rfl)

theorem countingTensorProfile_cutoff (δ σ x y z : ℝ) :
    countingTensorProfile δ ![x,y,z,σ]*tensorCutoff x y z =
      amplificationSpatialProfile x y z*countingRamp δ σ (y/z) := by
  change (amplificationSpatialProfile x y z*countingRamp δ σ (y/z))*tensorCutoff x y z = _
  by_cases h : amplificationSpatialProfile x y z = 0
  · simp only [h,zero_mul]
  · rw [amplificationSpatialProfile_cutoff h,mul_one]

theorem countingBoxWeight_freezing {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ, 0 < B → ∀ s σ x y z : ℝ,
      |countingBoxWeight B δ s σ x y z-
        amplificationBump s*(countingTensorProfile δ ![x,y,z,σ]*tensorCutoff x y z)| ≤
        (C/B)*tensorCutoff x y z := by
  obtain ⟨C,hC,hfreeze⟩ := amplificationBoxWeight_freezing
  refine ⟨C,hC,?_⟩
  intro B hB s σ x y z
  rw [countingTensorProfile_cutoff]
  change |amplificationBoxWeight B s x y z*countingRamp δ σ (y/z)-
    amplificationBump s*(amplificationSpatialProfile x y z*countingRamp δ σ (y/z))| ≤ _
  have he : amplificationBoxWeight B s x y z*countingRamp δ σ (y/z)-
      amplificationBump s*(amplificationSpatialProfile x y z*countingRamp δ σ (y/z)) =
      (amplificationBoxWeight B s x y z-amplificationTensorProfile ![x,y,z,s])*
        countingRamp δ σ (y/z) := by
        change _ = (amplificationBoxWeight B s x y z-amplificationBump s*amplificationSpatialProfile x y z)*_
        ring
  rw [he,abs_mul,abs_of_nonneg (countingRamp_bounds hδ σ (y/z)).1]
  exact (mul_le_mul_of_nonneg_left (countingRamp_bounds hδ σ (y/z)).2 (abs_nonneg _)).trans
    (by simpa only [mul_one] using hfreeze B hB s x y z)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingBoxFeatures.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem counting_box_feature_comparison
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {t η δ : ℝ} (ht : 0 < t) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ ζ : ℝ, 0 < ζ → ∃ P : MvPolynomial (Fin 4) ℝ,
      ∃ c : (Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d, c d 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c d 0) ∧
      ∃ H m : (Fin 4 →₀ ℕ) → ℕ, (∀ d, 0 < m d) ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B → (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ s σ : ℤ → ℝ, (∀ k ∈ S, |σ k| ≤ 3) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*|geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun k x y z => countingBoxWeight B δ (s k) (σ k) x y z) g h-
        (singularSeries j/(j : ℝ))*(∑ x, ∑ y,
          fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
            g x*h y*weightedPolynomialPrimeKernel P m B j c H T t S σ (fun k => amplificationBump (s k)) x y)| ≤
        ε B+ζ*(T/j)*singularSeries j ∧
        ∀ x y, |weightedPolynomialPrimeKernel P m B j c H T t S σ (fun k => amplificationBump (s k)) x y| ≤ C₀ := by
  obtain ⟨C,hC,hfreeze⟩ := countingBoxWeight_freezing hδ
  obtain ⟨D,hD,ε₀,hε₀,hmass⟩ := smooth_arithmetic_mass_bound hSD hSW hM hMP ht hη
  have hrate : Tendsto (fun B : ℕ => C/(B : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  intro ζ hζ
  obtain ⟨P,c,hc,H,m,hm,C₀,hC₀,e,he,hcompare⟩ := weighted_smooth_arithmetic_feature_comparison
    hSD hSW hM hMP (countingTensorProfile δ) (countingTensorProfile_continuous hδ) ht hη
    (ζ/2) (by positivity)
  have hbudget : ∀ᶠ B : ℕ in atTop, (C/(B : ℝ))*D ≤ ζ/2 :=
    (hrate.mul_const D).eventually_le_const (by simpa using half_pos hζ)
  refine ⟨P,c,hc,H,m,hm,C₀,hC₀,fun B => e B+(C/(B : ℝ))*ε₀ B,?_,?_⟩
  · simpa using he.add (hrate.mul hε₀)
  filter_upwards [hcompare,hmass,hbudget,eventually_gt_atTop 0] with B hb hmassB hbud hB
  intro j _ Q hQ hscale hcut T hT hlag S hbox hlog s σ hσ g h hg hh
  obtain ⟨hcomp,hbound⟩ := hb j Q hQ hscale hcut T hT hlag S hbox hlog σ hσ
    (fun k => amplificationBump (s k)) (fun k _ => by
      rw [abs_of_nonneg (amplificationBump_bounds (s k)).1]
      exact (amplificationBump_bounds (s k)).2) g h hg hh
  refine ⟨?_,hbound⟩
  let A := geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => countingBoxWeight B δ (s k) (σ k) x y z) g h
  let A₀ := geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => amplificationBump (s k)*(countingTensorProfile δ ![x,y,z,σ k]*tensorCutoff x y z)) g h
  let V := geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun _ x y z => tensorCutoff x y z) (fun _ => 1) (fun _ => 1)
  let K := (singularSeries j/(j : ℝ))*(∑ x, ∑ y,
    fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*g x*h y*
      weightedPolynomialPrimeKernel P m B j c H T t S σ (fun k => amplificationBump (s k)) x y)
  have hdiff : |A-A₀| ≤ (C/(B : ℝ))*V := by
    change |geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S _ g h-
      geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T t S _ g h| ≤ _
    rw [← geometricSmoothArithmeticSum_sub,← geometricSmoothArithmeticSum_smul]
    apply geometricSmoothArithmeticSum_abs_le _ _ _ _ _ _ _ _ _ _ _ g h hg hh
    intro k _ x y z
    exact hfreeze B hB (s k) (σ k) x y z
  have hV : T*V ≤ ε₀ B+D*(T/j)*singularSeries j :=
    hmassB j Q hQ hscale hcut T hT hlag S hbox hlog
  have hdiff' : T*|A-A₀| ≤ (C/(B : ℝ))*(ε₀ B+D*(T/j)*singularSeries j) := by
    calc
      _ ≤ T*((C/(B : ℝ))*V) := mul_le_mul_of_nonneg_left hdiff hT.le
      _ = (C/(B : ℝ))*(T*V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hV (div_nonneg hC (Nat.cast_nonneg B))
  have hSp := (singularSeries_bounds hMP j).1
  have hbud' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbud (show 0 ≤ T/(j : ℝ) by positivity)) hSp
  have hcomp' : T*|A₀-K| ≤ e B+(ζ/2)*(T/j)*singularSeries j := hcomp
  change T*|A-K| ≤ _
  have htri := mul_le_mul_of_nonneg_left (abs_sub_le A A₀ K) hT.le
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingDyadicIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem normalized_counting_ratio {N T : ℝ} (hN : N ≠ 0) (hT : T ≠ 0) (b c : ℝ) :
    (b/N)/(c/(N/T)) = b/(T*c) := by
  by_cases hc : c = 0
  · simp [hc]
  · field_simp [hN,hT,hc]

noncomputable def rampedAmplificationArithmeticSum (B j : ℕ) (T : ℝ) (U V : ℕ)
    (δ σ : ℝ) (g h : (auxiliaryPrimes B → Bool) → ℝ) : ℝ :=
  B*∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
    amplificationArithmeticTerm B j T g h c b a*countingRamp δ σ (b/(T*c))

theorem counting_dyadic_identity {B : ℕ} (hB : 30 ≤ B) {T : ℝ}
    (hT : 1 ≤ T) (hlogT : Real.log T ≤ (B : ℝ)/10) (j U V : ℕ) (δ σ : ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (hU : ∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
      ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U)
    (hV : ∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
      ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊ ≤ V) :
    geometricSmoothArithmeticSum B j (1/4) (17/4) (1/4) (17/4) T (Real.log 2)
      (dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T))
      (fun k x y z => countingBoxWeight B δ (Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B) σ x y z)
      g h = rampedAmplificationArithmeticSum B j T U V δ σ g h := by
  have hTpos := lt_of_lt_of_le zero_lt_one hT
  let S := dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T)
  obtain ⟨hLU,_,hbracket⟩ := dyadic_scale_window hB hT hlogT
  unfold geometricSmoothArithmeticSum rampedAmplificationArithmeticSum
  congr 1
  have hratio (k : ℤ) (b c : ℕ) :
      ((b : ℝ)/Real.exp ((k : ℝ)*Real.log 2))/(c/(Real.exp ((k : ℝ)*Real.log 2)/T)) = b/(T*c) :=
    normalized_counting_ratio (Real.exp_pos _).ne' hTpos.ne' _ _
  simp only [countingBoxWeight, hratio]
  have hfactor (c b a : ℕ) (k : ℤ) :
      (if a = b+j*c then
        signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) a*
        signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) b*
        coefficientWeight B c*
        (amplificationBoxWeight B (Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B)
          (a/Real.exp ((k : ℝ)*Real.log 2)) (b/Real.exp ((k : ℝ)*Real.log 2))
          (c/(Real.exp ((k : ℝ)*Real.log 2)/T))*countingRamp δ σ (b/(T*c))) else 0) =
      amplificationBoxTerm B j T (Real.exp ((k : ℝ)*Real.log 2)) g h c b a*
        countingRamp δ σ (b/(T*c)) := by
    unfold amplificationBoxTerm
    split_ifs <;> ring
  simp only [hfactor]
  change (∑ k ∈ S,
      ∑ c ∈ Ioc ⌊(1/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊
        ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊,
      ∑ b ∈ Ioc ⌊(1/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊
        ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊,
      ∑ a ∈ Ioc ⌊(1/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊
        ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊,
        (amplificationBoxTerm B j T (Real.exp ((k : ℝ)*Real.log 2)) g h c b a*countingRamp δ σ (b/(T*c)))) = _
  calc
    _ = ∑ k ∈ S, ∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
        (amplificationBoxTerm B j T (Real.exp ((k : ℝ)*Real.log 2)) g h c b a*countingRamp δ σ (b/(T*c))) := by
      apply sum_congr rfl
      intro k hk
      apply finite_triple_sum_extend
      · intro n hn
        obtain ⟨hnl,hnu⟩ := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hnl,hnu.trans (hU k hk)⟩
      · intro n hn
        obtain ⟨hnl,hnu⟩ := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hnl,hnu.trans (hV k hk)⟩
      · intro c b a hf
        exact amplificationBoxTerm_support B j hTpos (Real.exp_pos _) g h c b a (left_ne_zero_of_mul hf)
    _ = ∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
        ∑ k ∈ S, (amplificationBoxTerm B j T (Real.exp ((k : ℝ)*Real.log 2)) g h c b a*countingRamp δ σ (b/(T*c))) :=
      sum_triple_interchange S (Ioc 0 U) (Ioc 0 V) _
    _ = _ := by
      apply sum_congr rfl
      intro c hc
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      simp_rw [amplificationBoxTerm_eq B j hTpos (Real.exp_pos _) g h c b a,div_div_eq_mul_div]
      rw [show (∑ k ∈ S, amplificationArithmeticTerm B j T g h c b a*
          dyadicPartitionWeight ((c : ℝ)*T/Real.exp ((k : ℝ)*Real.log 2))*countingRamp δ σ (b/(T*c))) =
          (amplificationArithmeticTerm B j T g h c b a*
            ∑ k ∈ S, dyadicPartitionWeight ((c : ℝ)*T/Real.exp ((k : ℝ)*Real.log 2)))*countingRamp δ σ (b/(T*c)) by simp only [mul_sum, sum_mul]]
      by_cases he : amplificationArithmeticTerm B j T g h c b a = 0
      · simp [he]
      · have hBp : 0 < B := lt_of_lt_of_le (by norm_num) hB
        obtain ⟨hlo,hhi⟩ := amplificationArithmeticTerm_log_support hBp j T g h c b a he
        have hcp : (0 : ℝ) < c := by exact_mod_cast (mem_Ioc.mp hc).1
        obtain ⟨hcl,hcu⟩ := hbracket c hcp hlo hhi
        rw [geometric_dyadic_partition hLU (c*T) hcl hcu,mul_one]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingArithmeticFeatures.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def countingPrimeKernel (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B j : ℕ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H : (Fin 4 →₀ ℕ) → ℕ) (T σ : ℝ) :
    (auxiliaryPrimes B → Bool) → (auxiliaryPrimes B → Bool) → ℝ :=
  weightedPolynomialPrimeKernel P m B j c H T (Real.log 2)
    (dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T))
    (fun _ => σ)
    (fun k => amplificationBump (Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B))

theorem counting_arithmetic_feature_comparison
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {η w : ℝ} (hη : 0 < η) (hw : 0 < w) :
    ∀ δ : ℝ, 0 < δ → ∃ P : MvPolynomial (Fin 4) ℝ,
      ∃ c : (Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d, c d 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c d 0) ∧
      ∃ H m : (Fin 4 →₀ ℕ) → ℕ, (∀ d, 0 < m d) ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B → (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 1 ≤ T → Real.log T ≤ (B : ℝ)/10 → η*T ≤ j →
      ∀ σ : ℝ, |σ| ≤ 3 →
      ∀ U V : ℕ,
      (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
        ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U) →
      (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
        ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊ ≤ V) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*|rampedAmplificationArithmeticSum B j T U V w σ g h-
        (singularSeries j/(j : ℝ))*(∑ x, ∑ y,
          fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*g x*h y*
            countingPrimeKernel P m B j c H T σ x y)| ≤ ε B+δ*(T/j)*singularSeries j ∧
        ∀ x y, |countingPrimeKernel P m B j c H T σ x y| ≤ C₀ := by
  intro δ hδ
  obtain ⟨P,c,hc,H,m,hm,C₀,hC₀,ε,hε,hcompare⟩ := counting_box_feature_comparison
    hSD hSW hM hMP (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hη hw δ hδ
  refine ⟨P,c,hc,H,m,hm,C₀,hC₀,ε,hε,?_⟩
  filter_upwards [hcompare,eventually_ge_atTop 30] with B hb hB
  intro j _ Q hQ hscale hcut T hT hlogT hlag σ hσ U V hU hV g h hg hh
  obtain ⟨_,hwindow,_⟩ := dyadic_scale_window hB hT hlogT
  let S := dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T)
  let s := fun k : ℤ => Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B
  have he := hb j Q hQ hscale hcut T (lt_of_lt_of_le zero_lt_one hT) hlag S
    (fun k hk => (hwindow k hk).1) (fun k hk => (hwindow k hk).2) s (fun _ => σ)
    (fun _ _ => hσ) g h hg hh
  rw [counting_dyadic_identity hB hT hlogT j U V w σ g h hU hV] at he
  exact he

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingCoefficientRegularity.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def countingTermCoefficient (P : MvPolynomial (Fin 4) ℝ)
    (d : Fin 4 →₀ ℕ) (m B j : ℕ) (c : ℕ → ℝ) (H : ℕ)
    (T σ : ℝ) (a b : Fin m) : ℝ :=
  weightedTermCoefficient P d m B j c H T (Real.log 2)
    (dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T))
    (fun _ => σ) (fun k => amplificationBump (Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B)) a b

theorem countingPrimeKernel_coefficients (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B j : ℕ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H : (Fin 4 →₀ ℕ) → ℕ) (T σ : ℝ) (x y : auxiliaryPrimes B → Bool) :
    countingPrimeKernel P m B j c H T σ x y =
      ∑ d ∈ P.support, ∑ a, ∑ b, countingTermCoefficient P d (m d) B j (c d) (H d) T σ a b*
        primeCoarseFeature (m d) B a x*primeCoarseFeature (m d) B b y := by
  unfold countingPrimeKernel weightedPolynomialPrimeKernel
  apply sum_congr rfl
  intro d _
  rw [weightedPolynomialTermKernel_coefficients]
  rfl

theorem countingTermCoefficient_regular
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (H : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ (j k : ℕ) (T σ σ' : ℝ),
      1 ≤ T → Real.log T ≤ (B : ℝ)/10 → η*T ≤ j → η*T ≤ k →
      |σ| ≤ 3 → |σ'| ≤ 3 → ∀ a b : Fin m,
      |countingTermCoefficient P d m B j c H T σ a b-
        countingTermCoefficient P d m B k c H T σ' a b| ≤ C*(|(j : ℝ)-k|/T+|σ-σ'|) := by
  obtain ⟨C₁,hC₁,hLag⟩ := weightedTermCoefficient_lag_variation hM hMP P d hm c hc H
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hη
  obtain ⟨C₂,hC₂,hAmp⟩ := weightedTermCoefficient_parameter_variation hM hMP P d hm c hc H
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  refine ⟨C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  filter_upwards [hLag,hAmp,eventually_ge_atTop 30] with B hLag hAmp hB
  intro j k T σ σ' hT hlog hj hk hσ hσ' a b
  let S := dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T)
  let r := fun u : ℤ => amplificationBump (Real.log (Real.exp ((u : ℝ)*Real.log 2)/T)/B)
  have hS : ∀ u ∈ S, (9/10 : ℝ)*B ≤ Real.log (Real.exp ((u : ℝ)*Real.log 2)/T) := by
    intro u hu
    exact (((dyadic_scale_window hB hT hlog).2.1 u hu).2).1
  have hr : ∀ u ∈ S, |r u| ≤ 1 := by
    intro u _
    rw [abs_of_nonneg (amplificationBump_bounds _).1]
    exact (amplificationBump_bounds _).2
  have hl := hLag j k T (lt_of_lt_of_le zero_lt_one hT) hj hk S hS (fun _ => σ)
    (fun _ _ => hσ) r hr a b
  have ha := hAmp k T S hS (fun _ => σ) (fun _ => σ') (fun _ _ => hσ) (fun _ _ => hσ')
    r hr |σ-σ'| (abs_nonneg _) (fun _ _ => le_rfl) a b
  change |countingTermCoefficient P d m B j c H T σ a b-
    countingTermCoefficient P d m B k c H T σ a b| ≤ _ at hl
  change |countingTermCoefficient P d m B k c H T σ a b-
    countingTermCoefficient P d m B k c H T σ' a b| ≤ _ at ha
  have ht := (abs_sub_le (countingTermCoefficient P d m B j c H T σ a b)
    (countingTermCoefficient P d m B k c H T σ a b)
    (countingTermCoefficient P d m B k c H T σ' a b)).trans (add_le_add hl ha)
  apply ht.trans
  rw [mul_div_assoc]
  have hnn : 0 ≤ |(j : ℝ)-k|/T := div_nonneg (abs_nonneg _) (by linarith)
  nlinarith [mul_nonneg hC₁ (abs_nonneg (σ-σ')),mul_nonneg hC₂ hnn]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/NormalizedLagCoefficient.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem normalized_coefficient_difference {T η x y a b A L : ℝ}
    (hT : 0 < T) (hη : 0 < η) (hx : η*T ≤ x) (hy : η*T ≤ y)
    (hb : |b| ≤ A)
    (hab : |a-b| ≤ L*|x-y|/T) :
    |(T/x)*a-(T/y)*b| ≤ (L/η+A/η^2)*|x-y|/T := by
  have hx0 : 0 < x := (mul_pos hη hT).trans_le hx
  have ht : |T/x| ≤ 1/η := by
    rw [abs_of_pos (div_pos hT hx0)]
    convert div_le_div_of_nonneg_left hT.le (mul_pos hη hT) hx using 1; field_simp
  have hh := reciprocal_lag_difference hT hη hx hy
  calc
    _ = |(T/x)*(a-b)+(T/x-T/y)*b| := by congr 1; ring
    _ ≤ |(T/x)*(a-b)|+|(T/x-T/y)*b| := abs_add_le _ _
    _ = |T/x| *|a-b|+|T/x-T/y| *|b| := by rw [abs_mul,abs_mul]
    _ ≤ (1/η)*(L*|x-y|/T)+(|x-y|/(η^2*T))*A := by
      exact add_le_add (mul_le_mul ht hab (abs_nonneg _) (by positivity))
        (mul_le_mul hh hb (abs_nonneg _) (by positivity))
    _ = _ := by ring

theorem countingTermCoefficient_bounded
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (H : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ B : ℕ in atTop, ∀ (j : ℕ) (T σ : ℝ),
      1 ≤ T → Real.log T ≤ (B : ℝ)/10 → |σ| ≤ 3 → ∀ a b : Fin m,
      |countingTermCoefficient P d m B j c H T σ a b| ≤ A := by
  obtain ⟨A,hA,hbound⟩ := weightedTermCoefficient_bounded hM hMP P d hm c hc H
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  refine ⟨A,hA,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 30] with B hbound hB
  intro j T σ hT hlog hσ a b
  apply hbound j T _
  · intro k hk
    exact (((dyadic_scale_window hB hT hlog).2.1 k hk).2).1
  · exact fun _ _ => hσ
  · intro k _
    rw [abs_of_nonneg (amplificationBump_bounds _).1]
    exact (amplificationBump_bounds _).2

theorem counting_normalized_coefficient_regular
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (H : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ ∀ᶠ B : ℕ in atTop, ∀ (j k : ℕ) (T σ : ℝ),
      1 ≤ T → Real.log T ≤ (B : ℝ)/10 → η*T ≤ j → η*T ≤ k → |σ| ≤ 3 →
      ∀ a b : Fin m,
        |(T/j)*countingTermCoefficient P d m B j c H T σ a b| ≤ A ∧
        |(T/j)*countingTermCoefficient P d m B j c H T σ a b-
          (T/k)*countingTermCoefficient P d m B k c H T σ a b| ≤ L*|(j : ℝ)-k|/T := by
  obtain ⟨A,hA,hbound⟩ := countingTermCoefficient_bounded hM hMP P d hm c hc H
  obtain ⟨L,hL,hreg⟩ := countingTermCoefficient_regular hM hMP P d hm c hc H hη
  refine ⟨A/η,L/η+A/η^2,by positivity,by positivity,?_⟩
  filter_upwards [hbound,hreg] with B hbound hreg
  intro j k T σ hT hlog hj hk hσ a b
  have hT0 : 0 < T := by linarith
  have hj0 : (0 : ℝ) < j := (mul_pos hη hT0).trans_le hj
  have hratio : T/(j : ℝ) ≤ 1/η := by
    convert div_le_div_of_nonneg_left hT0.le (mul_pos hη hT0) hj using 1; field_simp
  constructor
  · rw [abs_mul,abs_of_pos (div_pos hT0 hj0)]
    exact (mul_le_mul hratio (hbound j T σ hT hlog hσ a b) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · apply normalized_coefficient_difference hT0 hη hj hk (hbound k T σ hT hlog hσ a b)
    simpa [mul_div_assoc] using hreg j k T σ σ hT hlog hj hk hσ hσ a b

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/FixedResidueEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory Classical

theorem residueBinAverage_dilate_energy_le {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ)
    (w v : ArithmeticFunction ℝ) (c : ℝ)
    {d : ℕ} (hd : 0 < d) (e a : ℕ) (hc : 0 ≤ c ∧ c ≤ d)
    (hweight : ∀ k, w (d*k) = c*v k)
    (hbin : ∀ k, binLabel E ζ (d*k) = binLabel E ζ k)
    {H X : ℝ} (hH : 0 < H) (hX : 0 < X) :
    (1/X)*(∫ z in X..2*X, ‖residueBinAverage E ζ μ w ((d*a : ℕ) : ZMod (d*e)) H z‖^2) ≤
    (1/(X/d))*(∫ z in (X/d)..2*(X/d), ‖residueBinAverage E ζ μ v (a : ZMod e) (H/d) z‖^2) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let C : ℝ := c/(d : ℝ)
  let f : ℝ → ℂ := residueBinAverage E ζ μ v (a : ZMod e) (H/d)
  have he z : residueBinAverage E ζ μ w ((d*a : ℕ) : ZMod (d*e)) H z = (C : ℂ)*f (z/d) := by
    simpa only [C,f,Complex.ofReal_div,Complex.ofReal_natCast] using
      residueBinAverage_dilate E ζ μ w v c hd e a hweight hbin hH z
  simp_rw [he]
  rw [normalized_dilate_energy f C hdR hX]
  have hC0 : 0 ≤ C := div_nonneg hc.1 hdR.le
  have hC1 : C ≤ 1 := (div_le_one hdR).mpr hc.2
  have hC2 : C^2 ≤ 1 := by nlinarith
  apply mul_le_of_le_one_left _ hC2
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg
    (by have hh := div_pos hX hdR; linarith : X/(d : ℝ) ≤ 2*(X/d)) (fun _ _ => sq_nonneg _)

theorem residueBinAverage_fixed_energy_le {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (t : ℕ → ℝ)
    (ht : ∀ p ∈ P, 0 ≤ t p ∧ t p ≤ 1)
    {d : ℕ} (hd : 0 < d) (e a : ℕ)
    (hbin : ∀ k, binLabel E ζ (d*k) = binLabel E ζ k)
    {H X : ℝ} (hH : 0 < H) (hX : 0 < X) :
    (1/X)*(∫ z in X..2*X,
      ‖residueBinAverage E ζ μ (finitePrimeWeight P t) ((d*a : ℕ) : ZMod (d*e)) H z‖^2) ≤
    (1/(X/d))*(∫ z in (X/d)..2*(X/d),
      ‖residueBinAverage E ζ μ (finitePrimeWeight P (fun p => if p ∣ d then 1 else t p))
        (a : ZMod e) (H/d) z‖^2) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let c : ℝ := finitePrimeWeight P t d/(d : ℝ)
  let f : ℝ → ℂ := residueBinAverage E ζ μ
    (finitePrimeWeight P (fun p => if p ∣ d then 1 else t p)) (a : ZMod e) (H/d)
  have he z : residueBinAverage E ζ μ (finitePrimeWeight P t)
      ((d*a : ℕ) : ZMod (d*e)) H z = (c : ℂ)*f (z/d) := by
    simpa only [c,f,Complex.ofReal_div,Complex.ofReal_natCast] using
      residueBinAverage_fixed_divisor E ζ μ hP t hd e a hbin hH z
  simp_rw [he]
  rw [normalized_dilate_energy f c hdR hX]
  have hb := finitePrimeWeight_bounds ht d
  have hc0 : 0 ≤ c := div_nonneg hb.1 hdR.le
  have hc1 : c ≤ 1 := (div_le_one hdR).mpr (hb.2.trans (by exact_mod_cast hd))
  have hc2 : c^2 ≤ 1 := by nlinarith
  apply mul_le_of_le_one_left _ hc2
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg (by have hh := div_pos hX hdR; linarith : X/(d : ℝ) ≤ 2*(X/d)) (fun _ _ => sq_nonneg _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PeriodicCountingBand.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
theorem periodic_counting_band_bound {q : ℕ} [NeZero q]
    (f : ZMod q → ℝ) {A d δ : ℝ} (hA : 0 ≤ A) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ A)
    (hd : 0 < d) (hδ : 0 < δ) (offset x : ℝ) (K : ℕ) :
    (∑ u ∈ range K, if x-δ < ((u : ℝ)+offset)/d ∧ ((u : ℝ)+offset)/d < x then f u else 0) ≤
      (d*δ+1)*((∑ r, f r)/(q : ℝ))+2*q*A := by
  let S := (range K).filter (fun u : ℕ =>
    x-δ < ((u : ℝ)+offset)/d ∧ ((u : ℝ)+offset)/d < x)
  have heq : (∑ u ∈ range K, if x-δ < ((u : ℝ)+offset)/d ∧ ((u : ℝ)+offset)/d < x then f u else 0) =
      ∑ u ∈ S, f u := by rw [sum_filter]
  rw [heq]
  have hconv : ∀ a ∈ S, ∀ b ∈ S, ∀ n, a ≤ n → n ≤ b → n ∈ S := by
    intro a ha b hb n han hnb
    obtain ⟨_,ha⟩ := mem_filter.mp ha
    obtain ⟨hbK,hb⟩ := mem_filter.mp hb
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (hnb.trans_lt (mem_range.mp hbK)),?_⟩
    have han' : (a : ℝ) ≤ n := by exact_mod_cast han
    have hnb' : (n : ℝ) ≤ b := by exact_mod_cast hnb
    exact ⟨ha.1.trans_le (div_le_div_of_nonneg_right (by linarith) hd.le),
      (div_le_div_of_nonneg_right (by linarith) hd.le).trans_lt hb.2⟩
  obtain ⟨lo,hi,hle,hS⟩ := finite_nat_convex_eq_interval S hconv
  have hcard : ((hi-lo : ℕ) : ℝ) ≤ d*δ+1 := by
    by_cases he : lo = hi
    · subst hi
      simp only [Nat.sub_self,Nat.cast_zero]
      positivity
    · have hlt : lo < hi := lt_of_le_of_ne hle he
      have hlo : lo ∈ S := by rw [hS]; exact mem_Ico.mpr ⟨le_rfl,hlt⟩
      have hhi : hi-1 ∈ S := by rw [hS]; exact mem_Ico.mpr ⟨by omega,by omega⟩
      have hl := (mem_filter.mp hlo).2.1
      have hu := (mem_filter.mp hhi).2.2
      have hl' := (lt_div_iff₀ hd).mp hl
      have hu' := (div_lt_iff₀ hd).mp hu
      have hh : (0 : ℕ) < hi := by omega
      rw [Nat.cast_sub hle,Nat.cast_sub hh, Nat.cast_one] at *
      nlinarith
  rw [hS]
  have hm : 0 ≤ (∑ r, f r)/(q : ℝ) := div_nonneg (sum_nonneg (fun r _ => (hf r).1)) (Nat.cast_nonneg _)
  have he := (le_abs_self _).trans (real_periodic_interval_error f hA
    (fun r => by rw [abs_of_nonneg (hf r).1]; exact (hf r).2) hle)
  have hc := mul_le_mul_of_nonneg_right hcard hm
  linarith

open Classical in
theorem periodic_counting_ramp_error {q : ℕ} [NeZero q]
    (f : ZMod q → ℝ) {A d δ : ℝ} (hA : 0 ≤ A) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ A)
    (hd : 0 < d) (hδ : 0 < δ) (offset x : ℝ) (K : ℕ) :
    (∑ u ∈ range K, f u*|(if ((u : ℝ)+offset)/d < x then (1 : ℝ) else 0)-
      countingRamp δ (((u : ℝ)+offset)/d) x|) ≤
      (d*δ+1)*((∑ r, f r)/(q : ℝ))+2*q*A := by
  apply le_trans _ (periodic_counting_band_bound f hA hf hd hδ offset x K)
  apply sum_le_sum
  intro u _
  obtain ⟨hpos,herr⟩ := countingRamp_sharp_error hδ (((u : ℝ)+offset)/d) x
  rw [abs_of_nonneg hpos]
  by_cases h : x-δ < ((u : ℝ)+offset)/d ∧ ((u : ℝ)+offset)/d < x
  · rw [ite_eq_left h]
    have hh : ((u : ℝ)+offset)/d < x ∧ x < ((u : ℝ)+offset)/d+δ := by
      constructor <;> linarith [h.1,h.2]
    rw [ite_eq_left hh] at herr
    exact (mul_le_mul_of_nonneg_left herr (hf u).1).trans_eq (mul_one _)
  · rw [ite_eq_right h]
    have hh : ¬ (((u : ℝ)+offset)/d < x ∧ x < ((u : ℝ)+offset)/d+δ) := by
      intro hh
      exact h ⟨by linarith [hh.2],hh.1⟩
    rw [ite_eq_right hh] at herr
    exact (mul_le_mul_of_nonneg_left herr (hf u).1).trans_eq (mul_zero _)

open Classical in
theorem periodic_counting_ramp_error_eventually {q : ℕ} [NeZero q]
    (f : ZMod q → ℝ) {A δ : ℝ} (hA : 0 ≤ A) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ A)
    (hδ : 0 < δ) {T : ℕ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (offset x : ℝ) (K : ℕ),
      (∑ u ∈ range K, f u*|(if ((u : ℝ)+offset)/((T : ℝ)*(N+1)) < x then (1 : ℝ) else 0)-
        countingRamp δ (((u : ℝ)+offset)/((T : ℝ)*(N+1))) x|)/(N : ℝ) <
          (T : ℝ)*δ*((∑ r, f r)/(q : ℝ))+ε := by
  let μ := (∑ r, f r)/(q : ℝ)
  let C := ((T : ℝ)*δ+1)*μ+2*q*A
  have hlim : Tendsto (fun N : ℕ => C/(N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  filter_upwards [hlim.eventually (Iio_mem_nhds hε),eventually_gt_atTop 0] with N hN hN0
  intro offset x K
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hh := periodic_counting_ramp_error f hA hf
    (show (0 : ℝ) < (T : ℝ)*(N+1) by positivity) hδ offset x K
  calc
    _ ≤ ((((T : ℝ)*(N+1))*δ+1)*μ+2*q*A)/(N : ℝ) :=
      div_le_div_of_nonneg_right hh hNr.le
    _ = (T : ℝ)*δ*μ+C/(N : ℝ) := by dsimp [C]; field_simp; ring
    _ < _ := by linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CanonicalAffineEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology

theorem canonical_affine_energy : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ H : ℝ in atTop, ∀ hQ : 1 ≤ Real.log (mellinLastPrime H),
    ∀ᶠ N : ℕ in atTop,
      let B := canonicalMellinBands (mellinFirstPrime H) (mellinLastPrime H) (1/12)
      let J := mellinBandCount (mellinLastPrime H) (Real.sqrt (Real.log (N:ℝ))) hQ
      ∀ (F : ℕ → ℂ), Multiplicative F → (∀ n, ‖F n‖ ≤ 1) →
      ∀ (S : Set ℝ) (T : ℝ), MeasurableSet S → 0 < T →
      S ⊆ Set.Ioc (-T) T →
      (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤
        4*(∫ t in S ∩ mrtNoSmallBand B.bins (B.polynomial F) B.threshold J,
          ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2)+
        canonicalAffineBase C H+canonicalAffineSlope C H*T/N := by
  obtain ⟨C,hC,hcount⟩ := selected_dyadic_missing
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_mellin_application_scales,eventually_ge_atTop (1:ℝ)] with H hscale hH
  intro hQ
  obtain ⟨hPbig,hPQ,hlogP,_hlogQ,hbudget,hR⟩ := hscale
  have hJ := ((mellinBandCount_tendsto (mellinLastPrime H) hQ).comp
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually
    (eventually_ge_atTop 1)
  filter_upwards [hcount,hJ,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 4),eventually_gt_atTop (0:ℕ)] with N hcount hJ hlogN hN
  dsimp only
  intro F hF hb S T hSm hT hS
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hP0 : 0 < mellinFirstPrime H := lt_of_lt_of_le (by positivity) hPbig
  have hP2 : 2 ≤ mellinFirstPrime H := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hh := canonical_full_energy (by exact hJ) hPbig hlogP hPQ
    (by norm_num : (0:ℝ)<1/12) (by norm_num) hbudget hR hN
    (selected_mellin_bands_fit _ _ hQ hn hlogN) F hF hb hT hSm hS
  have hd := hcount (mellinFirstPrime H) (mellinLastPrime H) (1/12) hP2 hPQ hQ
  have hbad := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 48*Real.exp 1*(T/N+2) by positivity)
  have hbad' : 48*Real.exp 1*(T/N+2)*
      (((Ioc N (2*N)).filter fun n =>
        ¬mrtTypical (range (mellinBandCount (mellinLastPrime H) (Real.sqrt (Real.log (N:ℝ))) hQ))
          (canonicalMellinBands (mellinFirstPrime H) (mellinLastPrime H) (1/12)).primes n).card:ℝ)/N ≤
      48*Real.exp 1*(T/N+2)*(C*Real.log (mellinFirstPrime H)/Real.log (mellinLastPrime H)) := by
    convert hbad using 1; ring
  dsimp only [canonicalAffineBase,canonicalAffineSlope,mellinResolution]
  linear_combination hh + hbad'

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ShortAffineBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

theorem canonical_affine_application_budget (C d k e : ℝ) :
    Tendsto (fun H => d/H+k*canonicalAffineBase C H+
      (k*canonicalAffineSlope C H+e)/H) atTop (𝓝 0) := by
  have hh := ((canonical_affine_budget C).const_mul k).add
    (tendsto_inv_atTop_zero.const_mul (d+e))
  simp only [mul_zero,add_zero] at hh
  convert hh using 1
  funext H
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingParameterVariation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem countingPrimeKernel_parameter_variation
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d, 0 < m d)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2))
    (D : (Fin 4 →₀ ℕ) → ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop, ∀ (j : ℕ) (T σ σ' : ℝ),
      1 ≤ T → Real.log T ≤ (B : ℝ)/10 → η*T ≤ j → |σ| ≤ 3 → |σ'| ≤ 3 →
      ∀ x y, |countingPrimeKernel P m B j c D T σ x y-
        countingPrimeKernel P m B j c D T σ' x y| ≤ K*|σ-σ'| := by
  choose C hC hbound using fun d =>
    countingTermCoefficient_regular hM hMP P d (hm d) (c d) (hc d) (D d) hη
  let K := ∑ d ∈ P.support, (m d : ℝ)^2*C d/(channelMesh (m d))^2
  refine ⟨K,by dsimp [K]; exact sum_nonneg (fun d _ => div_nonneg (mul_nonneg (sq_nonneg _) (hC d)) (sq_nonneg _)),?_⟩
  filter_upwards [(eventually_all_finset P.support).mpr (fun d _ => hbound d)] with B hB
  intro j T σ σ' hT hlog hj hσ hσ' x y
  simp only [countingPrimeKernel_coefficients,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ P.support, (m d : ℝ)^2*C d/(channelMesh (m d))^2*|σ-σ'| := by
      apply sum_le_sum
      intro d hd
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ a : Fin (m d), ∑ b : Fin (m d), C d*|σ-σ'|/(channelMesh (m d))^2 := by
          apply sum_le_sum
          intro a _
          apply (abs_sum_le_sum_abs _ _).trans
          apply sum_le_sum
          intro b _
          have hmesh := channelMesh_pos (hm d)
          have hCd := hC d
          have hh := hB d hd j j T σ σ' hT hlog hj hj hσ hσ' a b
          simp only [sub_self,abs_zero,zero_div,zero_add] at hh
          rw [← sub_mul,← sub_mul,abs_mul,abs_mul]
          have hx := primeCoarseFeature_bounds (hm d) a x
          have hy := primeCoarseFeature_bounds (hm d) b y
          rw [abs_of_nonneg hx.1,abs_of_nonneg hy.1]
          have hprod := mul_le_mul
            (mul_le_mul hh hx.2 hx.1 (mul_nonneg (hC d) (abs_nonneg _)))
            hy.2 hy.1 (by positivity : 0 ≤ C d*|σ-σ'| *(1/channelMesh (m d)))
          exact hprod.trans_eq (by ring)
        _ = _ := by simp; ring
    _ = K*|σ-σ'| := by rw [sum_mul]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingKernelBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem countingPrimeKernel_bounded
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d, 0 < m d)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2))
    (D : (Fin 4 →₀ ℕ) → ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop, ∀ (j : ℕ) (T σ : ℝ),
      1 ≤ T → Real.log T ≤ (B : ℝ)/10 → |σ| ≤ 3 →
      ∀ x y, |countingPrimeKernel P m B j c D T σ x y| ≤ K := by
  obtain ⟨K,hK,hbound⟩ := weightedPolynomialPrimeKernel_bounded hM hMP P m hm c hc D
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 30] with B hb hB
  intro j T σ hT hlog hσ x y
  let S := dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T)
  have hS : ∀ k ∈ S, (9/10 : ℝ)*B ≤ Real.log (Real.exp ((k : ℝ)*Real.log 2)/T) := by
    intro k hk
    exact (((dyadic_scale_window hB hT hlog).2.1 k hk).2).1
  let r := fun k : ℤ => amplificationBump (Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B)
  have hr : ∀ k ∈ S, |r k| ≤ 1 := by
    intro k _
    rw [abs_of_nonneg (amplificationBump_bounds _).1]
    exact (amplificationBump_bounds _).2
  exact hb j T S hS (fun _ => σ) (fun _ _ => hσ) r hr x y

end JointDickman

end OAI

end
