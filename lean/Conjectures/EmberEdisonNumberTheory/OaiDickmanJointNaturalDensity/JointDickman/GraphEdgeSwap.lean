import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SignedLagMass
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AveragedRootFluctuation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LowAlternativePairs
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphTripleSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CutNormParameter
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorCutoff
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.EgyptianFractions.CorrelationPhase
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesTruncation

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedPeriodLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap

theorem weighted_geometric_period_split (B j Q : ℕ) {a b T t l u : ℝ} (hT : 0 < T)
    (S : Finset ℤ) (r : ℤ → ℝ) (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ w : ℝ → ℝ)
    (hl : 0 < l) (hlu : l ≤ u) (hsupp : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    weightedGeometricPeriodSum B j a b T t S r g h w₁ w₂ w-
      weightedGeometricSmallArcSum B j Q a b T t S r g h w₁ w₂ w =
      (B : ℂ)*∑ k ∈ S,
        (r k : ℂ)*((∫ θ in minorArcRegion B j (Real.exp ((k : ℝ)*t)/T),
          geometricBoxIntegrand B j a b T t g h w₁ w₂ w k θ)+
        (∫ θ in largeMajorArcRegion B j (Real.exp ((k : ℝ)*t)/T) Q,
          geometricBoxIntegrand B j a b T t g h w₁ w₂ w k θ)) := by
  unfold weightedGeometricPeriodSum weightedGeometricSmallArcSum
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  have hc : Continuous (geometricBoxIntegrand B j a b T t g h w₁ w₂ w k) :=
    ((endpointFourierSum_continuous _ _ _ _ _ _).mul
      ((endpointFourierSum_continuous _ _ _ _ _ _).comp continuous_neg)).mul
      ((smoothCoefficientAdditiveSum_continuous B hl.le hlu (div_pos (Real.exp_pos _) hT) hsupp).comp
        (continuous_const.mul continuous_id))
  rw [majorMinor_integral B j _ hc,majorArc_truncated_integral B j Q _ hc]
  ring

theorem weighted_geometric_period_model_vanishing
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {a b l u t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u)
    (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) (w' : ℝ → ℝ) {M M₀ D₀ R : ℝ}
    (hR : 0 ≤ R)
    (hM0 : 0 ≤ M) (hM₀ : 0 ≤ M₀) (hD₀ : 0 ≤ D₀)
    (hw₁ : ∀ x, |w₁ x| ≤ M) (hw₂ : ∀ x, |w₂ x| ≤ M)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : Continuous w')
    (hwb : ∀ x, |w x| ≤ M₀) (hwd : ∀ x, |w' x| ≤ D₀)
    (hsupp : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
      ∀ T : ℝ, 0 < T → η*T ≤ B → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ R) →
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let d := fun k : ℤ => coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
      T*‖weightedGeometricPeriodSum B j a b T t S r g h w₁ w₂ w-
        geometricFullArcSum B j Q a b T t S (fun k => r k*d k) g h w₁ w₂ w‖ ≤ ε B := by
  obtain ⟨c,hc,hcpos,H,ε₁,hε₁,hcoef⟩ := weighted_geometric_coefficient_law_vanishing hSD hSW hM hMP
    ha hab hl hlu ht hη w₁ w₂ w w' hR hM0 hM₀ hD₀ hw₁ hw₂ hw hw' hwb hwd hsupp
  obtain ⟨ε₂,hε₂,hdiscard⟩ := weighted_geometric_discarded_arcs_vanishing hSD hSW hM hMP
    ha hab hl hlu ht w₁ w₂ w w' hR hM0 hM₀ hD₀ hw₁ hw₂ hw hw' hwb hwd hsupp
  refine ⟨c,hc,hcpos,H,fun B => ε₂ B+ε₁ B,by simpa using hε₂.add hε₁,?_⟩
  filter_upwards [hcoef,hdiscard] with B hcoefB hdiscardB
  intro T hT hscale S hbox hlog r hr j _ Q hQ g h hg hh
  dsimp only
  have hfirst := hdiscardB T hT S hbox hlog r hr Q hQ j g h hg hh
  rw [← weighted_geometric_period_split B j Q hT S r g h w₁ w₂ w hl hlu hsupp] at hfirst
  have hsecond := hcoefB T hT hscale S hbox hlog r hr j Q g h hg hh
  exact ((mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) hT.le).trans_eq
    (mul_add _ _ _)).trans (add_le_add hfirst hsecond)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedPeriodCoarse.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap

theorem weighted_geometric_period_coarse_comparison
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {a b l u t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u)
    (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ w₁' w₂' : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) (w' : ℝ → ℝ)
    {M D₁ D₂ M₀ D₀ R : ℝ} (hR : 0 ≤ R) (hMb : 0 ≤ M) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hM₀ : 0 ≤ M₀) (hD₀ : 0 ≤ D₀)
    (hw₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (hw₂ : ∀ x, HasDerivAt w₂ (w₂' x) x)
    (hwb₁ : ∀ x, |w₁ x| ≤ M) (hwb₂ : ∀ x, |w₂ x| ≤ M)
    (hwd₁ : ∀ x, |w₁' x| ≤ D₁) (hwd₂ : ∀ x, |w₂' x| ≤ D₂)
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : Continuous w')
    (hwb : ∀ x, |w x| ≤ M₀) (hwd : ∀ x, |w' x| ≤ D₀)
    (hsupp : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ R) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let d := fun k : ℤ => coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
      let K := geometricWindowKernel m B t (Real.log a) (Real.log b) S
        (endpointSpatialWeight m B t (T/j) (fun k => r k*d k) w₁ w₂ w)
      T*‖weightedGeometricPeriodSum B j a b T t S r g h w₁ w₂ w-
        ((singularSeries j : ℂ)/j)*
          (cellMassBilinear m B (coarseLogMass m B g) (coarseLogMass m B h) K : ℂ)‖ ≤
        ε B+C*(T/j)*((j : ℝ)/j.totient)*singularSeriesTail (Q+1)+δ*(T/j)*singularSeries j := by
  obtain ⟨c,hc,hcpos,H,ε₁,hε₁,hperiod⟩ := weighted_geometric_period_model_vanishing
    hSD hSW hM hMP ha hab hl hlu ht hη w₁ w₂ w w' hR hMb hM₀ hD₀
    hwb₁ hwb₂ hw hw' hwb hwd hsupp
  obtain ⟨D,L,hD,_,hden⟩ := coefficientDensity_bounded_lipschitz hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) H
  obtain ⟨C,hC,ε₂,hε₂,hcoarse⟩ := bounded_box_coarse_comparison hSD hSW hM hMP
    (mul_nonneg hR hD) ha hab ht hη w₁ w₂ w₁' w₂' w hMb hMb hD₁ hD₂ hM₀
    hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂ hwb hs₁ hs₂
  refine ⟨c,hc,hcpos,H,C,hC,fun B => ε₁ B+ε₂ B,by simpa using hε₁.add hε₂,?_⟩
  intro δ hδ
  obtain ⟨m,hm,hcoarseB⟩ := hcoarse δ hδ
  refine ⟨m,hm,?_⟩
  filter_upwards [hperiod,hcoarseB,hden,eventually_ge_atTop 1] with B hp hcB hd hB
  intro j _ Q hQ hscale hcut T hT hlag S hbox hlog r hr g h hg hh
  dsimp only
  have hjB : j ≤ B := (Nat.le_mul_of_pos_right j hQ).trans hscale
  have hscale' : η*T ≤ (B : ℝ) := hlag.trans (by exact_mod_cast hjB)
  have hp' := hp T hT hscale' S hbox hlog r hr j Q hcut g h hg hh
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hrd : ∀ k ∈ S, |r k*coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)| ≤ R*D := by
    intro k hk
    rw [abs_mul]
    apply mul_le_mul (hr k hk) _ (abs_nonneg _) hR
    apply hd.1
    apply (le_div_iff₀ hBpos).mpr
    nlinarith [(hlog k hk).1]
  have hc' := hcB j Q hQ hscale T hT hlag S hbox
    (fun k => r k*coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)) hrd g h hg hh
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (weightedGeometricPeriodSum B j a b T t S r g h w₁ w₂ w)
    (geometricFullArcSum B j Q a b T t S
      (fun k => r k*coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B))
      g h w₁ w₂ w)
    (((singularSeries j : ℂ)/j)*
      (cellMassBilinear m B (coarseLogMass m B g) (coarseLogMass m B h)
        (geometricWindowKernel m B t (Real.log a) (Real.log b) S
          (endpointSpatialWeight m B t (T/j)
            (fun k => r k*coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B))
            w₁ w₂ w)) : ℂ))
  have he := (mul_le_mul_of_nonneg_left htri hT.le).trans_eq (mul_add _ _ _)
  exact (he.trans (add_le_add hp' hc')).trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedPeriodVanishing.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap

theorem weighted_geometric_period_coarse_vanishing
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {a b l u t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u)
    (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ w₁' w₂' : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) (w' : ℝ → ℝ)
    {M D₁ D₂ M₀ D₀ R : ℝ} (hR : 0 ≤ R) (hMb : 0 ≤ M) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hM₀ : 0 ≤ M₀) (hD₀ : 0 ≤ D₀)
    (hw₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (hw₂ : ∀ x, HasDerivAt w₂ (w₂' x) x)
    (hwb₁ : ∀ x, |w₁ x| ≤ M) (hwb₂ : ∀ x, |w₂ x| ≤ M)
    (hwd₁ : ∀ x, |w₁' x| ≤ D₁) (hwd₂ : ∀ x, |w₂' x| ≤ D₂)
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : Continuous w')
    (hwb : ∀ x, |w x| ≤ M₀) (hwd : ∀ x, |w' x| ≤ D₀)
    (hsupp : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ R) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let d := fun k : ℤ => coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
      let K := geometricWindowKernel m B t (Real.log a) (Real.log b) S
        (endpointSpatialWeight m B t (T/j) (fun k => r k*d k) w₁ w₂ w)
      T*‖weightedGeometricPeriodSum B j a b T t S r g h w₁ w₂ w-
        ((singularSeries j : ℂ)/j)*
          (cellMassBilinear m B (coarseLogMass m B g) (coarseLogMass m B h) K : ℂ)‖ ≤
        ε B+δ*(T/j)*singularSeries j := by
  obtain ⟨c,hc,hcpos,H,C,hC,ε₁,hε₁,hcompare⟩ := weighted_geometric_period_coarse_comparison
    hSD hSW hM hMP ha hab hl hlu ht hη w₁ w₂ w₁' w₂' w w'
    hR hMb hD₁ hD₂ hM₀ hD₀ hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂ hs₁ hs₂ hw hw' hwb hwd hsupp
  obtain ⟨ε₂,hε₂,htail⟩ := singularSeriesTail_uniform_vanishing hMP
  refine ⟨c,hc,hcpos,H,fun B => ε₁ B+(C/η)*ε₂ B,?_,?_⟩
  · simpa using hε₁.add (hε₂.const_mul (C/η))
  intro δ hδ
  obtain ⟨m,hm,hcompareB⟩ := hcompare δ hδ
  refine ⟨m,hm,?_⟩
  filter_upwards [hcompareB,htail] with B hcB htB
  intro j _ Q hQ hscale hcut T hT hlag S hbox hlog r hr g h hg hh
  dsimp only
  have hj : 0 < j := Nat.pos_of_ne_zero (NeZero.ne j)
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hjB : j ≤ B := (Nat.le_mul_of_pos_right j hQ).trans hscale
  have hratio : T/(j : ℝ) ≤ 1/η := by
    apply (div_le_div_iff₀ hjr hη).mpr
    simpa only [one_mul,mul_one,mul_comm] using hlag
  have ht' := htB j Q hj hjB hcut
  have hpos : 0 ≤ ((j : ℝ)/j.totient)*singularSeriesTail (Q+1) :=
    mul_nonneg (by positivity) (singularSeriesTail_nonneg _)
  have herror : C*(T/j)*((j : ℝ)/j.totient)*singularSeriesTail (Q+1) ≤ (C/η)*ε₂ B := by
    calc
      _ = C*(T/j)*(((j : ℝ)/j.totient)*singularSeriesTail (Q+1)) := by ring
      _ ≤ C*(1/η)*(((j : ℝ)/j.totient)*singularSeriesTail (Q+1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hC) hpos
      _ ≤ C*(1/η)*ε₂ B := mul_le_mul_of_nonneg_left ht' (by positivity)
      _ = _ := by ring
  have hfinal := hcB j Q hQ hscale hcut T hT hlag S hbox hlog r hr g h hg hh
  dsimp only at hfinal
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedArithmeticFeatures.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap

theorem weighted_geometric_arithmetic_feature_comparison
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {a b l u t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u)
    (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ w₁' w₂' : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) (w' : ℝ → ℝ)
    {M D₁ D₂ M₀ D₀ R : ℝ} (hR : 0 ≤ R) (hMb : 0 ≤ M) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hM₀ : 0 ≤ M₀) (hD₀ : 0 ≤ D₀)
    (hw₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (hw₂ : ∀ x, HasDerivAt w₂ (w₂' x) x)
    (hwb₁ : ∀ x, |w₁ x| ≤ M) (hwb₂ : ∀ x, |w₂ x| ≤ M)
    (hwd₁ : ∀ x, |w₁' x| ≤ D₁) (hwd₂ : ∀ x, |w₂' x| ≤ D₂)
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : Continuous w')
    (hwb : ∀ x, |w x| ≤ M₀) (hwd : ∀ x, |w' x| ≤ D₀)
    (hsupp : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ R) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let d := fun k : ℤ => coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
      let K := geometricWindowKernel m B t (Real.log a) (Real.log b) S
        (endpointSpatialWeight m B t (T/j) (fun k => r k*d k) w₁ w₂ w)
      T*|weightedGeometricArithmeticSum B j a b l u T t S r g h w₁ w₂ w-
        (singularSeries j/(j : ℝ))*
          (∑ x, ∑ y, fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
            g x*h y*primeCoarseKernel m B K x y)| ≤
        ε B+δ*(T/j)*singularSeries j := by
  obtain ⟨c,hc,hcpos,H,ε,hε,hcompare⟩ := weighted_geometric_period_coarse_vanishing
    hSD hSW hM hMP ha hab hl hlu ht hη w₁ w₂ w₁' w₂' w w'
    hR hMb hD₁ hD₂ hM₀ hD₀ hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂ hs₁ hs₂ hw hw' hwb hwd hsupp
  refine ⟨c,hc,hcpos,H,ε,hε,?_⟩
  intro δ hδ
  obtain ⟨m,hm,hcompareB⟩ := hcompare δ hδ
  refine ⟨m,hm,?_⟩
  filter_upwards [hcompareB,eventually_gt_atTop 0] with B hcB hB
  intro j _ Q hQ hscale hcut T hT hlag S hbox hlog r hr g h hg hh
  dsimp only
  have he := hcB j Q hQ hscale hcut T hT hlag S hbox hlog r hr g h hg hh
  dsimp only at he
  rw [weightedGeometricPeriodSum_eq_arithmeticSum B j hT hl hlu S r g h w₁ w₂ w hsupp,
    coarseLogMassBilinear_eq_kernel_test hm hB] at he
  simpa only [← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using he

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SchwartzArithmeticFeatures.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap

theorem schwartz_arithmetic_feature_comparison
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {a b l u t η R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u)
    (ht : 0 < t) (hη : 0 < η) (hR : 0 ≤ R)
    (w₁ w₂ w : 𝓢(ℝ,ℝ))
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0)
    (hs₃ : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ R) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let d := fun k : ℤ => r k*coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
      let K := geometricWindowKernel m B t (Real.log a) (Real.log b) S
        (endpointSpatialWeight m B t (T/j) d w₁ w₂ w)
      T*|weightedGeometricArithmeticSum B j a b l u T t S r g h w₁ w₂ w-
        (singularSeries j/(j : ℝ))*
          (∑ x, ∑ y, fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
            g x*h y*primeCoarseKernel m B K x y)| ≤
        ε B+δ*(T/j)*singularSeries j := by
  obtain ⟨M₁,D₁,hM₁,hD₁,hv₁,hd₁,_⟩ := schwartz_value_derivative_bounds w₁
  obtain ⟨M₂,D₂,hM₂,hD₂,hv₂,hd₂,_⟩ := schwartz_value_derivative_bounds w₂
  obtain ⟨M₀,D₀,hM₀,hD₀,hv₀,hd₀,hc₀⟩ := schwartz_value_derivative_bounds w
  exact weighted_geometric_arithmetic_feature_comparison hSD hSW hM hMP
    ha hab hl hlu ht hη w₁ w₂ (deriv w₁) (deriv w₂) w (deriv w) hR
    (add_nonneg hM₁ hM₂) hD₁ hD₂ hM₀ hD₀ w₁.hasDerivAt w₂.hasDerivAt
    (fun x => (hv₁ x).trans (le_add_of_nonneg_right hM₂))
    (fun x => (hv₂ x).trans (le_add_of_nonneg_left hM₁)) hd₁ hd₂ hs₁ hs₂
    w.hasDerivAt hc₀ hv₀ hd₀ hs₃

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CorrelationPhase.lean
Apache License 2.0.
-/

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/EndpointParameterVariation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem histogramLocation_le {m B : ℕ} (hB : 0 < B)
    {t L U : ℝ} {k : ℤ} {i : Fin (channelFineCount m B)}
    (hi : i ∈ geometricHistogramWindow m B t L U k) :
    Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/Real.exp ((k : ℝ)*t) ≤ Real.exp U := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hh := (le_div_iff₀ hBr).mp (mem_filter.mp hi).2.1
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem endpointSpatialWeight_parameter_difference {m B : ℕ} (hB : 0 < B)
    {t L U D M₁ M₂ β γ : ℝ} (hD : 0 ≤ D) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (d : ℤ → ℝ) (w₁ w₂ w : ℝ → ℝ) {K : NNReal} (hw : LipschitzWith K w)
    (k : ℤ) (hd : |d k| ≤ D) (hw₁ : ∀ z, |w₁ z| ≤ M₁) (hw₂ : ∀ z, |w₂ z| ≤ M₂)
    (i j : Fin (channelFineCount m B))
    (hi : i ∈ geometricHistogramWindow m B t L U k)
    (hj : j ∈ geometricHistogramWindow m B t L U k) :
    |endpointSpatialWeight m B t β d w₁ w₂ w k i j-
      endpointSpatialWeight m B t γ d w₁ w₂ w k i j| ≤
      D*M₁*M₂*(K : ℝ)*Real.exp U*|β-γ| := by
  let x := Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/Real.exp ((k : ℝ)*t)
  let y := Real.exp ((B : ℝ)*channelLower (channelFineCount m B) j)/Real.exp ((k : ℝ)*t)
  have hx0 : 0 < x := div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hy0 : 0 < y := div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hx : x ≤ Real.exp U := histogramLocation_le hB hi
  have hy : y ≤ Real.exp U := histogramLocation_le hB hj
  have hxy : |x-y| ≤ Real.exp U := abs_le.mpr ⟨by linarith,by linarith⟩
  have hl := hw.dist_le_mul (β*x-β*y) (γ*x-γ*y)
  rw [Real.dist_eq,Real.dist_eq,show β*x-β*y-(γ*x-γ*y) = (β-γ)*(x-y) by ring,abs_mul] at hl
  have hl' : |w (β*x-β*y)-w (γ*x-γ*y)| ≤ (K : ℝ)*|β-γ| *Real.exp U :=
    by
      have hh := hl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)) K.coe_nonneg)
      simpa only [mul_assoc] using hh
  have hc : |d k*w₁ x*w₂ y| ≤ D*M₁*M₂ := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hd (hw₁ x) (abs_nonneg _) hD) (hw₂ y) (abs_nonneg _) (mul_nonneg hD hM₁)
  change |d k*w₁ x*w₂ y*w (β*x-β*y)-d k*w₁ x*w₂ y*w (γ*x-γ*y)| ≤ _
  rw [← mul_sub,abs_mul]
  have hh := mul_le_mul hc hl' (abs_nonneg _) (by positivity : 0 ≤ D*M₁*M₂)
  convert hh using 1
  ring

theorem geometric_coarseCoefficient_parameter_difference {m B : ℕ}
    (hm : 0 < m) (hB : 1 ≤ B)
    {t L U D M₁ M₂ β γ : ℝ} (ht : 0 < t) (hLU : L ≤ U)
    (hD : 0 ≤ D) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (S : Finset ℤ) (d : ℤ → ℝ) (w₁ w₂ w : ℝ → ℝ)
    {K : NNReal} (hw : LipschitzWith K w)
    (hd : ∀ k ∈ S, |d k| ≤ D) (hw₁ : ∀ z, |w₁ z| ≤ M₁) (hw₂ : ∀ z, |w₂ z| ≤ M₂)
    (a b : Fin m) :
    |primeCoarseCoefficient m B
        (geometricWindowKernel m B t L U S (endpointSpatialWeight m B t β d w₁ w₂ w)) a b-
      primeCoarseCoefficient m B
        (geometricWindowKernel m B t L U S (endpointSpatialWeight m B t γ d w₁ w₂ w)) a b| ≤
      (channelMesh m*(2*(((1+U-L)/t+1)*(D*M₁*M₂*(K : ℝ)*Real.exp U))*(U-L+2)))*|β-γ| := by
  have hh := geometric_coarseCoefficient_difference hm hB ht hLU
    (show 0 ≤ D*M₁*M₂*(K : ℝ)*Real.exp U*|β-γ| by positivity) S
    (endpointSpatialWeight m B t β d w₁ w₂ w)
    (endpointSpatialWeight m B t γ d w₁ w₂ w)
    (fun k hk i j hi hj => endpointSpatialWeight_parameter_difference (by omega)
      hD hM₁ hM₂ d w₁ w₂ w hw k (hd k hk) hw₁ hw₂ i j hi hj) a b
  convert hh using 1
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplitudeParameterVariation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem endpointSpatialWeight_amplitude_difference (m B : ℕ) (t β : ℝ)
    (d e : ℤ → ℝ) (w₁ w₂ w : ℝ → ℝ) {D M₁ M₂ M₀ : ℝ}
    (hD : 0 ≤ D) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (k : ℤ) (hd : |d k-e k| ≤ D) (hw₁ : ∀ z, |w₁ z| ≤ M₁)
    (hw₂ : ∀ z, |w₂ z| ≤ M₂) (hw : ∀ z, |w z| ≤ M₀)
    (i j : Fin (channelFineCount m B)) :
    |endpointSpatialWeight m B t β d w₁ w₂ w k i j-
      endpointSpatialWeight m B t β e w₁ w₂ w k i j| ≤ D*M₁*M₂*M₀ := by
  let x := Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/Real.exp ((k : ℝ)*t)
  let y := Real.exp ((B : ℝ)*channelLower (channelFineCount m B) j)/Real.exp ((k : ℝ)*t)
  change |d k*w₁ x*w₂ y*w (β*x-β*y)-e k*w₁ x*w₂ y*w (β*x-β*y)| ≤ _
  rw [show d k*w₁ x*w₂ y*w (β*x-β*y)-e k*w₁ x*w₂ y*w (β*x-β*y) =
    (d k-e k)*w₁ x*w₂ y*w (β*x-β*y) by ring]
  simp only [abs_mul]
  exact mul_le_mul (mul_le_mul (mul_le_mul hd (hw₁ x) (abs_nonneg _) hD)
    (hw₂ y) (abs_nonneg _) (mul_nonneg hD hM₁)) (hw _) (abs_nonneg _)
    (mul_nonneg (mul_nonneg hD hM₁) hM₂)

theorem geometric_coarseCoefficient_amplitude_difference {m B : ℕ}
    (hm : 0 < m) (hB : 1 ≤ B) {t L U β D M₁ M₂ M₀ : ℝ}
    (ht : 0 < t) (hLU : L ≤ U) (hD : 0 ≤ D) (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hM₀ : 0 ≤ M₀)
    (S : Finset ℤ) (d e : ℤ → ℝ) (w₁ w₂ w : ℝ → ℝ)
    (hd : ∀ k ∈ S, |d k-e k| ≤ D) (hw₁ : ∀ z, |w₁ z| ≤ M₁)
    (hw₂ : ∀ z, |w₂ z| ≤ M₂) (hw : ∀ z, |w z| ≤ M₀) (a b : Fin m) :
    |primeCoarseCoefficient m B
        (geometricWindowKernel m B t L U S (endpointSpatialWeight m B t β d w₁ w₂ w)) a b-
      primeCoarseCoefficient m B
        (geometricWindowKernel m B t L U S (endpointSpatialWeight m B t β e w₁ w₂ w)) a b| ≤
      channelMesh m*(2*(((1+U-L)/t+1)*(D*M₁*M₂*M₀))*(U-L+2)) := by
  exact geometric_coarseCoefficient_difference hm hB ht hLU (by positivity) S _ _
    (fun k hk i j _ _ => endpointSpatialWeight_amplitude_difference m B t β d e w₁ w₂ w
      hD hM₁ hM₂ k (hd k hk) hw₁ hw₂ hw i j) a b

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GraphEdgeSwap.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem divisorEdge_swap {a b c N n : ℕ} {j : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : (a : ℤ)-b = j*c) (hcop : a.Coprime j.natAbs)
    (hn : n ∈ divisorEdgeNew a b c N j) :
    ((n : ℤ)+j).toNat ∈ divisorEdgeNew b a c N (-j) ∧
      divisorEdgeInverse b a c ((n : ℤ)+j).toNat = divisorEdgeInverse a b c n := by
  obtain ⟨hm,hback⟩ := divisorEdge_inverse_mem ha hc he hcop hn
  have he' : (b : ℤ)-a = (-j)*c := by linarith
  have hm' : divisorEdgeInverse a b c n ∈ divisorEdgeOld b a c N := by
    simpa only [divisorEdgeOld,mem_filter,mem_range,and_assoc,and_left_comm,and_comm] using hm
  have hends := natural_divisor_edge_endpoints hc (mem_filter.mp hm).2.2.2.1
    (mem_filter.mp hm).2.2.2.2 he
  rw [hback] at hends
  have hends' : ((n : ℤ)+j).toNat = a*((b*divisorEdgeInverse a b c n+1)/c) := by
    rw [hends,Int.toNat_natCast]
  rw [hends']
  exact divisorEdge_forward_mem hb ha hc he' hm'

theorem graphTripleSwap_edge {B T N n : ℕ} {g : GraphCoefficientTriple}
    (hg : g ∈ arithmeticGraphTriples B T) (hn : n ∈ graphTripleEdges N g) :
    ((n : ℤ)+graphTripleLag g).toNat ∈ graphTripleEdges N (graphTripleSwap g) ∧
      divisorEdgeInverse (∏ p ∈ g.2.2, p) (∏ p ∈ g.2.1, p) (∏ p ∈ g.1, p)
        ((n : ℤ)+graphTripleLag g).toNat =
      divisorEdgeInverse (∏ p ∈ g.2.1, p) (∏ p ∈ g.2.2, p) (∏ p ∈ g.1, p) n := by
  have hs := graphTriple_subsets hg
  have ha : 0 < ∏ p ∈ g.2.1, p := prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hs.2.1 hp)).pos)
  have hb : 0 < ∏ p ∈ g.2.2, p := prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hs.2.2 hp)).pos)
  have hc : 0 < ∏ p ∈ g.1, p := prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hs.1 hp)).pos)
  have hadm := (mem_filter.mp hg).2
  have h := divisorEdge_swap ha hb hc hadm.2.2.2.1 hadm.2.2.2.2 hn
  change ((n : ℤ)+graphTripleLag g).toNat ∈ divisorEdgeNew
    (∏ p ∈ g.2.2, p) (∏ p ∈ g.2.1, p) (∏ p ∈ g.1, p) N (graphTripleLag (graphTripleSwap g)) ∧ _
  rw [graphTripleSwap_lag hg]
  exact h

theorem graphTripleSwap_weight {B L T N n : ℕ} {τ C : ℝ} {g : GraphCoefficientTriple}
    (hg : g ∈ arithmeticGraphTriples B T) (hn : n ∈ graphTripleEdges N g) :
    graphTripleWeight B L τ C T (graphTripleSwap g) ((n : ℤ)+graphTripleLag g).toNat =
      graphTripleWeight B L τ C T g n := by
  have hs := graphTriple_subsets hg
  have ha : 0 < ∏ p ∈ g.2.1, p := prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hs.2.1 hp)).pos)
  have hb : 0 < ∏ p ∈ g.2.2, p := prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hs.2.2 hp)).pos)
  have hc : 0 < ∏ p ∈ g.1, p := prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hs.1 hp)).pos)
  have hadm := (mem_filter.mp hg).2
  have hswap := graphTripleSwap_edge hg hn
  have he' : ((∏ p ∈ g.2.2, p : ℕ) : ℤ)-(∏ p ∈ g.2.1, p) =
      (-graphTripleLag g)*(∏ p ∈ g.1, p) := by
    have he := hadm.2.2.2.1
    change ((∏ p ∈ g.2.1, p : ℕ) : ℤ)-(∏ p ∈ g.2.2, p) =
      graphTripleLag g*(∏ p ∈ g.1, p) at he
    linarith
  have hcop := divisor_lag_coprime_swap hadm.2.2.2.1 hadm.2.2.2.2
  have hw := firstFormPairWeight_graph (B := B) (L := L) τ C (amplificationOuterWeight B) (amplificationInnerWeight T)
    ha hb hc hadm.2.2.2.1 hadm.2.2.2.2 hn
  have hw' := firstFormPairWeight_graph (B := B) (L := L) τ C (amplificationOuterWeight B) (amplificationInnerWeight T)
    hb ha hc he' (by simpa only [Int.natAbs_neg,graphTripleLag] using hcop)
    (show ((n : ℤ)+graphTripleLag g).toNat ∈ divisorEdgeNew _ _ _ _ (-graphTripleLag g) from by
      have hh := hswap.1
      change _ ∈ divisorEdgeNew _ _ _ _ (graphTripleLag (graphTripleSwap g)) at hh
      rwa [graphTripleSwap_lag hg] at hh)
  unfold graphTripleWeight
  rw [graphTripleSwap_lag hg]
  change arithmeticGraphPairWeight B L τ C _ _ _ _ _ (-graphTripleLag g) _ = _
  dsimp only [graphTripleSwap]
  dsimp only [graphTripleLag] at *
  rw [← hw',← hw,hswap.2]
  unfold firstFormPairWeight
  ring

end JointDickman

end OAI

end
