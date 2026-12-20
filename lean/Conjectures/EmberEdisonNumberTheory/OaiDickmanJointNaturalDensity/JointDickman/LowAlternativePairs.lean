import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseFeatureBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FrozenHistogramError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SampledLogKernelBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ReverseCoefficientMass
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AveragedRootFluctuation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidatePairSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.IndependentRegularityLoss
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphCoefficientReindex
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RegularPrefixChoices
import Mathlib.Data.Finset.Sigma
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsequencePositiveGraph

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GeometricFullModelBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap

theorem geometric_full_model_error_vanishing
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2)) (H : ℕ)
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
      (∀ k ∈ S, (9/10 : ℝ)*B ≤ Real.log (Real.exp ((k : ℝ)*t)/T)) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*‖geometricFullModelDifference m B j Q a b T t S
        (fun k => (coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B) : ℂ))
        g h w₁ w₂ w‖ ≤ ε B := by
  obtain ⟨ε,hε,he⟩ := frozen_histogram_error_vanishing hSD hSW hM hMP c hc H
    ha hab ht hη w₁ w₂ w₁' w₂' w hM₁ hM₂ hD₁ hD₂ hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂
  refine ⟨ε,hε,?_⟩
  intro m hm
  filter_upwards [he m hm,endpoint_support_log_bounds ha hab,eventually_ge_atTop 1]
    with B heB hsupport hB
  intro j _ Q hQ hscale T hT hlag S hbox hcoeff g h hg hh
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
  exact heB j Q hQ hscale T hT.le hlag S (fun k => Real.exp ((k : ℝ)*t)/T) hcoeff g h hg hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GeometricSeriesError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap

theorem geometric_singularSeries_error
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {t L U : ℝ} (ht : 0 < t) (hLU : L ≤ U)
    (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hw₁ : ∀ x, |w₁ x| ≤ M₁) (hw₂ : ∀ x, |w₂ x| ≤ M₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, j*Q ≤ auxiliaryCutoff B →
      ∀ S : Finset ℤ, ∀ β D : ℝ, 0 ≤ D → ∀ d : ℤ → ℝ,
      (∀ k ∈ S, |d k| ≤ D) → ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      ‖((B : ℂ)/j)*∑ k ∈ S, (d k : ℂ)*
        (sampledEndpointKernel m B j Q (geometricHistogramWindow m B t L U k)
          g h w₁ w₂ (Real.exp ((k : ℝ)*t)) β w-
        (singularSeries j : ℂ)*sampledEndpointLogKernel m B (geometricHistogramWindow m B t L U k)
          g h w₁ w₂ (Real.exp ((k : ℝ)*t)) β w)‖ ≤
        (D*C)*(((j : ℝ)/j.totient)/j)*singularSeriesTail (Q+1) := by
  obtain ⟨C,hC,he⟩ := geometric_sampled_log_kernel_bound hSD hSW hM hMP ht hLU
    w₁ w₂ w hM₁ hM₂ hw₁ hw₂
  refine ⟨C,hC,?_⟩
  intro m hm
  filter_upwards [he m hm,eventually_ge_atTop 1] with B heB hB
  intro j _ Q hcut S β D hD d hd g h hg hh
  have hBpos : 0 < B := by omega
  have hBr : (0 : ℝ) < B := by exact_mod_cast hBpos
  let E := fun k => sampledEndpointKernel m B j Q (geometricHistogramWindow m B t L U k)
      g h w₁ w₂ (Real.exp ((k : ℝ)*t)) β w-
    (singularSeries j : ℂ)*sampledEndpointLogKernel m B (geometricHistogramWindow m B t L U k)
      g h w₁ w₂ (Real.exp ((k : ℝ)*t)) β w
  let A := ((j : ℝ)/j.totient)*singularSeriesTail (Q+1)
  have hA : 0 ≤ A := mul_nonneg (by positivity) (singularSeriesTail_nonneg _)
  have hsum : (∑ k ∈ S, ‖(d k : ℂ)*E k‖) ≤ D*A*(C/B) := by
    calc
      _ ≤ ∑ k ∈ S, D*A*‖sampledEndpointLogKernel m B (geometricHistogramWindow m B t L U k)
          g h w₁ w₂ (Real.exp ((k : ℝ)*t)) β w‖ := by
        apply sum_le_sum
        intro k hk
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_mul (hd k hk)
          (sampledEndpointKernel_singularSeries_error hMP hm hBpos hcut _ g h w₁ w₂ _ β w)
          (norm_nonneg _) hD).trans_eq (by ring)
      _ = D*A*(∑ k ∈ S, ‖sampledEndpointLogKernel m B (geometricHistogramWindow m B t L U k)
          g h w₁ w₂ (Real.exp ((k : ℝ)*t)) β w‖) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (heB S β g h hg hh) (mul_nonneg hD hA)
  change ‖((B : ℂ)/j)*∑ k ∈ S, (d k : ℂ)*E k‖ ≤ _
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  calc
    _ ≤ ((B : ℝ)/j)*(D*A*(C/B)) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum) (by positivity)
    _ = _ := by dsimp [A]; field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FullSpatialComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap ArithmeticFunction.Moebius

noncomputable def geometricFullArcSum (B j Q : ℕ) [NeZero j]
    (a b T t : ℝ) (S : Finset ℤ) (d : ℤ → ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) : ℂ :=
  (B : ℂ)*∑ k ∈ S,
    fullSmallMajorArcModel B j (Real.exp ((k : ℝ)*t)/T) Q
      (fun θ => endpointFourierSum B a b (Real.exp ((k : ℝ)*t)) (subsetSiteTest (auxiliaryPrimes B) g) w₁ θ*
        endpointFourierSum B a b (Real.exp ((k : ℝ)*t)) (subsetSiteTest (auxiliaryPrimes B) h) w₂ (-θ))
      (fun ξ => (d k : ℂ)*testFourierTransform w ξ) (fun q => (μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))

theorem geometricFullModelDifference_eq (m B j Q : ℕ) [NeZero j]
    (a b T t : ℝ) (S : Finset ℤ) (d : ℤ → ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) :
    geometricFullModelDifference m B j Q a b T t S (fun k => (d k : ℂ)) g h w₁ w₂ w =
      geometricFullArcSum B j Q a b T t S d g h w₁ w₂ w-
        ((B : ℂ)/j)*∑ k ∈ S, (d k : ℂ)*sampledEndpointKernel m B j Q
          (geometricHistogramWindow m B t (Real.log a) (Real.log b) k)
          g h w₁ w₂ (Real.exp ((k : ℝ)*t)) (T/j) w := by
  unfold geometricFullModelDifference geometricFullArcSum
  rw [sum_sub_distrib,mul_sub]
  congr 1
  simp only [mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem geometric_full_spatial_error_split (m B j Q : ℕ) [NeZero j]
    (a b T t : ℝ) (S : Finset ℤ) (d : ℤ → ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) :
    geometricFullArcSum B j Q a b T t S d g h w₁ w₂ w-
      ((singularSeries j : ℂ)/j)*
        (cellMassBilinear m B (logCellSignedMass m B g) (logCellSignedMass m B h)
          (geometricWindowKernel m B t (Real.log a) (Real.log b) S
            (endpointSpatialWeight m B t (T/j) d w₁ w₂ w)) : ℂ) =
      geometricFullModelDifference m B j Q a b T t S (fun k => (d k : ℂ)) g h w₁ w₂ w+
      ((B : ℂ)/j)*∑ k ∈ S, (d k : ℂ)*
        (sampledEndpointKernel m B j Q (geometricHistogramWindow m B t (Real.log a) (Real.log b) k)
            g h w₁ w₂ (Real.exp ((k : ℝ)*t)) (T/j) w-
          (singularSeries j : ℂ)*sampledEndpointLogKernel m B
            (geometricHistogramWindow m B t (Real.log a) (Real.log b) k)
            g h w₁ w₂ (Real.exp ((k : ℝ)*t)) (T/j) w) := by
  rw [geometricFullModelDifference_eq,← geometric_sampled_kernel_identity]
  simp only [mul_sub,sum_sub_distrib,mul_sum]
  have hscalar :
      (∑ k ∈ S, (B : ℂ)/j*((d k : ℂ)*((singularSeries j : ℂ)*sampledEndpointLogKernel m B
        (geometricHistogramWindow m B t (Real.log a) (Real.log b) k)
          g h w₁ w₂ (Real.exp ((k : ℝ)*t)) (T/j) w))) =
      ∑ k ∈ S, ((singularSeries j : ℂ)/j)*((B : ℂ)*((d k : ℂ)*sampledEndpointLogKernel m B
        (geometricHistogramWindow m B t (Real.log a) (Real.log b) k)
          g h w₁ w₂ (Real.exp ((k : ℝ)*t)) (T/j) w)) := by
    apply sum_congr rfl
    intro k _
    ring
  rw [hscalar]
  ring

theorem geometric_full_spatial_comparison
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2)) (H : ℕ)
    {a b t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ w₁' w₂' : ℝ → ℝ) (w : 𝓢(ℝ,ℝ))
    {M₁ M₂ D₁ D₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hw₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (hw₂ : ∀ x, HasDerivAt w₂ (w₂' x) x)
    (hwb₁ : ∀ x, |w₁ x| ≤ M₁) (hwb₂ : ∀ x, |w₂ x| ≤ M₂)
    (hwd₁ : ∀ x, |w₁' x| ≤ D₁) (hwd₂ : ∀ x, |w₂' x| ≤ D₂)
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, (9/10 : ℝ)*B ≤ Real.log (Real.exp ((k : ℝ)*t)/T)) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let d := fun k : ℤ => coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
      T*‖geometricFullArcSum B j Q a b T t S d g h w₁ w₂ w-
        ((singularSeries j : ℂ)/j)*
          (cellMassBilinear m B (logCellSignedMass m B g) (logCellSignedMass m B h)
            (geometricWindowKernel m B t (Real.log a) (Real.log b) S
              (endpointSpatialWeight m B t (T/j) d w₁ w₂ w)) : ℂ)‖ ≤
        ε B+C*(T/j)*((j : ℝ)/j.totient)*singularSeriesTail (Q+1) := by
  obtain ⟨ε,hε,hfull⟩ := geometric_full_model_error_vanishing hSD hSW hM hMP c hc H
    ha hab ht hη w₁ w₂ w₁' w₂' w hM₁ hM₂ hD₁ hD₂ hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂ hs₁ hs₂
  have hlogs : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  obtain ⟨C,hC,hseries⟩ := geometric_singularSeries_error hSD hSW hM hMP ht hlogs
    w₁ w₂ w hM₁ hM₂ hwb₁ hwb₂
  obtain ⟨D,L,hD,_,hdensity⟩ := coefficientDensity_bounded_lipschitz hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) H
  refine ⟨D*C,mul_nonneg hD hC,ε,hε,?_⟩
  intro m hm
  filter_upwards [hfull m hm,hseries m hm,hdensity,eventually_ge_atTop 1]
    with B hf hs hd hB
  intro j _ Q hQ hscale T hT hlag S hbox hcoeff g h hg hh
  dsimp only
  let d := fun k : ℤ => coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
  have hBr : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hdbound : ∀ k ∈ S, |d k| ≤ D := by
    intro k hk
    apply hd.1
    apply (le_div_iff₀ hBr).mpr
    nlinarith [hcoeff k hk]
  have hcut : j*Q ≤ auxiliaryCutoff B := by
    exact hscale.trans (le_self_pow₀ hB (by decide : (1000 : ℕ) ≠ 0))
  have hfirst := hf j Q hQ hscale T hT hlag S hbox hcoeff g h hg hh
  have hsecond := hs j Q hcut S (T/j) D hD d hdbound g h hg hh
  rw [geometric_full_spatial_error_split]
  calc
    _ ≤ T*‖geometricFullModelDifference m B j Q a b T t S (fun k => (d k : ℂ)) g h w₁ w₂ w‖+
        T*‖((B : ℂ)/j)*∑ k ∈ S, (d k : ℂ)*
          (sampledEndpointKernel m B j Q (geometricHistogramWindow m B t (Real.log a) (Real.log b) k)
              g h w₁ w₂ (Real.exp ((k : ℝ)*t)) (T/j) w-
            (singularSeries j : ℂ)*sampledEndpointLogKernel m B
              (geometricHistogramWindow m B t (Real.log a) (Real.log b) k)
              g h w₁ w₂ (Real.exp ((k : ℝ)*t)) (T/j) w)‖ := by
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hT.le).trans_eq (mul_add _ _ _)
    _ ≤ ε B+T*((D*C)*(((j : ℝ)/j.totient)/j)*singularSeriesTail (Q+1)) :=
      (add_le_add) hfirst (mul_le_mul_of_nonneg_left hsecond hT.le)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BoundedBoxSpatial.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap

theorem bounded_box_spatial_comparison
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
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      ∀ d : ℤ → ℝ, (∀ k ∈ S, |d k| ≤ D) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*‖geometricFullArcSum B j Q a b T t S d g h w₁ w₂ w-
        ((singularSeries j : ℂ)/j)*
          (cellMassBilinear m B (logCellSignedMass m B g) (logCellSignedMass m B h)
            (geometricWindowKernel m B t (Real.log a) (Real.log b) S
              (endpointSpatialWeight m B t (T/j) d w₁ w₂ w)) : ℂ)‖ ≤
        ε B+C*(T/j)*((j : ℝ)/j.totient)*singularSeriesTail (Q+1) := by
  obtain ⟨ε,hε,hfull⟩ := bounded_box_full_model_vanishing hSD hSW hM hMP hD
    ha hab ht hη w₁ w₂ w₁' w₂' w hM₁ hM₂ hD₁ hD₂ hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂ hs₁ hs₂
  have hlogs : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  obtain ⟨C,hC,hseries⟩ := geometric_singularSeries_error hSD hSW hM hMP ht hlogs
    w₁ w₂ w hM₁ hM₂ hwb₁ hwb₂
  refine ⟨D*C,mul_nonneg hD hC,ε,hε,?_⟩
  intro m hm
  filter_upwards [hfull m hm,hseries m hm,eventually_ge_atTop 1]
    with B hf hs hB
  intro j _ Q hQ hscale T hT hlag S hbox d hdbound g h hg hh
  have hcut : j*Q ≤ auxiliaryCutoff B := by
    exact hscale.trans (le_self_pow₀ hB (by decide : (1000 : ℕ) ≠ 0))
  have hfirst := hf j Q hQ hscale T hT hlag S hbox (fun k => (d k : ℂ))
    (fun k hk => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hdbound k hk) g h hg hh
  have hsecond := hs j Q hcut S (T/j) D hD d hdbound g h hg hh
  rw [geometric_full_spatial_error_split]
  calc
    _ ≤ T*‖geometricFullModelDifference m B j Q a b T t S (fun k => (d k : ℂ)) g h w₁ w₂ w‖+
        T*‖((B : ℂ)/j)*∑ k ∈ S, (d k : ℂ)*
          (sampledEndpointKernel m B j Q (geometricHistogramWindow m B t (Real.log a) (Real.log b) k)
              g h w₁ w₂ (Real.exp ((k : ℝ)*t)) (T/j) w-
            (singularSeries j : ℂ)*sampledEndpointLogKernel m B
              (geometricHistogramWindow m B t (Real.log a) (Real.log b) k)
              g h w₁ w₂ (Real.exp ((k : ℝ)*t)) (T/j) w)‖ := by
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hT.le).trans_eq (mul_add _ _ _)
    _ ≤ ε B+T*((D*C)*(((j : ℝ)/j.totient)/j)*singularSeriesTail (Q+1)) :=
      (add_le_add) hfirst (mul_le_mul_of_nonneg_left hsecond hT.le)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BoundedBoxCoarse.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap

theorem bounded_box_coarse_comparison
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {D : ℝ} (hD : 0 ≤ D)
    {a b t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ w₁' w₂' : ℝ → ℝ) (w : 𝓢(ℝ,ℝ))
    {M₁ M₂ D₁ D₂ M₀ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hM₀ : 0 ≤ M₀)
    (hw₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (hw₂ : ∀ x, HasDerivAt w₂ (w₂' x) x)
    (hwb₁ : ∀ x, |w₁ x| ≤ M₁) (hwb₂ : ∀ x, |w₂ x| ≤ M₂)
    (hwd₁ : ∀ x, |w₁' x| ≤ D₁) (hwd₂ : ∀ x, |w₂' x| ≤ D₂)
    (hwb₀ : ∀ x, |w x| ≤ M₀)
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0)
 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      ∀ d : ℤ → ℝ, (∀ k ∈ S, |d k| ≤ D) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let K := geometricWindowKernel m B t (Real.log a) (Real.log b) S
        (endpointSpatialWeight m B t (T/j) d w₁ w₂ w)
      T*‖geometricFullArcSum B j Q a b T t S d g h w₁ w₂ w-
        ((singularSeries j : ℂ)/j)*
          (cellMassBilinear m B (coarseLogMass m B g) (coarseLogMass m B h) K : ℂ)‖ ≤
        ε B+C*(T/j)*((j : ℝ)/j.totient)*singularSeriesTail (Q+1)+δ*(T/j)*singularSeries j := by
  obtain ⟨C,hC,ε,hε,hfull⟩ := bounded_box_spatial_comparison hSD hSW hM hMP hD
    ha hab ht hη w₁ w₂ w₁' w₂' w hM₁ hM₂ hD₁ hD₂ hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂ hs₁ hs₂
  refine ⟨C,hC,ε,hε,?_⟩
  intro δ hδ
  let A := 2*(((1+Real.log b-Real.log a)/t+1)*(D*M₁*M₂*M₀))*(Real.log b-Real.log a+2)
  have hlogs : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  have hwidth : 0 ≤ 1+Real.log b-Real.log a := by linarith
  have hwidth' : 0 ≤ Real.log b-Real.log a+2 := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have he : 0 < δ/(A+1) := div_pos hδ (by linarith)
  obtain ⟨m,hm,hcoarse⟩ := geometricSpatialKernel_coarse hSD hSW hM hMP he ht hlogs
    hD hM₁ hM₂ hM₀ w₁ w₂ w hwb₁ hwb₂ hwb₀
  refine ⟨m,hm,?_⟩
  filter_upwards [hfull m hm,hcoarse,eventually_ge_atTop 1]
    with B hf hb hB
  intro j _ Q hQ hscale T hT hlag S hbox d hdbound g h hg hh
  dsimp only
  let K := geometricWindowKernel m B t (Real.log a) (Real.log b) S
    (endpointSpatialWeight m B t (T/j) d w₁ w₂ w)
  let R := cellMassBilinear m B (logCellSignedMass m B g) (logCellSignedMass m B h) K
  let Rc := cellMassBilinear m B (coarseLogMass m B g) (coarseLogMass m B h) K
  have hclose : |R-Rc| ≤ δ := by
    have hb' : |R-Rc| ≤ A*(δ/(A+1)) := hb S (T/j) d hdbound g h hg hh
    refine hb'.trans ?_
    have he' : A/(A+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc
      _ = δ*(A/(A+1)) := by ring
      _ ≤ δ*1 := mul_le_mul_of_nonneg_left he' hδ.le
      _ = δ := mul_one _
  have hSp : 0 ≤ singularSeries j := (singularSeries_bounds hMP j).1
  have hscalar : ‖((singularSeries j : ℂ)/j)*((R : ℂ)-(Rc : ℂ))‖ ≤
      (singularSeries j/(j : ℝ))*δ := by
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hSp,
      Complex.norm_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hclose (by positivity)
  have hf' := hf j Q hQ hscale T hT hlag S hbox d hdbound g h hg hh
  calc
    _ ≤ T*‖geometricFullArcSum B j Q a b T t S d g h w₁ w₂ w-
        ((singularSeries j : ℂ)/j)*(R : ℂ)‖+
      T*‖((singularSeries j : ℂ)/j)*((R : ℂ)-(Rc : ℂ))‖ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (geometricFullArcSum B j Q a b T t S d g h w₁ w₂ w)
        (((singularSeries j : ℂ)/j)*(R : ℂ)) (((singularSeries j : ℂ)/j)*(Rc : ℂ))
      rw [← mul_sub] at htri
      exact (mul_le_mul_of_nonneg_left htri hT.le).trans_eq (mul_add _ _ _)
    _ ≤ (ε B+C*(T/j)*((j : ℝ)/j.totient)*singularSeriesTail (Q+1))+
        T*((singularSeries j/(j : ℝ))*δ) :=
      (add_le_add) hf' (mul_le_mul_of_nonneg_left hscalar hT.le)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ReverseEndpointTest.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def reverseCoefficientTest (B T b j q a : ℕ) : ℝ :=
  ∑ c ∈ Ico q (4*q), if a = b-j*c ∧ T*q ≤ a ∧ (a : ℝ) ≤ Real.exp ((16/5 : ℝ)*B)
    then coefficientWeight B c else 0

theorem reverseCoefficientTest_nonneg (B T b j q a : ℕ) :
    0 ≤ reverseCoefficientTest B T b j q a := by
  apply sum_nonneg
  intro c _
  split_ifs
  · exact coefficientWeight_nonneg _ _
  · rfl

theorem reverseCoefficientTest_ge {B T b j q a c : ℕ}
    (hc : c ∈ Ico q (4*q)) (ha : a = b-j*c) (hmin : T*q ≤ a)
    (hsize : (a : ℝ) ≤ Real.exp ((16/5 : ℝ)*B)) :
    coefficientWeight B c ≤ reverseCoefficientTest B T b j q a := by
  unfold reverseCoefficientTest
  have h := single_le_sum (s := Ico q (4*q))
    (f := fun d => if a = b-j*d ∧ T*q ≤ a ∧ (a : ℝ) ≤ Real.exp ((16/5 : ℝ)*B)
      then coefficientWeight B d else 0)
    (fun d _ => by split_ifs; exact coefficientWeight_nonneg _ _; rfl) hc
  rw [ite_eq_left ⟨ha, hmin, hsize⟩] at h
  exact h

theorem reverseCoefficientTest_mean (B T b j q : ℕ) :
    (∑ A ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) A*
        reverseCoefficientTest B T b j q (∏ p ∈ A, p)) =
      reverseCoefficientMass B T b j q := by
  unfold reverseCoefficientTest reverseCoefficientMass
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases hs : T*q ≤ b-j*c ∧ (b-j*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B)
  · rw [ite_eq_left hs]
    unfold primeProductMass
    rw [sum_mul]
    apply sum_congr rfl
    intro A _
    by_cases ha : (∏ p ∈ A, p) = b-j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_true]
    · simp only [ha,false_and,ite_false,mul_zero,zero_mul]
  · rw [ite_eq_right hs]
    apply sum_eq_zero
    intro A _
    by_cases ha : (∏ p ∈ A, p) = b-j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_false,mul_zero]
    · simp only [ha,false_and,ite_false,mul_zero]

theorem independent_reverse_coefficient_average {B L : ℕ} {τ C : ℝ}
    (hB : 1 < B) (T b j q : ℕ) :
    (∑ S ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
      ∑ A ∈ endpointSplits B L τ C S,
        regularCoefficientWeight B L τ C (∏ p ∈ A, p)*
          regularResidueWeight B L τ C (S \ A)*
            reverseCoefficientTest B T b j q (∏ p ∈ A, p)) ≤
      (B : ℝ)*reverseCoefficientMass B T b j q := by
  simpa only [reverseCoefficientTest_mean] using
    independent_endpoint_split_average (L := L) (τ := τ) (C := C) hB
      (fun A => reverseCoefficientTest B T b j q (∏ p ∈ A, p))
      (fun A _ => reverseCoefficientTest_nonneg B T b j q _)

noncomputable def reverseSupportedTest (B T b j a : ℕ) : ℝ :=
  if EndpointCoefficientWindow B T b then
    reverseCoefficientTest B T b j (endpointRowScale T b) a else 0

theorem reverseSupportedTest_nonneg (B T b j a : ℕ) :
    0 ≤ reverseSupportedTest B T b j a := by
  unfold reverseSupportedTest
  split_ifs
  · exact reverseCoefficientTest_nonneg _ _ _ _ _ _
  · rfl

theorem reverseSupportedTest_ge {B T b j a c : ℕ}
    (hB : 10 ≤ B) (hT : 0 < T) (hTs : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    (hc : 0 < c) (hlog : (B : ℝ) ≤ Real.log c) (hlog' : Real.log c ≤ 2*B)
    (hlo : T*c ≤ b) (hhi : b ≤ 2*T*c) (ha : b = a+j*c) (hsmall : T*c ≤ a) :
    coefficientWeight B c ≤ reverseSupportedTest B T b j a := by
  have hw : EndpointCoefficientWindow B T b := ⟨c,hc,hlog,hlog',hlo,hhi⟩
  have hscale := endpointRowScale_window (by omega) hT hc hlog hlo hhi
  unfold reverseSupportedTest
  rw [ite_eq_left hw]
  apply reverseCoefficientTest_ge hscale.2.1
  · omega
  · exact (Nat.mul_le_mul_left T (mem_Ico.mp hscale.2.1).1).trans hsmall
  · have hab : (a : ℝ) ≤ b := by exact_mod_cast (by omega : a ≤ b)
    exact hab.trans (endpointCoefficientWindow_size hB hTs hw)

theorem reverseSupportedTest_mean_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T b j : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      Disjoint b.primeFactors (Nat.primesLE (auxiliaryCutoff B)) →
      (∑ S ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
        ∑ A ∈ endpointSplits B L τ C S,
          regularCoefficientWeight B L τ C (∏ p ∈ A, p)*
            regularResidueWeight B L τ C (S \ A)*
              reverseSupportedTest B T b j (∏ p ∈ A, p)) ≤
        K/(T : ℝ)*singularFactor 24 j := by
  obtain ⟨K,hK,hbound⟩ := reverseCoefficientMass_bound hFord hM
    (show (0 : ℝ) < 1/2 by norm_num) (16/5)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hmass hB
  intro L T b j τ C hT hTs hj hbrough
  by_cases hw : EndpointCoefficientWindow B T b
  · have hwcopy := hw
    obtain ⟨c,hc,hlog,_,hlo,hhi⟩ := hwcopy
    have hscale := endpointRowScale_window (by omega) hT hc hlog hlo hhi
    have hbsize := endpointCoefficientWindow_size hB hTs hw
    simp only [reverseSupportedTest,hw,ite_true]
    calc
      _ ≤ (B : ℝ)*reverseCoefficientMass B T b j (endpointRowScale T b) :=
        independent_reverse_coefficient_average (by omega) T b j _
      _ ≤ (B : ℝ)*(K/((B : ℝ)*T)*singularFactor 24 j) :=
        mul_le_mul_of_nonneg_left
          (hmass T _ j b hT hscale.1 hscale.2.2 hj hbsize hbrough) (Nat.cast_nonneg B)
      _ = _ := by
        have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
        field_simp
  · simp only [reverseSupportedTest,hw,ite_false,mul_zero,sum_const_zero]
    exact mul_nonneg (div_nonneg hK.le (Nat.cast_nonneg T))
      ((singularFactor_one_le (by norm_num) j).trans' zero_le_one)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ReverseRowEnvelope.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def reverseEndpointRowEnvelope (B L T j : ℕ) (τ C : ℝ) (S R : Finset ℕ) : ℝ :=
  independentRootMean B L τ C/(B : ℝ)*
    ∑ A ∈ endpointSplits B L τ C S, endpointSplitWeight B L τ C S A*
      ∑ D ∈ endpointSplits B L τ C R, endpointSplitWeight B L τ C R D*
        reverseSupportedTest B T (∏ p ∈ A, p) j (∏ p ∈ D, p)

theorem reverseEndpointRowEnvelope_nonneg (B L T j : ℕ) (τ C : ℝ) (S R : Finset ℕ) :
    0 ≤ reverseEndpointRowEnvelope B L T j τ C S R := by
  apply mul_nonneg (div_nonneg (independentRootMean_nonneg _ _ _ _) (Nat.cast_nonneg B))
  apply sum_nonneg
  intro A _
  apply mul_nonneg (endpointSplitWeight_nonneg _ _ _ _ _ _) (sum_nonneg _)
  intro D _
  exact mul_nonneg (endpointSplitWeight_nonneg _ _ _ _ _ _)
    (reverseSupportedTest_nonneg _ _ _ _ _)

theorem reverseEndpointRowEnvelope_mean_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T j : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      ∀ S ⊆ auxiliaryPrimes B,
      finiteExpectation (independentPrimeSetMass B)
        (fun R => reverseEndpointRowEnvelope B L T j τ C S R.val) ≤
          K/(T : ℝ)*singularFactor 24 j := by
  classical
  obtain ⟨D,hD,hsecond⟩ := reverseSupportedTest_mean_bound hFord hM
  obtain ⟨K,hK,hroot⟩ := independentRootMean_bounded hM
  refine ⟨K*D,by positivity,?_⟩
  filter_upwards [hsecond,hroot,eventually_gt_atTop 1] with B hsecond hroot hB
  intro L T j τ C hT hTs hj S hS
  have hm := independentRootMean_nonneg B L τ C
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hD0 : 0 ≤ D/(T : ℝ)*singularFactor 24 j :=
    mul_nonneg (div_nonneg hD.le (Nat.cast_nonneg T))
      (zero_le_one.trans (singularFactor_one_le (by norm_num) j))
  have hfixed (A : Finset ℕ) (hA : A ∈ endpointSplits B L τ C S) :
      (∑ R ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
        ∑ E ∈ endpointSplits B L τ C R, endpointSplitWeight B L τ C R E*
          reverseSupportedTest B T (∏ p ∈ A, p) j (∏ p ∈ E, p)) ≤
      D/(T : ℝ)*singularFactor 24 j := by
    have hAsub := (mem_endpointSplits.mp hA).1.trans hS
    have hr : Disjoint (∏ p ∈ A, p).primeFactors (Nat.primesLE (auxiliaryCutoff B)) := by
      rw [Nat.primeFactors_prod (fun p hp => auxiliaryPrimes_prime B p (hAsub hp))]
      exact auxiliarySubset_disjoint_small hAsub
    exact hsecond L T _ j τ C hT hTs hj hr
  have he : finiteExpectation (independentPrimeSetMass B)
      (fun R => reverseEndpointRowEnvelope B L T j τ C S R.val) =
      independentRootMean B L τ C/(B : ℝ)*
      ∑ A ∈ endpointSplits B L τ C S, endpointSplitWeight B L τ C S A*
        ∑ R ∈ (auxiliaryPrimes B).powerset,
          bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
          ∑ E ∈ endpointSplits B L τ C R, endpointSplitWeight B L τ C R E*
            reverseSupportedTest B T (∏ p ∈ A, p) j (∏ p ∈ E, p) := by
    unfold finiteExpectation independentPrimeSetMass
    change (∑ R : (auxiliaryPrimes B).powerset,
      (fun R : Finset ℕ => bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
        reverseEndpointRowEnvelope B L T j τ C S R) R.val) = _
    calc
      _ = ∑ R ∈ (auxiliaryPrimes B).powerset,
          bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*
            reverseEndpointRowEnvelope B L T j τ C S R := sum_coe_sort _ _
      _ = _ := by
        unfold reverseEndpointRowEnvelope
        simp_rw [mul_left_comm (bernoulliSubsetMass _ _ _) (independentRootMean _ _ _ _/(B : ℝ)),← mul_sum]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro A _
        apply sum_congr rfl
        intro R _
        apply sum_congr rfl
        intro E _
        ring
  rw [he]
  calc
    _ ≤ independentRootMean B L τ C/(B : ℝ)*
        ∑ A ∈ endpointSplits B L τ C S, endpointSplitWeight B L τ C S A*
          (D/(T : ℝ)*singularFactor 24 j) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hm hBpos.le)
      exact sum_le_sum (fun A hA => mul_le_mul_of_nonneg_left (hfixed A hA)
        (endpointSplitWeight_nonneg _ _ _ _ _ _))
    _ = independentRootMean B L τ C/(B : ℝ)*
        ((∑ A ∈ endpointSplits B L τ C S, endpointSplitWeight B L τ C S A)*
          (D/(T : ℝ)*singularFactor 24 j)) := by rw [sum_mul]
    _ ≤ independentRootMean B L τ C/(B : ℝ)*
        ((B : ℝ)*(D/(T : ℝ)*singularFactor 24 j)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (endpointSplitWeight_sum_le hB hS) hD0) (div_nonneg hm hBpos.le)
    _ = independentRootMean B L τ C*(D/(T : ℝ)*singularFactor 24 j) := by field_simp
    _ ≤ K*(D/(T : ℝ)*singularFactor 24 j) := mul_le_mul_of_nonneg_right (hroot L τ C) hD0
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateReverseMajorant.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem candidateMeanWeight_le_reverseEndpointTest {M B L T H : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
    (hB : 10 ≤ B) (hT : 0 < T) (hTs : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    {e : BlockCandidateIndex M} (he : BlockCandidateAdmissible B L T H τ C e)
    (hχ : χ e ≤ 1) :
    candidateMeanWeight B L τ C S χ e ≤
      independentRootMean B L τ C/(B : ℝ)*
        (endpointSplitWeight B L τ C (S e.1.2) e.2.2*
          (endpointSplitWeight B L τ C (S e.1.1) e.2.1*
            reverseSupportedTest B T (candidateHigh e) (candidateLag e) (candidateLow e))) := by
  obtain ⟨_,_,_,hc,hrel,_,_,_,_,_,hclo,hchi,hblo,_,halo,hahi⟩ := he
  have ht := (regularCoefficientWeight_le B L τ C (candidateQuotient e)).trans
    (reverseSupportedTest_ge hB hT hTs hc hclo hchi halo hahi hrel hblo)
  let d := independentRootMean B L τ C/(B : ℝ)*
    (endpointSplitWeight B L τ C (S e.1.1) e.2.1*
      endpointSplitWeight B L τ C (S e.1.2) e.2.2)
  have hd : 0 ≤ d := mul_nonneg
    (div_nonneg (independentRootMean_nonneg _ _ _ _) (Nat.cast_nonneg B))
    (mul_nonneg (endpointSplitWeight_nonneg _ _ _ _ _ _) (endpointSplitWeight_nonneg _ _ _ _ _ _))
  have hreg := regularCoefficientWeight_nonneg B L τ C (candidateQuotient e)
  calc
    _ = (d*regularCoefficientWeight B L τ C (candidateQuotient e))*χ e := by
      rw [candidateMeanWeight_eq]
      dsimp [d,endpointSplitWeight,candidateLow,candidateHigh]
      ring
    _ ≤ d*regularCoefficientWeight B L τ C (candidateQuotient e) :=
      mul_le_of_le_one_right (mul_nonneg hd hreg) hχ
    _ ≤ d*reverseSupportedTest B T (candidateHigh e) (candidateLag e) (candidateLow e) :=
      mul_le_mul_of_nonneg_left ht hd
    _ = _ := by dsimp [d]; ring


theorem latentCandidateKernel_le_reverseRowEnvelope {M B L T H : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
    (hB : 10 ≤ B) (hT : 0 < T) (hTs : (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B))
    (hχ : ∀ e, χ e ≤ 1) (i k : Fin M) (hik : i < k) :
    latentCandidateKernel B L T H M τ C S χ i k ≤
      reverseEndpointRowEnvelope B L T (k.val-i.val) τ C (S k) (S i) := by
  classical
  rw [latentCandidateKernel_pair B L T H τ C S χ i k hik]
  unfold reverseEndpointRowEnvelope
  rw [sum_comm]
  simp_rw [mul_sum]
  apply sum_le_sum
  intro A _
  apply sum_le_sum
  intro D _
  split_ifs with he
  · exact candidateMeanWeight_le_reverseEndpointTest S χ hB hT hTs he (hχ _)
  · exact mul_nonneg
      (div_nonneg (independentRootMean_nonneg _ _ _ _) (Nat.cast_nonneg B))
      (mul_nonneg (endpointSplitWeight_nonneg _ _ _ _ _ _)
        (mul_nonneg (endpointSplitWeight_nonneg _ _ _ _ _ _)
          (reverseSupportedTest_nonneg _ _ _ _ _)))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateReverseConditional.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology


theorem latentCandidateKernel_reverse_conditional_mean
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H M : ℕ) (τ C : ℝ),
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      ∀ (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ),
      (∀ e, χ e ≤ 1) → ∀ i k : Fin M, i < k → S k ⊆ auxiliaryPrimes B →
      finiteExpectation (independentPrimeSetMass B)
        (fun R => latentCandidateKernel B L T H M τ C (Function.update S i R.val) χ i k) ≤
          K/(T : ℝ)*singularFactor 24 (k.val-i.val) := by
  classical
  obtain ⟨K,hK,hbound⟩ := reverseEndpointRowEnvelope_mean_bound hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hbound hB
  intro L T H M τ C hT hTs S χ hχ i k hik hSk
  have hik' : k ≠ i := (ne_of_lt hik).symm
  have hi : i.val < k.val := hik
  calc
    _ ≤ finiteExpectation (independentPrimeSetMass B)
        (fun R => reverseEndpointRowEnvelope B L T (k.val-i.val) τ C (S k) R.val) := by
      apply finiteExpectation_mono _ (independentPrimeSetMass_nonneg B)
      intro R
      simpa only [Function.update_of_ne hik',Function.update_self] using
        latentCandidateKernel_le_reverseRowEnvelope (L := L) (H := H) (τ := τ) (C := C) (Function.update S i R.val) χ hB hT hTs hχ i k hik
    _ ≤ _ := hbound L T _ τ C hT hTs (by omega) (S k) hSk

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RegularOmissionChoices.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def regularOmissionChoices (B L k : ℕ) (τ C : ℝ)
    (A U : Finset ℕ) (d : ℕ) : Finset (Finset ℕ) :=
  ((regularSmallAlternatives B L k τ C A U).filter (fun X => (X \ A).card = d)).image
    (fun X => A \ X)


theorem regularOmissionChoices_count {B L k : ℕ} {τ C : ℝ}
    (A U : Finset ℕ) (d : ℕ) (hL : 1 ≤ L) (hk : k ∈ Icc 1 L)
    (hτ : 0 ≤ τ) (hℓ : 0 < auxiliaryLogLength B)
    (hA : RegularPrimeSet B L τ C A) (hU : RegularPrimeSet B L τ C U) :
    (regularOmissionChoices B L k τ C A U d).card ≤
      (subsetCardWindow (A ∩ primePrefix B ((k : ℝ)/L) (A ∪ U))
        (auxiliaryLogLength B) ((k : ℝ)/L)
        (min ((d : ℝ)/(((k : ℝ)/L)*auxiliaryLogLength B)) (1/2)) τ).card *
      (((A \ primePrefix B ((k : ℝ)/L) (A ∪ U)).powerset).filter
        (fun R => (R.card : ℝ) ≤ 4*τ*auxiliaryLogLength B)).card := by
  let Q := primePrefix B ((k : ℝ)/L) (A ∪ U)
  let r : ℝ := min ((d : ℝ)/(((k : ℝ)/L)*auxiliaryLogLength B)) (1/2)
  let target := (subsetCardWindow (A ∩ Q) (auxiliaryLogLength B) ((k : ℝ)/L) r τ).product
    (((A \ Q).powerset).filter (fun R => (R.card : ℝ) ≤ 4*τ*auxiliaryLogLength B))
  let enc := fun O : Finset ℕ => (O ∩ Q,O \ Q)
  have hmap (O : Finset ℕ) (hO : O ∈ regularOmissionChoices B L k τ C A U d) : enc O ∈ target := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hO
    have hx := mem_filter.mp hX
    apply mem_product.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (inter_subset_inter sdiff_subset subset_rfl),?_⟩
      have hh := regular_omission_clipped_window hk hτ hℓ hA hU hx.1
      simpa only [clippedAdditionDensity,hx.2] using hh
    · apply mem_filter.mpr
      exact ⟨mem_powerset.mpr (sdiff_subset_sdiff sdiff_subset subset_rfl),
        regularSmallAlternatives_omissions hL hk hA hx.1⟩
  have hinj : Set.InjOn enc (regularOmissionChoices B L k τ C A U d) := by
    intro O _ R _ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change O ∩ Q = R ∩ Q at h₁
    change O \ Q = R \ Q at h₂
    ext p
    have he₁ := Finset.ext_iff.mp h₁ p
    have he₂ := Finset.ext_iff.mp h₂ p
    simp only [Finset.mem_inter,Finset.mem_sdiff] at he₁ he₂
    tauto
  have hc := card_le_card_of_injOn enc hmap hinj
  simpa only [target,Finset.product_eq_sprod,card_product,Q,r] using hc

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RegularOmissionEntropy.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem regularOmissionChoices_entropy {L k : ℕ} (hk : k ∈ Icc 1 L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (τ : ℝ), 0 < τ → τ ≤ τ₀ →
      ∀ (B : ℕ) (C : ℝ) (A U : Finset ℕ) (d : ℕ), 0 < auxiliaryLogLength B →
        RegularPrimeSet B L τ C A → RegularPrimeSet B L τ C U →
        ((regularOmissionChoices B L k τ C A U d).card : ℝ) ≤
          ((A.card : ℝ)+1)*Real.exp
            (((((k : ℝ)/L)/2)*Real.binEntropy
              (2*min ((d : ℝ)/(((k : ℝ)/L)*auxiliaryLogLength B)) (1/2))+
                ε+highOmissionExponent τ)*auxiliaryLogLength B) := by
  have hL : 1 ≤ L := (mem_Icc.mp hk).1.trans (mem_Icc.mp hk).2
  have hg : 0 < (k : ℝ)/L := div_pos
    (by exact_mod_cast (by have := (mem_Icc.mp hk).1; omega : 0 < k))
    (by exact_mod_cast (by omega : 0 < L))
  obtain ⟨τ₁,hτ₁,hwin⟩ := subset_card_window_entropy hg hε
  refine ⟨min τ₁ (1/100),lt_min hτ₁ (by norm_num),?_⟩
  intro τ hτ hτsmall B C A U d hℓ hA hU
  have hτ₁' : τ ≤ τ₁ := hτsmall.trans (min_le_left _ _)
  have hsmall : τ ≤ 1/100 := hτsmall.trans (min_le_right _ _)
  let Q := primePrefix B ((k : ℝ)/L) (A ∪ U)
  let r : ℝ := min ((d : ℝ)/(((k : ℝ)/L)*auxiliaryLogLength B)) (1/2)
  have hr : 0 ≤ r := le_min (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hg.le hℓ.le)) (by norm_num)
  have hr1 : r ≤ 1/2 := min_le_right _ _
  have hAQ : A ∩ Q = primePrefix B ((k : ℝ)/L) A := by
    dsimp [Q]
    rw [← primePrefix_inter,inter_eq_left.mpr subset_union_left]
  have hP : |((A ∩ Q).card : ℝ)/auxiliaryLogLength B-((k : ℝ)/L)/2| ≤ τ := by
    rw [hAQ]
    have hlo := (le_div_iff₀ hℓ).mpr (hA.1 k hk).1
    have hup := (div_le_iff₀ hℓ).mpr (hA.1 k hk).2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hpre := hwin (A ∩ Q) (auxiliaryLogLength B) r τ hℓ hτ.le hτ₁' hr hr1 hP
  have hregion : ((A \ Q).card : ℝ) ≤ (1/2+τ)*auxiliaryLogLength B :=
    (show ((A \ Q).card : ℝ) ≤ A.card by exact_mod_cast card_le_card sdiff_subset).trans (hA.total_upper hL)
  have hhigh := high_omission_count_bound (A \ Q) hτ hsmall hℓ.le hregion
  have hc : ((regularOmissionChoices B L k τ C A U d).card : ℝ) ≤
      (subsetCardWindow (A ∩ Q) (auxiliaryLogLength B) ((k : ℝ)/L) r τ).card*
        (((A \ Q).powerset.filter (fun R => (R.card : ℝ) ≤ 4*τ*auxiliaryLogLength B)).card : ℝ) := by
    exact_mod_cast regularOmissionChoices_count A U d hL hk hτ.le hℓ hA hU
  have hcA : ((A ∩ Q).card : ℝ)+1 ≤ (A.card : ℝ)+1 := by
    have hh : ((A ∩ Q).card : ℝ) ≤ A.card := by exact_mod_cast card_le_card inter_subset_left
    linarith
  have hpre' := hpre.trans (mul_le_mul_of_nonneg_right hcA (Real.exp_pos _).le)
  refine hc.trans ((mul_le_mul hpre' hhigh (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (Real.exp_pos _).le)).trans_eq ?_)
  rw [mul_assoc,← Real.exp_add]
  congr 2
  dsimp [highOmissionExponent,r]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/OmissionEnvelope.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical


noncomputable def omissionEnvelope (B L k : ℕ) (τ : ℝ) (A : Finset ℕ) (d : ℕ) : Finset (Finset ℕ) :=
  let Q := primePrefix B ((k : ℝ)/L) A
  let r := min ((d : ℝ)/(((k : ℝ)/L)*auxiliaryLogLength B)) (1/2)
  A.powerset.filter (fun O =>
    |((O ∩ Q).card : ℝ)/auxiliaryLogLength B-((k : ℝ)/L)*r| ≤ 3*τ ∧
      ((O \ Q).card : ℝ) ≤ 4*τ*auxiliaryLogLength B)

theorem regular_omission_mem_envelope {B L k : ℕ} {τ C : ℝ} {A U X : Finset ℕ}
    (hk : k ∈ Icc 1 L) (hτ : 0 ≤ τ) (hℓ : 0 < auxiliaryLogLength B)
    (hA : RegularPrimeSet B L τ C A) (hU : RegularPrimeSet B L τ C U)
    (hX : X ∈ regularSmallAlternatives B L k τ C A U) :
    A \ X ∈ omissionEnvelope B L k τ A (X \ A).card := by
  let Q := primePrefix B ((k : ℝ)/L) (A ∪ U)
  let P := primePrefix B ((k : ℝ)/L) A
  have hi : (A \ X) ∩ Q = (A \ X) ∩ P := by
    dsimp only [Q,P]
    rw [← primePrefix_inter,← primePrefix_inter,
      inter_eq_left.mpr (sdiff_subset.trans subset_union_left),inter_eq_left.mpr sdiff_subset]
  have hs : (A \ X) \ Q = (A \ X) \ P := by
    ext p
    have hh := Finset.ext_iff.mp hi p
    simp only [Finset.mem_inter,Finset.mem_sdiff] at *
    tauto
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr sdiff_subset,?_,?_⟩
  · have hh := regular_omission_clipped_window hk hτ hℓ hA hU hX
    change |(((A \ X) ∩ Q).card : ℝ)/auxiliaryLogLength B-
      ((k : ℝ)/L)*clippedAdditionDensity B ((k : ℝ)/L) (X \ A)| ≤ 3*τ at hh
    rw [hi] at hh
    exact hh
  · have hh := regularSmallAlternatives_omissions
      ((mem_Icc.mp hk).1.trans (mem_Icc.mp hk).2) hk hA hX
    change (((A \ X) \ Q).card : ℝ) ≤ _ at hh
    rw [hs] at hh
    exact hh

theorem omissionEnvelope_count (B L k : ℕ) (τ : ℝ) (A : Finset ℕ) (d : ℕ) :
    (omissionEnvelope B L k τ A d).card ≤
      (subsetCardWindow (primePrefix B ((k : ℝ)/L) A) (auxiliaryLogLength B) ((k : ℝ)/L)
        (min ((d : ℝ)/(((k : ℝ)/L)*auxiliaryLogLength B)) (1/2)) τ).card *
      (((A \ primePrefix B ((k : ℝ)/L) A).powerset).filter
        (fun O => (O.card : ℝ) ≤ 4*τ*auxiliaryLogLength B)).card := by
  let Q := primePrefix B ((k : ℝ)/L) A
  let r := min ((d : ℝ)/(((k : ℝ)/L)*auxiliaryLogLength B)) (1/2)
  let target := (subsetCardWindow Q (auxiliaryLogLength B) ((k : ℝ)/L) r τ).product
    (((A \ Q).powerset).filter (fun O => (O.card : ℝ) ≤ 4*τ*auxiliaryLogLength B))
  let enc := fun O : Finset ℕ => (O ∩ Q,O \ Q)
  have hmap (O : Finset ℕ) (hO : O ∈ omissionEnvelope B L k τ A d) : enc O ∈ target := by
    obtain ⟨hO,hpre,hhigh⟩ := mem_filter.mp hO
    have hOA := mem_powerset.mp hO
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,hpre⟩,
      mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff hOA subset_rfl),hhigh⟩⟩
  have hinj : Set.InjOn enc (omissionEnvelope B L k τ A d) := by
    intro O _ R _ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change O ∩ Q = R ∩ Q at h₁
    change O \ Q = R \ Q at h₂
    ext p
    have h₁ := Finset.ext_iff.mp h₁ p
    have h₂ := Finset.ext_iff.mp h₂ p
    simp only [Finset.mem_inter,Finset.mem_sdiff] at *
    tauto
  have hc := card_le_card_of_injOn enc hmap hinj
  simpa only [target,Finset.product_eq_sprod,card_product,Q,r] using hc

theorem omissionEnvelope_entropy {L k : ℕ} (hk : k ∈ Icc 1 L) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (τ : ℝ), 0 < τ → τ ≤ τ₀ →
      ∀ (B : ℕ) (C : ℝ) (A : Finset ℕ) (d : ℕ), 0 < auxiliaryLogLength B →
        RegularPrimeSet B L τ C A →
        ((omissionEnvelope B L k τ A d).card : ℝ) ≤
          ((A.card : ℝ)+1)*Real.exp
            (((((k : ℝ)/L)/2)*Real.binEntropy
              (2*min ((d : ℝ)/(((k : ℝ)/L)*auxiliaryLogLength B)) (1/2))+
                ε+highOmissionExponent τ)*auxiliaryLogLength B) := by
  have hL : 1 ≤ L := (mem_Icc.mp hk).1.trans (mem_Icc.mp hk).2
  have hg : 0 < (k : ℝ)/L := div_pos
    (by exact_mod_cast (by have := (mem_Icc.mp hk).1; omega : 0 < k))
    (by exact_mod_cast (by omega : 0 < L))
  obtain ⟨τ₁,hτ₁,hwin⟩ := subset_card_window_entropy hg hε
  refine ⟨min τ₁ (1/100),lt_min hτ₁ (by norm_num),?_⟩
  intro τ hτ hτsmall B C A d hℓ hA
  have hτ₁' : τ ≤ τ₁ := hτsmall.trans (min_le_left _ _)
  have hsmall : τ ≤ 1/100 := hτsmall.trans (min_le_right _ _)
  let Q := primePrefix B ((k : ℝ)/L) A
  let r := min ((d : ℝ)/(((k : ℝ)/L)*auxiliaryLogLength B)) (1/2)
  have hr : 0 ≤ r := le_min (div_nonneg (Nat.cast_nonneg _) (mul_pos hg hℓ).le) (by norm_num)
  have hr1 : r ≤ 1/2 := min_le_right _ _
  have hP : |(Q.card : ℝ)/auxiliaryLogLength B-((k : ℝ)/L)/2| ≤ τ := by
    have hlo := (le_div_iff₀ hℓ).mpr (hA.1 k hk).1
    have hup := (div_le_iff₀ hℓ).mpr (hA.1 k hk).2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hpre := hwin Q (auxiliaryLogLength B) r τ hℓ hτ.le hτ₁' hr hr1 hP
  have hregion : ((A \ Q).card : ℝ) ≤ (1/2+τ)*auxiliaryLogLength B :=
    (show ((A \ Q).card : ℝ) ≤ A.card by exact_mod_cast card_le_card sdiff_subset).trans (hA.total_upper hL)
  have hhigh := high_omission_count_bound (A \ Q) hτ hsmall hℓ.le hregion
  have hc : ((omissionEnvelope B L k τ A d).card : ℝ) ≤
      (subsetCardWindow Q (auxiliaryLogLength B) ((k : ℝ)/L) r τ).card*
        (((A \ Q).powerset.filter (fun O => (O.card : ℝ) ≤ 4*τ*auxiliaryLogLength B)).card : ℝ) := by
    exact_mod_cast omissionEnvelope_count B L k τ A d
  have hQsub : Q ⊆ A := by
    dsimp only [Q,primePrefix]
    split_ifs
    · exact filter_subset _ _
    · exact subset_rfl
  have hcA : (Q.card : ℝ)+1 ≤ (A.card : ℝ)+1 := by
    have hh : (Q.card : ℝ) ≤ A.card := by exact_mod_cast card_le_card hQsub
    linarith
  have hpre' := hpre.trans (mul_le_mul_of_nonneg_right hcA (Real.exp_pos _).le)
  refine hc.trans ((mul_le_mul hpre' hhigh (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (Real.exp_pos _).le)).trans_eq ?_)
  rw [mul_assoc,← Real.exp_add]
  congr 2
  dsimp [highOmissionExponent,r]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeAlternativePairs.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def largeHighAlternativePairs (B L k j d f : ℕ) (τ C Δ : ℝ)
    (A U D V : Finset ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((regularSmallAlternatives B L k τ C A U).product
    (regularSmallAlternatives B L k τ C D V)).filter (fun XY =>
      (XY.1 \ A).card = d ∧ (XY.2 \ D).card = f ∧
      Real.exp ((B : ℝ)^((k : ℝ)/L-Δ)) ≤ (∏ p ∈ XY.1 \ A, p : ℕ) ∧
      (∏ p ∈ XY.1, p : ℕ) ≤ 2*(∏ p ∈ XY.2, p : ℕ) ∧
      ((∏ p ∈ XY.1, p : ℕ) : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
      ((∏ p ∈ XY.2, p : ℕ) : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
      ∃ c : ℕ, 0 < c ∧ (∏ p ∈ XY.1, p) = (∏ p ∈ XY.2, p)+j*c ∧
        RegularPrimeSet B L τ C (coefficientPrimeSet B c))

theorem retained_addition_product (A X : Finset ℕ) :
    (∏ p ∈ X, p : ℕ) = (∏ p ∈ A \ (A \ X), p)*(∏ p ∈ X \ A, p) := by
  have he : A \ (A \ X) ∪ (X \ A) = X := by
    ext p
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hd : Disjoint (A \ (A \ X)) (X \ A) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (mem_sdiff.mp hq).2 (mem_sdiff.mp hp).1
  rw [← prod_union hd,he]

theorem alternative_additions_subset_remainder {B L k : ℕ} {τ C : ℝ} {A U X : Finset ℕ}
    (hX : X ∈ regularSmallAlternatives B L k τ C A U) : X \ A ⊆ U := by
  intro p hp
  have h := (mem_powerset.mp (mem_filter.mp hX).1) (mem_sdiff.mp hp).1
  exact (mem_union.mp h).resolve_left (mem_sdiff.mp hp).2


theorem largeHighAlternativePairs_encoding {B L k j d f : ℕ} {τ C Δ : ℝ}
    {A U D V X Y : Finset ℕ} (hk : k ∈ Icc 1 L)
    (hτ : 0 ≤ τ) (hℓ : 0 < auxiliaryLogLength B)
    (hA : A ⊆ auxiliaryPrimes B) (hU : U ⊆ auxiliaryPrimes B \ A)
    (hAr : RegularPrimeSet B L τ C A) (hUr : RegularPrimeSet B L τ C U)
    (hDr : RegularPrimeSet B L τ C D) (hVr : RegularPrimeSet B L τ C V)
    (hXY : (X,Y) ∈ largeHighAlternativePairs B L k j d f τ C Δ A U D V) :
    A \ X ∈ omissionEnvelope B L k τ A d ∧
    D \ Y ∈ omissionEnvelope B L k τ D f ∧
    Y \ D ∈ regularPrefixChoices B L k V f ∧
    X \ A ∈ (activeHighAdditionClass B L k τ C Δ A
      (∏ p ∈ A \ (A \ X), p) j
      ((∏ p ∈ D \ (D \ Y), p)*(∏ p ∈ Y \ D, p)) d).filter (fun Z => Z ⊆ U) := by
  obtain ⟨hXY,hd,hf,hlarge,hsize,hXsize,hYsize,c,hc,hrel,hcr⟩ := mem_filter.mp hXY
  obtain ⟨hX,hY⟩ := mem_product.mp hXY
  have hZA := alternative_additions_subset_remainder hX
  have hYV := alternative_additions_subset_remainder hY
  have hZP : X \ A ⊆ auxiliaryPrimes B := hZA.trans (hU.trans sdiff_subset)
  have hXP : X ⊆ auxiliaryPrimes B :=
    (mem_powerset.mp (mem_filter.mp hX).1).trans (union_subset hA (hU.trans sdiff_subset))
  have hepos : 0 < (∏ p ∈ A \ (A \ X), p : ℕ) :=
    prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hA ((mem_sdiff.mp hp).1))).pos)
  have her : (0 : ℝ) < (∏ p ∈ A \ (A \ X), p : ℕ) := by exact_mod_cast hepos
  have hzpos : 0 < (∏ p ∈ X \ A, p : ℕ) :=
    prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hZP hp)).pos)
  have hdecomp := retained_addition_product A X
  have hydecomp := retained_addition_product D Y
  let e := (∏ p ∈ A \ (A \ X), p : ℕ)
  let b := (∏ p ∈ D \ (D \ Y), p : ℕ)*(∏ p ∈ Y \ D, p : ℕ)
  let z := (∏ p ∈ X \ A, p : ℕ)
  have heq : e*z = b+j*c := by
    dsimp only [e,b,z]
    rw [← hdecomp,← hydecomp]
    exact hrel
  have hbound : (e*z : ℕ) ≤ 2*b := by
    dsimp only [e,b,z]
    rw [← hdecomp,← hydecomp]
    exact hsize
  have hlo : highAdditionWindow e b ≤ (z : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*e)).mpr
    have hrelr : (b : ℝ) ≤ e*z := by exact_mod_cast (by omega : b ≤ e*z)
    change (b : ℝ) ≤ (z : ℝ)*(2*e)
    nlinarith [show (0 : ℝ) ≤ e*z by positivity]
  have hhi : (z : ℝ) ≤ 4*highAdditionWindow e b := by
    have hr : (e : ℝ)*z ≤ 2*b := by exact_mod_cast hbound
    calc
      _ ≤ (2*(b : ℝ))/(e : ℝ) := (le_div_iff₀ her).mpr (by nlinarith [hr])
      _ = _ := by unfold highAdditionWindow; ring
  have hactive : (b : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
      Real.exp ((B : ℝ)^((k : ℝ)/L-Δ))/4 ≤ highAdditionWindow e b := by
    refine ⟨?_,?_⟩
    · dsimp only [b]
      rwa [← hydecomp]
    · have hl : Real.exp ((B : ℝ)^((k : ℝ)/L-Δ)) ≤ (z : ℝ) := hlarge
      linarith
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [hd] using regular_omission_mem_envelope hk hτ hℓ hAr hUr hX
  · simpa only [hf] using regular_omission_mem_envelope hk hτ hℓ hDr hVr hY
  · exact mem_filter.mpr ⟨mem_powerset.mpr
      ((mem_filter.mp hY).2.2.trans (primePrefix_mono B _ hYV)),hf⟩
  · apply mem_filter.mpr
    refine ⟨?_,hZA⟩
    change X \ A ∈ activeHighAdditionClass B L k τ C Δ A e j b d
    rw [activeHighAdditionClass,ite_eq_left hactive]
    apply mem_filter.mpr
    refine ⟨mem_numericAdditionClass.mpr ⟨hZP,hd,hlo,hhi,c,hc,heq,hcr⟩,
      hZA.trans hU,?_,(mem_filter.mp hX).2.2⟩
    have hdiv : z ∣ ∏ p ∈ X, p := prod_dvd_prod_of_subset _ _ id sdiff_subset
    have hprodpos : 0 < ∏ p ∈ X, p := prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hXP hp)).pos)
    exact (show (z : ℝ) ≤ (∏ p ∈ X, p : ℕ) by exact_mod_cast Nat.le_of_dvd hprodpos hdiv).trans hXsize

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeAlternativeCount.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem largeHighAlternativePairs_count {B L k j d f : ℕ} {τ C Δ : ℝ}
    (A U D V : Finset ℕ) (hk : k ∈ Icc 1 L)
    (hτ : 0 ≤ τ) (hℓ : 0 < auxiliaryLogLength B)
    (hA : A ⊆ auxiliaryPrimes B) (hU : U ⊆ auxiliaryPrimes B \ A)
    (hAr : RegularPrimeSet B L τ C A) (hUr : RegularPrimeSet B L τ C U)
    (hDr : RegularPrimeSet B L τ C D) (hVr : RegularPrimeSet B L τ C V) :
    (largeHighAlternativePairs B L k j d f τ C Δ A U D V).card ≤
      ∑ Oa ∈ omissionEnvelope B L k τ A d,
        ∑ Od ∈ omissionEnvelope B L k τ D f,
          ∑ Y ∈ regularPrefixChoices B L k V f,
            ((activeHighAdditionClass B L k τ C Δ A (∏ p ∈ A \ Oa, p) j
              ((∏ p ∈ D \ Od, p)*(∏ p ∈ Y, p)) d).filter (fun Z => Z ⊆ U)).card := by
  let E := omissionEnvelope B L k τ A d
  let F := omissionEnvelope B L k τ D f
  let P := regularPrefixChoices B L k V f
  let target := E.sigma (fun Oa => F.sigma (fun Od => P.sigma (fun Y =>
    (activeHighAdditionClass B L k τ C Δ A (∏ p ∈ A \ Oa, p) j
      ((∏ p ∈ D \ Od, p)*(∏ p ∈ Y, p)) d).filter (fun Z => Z ⊆ U))))
  let enc : (Finset ℕ × Finset ℕ) → Σ _ : Finset ℕ, Σ _ : Finset ℕ, Σ _ : Finset ℕ, Finset ℕ :=
    fun XY => ⟨A \ XY.1,⟨D \ XY.2,⟨XY.2 \ D,XY.1 \ A⟩⟩⟩
  have hmap (XY : Finset ℕ × Finset ℕ)
      (hXY : XY ∈ largeHighAlternativePairs B L k j d f τ C Δ A U D V) : enc XY ∈ target := by
    have hh := largeHighAlternativePairs_encoding hk hτ hℓ hA hU hAr hUr hDr hVr hXY
    simpa only [target,enc,E,F,P,mem_sigma] using hh
  have hinj : Set.InjOn enc (largeHighAlternativePairs B L k j d f τ C Δ A U D V) := by
    intro XY _ ZW _ he
    have h₁ := congrArg (fun t : Σ _ : Finset ℕ, Σ _ : Finset ℕ, Σ _ : Finset ℕ, Finset ℕ => t.1) he
    have h₂ := congrArg (fun t : Σ _ : Finset ℕ, Σ _ : Finset ℕ, Σ _ : Finset ℕ, Finset ℕ => t.2.1) he
    have h₃ := congrArg (fun t : Σ _ : Finset ℕ, Σ _ : Finset ℕ, Σ _ : Finset ℕ, Finset ℕ => t.2.2.1) he
    have h₄ := congrArg (fun t : Σ _ : Finset ℕ, Σ _ : Finset ℕ, Σ _ : Finset ℕ, Finset ℕ => t.2.2.2) he
    change A \ XY.1 = A \ ZW.1 at h₁
    change D \ XY.2 = D \ ZW.2 at h₂
    change XY.2 \ D = ZW.2 \ D at h₃
    change XY.1 \ A = ZW.1 \ A at h₄
    apply Prod.ext
    · ext p
      have h₁ := Finset.ext_iff.mp h₁ p
      have h₄ := Finset.ext_iff.mp h₄ p
      simp only [Finset.mem_sdiff] at *
      tauto
    · ext p
      have h₂ := Finset.ext_iff.mp h₂ p
      have h₃ := Finset.ext_iff.mp h₃ p
      simp only [Finset.mem_sdiff] at *
      tauto
  have hc := card_le_card_of_injOn enc hmap hinj
  simpa only [target,card_sigma,E,F,P] using hc

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeAlternativeExpectation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def tiltedLargeHighPairCount (B L k j d f : ℕ) (τ C Δ : ℝ)
    (A D V : Finset ℕ) : ℝ :=
  ∑ U ∈ (auxiliaryPrimes B \ A).powerset,
    bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) U *
      if RegularPrimeSet B L τ C U then
        ((largeHighAlternativePairs B L k j d f τ C Δ A U D V).card : ℝ) else 0

theorem tiltedLargeHighPairCount_le_classes {B L k j d f : ℕ} {τ C Δ : ℝ}
    (A D V : Finset ℕ) (hk : k ∈ Icc 1 L)
    (hτ : 0 ≤ τ) (hℓ : 0 < auxiliaryLogLength B)
    (hA : A ⊆ auxiliaryPrimes B)
    (hAr : RegularPrimeSet B L τ C A) (hDr : RegularPrimeSet B L τ C D)
    (hVr : RegularPrimeSet B L τ C V) :
    tiltedLargeHighPairCount B L k j d f τ C Δ A D V ≤
      ∑ Oa ∈ omissionEnvelope B L k τ A d,
        ∑ Od ∈ omissionEnvelope B L k τ D f,
          ∑ Y ∈ regularPrefixChoices B L k V f,
            tiltedRegularSubsetCount B L τ C A
              (activeHighAdditionClass B L k τ C Δ A (∏ p ∈ A \ Oa, p) j
                ((∏ p ∈ D \ Od, p)*(∏ p ∈ Y, p)) d) := by
  let μ := fun U => bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) U
  let E := omissionEnvelope B L k τ A d
  let F := omissionEnvelope B L k τ D f
  let P := regularPrefixChoices B L k V f
  let G := fun Oa Od Y => activeHighAdditionClass B L k τ C Δ A (∏ p ∈ A \ Oa, p) j
    ((∏ p ∈ D \ Od, p)*(∏ p ∈ Y, p)) d
  have hmass (U : Finset ℕ) (hU : U ∈ (auxiliaryPrimes B \ A).powerset) : 0 ≤ μ U := by
    apply bernoulliSubsetMass_nonneg (mem_powerset.mp hU)
    intro p hp
    have hprime := auxiliaryPrimes_prime B p (mem_sdiff.mp hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    constructor
    · apply div_nonneg (by norm_num)
      linarith
    · apply (div_le_one (by linarith : (0 : ℝ) < 2*p-1)).mpr
      linarith
  have hpoint (U : Finset ℕ) (hU : U ∈ (auxiliaryPrimes B \ A).powerset) :
      μ U*(if RegularPrimeSet B L τ C U then
        ((largeHighAlternativePairs B L k j d f τ C Δ A U D V).card : ℝ) else 0) ≤
      ∑ Oa ∈ E, ∑ Od ∈ F, ∑ Y ∈ P,
        μ U*(if RegularPrimeSet B L τ C U then (((G Oa Od Y).filter (fun Z => Z ⊆ U)).card : ℝ) else 0) := by
    by_cases hUr : RegularPrimeSet B L τ C U
    · simp only [hUr,ite_true]
      have hc : ((largeHighAlternativePairs B L k j d f τ C Δ A U D V).card : ℝ) ≤
          ∑ Oa ∈ E, ∑ Od ∈ F, ∑ Y ∈ P, (((G Oa Od Y).filter (fun Z => Z ⊆ U)).card : ℝ) := by
        exact_mod_cast largeHighAlternativePairs_count A U D V hk hτ hℓ hA (mem_powerset.mp hU) hAr hUr hDr hVr
      simpa only [mul_sum] using mul_le_mul_of_nonneg_left hc (hmass U hU)
    · simp [hUr]
  calc
    _ ≤ ∑ U ∈ (auxiliaryPrimes B \ A).powerset,
        ∑ Oa ∈ E, ∑ Od ∈ F, ∑ Y ∈ P,
          μ U*(if RegularPrimeSet B L τ C U then (((G Oa Od Y).filter (fun Z => Z ⊆ U)).card : ℝ) else 0) :=
      sum_le_sum hpoint
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro Oa _
      rw [sum_comm]
      apply sum_congr rfl
      intro Od _
      rw [sum_comm]
      rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LowAlternativePairs.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def largeLowAlternativePairs (B L k j d f : ℕ) (τ C Δ : ℝ)
    (A U D V : Finset ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((regularSmallAlternatives B L k τ C A U).product
    (regularSmallAlternatives B L k τ C D V)).filter (fun XY =>
      (XY.1 \ A).card = d ∧ (XY.2 \ D).card = f ∧
      Real.exp ((B : ℝ)^((k : ℝ)/L-Δ)) ≤ (∏ p ∈ XY.1 \ A, p : ℕ) ∧
      (∏ p ∈ XY.2, p : ℕ) ≤ 2*(∏ p ∈ XY.1, p : ℕ) ∧
      ((∏ p ∈ XY.1, p : ℕ) : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
      ((∏ p ∈ XY.2, p : ℕ) : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
      ∃ c : ℕ, 0 < c ∧ (∏ p ∈ XY.1, p)+j*c = (∏ p ∈ XY.2, p) ∧
        RegularPrimeSet B L τ C (coefficientPrimeSet B c))


theorem largeLowAlternativePairs_encoding {B L k j d f : ℕ} {τ C Δ : ℝ}
    {A U D V X Y : Finset ℕ} (hk : k ∈ Icc 1 L)
    (hτ : 0 ≤ τ) (hℓ : 0 < auxiliaryLogLength B)
    (hA : A ⊆ auxiliaryPrimes B) (hU : U ⊆ auxiliaryPrimes B \ A)
    (hAr : RegularPrimeSet B L τ C A) (hUr : RegularPrimeSet B L τ C U)
    (hDr : RegularPrimeSet B L τ C D) (hVr : RegularPrimeSet B L τ C V)
    (hXY : (X,Y) ∈ largeLowAlternativePairs B L k j d f τ C Δ A U D V) :
    A \ X ∈ omissionEnvelope B L k τ A d ∧
    D \ Y ∈ omissionEnvelope B L k τ D f ∧
    Y \ D ∈ regularPrefixChoices B L k V f ∧
    X \ A ∈ (activeLowAdditionClass B L k τ C Δ A
      (∏ p ∈ A \ (A \ X), p) j
      ((∏ p ∈ D \ (D \ Y), p)*(∏ p ∈ Y \ D, p)) d).filter (fun Z => Z ⊆ U) := by
  obtain ⟨hXY,hd,hf,hlarge,hsize,hXsize,hYsize,c,hc,hrel,hcr⟩ := mem_filter.mp hXY
  obtain ⟨hX,hY⟩ := mem_product.mp hXY
  have hZA := alternative_additions_subset_remainder hX
  have hYV := alternative_additions_subset_remainder hY
  have hZP : X \ A ⊆ auxiliaryPrimes B := hZA.trans (hU.trans sdiff_subset)
  have hXP : X ⊆ auxiliaryPrimes B :=
    (mem_powerset.mp (mem_filter.mp hX).1).trans (union_subset hA (hU.trans sdiff_subset))
  have hepos : 0 < (∏ p ∈ A \ (A \ X), p : ℕ) :=
    prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hA ((mem_sdiff.mp hp).1))).pos)
  have her : (0 : ℝ) < (∏ p ∈ A \ (A \ X), p : ℕ) := by exact_mod_cast hepos
  have hzpos : 0 < (∏ p ∈ X \ A, p : ℕ) :=
    prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hZP hp)).pos)
  have hdecomp := retained_addition_product A X
  have hydecomp := retained_addition_product D Y
  let e := (∏ p ∈ A \ (A \ X), p : ℕ)
  let b := (∏ p ∈ D \ (D \ Y), p : ℕ)*(∏ p ∈ Y \ D, p : ℕ)
  let z := (∏ p ∈ X \ A, p : ℕ)
  have heq : e*z+j*c = b := by
    dsimp only [e,b,z]
    rw [← hdecomp,← hydecomp]
    exact hrel
  have hbound : b ≤ 2*(e*z : ℕ) := by
    dsimp only [e,b,z]
    rw [← hdecomp,← hydecomp]
    exact hsize
  have hlo : highAdditionWindow e b ≤ (z : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*e)).mpr
    have hr : (b : ℝ) ≤ 2*((e : ℝ)*z) := by exact_mod_cast hbound
    change (b : ℝ) ≤ (z : ℝ)*(2*e)
    nlinarith
  have hhi : (z : ℝ) ≤ 4*highAdditionWindow e b := by
    have hr : (e : ℝ)*z ≤ b := by exact_mod_cast (by omega : e*z ≤ b)
    calc
      _ ≤ (2*(b : ℝ))/(e : ℝ) := (le_div_iff₀ her).mpr (by nlinarith [hr, show (0 : ℝ) ≤ b from Nat.cast_nonneg b])
      _ = _ := by unfold highAdditionWindow; ring
  have hactive : (b : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
      Real.exp ((B : ℝ)^((k : ℝ)/L-Δ))/4 ≤ highAdditionWindow e b := by
    refine ⟨?_,?_⟩
    · dsimp only [b]
      rwa [← hydecomp]
    · have hl : Real.exp ((B : ℝ)^((k : ℝ)/L-Δ)) ≤ (z : ℝ) := hlarge
      linarith
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [hd] using regular_omission_mem_envelope hk hτ hℓ hAr hUr hX
  · simpa only [hf] using regular_omission_mem_envelope hk hτ hℓ hDr hVr hY
  · exact mem_filter.mpr ⟨mem_powerset.mpr
      ((mem_filter.mp hY).2.2.trans (primePrefix_mono B _ hYV)),hf⟩
  · apply mem_filter.mpr
    refine ⟨?_,hZA⟩
    change X \ A ∈ activeLowAdditionClass B L k τ C Δ A e j b d
    rw [activeLowAdditionClass,ite_eq_left hactive]
    apply mem_filter.mpr
    refine ⟨mem_lowNumericAdditionClass.mpr ⟨hZP,hd,hlo,hhi,c,hc,heq,hcr⟩,
      hZA.trans hU,?_,(mem_filter.mp hX).2.2⟩
    have hdiv : z ∣ ∏ p ∈ X, p := prod_dvd_prod_of_subset _ _ id sdiff_subset
    have hprodpos : 0 < ∏ p ∈ X, p := prod_pos (fun p hp => (auxiliaryPrimes_prime B p (hXP hp)).pos)
    exact (show (z : ℝ) ≤ (∏ p ∈ X, p : ℕ) by exact_mod_cast Nat.le_of_dvd hprodpos hdiv).trans hXsize

end JointDickman

end OAI

end
