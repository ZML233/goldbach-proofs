import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseFeatureBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.KernelDifferenceMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphCoefficientReindex
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueNormalization
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SamplingComparisonLimit

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CandidateThirdSiteProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs

open Classical in
abbrev OtherCandidateSite {M : ℕ} (e : BlockCandidateIndex M) :=
  {s : Fin M // s ≠ e.1.1 ∧ s ≠ e.1.2}

open Classical in
theorem finiteProbability_eq_indicator_mean {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (E : Ω → Prop) :
    finiteProbability w E = finiteExpectation w (fun x => if E x then 1 else 0) := by
  simp only [finiteProbability,finiteExpectation,mul_ite,mul_one,mul_zero]

open Classical in
theorem independent_available_probability {B n : ℕ} {X : ℝ} (hX : 0 < X) (hn : X ≤ n) :
    finiteProbability (independentPrimeSetMass B) (fun R => PrimeProductAvailable n R.val) ≤ 1/X := by
  have hh := independent_site_large_available_le (auxiliaryPrimes B) (auxiliaryPrimes_prime B) hX hn
  have he : finiteProbability (independentPrimeSetMass B) (fun R => PrimeProductAvailable n R.val) =
      ∑ S ∈ (auxiliaryPrimes B).powerset, if PrimeProductAvailable n S then
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S else 0 := by
    exact sum_coe_sort (auxiliaryPrimes B).powerset (fun S =>
      if PrimeProductAvailable n S then bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S else 0)
  exact he.trans_le hh

open Classical in

theorem candidate_third_site_probability {B L T H M : ℕ} {τ C : ℝ}
    (hT : 0 < T) {e : BlockCandidateIndex M}
    (he : BlockCandidateAdmissible B L T H τ C e) :
    finiteProbability (siteProductMass (fun _ : OtherCandidateSite e => independentPrimeSetMass B))
      (fun S => ∃ s : OtherCandidateSite e,
        T*candidateQuotient e ≤ (candidateSiteValue e s.val).natAbs ∧
        PrimeProductAvailable (candidateSiteValue e s.val).natAbs (S s).val) ≤
      (M : ℝ)/((T : ℝ)*candidateQuotient e) := by
  let w := siteProductMass (fun _ : OtherCandidateSite e => independentPrimeSetMass B)
  let X : ℝ := (T : ℝ)*candidateQuotient e
  have hX : 0 < X := mul_pos (by exact_mod_cast hT) (by exact_mod_cast he.2.2.2.1)
  have hs (s : OtherCandidateSite e) : finiteProbability w
      (fun S => T*candidateQuotient e ≤ (candidateSiteValue e s.val).natAbs ∧
        PrimeProductAvailable (candidateSiteValue e s.val).natAbs (S s).val) ≤ 1/X := by
    by_cases hn : T*candidateQuotient e ≤ (candidateSiteValue e s.val).natAbs
    · simp only [hn,true_and]
      rw [finiteProbability_eq_indicator_mean]
      have hcoord := siteProduct_expectation_coordinate
        (fun _ : OtherCandidateSite e => independentPrimeSetMass B)
        (fun _ => independentPrimeSetMass_sum B) s
        (fun R : (auxiliaryPrimes B).powerset =>
          if PrimeProductAvailable (candidateSiteValue e s.val).natAbs R.val then (1 : ℝ) else 0)
      change finiteExpectation (siteProductMass (fun _ : OtherCandidateSite e => independentPrimeSetMass B))
        (fun S => if PrimeProductAvailable (candidateSiteValue e s.val).natAbs (S s).val then 1 else 0) ≤ _
      rw [hcoord,← finiteProbability_eq_indicator_mean]
      exact independent_available_probability hX (by dsimp [X]; exact_mod_cast hn)
    · simp only [hn,false_and,finiteProbability,ite_false,sum_const_zero]
      exact one_div_nonneg.mpr hX.le
  calc
    _ ≤ ∑ s : OtherCandidateSite e, finiteProbability w
        (fun S => T*candidateQuotient e ≤ (candidateSiteValue e s.val).natAbs ∧
          PrimeProductAvailable (candidateSiteValue e s.val).natAbs (S s).val) :=
      finiteProbability_union_le w
        (siteProductMass_nonneg _ (fun _ => independentPrimeSetMass_nonneg B)) _
    _ ≤ ∑ _s : OtherCandidateSite e, 1/X := sum_le_sum (fun s _ => hs s)
    _ = (Fintype.card (OtherCandidateSite e) : ℝ)/X := by simp [div_eq_mul_inv]
    _ ≤ (M : ℝ)/X := div_le_div_of_nonneg_right
      (by exact_mod_cast (show Fintype.card (OtherCandidateSite e) ≤ M from by
        simpa only [Fintype.card_fin] using
          Fintype.card_subtype_le (fun s : Fin M => s ≠ e.1.1 ∧ s ≠ e.1.2))) hX.le
    _ = _ := rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SitePartitionProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs

open Classical in
theorem siteProduct_probability_of_conditional_bound
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (p : ι → Ω → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (hpone : ∀ i, ∑ x, p i x = 1) (I : Finset ι)
    (E : (ι → Ω) → Prop) {K : ℝ}
    (hK : ∀ a : I → Ω,
      finiteProbability (siteProductMass (fun i : {i : ι // i ∉ I} => p i.val))
        (fun b => E (mergeSitePartition I a b)) ≤ K) :
    finiteProbability (siteProductMass p) E ≤ K := by
  rw [finiteProbability_eq_indicator_mean, siteProduct_partition p I]
  calc
    _ ≤ finiteExpectation (siteProductMass (fun i : I => p i.val)) (fun _ => K) := by
      apply finiteExpectation_mono _
        (siteProductMass_nonneg (fun i : I => p i.val) (fun i => hp i.val))
      intro a
      simpa only [← finiteProbability_eq_indicator_mean] using hK a
    _ = K := finiteExpectation_const _
      (siteProductMass_sum (fun i : I => p i.val) (fun i => hpone i.val)) K

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/GeometricCoarseKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap

noncomputable def endpointSpatialWeight (m B : ℕ) (t β : ℝ) (d : ℤ → ℝ)
    (w₁ w₂ w : ℝ → ℝ) (k : ℤ) (i j : Fin (channelFineCount m B)) : ℝ :=
  let zi := Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/Real.exp ((k : ℝ)*t)
  let zj := Real.exp ((B : ℝ)*channelLower (channelFineCount m B) j)/Real.exp ((k : ℝ)*t)
  d k*w₁ zi*w₂ zj*w (β*zi-β*zj)

theorem endpointSpatialWeight_bound (m B : ℕ) (t β : ℝ) (S : Finset ℤ)
    (d : ℤ → ℝ) (w₁ w₂ w : ℝ → ℝ) {D M₁ M₂ M : ℝ}
    (hD : 0 ≤ D) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hd : ∀ k ∈ S, |d k| ≤ D) (hw₁ : ∀ x, |w₁ x| ≤ M₁)
    (hw₂ : ∀ x, |w₂ x| ≤ M₂) (hw : ∀ x, |w x| ≤ M) :
    ∀ k ∈ S, ∀ i j, |endpointSpatialWeight m B t β d w₁ w₂ w k i j| ≤ D*M₁*M₂*M := by
  intro k hk i j
  unfold endpointSpatialWeight
  simp only [abs_mul]
  exact mul_le_mul (mul_le_mul (mul_le_mul (hd k hk) (hw₁ _) (abs_nonneg _) hD)
    (hw₂ _) (abs_nonneg _) (mul_nonneg hD hM₁)) (hw _) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hD hM₁) hM₂)

theorem geometricWindowKernel_bilinear (m B : ℕ) (t L U : ℝ) (S : Finset ℤ)
    (u v : Fin (channelFineCount m B) → ℝ)
    (V : ℤ → Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ) :
    cellMassBilinear m B u v (geometricWindowKernel m B t L U S V) =
      (B : ℝ)*∑ k ∈ S, ∑ i ∈ geometricHistogramWindow m B t L U k,
        ∑ j ∈ geometricHistogramWindow m B t L U k, u i*v j*V k i j := by
  classical
  unfold cellMassBilinear geometricWindowKernel
  simp_rw [mul_sum]
  have hterm (i j : Fin (channelFineCount m B)) (k : ℤ) :
      u i*v j*((B : ℝ)*(if i ∈ geometricHistogramWindow m B t L U k ∧
        j ∈ geometricHistogramWindow m B t L U k then V k i j else 0)) =
      (B : ℝ)*(if i ∈ geometricHistogramWindow m B t L U k ∧
        j ∈ geometricHistogramWindow m B t L U k then u i*v j*V k i j else 0) := by
    split_ifs <;> ring
  simp_rw [hterm]
  have hrestrict (k : ℤ) :
      (∑ i : Fin (channelFineCount m B), ∑ j : Fin (channelFineCount m B),
        (B : ℝ)*(if i ∈ geometricHistogramWindow m B t L U k ∧
          j ∈ geometricHistogramWindow m B t L U k then u i*v j*V k i j else 0)) =
      ∑ i ∈ geometricHistogramWindow m B t L U k,
        ∑ j ∈ geometricHistogramWindow m B t L U k, (B : ℝ)*(u i*v j*V k i j) := by
    have hinner (i : Fin (channelFineCount m B)) :
        (∑ j : Fin (channelFineCount m B),
          (B : ℝ)*(if i ∈ geometricHistogramWindow m B t L U k ∧
            j ∈ geometricHistogramWindow m B t L U k then u i*v j*V k i j else 0)) =
        if i ∈ geometricHistogramWindow m B t L U k then
          ∑ j ∈ geometricHistogramWindow m B t L U k, (B : ℝ)*(u i*v j*V k i j) else 0 := by
      by_cases hi : i ∈ geometricHistogramWindow m B t L U k
      · simp only [hi,true_and,ite_true,mul_ite,mul_zero]
        rw [← sum_filter]
        simp
      · simp [hi]
    simp_rw [hinner]
    rw [← sum_filter]
    simp
  calc
    _ = ∑ i : Fin (channelFineCount m B), ∑ k ∈ S,
        ∑ j : Fin (channelFineCount m B), (B : ℝ)*(if i ∈ geometricHistogramWindow m B t L U k ∧
          j ∈ geometricHistogramWindow m B t L U k then u i*v j*V k i j else 0) := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = ∑ k ∈ S, ∑ i : Fin (channelFineCount m B),
        ∑ j : Fin (channelFineCount m B), (B : ℝ)*(if i ∈ geometricHistogramWindow m B t L U k ∧
          j ∈ geometricHistogramWindow m B t L U k then u i*v j*V k i j else 0) := sum_comm
    _ = _ := sum_congr rfl (fun k _ => hrestrict k)

theorem sampledLogKernel_real (m B : ℕ)
    (J : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (a b x y : Fin (channelFineCount m B) → ℝ) (w : 𝓢(ℝ,ℝ)) :
    sampledLogKernel m B J J g h (fun i => (a i : ℂ)) (fun j => (b j : ℂ)) x y w =
      ((∑ i ∈ J, ∑ j ∈ J, logCellSignedMass m B g i*logCellSignedMass m B h j*
        (a i*b j*w (x i-y j)) : ℝ) : ℂ) := by
  unfold sampledLogKernel
  push_cast
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem geometricSpatialKernel_coarse
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {ε t L U D M₁ M₂ M : ℝ} (hε : 0 < ε) (ht : 0 < t) (hLU : L ≤ U)
    (hD : 0 ≤ D) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₀ : 0 ≤ M)
    (w₁ w₂ w : ℝ → ℝ) (hw₁ : ∀ x, |w₁ x| ≤ M₁)
    (hw₂ : ∀ x, |w₂ x| ≤ M₂) (hw : ∀ x, |w x| ≤ M) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ B : ℕ in atTop, ∀ S : Finset ℤ, ∀ β : ℝ,
      ∀ d : ℤ → ℝ, (∀ k ∈ S, |d k| ≤ D) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let K := geometricWindowKernel m B t L U S (endpointSpatialWeight m B t β d w₁ w₂ w)
      |cellMassBilinear m B (logCellSignedMass m B g) (logCellSignedMass m B h) K-
        cellMassBilinear m B (coarseLogMass m B g) (coarseLogMass m B h) K| ≤
        2*(((1+U-L)/t+1)*(D*M₁*M₂*M))*(U-L+2)*ε := by
  obtain ⟨m,hm,he⟩ := logMassBilinear_coarse_band hSD hSW hM hMP hε
  refine ⟨m,hm,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with B heB hB
  intro S β d hd g h hg hh
  dsimp only
  have hV := endpointSpatialWeight_bound m B t β S d w₁ w₂ w hD hM₁ hM₂ hd hw₁ hw₂ hw
  have hbound := geometricWindowKernel_bounds hm hB ht hLU
    (show 0 ≤ D*M₁*M₂*M by positivity) S _ hV
  have hwidth : 0 ≤ 1+U-L := by linarith
  have hover : 0 ≤ ((1+U-L)/t+1)*(D*M₁*M₂*M) := by positivity
  have hs := heB g h hg hh _ (U-L+1) (((1+U-L)/t+1)*(D*M₁*M₂*M))
    (by linarith) hover hbound.1 hbound.2
  exact hs.trans_eq (by congr 1; ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/GeometricKernelIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open scoped SchwartzMap

noncomputable def sampledEndpointLogKernel (m B : ℕ)
    (J : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ : ℝ → ℝ)
    (N β : ℝ) (w : 𝓢(ℝ,ℝ)) : ℂ :=
  sampledLogKernel m B J J g h
    (fun i => (w₁ (Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/N) : ℂ))
    (fun i => (w₂ (Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/N) : ℂ))
    (fun i => β*(Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/N))
    (fun i => β*(Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/N)) w

theorem geometric_sampled_kernel_identity (m B : ℕ) (t L U β : ℝ)
    (S : Finset ℤ) (d : ℤ → ℝ) (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) :
    (B : ℂ)*(∑ k ∈ S, (d k : ℂ)*sampledEndpointLogKernel m B
      (geometricHistogramWindow m B t L U k) g h w₁ w₂ (Real.exp ((k : ℝ)*t)) β w) =
    (cellMassBilinear m B (logCellSignedMass m B g) (logCellSignedMass m B h)
      (geometricWindowKernel m B t L U S (endpointSpatialWeight m B t β d w₁ w₂ w)) : ℂ) := by
  rw [geometricWindowKernel_bilinear]
  push_cast
  congr 1
  apply sum_congr rfl
  intro k _
  unfold sampledEndpointLogKernel
  rw [sampledLogKernel_real]
  push_cast
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold endpointSpatialWeight
  push_cast
  ring

theorem sampledEndpointKernel_singularSeries_error
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {m B j Q : ℕ} [NeZero j] (hm : 0 < m) (hB : 0 < B)
    (hcut : j*Q ≤ auxiliaryCutoff B)
    (J : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ : ℝ → ℝ)
    (N β : ℝ) (w : 𝓢(ℝ,ℝ)) :
    ‖sampledEndpointKernel m B j Q J g h w₁ w₂ N β w-
      (singularSeries j : ℂ)*sampledEndpointLogKernel m B J g h w₁ w₂ N β w‖ ≤
      ((j : ℝ)/j.totient)*singularSeriesTail (Q+1)*
        ‖sampledEndpointLogKernel m B J g h w₁ w₂ N β w‖ :=
  sampledMajorKernel_singularSeries_error hMP hm hB hcut J J g h _ _ _ _ w

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/FrozenHistogramError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap

theorem frozen_histogram_error_vanishing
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
    (hwd₁ : ∀ x, |w₁' x| ≤ D₁) (hwd₂ : ∀ x, |w₂' x| ≤ D₂) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      ∀ T : ℝ, 0 ≤ T → η*T ≤ j → ∀ S : Finset ℤ,
      ∀ X : ℤ → ℝ, (∀ k ∈ S, (9/10 : ℝ)*B ≤ Real.log (X k)) →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      T*‖retainedErrorSum B j Q (fun q => weightedGeometricDenominatorError m B j q
        a b t (T/j) S (fun k => (coefficientDensity c H B (Real.log (X k)/B) : ℂ))
        g h w₁ w₂ w)‖ ≤ ε B := by
  obtain ⟨D,L,hD,_,hbound⟩ := coefficientDensity_bounded_lipschitz hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) H
  obtain ⟨ε,hε,he⟩ := weighted_geometric_retained_error_vanishing hSD hSW hM hMP
    ha hab ht hη w₁ w₂ w₁' w₂' w hM₁ hM₂ hD₁ hD₂ hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂ hD
  refine ⟨ε,hε,?_⟩
  intro m hm
  filter_upwards [he m hm,hbound,eventually_ge_atTop 1] with B heB hb hB
  intro j _ Q hQ hscale T hT hlag S X hX g h hg hh
  apply heB j Q hQ hscale T hT hlag S
    (fun k => (coefficientDensity c H B (Real.log (X k)/B) : ℂ)) ?_ g h hg hh
  intro k hk
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply hb.1
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  apply (le_div_iff₀ hB0).mpr
  nlinarith [hX k hk]

end JointDickman

end OAI

end
