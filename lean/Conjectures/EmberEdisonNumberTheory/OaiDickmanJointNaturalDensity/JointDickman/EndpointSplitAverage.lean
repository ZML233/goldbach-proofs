import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PolylogPrimeHyperbola
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointFullArcLaw
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PositiveArithmeticGraph
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsequencePositiveEnergy
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ColumnResponseMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticSplitWeights
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RemainderFailureWeight

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CoarseKernelComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter

noncomputable def coarseGroupAverage {D R : Type*} [Fintype R]
    (u : D × R → ℝ) (a : D × R) : ℝ := finiteResidueAverage (fun r => u (a.1,r))

theorem finiteResidueAverage_square_le {R : Type*} [Fintype R] [Nonempty R]
    (f : R → ℝ) :
    (Fintype.card R : ℝ)*finiteResidueAverage f^2 ≤ ∑ r, f r^2 := by
  have hn : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : R => (1 : ℝ)) f
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  have he : (Fintype.card R : ℝ)*finiteResidueAverage f^2 =
      (∑ r, f r)^2/(Fintype.card R : ℝ) := by
    unfold finiteResidueAverage
    field_simp
  rw [he]
  exact (div_le_iff₀ hn).mpr (by simpa only [mul_comm] using hh)

theorem coarseGroupAverage_energy {D R : Type*} [Fintype D] [Fintype R] [Nonempty R]
    (u : D × R → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑ a : D × R, δ*coarseGroupAverage u a^2) ≤ ∑ a : D × R, δ*u a^2 := by
  simp only [Fintype.sum_prod_type,coarseGroupAverage]
  apply sum_le_sum
  intro d _
  have hh := mul_le_mul_of_nonneg_left (finiteResidueAverage_square_le (fun r => u (d,r))) hδ
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_sum,mul_assoc,mul_left_comm] using hh

theorem fullPrimeMass_unit_energy (B : ℕ)
    (g : (auxiliaryPrimes B → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (∑ x, fullPrimeMass (auxiliaryPrimes B) x*g x^2) ≤ 1 := by
  calc
    _ ≤ ∑ x, fullPrimeMass (auxiliaryPrimes B) x*1 := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (show g x^2 ≤ 1 by have hx := abs_le.mp (hg x); nlinarith)
        (fullPrimeMass_nonneg _ (auxiliaryPrimes_prime B) x)
    _ = 1 := by simpa only [mul_one,fullPrimeMass] using
      bernoulliSiteMass_sum (fun p : auxiliaryPrimes B => 1/(p.val : ℝ))


theorem groupedManuscriptChannel_bilinear_coarse
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ B : ℕ in atTop,
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      ∀ K : (Fin m × Fin (channelBlockCount m B)) →
        (Fin m × Fin (channelBlockCount m B)) → ℝ,
      ∀ A : ℝ, 0 ≤ A →
      (∀ a, (∑ b, channelMesh (channelFineCount m B)*|K a b|) ≤ A) →
      (∀ b, (∑ a, channelMesh (channelFineCount m B)*|K a b|) ≤ A) →
      |finiteKernelBilinear (fun _ => channelMesh (channelFineCount m B)) K
          (groupedManuscriptChannel m B g) (groupedManuscriptChannel m B h)-
        finiteKernelBilinear (fun _ => channelMesh (channelFineCount m B)) K
          (coarseGroupAverage (groupedManuscriptChannel m B g))
          (coarseGroupAverage (groupedManuscriptChannel m B h))| ≤ A*ε := by
  obtain ⟨C,hC,hbound⟩ := groupedManuscriptChannel_square_bound hSD hSW hM hMP
  let η := (ε/(2*Real.sqrt C))^2
  have hroot : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hη : 0 < η := sq_pos_of_pos (div_pos hε (mul_pos (by norm_num) hroot))
  obtain ⟨m,hm,hcoarse⟩ := groupedManuscriptChannel_coarse_compactness hSD hSW hM hMP hη
  refine ⟨m,hm,?_⟩
  filter_upwards [hcoarse,hbound m hm,eventually_gt_atTop 0] with B he hb hB
  have hk : 0 < channelBlockCount m B := by
    have hp := channelFineCount_pos hm hB
    change 0 < m*channelBlockCount m B at hp
    exact Nat.pos_of_ne_zero (by intro he; simp [he] at hp)
  let : NeZero (channelBlockCount m B) := ⟨hk.ne'⟩
  intro g h hg hh K A hA hrow hcol
  have hδ := (channelMesh_pos (channelFineCount_pos hm hB)).le
  have hge := (he g).trans (mul_le_of_le_one_right hη.le (fullPrimeMass_unit_energy B g hg))
  have hhe := (he h).trans (mul_le_of_le_one_right hη.le (fullPrimeMass_unit_energy B h hh))
  have hgn := (hb g).trans (mul_le_of_le_one_right hC.le (fullPrimeMass_unit_energy B g hg))
  have hhn := (hb h).trans (mul_le_of_le_one_right hC.le (fullPrimeMass_unit_energy B h hh))
  have hgcn := (coarseGroupAverage_energy (groupedManuscriptChannel m B g) hδ).trans hgn
  have hs := finiteKernelBilinear_stability (fun _ => channelMesh (channelFineCount m B))
    K (fun _ => hδ) hA hrow hcol (groupedManuscriptChannel m B g)
    (groupedManuscriptChannel m B h) (coarseGroupAverage (groupedManuscriptChannel m B g))
    (coarseGroupAverage (groupedManuscriptChannel m B h)) hge hhe hgcn hhn
  have hηroot : Real.sqrt η = ε/(2*Real.sqrt C) :=
    Real.sqrt_sq (div_nonneg hε.le (by positivity))
  have hconst : Real.sqrt η*Real.sqrt C+Real.sqrt C*Real.sqrt η = ε := by
    rw [hηroot]
    field_simp
    ring
  exact hs.trans_eq (by rw [hconst])

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/HistogramFourierRegularity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap

theorem manuscriptFourier_frequency_continuous (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → ℝ → ℂ)
    (hF : ∀ x, Continuous (fun ξ => F ξ x)) (r : ZMod q) :
    Continuous (fun ξ => manuscriptFourier m B q J g (F ξ) r) := by
  classical
  unfold manuscriptFourier unitResidueFourier manuscriptCellSum
  apply continuous_finsetSum
  intro s _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro n _
  split_ifs
  · exact continuous_const.mul (hF _)
  · exact continuous_const

theorem sampledProjectedFourier_frequency_continuous (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → Fin (channelFineCount m B) → ℂ)
    (hF : ∀ i, Continuous (fun ξ => F ξ i)) (r : ZMod q) :
    Continuous (fun ξ => sampledProjectedFourier m B q J g (F ξ) r) := by
  simp_rw [sampledProjectedFourier_eq]
  apply continuous_const.mul
  unfold sampledProjectedValue
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (hF i)

theorem norm_le_sqrt_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℂ) (i : ι)
    {C : ℝ} (hC : 0 ≤ C) (hs : ∑ j, ‖f j‖^2 ≤ C) : ‖f i‖ ≤ Real.sqrt C := by
  have hle : ‖f i‖^2 ≤ C :=
    (single_le_sum (fun j _ => sq_nonneg ‖f j‖) (mem_univ i)).trans hs
  nlinarith [Real.sq_sqrt hC,Real.sqrt_nonneg C,norm_nonneg (f i)]

theorem manuscriptFourier_norm_le {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (F : ℝ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ i ∈ J, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F x‖ ≤ M) (r : ZMod q) :
    ‖manuscriptFourier m B q J g F r‖ ≤ Real.sqrt (manuscriptAmplitudeEnergy m B q J*M^2) := by
  apply norm_le_sqrt_sum_sq _ r (mul_nonneg (manuscriptAmplitudeEnergy_nonneg hm hB J) (sq_nonneg M))
  exact (manuscript_amplitude_fourier_bounds hm hB J g hg F hM hF).1.trans_eq
    (by unfold manuscriptAmplitudeEnergy; ring)

theorem sampledProjectedFourier_norm_le {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (F : Fin (channelFineCount m B) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ i ∈ J, ‖F i‖ ≤ M) (r : ZMod q) :
    ‖sampledProjectedFourier m B q J g F r‖ ≤ Real.sqrt (manuscriptAmplitudeEnergy m B q J*M^2) :=
  norm_le_sqrt_sum_sq _ r (mul_nonneg (manuscriptAmplitudeEnergy_nonneg hm hB J) (sq_nonneg M))
    (sampledProjectedFourier_square_le hm hB J g hg F hM hF)

theorem schwartz_bounded_product_integrable (w : 𝓢(ℝ,ℝ)) (F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G) {M N : ℝ}
    (hM : ∀ ξ, ‖F ξ‖ ≤ M) (hN : ∀ ξ, ‖G ξ‖ ≤ N) (hMN : 0 ≤ M) :
    Integrable (fun ξ => testFourierTransform w ξ*(F ξ*G ξ)) :=
  (schwartz_testFourier_integrable w).mul_bdd (hF.mul hG).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ξ => by
      rw [norm_mul]
      exact mul_le_mul (hM ξ) (hN ξ) (norm_nonneg _) hMN))

theorem logOscillatoryTest_continuous_frequency (w : ℝ → ℝ) (B N β x : ℝ) :
    Continuous (fun ξ => logOscillatoryTest w B N (β*ξ) x) := by
  unfold logOscillatoryTest oscillatoryTest
  exact continuous_const.mul (continuous_additivePhase.comp
    ((continuous_const.mul continuous_id).mul continuous_const))

theorem logarithmic_histogram_integrals {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1)
    (w₁ w₂ : ℝ → ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hw₁ : ∀ x, |w₁ x| ≤ M₁) (hw₂ : ∀ x, |w₂ x| ≤ M₂)
    (N β : ℝ) (w : 𝓢(ℝ,ℝ)) (r : ZMod q) :
    let F := fun ξ => logOscillatoryTest w₁ B N (β*ξ)
    let G := fun ξ => logOscillatoryTest w₂ B N (-β*ξ)
    Integrable (fun ξ => testFourierTransform w ξ*
      (manuscriptFourier m B q J g (F ξ) r*manuscriptFourier m B q J h (G ξ) (-r))) ∧
    Integrable (fun ξ => testFourierTransform w ξ*
      (sampledProjectedFourier m B q J g (fun i => F ξ (channelLower (channelFineCount m B) i)) r*
        sampledProjectedFourier m B q J h (fun i => G ξ (channelLower (channelFineCount m B) i)) (-r))) := by
  dsimp only
  have hF (ξ x : ℝ) : ‖logOscillatoryTest w₁ B N (β*ξ) x‖ ≤ M₁ := by
    rw [logOscillatoryTest_norm]
    exact hw₁ _
  have hG (ξ x : ℝ) : ‖logOscillatoryTest w₂ B N (-β*ξ) x‖ ≤ M₂ := by
    rw [logOscillatoryTest_norm]
    exact hw₂ _
  constructor
  · refine schwartz_bounded_product_integrable
      (w := w) (M := Real.sqrt (manuscriptAmplitudeEnergy m B q J*M₁^2))
      (N := Real.sqrt (manuscriptAmplitudeEnergy m B q J*M₂^2)) _ _ ?_ ?_ ?_ ?_ ?_
    · exact manuscriptFourier_frequency_continuous m B q J g _
        (fun x => logOscillatoryTest_continuous_frequency _ _ _ _ x) _
    · exact manuscriptFourier_frequency_continuous m B q J h _
        (fun x => logOscillatoryTest_continuous_frequency _ _ _ _ x) _
    · intro ξ
      exact manuscriptFourier_norm_le hm hB J g hg _ hM₁ (fun _ _ x _ => hF ξ x) r
    · intro ξ
      exact manuscriptFourier_norm_le hm hB J h hh _ hM₂ (fun _ _ x _ => hG ξ x) (-r)
    · positivity
  · refine schwartz_bounded_product_integrable
      (w := w) (M := Real.sqrt (manuscriptAmplitudeEnergy m B q J*M₁^2))
      (N := Real.sqrt (manuscriptAmplitudeEnergy m B q J*M₂^2)) _ _ ?_ ?_ ?_ ?_ ?_
    · exact sampledProjectedFourier_frequency_continuous m B q J g _
        (fun i => logOscillatoryTest_continuous_frequency _ _ _ _ _) _
    · exact sampledProjectedFourier_frequency_continuous m B q J h _
        (fun i => logOscillatoryTest_continuous_frequency _ _ _ _ _) _
    · intro ξ
      exact sampledProjectedFourier_norm_le hm hB J g hg _ hM₁ (fun i _ => hF ξ _) r
    · intro ξ
      exact sampledProjectedFourier_norm_le hm hB J h hh _ hM₂ (fun i _ => hG ξ _) (-r)
    · positivity

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CandidateRootKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open PublishedInputs
open scoped Topology


noncomputable def candidateRootWeight {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
    (e : BlockCandidateIndex M) (R : Finset ℕ) : ℝ :=
  (regularCoefficientWeight B L τ C (candidateLow e) *
    regularResidueWeight B L τ C (S e.1.1 \ e.2.1) *
    (regularCoefficientWeight B L τ C (candidateHigh e) *
      regularResidueWeight B L τ C (S e.1.2 \ e.2.2)) *
    (regularCoefficientWeight B L τ C (candidateQuotient e) *
      regularResidueWeight B L τ C R))/(B : ℝ) * χ e

noncomputable def independentPrimeSetMass (B : ℕ) (R : (auxiliaryPrimes B).powerset) : ℝ :=
  bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R.val

theorem independentPrimeSetMass_nonneg (B : ℕ) (R : (auxiliaryPrimes B).powerset) :
    0 ≤ independentPrimeSetMass B R := by
  apply bernoulliSubsetMass_nonneg (mem_powerset.mp R.property)
  intro p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).one_le
  exact ⟨by positivity, (div_le_one (by linarith : (0 : ℝ) < p)).mpr hp1⟩

theorem independentPrimeSetMass_sum (B : ℕ) : (∑ R, independentPrimeSetMass B R) = 1 := by
  exact (sum_coe_sort _ _).trans (bernoulliSubsetMass_sum _ _)

theorem candidateRootWeight_nonneg {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
    (hχ : ∀ e, 0 ≤ χ e) (e : BlockCandidateIndex M) (R : Finset ℕ) :
    0 ≤ candidateRootWeight B L τ C S χ e R := by
  unfold candidateRootWeight
  exact mul_nonneg (div_nonneg
    (mul_nonneg
      (mul_nonneg (mul_nonneg (regularCoefficientWeight_nonneg _ _ _ _ _)
        (regularResidueWeight_nonneg _ _ _ _ _))
        (mul_nonneg (regularCoefficientWeight_nonneg _ _ _ _ _)
          (regularResidueWeight_nonneg _ _ _ _ _)))
      (mul_nonneg (regularCoefficientWeight_nonneg _ _ _ _ _)
        (regularResidueWeight_nonneg _ _ _ _ _))) (Nat.cast_nonneg B)) (hχ e)

theorem candidateRootWeight_small {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (M : ℕ) (S : Fin M → Finset ℕ)
      (χ : BlockCandidateIndex M → ℝ), (∀ e, χ e ≤ 1) →
      ∀ (e : BlockCandidateIndex M) (R : Finset ℕ),
        candidateRootWeight B L τ C S χ e R ≤ (B : ℝ)^(-(7/100 : ℝ)) := by
  filter_upwards [six_regular_weights_small hL hτ hτsmall] with B hB
  intro C M S χ hχ e R
  have hn := candidateRootWeight_nonneg B L τ C S (fun _ => 1) (by simp) e R
  have he : candidateRootWeight B L τ C S χ e R =
      candidateRootWeight B L τ C S (fun _ => 1) e R * χ e := by
    simp only [candidateRootWeight,mul_one]
  rw [he]
  exact (mul_le_of_le_one_right hn (hχ e)).trans
    (by simpa only [candidateRootWeight,mul_one] using
      hB C (candidateLow e) (candidateHigh e) (candidateQuotient e)
          (S e.1.1 \ e.2.1) (S e.1.2 \ e.2.2) R)

noncomputable def candidateMeanWeight {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
    (e : BlockCandidateIndex M) : ℝ :=
  finiteExpectation (independentPrimeSetMass B)
    (fun R => candidateRootWeight B L τ C S χ e R.val)

noncomputable def latentCandidateKernel (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ) : Fin M → Fin M → ℝ :=
  candidateMatrix (fun e : blockCandidates B L T H M τ C S => e.val.1.1)
    (fun e => e.val.1.2) (fun e => candidateMeanWeight B L τ C S χ e.val)

noncomputable def independentCandidateKernel (B L T H M : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
    (R : blockCandidates B L T H M τ C S → (auxiliaryPrimes B).powerset) :
    Fin M → Fin M → ℝ :=
  candidateMatrix (fun e : blockCandidates B L T H M τ C S => e.val.1.1)
    (fun e => e.val.1.2) (fun e => candidateRootWeight B L τ C S χ e.val (R e).val)

theorem candidateMatrix_sub {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (row col : ι → κ) (v w : ι → ℝ) (i k : κ) :
    candidateMatrix row col (fun e => v e-w e) i k =
      candidateMatrix row col v i k-candidateMatrix row col w i k := by
  unfold candidateMatrix
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  split_ifs <;> ring

theorem candidate_root_fluctuation_bound {B L M : ℕ} (τ C : ℝ)
    (I : Finset (BlockCandidateIndex M)) (S : Fin M → Finset ℕ)
    (χ : BlockCandidateIndex M → ℝ) (hM : 0 < M) {δ : ℝ}
    (hδ : 0 < δ) (hδsmall : δ ≤ 1/2)
    (hY : ∀ (e : I) (R : (auxiliaryPrimes B).powerset),
      0 ≤ candidateRootWeight B L τ C S χ e.val R.val ∧
        candidateRootWeight B L τ C S χ e.val R.val ≤ δ^2) :
    finiteExpectation (siteProductMass (fun _ : I => independentPrimeSetMass B))
      (fun R => kernelCutNorm (candidateMatrix (fun e : I => e.val.1.1)
        (fun e : I => e.val.1.2) (fun e : I =>
          candidateRootWeight B L τ C S χ e.val (R e).val-candidateMeanWeight B L τ C S χ e.val))) ≤
      δ*(3*Real.log 2+4*(∑ e : I, candidateMeanWeight B L τ C S χ e.val)/(M : ℝ)) := by
  have : NeZero M := ⟨hM.ne'⟩
  simpa only [candidateMeanWeight,Fintype.card_fin] using
    independent_candidate_cutNorm_small (ι := I)
    (Ω := (auxiliaryPrimes B).powerset) (κ := Fin M)
    (fun e : I => e.val.1.1) (fun e : I => e.val.1.2)
    (fun _ : I => independentPrimeSetMass B)
    (fun (e : I) (R : (auxiliaryPrimes B).powerset) =>
      candidateRootWeight B L τ C S χ e.val R.val)
    (fun _ R => independentPrimeSetMass_nonneg B R)
    (fun _ => independentPrimeSetMass_sum B) hδ hδsmall hY

theorem candidate_root_weight_square_cap {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop,
      0 < (B : ℝ)^(-(7/200 : ℝ)) ∧ (B : ℝ)^(-(7/200 : ℝ)) ≤ 1/2 ∧
      ∀ (C : ℝ) (M : ℕ) (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ),
      (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) → ∀ (e : BlockCandidateIndex M) (R : Finset ℕ),
        0 ≤ candidateRootWeight B L τ C S χ e R ∧
        candidateRootWeight B L τ C S χ e R ≤ ((B : ℝ)^(-(7/200 : ℝ)))^2 := by
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7/200)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [candidateRootWeight_small hL hτ hτsmall,
    hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1/2)),
    eventually_gt_atTop 0] with B hB hδsmall hB0
  refine ⟨Real.rpow_pos_of_pos (by exact_mod_cast hB0) _,hδsmall,?_⟩
  intro C M S χ hχ e R
  refine ⟨candidateRootWeight_nonneg B L τ C S χ (fun e => (hχ e).1) e R,?_⟩
  have hsq : ((B : ℝ)^(-(7/200 : ℝ)))^2 = (B : ℝ)^(-(7/100 : ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg B)]
    congr 1
    norm_num
  rw [hsq]
  exact hB C M S χ (fun e => (hχ e).2) e R

theorem actual_candidate_root_fluctuation {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ), 0 < M →
      ∀ (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ),
      (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      finiteExpectation (siteProductMass (fun _ : blockCandidates B L T H M τ C S =>
        independentPrimeSetMass B)) (fun R => kernelCutNorm (fun i k =>
          independentCandidateKernel B L T H M τ C S χ R i k-
            latentCandidateKernel B L T H M τ C S χ i k)) ≤
        (B : ℝ)^(-(7/200 : ℝ))*(3*Real.log 2+
          4*(∑ e : blockCandidates B L T H M τ C S,
            candidateMeanWeight B L τ C S χ e.val)/(M : ℝ)) := by
  filter_upwards [candidate_root_weight_square_cap hL hτ hτsmall] with B hB
  intro C T H M hM S χ hχ
  have hh := candidate_root_fluctuation_bound τ C (blockCandidates B L T H M τ C S)
    S χ hM hB.1 hB.2.1 (fun e R => hB.2.2 C M S χ hχ e.val R.val)
  have heq (R : blockCandidates B L T H M τ C S → (auxiliaryPrimes B).powerset) :
      (fun i k => independentCandidateKernel B L T H M τ C S χ R i k-
        latentCandidateKernel B L T H M τ C S χ i k) =
      candidateMatrix (fun e : blockCandidates B L T H M τ C S => e.val.1.1)
        (fun e => e.val.1.2) (fun e => candidateRootWeight B L τ C S χ e.val (R e).val-
          candidateMeanWeight B L τ C S χ e.val) := by
    funext i k
    exact (candidateMatrix_sub _ _ _ _ i k).symm
  simp_rw [heq]
  exact hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CandidateKernelMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open PublishedInputs
open scoped Topology

theorem candidateMatrix_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (row col : ι → κ) (v : ι → ℝ) (hv : ∀ e, 0 ≤ v e) (i k : κ) :
    0 ≤ candidateMatrix row col v i k := by
  apply sum_nonneg
  intro e _
  apply add_nonneg <;> split_ifs <;> first | exact hv e | exact le_rfl

theorem candidateMatrix_total {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col : ι → κ) (v : ι → ℝ) :
    (∑ i, ∑ k, candidateMatrix row col v i k) = 2*∑ e, v e := by
  have h := candidateMatrix_bilinear row col v (fun _ => 1) (fun _ => 1)
  simp only [realBilinear,mul_one,one_add_one_eq_two] at h
  rw [← sum_mul] at h
  exact h.trans (mul_comm _ _)

theorem candidateMatrix_absolute_mass_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col : ι → κ) (v : ι → ℝ) (hv : ∀ e, 0 ≤ v e ∧ v e ≤ 1) :
    (∑ i, ∑ k, |candidateMatrix row col v i k|) ≤ 2*(Fintype.card ι : ℝ) := by
  simp_rw [abs_of_nonneg (candidateMatrix_nonneg row col v (fun e => (hv e).1) _ _)]
  rw [candidateMatrix_total]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sum_le_sum (fun e _ => (hv e).2)).trans_eq (by simp)

theorem candidateMeanWeight_nonneg {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
    (hχ : ∀ e, 0 ≤ χ e) (e : BlockCandidateIndex M) :
    0 ≤ candidateMeanWeight B L τ C S χ e := by
  exact finiteExpectation_nonneg _ _ (independentPrimeSetMass_nonneg B)
    (fun R => candidateRootWeight_nonneg B L τ C S χ hχ e R.val)

theorem candidateWeight_and_mean_le_one {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (M : ℕ) (S : Fin M → Finset ℕ)
      (χ : BlockCandidateIndex M → ℝ), (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      (∀ e R, candidateRootWeight B L τ C S χ e R ≤ 1) ∧
      (∀ e, candidateMeanWeight B L τ C S χ e ≤ 1) := by
  filter_upwards [candidateRootWeight_small hL hτ hτsmall,eventually_ge_atTop 1] with B hB hB1
  intro C M S χ hχ
  have hw (e : BlockCandidateIndex M) (R : Finset ℕ) :
      candidateRootWeight B L τ C S χ e R ≤ 1 :=
    (hB C M S χ (fun e => (hχ e).2) e R).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hB1) (by norm_num))
  refine ⟨hw,?_⟩
  intro e
  exact (finiteExpectation_mono _ (independentPrimeSetMass_nonneg B)
    (fun R => hw e R.val)).trans_eq (by
      simp only [finiteExpectation,mul_one,independentPrimeSetMass_sum])

theorem candidate_kernels_polynomial_mass {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ) (S : Fin M → Finset ℕ)
      (χ : BlockCandidateIndex M → ℝ), (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      (∑ i, ∑ k, |latentCandidateKernel B L T H M τ C S χ i k|) ≤
        2*(M : ℝ)^2*(B : ℝ)^2 ∧
      ∀ R, (∑ i, ∑ k, |independentCandidateKernel B L T H M τ C S χ R i k|) ≤
        2*(M : ℝ)^2*(B : ℝ)^2 := by
  filter_upwards [blockCandidates_card hL hτ hτsmall,
    candidateWeight_and_mean_le_one hL hτ hτsmall] with B hcard hweight
  intro C T H M S χ hχ
  have hcount : (Fintype.card (blockCandidates B L T H M τ C S) : ℝ) ≤ (M : ℝ)^2*(B : ℝ)^2 := by
    simpa only [Fintype.card_coe,Nat.cast_mul,Nat.cast_pow] using
      (show ((blockCandidates B L T H M τ C S).card : ℝ) ≤ (M^2*B^2 : ℕ) by
        exact_mod_cast hcard C T H M S)
  have hb := hweight C M S χ hχ
  constructor
  · exact (candidateMatrix_absolute_mass_le
      (fun e : blockCandidates B L T H M τ C S => e.val.1.1)
      (fun e : blockCandidates B L T H M τ C S => e.val.1.2)
      (fun e : blockCandidates B L T H M τ C S => candidateMeanWeight B L τ C S χ e.val)
      (fun e =>
      ⟨candidateMeanWeight_nonneg B L τ C S χ (fun e => (hχ e).1) e.val,hb.2 e.val⟩)).trans
      (by nlinarith only [hcount])
  · intro R
    exact (candidateMatrix_absolute_mass_le
      (fun e : blockCandidates B L T H M τ C S => e.val.1.1)
      (fun e : blockCandidates B L T H M τ C S => e.val.1.2)
      (fun e : blockCandidates B L T H M τ C S => candidateRootWeight B L τ C S χ e.val (R e).val)
      (fun e =>
      ⟨candidateRootWeight_nonneg B L τ C S χ (fun e => (hχ e).1) e.val (R e).val,
        hb.1 e.val (R e).val⟩)).trans (by nlinarith only [hcount])

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/EndpointSplitAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem endpoint_split_weight_bound {B L : ℕ} {τ C : ℝ} (hB : 1 < B)
    (S : Finset ℕ) (hS : S ⊆ auxiliaryPrimes B) (F : Finset ℕ → ℝ)
    (hF : ∀ A ⊆ auxiliaryPrimes B, 0 ≤ F A) :
    (∑ A ∈ endpointSplits B L τ C S,
      regularCoefficientWeight B L τ C (∏ p ∈ A, p)*
        regularResidueWeight B L τ C (S \ A)*F A) ≤
      (B : ℝ)*∑ A ∈ (auxiliaryPrimes B).powerset, subsetRetentionMass S A*F A := by
  have hsub : endpointSplits B L τ C S ⊆ (auxiliaryPrimes B).powerset := by
    intro A hA
    exact mem_powerset.mpr ((mem_endpointSplits.mp hA).1.trans hS)
  calc
    _ = (B : ℝ)*∑ A ∈ endpointSplits B L τ C S, subsetRetentionMass S A*F A := by
      rw [mul_sum]
      apply sum_congr rfl
      intro A hA
      obtain ⟨hAS,hreg,hrem⟩ := mem_endpointSplits.mp hA
      rw [regular_arithmetic_split_identity hB hS hAS]
      simp only [hreg,hrem,and_self,ite_true,mul_one,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro A hA _
      apply mul_nonneg _ (hF A (mem_powerset.mp hA))
      unfold subsetRetentionMass
      split_ifs <;> positivity

open Classical in

theorem independent_endpoint_split_average {B L : ℕ} {τ C : ℝ} (hB : 1 < B)
    (F : Finset ℕ → ℝ) (hF : ∀ A ⊆ auxiliaryPrimes B, 0 ≤ F A) :
    (∑ S ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
      ∑ A ∈ endpointSplits B L τ C S,
        regularCoefficientWeight B L τ C (∏ p ∈ A, p)*
          regularResidueWeight B L τ C (S \ A)*F A) ≤
      (B : ℝ)*∑ A ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) A*F A := by
  have hprob (p : ℕ) (hp : p ∈ auxiliaryPrimes B) :
      0 ≤ 1/(p : ℝ) ∧ 1/(p : ℝ) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).one_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr h1⟩
  calc
    _ ≤ ∑ S ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
        ((B : ℝ)*∑ A ∈ (auxiliaryPrimes B).powerset, subsetRetentionMass S A*F A) := by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left
        (endpoint_split_weight_bound hB S (mem_powerset.mp hS) F hF)
        (bernoulliSubsetMass_nonneg (mem_powerset.mp hS) hprob)
    _ = (B : ℝ)*∑ S ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
        ∑ A ∈ (auxiliaryPrimes B).powerset, subsetRetentionMass S A*F A := by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = _ := by
      rw [subsetRetentionMass_expectation]
      have hq : (fun p : ℕ => (1/(p : ℝ))/2) = (fun p : ℕ => (1/2 : ℝ)/p) := by
        funext p
        ring
      rw [hq]

end JointDickman

end OAI

end
