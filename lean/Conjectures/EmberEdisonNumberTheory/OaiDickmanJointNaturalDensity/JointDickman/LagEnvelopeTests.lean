import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseShiftedShort
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LagSquareSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortIntervalConsequences
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidateExpectedDegree
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesPeriodic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstPairMassBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CutNormParameter
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticLongFluctuation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeHankelExpansion
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TruncatedUpperVariation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsetPairTests
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingKernelBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.KernelDifferenceMoments

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingSiteModel.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def countingSiteModel (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (i k : Fin M) (a b : (auxiliaryPrimes B).powerset) : ℝ :=
  if i < k then
    if H < k.val-i.val ∧ k.val-i.val < T then
      countingCandidateModel P m B L (k.val-i.val) τ C c D T σ a.val b.val else 0
  else if k < i then
    if H < i.val-k.val ∧ i.val-k.val < T then
      countingCandidateModel P m B L (i.val-k.val) τ C c D T σ b.val a.val else 0
  else 0

theorem countingSiteModel_diag (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (i : Fin M) (a b : (auxiliaryPrimes B).powerset) :
    countingSiteModel P m B L T H M τ C c D σ i i a b = 0 := by
  simp only [countingSiteModel,lt_self_iff_false,ite_false]

theorem countingSiteModel_symm (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (i k : Fin M) (a b : (auxiliaryPrimes B).powerset) :
    countingSiteModel P m B L T H M τ C c D σ i k a b =
      countingSiteModel P m B L T H M τ C c D σ k i b a := by
  rcases lt_trichotomy i k with h | rfl | h
  · simp only [countingSiteModel,h,not_lt_of_ge h.le,ite_true,ite_false]
  · rw [countingSiteModel_diag,countingSiteModel_diag]
  · simp only [countingSiteModel,h,not_lt_of_ge h.le,ite_true,ite_false]

theorem countingCandidateModel_lag_bound
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L j : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) {T η C₀ σ : ℝ}
    (hT : 0 < T) (hη : 0 < η) (hC₀ : 0 ≤ C₀) (hlag : η*T ≤ j)
    (hbound : ∀ x y, |countingPrimeKernel P m B j c D T σ x y| ≤ C₀)
    (a b : Finset ℕ) :
    |countingCandidateModel P m B L j τ C c D T σ a b| ≤
      (independentRootMean B L τ C*C₀/(η*T))*singularFactor 24 j := by
  have hjr : (0 : ℝ) < j := (mul_pos hη hT).trans_le hlag
  have hj : 0 < j := by exact_mod_cast hjr
  have hsf : 0 ≤ singularFactor 24 j := zero_le_one.trans (singularFactor_one_le (by norm_num) j)
  have he : singularSeries j/(j : ℝ) ≤ singularFactor 24 j/(η*T) :=
    (div_le_div_of_nonneg_right (singularSeries_le_singularFactor hMP hj) hjr.le).trans
      (div_le_div_of_nonneg_left hsf (mul_pos hη hT) hlag)
  calc
    _ ≤ (independentRootMean B L τ C*(singularSeries j/(j : ℝ)))*C₀ :=
      countingCandidateModel_bound P m B L j τ C c D T σ C₀ (singularSeries_bounds hMP j).1 hbound a b
    _ ≤ (independentRootMean B L τ C*(singularFactor 24 j/(η*T)))*C₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (independentRootMean_nonneg ..)) hC₀
    _ = _ := by ring

theorem countingSiteModel_lag_envelope
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L T H M : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) {η C₀ σ : ℝ}
    (hT : 0 < T) (hη : 0 < η) (hC₀ : 0 ≤ C₀) (hH : η*T ≤ H)
    (hbound : ∀ j : ℕ, H < j → j < T →
      ∀ x y, |countingPrimeKernel P m B j c D T σ x y| ≤ C₀)
    (i k : Fin M) (a b : (auxiliaryPrimes B).powerset) :
    |countingSiteModel P m B L T H M τ C c D σ i k a b| ≤
      if i ≠ k ∧ Nat.dist i.val k.val < T then
        (independentRootMean B L τ C*C₀/(η*T))*singularFactor 24 (Nat.dist i.val k.val) else 0 := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hf (i k : Fin M) (hik : i < k) (a b : (auxiliaryPrimes B).powerset) :
      |countingSiteModel P m B L T H M τ C c D σ i k a b| ≤
      if i ≠ k ∧ Nat.dist i.val k.val < T then
        (independentRootMean B L τ C*C₀/(η*T))*singularFactor 24 (Nat.dist i.val k.val) else 0 := by
    rw [countingSiteModel,ite_eq_left hik,Nat.dist_eq_sub_of_le hik.le]
    by_cases ha : H < k.val-i.val ∧ k.val-i.val < T
    · rw [ite_eq_left ha,ite_eq_left ⟨ne_of_lt hik,ha.2⟩]
      apply countingCandidateModel_lag_bound hMP P m B L _ τ C c D hTr hη hC₀ _ (hbound _ ha.1 ha.2)
      exact hH.trans (by exact_mod_cast ha.1.le)
    · rw [ite_eq_right ha,abs_zero]
      split_ifs
      · exact mul_nonneg (div_nonneg (mul_nonneg (independentRootMean_nonneg ..) hC₀)
          (mul_pos hη hTr).le) (zero_le_one.trans (singularFactor_one_le (by norm_num) _))
      · exact le_rfl
  rcases lt_trichotomy i k with h | rfl | h
  · exact hf i k h a b
  · simp only [countingSiteModel_diag,ne_eq,not_true_eq_false,false_and,ite_false,abs_zero,le_refl]
  · rw [countingSiteModel_symm, Nat.dist_comm i.val k.val]
    have hh := hf k i h b a
    simpa only [ne_comm] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/LagEnvelopeMoments.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical PublishedInputs

noncomputable def lagEnvelope {M : ℕ} (T : ℕ) (D : ℝ) (i k : Fin M) : ℝ :=
  if i ≠ k ∧ Nat.dist i.val k.val < T then D/(T : ℝ)*singularFactor 24 (Nat.dist i.val k.val) else 0

theorem lagEnvelope_nonneg {M : ℕ} (T : ℕ) {D : ℝ} (hD : 0 ≤ D) (i k : Fin M) :
    0 ≤ lagEnvelope T D i k := by
  unfold lagEnvelope
  split_ifs
  · exact mul_nonneg (div_nonneg hD (Nat.cast_nonneg _))
      (zero_le_one.trans (singularFactor_one_le (by norm_num) _))
  · exact le_rfl

theorem lagEnvelope_row_sum {M T : ℕ} (hT : 0 < T) {D : ℝ} (hD : 0 ≤ D) (i : Fin M) :
    (∑ k, lagEnvelope T D i k) ≤ 2*D*Real.exp 24 := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have he (k : Fin M) : lagEnvelope T D i k = D/(T : ℝ)*
      (if i ≠ k ∧ Nat.dist i.val k.val < T then singularFactor 24 (Nat.dist i.val k.val) else 0) := by
    unfold lagEnvelope
    split_ifs <;> simp only [mul_zero]
  simp_rw [he]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (distance_lag_singular_sum i T) (div_nonneg hD hTr.le)).trans_eq
    (by field_simp)

theorem lagEnvelope_row_square_sum {M T : ℕ} (hT : 0 < T) {D : ℝ} (i : Fin M) :
    (∑ k, (lagEnvelope T D i k)^2) ≤ 2*D^2*Real.exp 1200/(T : ℝ) := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have he (k : Fin M) : (lagEnvelope T D i k)^2 = (D/(T : ℝ))^2*
      (if i ≠ k ∧ Nat.dist i.val k.val < T then (singularFactor 24 (Nat.dist i.val k.val))^2 else 0) := by
    unfold lagEnvelope
    split_ifs <;> simp only [mul_pow,mul_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  simp_rw [he]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (distance_lag_square_sum i T) (sq_nonneg _)).trans_eq
    (by field_simp)

theorem lagEnvelope_row_mean {M T : ℕ} {A : Type*} [Fintype A]
    (hT : 0 < T) {D : ℝ} (hD : 0 ≤ D) (p : Fin M → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (K : Fin M → Fin M → A → A → ℝ)
    (hK : ∀ i k a b, |K i k a b| ≤ lagEnvelope T D i k) (i : Fin M) (a : A) :
    |siteRowMean p K i a| ≤ 2*D*Real.exp 24 := by
  have he (k : Fin M) :
      |finiteExpectation (p k) (fun b => K i k a b)| ≤ lagEnvelope T D i k :=
    (finiteExpectation_abs_bound (p k) _ (hp k)).trans
      ((finiteExpectation_mono (p k) (hp k) (hK i k a)).trans_eq
        (finiteExpectation_const (p k) (hpone k) _))
  calc
    _ ≤ ∑ k : {k : Fin M // k ≠ i}, |finiteExpectation (p k) (fun b => K i k a b)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : {k : Fin M // k ≠ i}, lagEnvelope T D i k := sum_le_sum (fun k _ => he k)
    _ = ∑ k : Fin M, lagEnvelope T D i k := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
      simp only [lagEnvelope,ne_eq,not_true_eq_false,false_and,ite_false,zero_add]
    _ ≤ _ := lagEnvelope_row_sum hT hD i

theorem lagEnvelope_row_square_mass {M T : ℕ} {A : Type*} [Fintype A]
    (hT : 0 < T) {D : ℝ} (hD : 0 ≤ D) (p : Fin M → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (K : Fin M → Fin M → A → A → ℝ)
    (hK : ∀ i k a b, |K i k a b| ≤ lagEnvelope T D i k) (i : Fin M) :
    siteRowSquareMass p K i ≤ 2*D^2*Real.exp 1200/(T : ℝ) := by
  have he (k : Fin M) (a : A) :
      finiteExpectation (p k) (fun b => (K i k a b)^2) ≤ (lagEnvelope T D i k)^2 := by
    apply (finiteExpectation_mono (p k) (hp k) (fun b => ?_)).trans_eq
      (finiteExpectation_const (p k) (hpone k) _)
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (lagEnvelope_nonneg T hD i k)).mpr (hK i k a b)
  have hr (a : A) : (∑ k : {k : Fin M // k ≠ i},
      finiteExpectation (p k) (fun b => (K i k a b)^2)) ≤ 2*D^2*Real.exp 1200/(T : ℝ) := by
    calc
      _ ≤ ∑ k : {k : Fin M // k ≠ i}, (lagEnvelope T D i k)^2 := sum_le_sum (fun k _ => he k a)
      _ = ∑ k : Fin M, (lagEnvelope T D i k)^2 := by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
        simp only [lagEnvelope,ne_eq,not_true_eq_false,false_and,ite_false,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_add]
      _ ≤ _ := lagEnvelope_row_square_sum hT i
  exact (finiteExpectation_mono (p i) (hp i) hr).trans_eq
    (finiteExpectation_const (p i) (hpone i) _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingSiteMoments.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset PublishedInputs

theorem countingSiteModel_row_moments
    (hMP : PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L T H M : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) {η C₀ σ : ℝ}
    (hT : 0 < T) (hη : 0 < η) (hC₀ : 0 ≤ C₀) (hH : η*T ≤ H)
    (hbound : ∀ j : ℕ, H < j → j < T →
      ∀ x y, |countingPrimeKernel P m B j c D T σ x y| ≤ C₀) :
    (∀ (i : Fin M) (a : (auxiliaryPrimes B).powerset),
      |siteRowMean (fun _ : Fin M => independentPrimeSetMass B)
        (countingSiteModel P m B L T H M τ C c D σ) i a| ≤
        2*(independentRootMean B L τ C*C₀/η)*Real.exp 24) ∧
    (∀ i : Fin M, siteRowSquareMass (fun _ : Fin M => independentPrimeSetMass B)
        (countingSiteModel P m B L T H M τ C c D σ) i ≤
        2*(independentRootMean B L τ C*C₀/η)^2*Real.exp 1200/(T : ℝ)) := by
  let A := independentRootMean B L τ C*C₀/η
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (independentRootMean_nonneg ..) hC₀) hη.le
  have he (i k : Fin M) (a b : (auxiliaryPrimes B).powerset) :
      |countingSiteModel P m B L T H M τ C c D σ i k a b| ≤ lagEnvelope T A i k := by
    apply (countingSiteModel_lag_envelope hMP P m B L T H M τ C c D hT hη hC₀ hH hbound i k a b).trans_eq
    unfold lagEnvelope A
    split_ifs <;> ring
  exact ⟨fun i a => lagEnvelope_row_mean hT hA _
    (fun _ => independentPrimeSetMass_nonneg B) (fun _ => independentPrimeSetMass_sum B)
    _ he i a,
    fun i => lagEnvelope_row_square_mass hT hA _
      (fun _ => independentPrimeSetMass_nonneg B) (fun _ => independentPrimeSetMass_sum B)
      _ he i⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingModelEnvelope.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem countingSiteModel_uniform_envelope
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L T H M : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) {η C₀ R σ : ℝ}
    (hT : 0 < T) (hη : 0 < η) (hC₀ : 0 ≤ C₀)
    (hroot : independentRootMean B L τ C ≤ R) (hH : η*T ≤ H)
    (hbound : ∀ j : ℕ, H < j → j < T →
      ∀ x y, |countingPrimeKernel P m B j c D T σ x y| ≤ C₀)
    (i k : Fin M) (a b : (auxiliaryPrimes B).powerset) :
    |countingSiteModel P m B L T H M τ C c D σ i k a b| ≤
      lagEnvelope T (R*C₀/η) i k := by
  apply (countingSiteModel_lag_envelope hMP P m B L T H M τ C c D
    hT hη hC₀ hH hbound i k a b).trans
  unfold lagEnvelope
  split_ifs
  · have hden : 0 ≤ η*(T : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg _)
    have hs : 0 ≤ singularFactor 24 (Nat.dist i.val k.val) :=
      zero_le_one.trans (singularFactor_one_le (by norm_num) _)
    calc
      _ ≤ (R*C₀/(η*T))*singularFactor 24 (Nat.dist i.val k.val) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hroot hC₀) hden) hs
      _ = _ := by ring
  · exact le_rfl

theorem amplification_sampling_scale : ∀ᶠ B : ℕ in atTop,
    0 < amplificationMultiplier B ∧
    (amplificationMultiplier B : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) ∧
    amplificationMultiplier B ≤ auxiliaryCutoff B ∧
    (amplificationMultiplier B : ℝ) ≤ (B : ℝ)^2 ∧
    Real.log (amplificationMultiplier B) ≤ (B : ℝ)/10 ∧
    (B : ℝ)^(32/100 : ℝ)/2 ≤ amplificationMultiplier B := by
  filter_upwards [amplificationMultiplier_valid,amplificationMultiplier_comparable,
    amplification_block_size_le_square 1,eventually_ge_atTop 1] with B hv hc hs hB
  have hs' : amplificationMultiplier B ≤ B^2 := by simpa using hs
  have hcut : B^2 ≤ auxiliaryCutoff B :=
    pow_le_pow_right₀ hB (by norm_num : 2 ≤ 1000)
  refine ⟨hv.1,hv.2,hs'.trans hcut,by exact_mod_cast hs',?_,?_⟩
  · have hlog := Real.log_le_log (by exact_mod_cast hv.1) hv.2
    rw [Real.log_exp] at hlog
    convert hlog using 1
    ring
  · convert hc.2.1 using 1
    norm_num

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingArithmeticMean.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

noncomputable def arithmeticSiteCutMean {B M : ℕ}
    (K : Fin M → Fin M → (auxiliaryPrimes B).powerset →
      (auxiliaryPrimes B).powerset → ℝ) : ℝ :=
  arithmeticSquareMean B (fun u => kernelCutNorm
    (realizedSiteKernel K (blockPatternEquiv B M (arithmeticPrimePatterns B M u))))

theorem arithmeticSiteCutMean_comparison {B M : ℕ} (hB : 1 < B) (hM : M ≤ B^2)
    (K : Fin M → Fin M → (auxiliaryPrimes B).powerset →
      (auxiliaryPrimes B).powerset → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ x, kernelCutNorm (realizedSiteKernel K x) ≤ C*(B : ℝ)^10) :
    |arithmeticSiteCutMean K -
      finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
        (fun x => kernelCutNorm (realizedSiteKernel K x))| ≤ 2*C/(B : ℝ) := by
  have hh := arithmeticSquareMean_pattern_comparison hB hM
    (fun p hp => (block_prime_twice_sites (by omega) hM hp).1)
    (fun S => kernelCutNorm (realizedSiteKernel K (blockPatternEquiv B M S))) hC
    (fun S => by rw [abs_of_nonneg (kernelCutNorm_nonneg _)]; exact hcap _)
  simpa only [arithmeticSiteCutMean,Equiv.apply_symm_apply] using hh

theorem latent_model_cut_cap {B L T H M : ℕ} {τ C D : ℝ}
    (hB : 1 ≤ B) (hT : 0 < T) (hM : 0 < M) (hM2 : M ≤ B^2) (hD : 0 ≤ D)
    (χ : BlockCandidateIndex M → ℝ)
    (hcap : ∀ S, (∑ i, ∑ k, |latentCandidateKernel B L T H M τ C S χ i k|) ≤
      2*(M : ℝ)^2*(B : ℝ)^2)
    (J : Fin M → Fin M → (auxiliaryPrimes B).powerset →
      (auxiliaryPrimes B).powerset → ℝ)
    (hJ : ∀ i k a b, |J i k a b| ≤ lagEnvelope T D i k)
    (x : Fin M → (auxiliaryPrimes B).powerset) :
    kernelCutNorm (realizedSiteKernel
      (fun i k a b => latentPrimeSiteKernel B L T H M τ C χ i k a b-J i k a b) x) ≤
      (2+2*D*Real.exp 24)*(B : ℝ)^10 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hM2r : (M : ℝ) ≤ (B : ℝ)^2 := by exact_mod_cast hM2
  have hlat : (∑ i, ∑ k,
      |realizedSiteKernel (latentPrimeSiteKernel B L T H M τ C χ) x i k|) ≤
      2*(M : ℝ)^2*(B : ℝ)^2 := by
    simpa only [latentPrimeSiteKernel_realizes] using hcap (fun i => (x i).val)
  have hj : (∑ i, ∑ k, |realizedSiteKernel J x i k|) ≤
      (M : ℝ)*(2*D*Real.exp 24) := by
    calc
      _ ≤ ∑ i : Fin M, ∑ k : Fin M, lagEnvelope T D i k :=
        sum_le_sum (fun i _ => sum_le_sum (fun k _ => hJ i k (x i) (x k)))
      _ ≤ ∑ _i : Fin M, (2*D*Real.exp 24) :=
        sum_le_sum (fun i _ => lagEnvelope_row_sum hT hD i)
      _ = _ := by simp
  have hs := (kernel_difference_absolute_mass
    (realizedSiteKernel (latentPrimeSiteKernel B L T H M τ C χ) x)
    (realizedSiteKernel J x)).trans (add_le_add hlat hj)
  calc
    _ ≤ (2*(M : ℝ)^2*(B : ℝ)^2+(M : ℝ)*(2*D*Real.exp 24))/(M : ℝ) := by
      apply (kernelCutNorm_le_absolute_mass _).trans
      simpa only [kernelAbsoluteMass,Fintype.card_fin,realizedSiteKernel] using
        div_le_div_of_nonneg_right hs hMr.le
    _ = 2*(M : ℝ)*(B : ℝ)^2+2*D*Real.exp 24 := by field_simp
    _ ≤ 2*((B : ℝ)^2)*(B : ℝ)^2+2*D*Real.exp 24 := by gcongr
    _ = 2*(B : ℝ)^4+2*D*Real.exp 24 := by ring
    _ ≤ 2*(B : ℝ)^10+(2*D*Real.exp 24)*(B : ℝ)^10 := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBr (by norm_num : 4 ≤ 10)) (by norm_num)
      · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hBr)
    _ = _ := by ring

theorem latent_model_arithmetic_comparison {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ), 0 < T → 0 < M → M ≤ B^2 →
      ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      ∀ J : Fin M → Fin M → (auxiliaryPrimes B).powerset →
        (auxiliaryPrimes B).powerset → ℝ,
      (∀ i k a b, |J i k a b| ≤ lagEnvelope T D i k) →
      |arithmeticSiteCutMean
        (fun i k a b => latentPrimeSiteKernel B L T H M τ C χ i k a b-J i k a b)-
        finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
          (fun x => kernelCutNorm (realizedSiteKernel
            (fun i k a b => latentPrimeSiteKernel B L T H M τ C χ i k a b-J i k a b) x))| ≤
        2*(2+2*D*Real.exp 24)/(B : ℝ) := by
  filter_upwards [candidate_kernels_polynomial_mass hL hτ hτsmall,eventually_ge_atTop 2]
    with B hcap hB
  intro C T H M hT hM hM2 χ hχ J hJ
  apply arithmeticSiteCutMean_comparison (by omega) hM2 _ (by positivity)
  exact latent_model_cut_cap (by omega) hT hM hM2 hD χ
    (fun S => (hcap C T H M S χ hχ).1) J hJ

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/AuxiliaryPowerEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology

noncomputable def auxiliarySquareError (α X : ℝ) : ℝ :=
  11264*Real.exp 1*(2/X^α+(2/X^α)^2)

lemma auxiliarySquareError_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (auxiliarySquareError α) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hα)).const_mul 2
  have hh := (h.add (h.pow 2)).const_mul (11264*Real.exp 1)
  unfold auxiliarySquareError
  simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero,
    zero_pow (by omega : (2:ℕ)≠0),add_zero] using hh

theorem auxiliary_power_energy (P₀ Q₀ H : ℝ)
    (hP₀ : 2*Real.exp 1 ≤ P₀) (hPQ : P₀ ≤ Q₀)
    (hlogP : 1 ≤ Real.log P₀) (hQ₀ : 1 ≤ Real.log Q₀)
    (hH₀ : 2 ≤ mrtBaseResolution P₀ Q₀ (1/12)) (hH : 2 ≤ H)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1/12) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      let P := mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)
      let K := auxiliaryLogBins H α β N
      let J := mellinBandCount Q₀ (Real.sqrt (Real.log (N:ℝ))) hQ₀
      let B := canonicalMellinBands P₀ Q₀ (1/12)
      ∀ (F : ℕ → ℂ), Multiplicative F → (∀ n, ‖F n‖ ≤ 1) →
      ∀ (E : Set ℝ) (T b : ℝ), MeasurableSet E → 0 < T → T ≤ N →
      E ⊆ Set.Ioc (-T) T → E ⊆ mrtNoSmallBand B.bins (B.polynomial F) B.threshold J →
      (∀ k ∈ K, ∀ t ∈ E, ‖mrtCofactorPolynomial P F N (mrtPrimeLogLower H k) t‖ ≤ b) →
      (∫ t in E, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤
        ε+22528*Real.exp 1/H+D*b^2+
        48*Real.exp 1*(((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N := by
  have hB : 1 ≤ 4/α := (le_div_iff₀ hα).mpr (by linarith)
  obtain ⟨C,A,hC,hA,henergy⟩ := auxiliary_exceptional_energy P₀ Q₀ (4/α)
    hP₀ hPQ hlogP hQ₀ hH₀ hB
  let L := H*β+1
  have hL : 0 < L := by dsimp [L]; nlinarith
  let D := 8*L^2*C/(α/2)^2
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro ε hε
  have herr := (auxiliarySquareError_tendsto hα).add
    ((auxiliaryVanishingCost_tendsto (mrtBaseResolution P₀ Q₀ (1/12)) L (α/2) hβ).const_mul 8)
  simp only [mul_zero,add_zero] at herr
  have hevent := henergy.filter_mono tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  have hprime := ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 2)
  have hsmall := (herr.eventually (eventually_lt_nhds hε)).filter_mono tendsto_natCast_atTop_atTop
  filter_upwards [hevent,auxiliary_range_scales A hα (show β<1 by linarith),
    auxiliary_cost_sum_bound C (mrtBaseResolution P₀ Q₀ (1/12)) L hC.le
      (mrtBaseResolution_pos _ _ _).le hα,hlog,hprime,hsmall,
    eventually_ge_atTop (2:ℕ)] with N hevent hrange hcost hlog hprime hsmall hN
  dsimp only at hevent ⊢
  intro F hF hFb E T b hEm hT hTN hET hEres hb
  let P := mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)
  let K := auxiliaryLogBins H α β N
  have hn : (0:ℝ)<N := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0<2) hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast le_trans (by norm_num : 1≤2) hN
  have heps := mrt_prime_log_width hH
  have hend k (hk : k∈K) := auxiliary_log_bins_endpoints (show 1≤H by linarith)
    (show 0≤β by linarith) hn1 hk
  have hr k (hk : k∈K) := hrange (mrtPrimeLogLower H k) (hend k hk).1 (hend k hk).2
  have hbound := hevent N P K (mrtPrimeLogBin H) (mrtPrimeLogLower H) (Real.exp (1/H))
    (by omega) (fun _ hp => mrtPrimeBand_prime hp)
    (fun _ hp => auxiliary_log_bins_mem (by linarith) hn hp) heps.1 heps.2.1
    (fun p hp => mrt_prime_log_bin_bounds (by linarith) (mrtPrimeBand_prime hp).one_le)
    (fun k hk => ⟨(hr k hk).1,(hr k hk).2.2.1⟩) F hF hFb E T b hEm hT hTN hET hEres
    (fun k hk => (show 2*T≤2*(N:ℝ) by linarith).trans (hr k hk).2.2.2) hb
  have hc := hcost K (mrtPrimeLogLower H) T b
    (auxiliary_log_bins_card (by linarith) (show 0≤β by linarith) hn hlog) hT.le hTN hend
  have hpq : (N:ℝ)^α ≤ (N:ℝ)^β := Real.rpow_le_rpow_of_exponent_le hn1 hαβ
  have hs := primeBand_square_mass_le hprime hpq
  change (∑ p ∈ P,1/(p:ℝ)^2) ≤ 2/(N:ℝ)^α at hs
  have hs0 : 0 ≤ ∑ p ∈ P,1/(p:ℝ)^2 := sum_nonneg (fun _ _ => by positivity)
  have hratio : T/(N:ℝ) ≤ 1 := (div_le_one hn).mpr hTN
  have hbase : 5632*Real.exp 1*(T/N+1)*
      ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2+(Real.exp (1/H)-1)) ≤
      auxiliarySquareError α N+22528*Real.exp 1/H := by
    calc
      _ ≤ 11264*Real.exp 1*(2/(N:ℝ)^α+(2/(N:ℝ)^α)^2+2/H) := by
        apply mul_le_mul
        · calc
            _ ≤ 5632*Real.exp 1*2 := mul_le_mul_of_nonneg_left
              (by linarith only [hratio]) (by positivity)
            _ = _ := by ring
        · exact add_le_add (add_le_add hs (pow_le_pow_left₀ hs0 hs 2)) heps.2.2
        · exact add_nonneg (add_nonneg hs0 (sq_nonneg _)) (sub_nonneg.mpr heps.1)
        · positivity
      _ = _ := by dsimp [auxiliarySquareError]; ring
  have hbad : 16*Real.exp 1*(T/N+2)*
      (((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N ≤
      48*Real.exp 1*(((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N := by
    have hcoef : 16*Real.exp 1*(T/N+2) ≤ 48*Real.exp 1 := by
      calc
        _ ≤ 16*Real.exp 1*3 := mul_le_mul_of_nonneg_left
          (by linarith only [hratio]) (by positivity)
        _ = _ := by ring
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)) hn.le
  have hmul := mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤8)
  change (∫ t in E, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤
    ε+22528*Real.exp 1/H+D*b^2+
      48*Real.exp 1*(((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N
  change auxiliarySquareError α N+
    8*auxiliaryVanishingCost (mrtBaseResolution P₀ Q₀ (1/12)) L (α/2) β N<ε at hsmall
  calc
    _ ≤ _ := hbound
    _ ≤ (auxiliarySquareError α N+22528*Real.exp 1/H)+
        8*(auxiliaryVanishingCost (mrtBaseResolution P₀ Q₀ (1/12)) L (α/2) β N+
          L^2*b^2*C/(α/2)^2)+
        48*Real.exp 1*(((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N :=
      (add_le_add) (add_le_add hbase (by simpa only [mul_assoc] using hmul)) hbad
    _ = (auxiliarySquareError α N+
        8*auxiliaryVanishingCost (mrtBaseResolution P₀ Q₀ (1/12)) L (α/2) β N)+
        22528*Real.exp 1/H+D*b^2+
        48*Real.exp 1*(((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N := by
      dsimp only [D]
      ring
    _ ≤ _ := by gcongr

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BinExceptionalEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology

theorem bin_exceptional_energy (P₀ Q₀ : ℝ)
    (hP₀ : 2*Real.exp 1 ≤ P₀) (hPQ : P₀ ≤ Q₀)
    (hlogP : 1 ≤ Real.log P₀) (hQ₀ : 1 ≤ Real.log Q₀)
    (hH₀ : 2 ≤ mrtBaseResolution P₀ Q₀ (1/12))
    {J : ℕ} (hJ : 0 < J) (E₀ : Finset ℕ) (hE₀ : ∀ p ∈ E₀, p.Prime)
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ᶠ N : ℕ in atTop,
      let B := canonicalMellinBands P₀ Q₀ (1/12)
      let L := mellinBandCount Q₀ (Real.sqrt (Real.log (N:ℝ))) hQ₀
      ∀ x : ℝ, (N:ℝ)/A ≤ x →
      ∀ ζ : Fin (J-1) → ℂ, (∀ i, ‖ζ i‖ ≤ 1) →
      ∀ w : ℕ → ℝ, (∀ p ∈ E₀, 0 ≤ w p ∧ w p ≤ 1) →
      let F := finiteWeightedCoefficient
        (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ) E₀ w
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ Set.Ioc (-(N:ℝ)) N →
      S ⊆ mrtNoSmallBand B.bins (B.polynomial F) B.threshold L →
      (∀ t ∈ S, T₀ ≤ |t|) →
      (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤ ε := by
  let H := max 2 (90112*Real.exp 1/ε)
  have hH : 2 ≤ H := le_max_left _ _
  have hHpos : 0 < H := by linarith
  have hwidth : 22528*Real.exp 1/H ≤ ε/4 := by
    apply (div_le_iff₀ hHpos).mpr
    have hh := (div_le_iff₀ hε).mp (show 90112*Real.exp 1/ε ≤ H from le_max_right _ _)
    nlinarith only [hh]
  have hd : 0 < min (1/12:ℝ) ((1:ℝ)/J) := lt_min (by norm_num) (by positivity)
  obtain ⟨α,β,hα,hαβ,hβsmall,hdensity⟩ :=
    exists_auxiliary_power_band (show 0<ε/(192*Real.exp 1) by positivity) hd
  have hβ : β < 1/12 := hβsmall.trans_le (min_le_left _ _)
  have hαJ : α ≤ (1:ℝ)/J := hαβ.trans (hβsmall.le.trans (min_le_right _ _))
  obtain ⟨D,hD,henergy⟩ := auxiliary_power_energy P₀ Q₀ H hP₀ hPQ hlogP hQ₀ hH₀ hH hα hαβ hβ
  let b := min 1 (ε/(4*D))
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hb1 : b ≤ 1 := min_le_left _ _
  have hbcost : D*b^2 ≤ ε/4 := by
    have hh := (le_div_iff₀ (by positivity : 0<4*D)).mp
      (show b ≤ ε/(4*D) from min_le_right _ _)
    have hb2 : b^2 ≤ b := by nlinarith only [hb,hb1]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hb2 hD.le]
  obtain ⟨T₀,hT₀,hcofactor⟩ := bin_auxiliary_cofactor hJ E₀ hE₀ hA hH hα hαβ hαJ hβ hb
  refine ⟨T₀,hT₀,?_⟩
  filter_upwards [henergy (ε/4) (by positivity),hcofactor,hdensity,
    eventually_ge_atTop (1:ℕ)] with N henergy hcofactor hdensity hN
  dsimp only at henergy ⊢
  intro x hx ζ hζ w hw S hSm hSN hSres hST
  let F := finiteWeightedCoefficient
    (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ) E₀ w
  have hmult := finiteWeightedCoefficient_multiplicative
    (binLabel (fun i : Fin (J-1) => primeBin x J (i.val+1)) ζ)
    (binLabel_isMultiplicative _ _) hE₀ w
  have hnorm : ∀ n, ‖F n‖ ≤ 1 := finiteWeightedCoefficient_norm _
    (norm_binLabel_le_one_of_norm_le _ ζ hζ) hw
  have he := henergy F (fun _ _ _ _ hcop => hmult.2 hcop) hnorm
    S N b hSm (by exact_mod_cast lt_of_lt_of_le (by norm_num : 0<1) hN) le_rfl hSN hSres
    (by
      intro k hk t ht
      apply hcofactor x hx ζ hζ w hw k hk t (hST t ht)
      obtain ⟨hlo,hhi⟩ := hSN ht
      exact abs_le.mpr ⟨hlo.le,hhi⟩)
  have hdensity' : 48*Real.exp 1*
      (((Ioc N (2*N)).filter (mrtPrimeAvoids (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)))).card:ℝ)/N ≤ ε/4 := by
    have hh := mul_le_mul_of_nonneg_left hdensity (by positivity : 0 ≤ 48*Real.exp 1)
    convert hh using 1 <;> field_simp
    norm_num
  change (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤ ε
  linarith only [he,hwidth,hbcost,hdensity']

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingCutoffError.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

noncomputable def smoothCandidateCutoff {M : ℕ} (B T : ℕ) (e : BlockCandidateIndex M) : ℝ :=
  candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e

theorem smoothCandidateCutoff_nonneg {M : ℕ} (B T : ℕ) (e : BlockCandidateIndex M) :
    0 ≤ smoothCandidateCutoff B T e := by
  change 0 ≤ amplificationBump _*amplificationBump _*amplificationBump _
  exact mul_nonneg (mul_nonneg amplificationBump.nonneg amplificationBump.nonneg) amplificationBump.nonneg

open Classical in
theorem finiteCandidateCutoff_ramp_error {B T N u M : ℕ} {δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (e : BlockCandidateIndex M)
    (hc : 0 < candidateQuotient e) :
    |finiteCandidateCutoff B T N u e-
        rampedCandidateCutoff B T δ (((u+(e.1.1.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1))) e| ≤
      smoothCandidateCutoff B T e*
        (if ((u+(e.1.1.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1)) <
              (candidateLow e : ℝ)/((T : ℝ)*candidateQuotient e) ∧
            (candidateLow e : ℝ)/((T : ℝ)*candidateQuotient e) <
              ((u+(e.1.1.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1))+δ then 1 else 0) := by
  rw [finiteCandidateCutoff_threshold hT e hc]
  let s := ((u+(e.1.1.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1))
  let x := (candidateLow e : ℝ)/((T : ℝ)*candidateQuotient e)
  change |(if s < x then smoothCandidateCutoff B T e else 0)-
      smoothCandidateCutoff B T e*countingRamp δ s x| ≤ _
  have he : (if s < x then smoothCandidateCutoff B T e else 0)-
      smoothCandidateCutoff B T e*countingRamp δ s x =
      smoothCandidateCutoff B T e*((if s < x then 1 else 0)-countingRamp δ s x) := by
    split_ifs <;> ring
  rw [he,abs_mul,abs_of_nonneg (smoothCandidateCutoff_nonneg B T e)]
  rw [abs_of_nonneg (countingRamp_sharp_error hδ s x).1]
  exact mul_le_mul_of_nonneg_left (countingRamp_sharp_error hδ s x).2
    (smoothCandidateCutoff_nonneg B T e)

open Classical in
theorem candidateSiteKernel_cutoff_error {B L T H M : ℕ} {τ C : ℝ}
    (χ ψ ω : BlockCandidateIndex M → ℝ) (i t : Fin M) (hit : i < t) (S R : Finset ℕ)
    (hω : ∀ A D, (A,D) ∈ candidatePairRepresentations B L T H τ C i t S R →
      |χ ((i,t),(A,D))-ψ ((i,t),(A,D))| ≤ ω ((i,t),(A,D))) :
    |candidateSiteKernel B L T H M τ C χ i t S R-
      candidateSiteKernel B L T H M τ C ψ i t S R| ≤
        candidateSiteKernel B L T H M τ C ω i t S R := by
  rw [candidateSiteKernel_factor_sum χ i t hit,candidateSiteKernel_factor_sum ψ i t hit,
    candidateSiteKernel_factor_sum ω i t hit,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro ab hab
  let w := candidateCoefficientFactor B L τ C (fun _ => 1) ((i,t),ab)*
    regularResidueWeight B L τ C (S \ ab.1)*regularResidueWeight B L τ C (R \ ab.2)
  have hw : 0 ≤ w := mul_nonneg (mul_nonneg
    (candidateCoefficientFactor_nonneg B L τ C (fun _ => 1) ((i,t),ab) zero_le_one)
    (regularResidueWeight_nonneg ..)) (regularResidueWeight_nonneg ..)
  have hfactor (f : BlockCandidateIndex M → ℝ) :
      candidateCoefficientFactor B L τ C f ((i,t),ab)*
        regularResidueWeight B L τ C (S \ ab.1)*regularResidueWeight B L τ C (R \ ab.2) =
      w*f ((i,t),ab) := by unfold w candidateCoefficientFactor; ring
  rw [hfactor,hfactor,hfactor,← mul_sub,abs_mul,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (hω ab.1 ab.2 hab) hw

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingShift.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

 theorem countingRamp_translate (δ s x : ℝ) :
    countingRamp δ s x = averagingRamp 0 δ (x-s) := by
  have he : min (s+δ) (max s x)-s = min δ (max 0 (x-s)) := by
    rw [← min_sub_sub_right,← max_sub_sub_right]
    simp
  unfold countingRamp averagingRamp
  rw [he]
  simp

theorem countingRamp_threshold_lipschitz {δ : ℝ} (hδ : 0 < δ) (s t x : ℝ) :
    |countingRamp δ s x-countingRamp δ t x| ≤ |s-t|/δ := by
  rw [countingRamp_translate,countingRamp_translate]
  have he := (averagingRamp_lipschitz (a := 0) hδ).dist_le_mul (x-s) (x-t)
  simp only [Real.dist_eq] at he
  change |averagingRamp 0 δ (x-s)-averagingRamp 0 δ (x-t)| ≤
    (1/(δ-0))*|(x-s)-(x-t)| at he
  simp only [sub_zero] at he
  have hs : (x-s)-(x-t) = -(s-t) := by ring
  simpa only [hs,abs_neg,one_div_mul_eq_div] using he

theorem countingRamp_block_shift {δ : ℝ} (hδ : 0 < δ) {T M : ℕ}
    (hT : 0 < T) (N u : ℕ) (i : Fin M) (x : ℝ) :
    |countingRamp δ (((u+(i.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1))) x-
      countingRamp δ ((u : ℝ)/((T : ℝ)*(N+1))) x| ≤
      (M : ℝ)/((T : ℝ)*(N+1)*δ) := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hd : (0 : ℝ) < (T : ℝ)*(N+1) := by positivity
  have hi : ((i.val+1 : ℕ) : ℝ) ≤ M := by exact_mod_cast i.isLt
  have he : (((u+(i.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1)))-
      ((u : ℝ)/((T : ℝ)*(N+1))) = ((i.val+1 : ℕ) : ℝ)/((T : ℝ)*(N+1)) := by
    push_cast
    ring
  apply (countingRamp_threshold_lipschitz hδ _ _ x).trans
  rw [he,abs_of_nonneg (by positivity),div_div]
  exact div_le_div_of_nonneg_right hi (by positivity)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/EndpointCountingCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

noncomputable def endpointRampedCutoff {M : ℕ} (B T N u : ℕ) (δ : ℝ)
    (e : BlockCandidateIndex M) : ℝ :=
  rampedCandidateCutoff B T δ (((u+(e.1.1.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1))) e

open Classical in
noncomputable def endpointBandCutoff {M : ℕ} (B T N u : ℕ) (δ : ℝ)
    (e : BlockCandidateIndex M) : ℝ :=
  smoothCandidateCutoff B T e*
    (if ((u+(e.1.1.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1)) <
          (candidateLow e : ℝ)/((T : ℝ)*candidateQuotient e) ∧
        (candidateLow e : ℝ)/((T : ℝ)*candidateQuotient e) <
          ((u+(e.1.1.val+1) : ℕ) : ℝ)/((T : ℝ)*(N+1))+δ then 1 else 0)

open Classical in
theorem candidateSiteKernel_const_mul {B L T H M : ℕ} {τ C : ℝ}
    (χ : BlockCandidateIndex M → ℝ) (r : ℝ) (i t : Fin M) (hit : i < t) (S R : Finset ℕ) :
    candidateSiteKernel B L T H M τ C (fun e => r*χ e) i t S R =
      r*candidateSiteKernel B L T H M τ C χ i t S R := by
  rw [candidateSiteKernel_factor_sum _ i t hit,candidateSiteKernel_factor_sum χ i t hit,mul_sum]
  apply sum_congr rfl
  intro ab _
  unfold candidateCoefficientFactor
  ring

open Classical in
theorem finite_endpoint_ramp_kernel_error {B L T H M N u : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (i t : Fin M) (hit : i < t) (S R : Finset ℕ) :
    |candidateSiteKernel B L T H M τ C (finiteCandidateCutoff B T N u) i t S R-
      candidateSiteKernel B L T H M τ C (endpointRampedCutoff B T N u δ) i t S R| ≤
        candidateSiteKernel B L T H M τ C (endpointBandCutoff B T N u δ) i t S R := by
  apply candidateSiteKernel_cutoff_error _ _ _ i t hit S R
  intro A D hAD
  have ha := (mem_filter.mp hAD).2
  exact finiteCandidateCutoff_ramp_error hT hδ ((i,t),(A,D)) ha.2.2.2.1

open Classical in
theorem endpoint_origin_ramp_kernel_error {B L T H M N u : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (i t : Fin M) (hit : i < t) (S R : Finset ℕ) :
    |candidateSiteKernel B L T H M τ C (endpointRampedCutoff B T N u δ) i t S R-
      candidateSiteKernel B L T H M τ C
        (rampedCandidateCutoff B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) i t S R| ≤
      ((M : ℝ)/((T : ℝ)*(N+1)*δ))*
        candidateSiteKernel B L T H M τ C (smoothCandidateCutoff B T) i t S R := by
  rw [← candidateSiteKernel_const_mul _ _ i t hit]
  apply candidateSiteKernel_cutoff_error _ _ _ i t hit S R
  intro A D _
  change |smoothCandidateCutoff B T ((i,t),(A,D))*_-
    smoothCandidateCutoff B T ((i,t),(A,D))*_| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg (smoothCandidateCutoff_nonneg B T ((i,t),(A,D)))]
  exact (mul_le_mul_of_nonneg_left
    (countingRamp_block_shift hδ hT N u i
      ((candidateLow ((i,t),(A,D)) : ℝ)/(T*candidateQuotient ((i,t),(A,D)))))
    (smoothCandidateCutoff_nonneg B T ((i,t),(A,D)))).trans_eq (mul_comm _ _)

open Classical in
theorem finite_origin_ramp_kernel_error {B L T H M N u : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (i t : Fin M) (hit : i < t) (S R : Finset ℕ) :
    |candidateSiteKernel B L T H M τ C (finiteCandidateCutoff B T N u) i t S R-
      candidateSiteKernel B L T H M τ C
        (rampedCandidateCutoff B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) i t S R| ≤
      candidateSiteKernel B L T H M τ C (endpointBandCutoff B T N u δ) i t S R+
      ((M : ℝ)/((T : ℝ)*(N+1)*δ))*
        candidateSiteKernel B L T H M τ C (smoothCandidateCutoff B T) i t S R :=
  (abs_sub_le _ (candidateSiteKernel B L T H M τ C (endpointRampedCutoff B T N u δ) i t S R) _).trans
    (add_le_add (finite_endpoint_ramp_kernel_error hT hδ i t hit S R)
      (endpoint_origin_ramp_kernel_error hT hδ i t hit S R))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PeriodicCandidateCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
noncomputable def baseCandidateContribution (B L T H M : ℕ) (τ C : ℝ)
    (e : BlockCandidateIndex M) (u : ℕ) : ℝ :=
  if e ∈ blockCandidates B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1))) then
    candidateMeanWeight B L τ C (fun i => coefficientPrimeSet B (u+(i.val+1)))
      (smoothCandidateCutoff B T) e else 0

theorem baseCandidateContribution_nonneg (B L T H M : ℕ) (τ C : ℝ)
    (e : BlockCandidateIndex M) (u : ℕ) : 0 ≤ baseCandidateContribution B L T H M τ C e u := by
  unfold baseCandidateContribution
  split_ifs
  · exact candidateMeanWeight_nonneg B L τ C _ _ (smoothCandidateCutoff_nonneg B T) e
  · exact le_rfl

theorem baseCandidateContribution_modEq {B L T H M u v : ℕ} {τ C : ℝ}
    (h : u ≡ v [MOD auxiliarySquarePeriod B]) (e : BlockCandidateIndex M) :
    baseCandidateContribution B L T H M τ C e u = baseCandidateContribution B L T H M τ C e v := by
  have he := blockPrimeSites_modEq (M := M) h
  unfold baseCandidateContribution
  rw [he]

noncomputable def residueBaseContribution (B L T H M : ℕ) (τ C : ℝ)
    (e : BlockCandidateIndex M) (r : ZMod (auxiliarySquarePeriod B)) : ℝ :=
  baseCandidateContribution B L T H M τ C e r.val

theorem residueBaseContribution_natCast (B L T H M : ℕ) (τ C : ℝ)
    (e : BlockCandidateIndex M) (u : ℕ) :
    residueBaseContribution B L T H M τ C e u = baseCandidateContribution B L T H M τ C e u := by
  unfold residueBaseContribution
  rw [ZMod.val_natCast]
  exact baseCandidateContribution_modEq (Nat.mod_modEq u _) e

open Classical in
theorem baseCandidateContribution_ramp_error {B L T H M : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (e : BlockCandidateIndex M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℕ,
      (∑ u ∈ range K, baseCandidateContribution B L T H M τ C e u*
        |(if ((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)) <
            (candidateLow e : ℝ)/(T*candidateQuotient e) then 1 else 0)-
          countingRamp δ (((u : ℝ)+(e.1.1.val+1))/((T : ℝ)*(N+1)))
            ((candidateLow e : ℝ)/(T*candidateQuotient e))|)/(N : ℝ) <
        (T : ℝ)*δ*((∑ r, residueBaseContribution B L T H M τ C e r)/(auxiliarySquarePeriod B : ℝ))+ε := by
  let f := residueBaseContribution B L T H M τ C e
  have hf : ∀ r, 0 ≤ f r := fun r => baseCandidateContribution_nonneg B L T H M τ C e r.val
  have hA : 0 ≤ ∑ r, f r := sum_nonneg (fun r _ => hf r)
  have hb : ∀ r, 0 ≤ f r ∧ f r ≤ ∑ r, f r := fun r =>
    ⟨hf r,single_le_sum (fun r _ => hf r) (mem_univ r)⟩
  filter_upwards [periodic_counting_ramp_error_eventually f hA hb hδ hT hε] with N hN
  intro K
  simpa only [f,residueBaseContribution_natCast] using
    hN (e.1.1.val+1) ((candidateLow e : ℝ)/(T*candidateQuotient e)) K

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingUpperVariation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem counting_lag_upper_variation
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ (T H U : ℕ) (σ : ℝ),
      0 < T → 0 < U → U ≤ T → Real.log T ≤ (B : ℝ)/10 → η*T ≤ H → |σ| ≤ 3 → ∀ a b : Fin m,
      finiteCoefficientVariation (cutLagWeight H U
        (fun j => countingTermCoefficient P d m B j c D T σ a b/(j : ℝ))) T ≤ C/T := by
  obtain ⟨A,L,hA,hL,hreg⟩ := counting_normalized_coefficient_regular hM hMP P d hm c hc D hη
  refine ⟨2*A+L,by positivity,?_⟩
  filter_upwards [hreg] with B hB
  intro T H U σ hT hU hUT hlog hH hσ a b
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  let f := fun j => countingTermCoefficient P d m B j c D T σ a b
  have he (j : ℕ) : f j/(j : ℝ) = ((T : ℝ)/j*f j)/T := by field_simp
  have hj (j : ℕ) (hh : H < j) : η*(T : ℝ) ≤ j := hH.trans (by exact_mod_cast hh.le)
  apply cutLagWeight_upper_variation H U T _ hT hU hUT hA hL
  · intro j hh _
    rw [he,abs_div,abs_of_pos hTr]
    exact div_le_div_of_nonneg_right (hB j j T σ hT1 hlog (hj j hh) (hj j hh) hσ a b).1 hTr.le
  · intro j hh _
    rw [he,he,← sub_div,abs_div,abs_of_pos hTr]
    have hj' : η*(T : ℝ) ≤ (j+1 : ℕ) := (hj j hh).trans (by norm_cast; omega)
    have hv := (hB j (j+1) T σ hT1 hlog (hj j hh) hj' hσ a b).2
    have habs : |(j : ℝ)-(j+1 : ℕ)| = 1 := by push_cast; ring_nf; norm_num
    rw [habs,mul_one] at hv
    exact (div_le_div_of_nonneg_right hv hTr.le).trans_eq (by ring)

theorem counting_lag_upper_weight_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ B : ℕ in atTop, ∀ (T H U : ℕ) (σ : ℝ),
      0 < T → Real.log T ≤ (B : ℝ)/10 → η*T ≤ H → |σ| ≤ 3 → ∀ (a b : Fin m) (j : ℕ),
      |cutLagWeight H U (fun k => countingTermCoefficient P d m B k c D T σ a b/(k : ℝ)) j| ≤ A/T := by
  obtain ⟨A,hA,hbound⟩ := countingTermCoefficient_bounded hM hMP P d hm c hc D
  refine ⟨A/η,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T H U σ hT hlog hH hσ a b j
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  unfold cutLagWeight
  split_ifs with hj
  · have hjr : η*(T : ℝ) ≤ j := hH.trans (by exact_mod_cast hj.1.le)
    have hj0 : (0 : ℝ) < j := (mul_pos hη hTr).trans_le hjr
    rw [abs_div,abs_of_pos hj0]
    calc
      _ ≤ A/(j : ℝ) := div_le_div_of_nonneg_right (hB j T σ hT1 hlog hσ a b) hj0.le
      _ ≤ A/(η*T) := div_le_div_of_nonneg_left hA (mul_pos hη hTr) hjr
      _ = _ := by ring
  · rw [abs_zero]
    positivity

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/TwistedExceptionalEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology

theorem twisted_exceptional_energy (P₀ Q₀ : ℝ)
    (hP₀ : 2*Real.exp 1 ≤ P₀) (hPQ : P₀ ≤ Q₀)
    (hlogP : 1 ≤ Real.log P₀) (hQ₀ : 1 ≤ Real.log Q₀)
    (hH₀ : 2 ≤ mrtBaseResolution P₀ Q₀ (1/12))
    {ι : Type*} [Fintype ι] {J : ℕ} (hJ : 0 < J) (j : ι → ℕ) (hj : ∀ i, 1 ≤ j i)
    (E₀ : Finset ℕ) (hE₀ : ∀ p ∈ E₀, p.Prime)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let B := canonicalMellinBands P₀ Q₀ (1/12)
      let L := mellinBandCount Q₀ (Real.sqrt (Real.log (N:ℝ))) hQ₀
      ∀ x : ℝ, (N:ℝ)/A ≤ x → ∀ (m : ℕ) (a : ι → Fin m) (w : ℕ → ℝ),
      (∀ p ∈ E₀, 0 ≤ w p ∧ w p ≤ 1) →
      let F := twistedWeightedBinInterpolant (fun i => primeBin x J (j i))
        (finitePrimeWeight E₀ w) a χ
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ Set.Ioc (-(N:ℝ)) N →
      S ⊆ mrtNoSmallBand B.bins (B.polynomial F) B.threshold L →
      (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤ ε := by
  let H := max 2 (90112*Real.exp 1/ε)
  have hH : 2 ≤ H := le_max_left _ _
  have hHpos : 0 < H := by linarith
  have hwidth : 22528*Real.exp 1/H ≤ ε/4 := by
    apply (div_le_iff₀ hHpos).mpr
    have hh := (div_le_iff₀ hε).mp (show 90112*Real.exp 1/ε ≤ H from le_max_right _ _)
    nlinarith only [hh]
  have hd : 0 < min (1/12:ℝ) ((1:ℝ)/J) := lt_min (by norm_num) (by positivity)
  obtain ⟨α,β,hα,hαβ,hβsmall,hdensity⟩ :=
    exists_auxiliary_power_band (show 0<ε/(192*Real.exp 1) by positivity) hd
  have hβ : β < 1/12 := hβsmall.trans_le (min_le_left _ _)
  have hαJ : α ≤ (1:ℝ)/J := hαβ.trans (hβsmall.le.trans (min_le_right _ _))
  obtain ⟨D,hD,henergy⟩ := auxiliary_power_energy P₀ Q₀ H hP₀ hPQ hlogP hQ₀ hH₀ hH hα hαβ hβ
  let b := min 1 (ε/(4*D))
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hb1 : b ≤ 1 := min_le_left _ _
  have hbcost : D*b^2 ≤ ε/4 := by
    have hh := (le_div_iff₀ (by positivity : 0<4*D)).mp
      (show b ≤ ε/(4*D) from min_le_right _ _)
    have hb2 : b^2 ≤ b := by nlinarith only [hb,hb1]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hb2 hD.le]
  filter_upwards [henergy (ε/4) (by positivity),
    twisted_auxiliary_cofactor hJ j hj E₀ hE₀ hA hH hα hαβ hαJ hβ χ hχ hb,
    hdensity,eventually_ge_atTop (1:ℕ)] with N henergy hcofactor hdensity hN
  dsimp only at henergy ⊢
  intro x hx m a w hw S hSm hSN hSres
  let F := twistedWeightedBinInterpolant (fun i => primeBin x J (j i))
    (finitePrimeWeight E₀ w) a χ
  have hmult : F.IsMultiplicative := twistedWeightedBinInterpolant_multiplicative _ _
    (finitePrimeWeight_multiplicative hE₀ w) a χ
  have hnorm : ∀ n, ‖F n‖ ≤ 1 := by
    intro n
    apply twistedWeightedBinInterpolant_norm_le _ _ _ a χ n
    intro v
    rw [abs_of_nonneg (finitePrimeWeight_bounds hw v).1]
    exact (finitePrimeWeight_bounds hw v).2
  have he := henergy F (fun _ _ _ _ hcop => hmult.2 hcop) hnorm
    S N b hSm (by exact_mod_cast lt_of_lt_of_le (by norm_num : 0<1) hN) le_rfl hSN hSres
    (by
      intro k hk t ht
      apply hcofactor x hx m a w hw k hk t
      obtain ⟨hlo,hhi⟩ := hSN ht
      exact abs_le.mpr ⟨hlo.le,hhi⟩)
  have hdensity' : 48*Real.exp 1*
      (((Ioc N (2*N)).filter (mrtPrimeAvoids (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)))).card:ℝ)/N ≤ ε/4 := by
    have hh := mul_le_mul_of_nonneg_left hdensity (by positivity : 0 ≤ 48*Real.exp 1)
    convert hh using 1 <;> field_simp
    norm_num
  change (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤ ε
  linarith only [he,hwidth,hbcost,hdensity']

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingSiteTest.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical PublishedInputs

theorem finiteExpectation_swap {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (F : A → B → ℝ) :
    finiteExpectation p (fun a => finiteExpectation q (F a)) =
      finiteExpectation q (fun b => finiteExpectation p (fun a => F a b)) := by
  unfold finiteExpectation
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  ring

noncomputable def countingSiteError (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C w : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (i k : Fin M) (a b : (auxiliaryPrimes B).powerset) : ℝ :=
  latentPrimeSiteKernel B L T H M τ C (rampedCandidateCutoff B T w σ) i k a b-
    countingSiteModel P m B L T H M τ C c D σ i k a b

theorem countingSiteError_symm (P : MvPolynomial (Fin 4) ℝ)
    (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C w : ℝ)
    (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (i k : Fin M) (a b : (auxiliaryPrimes B).powerset) :
    countingSiteError P m B L T H M τ C w c D σ i k a b =
      countingSiteError P m B L T H M τ C w c D σ k i b a := by
  unfold countingSiteError latentPrimeSiteKernel
  rw [candidateSiteKernel_symm,countingSiteModel_symm]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingSiteTestBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical PublishedInputs

theorem countingSiteError_pair_bound
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L T H M : ℕ) (τ C w : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) (σ r : ℝ) (hT : 0 < T) (hr : 0 ≤ r)
    (happrox : ∀ i k : Fin M, i < k → H < k.val-i.val → k.val-i.val < T →
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      (T : ℝ)*|subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
          (subsetSiteTest (auxiliaryPrimes B) h)
          (candidateSiteKernel B L T H M τ C (rampedCandidateCutoff B T w σ) i k)-
        subsetKernelBilinear B (subsetSiteTest (auxiliaryPrimes B) g)
          (subsetSiteTest (auxiliaryPrimes B) h)
          (countingCandidateModel P m B L (k.val-i.val) τ C c D T σ)| ≤
        r*singularFactor 24 (k.val-i.val))
    (i k : Fin M) (g h : (auxiliaryPrimes B).powerset → ℝ)
    (hg : ∀ a, |g a| ≤ 1) (hh : ∀ b, |h b| ≤ 1) :
    |finiteExpectation (independentPrimeSetMass B) (fun a =>
      finiteExpectation (independentPrimeSetMass B) (fun b =>
        countingSiteError P m B L T H M τ C w c D σ i k a b*g a*h b))| ≤ lagEnvelope T r i k := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hf (i k : Fin M) (hik : i < k) (g h : (auxiliaryPrimes B).powerset → ℝ)
      (hg : ∀ a, |g a| ≤ 1) (hh : ∀ b, |h b| ≤ 1) :
      |finiteExpectation (independentPrimeSetMass B) (fun a =>
        finiteExpectation (independentPrimeSetMass B) (fun b =>
          countingSiteError P m B L T H M τ C w c D σ i k a b*g a*h b))| ≤ lagEnvelope T r i k := by
    by_cases ha : H < k.val-i.val ∧ k.val-i.val < T
    · have hp := subset_pair_error_of_boolean_tests B
        (candidateSiteKernel B L T H M τ C (rampedCandidateCutoff B T w σ) i k)
        (countingCandidateModel P m B L (k.val-i.val) τ C c D T σ)
        (fun g h hg hh => (le_div_iff₀ hTr).mpr (by
          simpa only [mul_comm] using happrox i k hik ha.1 ha.2 g h hg hh)) g h hg hh
      have he : lagEnvelope T r i k = (r*singularFactor 24 (k.val-i.val))/(T : ℝ) := by
        rw [lagEnvelope,ite_eq_left ⟨ne_of_lt hik,by simpa [Nat.dist_eq_sub_of_le hik.le] using ha.2⟩,
          Nat.dist_eq_sub_of_le hik.le]
        ring
      rw [he]
      simpa only [countingSiteError,latentPrimeSiteKernel,countingSiteModel,hik,ite_true,ha,and_self] using hp
    · have hz (a b : (auxiliaryPrimes B).powerset) :
          countingSiteError P m B L T H M τ C w c D σ i k a b = 0 := by
        have hzero : candidateSiteKernel B L T H M τ C (rampedCandidateCutoff B T w σ) i k a.val b.val = 0 := by
          by_cases hs : k.val-i.val ≤ H
          · exact candidateSiteKernel_zero_of_short _ i k _ _ (by
              simpa only [Nat.dist_eq_sub_of_le hik.le] using hs)
          · have hfar : T ≤ k.val-i.val := by omega
            exact candidateSiteKernel_zero_of_far _ i k _ _ (by
              simpa only [Nat.dist_eq_sub_of_le hik.le] using hfar)
        simp only [countingSiteError,latentPrimeSiteKernel,hzero,countingSiteModel,hik,ite_true,ha,ite_false,sub_self]
      simp only [hz,zero_mul,finiteExpectation,mul_zero,sum_const_zero,abs_zero]
      exact lagEnvelope_nonneg T hr i k
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact hf i k hik g h hg hh
  · simp only [countingSiteError,latentPrimeSiteKernel,candidateSiteKernel_diag,countingSiteModel_diag,
      sub_self,zero_mul,finiteExpectation,mul_zero,sum_const_zero,abs_zero,lagEnvelope,
      ne_eq,not_true_eq_false,false_and,ite_false,le_refl]
  · have he : finiteExpectation (independentPrimeSetMass B) (fun a =>
        finiteExpectation (independentPrimeSetMass B) (fun b =>
          countingSiteError P m B L T H M τ C w c D σ i k a b*g a*h b)) =
        finiteExpectation (independentPrimeSetMass B) (fun b =>
          finiteExpectation (independentPrimeSetMass B) (fun a =>
            countingSiteError P m B L T H M τ C w c D σ k i b a*h b*g a)) := by
      rw [finiteExpectation_swap]
      apply congrArg (finiteExpectation (independentPrimeSetMass B))
      funext b
      apply congrArg (finiteExpectation (independentPrimeSetMass B))
      funext a
      rw [countingSiteError_symm]
      ring
    rw [he]
    simpa only [lagEnvelope,Nat.dist_comm,ne_comm] using hf k i hki h g hh hg

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/LagEnvelopeTests.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset PublishedInputs

variable {M T : ℕ} {A : Type*} [Fintype A]

theorem siteTestMean_le_lag_envelope (hT : 0 < T) {r : ℝ} (hr : 0 ≤ r)
    (p : Fin M → A → ℝ) (hpone : ∀ i, ∑ a, p i a = 1)
    (E : Fin M → Fin M → A → A → ℝ) (hdiag : ∀ i a, E i i a a = 0)
    (hpair : ∀ i j, i ≠ j → ∀ g h : A → ℝ,
      (∀ a, |g a| ≤ 1) → (∀ b, |h b| ≤ 1) →
      |finiteExpectation (p i) (fun a => finiteExpectation (p j)
        (fun b => E i j a b*g a*h b))| ≤ lagEnvelope T r i j)
    (g h : Fin M → A → ℝ) (hg : ∀ i a, |g i a| ≤ 1) (hh : ∀ i a, |h i a| ≤ 1) :
    siteTestMean p E g h ≤ (M : ℝ)*(2*r*Real.exp 24) := by
  simpa only [Fintype.card_fin] using siteTestMean_le_of_pair_rows p hpone E hdiag (lagEnvelope T r)
    (fun i => lagEnvelope_nonneg T hr i i)
    (fun i j hij g h hg hh => (le_abs_self _).trans (hpair i j hij g h hg hh))
    (fun i => lagEnvelope_row_sum hT hr i) g h hg hh

end JointDickman

end OAI

end
