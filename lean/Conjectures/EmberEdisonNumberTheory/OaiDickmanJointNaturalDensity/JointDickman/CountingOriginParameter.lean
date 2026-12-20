import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LagEnvelopeTests
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.DistanceLagSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesApproximation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CountingKernelBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BaseCandidateMassBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortAffineLimit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BlockMatrixIndices
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleBigO
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BlockOriginSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CutNormParameter
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.KernelDifferenceMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SamplingComparisonLimit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseShiftedShort
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PeriodicAverages
import Mathlib.Topology.Instances.Nat
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsetPairTests

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingPeriodicModel.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def countingCandidateWithSeries (F : ℕ → ℝ)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L j : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) (T σ : ℝ) (S R : Finset ℕ) : ℝ :=
  (independentRootMean B L τ C*(F j/(j : ℝ)))*
    subsetPrimeModel B (fun x y => countingPrimeKernel P m B j c D T σ y x) S R

noncomputable def countingSiteWithSeries (F : ℕ → ℝ)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L T H M : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
    (i k : Fin M) (a b : (auxiliaryPrimes B).powerset) : ℝ :=
  if i < k then
    if H < k.val-i.val ∧ k.val-i.val < T then
      countingCandidateWithSeries F P m B L (k.val-i.val) τ C c D T σ a.val b.val else 0
  else if k < i then
    if H < i.val-k.val ∧ i.val-k.val < T then
      countingCandidateWithSeries F P m B L (i.val-k.val) τ C c D T σ b.val a.val else 0
  else 0

theorem countingSiteWithSeries_original
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L T H M : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ) :
    countingSiteWithSeries singularSeries P m B L T H M τ C c D σ =
      countingSiteModel P m B L T H M τ C c D σ := rfl

theorem countingCandidateWithSeries_difference
    (F G : ℕ → ℝ) (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L j : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) {T σ K : ℝ}
    (hK : ∀ x y, |countingPrimeKernel P m B j c D T σ x y| ≤ K)
    (S R : Finset ℕ) :
    |countingCandidateWithSeries F P m B L j τ C c D T σ S R-
      countingCandidateWithSeries G P m B L j τ C c D T σ S R| ≤
      (independentRootMean B L τ C/(j : ℝ))*|F j-G j| *K := by
  have hr := independentRootMean_nonneg B L τ C
  have he : countingCandidateWithSeries F P m B L j τ C c D T σ S R-
      countingCandidateWithSeries G P m B L j τ C c D T σ S R =
      (independentRootMean B L τ C/(j : ℝ))*(F j-G j)*
        subsetPrimeModel B (fun x y => countingPrimeKernel P m B j c D T σ y x) S R := by
    unfold countingCandidateWithSeries
    ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg (div_nonneg hr (Nat.cast_nonneg j))]
  exact mul_le_mul_of_nonneg_left (hK _ _) (mul_nonneg (by positivity) (abs_nonneg _))

theorem countingSiteWithSeries_difference
    (F G : ℕ → ℝ) (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L T H M : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) {σ η K : ℝ}
    (hT : 0 < T) (hη : 0 < η) (hK : 0 ≤ K) (hH : η*T ≤ H)
    (hbound : ∀ j : ℕ, H < j → j < T →
      ∀ x y, |countingPrimeKernel P m B j c D T σ x y| ≤ K)
    (i k : Fin M) (a b : (auxiliaryPrimes B).powerset) :
    |countingSiteWithSeries F P m B L T H M τ C c D σ i k a b-
      countingSiteWithSeries G P m B L T H M τ C c D σ i k a b| ≤
      if i ≠ k ∧ Nat.dist i.val k.val < T then
        (independentRootMean B L τ C*K/(η*T))*|F (Nat.dist i.val k.val)-G (Nat.dist i.val k.val)|
      else 0 := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hr := independentRootMean_nonneg B L τ C
  have hc (j : ℕ) (hj : H < j) (hjt : j < T) (a b : Finset ℕ) :
      |countingCandidateWithSeries F P m B L j τ C c D T σ a b-
        countingCandidateWithSeries G P m B L j τ C c D T σ a b| ≤
        (independentRootMean B L τ C*K/(η*T))*|F j-G j| := by
    have hjr : η*(T : ℝ) ≤ j := hH.trans (by exact_mod_cast hj.le)
    have hj0 : (0 : ℝ) < j := (mul_pos hη hTr).trans_le hjr
    have hdiv := one_div_le_one_div_of_le (mul_pos hη hTr) hjr
    have hmul := mul_le_mul_of_nonneg_left hdiv (mul_nonneg (mul_nonneg hr hK) (abs_nonneg (F j-G j)))
    calc
      _ ≤ (independentRootMean B L τ C/(j : ℝ))*|F j-G j| *K :=
        countingCandidateWithSeries_difference F G P m B L j τ C c D (hbound j hj hjt) a b
      _ ≤ _ := by convert hmul using 1 <;> ring
  unfold countingSiteWithSeries
  rcases lt_trichotomy i k with hik | rfl | hki
  · rw [ite_eq_left hik,ite_eq_left hik,Nat.dist_eq_sub_of_le hik.le]
    by_cases h : H < k.val-i.val ∧ k.val-i.val < T
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left ⟨ne_of_lt hik,h.2⟩]
      exact hc _ h.1 h.2 _ _
    · rw [ite_eq_right h,ite_eq_right h,sub_self,abs_zero]
      split_ifs <;> positivity
  · simp
  · rw [ite_eq_right (not_lt_of_ge hki.le),ite_eq_right (not_lt_of_ge hki.le),ite_eq_left hki,ite_eq_left hki,
      Nat.dist_eq_sub_of_le_right hki.le]
    by_cases h : H < i.val-k.val ∧ i.val-k.val < T
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left ⟨Ne.symm (ne_of_lt hki),h.2⟩]
      exact hc _ h.1 h.2 _ _
    · rw [ite_eq_right h,ite_eq_right h,sub_self,abs_zero]
      split_ifs <;> positivity

theorem countingSiteWithSeries_cut_error
    (F G : ℕ → ℝ) (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L T H M : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) {σ η K R δ : ℝ}
    (hT : 0 < T) (hM : 0 < M) (hη : 0 < η) (hK : 0 ≤ K)
    (hroot : independentRootMean B L τ C ≤ R) (hH : η*T ≤ H)
    (hbound : ∀ j : ℕ, H < j → j < T →
      ∀ x y, |countingPrimeKernel P m B j c D T σ x y| ≤ K)
    (hmean : ∑ j ∈ Ioc 0 T, |F j-G j| ≤ δ*T)
    (x : Fin M → (auxiliaryPrimes B).powerset) :
    kernelCutNorm (realizedSiteKernel
      (fun i k a b => countingSiteWithSeries F P m B L T H M τ C c D σ i k a b-
        countingSiteWithSeries G P m B L T H M τ C c D σ i k a b) x) ≤ 2*R*K*δ/η := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hr := independentRootMean_nonneg B L τ C
  have hrow (i : Fin M) :
      (∑ k, |countingSiteWithSeries F P m B L T H M τ C c D σ i k (x i) (x k)-
        countingSiteWithSeries G P m B L T H M τ C c D σ i k (x i) (x k)|) ≤
        2*R*K*δ/η := by
    calc
      _ ≤ ∑ k, if i ≠ k ∧ Nat.dist i.val k.val < T then
          (independentRootMean B L τ C*K/(η*T))*|F (Nat.dist i.val k.val)-G (Nat.dist i.val k.val)| else 0 :=
        sum_le_sum (fun k _ => countingSiteWithSeries_difference F G P m B L T H M τ C c D
          hT hη hK hH hbound i k (x i) (x k))
      _ = (independentRootMean B L τ C*K/(η*T))*
          (∑ k : Fin M, if i ≠ k ∧ Nat.dist i.val k.val < T then
            |F (Nat.dist i.val k.val)-G (Nat.dist i.val k.val)| else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        split_ifs <;> simp
      _ ≤ (independentRootMean B L τ C*K/(η*T))*(2*(δ*T)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (distance_lag_sum i T (fun j => |F j-G j|) (fun _ => abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hmean (by norm_num))
      _ ≤ (R*K/(η*T))*(2*(δ*T)) := by
        have hδT : 0 ≤ δ*(T : ℝ) := (sum_nonneg (fun j _ => abs_nonneg (F j-G j))).trans hmean
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hroot hK) (by positivity)
      _ = _ := by field_simp
  apply (kernelCutNorm_le_absolute_mass _).trans
  unfold kernelAbsoluteMass realizedSiteKernel
  simp only [Fintype.card_fin]
  apply (div_le_iff₀ hMr).mpr
  calc
    _ ≤ ∑ _i : Fin M, 2*R*K*δ/η := sum_le_sum (fun i _ => hrow i)
    _ = _ := by simp; ring

theorem countingSiteModel_periodic_approximation
    (hMP : PublishedInputs.PrimeProductMertensInput) {R K η ε : ℝ}
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hη : 0 < η) (hε : 0 < ε) :
    ∃ (q : ℕ) (_ : NeZero q) (F : ZMod q → ℝ),
      ∀ (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
        (B L T H M : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
        (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ),
        0 < T → 0 < M → independentRootMean B L τ C ≤ R → η*T ≤ H →
        (∀ j : ℕ, H < j → j < T →
          ∀ x y, |countingPrimeKernel P m B j c D T σ x y| ≤ K) →
        ∀ x : Fin M → (auxiliaryPrimes B).powerset,
        kernelCutNorm (realizedSiteKernel
          (fun i k a b => countingSiteModel P m B L T H M τ C c D σ i k a b-
            countingSiteWithSeries (fun j => F (j : ZMod q)) P m B L T H M τ C c D σ i k a b) x) ≤ ε := by
  let δ := ε*η/(2*(R+1)*(K+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨q,hq,F,hF⟩ := singularSeries_periodic_approximation hMP hδ
  refine ⟨q,hq,F,?_⟩
  intro P m B L T H M τ C c D σ hT hM hroot hH hbound x
  rw [← countingSiteWithSeries_original]
  apply (countingSiteWithSeries_cut_error singularSeries (fun j => F (j : ZMod q))
    P m B L T H M τ C c D hT hM hη hK hroot hH hbound (hF T) x).trans
  have hprod : R*K ≤ (R+1)*(K+1) := by nlinarith
  calc
    2*R*K*δ/η = ε*(R*K/((R+1)*(K+1))) := by dsimp [δ]; field_simp
    _ ≤ ε*1 := mul_le_mul_of_nonneg_left
      ((div_le_one (by positivity : 0 < (R+1)*(K+1))).mpr hprod) hε.le
    _ = ε := mul_one _

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingArithmeticCoefficient.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem coefficientPrimeSet_feature_input (B n : ℕ) :
    (fun p : auxiliaryPrimes B => decide (p.val ∈ coefficientPrimeSet B n)) =
      (fun p : auxiliaryPrimes B => decide (p.val ∣ n)) := by
  funext p
  simp only [coefficientPrimeSet,mem_filter,p.property,true_and]

theorem countingCandidateWithSeries_arithmetic (F : ℕ → ℝ)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L j : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) (T σ : ℝ) {n v : ℕ} (hn : n ≠ 0) (hv : v ≠ 0) :
    countingCandidateWithSeries F P m B L j τ C c D T σ
      (coefficientPrimeSet B n) (coefficientPrimeSet B v) =
    (independentRootMean B L τ C*(F j/(j : ℝ)))*
      ∑ d ∈ P.support, ∑ a, ∑ b, countingTermCoefficient P d (m d) B j (c d) (D d) T σ a b*
        primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature (m d) B a) v*
        primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature (m d) B b) n := by
  unfold countingCandidateWithSeries subsetPrimeModel
  rw [coefficientPrimeSet_feature_input,coefficientPrimeSet_feature_input]
  dsimp only
  rw [countingPrimeKernel_coefficients]
  simp only [primeSiteWeight_apply _ _ hn,primeSiteWeight_apply _ _ hv]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/TwistedInterpolantShort.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory PublishedInputs
open scoped Classical Topology

theorem twisted_interpolant_short {ι : Type*} [Fintype ι]
    {J : ℕ} (hJ : 0<J) (j : ι → ℕ) (hj : ∀ i, 1≤j i)
    (P : ℕ → Finset ℕ) (hP : ∀ B p, p∈P B → p.Prime)
    (w : ℕ → ℕ → ℝ) (hw : ∀ B p, p∈P B → 0≤w B p ∧ w B p≤1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ≠1)
    (m : ℕ) (a : ι → Fin m) (A H scale : ℕ → ℝ) (hA : ∀ B, 0<A B)
    (hH : Tendsto H atTop atTop) (hscale : Tendsto scale atTop atTop) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖complexShortAverage (twistedWeightedBinInterpolant
          (fun i => primeBin (scale n) J (j i)) (finitePrimeWeight (P B) (w B)) a χ) (H B) z‖^2)<ε := by
  obtain ⟨C,hC,hs⟩ := twisted_bin_spectral hJ j hj
  let f B x := twistedWeightedBinInterpolant (fun i => primeBin x J (j i))
    (finitePrimeWeight (P B) (w B)) a χ
  have hf : ∀ B x n, ‖f B x n‖≤1 := by
    intro B x n
    apply twistedWeightedBinInterpolant_norm_le
    intro v
    rw [abs_of_nonneg (finitePrimeWeight_bounds (hw B) v).1]
    exact (finitePrimeWeight_bounds (hw B) v).2
  have hpos : ∀ᶠ B in atTop, 0≤4/H B+canonicalAffineBase C (H B) ∧
      0≤canonicalAffineSlope C (H B)+32*Real.exp 1 := by
    filter_upwards [hH.eventually (canonical_affine_nonneg hC.le),hH.eventually_gt_atTop 0] with B hpos hHB
    exact ⟨add_nonneg (by positivity) hpos.1,add_nonneg hpos.2 (by positivity)⟩
  have hbudget := (canonical_affine_application_budget C 4 1 (32*Real.exp 1)).comp hH
  simp only [one_mul] at hbudget
  have hspec : ∀ᶠ B in atTop, ∀ᶠ x : ℝ in atTop, ∀ N : ℕ,
      (A B/2)*x≤N → (N:ℝ)≤(2*A B)*x → ∀ T : ℝ, 1≤T →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) (f B x) t‖^2) ≤
        4/H B+canonicalAffineBase C (H B)+(canonicalAffineSlope C (H B)+32*Real.exp 1)*T/N := by
    filter_upwards [hH.eventually hs] with B hsB
    have hAB := hA B
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hsB (P B) (hP B) q χ hχ (2*A B) (by positivity))
    filter_upwards [eventually_ge_atTop ((M:ℝ)/(A B/2))] with x hx
    intro N hlo hhi T hT
    have hMN : M≤N := by
      have hh := (div_le_iff₀ (show 0<A B/2 by positivity)).mp hx
      have hn : (M:ℝ)≤N := hh.trans (by nlinarith only [hlo])
      exact_mod_cast hn
    exact hM N hMN x ((div_le_iff₀ (by positivity)).mpr (by nlinarith only [hhi]))
      m a (w B) (hw B) T hT
  have he := shortAverage_iterated_affine f hf A H
    (fun B => 4/H B+canonicalAffineBase C (H B))
    (fun B => canonicalAffineSlope C (H B)+32*Real.exp 1) hA hH hpos hbudget hspec
  intro ε hε
  filter_upwards [he ε hε] with B hb
  exact hscale.eventually hb

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/NonprincipalShortDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem nonprincipal_weightedBinAverage_short_proved
    (_hKMT : CharacterDistanceDivergence) (_hM : PrimeReciprocalMertensInput)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ) (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (ζ : ι → ℂ) (μ : ℂ)
    (P : ℕ → Finset ℕ) (hP : ∀ B p, p ∈ P B → p.Prime)
    (t : ℕ → ℕ → ℝ) (ht : ∀ B p, p ∈ P B → 0 ≤ t B p ∧ t B p ≤ 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (A scale H : ℕ → ℝ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖twistedWeightedBinAverage (fun i => primeBin (scale n) J (k i)) ζ μ
          (finitePrimeWeight (P B) (t B)) χ (H B) z‖^2) < ε := by
  obtain ⟨c,hc⟩ := centered_binLabel_interpolation ζ μ J
  let E n i := primeBin (scale n) J (k i)
  let X B n := A B*scale n
  let f B n (a : ι → Fin (J+1)) := twistedWeightedBinInterpolant (E n) (finitePrimeWeight (P B) (t B)) a χ
  have hw B n : |finitePrimeWeight (P B) (t B) n| ≤ 1 := by
    rw [abs_of_nonneg (finitePrimeWeight_bounds (ht B) n).1]
    exact (finitePrimeWeight_bounds (ht B) n).2
  have hX B : Tendsto (X B) atTop atTop := hscale.const_mul_atTop (hA B)
  have hwindow B : ∀ᶠ n in atTop, ∀ v : ℕ, 1 ≤ v → (v : ℝ) ≤ 3*X B n →
      binLabel (E n) ζ v-μ = ∑ a : ι → Fin (J+1), c a*(binLabel (E n) (fun i => interpolationNode (a i)) v : ℂ) := by
    filter_upwards [hscale.eventually (primeBin_count_eventually_le J hJ (3*A B))] with n hn v hv hvX
    apply hc (E n) v (by omega)
    intro i
    apply hn (k i) (hk i) v hv
    simpa only [X,mul_assoc] using hvX
  have hbound := complexFiniteShort_of_components univ c f
    (fun B n a _ v => twistedWeightedBinInterpolant_norm_le _ _ (hw B) a χ v)
    H X hH hX (fun a _ => twisted_interpolant_short hJ k hk P hP t ht χ hχ
      (J+1) a A H scale hA hH hscale)
  have hi B : ∀ᶠ n in atTop,
      (∫ z in X B n..2*X B n, ‖twistedWeightedBinAverage (E n) ζ μ
        (finitePrimeWeight (P B) (t B)) χ (H B) z‖^2) =
      (∫ z in X B n..2*X B n, ‖complexFiniteShort univ c (f B n) (H B) z‖^2) := by
    filter_upwards [hwindow B,(hX B).eventually_gt_atTop 0,
      (hX B).eventually_ge_atTop (H B)] with n hn hpos hlen
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le (by linarith : X B n ≤ 2*X B n)] at hz
    dsimp only
    rw [twistedWeightedBinAverage_eq_combination (E n) ζ μ (finitePrimeWeight (P B) (t B)) χ J c
      (3*X B n) (H B) z hn (by linarith [hz.2])]
  intro ε hε
  filter_upwards [hbound ε hε] with B hb
  filter_upwards [hb,hi B] with n hn he
  change (1/X B n)*(∫ z in X B n..2*X B n, ‖twistedWeightedBinAverage (E n) ζ μ
    (finitePrimeWeight (P B) (t B)) χ (H B) z‖^2) < ε
  rw [he]
  exact hn

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PrincipalBinShortDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory PublishedInputs
open scoped Classical Topology

theorem finitePrimeWeight_short_with_center_proved
    {J : ℕ} (hJ : 0<J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖≤1)
    (μ : ℂ) (hμ : ‖μ‖≤1)
    (hmean : ∀ D : ℝ, 0<D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : ℕ → Finset ℕ) (hP : ∀ B p, p∈P B → p.Prime)
    (w : ℕ → ℕ → ℝ) (hw : ∀ B p, p∈P B → 0≤w B p ∧ w B p≤1)
    (A H scale : ℕ → ℝ) (hA : ∀ B, 0<A B)
    (hH : Tendsto H atTop atTop) (hscale : Tendsto scale atTop atTop) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖weightedBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (finitePrimeWeight (P B) (w B)) (H B) z‖^2)<ε := by
  obtain ⟨C,hC,hs⟩ := centered_bin_spectral hJ ζ hζ μ hμ hmean
  let g B x := centeredWeightedBinCoefficient J ζ μ (P B) (w B) x
  let f B x := halfArithmetic (g B x)
  have hf : ∀ B x n, ‖f B x n‖≤1 := fun B x => halfArithmetic_norm _
    (centeredWeightedBinCoefficient_norm ζ hζ hμ (w B) (hw B) x)
  have hpos : ∀ᶠ B in atTop, 0≤17/H B+4*canonicalAffineBase C (H B) ∧
      0≤4*canonicalAffineSlope C (H B)+128*Real.exp 1 := by
    filter_upwards [hH.eventually (canonical_affine_nonneg hC.le),hH.eventually_gt_atTop 0] with B hp hB
    exact ⟨add_nonneg (by positivity) (mul_nonneg (by norm_num) hp.1),
      (add_nonneg) (mul_nonneg (by norm_num) hp.2) (by positivity)⟩
  have hbudget := (canonical_affine_application_budget C 17 4 (128*Real.exp 1)).comp hH
  have hspec : ∀ᶠ B in atTop, ∀ᶠ x : ℝ in atTop, ∀ N : ℕ,
      (A B/2)*x≤N → (N:ℝ)≤(2*A B)*x → ∀ T : ℝ, 1≤T →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) (f B x) t‖^2) ≤
        17/H B+4*canonicalAffineBase C (H B)+(4*canonicalAffineSlope C (H B)+128*Real.exp 1)*T/N := by
    filter_upwards [hH.eventually hs] with B hsB
    filter_upwards [hsB (P B) (hP B) (w B) (hw B) (A B) (hA B)] with x hx
    intro N hlo hhi T hT
    have he := hx N hlo hhi T hT
    change (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) (halfArithmetic (g B x)) t‖^2) ≤ _
    rw [halfArithmetic_energy]
    have hn : 0≤∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) (g B x) t‖^2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
    exact (show (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) (g B x) t‖^2)/4 ≤
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) (g B x) t‖^2) by linarith).trans he
  have he := shortAverage_iterated_affine f hf A H
    (fun B => 17/H B+4*canonicalAffineBase C (H B))
    (fun B => 4*canonicalAffineSlope C (H B)+128*Real.exp 1) hA hH hpos hbudget hspec
  intro ε hε
  filter_upwards [he (ε/4) (by positivity)] with B hb
  filter_upwards [hscale.eventually hb] with n hn
  have hid (z : ℝ) : weightedBinAverage
      (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
      (finitePrimeWeight (P B) (w B)) (H B) z = complexShortAverage (g B (scale n)) (H B) z := rfl
  simp_rw [hid]
  rw [halfArithmetic_short_energy]
  change 4*((1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
    ‖complexShortAverage (f B (scale n)) (H B) z‖^2))<ε
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PrescribedShortDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem all_characters_short_with_center_proved
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖≤1) (μ : ℂ) (hμ : ‖μ‖≤1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : ℕ → Finset ℕ) (hP : ∀ B p, p ∈ P B → p.Prime)
    (t : ℕ → ℕ → ℝ) (ht : ∀ B p, p ∈ P B → 0 ≤ t B p ∧ t B p ≤ 1)
    {q : ℕ} [NeZero q] (A scale H : ℕ → ℝ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ χ : DirichletCharacter ℂ q,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖twistedWeightedBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (finitePrimeWeight (P B) (t B)) χ (H B) z‖^2) < ε := by
  have hp B p (h : p ∈ P B ∪ q.primeFactors) : p.Prime := by
    rcases mem_union.mp h with h | h
    · exact hP B p h
    · exact (Nat.mem_primeFactors.mp h).1
  have hb B p (h : p ∈ P B ∪ q.primeFactors) :
      0 ≤ (if p ∈ q.primeFactors then 0 else t B p) ∧ (if p ∈ q.primeFactors then 0 else t B p) ≤ (1 : ℝ) := by
    by_cases hh : p ∈ q.primeFactors
    · simp [hh]
    · simpa only [ite_eq_right hh] using ht B p ((mem_union.mp h).resolve_right hh)
  have hprincipal := finitePrimeWeight_short_with_center_proved hJ ζ hζ μ hμ hmean
    (fun B => P B ∪ q.primeFactors) hp (fun B p => if p ∈ q.primeFactors then 0 else t B p) hb
    A H scale hA hH hscale
  intro ε hε
  have hc (χ : DirichletCharacter ℂ q) : ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖twistedWeightedBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (finitePrimeWeight (P B) (t B)) χ (H B) z‖^2) < ε := by
    by_cases he : χ = 1
    · subst χ
      simpa only [principal_twistedWeightedBinAverage,coprimePrimeWeight] using hprincipal ε hε
    · exact nonprincipal_weightedBinAverage_short_proved hKMT hM J hJ
        (fun i : Fin (J-1) => i.val+1) (fun _ => by omega) ζ μ P hP t ht χ he
        A scale H hA hscale hH ε hε
  filter_upwards [eventually_all.mpr hc] with B hb
  exact eventually_all.mpr hb

theorem unit_progressions_short_with_center_proved
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖≤1) (μ : ℂ) (hμ : ‖μ‖≤1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : ℕ → Finset ℕ) (hP : ∀ B p, p ∈ P B → p.Prime)
    (t : ℕ → ℕ → ℝ) (ht : ∀ B p, p ∈ P B → 0 ≤ t B p ∧ t B p ≤ 1)
    {q : ℕ} [NeZero q] (A scale H : ℕ → ℝ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ r : (ZMod q)ˣ,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖unitProgressionBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (finitePrimeWeight (P B) (t B)) r (H B) z‖^2) < ε := by
  have hb := all_characters_short_with_center_proved hKMT hM hJ ζ hζ μ hμ hmean
    P hP t ht (q := q) A scale H hA hscale hH
  intro ε hε
  filter_upwards [hb (ε/2) (half_pos hε),hH.eventually_gt_atTop 0] with B hb hHB
  have hX : Tendsto (fun n => A B*scale n) atTop atTop := hscale.const_mul_atTop (hA B)
  filter_upwards [hb,hX.eventually_gt_atTop 0] with n hb hXn
  intro r
  have he := unitProgressionBinAverage_energy_le
    (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
    (finitePrimeWeight (P B) (t B)) r hHB hXn
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hc : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have hs := sum_le_sum (s := univ) (fun χ _ => (hb χ).le)
  have hh := he.trans (mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 1/(q.totient : ℝ)))
  simp only [sum_const,card_univ,nsmul_eq_mul,hc] at hh
  have hid : (1/(q.totient : ℝ))*((q.totient : ℝ)*(ε/2)) = ε/2 := by field_simp
  rw [hid] at hh
  exact hh.trans_lt (by linarith)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/OriginRampShift.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem latentCandidateKernel_absoluteMass {B L T H M : ℕ} {τ C : ℝ}
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ) (hχ : ∀ e, 0 ≤ χ e) :
    kernelAbsoluteMass (latentCandidateKernel B L T H M τ C S χ) =
      (2*∑ e : blockCandidates B L T H M τ C S,
        candidateMeanWeight B L τ C S χ e.val)/(M : ℝ) := by
  unfold kernelAbsoluteMass
  simp only [abs_of_nonneg (latentCandidateKernel_nonneg B L T H M τ C S χ hχ _ _),
    Fintype.card_fin]
  exact congrArg (fun x : ℝ => x/(M : ℝ)) (candidateMatrix_total _ _ _)

theorem endpoint_origin_cutNorm_bound {B L T H M N u : ℕ} {τ C δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (S : Fin M → Finset ℕ) :
    kernelCutNorm (fun i k =>
      latentCandidateKernel B L T H M τ C S (endpointRampedCutoff B T N u δ) i k-
      latentCandidateKernel B L T H M τ C S
        (rampedCandidateCutoff B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) i k) ≤
      ((M : ℝ)/((T : ℝ)*(N+1)*δ))*
        kernelAbsoluteMass (latentCandidateKernel B L T H M τ C S (smoothCandidateCutoff B T)) := by
  let r : ℝ := (M : ℝ)/((T : ℝ)*(N+1)*δ)
  have hw (e : BlockCandidateIndex M) :
      |candidateMeanWeight B L τ C S (endpointRampedCutoff B T N u δ) e-
        candidateMeanWeight B L τ C S
          (rampedCandidateCutoff B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) e| ≤
        r*candidateMeanWeight B L τ C S (smoothCandidateCutoff B T) e := by
    rw [candidateMeanWeight_cutoff_error]
    have hf : |endpointRampedCutoff B T N u δ e-
        rampedCandidateCutoff B T δ ((u : ℝ)/((T : ℝ)*(N+1))) e| ≤
        smoothCandidateCutoff B T e*r := by
      change |smoothCandidateCutoff B T e*countingRamp δ _ _-
        smoothCandidateCutoff B T e*countingRamp δ _ _| ≤ _
      rw [← mul_sub,abs_mul,abs_of_nonneg (smoothCandidateCutoff_nonneg B T e)]
      exact mul_le_mul_of_nonneg_left
        (countingRamp_block_shift hδ hT N u e.1.1 _) (smoothCandidateCutoff_nonneg B T e)
    exact (mul_le_mul_of_nonneg_left hf
      (candidateMeanWeight_nonneg B L τ C S (fun _ => 1) (fun _ => zero_le_one) e)).trans_eq (by
        rw [candidateMeanWeight_cutoff_factor B L τ C S (smoothCandidateCutoff B T) e]
        ring)
  calc
    _ ≤ (2*∑ e : blockCandidates B L T H M τ C S,
        |candidateMeanWeight B L τ C S (endpointRampedCutoff B T N u δ) e.val-
          candidateMeanWeight B L τ C S
            (rampedCandidateCutoff B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) e.val|)/(M : ℝ) :=
      latentCandidateKernel_cutNorm_sub _ _ _ _ _ _ _ _ _ _
    _ ≤ (2*∑ e : blockCandidates B L T H M τ C S,
        r*candidateMeanWeight B L τ C S (smoothCandidateCutoff B T) e.val)/(M : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun e _ => hw e.val)) (by norm_num)
    _ = _ := by
      rw [latentCandidateKernel_absoluteMass S _ (smoothCandidateCutoff_nonneg B T),← mul_sum]
      dsimp only [r]
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/OriginRampAverage.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
theorem origin_ramp_average_zero {B L T H M : ℕ} {τ C δ A : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hM : 0 < M) (hA : 0 ≤ A)
    (hbound : ∀ S : Fin M → Finset ℕ,
      (∑ i, ∑ k, |latentCandidateKernel B L T H M τ C S (smoothCandidateCutoff B T) i k|) ≤ A)
    (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, K ≤ J*N →
      (∑ u ∈ range K, kernelCutNorm (fun i k =>
        latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
          (endpointRampedCutoff B T N u δ) i k-
        latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
          (rampedCandidateCutoff B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) i k))/(N : ℝ) < ε := by
  let c := (J : ℝ)*A/((T : ℝ)*δ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hlim := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) c
  filter_upwards [hlim.eventually (Iio_mem_nhds hε),eventually_gt_atTop 0] with N hN hN0
  intro K hK
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hbound' (u : ℕ) : kernelCutNorm (fun i k =>
        latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
          (endpointRampedCutoff B T N u δ) i k-
        latentCandidateKernel B L T H M τ C (fun j => coefficientPrimeSet B (u+(j.val+1)))
          (rampedCandidateCutoff B T δ ((u : ℝ)/((T : ℝ)*(N+1)))) i k) ≤
      A/((T : ℝ)*(N+1)*δ) := by
    apply (endpoint_origin_cutNorm_bound hT hδ _).trans
    have h := div_le_div_of_nonneg_right (hbound (fun j => coefficientPrimeSet B (u+(j.val+1)))) hMr.le
    have h' : kernelAbsoluteMass (latentCandidateKernel B L T H M τ C
      (fun j => coefficientPrimeSet B (u+(j.val+1))) (smoothCandidateCutoff B T)) ≤ A/(M : ℝ) := by
      simpa only [kernelAbsoluteMass,Fintype.card_fin] using h
    apply (mul_le_mul_of_nonneg_left h' (by positivity :
      (0 : ℝ) ≤ (M : ℝ)/((T : ℝ)*(N+1)*δ))).trans_eq
    field_simp
  calc
    _ ≤ ((K : ℝ)*(A/((T : ℝ)*(N+1)*δ)))/(N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNr.le
      exact (sum_le_sum (fun u _ => hbound' u)).trans_eq (by simp)
    _ ≤ (((J : ℝ)*N)*(A/((T : ℝ)*(N+1)*δ)))/(N : ℝ) := by
      gcongr
      exact_mod_cast hK
    _ = c/((N : ℝ)+1) := by dsimp [c]; field_simp
    _ ≤ c/(N : ℝ) := div_le_div_of_nonneg_left hc hNr (by linarith)
    _ < ε := hN

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingEntryVariation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem countingSiteWithSeries_entry_variation (F : ℕ → ℝ)
    (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
    (B L T H M : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D : (Fin 4 →₀ ℕ) → ℕ) {σ σ' K : ℝ} (hK : 0 ≤ K)
    (hkernel : ∀ j : ℕ, H < j → j < T → ∀ x y,
      |countingPrimeKernel P m B j c D T σ x y-countingPrimeKernel P m B j c D T σ' x y| ≤ K*|σ-σ'|)
    (i k : Fin M) (a b : (auxiliaryPrimes B).powerset) :
    |countingSiteWithSeries F P m B L T H M τ C c D σ i k a b-
      countingSiteWithSeries F P m B L T H M τ C c D σ' i k a b| ≤
      (∑ j ∈ range (T+1), |independentRootMean B L τ C*(F j/(j : ℝ))| *K)*|σ-σ'| := by
  let V := ∑ j ∈ range (T+1), |independentRootMean B L τ C*(F j/(j : ℝ))| *K
  have hV : 0 ≤ V := sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) hK)
  have hj (j : ℕ) (hH : H < j) (hT : j < T) (a b : Finset ℕ) :
      |countingCandidateWithSeries F P m B L j τ C c D T σ a b-
        countingCandidateWithSeries F P m B L j τ C c D T σ' a b| ≤ V*|σ-σ'| := by
    unfold countingCandidateWithSeries subsetPrimeModel
    rw [← mul_sub,abs_mul]
    apply (mul_le_mul_of_nonneg_left (hkernel j hH hT _ _) (abs_nonneg _)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact single_le_sum (s := range (T+1))
      (f := fun l => |independentRootMean B L τ C*(F l/(l : ℝ))| *K)
      (fun l _ => mul_nonneg (abs_nonneg _) hK) (mem_range.mpr (by omega))
  change _ ≤ V*|σ-σ'|
  unfold countingSiteWithSeries
  split_ifs with hik hh hki hh
  · exact hj _ hh.1 hh.2 _ _
  · simp only [sub_self,abs_zero]; positivity
  · exact hj _ hh.1 hh.2 _ _
  · simp only [sub_self,abs_zero]; positivity
  · simp only [sub_self,abs_zero]; positivity

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SamplingErrorEnvelope.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset PublishedInputs

noncomputable def addLagEnvelope {M : ℕ} {A : Type*}
    (K : Fin M → Fin M → A → A → ℝ) (T : ℕ) (D : ℝ)
    (i k : Fin M) (a b : A) : ℝ := K i k a b+lagEnvelope T D i k

theorem addLagEnvelope_dominates {M T : ℕ} {A : Type*} {D : ℝ}
    (K J : Fin M → Fin M → A → A → ℝ)
    (hK : ∀ i k a b, 0 ≤ K i k a b)
    (hJ : ∀ i k a b, |J i k a b| ≤ lagEnvelope T D i k)
    (i k : Fin M) (a b : A) :
    |K i k a b-J i k a b| ≤ addLagEnvelope K T D i k a b := by
  exact (abs_sub _ _).trans (add_le_add
    (le_of_eq (abs_of_nonneg (hK i k a b))) (hJ i k a b))

theorem addLagEnvelope_moments {M T : ℕ} {A : Type*} [Fintype A]
    (hT : 0 < T) {D C q : ℝ} (hD : 0 ≤ D)
    (p : Fin M → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (K J : Fin M → Fin M → A → A → ℝ)
    (hJ : ∀ i k a b, |J i k a b| ≤ lagEnvelope T D i k)
    (hrow : ∀ i a, |siteRowMean p K i a| ≤ C)
    (hquad : ∀ i, siteRowSquareMass p K i ≤ q) :
    (∀ i a, |siteRowMean p (addLagEnvelope K T D) i a| ≤ C+2*D*Real.exp 24) ∧
    (∀ i, siteRowSquareMass p (addLagEnvelope K T D) i ≤ q*2+4*D^2*Real.exp 1200/(T : ℝ)) ∧
    (∀ i, siteRowSquareMass p (fun i k a b => K i k a b-J i k a b) i ≤
      q*2+4*D^2*Real.exp 1200/(T : ℝ)) := by
  let F : Fin M → Fin M → A → A → ℝ := fun i k _ _ => lagEnvelope T D i k
  have hF (i k : Fin M) (a b : A) : |F i k a b| ≤ lagEnvelope T D i k := by
    dsimp only [F]
    rw [abs_of_nonneg (lagEnvelope_nonneg T hD i k)]
  have hFsq (i : Fin M) := lagEnvelope_row_square_mass hT hD p hp hpone F hF i
  have hJsq (i : Fin M) := lagEnvelope_row_square_mass hT hD p hp hpone J hJ i
  refine ⟨?_,?_,?_⟩
  · intro i a
    change |siteRowMean p (fun i k a b => K i k a b+F i k a b) i a| ≤ _
    rw [siteRowMean_add]
    exact (abs_add_le _ _).trans
      (add_le_add (hrow i a) (lagEnvelope_row_mean hT hD p hp hpone F hF i a))
  · intro i
    change siteRowSquareMass p (fun i k a b => K i k a b+F i k a b) i ≤ _
    have h := (siteRowSquareMass_add_le p hp K F i).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hquad i) (by norm_num))
        (mul_le_mul_of_nonneg_left (hFsq i) (by norm_num)))
    convert h using 1
    ring
  · intro i
    have h := (siteRowSquareMass_sub_le p hp K J i).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hquad i) (by norm_num))
        (mul_le_mul_of_nonneg_left (hJsq i) (by norm_num)))
    convert h using 1
    ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SamplingLagModel.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem sampling_lag_model {C q D c U e ε : ℝ}
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hD : 0 ≤ D) (hc : 0 < c) (hU : 0 ≤ U)
    (he : 0 ≤ e) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ (M : ℕ) (A : Type*) [Fintype A] [DecidableEq A],
      0 < M → FiniteMcDiarmidInput (Fin M) A →
      ∀ (p : Fin M → A → ℝ), (∀ i a, 0 ≤ p i a) → (∀ i, ∑ a, p i a = 1) →
      ∀ (K J : Fin M → Fin M → A → A → ℝ),
      (∀ i j a b, K i j a b = K j i b a) → (∀ i j a b, J i j a b = J j i b a) →
      (∀ i a, K i i a a = 0) → (∀ i a, J i i a a = 0) →
      (∀ i j a b, 0 ≤ K i j a b) →
      (∀ i j a b, |J i j a b| ≤ lagEnvelope (amplificationMultiplier B) D i j) →
      c*(B : ℝ)^(0.32 : ℝ) ≤ M → (M : ℝ) ≤ U*(B : ℝ)^(0.32 : ℝ) →
      (∀ i a, |siteRowMean p K i a| ≤ C) →
      (∀ i, siteRowSquareMass p K i ≤ q*(B : ℝ)^(-0.21 : ℝ)) →
      (∀ g h : Fin M → A → ℝ, (∀ i a, |g i a| ≤ 1) → (∀ i a, |h i a| ≤ 1) →
        siteTestMean p (fun i j a b => K i j a b-J i j a b) g h ≤ (M : ℝ)*e) →
      finiteExpectation (siteProductMass p) (fun x =>
        kernelCutNorm (realizedSiteKernel (fun i j a b => K i j a b-J i j a b) x)) ≤ e+ε := by
  have hs := (samplingComparison_eventually
    (show 0 ≤ C+2*D*Real.exp 24 by positivity)
    (show 0 ≤ 2*q+1 by positivity) hc hU he hε)
  have hsNat := tendsto_natCast_atTop_atTop.eventually hs
  filter_upwards [hsNat,amplification_inverse_square_rate (4*D^2*Real.exp 1200),
    amplificationMultiplier_comparable] with B hs hsmall hT
  intro M A _ _ hM hMC p hp hpone K J hKsym hJsym hKd hJd hKpos hJbound hMlo hMhi hrow hquad htest
  have : NeZero M := ⟨hM.ne'⟩
  let E := fun i j a b => K i j a b-J i j a b
  let H := addLagEnvelope K (amplificationMultiplier B) D
  obtain ⟨hHrow,hHquad,hEquad⟩ := addLagEnvelope_moments hT.1 hD p hp hpone K J hJbound hrow hquad
  have hquadBound : q*(B : ℝ)^(-0.21 : ℝ)*2+4*D^2*Real.exp 1200/(amplificationMultiplier B : ℝ) ≤
      (2*q+1)*(B : ℝ)^(-0.21 : ℝ) := by
    have hsmall' : 4*D^2*Real.exp 1200/(amplificationMultiplier B : ℝ) ≤ (B : ℝ)^(-0.21 : ℝ) := by
      convert hsmall using 1
      norm_num
    nlinarith
  apply hs (Fin M) A hMC p hp hpone E H
  · intro i j a b
    dsimp only [E]
    rw [hKsym,hJsym]
  · intro i j a b
    simp only [H,addLagEnvelope,hKsym i j a b,lagEnvelope,ne_comm,Nat.dist_comm]
  · intro i a
    simp only [E,hKd,hJd,sub_self]
  · intro i a
    simp only [H,addLagEnvelope,hKd,lagEnvelope,ne_eq,not_true_eq_false,false_and,ite_false,add_zero]
  · exact addLagEnvelope_dominates K J hKpos hJbound
  · simpa only [Fintype.card_fin] using hMlo
  · simpa only [Fintype.card_fin] using hMhi
  · exact hHrow
  · intro i
    exact (hHquad i).trans hquadBound
  · intro i
    exact (hEquad i).trans hquadBound
  · simpa only [Fintype.card_fin] using htest

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingBlockTest.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem counting_block_test
    (hFord : FordUpperSieveInput) (hSD : SquarefreeSelbergDelangeInput)
    (hSW : SquarefreeCharacterEstimateInput) (hM : PrimeReciprocalMertensInput)
    (hMP : PrimeProductMertensInput) {L : ℕ} {τ η w δ : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hη : 0 < η) (hw : 0 < w) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ P : MvPolynomial (Fin 4) ℝ,
      ∃ c : (Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d, c d 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c d 0) ∧
      ∃ D m : (Fin 4 →₀ ℕ) → ℕ, (∀ d, 0 < m d) ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M U V Q : ℕ),
        0 ≤ C → 0 < T → T ≤ amplificationMultiplier B → Real.log T ≤ (B : ℝ)/10 →
        (∏ p ∈ auxiliaryPrimes B,p) ≤ U → ⌊Real.exp (2*(B : ℝ))⌋₊ ≤ V →
        (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
          ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U) →
        (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
          ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊ ≤ V) →
        0 < Q → (B : ℝ)^(2/5 : ℝ) ≤ Q → T*Q ≤ B → η*T ≤ H → T ≤ M →
        ∀ σ : ℝ, |σ| ≤ 3 →
        (∀ j : ℕ, H < j → j < T →
          ∀ x y, |countingPrimeKernel P m B j c D T σ x y| ≤ C₀) ∧
        (∀ g h : Fin M → (auxiliaryPrimes B).powerset → ℝ,
          (∀ i a, |g i a| ≤ 1) → (∀ i a, |h i a| ≤ 1) →
          siteTestMean (fun _ : Fin M => independentPrimeSetMass B)
            (countingSiteError P m B L T H M τ C w c D σ) g h ≤
            (M : ℝ)*(2*(ε B+K*Real.exp (-(1/10 : ℝ)*C)+δ)*Real.exp 24)) := by
  obtain ⟨K,hK,P,c,hc,D,m,hm,C₀,hC₀,ε,hε0,hε,hcomp⟩ :=
    counting_candidate_approximation hFord hSD hSW hM hMP hL hτ hη hw hδ
  refine ⟨K,hK,P,c,hc,D,m,hm,C₀,hC₀,ε,hε0,hε,?_⟩
  filter_upwards [hcomp] with B hb
  intro C T H M U V Q hC hT hTcap hlog hU hV hdyU hdyV hQ hcut hscale hH hTM σ hσ
  have hMpos : 0 < M := hT.trans_le hTM
  have hepsB : 0 ≤ ε B := hε0 B
  have hpair (i k : Fin M) (hik : i < k) (hiH : H < k.val-i.val) (hkT : k.val-i.val < T) :=
    hb C T H M U V Q hC hT hTcap hlog hU hV hdyU hdyV hQ hcut i k hik hiH hkT
      ((Nat.mul_le_mul_right Q hkT.le).trans hscale)
      (hH.trans (by exact_mod_cast hiH.le)) σ hσ
  constructor
  · intro j hjH hjT x y
    let i : Fin M := ⟨0,hMpos⟩
    let k : Fin M := ⟨j,hjT.trans_le hTM⟩
    have hik : i < k := by change (0 : ℕ) < j; omega
    have he := (hpair i k hik (by simpa only [i,k,Nat.sub_zero] using hjH)
      (by simpa only [i,k,Nat.sub_zero] using hjT) (fun _ => 0) (fun _ => 0)
      (by simp) (by simp)).2 x y
    simpa only [i,k,Nat.sub_zero] using he
  · intro g h hg hh
    apply siteTestMean_le_lag_envelope hT
      (show 0 ≤ ε B+K*Real.exp (-(1/10 : ℝ)*C)+δ by positivity)
      (fun _ : Fin M => independentPrimeSetMass B) (fun _ => independentPrimeSetMass_sum B)
      (countingSiteError P m B L T H M τ C w c D σ)
    · intro i a
      simp only [countingSiteError,latentPrimeSiteKernel,candidateSiteKernel_diag,countingSiteModel_diag,sub_self]
    · intro i k _ f h hf hh
      exact countingSiteError_pair_bound P m B L T H M τ C w c D σ
        (ε B+K*Real.exp (-(1/10 : ℝ)*C)+δ) hT (by positivity)
        (fun i k hik hiH hkT f h hf hh => (hpair i k hik hiH hkT f h hf hh).1)
        i k f h hf hh
    · exact hg
    · exact hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SlowPeriodicMean.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem sum_range_blocks_real (f : ℕ → ℝ) (q k : ℕ) :
    (∑ u ∈ range (k*q), f u) = ∑ b ∈ range k, ∑ r ∈ range q, f (b*q+r) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem slow_periodic_sum_bound {q : ℕ} (hq : 0 < q) (f : ℕ → ℝ → ℝ)
    {A L δ : ℝ} (hL : 0 ≤ L) (_hδ : 0 ≤ δ)
    (hpos : ∀ u s, |s| ≤ 3 → 0 ≤ f u s)
    (hper : ∀ b r s, f (b*q+r) s = f r s)
    (hmean : ∀ s, |s| ≤ 3 → (∑ r ∈ range q, f r s) ≤ (q : ℝ)*A)
    (hlip : ∀ u s t, |s| ≤ 3 → |t| ≤ 3 → |f u s-f u t| ≤ L*|s-t|)
    (K : ℕ) (σ : ℕ → ℝ) (hσ : ∀ u, |σ u| ≤ 3)
    (hstep : ∀ b r, r < q → |σ (b*q+r)-σ (b*q)| ≤ δ) :
    (∑ u ∈ range K, f u (σ u)) ≤ ((K/q+1)*q : ℕ)*(A+L*δ) := by
  have hsub : range K ⊆ range ((K/q+1)*q) := by
    apply range_mono
    have hm := Nat.mod_lt K hq
    have he : K/q*q+K % q = K := by simpa only [Nat.mul_comm] using Nat.div_add_mod K q
    simp only [Nat.add_mul,one_mul]
    omega
  calc
    _ ≤ ∑ u ∈ range ((K/q+1)*q), f u (σ u) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hpos u (σ u) (hσ u))
    _ = ∑ b ∈ range (K/q+1), ∑ r ∈ range q, f (b*q+r) (σ (b*q+r)) :=
      sum_range_blocks_real _ _ _
    _ ≤ ∑ b ∈ range (K/q+1), (q : ℝ)*(A+L*δ) := by
      apply sum_le_sum
      intro b _
      calc
        _ ≤ ∑ r ∈ range q, (f r (σ (b*q))+L*δ) := by
          apply sum_le_sum
          intro r hr
          have hh := (le_abs_self (f (b*q+r) (σ (b*q+r))-f (b*q+r) (σ (b*q)))).trans
            ((hlip _ _ _ (hσ _) (hσ _)).trans
              (mul_le_mul_of_nonneg_left (hstep b r (mem_range.mp hr)) hL))
          simp only [hper] at hh ⊢
          linarith
        _ = (∑ r ∈ range q, f r (σ (b*q)))+(q : ℝ)*(L*δ) := by simp [sum_add_distrib]
        _ ≤ (q : ℝ)*A+(q : ℝ)*(L*δ) := add_le_add (hmean _ (hσ _)) le_rfl
        _ = _ := by ring
    _ = _ := by simp; ring

theorem slow_periodic_mean_bound {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (f : ℕ → ℝ → ℝ) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hpos : ∀ u s, |s| ≤ 3 → 0 ≤ f u s)
    (hper : ∀ b r s, f (b*q+r) s = f r s)
    (hmean : ∀ s, |s| ≤ 3 → (∑ r ∈ range q, f r s) ≤ (q : ℝ)*A)
    (hlip : ∀ u s t, |s| ≤ 3 → |t| ≤ 3 → |f u s-f u t| ≤ L*|s-t|)
    (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ σ : ℕ → ℝ, (∀ u, |σ u| ≤ 3) →
      (∀ b r, r < q → |σ (b*q+r)-σ (b*q)| ≤ (q : ℝ)/((T : ℝ)*(N+1))) →
      (∑ u ∈ range (J*N), f u (σ u))/(N : ℝ) < (J : ℝ)*A+ε := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hrec := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (q : ℝ)
  have hrec' : Tendsto (fun N : ℕ => (q : ℝ)/((T : ℝ)*(N+1))) atTop (𝓝 0) := by
    have hh := (tendsto_add_atTop_nat 1).comp tendsto_id
    have ht := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) ((q : ℝ)/T)).comp hh
    simpa only [Function.comp_def,id_eq,Nat.cast_add,Nat.cast_one,div_div] using ht
  have hlim : Tendsto (fun N : ℕ => ((J : ℝ)+(q : ℝ)/N)*
      (A+L*((q : ℝ)/((T : ℝ)*(N+1))))) atTop (𝓝 ((J : ℝ)*A)) := by
    simpa only [add_zero,mul_zero] using
      (tendsto_const_nhds.add hrec).mul (tendsto_const_nhds.add (hrec'.const_mul L))
  filter_upwards [hlim.eventually (eventually_lt_nhds (lt_add_of_pos_right ((J : ℝ)*A) hε)),
    eventually_gt_atTop 0] with N hN hNpos
  intro σ hσ hstep
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  apply (div_le_div_of_nonneg_right (slow_periodic_sum_bound hq f hL (by positivity)
    hpos hper hmean hlip (J*N) σ hσ hstep) hNr.le).trans_lt
  have hcard : (((J*N/q+1)*q : ℕ) : ℝ) ≤ (J : ℝ)*N+q := by
    exact_mod_cast (show (J*N/q+1)*q ≤ J*N+q by
      nlinarith [Nat.div_mul_le_self (J*N) q])
  calc
    _ ≤ (((J : ℝ)*N+q)*(A+L*((q : ℝ)/((T : ℝ)*(N+1)))))/(N : ℝ) := by
      gcongr
    _ = ((J : ℝ)+(q : ℝ)/N)*(A+L*((q : ℝ)/((T : ℝ)*(N+1)))) := by field_simp
    _ < _ := hN

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingApplicationScale.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

noncomputable def countingSmoothingLength (B : ℕ) : ℕ := ⌊(B : ℝ)^(1/10 : ℝ)⌋₊
noncomputable def countingMajorDenominator (B : ℕ) : ℕ := ⌈(B : ℝ)^(2/5 : ℝ)⌉₊

theorem countingSmoothingLength_tendsto : Tendsto countingSmoothingLength atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).comp
    tendsto_natCast_atTop_atTop)

theorem countingSmoothingLength_div_tendsto :
    Tendsto (fun B => (countingSmoothingLength B : ℝ)/(amplificationMultiplier B : ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero (fun B => by positivity)
    (fun B => div_le_div_of_nonneg_right
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg B) _)) (Nat.cast_nonneg _))
    (power_div_amplificationMultiplier (by norm_num : (1/10 : ℝ) < 8/25))

theorem countingMajorDenominator_valid : ∀ᶠ B : ℕ in atTop,
    0 < countingMajorDenominator B ∧ (B : ℝ)^(2/5 : ℝ) ≤ countingMajorDenominator B ∧
      amplificationMultiplier B*countingMajorDenominator B ≤ B := by
  have hp₀ := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7/25)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hp : ∀ᶠ B : ℕ in atTop, (2 : ℝ) ≤ (B : ℝ)^(7/25 : ℝ) := hp₀
  filter_upwards [amplificationMultiplier_comparable,hp,eventually_ge_atTop 1] with B hT hp hB
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hBp : (0 : ℝ) < B := by linarith
  have hq := Nat.le_ceil ((B : ℝ)^(2/5 : ℝ))
  have hqpos : 0 < countingMajorDenominator B := by
    apply Nat.ceil_pos.mpr
    exact Real.rpow_pos_of_pos hBp _
  refine ⟨hqpos,hq,?_⟩
  have hqhi : (countingMajorDenominator B : ℝ) ≤ 2*(B : ℝ)^(2/5 : ℝ) := by
    have hf := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg B) (2/5 : ℝ))
    have hone := Real.one_le_rpow hBr (by norm_num : (0 : ℝ) ≤ 2/5)
    dsimp [countingMajorDenominator]
    linarith
  have hmul : (B : ℝ)^(8/25 : ℝ)*(B : ℝ)^(2/5 : ℝ) = (B : ℝ)^(18/25 : ℝ) := by
    rw [← Real.rpow_add hBp]
    norm_num
  have hpow : (B : ℝ)^(18/25 : ℝ)*(B : ℝ)^(7/25 : ℝ) = B := by
    rw [← Real.rpow_add hBp]
    norm_num
  have hh : (amplificationMultiplier B : ℝ)*countingMajorDenominator B ≤ B := calc
    _ ≤ (B : ℝ)^(8/25 : ℝ)*(2*(B : ℝ)^(2/5 : ℝ)) :=
      mul_le_mul hT.2.2 hqhi (Nat.cast_nonneg _) (by positivity)
    _ = 2*(B : ℝ)^(18/25 : ℝ) := by rw [← hmul]; ring
    _ ≤ (B : ℝ)^(18/25 : ℝ)*(B : ℝ)^(7/25 : ℝ) := by
      calc
        _ = (B : ℝ)^(18/25 : ℝ)*2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (Nat.cast_nonneg B) (18/25 : ℝ))
    _ = B := hpow
  exact_mod_cast hh

theorem counting_block_scale {A : ℕ} (hA : 0 < A) : ∀ᶠ B : ℕ in atTop,
    (1/(2*(A : ℝ)))*amplificationMultiplier B ≤ ((amplificationMultiplier B/A : ℕ) : ℝ) ∧
      amplificationMultiplier B ≤ A*amplificationMultiplier B ∧
      ((A : ℝ)/2)*(B : ℝ)^(0.32 : ℝ) ≤ A*amplificationMultiplier B ∧
      (A*amplificationMultiplier B : ℕ) ≤ (A : ℝ)*(B : ℝ)^(0.32 : ℝ) ∧
      A*amplificationMultiplier B ≤ B^2 := by
  have ht : Tendsto amplificationMultiplier atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8/25)).comp
      tendsto_natCast_atTop_atTop)
  filter_upwards [amplificationMultiplier_comparable,ht.eventually_ge_atTop (2*A),
    amplification_block_size_le_square A] with B hT hlarge hsquare
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hlarge' : 2*(A : ℝ) ≤ amplificationMultiplier B := by exact_mod_cast hlarge
  have hdiv : (amplificationMultiplier B : ℝ)/(2*(A : ℝ)) ≤ (amplificationMultiplier B/A : ℕ) := by
    have hfloor : (amplificationMultiplier B : ℝ) < ((amplificationMultiplier B/A : ℕ) : ℝ)*A+A := by
      have hh := Nat.lt_mul_div_succ (amplificationMultiplier B) hA
      have hh' : (amplificationMultiplier B : ℝ) < (A : ℝ)*((amplificationMultiplier B/A : ℕ)+1) := by exact_mod_cast hh
      nlinarith
    apply (div_le_iff₀ (by positivity : 0 < 2*(A : ℝ))).mpr
    nlinarith
  refine ⟨?_,?_,?_,?_,hsquare⟩
  · simpa only [one_div_mul_eq_div] using hdiv
  · nlinarith
  · have hh := mul_le_mul_of_nonneg_left hT.2.1 hAr.le
    convert hh using 1
    · norm_num; ring
  · have hh := mul_le_mul_of_nonneg_left hT.2.2 hAr.le
    convert hh using 1 <;> norm_num

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CountingOriginParameter.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def countingOriginParameter (T N u : ℕ) : ℝ :=
  min 3 ((u : ℝ)/((T : ℝ)*(N+1)))

theorem countingOriginParameter_bound (T N u : ℕ) :
    |countingOriginParameter T N u| ≤ 3 := by
  rw [abs_of_nonneg (le_min (by norm_num) (by positivity))]
  exact min_le_left _ _

theorem countingOriginParameter_step {T : ℕ} (hT : 0 < T) (N q b r : ℕ) (hr : r < q) :
    |countingOriginParameter T N (b*q+r)-countingOriginParameter T N (b*q)| ≤
      (q : ℝ)/((T : ℝ)*(N+1)) := by
  have hd : (0 : ℝ) < (T : ℝ)*(N+1) := by positivity
  have hh := abs_min_sub_min_le_max (3 : ℝ) (((b*q+r : ℕ) : ℝ)/((T : ℝ)*(N+1)))
    3 (((b*q : ℕ) : ℝ)/((T : ℝ)*(N+1)))
  have habs : (0 : ℝ) ≤ |((b*q+r : ℕ) : ℝ)/((T : ℝ)*(N+1))-((b*q : ℕ) : ℝ)/((T : ℝ)*(N+1))| := abs_nonneg _
  simp only [sub_self,abs_zero,max_eq_right habs] at hh
  apply hh.trans
  have he : ((b*q+r : ℕ) : ℝ)/((T : ℝ)*(N+1))-((b*q : ℕ) : ℝ)/((T : ℝ)*(N+1)) =
      (r : ℝ)/((T : ℝ)*(N+1)) := by push_cast; ring
  rw [he,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hr.le) hd.le

theorem rampedCandidateCutoff_originParameter {M T : ℕ} {w : ℝ} (_hT : 0 < T)
    (hw : 0 < w) (B N u : ℕ) (e : BlockCandidateIndex M) :
    rampedCandidateCutoff B T w (countingOriginParameter T N u) e =
      rampedCandidateCutoff B T w ((u : ℝ)/((T : ℝ)*(N+1))) e := by
  let s := (u : ℝ)/((T : ℝ)*(N+1))
  by_cases hs : s ≤ 3
  · change rampedCandidateCutoff B T w (min 3 s) e = rampedCandidateCutoff B T w s e
    rw [min_eq_right hs]
  · have hs3 : 3 < s := lt_of_not_ge hs
    change candidateCutoff _ _ e * _ = candidateCutoff _ _ e * _
    by_cases he : amplificationBump ((candidateLow e : ℝ)/(T*candidateQuotient e)) = 0
    · simp [candidateCutoff,amplificationInnerWeight,he]
    · have hx : (candidateLow e : ℝ)/(T*candidateQuotient e) ≤ 2 := by
        by_contra hn
        apply he
        exact amplificationBump_zero (Or.inr (le_of_lt (lt_of_not_ge hn)))
      have hmin : countingOriginParameter T N u = 3 := min_eq_left hs3.le
      rw [hmin,countingRamp_zero hw (by linarith),countingRamp_zero hw (by linarith)]

end JointDickman

end OAI

end
