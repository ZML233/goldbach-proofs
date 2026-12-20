import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszHingeBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTShortEuler
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedCandidateMultiplicity
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszDenominatorBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceMovingCutoff
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleBigO
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstPairMassBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszSecantBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BlockMatrixIndices
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortIntervalConsequences
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsequencePositiveGraph
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SparseCofactorSampling.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset TwoPointCorrelations


theorem sparse_ramare_cofactor_sampling (P : Finset ℕ) (F : ℕ → ℂ)
    (hF : OneBounded F) (N : ℕ) {a : ℝ} (ha : 1 ≤ a)
    (hx : 2 ≤ (N:ℝ)/a) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|)
    {T : ℝ} (hT : 0 ≤ T) (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ T) :
    (∑ t ∈ S, ‖mrtCofactorPolynomial P F N a t‖^2) ≤
      48000*(2*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T*a/N) := by
  let L := ⌊(N:ℝ)/a⌋₊+1
  let R := ⌊(2*N:ℝ)/a⌋₊
  have ha0 : 0 < a := by linarith
  have hU0 : 0 < (N:ℝ)/a := by linarith
  have hL : (N:ℝ)/a ≤ (L:ℝ) := by
    simpa only [L, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one ((N:ℝ)/a)).le
  have hR : (R:ℝ) ≤ 2*((N:ℝ)/a) := by
    change (⌊(2*N:ℝ)/a⌋₊:ℝ) ≤ _
    exact (Nat.floor_le (by positivity)).trans_eq (by ring)
  have hcoeff := mrt_reciprocal_count_oneBounded P F hF
  have hh := sparse_reciprocal_cofactor_sampling (U := (N:ℝ)/a) (by linarith)
    L R hL hR S hsep hT hdiam
    (fun n => (F n / ((finitePrimeDivisorCount P n + 1:ℕ):ℂ))/(n:ℂ)) (by
      intro n hn
      have hn0 : 0 < n := by
        have hl : 0 < L := by dsimp [L]; omega
        exact hl.trans_le (mem_Icc.mp hn).1
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hcoeff n hn0) (Nat.cast_nonneg n))
  have he (t : ℝ) : mrtCofactorPolynomial P F N a t =
      mrtExponentialPolynomial (Icc L R)
        (fun n => (F n / ((finitePrimeDivisorCount P n + 1:ℕ):ℂ))/(n:ℂ))
        (fun n => -Real.log (n:ℝ)) t := by
    rw [mrt_cofactor_exponential_polynomial P F N ha]
    congr 1
    ext n
    simp only [mem_Ioc, mem_Icc, L, R]
    omega
  simp_rw [he]
  convert hh using 1
  congr 2
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientRegularization.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
noncomputable def regularizedAmplificationArithmeticSum (B L j : ℕ) (τ C T : ℝ)
    (U V : ℕ) (g h : (auxiliaryPrimes B → Bool) → ℝ) : ℝ :=
  B*∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
    if coefficientTripleRegular B L τ C a b c then
      amplificationArithmeticTerm B j T g h c b a else 0

open Classical in
theorem amplification_regularization_error (B L j : ℕ) (τ C T : ℝ) (U V : ℕ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    |amplificationArithmeticSum B j T U V g h-
        regularizedAmplificationArithmeticSum B L j τ C T U V g h| ≤
      ∑ c ∈ Ioc 0 V, ∑ b ∈ Ioc 0 U, ∑ a ∈ Ioc 0 U,
        discardedAmplificationTerm B L j τ C T g h c b a := by
  unfold amplificationArithmeticSum regularizedAmplificationArithmeticSum
  simp_rw [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro c _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro b _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a _
  unfold discardedAmplificationTerm
  split_ifs <;> simp

open Classical in

theorem amplification_coefficient_regularization
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, ∀ τ : ℝ, 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ T : ℝ, 1 ≤ T → Real.log T ≤ (B : ℝ)/10 →
          ∀ (C : ℝ) (j U V : ℕ), 0 ≤ C → j ≠ 0 →
          (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
            ⌊(17/4 : ℝ)*Real.exp ((k : ℝ)*Real.log 2)⌋₊ ≤ U) →
          (∀ k ∈ dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T),
            ⌊(17/4 : ℝ)*(Real.exp ((k : ℝ)*Real.log 2)/T)⌋₊ ≤ V) →
          ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
          (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
          |amplificationArithmeticSum B j T U V g h-
            regularizedAmplificationArithmeticSum B L j τ C T U V g h| ≤
            K/T*singularFactor 24 j*(ε B+Real.exp (-(1/10 : ℝ)*C)) := by
  obtain ⟨K,hK,hloss⟩ := amplification_signed_regularity_loss hFord hM
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hloss⟩ := hloss L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hloss] with B hb
  intro T hT hlog C j U V hC hj hU hV g h hg hh
  exact (amplification_regularization_error B L j τ C T U V g h).trans
    (hb T hT hlog C j U V hC hj hU hV g h hg hh)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/AuxiliaryBandEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped Classical

lemma integral_norm_sum_sq_le_card {ι : Type*} (K : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ k ∈ K, Continuous (F k)) {T : ℝ} (hT : 0 ≤ T)
    {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖∑ k ∈ K, F k t‖^2) ≤
      (K.card:ℝ)*∑ k ∈ K, ∫ t in E, ‖F k t‖^2 := by
  have hi k hk := mrt_continuous_square_integrable (hF k hk) hT hE
  calc
    _ ≤ ∫ t in E, (K.card:ℝ)*∑ k ∈ K, ‖F k t‖^2 := by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((integrable_finsetSum K hi).const_mul _)
      intro t _
      exact mrt_norm_sum_sq_le_card K (fun k => F k t)
    _ = _ := by rw [integral_const_mul,integral_finsetSum K hi]

theorem auxiliary_band_energy {κ : Type*} [DecidableEq κ]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (K : Finset κ) (bin : ℕ → κ) (hbin : ∀ p ∈ P, bin p ∈ K)
    (lower : κ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, lower (bin p) ≤ p ∧ (p:ℝ) ≤ δ*lower (bin p))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T : ℝ} (hT : 0 < T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖angularMellinPolynomial (Ioc N (2*N))
      (mrtTypicalCoefficient ({()} : Finset Unit) (fun _ => P) F) t‖^2) ≤
      2816*Real.exp 1*(T/N+1)*
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2+(δ-1))+
      2*(K.card:ℝ)*∑ k ∈ K, ∫ t in E,
        ‖mrtExponentialPolynomial (P.filter (fun p => bin p=k))
          (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t*
          mrtCofactorPolynomial P F N (lower k) t‖^2 := by
  let G : κ → ℝ → ℂ := fun k t =>
    mrtExponentialPolynomial (P.filter (fun p => bin p=k))
      (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t*
      mrtCofactorPolynomial P F N (lower k) t
  have hG k : Continuous (G k) :=
    (mrtExponentialPolynomial_continuous _ _ _).mul (mrtCofactorPolynomial_continuous _ _ _ _)
  have herr := mrt_typical_general_prime_mean_square ({()} : Finset Unit) (fun _ => P)
    (fun _ _ => hP) (by simpa only [coe_singleton] using Set.pairwiseDisjoint_singleton () (fun _ : Unit => P))
    (mem_singleton_self ()) (fun p => lower (bin p)) hN hδ hδ2 hL F hF hFb hT
  have hempty : mrtTypicalCoefficient (∅ : Finset Unit) (fun _ => P) F=F := by
    funext n
    simp [mrtTypicalCoefficient,mrtTypical]
  simp only [Finset.erase_singleton] at herr
  rw [hempty] at herr
  simp_rw [mrt_extracted_prime_bins K P bin hbin lower N F F] at herr
  have hs := mrt_restricted_energy_split
    (angularMellinPolynomial (Ioc N (2*N))
      (mrtTypicalCoefficient ({()} : Finset Unit) (fun _ => P) F))
    (fun t => ∑ k ∈ K,G k t) (angularMellinPolynomial_continuous _ _)
    (continuous_finsetSum K (fun k _ => hG k)) hT.le hE
  have hsum := integral_norm_sum_sq_le_card K G (fun k _ => hG k) hT.le hE
  change (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N))
    (mrtTypicalCoefficient ({()} : Finset Unit) (fun _ => P) F) t-
    ∑ k ∈ K,G k t‖^2) ≤ _ at herr
  change _ ≤ _ + 2*(K.card:ℝ)*∑ k ∈ K, ∫ t in E, ‖G k t‖^2
  linarith

theorem auxiliary_band_full_energy {κ : Type*} [DecidableEq κ]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (K : Finset κ) (bin : ℕ → κ) (hbin : ∀ p ∈ P, bin p ∈ K)
    (lower : κ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, lower (bin p) ≤ p ∧ (p:ℝ) ≤ δ*lower (bin p))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : ∀ n, ‖F n‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤
      5632*Real.exp 1*(T/N+1)*
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2+(δ-1))+
      4*(K.card:ℝ)*(∑ k ∈ K, ∫ t in E,
        ‖mrtExponentialPolynomial (P.filter (fun p => bin p=k))
          (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t*
          mrtCofactorPolynomial P F N (lower k) t‖^2)+
      16*Real.exp 1*(T/N+2)*
        (((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N := by
  classical
  have heq : (fun n => @ite ℂ (¬mrtPrimeAvoids P n) (Classical.propDecidable _) (F n) 0) =
      mrtTypicalCoefficient ({()} : Finset Unit) (fun _ => P) F := by
    funext n
    have hh : mrtTypical ({()} : Finset Unit) (fun _ => P) n ↔ ¬mrtPrimeAvoids P n := by
      simp [mrtTypical,mrtPrimeAvoids]
    by_cases h : mrtPrimeAvoids P n <;> simp [mrtTypicalCoefficient,hh,h]
  have hrestore := angularMellin_energy_of_restriction (fun n => ¬mrtPrimeAvoids P n)
    F hFb hN hT hE
  rw [heq] at hrestore
  simp only [not_not] at hrestore
  have haux := auxiliary_band_energy P hP K bin hbin lower hN hδ hδ2 hL
    F hF (fun n _ => hFb n) hT hE
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/UnitProgressionBinShort.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem twistedWeightedBinAverage_sq_integrable {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {H : ℝ} (hH : 0 < H) (a b : ℝ) :
    IntervalIntegrable (fun z => ‖twistedWeightedBinAverage E ζ μ w χ H z‖^2) volume a b := by
  let f : ArithmeticFunction ℂ := ⟨fun n => (binLabel E ζ n-μ)*(w n : ℂ)*χ (n : ZMod q),by simp⟩
  exact complexShortAverage_sq_integrable_any f hH a b

theorem unitProgressionBinAverage_sq_integrable {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} (r : (ZMod q)ˣ) {H : ℝ} (hH : 0 < H) (a b : ℝ) :
    IntervalIntegrable (fun z => ‖unitProgressionBinAverage E ζ μ w r H z‖^2) volume a b := by
  let f : ArithmeticFunction ℂ := ⟨fun n => if (n : ZMod q) = r then
    (binLabel E ζ n-μ)*(w n : ℂ) else 0,by split_ifs <;> simp⟩
  exact complexShortAverage_sq_integrable_any f hH a b

theorem unitProgressionBinAverage_energy_le {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q : ℕ} [NeZero q] (r : (ZMod q)ˣ) {H X : ℝ} (hH : 0 < H) (hX : 0 < X) :
    (1/X)*(∫ z in X..2*X, ‖unitProgressionBinAverage E ζ μ w r H z‖^2) ≤
      (1/(q.totient : ℝ))*∑ χ : DirichletCharacter ℂ q,
        (1/X)*(∫ z in X..2*X, ‖twistedWeightedBinAverage E ζ μ w χ H z‖^2) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hfi (χ : DirichletCharacter ℂ q) := twistedWeightedBinAverage_sq_integrable E ζ μ w χ hH X (2*X)
  have hsum : IntervalIntegrable (fun z =>
      (∑ χ : DirichletCharacter ℂ q, ‖twistedWeightedBinAverage E ζ μ w χ H z‖^2)/(q.totient : ℝ))
      volume X (2*X) := by
    simpa only [Finset.sum_apply] using (IntervalIntegrable.sum univ (fun χ _ => hfi χ)).div_const (q.totient : ℝ)
  have he := intervalIntegral.integral_mono (by linarith : X ≤ 2*X)
    (unitProgressionBinAverage_sq_integrable E ζ μ w r hH X (2*X)) hsum
    (unitProgressionBinAverage_square_le E ζ μ w r H)
  have hh := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/X)
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (fun χ _ => hfi χ)] at hh
  convert hh using 1
  rw [← mul_sum]
  ring

theorem unit_progressions_weightedBinAverage_short
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hBill : FiniteBinDistributionInput)
    {J : ℕ} (hJ : 2 ≤ J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (P : ℕ → Finset ℕ) (hP : ∀ B p, p ∈ P B → p.Prime)
    (t : ℕ → ℕ → ℝ) (ht : ∀ B p, p ∈ P B → 0 ≤ t B p ∧ t B p ≤ 1)
    {q : ℕ} [NeZero q] (A scale H : ℕ → ℝ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∃ μ : ℂ, ‖μ‖ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ r : (ZMod q)ˣ,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖unitProgressionBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (finitePrimeWeight (P B) (t B)) r (H B) z‖^2) < ε := by
  obtain ⟨μ,hμ,hb⟩ := all_characters_weightedBinAverage_short hMR hMRT hKMT hM hBill
    hJ ζ hζ P hP t ht (q := q) A scale H hA hscale hH
  refine ⟨μ,hμ,?_⟩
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
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PrescribedCenterShort.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem finitePrimeWeight_short_with_center
    (hMR : RealShortIntervalInput) {J : ℕ} (hJ : 0 < J)
    (ζ : Fin (J-1) → ℂ) (μ : ℂ)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    (P : ℕ → Finset ℕ) (hP : ∀ B p, p ∈ P B → p.Prime)
    (t : ℕ → ℕ → ℝ) (ht : ∀ B p, p ∈ P B → 0 ≤ t B p ∧ t B p ≤ 1)
    (A scale H : ℕ → ℝ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖weightedBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (finitePrimeWeight (P B) (t B)) (H B) z‖^2) < ε := by
  apply weightedBinAverage_eventually_eventually hMR J hJ
    (fun i : Fin (J-1) => i.val+1) (fun _ => by omega) ζ μ
    (fun B => finitePrimeWeight (P B) (t B))
    (fun B => finitePrimeWeight_multiplicative (hP B) (t B))
    (fun B n => by
      rw [abs_of_nonneg (finitePrimeWeight_bounds (ht B) n).1]
      exact (finitePrimeWeight_bounds (ht B) n).2)
    A hA scale hscale H hH
  intro B
  exact (weightedBinAverage_long_tendsto hJ ζ μ hmean (hP B) (t B) (hA B)).comp hscale

theorem all_characters_short_with_center
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (μ : ℂ)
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
  have hprincipal := finitePrimeWeight_short_with_center hMR hJ ζ μ hmean
    (fun B => P B ∪ q.primeFactors) hp (fun B p => if p ∈ q.primeFactors then 0 else t B p) hb
    A scale H hA hscale hH
  intro ε hε
  have hc (χ : DirichletCharacter ℂ q) : ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖twistedWeightedBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (finitePrimeWeight (P B) (t B)) χ (H B) z‖^2) < ε := by
    by_cases he : χ = 1
    · subst χ
      simpa only [principal_twistedWeightedBinAverage,coprimePrimeWeight] using hprincipal ε hε
    · exact nonprincipal_weightedBinAverage_short hMRT hKMT hM J hJ
        (fun i : Fin (J-1) => i.val+1) (fun _ => by omega) ζ μ P hP t ht χ he
        A scale H hA hscale hH ε hε
  filter_upwards [eventually_all.mpr hc] with B hb
  exact eventually_all.mpr hb

theorem unit_progressions_short_with_center
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (μ : ℂ)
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
  have hb := all_characters_short_with_center hMR hMRT hKMT hM hJ ζ μ hmean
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
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/UnitBinEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical

theorem unitProgressionBinAverage_sub {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (u v : ArithmeticFunction ℝ)
    {q : ℕ} (r : (ZMod q)ˣ) (H z : ℝ) :
    unitProgressionBinAverage E ζ μ u r H z-unitProgressionBinAverage E ζ μ v r H z =
      unitProgressionBinAverage E ζ μ (u-v) r H z := by
  unfold unitProgressionBinAverage
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [sub_eq_add_neg,ArithmeticFunction.add_apply,ArithmeticFunction.neg_apply,Complex.ofReal_add,Complex.ofReal_neg]
  split_ifs <;> ring

theorem unitProgressionBinAverage_energy_triangle {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (u v : ArithmeticFunction ℝ)
    {q : ℕ} (r : (ZMod q)ˣ) {H X : ℝ} (hH : 0 < H) (hX : 0 < X) :
    (1/X)*(∫ z in X..2*X, ‖unitProgressionBinAverage E ζ μ u r H z‖^2) ≤
      2*((1/X)*(∫ z in X..2*X,
        ‖unitProgressionBinAverage E ζ μ u r H z-unitProgressionBinAverage E ζ μ v r H z‖^2))+
      2*((1/X)*(∫ z in X..2*X, ‖unitProgressionBinAverage E ζ μ v r H z‖^2)) := by
  have hdiff : IntervalIntegrable (fun z =>
      ‖unitProgressionBinAverage E ζ μ u r H z-unitProgressionBinAverage E ζ μ v r H z‖^2)
      volume X (2*X) := by
    simp_rw [unitProgressionBinAverage_sub]
    exact unitProgressionBinAverage_sq_integrable E ζ μ (u-v) r hH _ _
  have hv := unitProgressionBinAverage_sq_integrable E ζ μ v r hH X (2*X)
  have hu := unitProgressionBinAverage_sq_integrable E ζ μ u r hH X (2*X)
  have hp z : ‖unitProgressionBinAverage E ζ μ u r H z‖^2 ≤
      2*‖unitProgressionBinAverage E ζ μ u r H z-unitProgressionBinAverage E ζ μ v r H z‖^2+
      2*‖unitProgressionBinAverage E ζ μ v r H z‖^2 := by
    let a := unitProgressionBinAverage E ζ μ u r H z
    let b := unitProgressionBinAverage E ζ μ v r H z
    have hh : ‖a‖ ≤ ‖a-b‖+‖b‖ := by simpa only [sub_add_cancel] using norm_add_le (a-b) b
    have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
    nlinarith [sq_nonneg (‖a-b‖-‖b‖)]
  have he := intervalIntegral.integral_mono (by linarith : X ≤ 2*X) hu
    ((hdiff.const_mul 2).add (hv.const_mul 2)) hp
  rw [intervalIntegral.integral_add (hdiff.const_mul 2) (hv.const_mul 2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  convert mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/X) using 1
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/DilatedWindowEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory

theorem normalized_dilate_energy (f : ℝ → ℂ) (c : ℝ) {D X : ℝ} (hD : 0 < D) (hX : 0 < X) :
    (1/X)*(∫ z in X..2*X, ‖(c : ℂ)*f (z/D)‖^2) =
      c^2*((1/(X/D))*(∫ z in (X/D)..2*(X/D), ‖f z‖^2)) := by
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div (fun y => ‖f y‖^2) hD.ne']
  simp only [smul_eq_mul]
  rw [show 2*X/D = 2*(X/D) by ring]
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/NearCofactorWindow.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology ComplexConjugate


theorem near_zero_count_window : ∃ C : ℝ, ∃ K : ℕ, 0 < C ∧ 2 ≤ K ∧
    ∀ (N : ℕ) (a : ℝ), 1 ≤ a → K ≤ ⌊(N:ℝ)/a⌋₊ →
    ∀ F : ℕ → ℂ, F 1 = 1 → Multiplicative F → OneBounded F →
    ∀ Q P : Finset ℕ, (∀ p ∈ Q, p.Prime) → (∀ p ∈ P, p.Prime) →
    (∀ p ∈ Q, (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log (⌊(N:ℝ)/a⌋₊:ℝ)))) →
    squaredDistance F (mrtArchimedeanTwist 0) ⌊(2*N:ℝ)/a⌋₊ +
      (∑ p ∈ P, 1/(p:ℝ)) ≤ Real.log (Real.log (⌊(N:ℝ)/a⌋₊:ℝ))/8 →
    ∀ t : ℝ, |t| ≤ (Real.log (⌊(N:ℝ)/a⌋₊:ℝ))^((1:ℝ)/16) →
    ‖mrtCofactorPolynomial P (mrtMissingCoefficient F Q) N a t‖ ≤
      5*(2/(1+|t|)+C*(Real.log (⌊(N:ℝ)/a⌋₊:ℝ))^(-(1:ℝ)/16)) := by
  obtain ⟨C,hC,hmean⟩ := near_zero_count_prefix
  obtain ⟨K,hK⟩ := eventually_atTop.mp hmean
  refine ⟨C,max K 2,hC,le_max_right _ _,?_⟩
  intro N a ha hm F hF1 hFm hFb Q P hQ hP hcut hdist t ht
  let m := ⌊(N:ℝ)/a⌋₊
  let n := ⌊(2*N:ℝ)/a⌋₊
  have hm2 : 2 ≤ m := (le_max_right K 2).trans hm
  have hmK : K ≤ m := (le_max_left K 2).trans hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog : 0 < Real.log (m:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hx : 2 ≤ (N:ℝ)/a := (by exact_mod_cast hm2 : (2:ℝ) ≤ m).trans
    (Nat.floor_le (by positivity))
  apply mrt_cofactor_bound_of_prefix P (mrtMissingCoefficient F Q) N ha hx t (by positivity)
  intro k hk
  change k ∈ Icc m n at hk
  have hmk := (mem_Icc.mp hk).1
  have hkn := (mem_Icc.mp hk).2
  have hlogk : Real.log (m:ℝ) ≤ Real.log (k:ℝ) :=
    Real.log_le_log hm0 (by exact_mod_cast hmk)
  have hloglog : Real.log (Real.log (m:ℝ)) ≤ Real.log (Real.log (k:ℝ)) :=
    Real.log_le_log hlog hlogk
  have hcutk : ∀ p ∈ Q, (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log (k:ℝ))) := by
    intro p hp
    exact (hcut p hp).trans (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hlogk))
  have hdk : squaredDistance F (mrtArchimedeanTwist 0) k + (∑ p ∈ P, 1/(p:ℝ)) ≤
      Real.log (Real.log (k:ℝ))/8 := by
    have hdmono : squaredDistance F (mrtArchimedeanTwist 0) k ≤
        squaredDistance F (mrtArchimedeanTwist 0) n := by
      unfold squaredDistance
      apply sum_le_sum_of_subset_of_nonneg (halasz_prime_cutoff_subset hkn)
      intro p hp _
      have hprime := (mem_filter.mp hp).2
      have hr := (Complex.re_le_norm (F p)).trans (hFb p hprime.pos)
      simpa only [mrtArchimedeanTwist, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, map_one, mul_one] using
        div_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg p)
    linarith
  have htk : |t| ≤ (Real.log (k:ℝ))^((1:ℝ)/16) := ht.trans
    (Real.rpow_le_rpow hlog.le hlogk (by norm_num))
  have hh := hK k (hmK.trans hmk) F hF1 hFm hFb Q P hQ hP hcutk hdk t htk
  apply hh.trans
  have herr : (Real.log (k:ℝ))^(-(1:ℝ)/16) ≤ (Real.log (m:ℝ))^(-(1:ℝ)/16) :=
    Real.rpow_le_rpow_of_nonpos hlog hlogk (by norm_num)
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr hC.le)) (Nat.cast_nonneg k)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CanonicalFullEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped Classical

theorem canonical_full_energy {P Q η : ℝ} {J N : ℕ} (hJ : 0 < J)
    (hPbig : 2*Real.exp 1 ≤ P) (hP : 2 ≤ Real.log P) (hPQ : P ≤ Q)
    (hη : 0 < η) (hη' : η ≤ 1/12)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH : 2 ≤ mrtBaseResolution P Q η) (hN : 0 < N)
    (hupper : ∀ j ∈ range J, 2*mrtBandUpper Q (j+1) ≤ N)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hb : ∀ n, ‖F n‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤
      4*(∫ t in S ∩ mrtNoSmallBand (canonicalMellinBands P Q η).bins
        ((canonicalMellinBands P Q η).polynomial F) (canonicalMellinBands P Q η).threshold J,
        ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2)+
      2*(2816*Real.exp 1*(T/N+1)*(8/P+4/(mrtBaseResolution P Q η))+
        1024*Real.exp 2*(T*Q/N+1)*(mrtBaseResolution P Q η)⁻¹+2*(T/N+1)/P)+
      48*Real.exp 1*(T/N+2)*
        (((Ioc N (2*N)).filter fun n =>
          ¬mrtTypical (range J) (canonicalMellinBands P Q η).primes n).card:ℝ)/N := by
  classical
  let E := mrtTypical (range J) (canonicalMellinBands P Q η).primes
  let R := S ∩ mrtNoSmallBand (canonicalMellinBands P Q η).bins
    ((canonicalMellinBands P Q η).polynomial F) (canonicalMellinBands P Q η).threshold J
  have hr := angularMellin_energy_of_restriction E F hb hN hT hS
  have hm := angularMellin_restriction_energy E F hb hN hT
    (Set.inter_subset_left.trans hS : R ⊆ Set.Ioc (-T) T)
  have hc := canonical_mellin_energy_bound hJ hPbig hP hPQ hη hη' hbudget hH hN hupper
    F hF (fun n _ => hb n) hT hSm hS
  change (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤
    2*(∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
      (mrtTypicalCoefficient (range J) (canonicalMellinBands P Q η).primes F) t‖^2)+_ at hr
  change (∫ t in R, ‖angularMellinPolynomial (Ioc N (2*N))
    (mrtTypicalCoefficient (range J) (canonicalMellinBands P Q η).primes F) t‖^2) ≤ _ at hm
  dsimp only [E,R] at hr hm
  linear_combination hr + 2*hm + 2*hc

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ArithmeticBlockMatrix.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def arithmeticBlockMatrix (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (s : ℤ) (i k : Fin M) : ℝ :=
  let j := ((k.val : ℤ)+1)-((i.val : ℤ)+1)
  let n := s+((i.val : ℤ)+1)
  if j ∈ nonzeroShortLags T \ nonzeroShortLags H ∧
      n ∈ Icc 1 (arithmeticGraphVertexCap B N : ℤ) then
    rawArithmeticGraphKernel B L τ C T N j n.toNat/((B : ℝ)*T*N)
  else 0

noncomputable def blockLabels (M : ℕ) (s : ℤ) (F : ℕ → ℂ) (i : Fin M) : ℂ :=
  F (s+((i.val : ℤ)+1)).toNat

theorem complexEnergy_re_pair {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (z : ι → ℂ) :
    (complexEnergy K z).re = ∑ i, ∑ k, K i k*(star (z i)*z k).re := by
  simp [complexEnergy, mul_assoc]

theorem arithmeticBlockMatrix_energy (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (s : ℤ) (F : ℕ → ℂ) :
    (complexEnergy (arithmeticBlockMatrix B L τ C T N H M s) (blockLabels M s F)).re =
      ∑ i ∈ Icc 1 (M : ℤ), ∑ k ∈ Icc 1 (M : ℤ),
        if k-i ∈ nonzeroShortLags T \ nonzeroShortLags H ∧
            s+i ∈ Icc 1 (arithmeticGraphVertexCap B N : ℤ) then
          arithmeticVertexCorrelation B L τ C T N F (k-i) (s+i) else 0 := by
  rw [complexEnergy_re_pair]
  have hp (i k : Fin M) :
      arithmeticBlockMatrix B L τ C T N H M s i k *
          (star (blockLabels M s F i)*blockLabels M s F k).re =
        if ((k.val : ℤ)+1)-((i.val : ℤ)+1) ∈ nonzeroShortLags T \ nonzeroShortLags H ∧
            s+((i.val : ℤ)+1) ∈ Icc 1 (arithmeticGraphVertexCap B N : ℤ) then
          arithmeticVertexCorrelation B L τ C T N F
            (((k.val : ℤ)+1)-((i.val : ℤ)+1)) (s+((i.val : ℤ)+1)) else 0 := by
    unfold arithmeticBlockMatrix blockLabels
    dsimp only
    split_ifs with h
    · have hn : 0 ≤ s+((i.val : ℤ)+1) := le_trans (by norm_num) (mem_Icc.mp h.2).1
      have he : ((s+((i.val : ℤ)+1)).toNat : ℤ)+
          (((k.val : ℤ)+1)-((i.val : ℤ)+1)) = s+((k.val : ℤ)+1) := by
        rw [Int.toNat_of_nonneg hn]
        ring
      unfold arithmeticVertexCorrelation
      rw [he]
      ring
    · simp
  simp_rw [hp]
  calc
    _ = ∑ i : Fin M, ∑ k ∈ Icc 1 (M : ℤ),
        if k-((i.val : ℤ)+1) ∈ nonzeroShortLags T \ nonzeroShortLags H ∧
            s+((i.val : ℤ)+1) ∈ Icc 1 (arithmeticGraphVertexCap B N : ℤ) then
          arithmeticVertexCorrelation B L τ C T N F
            (k-((i.val : ℤ)+1)) (s+((i.val : ℤ)+1)) else 0 := by
      apply sum_congr rfl
      intro i _
      exact sum_block_indices M (fun k : ℤ =>
        if k-((i.val : ℤ)+1) ∈ nonzeroShortLags T \ nonzeroShortLags H ∧
            s+((i.val : ℤ)+1) ∈ Icc 1 (arithmeticGraphVertexCap B N : ℤ) then
          arithmeticVertexCorrelation B L τ C T N F
            (k-((i.val : ℤ)+1)) (s+((i.val : ℤ)+1)) else 0)
    _ = _ := sum_block_indices M (fun i : ℤ => ∑ k ∈ Icc 1 (M : ℤ),
      if k-i ∈ nonzeroShortLags T \ nonzeroShortLags H ∧
          s+i ∈ Icc 1 (arithmeticGraphVertexCap B N : ℤ) then
        arithmeticVertexCorrelation B L τ C T N F (k-i) (s+i) else 0)

theorem arithmeticBlockAverage_matrix (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (F : ℕ → ℂ) :
    arithmeticBlockAverage B L τ C T N H M F =
      (∑ s ∈ blockOrigins M (arithmeticGraphVertexCap B N),
        (complexEnergy (arithmeticBlockMatrix B L τ C T N H M s)
          (blockLabels M s F)).re)/(M : ℝ) := by
  rw [arithmeticBlockAverage_square]
  simp_rw [arithmeticBlockMatrix_energy]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BlockCutNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem complexEnergy_cutMaximum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ℝ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 2) :
    ‖complexEnergy K z‖ ≤ 16*kernelCutMaximum K := by
  classical
  apply complexEnergy_le_sixteen K (kernelCutMaximum K) _ z hz
  intro f g hf hg
  apply realBilinear_bound_of_signs K (kernelCutMaximum K) _ f g hf hg
  intro s t
  exact le_sup' (fun st : (ι → Bool) × (ι → Bool) =>
    |realBilinear K (fun i => cutSign (st.1 i)) (fun j => cutSign (st.2 j))|)
    (mem_univ (s,t))

theorem complexEnergy_re_cutNorm_le (M : ℕ) (K : Fin M → Fin M → ℝ)
    (z : Fin M → ℂ) (hz : ∀ i, ‖z i‖ ≤ 2) :
    |(complexEnergy K z).re|/(M : ℝ) ≤ 16*kernelCutNorm K := by
  have h := (Complex.abs_re_le_norm (complexEnergy K z)).trans
    (complexEnergy_cutMaximum_le K z hz)
  have hd := div_le_div_of_nonneg_right h (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  simpa only [kernelCutNorm,Fintype.card_fin,mul_div_assoc] using hd

theorem arithmeticBlockAverage_cutNorm (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 2) :
    |arithmeticBlockAverage B L τ C T N H M F| ≤
      16*∑ s ∈ blockOrigins M (arithmeticGraphVertexCap B N),
        kernelCutNorm (arithmeticBlockMatrix B L τ C T N H M s) := by
  rw [arithmeticBlockAverage_matrix,abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M)]
  calc
    _ ≤ (∑ s ∈ blockOrigins M (arithmeticGraphVertexCap B N),
        |(complexEnergy (arithmeticBlockMatrix B L τ C T N H M s)
          (blockLabels M s F)).re|)/(M : ℝ) :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg M)
    _ = ∑ s ∈ blockOrigins M (arithmeticGraphVertexCap B N),
        |(complexEnergy (arithmeticBlockMatrix B L τ C T N H M s)
          (blockLabels M s F)).re|/(M : ℝ) := sum_div _ _ _
    _ ≤ ∑ s ∈ blockOrigins M (arithmeticGraphVertexCap B N),
        16*kernelCutNorm (arithmeticBlockMatrix B L τ C T N H M s) := by
      apply sum_le_sum
      intro s _
      exact complexEnergy_re_cutNorm_le M _ _ (fun i => hF _)
    _ = _ := (mul_sum ..).symm

theorem positive_block_forces_cut_mass (B L : ℕ) (τ C : ℝ)
    (T N H M : ℕ) (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 2) {e : ℝ}
    (he : e ≤ arithmeticBlockAverage B L τ C T N H M F) :
    e/16 ≤ ∑ s ∈ blockOrigins M (arithmeticGraphVertexCap B N),
      kernelCutNorm (arithmeticBlockMatrix B L τ C T N H M s) := by
  have h := (le_abs_self (arithmeticBlockAverage B L τ C T N H M F)).trans
    (arithmeticBlockAverage_cutNorm B L τ C T N H M F hF)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
  linarith only [he,h]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BlockEnergyApproximation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem arithmetic_block_energy_approximation
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ T : ℕ,
      0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      T ≤ auxiliaryCutoff B → ∀ H M : ℕ, H ≤ T → T ≤ M →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ L : ℕ, ∀ τ C : ℝ, ∀ F : ℕ → ℂ, (∀ n, ‖F n‖ ≤ 2) →
      |arithmeticOffDiagonalGraph B L τ C T N F/((B : ℝ)*T) -
        arithmeticBlockAverage B L τ C T N H M F| ≤
          K*((H : ℝ)/T+(T : ℝ)/M)+ε := by
  obtain ⟨Ks,hKs,hshort⟩ := arithmetic_short_lags_removable hFord hMertens
  obtain ⟨Kb,hKb,hblock⟩ := arithmetic_block_endpoint_bound hFord hMertens
  refine ⟨Ks+Kb,add_pos hKs hKb,?_⟩
  filter_upwards [hshort,hblock] with B hBshort hBblock
  intro T hT hTs hTc H M hHT hTM ε hε
  filter_upwards [hBshort T hT hTs H hHT (hHT.trans hTc) (ε/2) (half_pos hε),
    hBblock T hT hTs hTc M hTM (ε/2) (half_pos hε)] with N hNs hNb
  intro L τ C F hF
  rw [arithmeticBlockAverage_eq_weighted B L τ C T N H M (hT.trans_le hTM) hTM F]
  have h1 := hNs L τ C F hF
  have h2 := hNb H L τ C F hF
  have hab := abs_sub_le (arithmeticOffDiagonalGraph B L τ C T N F/((B : ℝ)*T))
    (graphEnergyWithoutShortLags B L τ C T N H F)
    (blockWeightedGraphEnergy B L τ C T N H M F)
  have hcross1 : 0 ≤ Kb*((H : ℝ)/T) := by positivity
  have hcross2 : 0 ≤ Ks*((T : ℝ)/M) := by positivity
  have hsum : Ks*(H : ℝ)/T+ε/2+(Kb*(T : ℝ)/M+ε/2) ≤
      (Ks+Kb)*((H : ℝ)/T+(T : ℝ)/M)+ε := by
    calc
      _ ≤ Ks*(H : ℝ)/T+ε/2+(Kb*(T : ℝ)/M+ε/2)+
          (Kb*((H : ℝ)/T)+Ks*((T : ℝ)/M)) := by linarith only [hcross1,hcross2]
      _ = _ := by ring
  exact hab.trans ((add_le_add h1 h2).trans hsum)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PositiveBlockEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem block_scale_error_le (A T : ℕ) (hT : 0 < T) :
    (((T/A : ℕ) : ℝ)/(T : ℝ)+(T : ℝ)/(A*T : ℕ)) ≤ 2/(A : ℝ) := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hfloor := div_le_div_of_nonneg_right
    (Nat.cast_div_le (m := T) (n := A) : ((T/A : ℕ) : ℝ) ≤ (T : ℝ)/A)
    (Nat.cast_nonneg T)
  have he1 : ((T : ℝ)/A)/T = 1/(A : ℝ) := by field_simp
  have he2 : (T : ℝ)/(A*T : ℕ) = 1/(A : ℝ) := by push_cast; field_simp
  rw [he1] at hfloor
  rw [he2]
  rw [show (2 : ℝ)/(A : ℝ) = 1/(A : ℝ)+1/(A : ℝ) by ring]
  linarith only [hfloor]

theorem positive_blocks_of_graph
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput)
    {e : ℝ} (he : 0 < e) :
    ∃ A : ℕ, 0 < A ∧ ∀ (L : ℕ) (τ C : ℝ) (r : ℕ → ℕ), StrictMono r →
      ∀ F : ℕ → ℕ → ℂ, (∀ N n, ‖F N n‖ ≤ 2) →
      (∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        e ≤ arithmeticOffDiagonalGraph B L τ C (amplificationMultiplier B) (r N) (F (r N)) /
          ((B : ℝ)*amplificationMultiplier B)) →
      ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        e/2 ≤ arithmeticBlockAverage B L τ C (amplificationMultiplier B) (r N)
          (amplificationMultiplier B/A) (A*amplificationMultiplier B) (F (r N)) := by
  obtain ⟨K,hK,happrox⟩ := arithmetic_block_energy_approximation hFord hMertens
  obtain ⟨A,hA⟩ := exists_nat_gt (max (1 : ℝ) (8*K/e))
  have hA1 : (1 : ℝ) < A := lt_of_le_of_lt (le_max_left _ _) hA
  have hApos : 0 < A := by exact_mod_cast (lt_trans (by norm_num : (0 : ℝ) < 1) hA1)
  have hAlarge : 8*K/e < (A : ℝ) := lt_of_le_of_lt (le_max_right _ _) hA
  have herror : K*(2/(A : ℝ)) < e/4 := by
    have hAreal : (0 : ℝ) < A := by exact_mod_cast hApos
    have hprod := (div_lt_iff₀ he).mp hAlarge
    have hh : 8*K/(A : ℝ) < e := (div_lt_iff₀ hAreal).mpr (by nlinarith only [hprod])
    calc
      _ = (8*K/(A : ℝ))/4 := by ring
      _ < e/4 := div_lt_div_of_pos_right hh (by norm_num)
  refine ⟨A,hApos,?_⟩
  intro L τ C r hr F hF hgraph
  filter_upwards [happrox,hgraph,amplificationMultiplier_valid,
    amplificationMultiplier_le_cutoff] with B hB hGraph hT hTc
  let T := amplificationMultiplier B
  have hTM : T ≤ A*T := by nlinarith [hApos]
  have happ := hB T hT.1 hT.2 hTc (T/A) (A*T) (Nat.div_le_self _ _) hTM
    (e/4) (by positivity)
  filter_upwards [hr.tendsto_atTop.eventually happ,hGraph] with N hN hGN
  have hbound := hN L τ C (F (r N)) (hF (r N))
  have hscale := mul_le_mul_of_nonneg_left (block_scale_error_le A T hT.1) hK.le
  have hdiff := (le_abs_self
    (arithmeticOffDiagonalGraph B L τ C T (r N) (F (r N))/((B : ℝ)*T) -
      arithmeticBlockAverage B L τ C T (r N) (T/A) (A*T) (F (r N)))).trans hbound
  change e ≤ arithmeticOffDiagonalGraph B L τ C T (r N) (F (r N))/((B : ℝ)*T) at hGN
  linarith only [hdiff,hGN,hscale,herror]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SubsequencePositiveBlocks.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem nonzero_binLabel_correlation_along_forces_blocks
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
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ (e : ℝ) (A : ℕ), 0 < e ∧ 0 < A ∧
      ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ → τ ≤ samplingTau →
        ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
          ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
            e ≤ arithmeticBlockAverage B L τ C (amplificationMultiplier B) (r (s N))
              (amplificationMultiplier B/A) (A*amplificationMultiplier B)
              (fun n => movingBinLabel J₂ k₂ z₂ (r (s N)) n-μ) := by
  obtain ⟨s,hs,e,he,hgraph⟩ := nonzero_binLabel_correlation_along_forces_graph
    hFord hSD hM hMP J₁ hJ₁ k₁ hk₁ z₁ hz₁ J₂ hJ₂ k₂ hk₂ z₂ hz₂ μ hμ r hr hβ hmean
  obtain ⟨A,hA,hblocks⟩ := positive_blocks_of_graph hFord hM he
  refine ⟨s,hs,e/2,A,half_pos he,hA,?_⟩
  intro L τ hL hτ hτsmall
  obtain ⟨C₀,hC₀,hC⟩ := hgraph L τ hL hτ hτsmall
  refine ⟨C₀,hC₀,?_⟩
  intro C hCC
  exact hblocks L τ C (r ∘ s) (hr.comp hs)
    (fun N n => movingBinLabel J₂ k₂ z₂ N n-μ)
    (fun N n => norm_centered_binLabel_le_two
      (fun i => primeBin (N : ℝ) J₂ (k₂ i)) z₂ hz₂ μ hμ n) (hC C hCC)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BlockOriginSum.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem blockOrigins_sum_bound (M V K : ℕ) (f : ℤ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ s, 0 ≤ f s) (hleft : ∀ s < 0, f s ≤ D)
    (hsupport : ∀ s : ℤ, (K : ℤ) ≤ s → f s = 0) :
    (∑ s ∈ blockOrigins M V, f s) ≤ (M : ℝ)*D+∑ u ∈ range K, f (u : ℤ) := by
  let U := Ico (1-(M : ℤ)) 0 ∪ (range K).image (fun u : ℕ => (u : ℤ))
  have heq : (∑ s ∈ blockOrigins M V ∩ U, f s) = ∑ s ∈ blockOrigins M V, f s := by
    apply sum_subset inter_subset_left
    intro s hs hn
    have hs' := mem_Icc.mp hs
    have hsu : s ∉ U := by intro hu; exact hn (mem_inter.mpr ⟨hs,hu⟩)
    apply hsupport
    by_contra hk
    have hk' : s < (K : ℤ) := lt_of_not_ge hk
    apply hsu
    by_cases hz : s < 0
    · exact mem_union_left _ (mem_Ico.mpr ⟨hs'.1,hz⟩)
    · apply mem_union_right
      apply mem_image.mpr
      refine ⟨s.toNat,mem_range.mpr ?_,?_⟩
      · omega
      · exact Int.toNat_of_nonneg (le_of_not_gt hz)
  rw [← heq]
  calc
    _ ≤ ∑ s ∈ U, f s := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun s _ _ => hf s)
    _ ≤ (∑ s ∈ Ico (1-(M : ℤ)) 0, f s)+∑ s ∈ (range K).image (fun u : ℕ => (u : ℤ)), f s :=
      sum_union_le_nonneg _ _ f hf
    _ ≤ (M : ℝ)*D+∑ u ∈ range K, f (u : ℤ) := by
      apply add_le_add
      · calc
          _ ≤ ((Ico (1-(M : ℤ)) 0).card : ℝ)*D :=
            (sum_le_sum (fun s hs => hleft s (mem_Ico.mp hs).2)).trans_eq (by simp)
          _ ≤ (M : ℝ)*D := by
            apply mul_le_mul_of_nonneg_right _ hD
            exact_mod_cast (show (Ico (1-(M : ℤ)) 0).card ≤ M by rw [Int.card_Ico]; omega)
      · rw [sum_image]
        intro a _ b _ hab
        exact Int.ofNat_injective hab

end JointDickman

end OAI

end
