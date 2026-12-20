import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstPairMassBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTShortEuler
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedCandidateMultiplicity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszDenominatorBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeTaylor
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinLowFrequencyEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology

lemma angularMellinPolynomial_continuous (S : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (angularMellinPolynomial S a) := by
  unfold angularMellinPolynomial
  fun_prop

lemma angularMellin_bounded_energy_le (S : Finset ℕ) (a : ℕ → ℂ)
    {T δ : ℝ} (hT : 0 ≤ T) (_hδ : 0 ≤ δ)
    (hbound : ∀ t : ℝ, |t| ≤ T → ‖angularMellinPolynomial S a t‖ ≤ δ) :
    (∫ t in -T..T, ‖angularMellinPolynomial S a t‖ ^ 2) ≤ 2*T*δ^2 := by
  have hi : IntervalIntegrable (fun t => ‖angularMellinPolynomial S a t‖^2) volume (-T) T :=
    ((angularMellinPolynomial_continuous S a).norm.pow 2).intervalIntegrable (-T) T
  have hh := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hi
    (intervalIntegrable_const (c := δ^2)) (fun t ht =>
      pow_le_pow_left₀ (norm_nonneg _) (hbound t (abs_le.mpr ht)) 2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add,
    ←two_mul] using hh

lemma angularMellin_bounded_energy_tendsto {ι : Type*} (l : Filter ι)
    (S : ι → Finset ℕ) (a : ι → ℕ → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (hbound : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ t : ℝ, |t| ≤ T →
      ‖angularMellinPolynomial (S i) (a i) t‖ ≤ δ) :
    Tendsto (fun i => ∫ t in -T..T, ‖angularMellinPolynomial (S i) (a i) t‖^2)
      l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min 1 (ε/(2*(2*T+1)))
  have hden : 0 < 2*(2*T+1) := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hden)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδeps : (2*T+1)*δ ≤ ε/2 := by
    have hh := (le_div_iff₀ hden).mp (min_le_right (1 : ℝ) (ε/(2*(2*T+1))))
    change δ * (2*(2*T+1)) ≤ ε at hh
    linarith
  filter_upwards [hbound δ hδ] with i hi
  have hnonneg : 0 ≤ ∫ t in -T..T, ‖angularMellinPolynomial (S i) (a i) t‖^2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hb := angularMellin_bounded_energy_le (S i) (a i) hT hδ.le hi
  have hs : δ^2 ≤ δ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*T)]


theorem weightedBin_low_frequency_energy {J : ℕ} (hJ : 2 ≤ J)
    (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ ≤ 1) :
    ∃ μ : ℂ, ‖μ‖ ≤ 1 ∧ ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ∀ t : ℕ → ℝ, (∀ p ∈ P, 0 ≤ t p ∧ t p ≤ 1) →
      ∀ A T : ℝ, 0 < A → 0 ≤ T →
      Tendsto (fun x : ℝ => ∫ τ in -T..T,
        ‖angularMellinPolynomial (Ioc ⌊A*x⌋₊ ⌊4*(A*x)⌋₊)
          (centeredWeightedBinCoefficient J ζ μ P t x) τ‖^2) atTop (𝓝 0) := by
  obtain ⟨μ, hμ, hlow⟩ := weightedBin_low_frequency hJ ζ hζ
  refine ⟨μ, hμ, ?_⟩
  intro P hP t ht A T hA hT
  apply angularMellin_bounded_energy_tendsto atTop _ _ hT
  intro δ hδ
  exact hlow P hP t ht A T δ hA hT hδ

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/TypicalMellinLowFrequency.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory
open scoped Classical

lemma angularMellinPolynomial_sub (S : Finset ℕ) (a b : ℕ → ℂ) (t : ℝ) :
    angularMellinPolynomial S (fun n => a n-b n) t =
      angularMellinPolynomial S a t-angularMellinPolynomial S b t := by
  unfold angularMellinPolynomial
  simp_rw [sub_div, sub_mul]
  rw [Finset.sum_sub_distrib]

lemma norm_angularMellinPolynomial_le (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖angularMellinPolynomial S a t‖ ≤ ∑ n ∈ S, ‖a n‖ / n := by
  unfold angularMellinPolynomial
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_natCast]

lemma angularMellin_restriction_difference (E : ℕ → Prop) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {N K : ℕ} (hN : 0 < N) (t : ℝ) :
    ‖angularMellinPolynomial (Ioc N K) (fun n => if E n then f n else 0) t -
      angularMellinPolynomial (Ioc N K) f t‖ ≤
      (((Ioc N K).filter fun n => ¬E n).card : ℝ) / N := by
  rw [← angularMellinPolynomial_sub]
  apply (norm_angularMellinPolynomial_le _ _ _).trans
  calc
    _ ≤ ∑ n ∈ Ioc N K, if E n then 0 else (1/(N : ℝ)) := by
      apply sum_le_sum
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hN.trans (mem_Ioc.mp hn).1
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      by_cases hE : E n
      · simp [hE]
      · simp only [hE, ite_false, zero_sub, norm_neg]
        exact (div_le_div_of_nonneg_right (hf n) hn0.le).trans
          (one_div_le_one_div_of_le hN0 (by exact_mod_cast (mem_Ioc.mp hn).1.le))
    _ = _ := by
      calc
        _ = ∑ n ∈ Ioc N K, if ¬E n then (1/(N : ℝ)) else 0 := by
          apply sum_congr rfl
          intro n _
          by_cases h : E n <;> simp [h]
        _ = _ := by
          rw [← sum_filter]
          simp only [sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]


theorem angularMellin_restriction_low_energy (E : ℕ → Prop) (f b : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {N K : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N K)
      (fun n => (if E n then f n else 0)-b n) t‖^2) ≤
      2*(∫ t in -T..T, ‖angularMellinPolynomial (Ioc N K) (fun n => f n-b n) t‖^2) +
      4*T*((((Ioc N K).filter fun n => ¬E n).card : ℝ)/N)^2 := by
  let δ : ℝ := (((Ioc N K).filter fun n => ¬E n).card : ℝ)/N
  have hd : 0 ≤ δ := by dsimp [δ]; positivity
  have hpoint (t : ℝ) :
      ‖angularMellinPolynomial (Ioc N K) (fun n => (if E n then f n else 0)-b n) t‖^2 ≤
        2*‖angularMellinPolynomial (Ioc N K) (fun n => f n-b n) t‖^2 + 2*δ^2 := by
    have hb := angularMellin_restriction_difference E f hf (K := K) hN t
    change _ ≤ δ at hb
    have he : angularMellinPolynomial (Ioc N K) (fun n => (if E n then f n else 0)-b n) t =
        (angularMellinPolynomial (Ioc N K) (fun n => if E n then f n else 0) t -
          angularMellinPolynomial (Ioc N K) f t) +
        angularMellinPolynomial (Ioc N K) (fun n => f n-b n) t := by
      simp only [angularMellinPolynomial_sub]
      ring
    rw [he]
    have hh := norm_add_le
      (angularMellinPolynomial (Ioc N K) (fun n => if E n then f n else 0) t -
        angularMellinPolynomial (Ioc N K) f t)
      (angularMellinPolynomial (Ioc N K) (fun n => f n-b n) t)
    have h1 := norm_nonneg (angularMellinPolynomial (Ioc N K) (fun n => if E n then f n else 0) t -
        angularMellinPolynomial (Ioc N K) f t)
    have h2 := norm_nonneg (angularMellinPolynomial (Ioc N K) (fun n => f n-b n) t)
    have h3 := norm_nonneg ((angularMellinPolynomial (Ioc N K) (fun n => if E n then f n else 0) t -
        angularMellinPolynomial (Ioc N K) f t) +
        angularMellinPolynomial (Ioc N K) (fun n => f n-b n) t)
    nlinarith [sq_nonneg (δ-‖angularMellinPolynomial (Ioc N K) (fun n => f n-b n) t‖)]
  have hi (a : ℕ → ℂ) : IntervalIntegrable
      (fun t => ‖angularMellinPolynomial (Ioc N K) a t‖^2) volume (-T) T :=
    ((angularMellinPolynomial_continuous _ _).norm.pow 2).intervalIntegrable _ _
  have hh := intervalIntegral.integral_mono (by linarith : -T ≤ T) (hi _)
    (((hi _).const_mul 2).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add ((hi _).const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hh
  simp only [smul_eq_mul] at hh
  change _ ≤ 2*(∫ t in -T..T, ‖angularMellinPolynomial (Ioc N K) (fun n => f n-b n) t‖^2) + 4*T*δ^2
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinRestrictionEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped Classical

theorem angularMellin_restriction_error_energy (E : ℕ → Prop) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N))
      (fun n => (if E n then f n else 0)-f n) t‖^2) ≤
      8*Real.exp 1*(T/N+2)*(((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N := by
  classical
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs : (∑ n ∈ Ioc N (2*N),
      ‖((if E n then f n else 0)-f n)/(n:ℂ)‖^2) ≤
      (((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/(N:ℝ)^2 := by
    calc
      _ ≤ ∑ n ∈ Ioc N (2*N), if ¬E n then (1/(N:ℝ))^2 else 0 := by
        apply sum_le_sum
        intro n hn
        have hnr : 0 < (n:ℝ) := by exact_mod_cast hN.trans (mem_Ioc.mp hn).1
        by_cases he : E n
        · simp [he]
        · simp only [he,ite_false,not_false_eq_true,ite_true,zero_sub,norm_div,
            norm_neg,Complex.norm_natCast]
          apply pow_le_pow_left₀ (by positivity)
          exact (div_le_div_of_nonneg_right (hf n) hnr.le).trans
            (one_div_le_one_div_of_le hNr (by exact_mod_cast (mem_Ioc.mp hn).1.le))
      _ = _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul,div_pow]
        ring
  have hb := mrt_dirichlet_mean_square_subset (Ioc N (2*N)) (N := 2*N) (by
    intro n hn
    exact mem_Ioc.mpr ⟨hN.trans (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩)
    (fun n => ((if E n then f n else 0)-f n)/(n:ℂ)) hT
  change (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N))
    (fun n => (if E n then f n else 0)-f n) t‖^2) ≤ _ at hb
  apply hb.trans
  calc
    _ ≤ 8*Real.exp 1*(T+((2*N:ℕ):ℝ))*
        ((((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/(N:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by push_cast; field_simp


theorem angularMellin_restriction_energy (E : ℕ → Prop) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {S : Set ℝ} (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
      (fun n => if E n then f n else 0) t‖^2) ≤
      2*(∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2)+
        16*Real.exp 1*(T/N+2)*(((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N := by
  classical
  have hs := mrt_restricted_energy_split
    (angularMellinPolynomial (Ioc N (2*N)) (fun n => if E n then f n else 0))
    (angularMellinPolynomial (Ioc N (2*N)) f)
    (angularMellinPolynomial_continuous _ _) (angularMellinPolynomial_continuous _ _) hT.le hS
  simp_rw [← angularMellinPolynomial_sub] at hs
  have he := angularMellin_restriction_error_energy E f hf hN hT
  calc
    _ ≤ _ := hs
    _ ≤ 2*(8*Real.exp 1*(T/N+2)*
        (((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N)+
        2*(∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) := by
      gcongr
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinRestrictionRestore.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped Classical

theorem angularMellin_energy_of_restriction (E : ℕ → Prop) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {S : Set ℝ} (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤
      2*(∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
        (fun n => if E n then f n else 0) t‖^2)+
      16*Real.exp 1*(T/N+2)*(((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N := by
  classical
  have hs := mrt_restricted_energy_split
    (angularMellinPolynomial (Ioc N (2*N)) f)
    (angularMellinPolynomial (Ioc N (2*N)) (fun n => if E n then f n else 0))
    (angularMellinPolynomial_continuous _ _) (angularMellinPolynomial_continuous _ _) hT.le hS
  have he := angularMellin_restriction_error_energy E f hf hN hT
  simp_rw [angularMellinPolynomial_sub, norm_sub_rev] at he
  calc
    _ ≤ _ := hs
    _ ≤ 2*(8*Real.exp 1*(T/N+2)*
        (((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N)+
        2*(∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
          (fun n => if E n then f n else 0) t‖^2) := by gcongr
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinBandSelection.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology Classical

lemma exists_mellin_band_above (Q Y : ℝ) (hQ : 1 ≤ Real.log Q) :
    ∃ j : ℕ, Y < Real.log (mrtBandUpper Q (j+1)) := by
  obtain ⟨j, hj⟩ := exists_nat_gt Y
  refine ⟨j, hj.trans_le ?_⟩
  have hjs : (j : ℝ) ≤ (j+1 : ℕ) := by exact_mod_cast (show j ≤ j+1 by omega)
  exact hjs.trans (mrt_band_index_le_log_upper Q (j+1) (by omega) hQ)

noncomputable def mellinBandCount (Q Y : ℝ) (hQ : 1 ≤ Real.log Q) : ℕ :=
  Nat.find (exists_mellin_band_above Q Y hQ)

lemma mellinBandCount_next (Q Y : ℝ) (hQ : 1 ≤ Real.log Q) :
    Y < Real.log (mrtBandUpper Q (mellinBandCount Q Y hQ+1)) :=
  Nat.find_spec (exists_mellin_band_above Q Y hQ)

lemma mellinBandCount_good (Q Y : ℝ) (hQ : 1 ≤ Real.log Q)
    {j : ℕ} (hj : j < mellinBandCount Q Y hQ) :
    mrtBandUpper Q (j+1) ≤ Real.exp Y := by
  have hh : ¬Y < Real.log (mrtBandUpper Q (j+1)) :=
    Nat.find_min (exists_mellin_band_above Q Y hQ) hj
  have hl := le_of_not_gt hh
  have hup : 0 < mrtBandUpper Q (j+1) := Real.exp_pos _
  calc
    _ = Real.exp (Real.log (mrtBandUpper Q (j+1))) := (Real.exp_log hup).symm
    _ ≤ _ := Real.exp_le_exp.mpr hl

lemma mellinBandCount_tendsto (Q : ℝ) (hQ : 1 ≤ Real.log Q) :
    Tendsto (fun Y => mellinBandCount Q Y hQ) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (Real.log (mrtBandUpper Q (b+1)))] with Y hY
  by_contra hnot
  have hb : mellinBandCount Q Y hQ+1 ≤ b+1 := by omega
  have hh := mrt_log_band_upper_mono hQ (by omega) hb
  linarith [mellinBandCount_next Q Y hQ]

lemma twice_exp_sqrt_log_le {X : ℝ} (hX : 0 < X) (hL : 4 ≤ Real.log X) :
    2*Real.exp (Real.sqrt (Real.log X)) ≤ X := by
  have hs : Real.sqrt (Real.log X) ≤ Real.log X/2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> nlinarith
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = Real.exp (Real.log 2 + Real.sqrt (Real.log X)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr (by linarith)
    _ = X := Real.exp_log hX

lemma selected_mellin_bands_fit (Q X : ℝ) (hQ : 1 ≤ Real.log Q)
    (hX : 0 < X) (hL : 4 ≤ Real.log X) :
    ∀ j ∈ range (mellinBandCount Q (Real.sqrt (Real.log X)) hQ),
      2*mrtBandUpper Q (j+1) ≤ X := by
  intro j hj
  exact (mul_le_mul_of_nonneg_left
    (mellinBandCount_good Q _ hQ (mem_range.mp hj)) (by norm_num)).trans
    (twice_exp_sqrt_log_le hX hL)

lemma selected_mellin_bands_sieve (Q X : ℝ) (hQ : 1 ≤ Real.log Q)
    (hL : 1 ≤ Real.log X) :
    ∀ j ∈ range (mellinBandCount Q (Real.sqrt (Real.log X)) hQ),
      mrtBandUpper Q (j+1) ≤ Real.exp ((Real.log X)^(99/100 : ℝ)) := by
  intro j hj
  apply (mellinBandCount_good Q _ hQ (mem_range.mp hj)).trans
  apply Real.exp_le_exp.mpr
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

theorem selected_mellin_count : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop, ∀ P Q η : ℝ, 2 ≤ P → P ≤ Q →
      ∀ hQ : 1 ≤ Real.log Q,
      (((range (⌊3*X⌋₊+1)).filter fun n =>
        ¬mrtTypical (range (mellinBandCount Q (Real.sqrt (Real.log X)) hQ))
          (canonicalMellinBands P Q η).primes n).card : ℝ) / X ≤ C*Real.log P/Real.log Q := by
  obtain ⟨C, hC, hbound⟩ := canonical_typical_prefix_count
  refine ⟨C, hC, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually hbound,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop (1 : ℝ)] with X hbound hL hX
  intro P Q η hP hPQ hQ
  apply hbound P Q η X _ hP hPQ hQ hX (selected_mellin_bands_sieve Q X hQ (by linarith))
  have hX0 : 0 < X := by linarith
  have hr : (Real.log X)^(199/200 : ℝ) ≤ Real.log X :=
    Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have he := Real.exp_le_exp.mpr hr
  rw [Real.exp_log hX0] at he
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinLastBandGrowth.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology

lemma next_band_log_le_lower_sq {P Q : ℝ} (hP : 1 ≤ Real.log P)
    (hQ : 1 ≤ Real.log Q) {j : ℕ} (hj : 8 ≤ j) :
    Real.log (mrtBandUpper Q (j+1)) ≤ (Real.log (mrtBandLower P Q j))^2 := by
  have hj4 : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
  have hj0 : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  have hstep : ((j+1:ℕ):ℝ) ≤ 2*(j:ℝ) := by push_cast; linarith
  have htwo : (2:ℝ)^(4*j+6) ≤ (j:ℝ)^(4*j-6) := by
    calc
      _ ≤ (2:ℝ)^(2*(4*j-6)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (4:ℝ)^(4*j-6) := by rw [pow_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hj4 _
  have hp : ((j+1:ℕ):ℝ)^(4*(j+1)+2) ≤ (j:ℝ)^(8*j) := by
    calc
      _ = ((j+1:ℕ):ℝ)^(4*j+6) := by congr 1
      _ ≤ (2*(j:ℝ))^(4*j+6) := pow_le_pow_left₀ (by positivity) hstep _
      _ = (2:ℝ)^(4*j+6)*(j:ℝ)^(4*j+6) := mul_pow _ _ _
      _ ≤ (j:ℝ)^(4*j-6)*(j:ℝ)^(4*j+6) :=
        mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = (j:ℝ)^(8*j) := by rw [← pow_add]; congr 1; omega
  have hqpow : (Real.log Q)^(j+1) ≤ (Real.log Q)^(2*(j-1)) :=
    pow_le_pow_right₀ hQ (by omega)
  have hpp : 1 ≤ (Real.log P)^2 := one_le_pow₀ hP
  simp only [mrtBandUpper,mrtBandLower,Real.log_exp]
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  have hprod := mul_le_mul hp hqpow (by positivity) (by positivity)
  have he1 : 4*j*2=8*j := by omega
  rw [he1]
  simpa only [Nat.mul_comm] using hprod.trans
    (le_mul_of_one_le_right
      (show 0 ≤ (j:ℝ)^(8*j)*(Real.log Q)^(2*(j-1)) by positivity) hpp)


theorem last_selected_band_lower (P Q : ℝ) (hP : 1 ≤ Real.log P)
    (hQ : 1 ≤ Real.log Q) :
    ∀ᶠ X : ℝ in atTop, let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
      8 ≤ J ∧ (Real.log X)^(1/4:ℝ) ≤ Real.log (mrtBandLower P Q J) := by
  have hJ := (mellinBandCount_tendsto Q hQ).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [hJ.eventually (eventually_ge_atTop 8),eventually_ge_atTop 1]
    with X hXJ hX
  dsimp only
  let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
  refine ⟨hXJ,?_⟩
  have hl := (mellinBandCount_next Q (Real.sqrt (Real.log X)) hQ).le.trans
    (next_band_log_le_lower_sq hP hQ hXJ)
  have hL : 0 ≤ Real.log (mrtBandLower P Q J) := by
    simp only [mrtBandLower,Real.log_exp]
    positivity
  have hs : Real.sqrt (Real.sqrt (Real.log X)) ≤ Real.log (mrtBandLower P Q J) :=
    (Real.sqrt_le_iff).mpr ⟨hL,hl⟩
  have he : Real.sqrt (Real.sqrt (Real.log X)) = (Real.log X)^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (Real.log_nonneg hX)]
    norm_num
  rwa [he] at hs

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinEndpointScales.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

theorem mellin_endpoint_scales : ∀ᶠ X : ℝ in atTop, ∀ L : ℝ,
    Real.exp ((Real.log X)^(1/4:ℝ)-1) ≤ L → L ≤ Real.exp (Real.sqrt (Real.log X)) →
    let M := ⌈2*L⌉₊
    2 ≤ M ∧ 1 ≤ Real.log (M:ℝ) ∧ (Real.log X)^100 ≤ (M:ℝ) ∧
      (M:ℝ) ≤ X^(1/100:ℝ) := by
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp Real.tendsto_log_atTop
  have hlim : Tendsto (fun X : ℝ => 100*Real.log (Real.log X)/(Real.log X)^(1/4:ℝ))
      atTop (𝓝 0) := by
    have hh := ((log_power_div_power_tendsto_zero 1 (by norm_num : (0:ℝ)<1/4)).comp
      Real.tendsto_log_atTop).const_mul 100
    simpa only [Function.comp_def,Real.rpow_one,mul_zero,mul_div_assoc] using hh
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100000),
    hpow.eventually (eventually_ge_atTop 2),
    hlim.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/2)),
    eventually_gt_atTop (0:ℝ)] with X hlog hpowX hlimX hX
  change 2 ≤ (Real.log X)^(1/4:ℝ) at hpowX
  intro L hLlo hLhi M
  have hlog0 : 0 < Real.log X := by linarith
  have hp0 : 0 < (Real.log X)^(1/4:ℝ) := Real.rpow_pos_of_pos hlog0 _
  have hb := (div_le_iff₀ hp0).mp hlimX
  have hlowlog : 100*Real.log (Real.log X) ≤ (Real.log X)^(1/4:ℝ)-1 := by
    linarith
  have hLe : Real.exp 1 ≤ L := (Real.exp_le_exp.mpr (by linarith)).trans hLlo
  have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans hLe
  have hMlo : 2*L ≤ (M:ℝ) := Nat.le_ceil _
  have hMhi : (M:ℝ) ≤ 3*L := by
    have hh := Nat.ceil_lt_add_one (show 0≤2*L by positivity)
    dsimp [M]
    linarith
  have hM0 : 0 < (M:ℝ) := by linarith
  refine ⟨by exact_mod_cast (show (2:ℝ)≤M by linarith),?_,?_,?_⟩
  · have hh := Real.log_le_log (Real.exp_pos 1) (hLe.trans (by linarith : L≤(M:ℝ)))
    simpa only [Real.log_exp] using hh
  · have he : (Real.log X)^100 = Real.exp (100*Real.log (Real.log X)) := by
      rw [show Real.exp (100*Real.log (Real.log X)) =
        (Real.exp (Real.log (Real.log X)))^100 by
          simpa using Real.exp_nat_mul (Real.log (Real.log X)) 100,
        Real.exp_log hlog0]
    rw [he]
    exact ((Real.exp_le_exp.mpr hlowlog).trans hLlo).trans (by linarith)
  · have hs : Real.sqrt (Real.log X) ≤ Real.log X/200 := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · positivity
      · have hm := mul_nonneg (show 0≤Real.log X-40000 by linarith) hlog0.le
        nlinarith
    have hlog3 : Real.log 3 ≤ 2 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
      linarith
    have he : 3*Real.exp (Real.sqrt (Real.log X)) ≤ X^(1/100:ℝ) := by
      rw [Real.rpow_def_of_pos hX,show (3:ℝ)=Real.exp (Real.log 3) by
        rw [Real.exp_log (by norm_num : (0:ℝ)<3)],← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    exact hMhi.trans ((mul_le_mul_of_nonneg_left hLhi (by norm_num)).trans he)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterBinShort.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem all_characters_weightedBinAverage_short
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hBill : FiniteBinDistributionInput)
    {J : ℕ} (hJ : 2 ≤ J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (P : ℕ → Finset ℕ) (hP : ∀ B p, p ∈ P B → p.Prime)
    (t : ℕ → ℕ → ℝ) (ht : ∀ B p, p ∈ P B → 0 ≤ t B p ∧ t B p ≤ 1)
    {q : ℕ} [NeZero q] (A scale H : ℕ → ℝ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hH : Tendsto H atTop atTop) :
    ∃ μ : ℂ, ‖μ‖ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      ∀ χ : DirichletCharacter ℂ q,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖twistedWeightedBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (finitePrimeWeight (P B) (t B)) χ (H B) z‖^2) < ε := by
  obtain ⟨μ,hμ,hprincipal⟩ := principal_weightedBinAverage_short hMR hBill hJ ζ hζ
    P hP t ht (q := q) A scale H hA hscale hH
  refine ⟨μ,hμ,?_⟩
  intro ε hε
  have hχ (χ : DirichletCharacter ℂ q) : ∀ᶠ B in atTop, ∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖twistedWeightedBinAverage (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (finitePrimeWeight (P B) (t B)) χ (H B) z‖^2) < ε := by
    by_cases he : χ = 1
    · subst χ
      exact hprincipal ε hε
    · exact nonprincipal_weightedBinAverage_short hMRT hKMT hM J (by omega)
        (fun i : Fin (J-1) => i.val+1) (fun _ => by omega) ζ μ P hP t ht χ he
        A scale H hA hscale hH ε hε
  filter_upwards [eventually_all.mpr hχ] with B hb
  exact eventually_all.mpr hb

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CoarseLaplaceApproximation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem primeCoarseFeature_laplace_approximation
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {m : ℕ} (hm : 0 < m) (d : Fin m) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∀ᶠ B : ℕ in atTop,
      (∑ x, fullPrimeMass (auxiliaryPrimes B) x*
        (primeCoarseFeature m B d x-
          ∑ v ∈ range (P.natDegree+1), P.coeff v*primeLaplaceFeature (auxiliaryPrimes B) B v x)^2) < ε := by
  obtain ⟨M,C,hM0,hC,hb⟩ := primeHalfLogInterval_upper hSD hSW hM hMP
  let D := channelMesh m
  have hD : 0 < D := channelMesh_pos hm
  let δ := min (1/8 : ℝ) (ε*D^2/(16*(M+1)))
  let η := min (1 : ℝ) (ε/8)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδsmall : δ ≤ 1/8 := min_le_left _ _
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηsmall : 2*η^2 ≤ ε/4 := by
    have h₁ : η ≤ 1 := min_le_left _ _
    have h₂ : η ≤ ε/8 := min_le_right _ _
    nlinarith
  have hδsmall' : 4*M*δ/D^2 ≤ ε/4 := by
    have h₁ : δ ≤ ε*D^2/(16*(M+1)) := min_le_right _ _
    have h₂ := (le_div_iff₀ (by positivity : 0 < 16*(M+1))).mp h₁
    apply (div_le_iff₀ (by positivity : 0 < D^2)).mpr
    nlinarith
  obtain ⟨P,hP⟩ := interval_polynomial_approximation
    (fun t => logIntervalRamp (channelLower m d) (channelUpper m d) δ t/D)
    (((logIntervalRamp_continuous _ _ hδ).div_const D).continuousOn) hη
  have ht : Tendsto (fun B : ℕ => 4*C/D^2*(B : ℝ)^(-(80 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 80)).comp
        tendsto_natCast_atTop_atTop).const_mul (4*C/D^2))
  refine ⟨P,?_⟩
  filter_upwards [hb,ht.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < ε/4)),
    eventually_gt_atTop 0] with B hb htail hB
  have he := coarseFeature_polynomial_error hm hB d hδ hδsmall P
    (fun t ht => (hP t ht).le) hb
  change _ ≤ 4*M*δ/D^2+4*C/D^2*(B : ℝ)^(-(80 : ℝ))+2*η^2 at he
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SelectedMellinDensity.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology

theorem selected_dyadic_missing : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ P Q η : ℝ, 2 ≤ P → P ≤ Q →
      ∀ hQ : 1 ≤ Real.log Q,
      (((Ioc N (2*N)).filter fun n =>
        ¬mrtTypical (range (mellinBandCount Q (Real.sqrt (Real.log (N:ℝ))) hQ))
          (canonicalMellinBands P Q η).primes n).card:ℝ)/N ≤ C*Real.log P/Real.log Q := by
  obtain ⟨C,hC,hbound⟩ := selected_mellin_count
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound.filter_mono tendsto_natCast_atTop_atTop] with N hN
  intro P Q η hP hPQ hQ
  apply le_trans _ (hN P Q η hP hPQ hQ)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn,hbad⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨mem_range.mpr ?_,hbad⟩
  have hle : (n:ℝ) ≤ 3*(N:ℝ) := by
    have hh : (n:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (mem_Ioc.mp hn).2
    linarith [show (0:ℝ)≤N by positivity]
  have hlt : (n:ℝ) < (⌊3*(N:ℝ)⌋₊:ℝ)+1 :=
    hle.trans_lt (Nat.lt_floor_add_one (3*(N:ℝ)))
  exact_mod_cast hlt

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinDyadicLowFrequency.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem angularMellin_uniform_dyadic_low (f : ℝ → ℕ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x n, ‖f x n‖ ≤ C) (hf0 : ∀ x, f x 0 = 0)
    (hmean : ∀ A : ℝ, 0 < A → Tendsto
      (fun x : ℝ => (∑ n ∈ Ioc 0 ⌊A*x⌋₊, f x n)/(x:ℂ)) atTop (𝓝 0))
    {a b T ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ N : ℕ, a*x ≤ N → (N:ℝ) ≤ b*x →
      ∀ t : ℝ, |t| ≤ T → ‖angularMellinPolynomial (Ioc N (2*N)) (f x) t‖ ≤ ε := by
  let δ := ε*a/(5+3*T)
  have hd : 0 < 5+3*T := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [uniform_prefix_of_marginal_means f hC hf hmean (2*b)
    (by positivity) hδ,eventually_gt_atTop (0:ℝ)] with x hpre hx
  intro N hlo hhi t ht
  have hn : (0:ℝ)<N := (mul_pos ha hx).trans_le hlo
  have hp : ∀ u ∈ Set.Icc (N:ℝ) (2*(N:ℝ)),
      ‖∑ n ∈ Icc 0 ⌊u⌋₊, f x n‖ ≤ δ*x := by
    intro u hu
    rw [←Ioc_insert_left (Nat.zero_le ⌊u⌋₊),sum_insert (by simp),hf0,zero_add]
    exact hpre u ⟨hn.le.trans hu.1,hu.2.trans (by linarith)⟩
  have hh := angularMellinPolynomial_le_of_prefix_interval (f x) hn
    (by linarith : (N:ℝ) ≤ 2*N) (by linarith : 2*(N:ℝ) ≤ 4*N)
    hT (mul_nonneg hδ.le hx.le) ht hp
  have heq : (2*N:ℝ) = ((2*N:ℕ):ℝ) := by push_cast; rfl
  rw [heq,Nat.floor_natCast,Nat.floor_natCast] at hh
  apply hh.trans
  calc
    (5+3*T)*(δ*x)/(N:ℝ) = ε*(a*x)/(N:ℝ) := by dsimp [δ]; field_simp
    _ ≤ ε := (div_le_iff₀ hn).mpr (mul_le_mul_of_nonneg_left hlo hε.le)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinFrequencyTail.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations

lemma angularMellin_dyadic_mean_square (f : ℕ → ℂ) {C : ℝ}
    (_hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) {N : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤
      16*Real.exp 1*C^2*(T/N+1) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hs : (∑ n ∈ Ioc N (2*N), ‖f n/(n:ℂ)‖^2) ≤ C^2/(N:ℝ) := by
    calc
      _ ≤ ∑ n ∈ Ioc N (2*N), C^2*((n:ℝ)^2)⁻¹ := by
        apply sum_le_sum
        intro n hmem
        have hnr : (0:ℝ)<n := by exact_mod_cast hN.trans (mem_Ioc.mp hmem).1
        rw [norm_div,Complex.norm_natCast,div_pow]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf n) 2) (by positivity)
      _ = C^2*(∑ n ∈ Ioc N (2*N), ((n:ℝ)^2)⁻¹) := (mul_sum _ _ _).symm
      _ ≤ C^2*((N:ℝ)⁻¹-((2*N:ℕ):ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (α:=ℝ) hN.ne' (by omega)) (sq_nonneg _)
      _ ≤ C^2/(N:ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg _)
  have hb := mrt_dirichlet_mean_square_subset (Ioc N (2*N)) (N:=2*N) (by
    intro n hn'
    exact mem_Ioc.mpr ⟨hN.trans (mem_Ioc.mp hn').1,(mem_Ioc.mp hn').2⟩)
    (fun n => f n/(n:ℂ)) hT
  change (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤ _ at hb
  calc
    _ ≤ 8*Real.exp 1*(T+((2*N:ℕ):ℝ))*(C^2/N) :=
      hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    _ = 8*Real.exp 1*C^2*(T/N+2) := by push_cast; field_simp
    _ ≤ _ := by
      have hd : 0 ≤ T/(N:ℝ) := by positivity
      nlinarith only [mul_nonneg (show 0 ≤ Real.exp 1*C^2 by positivity) hd]

lemma angularMellin_extend_affine (f : ℕ → ℂ) {C A B : ℝ}
    (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {N : ℕ} (hN : 0 < N)
    (hb : ∀ T : ℝ, 1 ≤ T → T ≤ N →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤ A+B*T/N) :
    ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤
        A+(B+32*Real.exp 1*C^2)*T/N := by
  intro T hT
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  by_cases hTN : T ≤ N
  · apply (hb T hT hTN).trans
    have hpos : 0 ≤ 32*Real.exp 1*C^2*T/N := by positivity
    linear_combination hpos
  · have ht : (N:ℝ)<T := lt_of_not_ge hTN
    have hratio : 1 ≤ T/(N:ℝ) := (le_div_iff₀ hn).mpr (by simpa using ht.le)
    have he := angularMellin_dyadic_mean_square f hC hf hN (by linarith : 0<T)
    have hc := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 16*Real.exp 1*C^2 by positivity)
    have hbt : 0 ≤ B*T/N := by positivity
    linear_combination he + hc + hbt + hA

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinEnergyAlgebra.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations

lemma angularMellinPolynomial_const_mul (K : Finset ℕ) (f : ℕ → ℂ) (c : ℂ) (t : ℝ) :
    angularMellinPolynomial K (fun n => c*f n) t = c*angularMellinPolynomial K f t := by
  simp only [angularMellinPolynomial,mul_div_assoc,mul_assoc,mul_sum]

lemma angularMellin_centered_energy (K : Finset ℕ) (f g : ℕ → ℂ) {c : ℂ}
    (hc : ‖c‖ ≤ 1) {T : ℝ} (hT : 0 ≤ T) {S : Set ℝ}
    (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S, ‖angularMellinPolynomial K (fun n => f n-c*g n) t‖^2) ≤
      2*(∫ t in S, ‖angularMellinPolynomial K f t‖^2)+
      2*(∫ t in S, ‖angularMellinPolynomial K g t‖^2) := by
  have hi (a : ℕ → ℂ) := mrt_continuous_square_integrable
    (angularMellinPolynomial_continuous K a) hT hS
  calc
    _ ≤ ∫ t in S, (2*‖angularMellinPolynomial K f t‖^2+
        2*‖angularMellinPolynomial K g t‖^2) := by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        (((hi f).const_mul 2).add ((hi g).const_mul 2))
      intro t _
      rw [angularMellinPolynomial_sub,angularMellinPolynomial_const_mul]
      have hn := norm_sub_le (angularMellinPolynomial K f t) (c*angularMellinPolynomial K g t)
      have hm : ‖c*angularMellinPolynomial K g t‖ ≤ ‖angularMellinPolynomial K g t‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hc
      change ‖angularMellinPolynomial K f t-c*angularMellinPolynomial K g t‖^2 ≤
        2*‖angularMellinPolynomial K f t‖^2+2*‖angularMellinPolynomial K g t‖^2
      nlinarith [norm_nonneg (angularMellinPolynomial K f t),
        norm_nonneg (angularMellinPolynomial K g t),
        norm_nonneg (angularMellinPolynomial K f t-c*angularMellinPolynomial K g t),
        sq_nonneg (‖angularMellinPolynomial K f t‖-‖angularMellinPolynomial K g t‖)]
    _ = _ := by
      rw [integral_add ((hi f).const_mul 2) ((hi g).const_mul 2),
        integral_const_mul,integral_const_mul]

lemma angularMellin_frequency_split (K : Finset ℕ) (f : ℕ → ℂ)
    {T U : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U) :
    (∫ t in -T..T, ‖angularMellinPolynomial K f t‖^2) ≤
      (∫ t in -U..U, ‖angularMellinPolynomial K f t‖^2)+
      (∫ t in Set.Ioc (-T) T \ Set.Ioc (-U) U, ‖angularMellinPolynomial K f t‖^2) := by
  have hi := mrt_continuous_square_integrable
    (angularMellinPolynomial_continuous K f) hT (Set.Subset.refl (Set.Ioc (-T) T))
  have he := integral_inter_add_sdiff measurableSet_Ioc hi (t:=Set.Ioc (-U) U)
  have hb := mrt_restricted_square_le_interval (angularMellinPolynomial_continuous K f)
    hU (Set.inter_subset_right : Set.Ioc (-T) T ∩ Set.Ioc (-U) U ⊆ Set.Ioc (-U) U)
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  rw [←he]
  exact add_le_add hb le_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeContourSeries.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Set Filter
open scoped Topology

noncomputable def squarefreeContourSeries (z : ℝ) (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  squarefreeAnalyticFactor z s * Complex.exp ((z:ℂ)*(f s-Complex.log (s-1)))

theorem squarefreeContourSeries_analyticAt {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {f : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f s) (hs : 1/2 < s.re)
    (hslit : s-1 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (squarefreeContourSeries z f) s := by
  have hl := (analyticAt_id.sub analyticAt_const).clog hslit
  exact (squarefreeAnalyticFactor_analyticOnNhd hz hz1 s hs).mul
    ((analyticAt_const.mul (hf.sub hl)).cexp')

theorem squarefreeContourSeries_norm {z : ℝ} {f : ℂ → ℂ} {s : ℂ}
    (hs : s ≠ 1) (hf : Complex.exp (f s) = zetaPoleFactor s) :
    ‖squarefreeContourSeries z f s‖ = ‖squarefreeAnalyticFactor z s‖*‖riemannZeta s‖^z := by
  have he : Complex.exp (f s-Complex.log (s-1)) = riemannZeta s := by
    rw [Complex.exp_sub,hf,Complex.exp_log (sub_ne_zero.mpr hs),zetaPoleFactor_eq hs]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs)
  rw [squarefreeContourSeries,norm_mul,norm_exp_real_mul_of_exp_eq z he]

theorem squarefreeContourSeries_local {z : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousAt f 1) (h0 : f 1 = 0)
    (he : (fun s => Complex.exp (f s)) =ᶠ[𝓝 1] zetaPoleFactor) :
    (fun s => squarefreeContourSeries z f s / s) =ᶠ[𝓝 1]
      (fun s => squarefreeSingularFactor z s * Complex.exp (-(z:ℂ)*Complex.log (s-1))) := by
  filter_upwards [normalized_log_eq_principal_near hf h0 he] with s hs
  simp only [squarefreeContourSeries,hs,squarefreeSingularFactor,mul_sub,Complex.exp_sub,
    Complex.exp_neg,neg_mul]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LaplaceCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set Filter Asymptotics
open scoped Topology

 theorem fractional_laplace_tail_isBigO {z η : ℝ} (hz1 : z < 1) (hη : 0 ≤ η) (j : ℕ) :
    (fun L : ℝ => ∫ t : ℝ in Ioi η, t^((j:ℝ)-z)*Real.exp (-(L*t)))
      =O[atTop] (fun L => Real.exp (-(η/2)*L)) := by
  refine isBigO_iff.mpr ⟨Real.Gamma ((j:ℝ)+1-z),?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with L hL
  have hL0 : 0 < L := by linarith
  have hn : 0 ≤ ∫ t : ℝ in Ioi η, t^((j:ℝ)-z)*Real.exp (-(L*t)) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (Real.rpow_nonneg (hη.trans ht.le) _) (Real.exp_pos _).le
  have hg : 0 ≤ Real.Gamma ((j:ℝ)+1-z) :=
    (Real.Gamma_pos_of_pos (by have := Nat.cast_nonneg (α := ℝ) j; linarith)).le
  rw [Real.norm_eq_abs,abs_of_nonneg hn,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(L*η/2))*(L/2)^(z-j-1)*Real.Gamma ((j:ℝ)+1-z) :=
      fractional_laplace_tail_bound hz1 hL0 hη j
    _ ≤ Real.exp (-(L*η/2))*1*Real.Gamma ((j:ℝ)+1-z) := by
      apply mul_le_mul_of_nonneg_right _ hg
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    _ = _ := by rw [show -(L*η/2) = -(η/2)*L by ring]; ring

 theorem fractional_laplace_tail_isLittleO {z η : ℝ} (hz1 : z < 1) (hη : 0 < η) (j : ℕ) (b : ℝ) :
    (fun L : ℝ => ∫ t : ℝ in Ioi η, t^((j:ℝ)-z)*Real.exp (-(L*t)))
      =o[atTop] (fun L => L^b) :=
  (fractional_laplace_tail_isBigO hz1 hη.le j).trans_isLittleO
    (isLittleO_exp_neg_mul_rpow_atTop (by linarith : 0 < η/2) b)

 theorem fractional_laplace_cutoff_error {z η : ℝ} (hz1 : z < 1) (hη : 0 < η) (j : ℕ) (b : ℝ) :
    (fun L : ℝ => (∫ t : ℝ in Ioc 0 η, t^((j:ℝ)-z)*Real.exp (-(L*t))) -
      L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) =o[atTop] (fun L => L^b) := by
  apply ((fractional_laplace_tail_isLittleO hz1 hη j b).neg_left).congr' _ (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  have he := intervalIntegral.integral_Ioi_sub_Ioi (fractional_laplace_integrable hz1 hL j) hη.le
  rw [intervalIntegral.integral_of_le hη.le,fractional_laplace_gamma hz1 hL j] at he
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LaplaceMovingCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set Filter Asymptotics
open scoped Topology

theorem stretched_exp_isLittleO_rpow {a α : ℝ} (ha : 0 < a) (hα : 0 < α) (b : ℝ) :
    (fun L : ℝ => Real.exp (-a*L^α)) =o[atTop] (fun L => L^b) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop ha (b/α)).comp_tendsto
    (tendsto_rpow_atTop hα)
  apply h.congr' (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  dsimp only [Function.comp_apply]
  rw [←Real.rpow_mul hL.le]
  congr 1
  field_simp

theorem fractional_laplace_moving_tail_isBigO {z : ℝ} (hz1 : z < 1)
    {η : ℝ → ℝ} (hη : ∀ᶠ L in atTop, 0 ≤ η L) (j : ℕ) :
    (fun L : ℝ => ∫ t : ℝ in Ioi (η L), t^((j:ℝ)-z)*Real.exp (-(L*t)))
      =O[atTop] (fun L => Real.exp (-(L*η L/2))) := by
  refine isBigO_iff.mpr ⟨Real.Gamma ((j:ℝ)+1-z),?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),hη] with L hL hηL
  have hL0 : 0 < L := by linarith
  have hn : 0 ≤ ∫ t : ℝ in Ioi (η L), t^((j:ℝ)-z)*Real.exp (-(L*t)) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (Real.rpow_nonneg (hηL.trans ht.le) _) (Real.exp_pos _).le
  have hg : 0 ≤ Real.Gamma ((j:ℝ)+1-z) :=
    (Real.Gamma_pos_of_pos (by have := Nat.cast_nonneg (α := ℝ) j; linarith)).le
  rw [Real.norm_eq_abs,abs_of_nonneg hn,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(L*η L/2))*(L/2)^(z-j-1)*Real.Gamma ((j:ℝ)+1-z) :=
      fractional_laplace_tail_bound hz1 hL0 hηL j
    _ ≤ Real.exp (-(L*η L/2))*1*Real.Gamma ((j:ℝ)+1-z) := by
      apply mul_le_mul_of_nonneg_right _ hg
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    _ = _ := by ring

theorem fractional_laplace_moving_tail_isLittleO {z a α : ℝ} (hz1 : z < 1)
    (ha : 0 < a) (hα : 0 < α) {η : ℝ → ℝ}
    (hη : ∀ᶠ L in atTop, 0 ≤ η L)
    (hgrowth : ∀ᶠ L in atTop, a*L^α ≤ L*η L/2) (j : ℕ) (b : ℝ) :
    (fun L : ℝ => ∫ t : ℝ in Ioi (η L), t^((j:ℝ)-z)*Real.exp (-(L*t)))
      =o[atTop] (fun L => L^b) := by
  apply (fractional_laplace_moving_tail_isBigO hz1 hη j).trans_isLittleO
  apply IsBigO.trans_isLittleO (g := fun L : ℝ => Real.exp (-a*L^α)) _
    (stretched_exp_isLittleO_rpow ha hα b)
  apply isBigO_iff.mpr ⟨1,?_⟩
  filter_upwards [hgrowth] with L hL
  simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul]
  exact Real.exp_le_exp.mpr (by linarith)

end JointDickman

end OAI

end
