import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceTail
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SeparatedHarmonicKernel
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceMovingCutoff
import Mathlib.Analysis.Complex.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeTaylor
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinIntegerKernel.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Problem337 TwoPointCorrelations

lemma mellin_integer_kernel_phase (L R : ℕ) (t : ℝ) :
    mellinSampleKernel (Icc L R) (fun _ => 1) t =
      ∑ n ∈ Icc L R, ExponentialSum.phase ((-t/(2*Real.pi))*Real.log (n:ℝ)) := by
  unfold mellinSampleKernel ExponentialSum.phase
  apply sum_congr rfl
  intro n _
  simp only [Complex.ofReal_one, one_mul]
  congr 2
  push_cast
  field_simp


theorem mellin_integer_kernel_bound {U : ℝ} (hU : 1 ≤ U) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U) (t : ℝ) :
    ‖mellinSampleKernel (Icc L R) (fun _ => 1) t‖ ≤
      16000*(U/(1+|t|)+Real.sqrt |t|) := by
  have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hp8 : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have hp0 : 0 < 2*Real.pi := by positivity
  have habs : |-t/(2*Real.pi)| = |t|/(2*Real.pi) := by
    rw [abs_div, abs_neg, abs_of_pos hp0]
  have hd : U/(1+|t|/(2*Real.pi)) ≤ (2*Real.pi)*(U/(1+|t|)) := by
    rw [show (2*Real.pi)*(U/(1+|t|)) = ((2*Real.pi)*U)/(1+|t|) by ring]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have he : (2*Real.pi)*U*(1+|t|/(2*Real.pi)) = U*(2*Real.pi+|t|) := by field_simp
    rw [he]
    nlinarith
  have hs : Real.sqrt (|t|/(2*Real.pi)) ≤ Real.sqrt |t| := by
    apply Real.sqrt_le_sqrt
    exact div_le_self (abs_nonneg t) hp
  rw [mellin_integer_kernel_phase]
  have hh := log_phase_sharp_bound hU (-t/(2*Real.pi)) L R hL hR
  rw [habs] at hh
  apply hh.trans
  have hd0 : 0 ≤ U/(1+|t|) := by positivity
  have hsq0 := Real.sqrt_nonneg |t|
  nlinarith


theorem mellin_integer_kernel_rows {U : ℝ} (hU : 1 ≤ U) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U)
    (S : Finset ℝ) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|)
    {T : ℝ} (hT : 0 ≤ T)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ T) (t : ℝ) (ht : t ∈ S) :
    (∑ u ∈ S, ‖mellinSampleKernel (Icc L R) (fun _ => 1) (t-u)‖) ≤
      16000*(2*U*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T) := by
  calc
    _ ≤ ∑ u ∈ S, 16000*(U/(1+|t-u|)+Real.sqrt T) := by
      apply sum_le_sum
      intro u hu
      apply (mellin_integer_kernel_bound hU L R hL hR (t-u)).trans
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Real.sqrt_le_sqrt (hdiam t ht u hu))) (by norm_num)
    _ = 16000*(U*(∑ u ∈ S, 1/(1+|t-u|))+(S.card:ℝ)*Real.sqrt T) := by
      simp only [div_eq_mul_inv, mul_add, mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      ring_nf
    _ ≤ _ := by
      have hh := separated_harmonic_kernel_sum S hsep t T hT (hdiam t ht)
      nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SparseIntegerMellin.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset TwoPointCorrelations


theorem sparse_integer_mellin_sampling {U : ℝ} (hU : 1 ≤ U) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U)
    (S : Finset ℝ) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|)
    {T : ℝ} (hT : 0 ≤ T) (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ T)
    (a : ℕ → ℂ) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial (Icc L R) a
      (fun n => -Real.log (n:ℝ)) t‖^2) ≤
      16000*(2*U*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T)*
        ∑ n ∈ Icc L R, ‖a n‖^2 := by
  have hlog : 0 ≤ Real.log (T+1) := Real.log_nonneg (by linarith)
  apply mellin_samples_of_dual _ S a (by positivity)
  intro b
  simpa only [one_mul] using mellin_weighted_dual_rows (Icc L R) S (fun _ => 1)
    (mellin_integer_kernel_rows hU L R hL hR S hsep hT hdiam) b

lemma reciprocal_cofactor_mass {U : ℝ} (hU : 1 ≤ U) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U)
    (a : ℕ → ℂ) (ha : ∀ n ∈ Icc L R, ‖a n‖ ≤ 1/(n:ℝ)) :
    (∑ n ∈ Icc L R, ‖a n‖^2) ≤ 3/U := by
  have hU0 : 0 < U := by linarith
  have hm : (∑ n ∈ Icc L R, ‖a n‖^2) ≤ ((Icc L R).card:ℝ)/U^2 := by
    calc
      _ ≤ ∑ _n ∈ Icc L R, (1/U)^2 := by
        apply sum_le_sum
        intro n hn
        have hnU : U ≤ (n:ℝ) := hL.trans (by exact_mod_cast (mem_Icc.mp hn).1)
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (ha n hn).trans (one_div_le_one_div_of_le hU0 hnU)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  have hc : ((Icc L R).card:ℝ) ≤ 3*U := by
    have hh : ((Icc L R).card:ℝ) ≤ (R:ℝ)+1 := by
      exact_mod_cast (show (Icc L R).card ≤ R+1 by rw [Nat.card_Icc]; omega)
    linarith
  calc
    _ ≤ ((Icc L R).card:ℝ)/U^2 := hm
    _ ≤ 3*U/U^2 := div_le_div_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by field_simp


theorem sparse_reciprocal_cofactor_sampling {U : ℝ} (hU : 1 ≤ U) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U)
    (S : Finset ℝ) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|)
    {T : ℝ} (hT : 0 ≤ T) (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ T)
    (a : ℕ → ℂ) (ha : ∀ n ∈ Icc L R, ‖a n‖ ≤ 1/(n:ℝ)) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial (Icc L R) a
      (fun n => -Real.log (n:ℝ)) t‖^2) ≤
      48000*(2*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T/U) := by
  have hlog : 0 ≤ Real.log (T+1) := Real.log_nonneg (by linarith)
  have hh := sparse_integer_mellin_sampling hU L R hL hR S hsep hT hdiam a
  apply hh.trans
  calc
    _ ≤ 16000*(2*U*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T)*(3/U) :=
      mul_le_mul_of_nonneg_left (reciprocal_cofactor_mass hU L R hL hR a ha) (by positivity)
    _ = _ := by field_simp; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LaplaceMonomial.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set

 theorem laplace_monomial_eq {z L t : ℝ} (ht : 0 < t) (j : ℕ) (a : ℂ) :
    (t^(-z)*Real.exp (-(L*t))) • (a*(t:ℂ)^j) =
      (t^((j:ℝ)-z)*Real.exp (-(L*t))) • a := by
  have he : t^((j:ℝ)-z)*Real.exp (-(L*t)) = (t^(-z)*Real.exp (-(L*t)))*t^j := by
    rw [show (j:ℝ)-z = -z+j by ring,Real.rpow_add ht,Real.rpow_natCast]
    ring
  rw [he]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

 theorem laplace_monomial_integrable {z L : ℝ} (hz1 : z < 1) (hL : 0 < L)
    (j : ℕ) (a : ℂ) {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Ioi 0) :
    IntegrableOn (fun t : ℝ => (t^(-z)*Real.exp (-(L*t))) • (a*(t:ℂ)^j)) S := by
  have h := (fractional_laplace_integrable hz1 hL j).smul_const a
  apply (IntegrableOn.mono_set h hS).congr_fun _ hSm
  intro t ht
  exact (laplace_monomial_eq (hS ht) j a).symm

 theorem laplace_monomial_integral {z L : ℝ} (j : ℕ) (a : ℂ) {S : Set ℝ}
    (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) :
    (∫ t : ℝ in S, (t^(-z)*Real.exp (-(L*t))) • (a*(t:ℂ)^j)) =
      (∫ t : ℝ in S, t^((j:ℝ)-z)*Real.exp (-(L*t))) • a := by
  calc
    _ = ∫ t : ℝ in S, (t^((j:ℝ)-z)*Real.exp (-(L*t))) • a := by
      apply setIntegral_congr_fun hS
      intro t ht
      exact laplace_monomial_eq (hS0 ht) j a
    _ = _ := integral_smul_const _ _

 theorem laplace_monomial_integral_Ioi {z L : ℝ} (hz1 : z < 1) (hL : 0 < L) (j : ℕ) (a : ℂ) :
    (∫ t : ℝ in Ioi 0, (t^(-z)*Real.exp (-(L*t))) • (a*(t:ℂ)^j)) =
      (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) • a := by
  rw [laplace_monomial_integral j a measurableSet_Ioi (fun _ h => h),fractional_laplace_gamma hz1 hL j]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LaplacePolynomial.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set Filter Asymptotics Finset
open scoped Topology

theorem laplace_polynomial_integrable {z L η : ℝ} (hz1 : z < 1) (hL : 0 < L)
    (a : ℕ → ℂ) (H : ℕ) :
    IntegrableOn (fun t : ℝ => (t^(-z)*Real.exp (-(L*t))) •
      (∑ j ∈ range (H+1), a j*(t:ℂ)^j)) (Ioc 0 η) := by
  have h := integrable_finsetSum (range (H+1)) (fun j _ =>
    laplace_monomial_integrable hz1 hL j (a j) (S := Ioc 0 η) measurableSet_Ioc Ioc_subset_Ioi_self)
  simpa only [IntegrableOn,smul_sum] using h

theorem laplace_polynomial_integral {z L η : ℝ} (hz1 : z < 1) (hL : 0 < L)
    (a : ℕ → ℂ) (H : ℕ) :
    (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
      (∑ j ∈ range (H+1), a j*(t:ℂ)^j)) =
      ∑ j ∈ range (H+1), (∫ t : ℝ in Ioc 0 η,
        t^((j:ℝ)-z)*Real.exp (-(L*t))) • a j := by
  simp_rw [smul_sum]
  rw [integral_finsetSum (range (H+1)) (fun j _ =>
    laplace_monomial_integrable hz1 hL j (a j) measurableSet_Ioc Ioc_subset_Ioi_self)]
  exact sum_congr rfl (fun j _ => laplace_monomial_integral j (a j)
    measurableSet_Ioc Ioc_subset_Ioi_self)

theorem laplace_polynomial_cutoff_error {z η : ℝ} (hz1 : z < 1) (hη : 0 < η)
    (a : ℕ → ℂ) (H : ℕ) (b : ℝ) :
    (fun L : ℝ => (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
      (∑ j ∈ range (H+1), a j*(t:ℂ)^j)) -
      ∑ j ∈ range (H+1), (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) • a j)
      =o[atTop] (fun L => L^b) := by
  have h (j : ℕ) : (fun L : ℝ => ((∫ t : ℝ in Ioc 0 η,
      t^((j:ℝ)-z)*Real.exp (-(L*t))) -
        L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) • a j) =o[atTop] (fun L => L^b) := by
    have hc := (Complex.isLittleO_ofReal_left.mpr
      (fractional_laplace_cutoff_error hz1 hη j b)).const_mul_left (a j)
    simpa only [Complex.real_smul,mul_comm] using hc
  apply (IsLittleO.sum (s := range (H+1)) (fun j _ => h j)).congr' _
    (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [laplace_polynomial_integral hz1 hL a H]
  simp only [Finset.sum_apply,sub_smul,sum_sub_distrib]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LaplaceTaylor.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set Filter Asymptotics Finset
open scoped Topology

theorem laplace_taylor_isBigO {z η C : ℝ} (hz1 : z < 1) (hη : 0 < η) (hC : 0 ≤ C)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 η)))
    (a : ℕ → ℂ) (H : ℕ)
    (hb : ∀ t ∈ Ioc 0 η, ‖f t - ∑ j ∈ range (H+1), a j*(t:ℂ)^j‖ ≤ C*t^(H+1)) :
    (fun L : ℝ => (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) • f t) -
      ∑ j ∈ range (H+1), (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) • a j)
      =O[atTop] (fun L => L^(z-H-2)) := by
  let p : ℝ → ℂ := fun t => ∑ j ∈ range (H+1), a j*(t:ℂ)^j
  have hpmeas : AEStronglyMeasurable p (volume.restrict (Ioc 0 η)) := by
    have hpcont : Continuous p := by unfold p; fun_prop
    exact hpcont.aestronglyMeasurable
  have hR : (fun L : ℝ => ∫ t : ℝ in Ioc 0 η,
      (t^(-z)*Real.exp (-(L*t))) • (f t-p t)) =O[atTop] (fun L => L^(z-H-2)) := by
    refine isBigO_iff.mpr ⟨C*Real.Gamma ((H:ℝ)+2-z),?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    have hh := laplace_remainder_bound hz1 hL hC (H+1) (fun t => f t-p t) hb
    rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hL _)]
    convert hh using 1; push_cast; ring_nf
  have hP := (laplace_polynomial_cutoff_error hz1 hη a H (z-H-2)).isBigO
  apply (hR.add hP).congr' _ (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  have hr := laplace_weighted_integrable hz1 hL (H+1) (fun t => f t-p t)
    (hf.sub hpmeas) hb
  have hp := laplace_polynomial_integrable (η := η) hz1 hL a H
  have he : (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) • f t) =
      (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) • (f t-p t)) +
      (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) • p t) := by
    rw [← integral_add hr hp]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by dsimp only; rw [smul_sub]; dsimp only [p]; abel)
  rw [he]
  dsimp only [p]
  abel

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeLaplaceExpansion.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set Filter Asymptotics Finset
open scoped Topology

theorem squarefreeSingularFactor_laplace_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ a : ℕ → ℂ, a 0 = (squarefreeLeadingConstant z*Real.Gamma z : ℝ) ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧
        (fun L : ℝ => (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
          squarefreeSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) •
            (a j*(-1:ℂ)^j)) =O[atTop] (fun L => L^(z-H-2)) := by
  obtain ⟨a,ha,htaylor⟩ := squarefreeSingularFactor_taylor hz hz1.le
  refine ⟨a,ha,fun H => ?_⟩
  obtain ⟨C,hC,hbound⟩ := (htaylor H).exists_pos
  obtain ⟨ε,hε,hεbound⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  obtain ⟨δ,hδ,hδbound⟩ := Metric.eventually_nhds_iff.mp
    (squarefreeSingularFactor_analyticAt_one hz.le hz1.le).eventually_continuousAt
  let η := min ε δ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hdist (t : ℝ) (ht : t ∈ Ioc 0 η) : t < min ε δ := by
    have hm : 0 < min ε δ := lt_min hε hδ
    dsimp [η] at ht
    linarith [ht.2]
  have hf : ContinuousOn (fun t : ℝ => squarefreeSingularFactor z (1-(t:ℂ))) (Ioc 0 η) := by
    intro t ht
    have hd : dist (1-(t:ℂ)) 1 < δ := by
      rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
      exact (hdist t ht).trans_le (min_le_right _ _)
    have hK : ContinuousAt (squarefreeSingularFactor z) (1-(t:ℂ)) := hδbound hd
    have hi : ContinuousAt (fun u : ℝ => (1:ℂ)-(u:ℂ)) t :=
      continuousAt_const.sub Complex.continuous_ofReal.continuousAt
    exact (ContinuousAt.comp (f := fun u : ℝ => (1:ℂ)-(u:ℂ)) hK hi).continuousWithinAt
  refine ⟨η,hη,laplace_taylor_isBigO hz1 hη hC.le _
    (hf.aestronglyMeasurable measurableSet_Ioc) (fun j => a j*(-1:ℂ)^j) H ?_⟩
  intro t ht
  have hd : dist (-(t:ℂ)) 0 < ε := by
    rw [dist_zero_right,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
    exact (hdist t ht).trans_le (min_le_left _ _)
  have hh := hεbound hd
  have hp : (∑ j ∈ range (H+1), a j*(-(t:ℂ))^j) =
      ∑ j ∈ range (H+1), (a j*(-1:ℂ)^j)*(t:ℂ)^j := by
    apply sum_congr rfl
    intro j _
    rw [neg_eq_neg_one_mul,mul_pow,mul_assoc]
  simpa only [hp,sub_eq_add_neg,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1,
    abs_of_nonneg (pow_nonneg ht.1.le _)] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszSingularFactor.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Finset Asymptotics
open scoped Topology

noncomputable def squarefreeRieszSingularFactor (z : ℝ) (s : ℂ) : ℂ :=
  squarefreeSingularFactor z s / (s+1)

theorem squarefreeRieszSingularFactor_analyticAt_one {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    AnalyticAt ℂ (squarefreeRieszSingularFactor z) 1 := by
  exact (squarefreeSingularFactor_analyticAt_one hz hz1).div
    (analyticAt_id.add analyticAt_const) (by norm_num)

theorem squarefreeRieszSingularFactor_one {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    squarefreeRieszSingularFactor z 1 =
      (squarefreeLeadingConstant z * Real.Gamma z / 2 : ℝ) := by
  rw [squarefreeRieszSingularFactor,squarefreeSingularFactor_one hz hz1]
  push_cast
  norm_num

theorem squarefreeRieszSingularFactor_taylor {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    ∃ a : ℕ → ℂ, a 0 = (squarefreeLeadingConstant z * Real.Gamma z / 2 : ℝ) ∧
      ∀ H : ℕ, (fun w : ℂ => squarefreeRieszSingularFactor z (1+w) -
        ∑ j ∈ range (H+1), a j*w^j) =O[𝓝 0] (fun w : ℂ => ‖w‖^(H+1)) := by
  obtain ⟨p,hp⟩ := squarefreeRieszSingularFactor_analyticAt_one hz.le hz1
  refine ⟨p.coeff,?_,?_⟩
  · exact (hp.coeff_zero (fun _ => 1)).trans (squarefreeRieszSingularFactor_one hz hz1)
  · intro H
    simpa only [FormalMultilinearSeries.partialSum,FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_eq_mul,mul_comm] using hp.isBigO_sub_partialSum_pow (H+1)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszLaplaceExpansion.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set Filter Asymptotics Finset
open scoped Topology

theorem squarefreeRieszSingularFactor_laplace_expansion_below {z : ℝ}
    (hz : 0 < z) (hz1 : z < 1) (r : ℝ) (hr : 0 < r) :
    ∃ a : ℕ → ℂ, a 0 = (squarefreeLeadingConstant z*Real.Gamma z / 2 : ℝ) ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧ η ≤ r ∧
        (fun L : ℝ => (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
          squarefreeRieszSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) •
            (a j*(-1:ℂ)^j)) =O[atTop] (fun L => L^(z-H-2)) := by
  obtain ⟨a,ha,htaylor⟩ := squarefreeRieszSingularFactor_taylor hz hz1.le
  refine ⟨a,ha,fun H => ?_⟩
  obtain ⟨C,hC,hbound⟩ := (htaylor H).exists_pos
  obtain ⟨ε,hε,hεbound⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  obtain ⟨δ,hδ,hδbound⟩ := Metric.eventually_nhds_iff.mp
    (squarefreeRieszSingularFactor_analyticAt_one hz.le hz1.le).eventually_continuousAt
  let η := min (min ε δ) r / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hdist (t : ℝ) (ht : t ∈ Ioc 0 η) : t < min ε δ := by
    have hm : 0 < min ε δ := lt_min hε hδ
    dsimp [η] at ht
    linarith [ht.2, min_le_left (min ε δ) r]
  have hηr : η ≤ r := by
    dsimp [η]
    linarith [min_le_right (min ε δ) r]
  have hf : ContinuousOn (fun t : ℝ => squarefreeRieszSingularFactor z (1-(t:ℂ))) (Ioc 0 η) := by
    intro t ht
    have hd : dist (1-(t:ℂ)) 1 < δ := by
      rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
      exact (hdist t ht).trans_le (min_le_right _ _)
    have hK : ContinuousAt (squarefreeRieszSingularFactor z) (1-(t:ℂ)) := hδbound hd
    have hi : ContinuousAt (fun u : ℝ => (1:ℂ)-(u:ℂ)) t :=
      continuousAt_const.sub Complex.continuous_ofReal.continuousAt
    exact (ContinuousAt.comp (f := fun u : ℝ => (1:ℂ)-(u:ℂ)) hK hi).continuousWithinAt
  refine ⟨η,hη,hηr,laplace_taylor_isBigO hz1 hη hC.le _
    (hf.aestronglyMeasurable measurableSet_Ioc) (fun j => a j*(-1:ℂ)^j) H ?_⟩
  intro t ht
  have hd : dist (-(t:ℂ)) 0 < ε := by
    rw [dist_zero_right,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
    exact (hdist t ht).trans_le (min_le_left _ _)
  have hh := hεbound hd
  have hp : (∑ j ∈ range (H+1), a j*(-(t:ℂ))^j) =
      ∑ j ∈ range (H+1), (a j*(-1:ℂ)^j)*(t:ℂ)^j := by
    apply sum_congr rfl
    intro j _
    rw [neg_eq_neg_one_mul,mul_pow,mul_assoc]
  simpa only [hp,sub_eq_add_neg,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1,
    abs_of_nonneg (pow_nonneg ht.1.le _)] using hh

theorem squarefreeRieszSingularFactor_laplace_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ a : ℕ → ℂ, a 0 = (squarefreeLeadingConstant z*Real.Gamma z / 2 : ℝ) ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧
        (fun L : ℝ => (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
          squarefreeRieszSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) •
            (a j*(-1:ℂ)^j)) =O[atTop] (fun L => L^(z-H-2)) := by
  obtain ⟨a,ha,h⟩ := squarefreeRieszSingularFactor_laplace_expansion_below hz hz1 1 zero_lt_one
  refine ⟨a,ha,fun H => ?_⟩
  obtain ⟨η,hη,_,he⟩ := h H
  exact ⟨η,hη,he⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LaplaceMovingLocal.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set Filter Asymptotics
open scoped Topology

theorem laplace_cutoff_difference_bound {z L C r δ : ℝ}
    (hz1 : z < 1) (hL : 0 < L) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδr : δ ≤ r)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 r)))
    (hbound : ∀ t ∈ Ioc 0 r, ‖f t‖ ≤ C) :
    ‖(∫ t : ℝ in Ioc 0 r, (t^(-z)*Real.exp (-(L*t))) • f t) -
      (∫ t : ℝ in Ioc 0 δ, (t^(-z)*Real.exp (-(L*t))) • f t)‖ ≤
      C*(∫ t : ℝ in Ioi δ, t^(-z)*Real.exp (-(L*t))) := by
  let W : ℝ → ℂ := fun t => (t^(-z)*Real.exp (-(L*t))) • f t
  have h0r := laplace_weighted_integrable hz1 hL 0 f hf
    (by simpa only [pow_zero,mul_one] using hbound)
  have h0δ : IntegrableOn W (Ioc 0 δ) :=
    h0r.mono_set (Ioc_subset_Ioc_right hδr)
  have hδr' : IntegrableOn W (Ioc δ r) :=
    h0r.mono_set (Ioc_subset_Ioc_left hδ)
  have heq : (∫ t : ℝ in Ioc 0 r, W t) - (∫ t : ℝ in Ioc 0 δ, W t) =
      ∫ t : ℝ in Ioc δ r, W t := by
    have hs := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ).mpr h0δ)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδr).mpr hδr')
    simp only [intervalIntegral.integral_of_le hδ,intervalIntegral.integral_of_le hδr,
      intervalIntegral.integral_of_le (hδ.trans hδr)] at hs
    exact sub_eq_of_eq_add' hs.symm
  change ‖(∫ t : ℝ in Ioc 0 r, W t) - (∫ t : ℝ in Ioc 0 δ, W t)‖ ≤ _
  rw [heq]
  have hmajor : IntegrableOn (fun t : ℝ => C*(t^(-z)*Real.exp (-(L*t)))) (Ioi δ) := by
    have hmajor0 : IntegrableOn (fun t : ℝ => C*(t^(-z)*Real.exp (-(L*t)))) (Ioi 0) := by
      simpa only [IntegrableOn,Nat.cast_zero,zero_sub] using
        (fractional_laplace_integrable hz1 hL 0).const_mul C
    exact hmajor0.mono_set (Ioi_subset_Ioi hδ)
  calc
    _ ≤ ∫ t : ℝ in Ioc δ r, C*(t^(-z)*Real.exp (-(L*t))) := by
      apply norm_integral_le_of_norm_le (hmajor.mono_set Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := hδ.trans_lt ht.1
      have hweight : 0 ≤ t^(-z)*Real.exp (-(L*t)) :=
        mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le
      dsimp only [W]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hweight]
      calc
        _ ≤ (t^(-z)*Real.exp (-(L*t)))*C :=
          mul_le_mul_of_nonneg_left (hbound t ⟨hδ.trans_lt ht.1,ht.2⟩) hweight
        _ = _ := mul_comm _ _
    _ ≤ ∫ t : ℝ in Ioi δ, C*(t^(-z)*Real.exp (-(L*t))) := by
      apply setIntegral_mono_set hmajor
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := hδ.trans_lt ht
        exact mul_nonneg hC (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)
      · exact Eventually.of_forall (fun t ht => ht.1)
    _ = _ := integral_const_mul C _

theorem laplace_moving_local_isLittleO {z C r a α : ℝ} (hz1 : z < 1)
    (hC : 0 ≤ C) (ha : 0 < a) (hα : 0 < α)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 r)))
    (hbound : ∀ t ∈ Ioc 0 r, ‖f t‖ ≤ C) {η : ℝ → ℝ}
    (hη : ∀ᶠ L in atTop, 0 ≤ η L ∧ η L ≤ r)
    (hgrowth : ∀ᶠ L in atTop, a*L^α ≤ L*η L/2) (b : ℝ) :
    (fun L : ℝ => (∫ t : ℝ in Ioc 0 r, (t^(-z)*Real.exp (-(L*t))) • f t) -
      (∫ t : ℝ in Ioc 0 (η L), (t^(-z)*Real.exp (-(L*t))) • f t))
      =o[atTop] (fun L => L^b) := by
  apply IsBigO.trans_isLittleO (g := fun L : ℝ =>
    ∫ t : ℝ in Ioi (η L), t^(-z)*Real.exp (-(L*t))) _
    (by simpa only [Nat.cast_zero,zero_sub] using
      fractional_laplace_moving_tail_isLittleO hz1 ha hα (hη.mono fun _ h => h.1) hgrowth 0 b)
  apply isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hη] with L hL hηL
  exact (laplace_cutoff_difference_bound hz1 hL hC hηL.1 hηL.2 f hf hbound).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hC)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszLocalBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Set Filter
open scoped Topology

theorem squarefreeRieszSingularFactor_local_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ContinuousOn (fun t : ℝ => squarefreeRieszSingularFactor z (1-(t:ℂ))) (Icc 0 r) ∧
      ∀ t ∈ Icc 0 r, ‖squarefreeRieszSingularFactor z (1-(t:ℂ))‖ ≤ C := by
  obtain ⟨δ,hδ,hcont⟩ := Metric.eventually_nhds_iff.mp
    (squarefreeRieszSingularFactor_analyticAt_one hz hz1).eventually_continuousAt
  let r := δ/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hf : ContinuousOn (fun t : ℝ => squarefreeRieszSingularFactor z (1-(t:ℂ))) (Icc 0 r) := by
    intro t ht
    have hd : dist (1-(t:ℂ)) 1 < δ := by
      rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
      dsimp [r] at ht
      linarith [ht.2]
    exact (ContinuousAt.comp (f := fun t : ℝ => (1:ℂ)-(t:ℂ)) (hcont hd)
      (continuousAt_const.sub Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨r,max C 0,hr,le_max_right _ _,hf,fun t ht => (hC t ht).trans (le_max_left _ _)⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LogRieszDerivatives.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

noncomputable def logRieszMonomial (β x : ℝ) : ℝ := x^2*(Real.log x)^β

noncomputable def logRieszDerivative (β x : ℝ) : ℝ :=
  x*(2*(Real.log x)^β+β*(Real.log x)^(β-1))

noncomputable def logRieszSecondDerivative (β x : ℝ) : ℝ :=
  2*(Real.log x)^β+3*β*(Real.log x)^(β-1)+β*(β-1)*(Real.log x)^(β-2)

theorem hasDerivAt_log_rpow (β : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y : ℝ => (Real.log y)^β) ((1/x)*β*(Real.log x)^(β-1)) x := by
  simpa only [one_div] using
    (Real.hasDerivAt_log (by linarith : x ≠ 0)).rpow_const (p := β)
      (Or.inl (Real.log_pos hx).ne')

theorem hasDerivAt_logRieszMonomial (β : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (logRieszMonomial β) (logRieszDerivative β x) x := by
  have h := ((hasDerivAt_id x).pow 2).mul (hasDerivAt_log_rpow β hx)
  convert h using 1
  · rfl
  · dsimp [logRieszDerivative]
    field_simp

theorem hasDerivAt_logRieszDerivative (β : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (logRieszDerivative β) (logRieszSecondDerivative β x) x := by
  have h := (hasDerivAt_id x).mul
    (((hasDerivAt_log_rpow β hx).const_mul 2).add
      ((hasDerivAt_log_rpow (β-1) hx).const_mul β))
  convert h using 1
  · rfl
  · dsimp [logRieszSecondDerivative]
    rw [show β-1-1 = β-2 by ring]
    field_simp
    ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/LogRieszBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

theorem log_rpow_near_scale_below {β γ x t : ℝ} (hβ : β ≤ γ)
    (hx : 0 < x) (hlog : 2 ≤ Real.log x) (ht : t ∈ Set.Icc (x/2) (2*x)) :
    (Real.log t)^β ≤ (2:ℝ)^(|β|)*(Real.log x)^γ := by
  exact (log_rpow_near_scale β hx hlog ht).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hβ)
      (Real.rpow_nonneg (by norm_num) _))

theorem logRieszMonomial_bound (β : ℝ) {x t : ℝ} (hx : 0 < x)
    (hlog : 2 ≤ Real.log x) (ht : t ∈ Set.Icc (x/2) (2*x)) :
    |logRieszMonomial β t| ≤ (4*(2:ℝ)^(|β|))*x^2*(Real.log x)^β := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity : 0 < x/2) ht.1
  have hlogt : 0 < Real.log t := by have := (log_near_scale hx hlog ht).1; linarith
  have hpow : t^2 ≤ 4*x^2 := by nlinarith [ht.2]
  rw [logRieszMonomial,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (4*x^2)*((2:ℝ)^(|β|)*(Real.log x)^β) :=
      mul_le_mul hpow (log_rpow_near_scale β hx hlog ht)
        (Real.rpow_nonneg hlogt.le _) (by positivity)
    _ = _ := by ring

theorem logRieszSecondDerivative_bound (β : ℝ) {x t : ℝ} (hx : 0 < x)
    (hlog : 2 ≤ Real.log x) (ht : t ∈ Set.Icc (x/2) (2*x)) :
    |logRieszSecondDerivative β t| ≤
      (2*(2:ℝ)^(|β|)+3*|β| *(2:ℝ)^(|β-1|)+|β*(β-1)| *(2:ℝ)^(|β-2|))*(Real.log x)^β := by
  have hlogt : 0 < Real.log t := by have := (log_near_scale hx hlog ht).1; linarith
  have h0 := log_rpow_near_scale_below (le_refl β) hx hlog ht
  have h1 := log_rpow_near_scale_below (show β-1 ≤ β by linarith) hx hlog ht
  have h2 := log_rpow_near_scale_below (show β-2 ≤ β by linarith) hx hlog ht
  calc
    _ ≤ 2*(Real.log t)^β+3*|β| *(Real.log t)^(β-1)+|β*(β-1)| *(Real.log t)^(β-2) := by
      unfold logRieszSecondDerivative
      calc
        _ ≤ |2*(Real.log t)^β+3*β*(Real.log t)^(β-1)|+
            |β*(β-1)*(Real.log t)^(β-2)| := abs_add_le _ _
        _ ≤ |2*(Real.log t)^β|+|3*β*(Real.log t)^(β-1)|+
            |β*(β-1)*(Real.log t)^(β-2)| := by
          linarith [abs_add_le (2*(Real.log t)^β) (3*β*(Real.log t)^(β-1))]
        _ = _ := by
          simp only [abs_mul,abs_of_nonneg (Real.rpow_nonneg hlogt.le _)]
          norm_num
    _ ≤ 2*((2:ℝ)^(|β|)*(Real.log x)^β)+
        3*|β| *((2:ℝ)^(|β-1|)*(Real.log x)^β)+
        |β*(β-1)| *((2:ℝ)^(|β-2|)*(Real.log x)^β) := by gcongr
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/RieszLogPolynomial.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

noncomputable def rieszLogPolynomial (b : ℕ → ℝ) (z : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (K+1), b j*logRieszMonomial (z-1-j) x

noncomputable def rieszLogDerivative (b : ℕ → ℝ) (z : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (K+1), b j*logRieszDerivative (z-1-j) x

noncomputable def rieszLogSecondDerivative (b : ℕ → ℝ) (z : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (K+1), b j*logRieszSecondDerivative (z-1-j) x

theorem hasDerivAt_rieszLogPolynomial (b : ℕ → ℝ) (z : ℝ) (K : ℕ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (rieszLogPolynomial b z K) (rieszLogDerivative b z K x) x := by
  exact HasDerivAt.fun_sum (fun (j : ℕ) (_ : j ∈ range (K+1)) =>
    (hasDerivAt_logRieszMonomial (z-1-j) hx).const_mul (b j))

theorem hasDerivAt_rieszLogDerivative (b : ℕ → ℝ) (z : ℝ) (K : ℕ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (rieszLogDerivative b z K) (rieszLogSecondDerivative b z K x) x := by
  exact HasDerivAt.fun_sum (fun (j : ℕ) (_ : j ∈ range (K+1)) =>
    (hasDerivAt_logRieszDerivative (z-1-j) hx).const_mul (b j))

theorem rieszLogSecondDerivative_uniform_bound (b : ℕ → ℝ) (z : ℝ) (K : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x t : ℝ, 0 < x → 2 ≤ Real.log x → t ∈ Set.Icc (x/2) (2*x) →
      |rieszLogSecondDerivative b z K t| ≤ M*(Real.log x)^(z-1) := by
  let C : ℝ → ℝ := fun β =>
    2*(2:ℝ)^(|β|)+3*|β| *(2:ℝ)^(|β-1|)+|β*(β-1)| *(2:ℝ)^(|β-2|)
  refine ⟨∑ j ∈ range (K+1), |b j| *C (z-1-j),sum_nonneg (fun j _ => by dsimp [C]; positivity),?_⟩
  intro x t hx hlog ht
  unfold rieszLogSecondDerivative
  calc
    _ ≤ ∑ j ∈ range (K+1), |b j*logRieszSecondDerivative (z-1-j) t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (K+1), (|b j| *C (z-1-j))*(Real.log x)^(z-1) := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      have hc : 0 ≤ C (z-1-j) := by dsimp [C]; positivity
      calc
        _ ≤ |b j| *(C (z-1-j)*(Real.log x)^(z-1-j)) :=
          mul_le_mul_of_nonneg_left (logRieszSecondDerivative_bound (z-1-j) hx hlog ht) (abs_nonneg _)
        _ ≤ |b j| *(C (z-1-j)*(Real.log x)^(z-1)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul_of_nonneg_left _ hc
          exact Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
        _ = _ := by ring
    _ = _ := by rw [sum_mul]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/RieszUnsmoothCoefficients.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

noncomputable def rieszUnsmoothCoefficients (b : ℕ → ℝ) (z : ℝ) : ℕ → ℝ
  | 0 => 2*b 0
  | j+1 => 2*b (j+1)+(z-1-j)*b j

theorem rieszLogDerivative_eq (b : ℕ → ℝ) (z : ℝ) (K : ℕ) (x : ℝ) :
    rieszLogDerivative b z K x =
      x*((∑ j ∈ range (K+1), rieszUnsmoothCoefficients b z j*(Real.log x)^(z-1-j)) +
        (z-1-K)*b K*(Real.log x)^(z-1-K-1)) := by
  induction K with
  | zero =>
    simp only [rieszLogDerivative,zero_add,sum_range_one,rieszUnsmoothCoefficients,
      Nat.cast_zero,sub_zero,logRieszDerivative]
    ring
  | succ K ih =>
    have hstep : rieszLogDerivative b z (K+1) x = rieszLogDerivative b z K x +
        b (K+1)*logRieszDerivative (z-1-(K+1:ℕ)) x := by
      unfold rieszLogDerivative
      rw [sum_range_succ]
    have hsum : (∑ j ∈ range (K+1+1), rieszUnsmoothCoefficients b z j*(Real.log x)^(z-1-j)) =
        (∑ j ∈ range (K+1), rieszUnsmoothCoefficients b z j*(Real.log x)^(z-1-j)) +
          rieszUnsmoothCoefficients b z (K+1)*(Real.log x)^(z-1-(K+1:ℕ)) := sum_range_succ _ _
    change rieszLogDerivative b z (K+1) x = _
    rw [hstep,ih,hsum]
    simp only [rieszUnsmoothCoefficients,logRieszDerivative,Nat.cast_add,Nat.cast_one]
    rw [show z-1-((K:ℝ)+1) = z-1-K-1 by ring]
    ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/RieszLogTail.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Asymptotics
open scoped Topology

theorem rieszLogDerivative_truncation_bound (b : ℕ → ℝ) (z : ℝ) (H K : ℕ) (hHK : H ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → 1 ≤ Real.log x →
      |rieszLogDerivative b z K x -
        x*∑ j ∈ range (H+1), rieszUnsmoothCoefficients b z j*(Real.log x)^(z-1-j)| ≤
      C*x*(Real.log x)^(z-2-H) := by
  let c := rieszUnsmoothCoefficients b z
  let E := (z-1-(K:ℝ))*b K
  refine ⟨(∑ j ∈ Ico (H+1) (K+1), |c j|)+|E|,by positivity,?_⟩
  intro x hx hlog
  have hlog0 : 0 < Real.log x := by linarith
  have hsum : (∑ j ∈ range (K+1), c j*(Real.log x)^(z-1-j)) =
      (∑ j ∈ range (H+1), c j*(Real.log x)^(z-1-j)) +
      ∑ j ∈ Ico (H+1) (K+1), c j*(Real.log x)^(z-1-j) :=
    (sum_range_add_sum_Ico _ (Nat.add_le_add_right hHK 1)).symm
  rw [rieszLogDerivative_eq]
  change |x*((∑ j ∈ range (K+1), c j*(Real.log x)^(z-1-j))+
    E*(Real.log x)^(z-1-K-1)) - x*∑ j ∈ range (H+1), c j*(Real.log x)^(z-1-j)| ≤ _
  rw [hsum]
  have heq : x*((∑ j ∈ range (H+1), c j*(Real.log x)^(z-1-j))+
      (∑ j ∈ Ico (H+1) (K+1), c j*(Real.log x)^(z-1-j))+E*(Real.log x)^(z-1-K-1)) -
      x*∑ j ∈ range (H+1), c j*(Real.log x)^(z-1-j) =
      x*((∑ j ∈ Ico (H+1) (K+1), c j*(Real.log x)^(z-1-j))+E*(Real.log x)^(z-1-K-1)) := by ring
  rw [heq,abs_mul,abs_of_pos hx]
  have hterms : |∑ j ∈ Ico (H+1) (K+1), c j*(Real.log x)^(z-1-j)| ≤
      (∑ j ∈ Ico (H+1) (K+1), |c j|)*(Real.log x)^(z-2-H) := by
    calc
      _ ≤ ∑ j ∈ Ico (H+1) (K+1), |c j*(Real.log x)^(z-1-j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Ico (H+1) (K+1), |c j| *(Real.log x)^(z-2-H) := by
        apply sum_le_sum
        intro j hj
        rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hlog0.le _)]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply Real.rpow_le_rpow_of_exponent_le hlog
        have hj' : (H:ℝ)+1 ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
        linarith
      _ = _ := (sum_mul ..).symm
  have hedge : |E*(Real.log x)^(z-1-K-1)| ≤ |E| *(Real.log x)^(z-2-H) := by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hlog0.le _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have hHK' : (H:ℝ) ≤ K := by exact_mod_cast hHK
    linarith
  calc
    _ ≤ x*(|∑ j ∈ Ico (H+1) (K+1), c j*(Real.log x)^(z-1-j)|+
        |E*(Real.log x)^(z-1-K-1)|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hx.le
    _ ≤ x*((∑ j ∈ Ico (H+1) (K+1), |c j|)*(Real.log x)^(z-2-H)+
        |E| *(Real.log x)^(z-2-H)) := mul_le_mul_of_nonneg_left (add_le_add hterms hedge) hx.le
    _ = _ := by ring

theorem rieszLogDerivative_truncation (b : ℕ → ℝ) (z : ℝ) (H K : ℕ) (hHK : H ≤ K) :
    (fun x : ℝ => rieszLogDerivative b z K x -
      x*∑ j ∈ range (H+1), rieszUnsmoothCoefficients b z j*(Real.log x)^(z-1-j)) =O[atTop]
      (fun x => x*(Real.log x)^(z-2-H)) := by
  obtain ⟨C,_,hb⟩ := rieszLogDerivative_truncation_bound b z H K hHK
  apply IsBigO.of_bound C
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with x hx hlog
  have hp : 0 ≤ x*(Real.log x)^(z-2-H) := by positivity
  simpa only [Real.norm_eq_abs,abs_of_nonneg hp,mul_assoc] using hb x hx hlog

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/RieszHingeBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem hinge_difference_bounds {a x y t : ℝ} (ha : 0 ≤ a) (hxy : x ≤ y) :
    (y-x)*(if t ≤ x then a else 0) ≤ a*(max (y-t) 0-max (x-t) 0) ∧
    a*(max (y-t) 0-max (x-t) 0) ≤ (y-x)*(if t ≤ y then a else 0) := by
  by_cases htx : t ≤ x
  · have hty : t ≤ y := htx.trans hxy
    rw [ite_eq_left htx,ite_eq_left hty,max_eq_left (by linarith : 0 ≤ y-t),
      max_eq_left (by linarith : 0 ≤ x-t)]
    constructor <;> nlinarith
  · by_cases hty : t ≤ y
    · rw [ite_eq_right htx,ite_eq_left hty,max_eq_left (by linarith : 0 ≤ y-t),
        max_eq_right (by linarith : x-t ≤ 0)]
      constructor <;> nlinarith
    · rw [ite_eq_right htx,ite_eq_right hty,max_eq_right (by linarith : y-t ≤ 0),
        max_eq_right (by linarith : x-t ≤ 0)]
      simp

theorem finite_riesz_difference_bounds {ι : Type*} (s : Finset ι) (a t : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {x y : ℝ} (hxy : x ≤ y) :
    (y-x)*(∑ i ∈ s, if t i ≤ x then a i else 0) ≤
        (∑ i ∈ s, a i*max (y-t i) 0) - (∑ i ∈ s, a i*max (x-t i) 0) ∧
    (∑ i ∈ s, a i*max (y-t i) 0) - (∑ i ∈ s, a i*max (x-t i) 0) ≤
        (y-x)*(∑ i ∈ s, if t i ≤ y then a i else 0) := by
  rw [←sum_sub_distrib,mul_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro i hi
    simpa only [mul_sub] using (hinge_difference_bounds (ha i hi) hxy (t := t i)).1
  · apply sum_le_sum
    intro i hi
    simpa only [mul_sub] using (hinge_difference_bounds (ha i hi) hxy (t := t i)).2

end JointDickman

end OAI

end
