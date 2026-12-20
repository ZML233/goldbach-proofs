import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ComplexCoefficientLaw
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SampledSiteResponse
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortIntervalConsequences
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SamplingComparisonLimit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TotientProductTruncation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AmplificationVolumeProducts
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesPeriodic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticSplitWeights

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PeriodicCoefficientLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset MeasureTheory
open scoped Topology

theorem coefficientWeight_isUnit {B q n : ℕ} [NeZero q]
    (hq : q ≤ auxiliaryCutoff B) (hn : coefficientWeight B n ≠ 0) :
    IsUnit (n : ZMod q) := by
  apply (ZMod.isUnit_iff_coprime n q).mpr
  apply roughSquarefreeWeight_coprime (NeZero.ne q) hq (1 / 2)
  exact (mul_ne_zero_iff.mp hn).2

open Classical in

theorem coefficient_periodic_smooth_test
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1 / 2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ a b : ℝ, 9 ≤ a → a ≤ b → (B : ℝ) ^ (89 / 100 : ℝ) ≤ Real.log a →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) →
      ∀ ψ : ZMod q → ℂ, (∀ r : (ZMod q)ˣ, ‖ψ r‖ ≤ 1) →
      ∀ φ φ' : ℝ → ℂ, ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t) → ContinuousOn φ' (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b, ‖φ t‖ ≤ M) → (∀ t ∈ Set.Icc a b, ‖φ' t‖ ≤ N) →
      ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, ψ (n : ZMod q) *
          (φ n * (coefficientWeight B n : ℂ))) -
        (∑ r : (ZMod q)ˣ, ψ r) *
          ((∫ t in a..b, φ t * (coefficientDensity c H B (Real.log t / B) : ℂ)) /
            (q.totient : ℂ))‖ ≤
        (q : ℝ) * (K * (B : ℝ) ^ (-D) * b * (2 * M + N * (b - a))) := by
  obtain ⟨c, hc, hcpos, H, K, hK, hbound⟩ := coefficientProgression_complex_test hSD hSW hM hD
  refine ⟨c, hc, hcpos, H, K, hK, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with B hboundB hB
  intro a b ha hab hloga q _ hq ψ hψ φ φ' M N hM0 hN hφ hφ' hvalue hderiv
  have hBP : (B : ℝ) ^ (100 : ℝ) ≤ auxiliaryCutoff B := by
    calc
      (B : ℝ) ^ (100 : ℝ) = (B : ℝ) ^ (100 : ℕ) := by norm_num
      _ ≤ (B : ℝ) ^ (1000 : ℕ) :=
        pow_le_pow_right₀ (by exact_mod_cast hB) (by omega)
      _ = auxiliaryCutoff B := by simp only [auxiliaryCutoff, Nat.cast_pow]
  have hqP : q ≤ auxiliaryCutoff B := by exact_mod_cast hq.trans hBP
  have hunit : ∀ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
      φ n * (coefficientWeight B n : ℂ) ≠ 0 → IsUnit (n : ZMod q) := by
    intro n _ hn
    apply coefficientWeight_isUnit hqP
    intro hz
    simp only [hz, Complex.ofReal_zero, mul_zero, ne_eq, not_true_eq_false] at hn
  have hest := sum_unit_residue_error (Ioc ⌊a⌋₊ ⌊b⌋₊)
    (fun n => φ n * (coefficientWeight B n : ℂ)) ψ
    ((∫ t in a..b, φ t * (coefficientDensity c H B (Real.log t / B) : ℂ)) /
      (q.totient : ℂ)) hunit hψ
    (fun r => hboundB a b ha hab hloga q hq r φ φ' M N hM0 hN hφ hφ' hvalue hderiv)
  refine hest.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q) ?_)
  exact mul_nonneg (mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg B) _))
    (by linarith)) (add_nonneg (by positivity) (mul_nonneg hN (sub_nonneg.mpr hab)))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ScaledCoefficientLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset MeasureTheory
open scoped Topology

open Classical in

theorem coefficient_scaled_oscillatory_test
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1 / 2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ a b X : ℝ, 0 < a → a ≤ b → 0 < X → 9 ≤ a * X →
      (B : ℝ) ^ (89 / 100 : ℝ) ≤ Real.log (a * X) →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (15 : ℝ) →
      ∀ ψ : ZMod q → ℂ, (∀ r : (ZMod q)ˣ, ‖ψ r‖ ≤ 1) →
      ∀ (w w' : ℝ → ℝ) (M N ξ : ℝ), 0 ≤ M → 0 ≤ N →
      (∀ t, HasDerivAt w (w' t) t) → Continuous w' →
      (∀ t, |w t| ≤ M) → (∀ t, |w' t| ≤ N) → |ξ| ≤ (B : ℝ) ^ (14 : ℝ) →
      ‖(∑ n ∈ Ioc ⌊a * X⌋₊ ⌊b * X⌋₊, ψ (n : ZMod q) *
          (scaledOscillatoryTest w ξ X n * (coefficientWeight B n : ℂ))) -
        (X : ℂ) * ((∑ r : (ZMod q)ˣ, ψ r) / (q.totient : ℂ)) *
          ∫ s in a..b, oscillatoryTest w ξ s *
            (coefficientDensity c H B (Real.log (s * X) / B) : ℂ)‖ ≤
        (K * b * (2 * M + (N + 2 * Real.pi * M) * (b - a))) * X * (B : ℝ) ^ (-50 : ℝ) := by
  obtain ⟨c, hc, hcpos, H, K, hK, hbound⟩ :=
    coefficient_periodic_smooth_test hSD hSW hM (D := 79) (by norm_num)
  refine ⟨c, hc, hcpos, H, K, hK, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with B hboundB hB
  intro a b X ha hab hX haX hloga q _ hq ψ hψ w w' M N ξ hM0 hN hw hw' hwbound hw'bound hξ
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hq100 : (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) :=
    hq.trans (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num))
  have hcw : Continuous w := continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt)
  have htest := hboundB (a * X) (b * X) haX
    (mul_le_mul_of_nonneg_right hab hX.le) hloga q hq100 ψ hψ
    (scaledOscillatoryTest w ξ X) (scaledOscillatoryTestDeriv w w' ξ X)
    M ((N + 2 * Real.pi * |ξ| * M) / X) hM0 (by positivity)
    (fun t _ => hasDerivAt_scaledOscillatoryTest (hw (t / X)))
    (scaledOscillatoryTestDeriv_continuous hcw hw' ξ X).continuousOn
    (fun t _ => scaledOscillatoryTest_norm_le (hwbound (t / X)))
    (fun t _ => scaledOscillatoryTestDeriv_norm_le hX (hwbound (t / X)) (hw'bound (t / X)))
  have hint := scaledOscillatoryTest_integral w
    (fun t => (coefficientDensity c H B (Real.log t / B) : ℂ)) ξ a b X hX.ne'
  rw [hint] at htest
  have hmain : (∑ r : (ZMod q)ˣ, ψ r) *
        ((X : ℂ) * (∫ s in a..b, oscillatoryTest w ξ s *
            (coefficientDensity c H B (Real.log (s * X) / B) : ℂ)) / (q.totient : ℂ)) =
      (X : ℂ) * ((∑ r : (ZMod q)ˣ, ψ r) / (q.totient : ℂ)) *
        ∫ s in a..b, oscillatoryTest w ξ s *
          (coefficientDensity c H B (Real.log (s * X) / B) : ℂ) := by ring
  rw [hmain] at htest
  exact htest.trans (oscillatory_error_bookkeeping hB1 hq hK hX
    (ha.le.trans hab) hab hM0 hN hξ)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/OscillatoryCoefficientLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset MeasureTheory
open scoped Topology ArithmeticFunction.Moebius

noncomputable def coefficientExponentialSum (B q : ℕ) [NeZero q]
    (u : (ZMod q)ˣ) (ξ X : ℝ) (w : ℝ → ℝ) : ℂ :=
  ∑' n : ℕ, (coefficientWeight B n : ℂ) * (w (n / X) : ℂ) *
    additivePhase (((u : ZMod q).val : ℝ) * n / q + ξ * n / X)

open Classical in

theorem coefficient_oscillatory_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1 / 2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 0 < a → a ≤ b →
      ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X →
      Real.log X ∈ Set.Icc ((9 / 10 : ℝ) * B) ((11 / 5 : ℝ) * B) →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (15 : ℝ) → ∀ u : (ZMod q)ˣ,
      ∀ (w w' : ℝ → ℝ) (M N ξ : ℝ), 0 ≤ M → 0 ≤ N →
      (∀ t, HasDerivAt w (w' t) t) → Continuous w' →
      (∀ t, |w t| ≤ M) → (∀ t, |w' t| ≤ N) →
      (∀ t, t ≤ a ∨ b < t → w t = 0) → |ξ| ≤ (B : ℝ) ^ (14 : ℝ) →
      ‖coefficientExponentialSum B q u ξ X w -
        (X : ℂ) * ((μ q : ℂ) / (q.totient : ℂ)) *
          ∫ s : ℝ, (w s : ℂ) * (coefficientDensity c H B (Real.log (s * X) / B) : ℂ) *
            additivePhase (ξ * s)‖ ≤
        (K * b * (2 * M + (N + 2 * Real.pi * M) * (b - a))) * X * (B : ℝ) ^ (-50 : ℝ) := by
  obtain ⟨c, hc, hcpos, H, K, hK, hbound⟩ := coefficient_scaled_oscillatory_test hSD hSW hM
  refine ⟨c, hc, hcpos, H, K, hK, ?_⟩
  intro a b ha hab
  filter_upwards [hbound, coefficient_support_window ha] with B hboundB hwindow
  intro X hX hlogX q _ hq u w w' M N ξ hM0 hN hw hw' hwbound hw'bound hsupport hξ
  obtain ⟨haX, hloga⟩ := hwindow X hX hlogX.1
  have htest := hboundB a b X ha hab hX haX hloga q hq
    (fun r => ZMod.stdAddChar ((u : ZMod q) * r))
    (fun r => (norm_stdAddChar _).le) w w' M N ξ hM0 hN hw hw' hwbound hw'bound hξ
  rw [ramanujan_sum_unit_frequency u] at htest
  have hsum := tsum_eq_Ioc_of_scaled_support ha.le hab hX hsupport
    (fun n => ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q)) *
      (scaledOscillatoryTest w ξ X n * (coefficientWeight B n : ℂ)))
    (fun n hn => by simp only [scaledOscillatoryTest, oscillatoryTest, hn,
      Complex.ofReal_zero, zero_mul, mul_zero])
  rw [← hsum, oscillatory_integral_eq_integral hab hsupport] at htest
  have heq : (∑' n : ℕ, ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q)) *
      (scaledOscillatoryTest w ξ X n * (coefficientWeight B n : ℂ))) =
      coefficientExponentialSum B q u ξ X w := by
    unfold coefficientExponentialSum
    apply tsum_congr
    intro n
    rw [scaledOscillatoryTest, oscillatoryTest, unit_nat_phase, additivePhase_add]
    have ht : ξ * ((n : ℝ) / X) = ξ * n / X := by ring
    rw [ht]
    ring
  rw [heq] at htest
  have hint : (∫ s : ℝ, oscillatoryTest w ξ s *
      (coefficientDensity c H B (Real.log (s * X) / B) : ℂ)) =
      ∫ s : ℝ, (w s : ℂ) * (coefficientDensity c H B (Real.log (s * X) / B) : ℂ) *
        additivePhase (ξ * s) := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun s => by unfold oscillatoryTest; ring)
  rw [hint] at htest
  exact htest

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/MajorCoefficientBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Finset MeasureTheory
open scoped Topology ArithmeticFunction.Moebius

theorem compact_density_integral_bound {a b M D ξ : ℝ} {w ρ : ℝ → ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (_hD : 0 ≤ D)
    (hw : ∀ t, |w t| ≤ M) (hρ : ∀ t ∈ Set.Icc a b, |ρ t| ≤ D)
    (hsupp : ∀ t, t ≤ a ∨ b < t → w t = 0) :
    ‖∫ s : ℝ, (w s : ℂ)*(ρ s : ℂ)*additivePhase (ξ*s)‖ ≤ M*D*(b-a) := by
  have he : (fun s : ℝ => (w s : ℂ)*(ρ s : ℂ)*additivePhase (ξ*s)) =
      (fun s => oscillatoryTest w ξ s*(ρ s : ℂ)) := by
    funext s
    unfold oscillatoryTest
    ring
  rw [he,← oscillatory_integral_eq_integral hab hsupp ξ (fun s => (ρ s : ℂ))]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := M*D)
    (f := fun s => oscillatoryTest w ξ s*(ρ s : ℂ)) (fun s hs => by
      have hs' : s ∈ Set.Icc a b := Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc hs
      rw [norm_mul,oscillatoryTest_norm,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (hw s) (hρ s hs') (abs_nonneg _) hM)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh

theorem coefficient_majorArc_norm_bound
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ D K : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ ∀ a b : ℝ, 0 < a → a ≤ b →
      ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X →
      Real.log X ∈ Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B) →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ)^(15 : ℝ) → ∀ u : (ZMod q)ˣ,
      ∀ (w w' : ℝ → ℝ) (M N ξ : ℝ), 0 ≤ M → 0 ≤ N →
      (∀ t, HasDerivAt w (w' t) t) → Continuous w' →
      (∀ t, |w t| ≤ M) → (∀ t, |w' t| ≤ N) →
      (∀ t, t ≤ a ∨ b < t → w t = 0) → |ξ| ≤ (B : ℝ)^(14 : ℝ) →
      ‖coefficientExponentialSum B q u ξ X w‖ ≤
        X*(D*M*(b-a)/q.totient +
          K*b*(2*M+(N+2*Real.pi*M)*(b-a))*(B : ℝ)^(-50 : ℝ)) := by
  obtain ⟨c,hc,_,H,K,hK,hexp⟩ := coefficient_oscillatory_law hSD hSW hM
  obtain ⟨D,hD,hdensity⟩ := coefficientDensity_eventually_bounded hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) H
  refine ⟨D,K,hD,hK,?_⟩
  intro a b ha hab
  filter_upwards [hexp a b ha hab,hdensity,endpoint_scale_window ha,eventually_gt_atTop 0]
    with B hexpB hdensityB hwindow hB
  intro X hX hlog q _ hq u w w' M N ξ hM0 hN hw hw' hbw hbw' hsupp hξ
  have hloga := (hwindow X hX hlog.1 (hlog.2.trans (by
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    nlinarith))).2.1
  have hρ : ∀ s ∈ Set.Icc a b, |coefficientDensity c H B (Real.log (s*X)/B)| ≤ D := by
    intro s hs
    apply hdensityB
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
    apply (le_div_iff₀ hB0).mpr
    exact hloga.trans (Real.log_le_log (mul_pos ha hX) (mul_le_mul_of_nonneg_right hs.1 hX.le))
  have hI := compact_density_integral_bound hab hM0 hD hbw hρ hsupp (ξ := ξ)
  have hμ : ‖(μ q : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_intCast,Int.cast_one] using
      (show |((μ q : ℤ) : ℝ)| ≤ 1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q))
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q))
  have hmain : ‖(X : ℂ)*((μ q : ℂ)/(q.totient : ℂ))*
      ∫ s : ℝ, (w s : ℂ)*(coefficientDensity c H B (Real.log (s*X)/B) : ℂ)*
        additivePhase (ξ*s)‖ ≤ X*(D*M*(b-a)/q.totient) := by
    rw [norm_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hX,
      Complex.norm_natCast]
    have hfrac : ‖(μ q : ℂ)‖/(q.totient : ℝ) ≤ 1/(q.totient : ℝ) :=
      div_le_div_of_nonneg_right hμ hφ.le
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hfrac hX.le) hI
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have herr := hexpB X hX hlog q hq u w w' M N ξ hM0 hN hw hw' hbw hbw' hsupp hξ
  calc
    _ ≤ ‖coefficientExponentialSum B q u ξ X w -
        (X : ℂ)*((μ q : ℂ)/(q.totient : ℂ))*
          ∫ s : ℝ, (w s : ℂ)*(coefficientDensity c H B (Real.log (s*X)/B) : ℂ)*additivePhase (ξ*s)‖ +
        ‖(X : ℂ)*((μ q : ℂ)/(q.totient : ℂ))*
          ∫ s : ℝ, (w s : ℂ)*(coefficientDensity c H B (Real.log (s*X)/B) : ℂ)*additivePhase (ξ*s)‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ _ := by nlinarith [add_le_add herr hmain]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ScaledPeriodicMeans.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Finset
open scoped Topology

theorem quotient_endpoint_ratio {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N : ℕ => ((N/d+1 : ℕ) : ℝ)/(N : ℝ)) atTop (nhds (1/(d : ℝ))) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := (tendsto_nat_floor_mul_div_atTop (show 0 ≤ 1/(d : ℝ) by positivity)).comp
    tendsto_natCast_atTop_atTop
  have he : Tendsto (fun N : ℕ => ((N/d : ℕ) : ℝ)/(N : ℝ)) atTop (nhds (1/(d : ℝ))) := by
    simpa only [Function.comp_def, one_div_mul_eq_div, Nat.floor_div_natCast, Nat.floor_natCast] using h
  have hh := he.add (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1)
  simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using hh

theorem mean_scaled_prefix {f : ℕ → ℝ} {μ : ℝ}
    (h : Tendsto (fun N => (∑ n ∈ range N, f n)/(N : ℝ)) atTop (nhds μ))
    {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N : ℕ => (∑ n ∈ range (N/d+1), f n)/(N : ℝ)) atTop (nhds (μ/(d : ℝ))) := by
  have he : Tendsto (fun N : ℕ => N/d+1) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_add_right (N/d) 1)
      (Nat.tendsto_div_const_atTop (ne_of_gt hd))
  have hm := (h.comp he).mul (quotient_endpoint_ratio hd)
  have hid (N : ℕ) : ((∑ n ∈ range (N/d+1), f n)/((N/d+1 : ℕ) : ℝ)) *
      (((N/d+1 : ℕ) : ℝ)/(N : ℝ)) = (∑ n ∈ range (N/d+1), f n)/(N : ℝ) := by
    have hn : ((N/d+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  simpa only [Function.comp_def, hid, mul_one_div] using hm

theorem baseArithmeticResidueWeight_natCast (B n : ℕ) :
    baseArithmeticResidueWeight B (n : ZMod (auxiliarySquarePeriod B)).val =
      baseArithmeticResidueWeight B n := by
  unfold baseArithmeticResidueWeight
  have hp (p : ℕ) (hp : p ∈ auxiliaryPrimes B) : p ∣ auxiliarySquarePeriod B := by
    simpa only [prod_singleton] using
      (auxiliaryProduct_dvd_period (singleton_subset_iff.mpr hp))
  rw [ZMod.val_natCast]
  congr 1
  exact primeSite_modEq hp (Nat.mod_modEq n (auxiliarySquarePeriod B))

theorem baseArithmeticResidueWeight_mean_tendsto (B : ℕ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, baseArithmeticResidueWeight B n)/(N : ℝ))
      atTop (nhds (baseArithmeticResidueMean B)) := by
  have h := real_periodic_moment_tendsto
    (fun a : ZMod (auxiliarySquarePeriod B) => baseArithmeticResidueWeight B a.val) 1
  simpa only [pow_one, baseArithmeticResidueWeight_natCast, baseArithmeticResidueWeight_mean] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BlockSquareHits.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs Classical

def BlockSquareHit (B M u : ℕ) : Prop :=
  ∃ i : Fin M, ∃ p ∈ auxiliaryPrimes B, p^2 ∣ u+(i.val+1)

theorem residue_block_squareHit_bound (B M : ℕ) :
    (∑ u : ZMod (auxiliarySquarePeriod B),
      if BlockSquareHit B M u.val then (1 : ℝ) else 0)/
        (auxiliarySquarePeriod B : ℝ) ≤
      (M : ℝ)*∑ p ∈ auxiliaryPrimes B, 1/(p : ℝ)^2 := by
  let w := fun _ : ZMod (auxiliarySquarePeriod B) => 1/(auxiliarySquarePeriod B : ℝ)
  have hw : ∀ u, 0 ≤ w u := by intro u; dsimp [w]; positivity
  have hunif (E : ZMod (auxiliarySquarePeriod B) → Prop) :
      finiteProbability w E = (∑ u, if E u then (1 : ℝ) else 0)/(auxiliarySquarePeriod B : ℝ) := by
    simp only [finiteProbability,w,ite_div,one_div,zero_div,sum_div]
  have hp (i : Fin M) (p : ℕ) (hp : p ∈ auxiliaryPrimes B) :
      finiteProbability w (fun u => p^2 ∣ u.val+(i.val+1)) = 1/(p : ℝ)^2 := by
    rw [hunif]
    convert residue_square_divisor_mean hp (i.val+1) using 1
    congr 1
    apply sum_congr rfl
    intro u _
    by_cases h : p^2 ∣ u.val+(i.val+1) <;> simp [h]
  rw [← hunif]
  change finiteProbability w (fun u => ∃ i : Fin M, ∃ p ∈ auxiliaryPrimes B,
    p^2 ∣ u.val+(i.val+1)) ≤ _
  calc
    _ ≤ ∑ i : Fin M, finiteProbability w
        (fun u => ∃ p ∈ auxiliaryPrimes B, p^2 ∣ u.val+(i.val+1)) :=
      finiteProbability_union_le w hw _
    _ ≤ ∑ i : Fin M, ∑ p ∈ auxiliaryPrimes B,
        finiteProbability w (fun u => p^2 ∣ u.val+(i.val+1)) :=
      sum_le_sum (fun i _ => finiteProbability_exists_mem w hw _ _)
    _ = _ := by simp_rw [sum_congr rfl (fun p h => hp _ p h)]; simp


theorem block_squareHit_polynomial_bound {B M : ℕ} (hB : 1 < B) (hM : M ≤ B^2) :
    (B : ℝ)^10 * ((∑ u : ZMod (auxiliarySquarePeriod B),
      if BlockSquareHit B M u.val then (1 : ℝ) else 0)/(auxiliarySquarePeriod B : ℝ)) ≤
        1/(B : ℝ) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have ht := sum_reciprocal_square_tail (auxiliaryPrimes B)
    (show auxiliaryCutoff B ≠ 0 from pow_ne_zero _ (by omega)) (by
      intro p hp
      exact_mod_cast (mem_filter.mp hp).2)
  have hpow : (B : ℝ)^13 ≤ (auxiliaryCutoff B : ℝ) := by
    simp only [auxiliaryCutoff,Nat.cast_pow]
    exact pow_le_pow_right₀ hB1 (by norm_num : 13 ≤ 1000)
  have ht' := ht.trans (one_div_le_one_div_of_le (pow_pos hB0 13) hpow)
  have hMr : (M : ℝ) ≤ (B : ℝ)^2 := by exact_mod_cast hM
  calc
    _ ≤ (B : ℝ)^10*((M : ℝ)*∑ p ∈ auxiliaryPrimes B, 1/(p : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (residue_block_squareHit_bound B M) (by positivity)
    _ ≤ (B : ℝ)^10*((B : ℝ)^2*(1/(B : ℝ)^13)) := by gcongr
    _ = _ := by field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BlockSquarePeriod.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem blockSquareHit_modEq {B M u v : ℕ} (h : u ≡ v [MOD auxiliarySquarePeriod B]) :
    BlockSquareHit B M u ↔ BlockSquareHit B M v := by
  have hd (i : Fin M) (p : ℕ) (hp : p ∈ auxiliaryPrimes B) :
      p^2 ∣ u+(i.val+1) ↔ p^2 ∣ v+(i.val+1) :=
    ((h.of_dvd (auxiliarySquare_dvd_period hp)).add_right (i.val+1)).dvd_iff (dvd_refl _)
  constructor
  · rintro ⟨i,p,hp,hpu⟩
    exact ⟨i,p,hp,(hd i p hp).mp hpu⟩
  · rintro ⟨i,p,hp,hpv⟩
    exact ⟨i,p,hp,(hd i p hp).mpr hpv⟩

noncomputable def blockSquareWeight (B M u : ℕ) : ℝ :=
  (B : ℝ)^10*(if BlockSquareHit B M u then 1 else 0)

noncomputable def residueBlockSquareWeight (B M : ℕ) (r : ZMod (auxiliarySquarePeriod B)) : ℝ :=
  blockSquareWeight B M r.val

theorem residueBlockSquareWeight_natCast (B M u : ℕ) :
    residueBlockSquareWeight B M u = blockSquareWeight B M u := by
  unfold residueBlockSquareWeight blockSquareWeight
  rw [ZMod.val_natCast]
  simp only [blockSquareHit_modEq (Nat.mod_modEq u (auxiliarySquarePeriod B))]

theorem blockSquareWeight_long_mean {B M : ℕ} (hB : 1 < B) (hM : M ≤ B^2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, (∑ u ∈ range K, blockSquareWeight B M u)/(K : ℝ) < 1/(B : ℝ)+ε := by
  let f := residueBlockSquareWeight B M
  have ht := real_periodic_moment_tendsto f 1
  have hf (u : ℕ) : f u = blockSquareWeight B M u := residueBlockSquareWeight_natCast B M u
  simp only [pow_one,hf] at ht
  have hmean : (∑ r, f r)/(auxiliarySquarePeriod B : ℝ) ≤ 1/(B : ℝ) := by
    simpa only [f,residueBlockSquareWeight,blockSquareWeight,← mul_sum,mul_div_assoc]
      using block_squareHit_polynomial_bound hB hM
  exact ht.eventually (Iio_mem_nhds (lt_add_of_le_of_pos hmean hε))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientProductSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem coefficientWeight_prime_support {B n : ℕ}
    (hn : coefficientWeight B n ≠ 0) (hsize : (n : ℝ) ≤ auxiliaryUpper B) :
    Squarefree n ∧ n.primeFactors ⊆ auxiliaryPrimes B := by
  have hrough : Disjoint n.primeFactors (Nat.primesLE (auxiliaryCutoff B)) := by
    by_contra hd
    exact hn (by simp [coefficientWeight,roughSquarefreeWeight,hd])
  have hsq : Squarefree n := by
    by_contra hs
    exact hn (by simp [coefficientWeight,roughSquarefreeWeight,squarefreeWeight,hs])
  refine ⟨hsq,?_⟩
  intro p hp
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have hpn := Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.mem_primeFactors.mp hp).2.1
  have hlarge : auxiliaryCutoff B < p := by
    by_contra h
    exact disjoint_left.mp hrough hp (Nat.mem_primesLE.mpr ⟨by omega,hprime⟩)
  change p ∈ largePrimeSet (auxiliaryUpper B) (auxiliaryCutoff B)
  apply mem_filter.mpr
  refine ⟨Nat.mem_primesLE.mpr ⟨?_,hprime⟩,?_⟩
  · exact (Nat.le_floor_iff (le_trans (Nat.cast_nonneg n) hsize)).mpr
      ((by exact_mod_cast hpn : (p : ℝ) ≤ n).trans hsize)
  · exact_mod_cast hlarge

open Classical in
theorem coefficientWeight_eq_primeProduct {B n : ℕ}
    (hn : coefficientWeight B n ≠ 0) (hsize : (n : ℝ) ≤ auxiliaryUpper B) :
    n = ∏ p ∈ coefficientPrimeSet B n,p := by
  obtain ⟨hsq,hsub⟩ := coefficientWeight_prime_support hn hsize
  rw [coefficientPrimeSet_eq_inter hsq.ne_zero,inter_eq_left.mpr hsub]
  exact (Nat.prod_primeFactors_of_squarefree hsq).symm

theorem coefficientWeight_le_scale (B n : ℕ) : coefficientWeight B n ≤ coefficientScale B := by
  classical
  have h : roughSquarefreeWeight (Nat.primesLE (auxiliaryCutoff B)) (1/2) n ≤ (1 : ℝ) := by
    unfold roughSquarefreeWeight squarefreeWeight
    simp only [ArithmeticFunction.coe_mk]
    split_ifs
    · exact pow_le_one₀ (by norm_num) (by norm_num)
    all_goals norm_num
  exact (mul_le_mul_of_nonneg_left h (coefficientScale_nonneg B)).trans_eq (mul_one _)

end JointDickman

end OAI

end
