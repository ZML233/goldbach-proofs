import Mathlib
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part000

noncomputable section WrapFile0624
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_power_strict_lower {M t : ℝ} (hM : 1 < M) (ht : 1 < t) :
    ∃ k : ℕ, M ^ k < t ∧ t ≤ M ^ (k + 1) := by
  have hex : ∃ n : ℕ, t ≤ M ^ n := by
    obtain ⟨n, _, hn⟩ := exists_nat_pow_near ht.le hM
    exact ⟨n + 1, hn.le⟩
  have hn0 : Nat.find hex ≠ 0 := by
    intro hn
    have hs := Nat.find_spec hex
    rw [hn, pow_zero] at hs
    exact not_le_of_gt ht hs
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨k, lt_of_not_ge (Nat.find_min hex (by omega)), ?_⟩
  simpa only [hk] using Nat.find_spec hex

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_moment_exponent {M theta : ℝ} (hM : 1 < M) (htheta : theta < 1) :
    ∃ p : ℝ, 0 < p ∧ theta * M ^ p < 1 := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hc : ContinuousAt (fun p : ℝ ↦ theta * M ^ p) 0 :=
    continuousAt_const.mul (Real.continuousAt_const_rpow hM0.ne')
  have he : ∀ᶠ p : ℝ in 𝓝 0, theta * M ^ p < 1 :=
    hc.eventually (gt_mem_nhds (by simpa only [Real.rpow_zero, mul_one] using htheta))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r / 2, by positivity, hball ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2)]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rpow_le_geometric_indicators {M p : ℝ} (hM : 1 < M) (hp : 0 ≤ p) (t : ℝ) :
    ENNReal.ofReal t ^ p ≤ 1 + ∑' k : ℕ,
      if M ^ k < t then (ENNReal.ofReal M ^ p) ^ (k + 1) else 0 := by
  by_cases ht : t ≤ 1
  · have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.mpr ht) hp
    have h' : ENNReal.ofReal t ^ p ≤ 1 := by simpa only [ENNReal.one_rpow] using h
    exact h'.trans le_self_add
  · obtain ⟨k, hk, hk'⟩ := exists_power_strict_lower hM (lt_of_not_ge ht)
    have hM0 : 0 ≤ M := (zero_lt_one.trans hM).le
    have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk') hp
    have hb : ENNReal.ofReal t ^ p ≤ (ENNReal.ofReal M ^ p) ^ (k + 1) := by
      simpa only [ENNReal.ofReal_pow hM0, ← ENNReal.rpow_natCast_mul,
        mul_comm (↑(k + 1) : ℝ) p, ENNReal.rpow_mul_natCast] using h
    calc
      ENNReal.ofReal t ^ p ≤ (ENNReal.ofReal M ^ p) ^ (k + 1) := hb
      _ = (if M ^ k < t then (ENNReal.ofReal M ^ p) ^ (k + 1) else 0) := by rw [ite_eq_left hk]
      _ ≤ ∑' j : ℕ, if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0 :=
        ENNReal.le_tsum (f := fun j : ℕ ↦
          if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0) k
      _ ≤ 1 + ∑' j : ℕ, if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0 := le_add_self

end OAI.Analysis.PDE.Elliptic
end
end WrapFile0624

noncomputable section WrapFile0625
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {X : Type*} [MeasurableSpace X]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_rpow_le_geometric_tail (mu : Measure X) {u : X → ℝ}
    (hu : Measurable u) {M theta p : ℝ} (hM : 1 < M) (hp : 0 ≤ p)
    (htail : ∀ k : ℕ, mu {x | M ^ k < u x} ≤ ENNReal.ofReal theta ^ k * mu univ) :
    ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤
      (1 + (ENNReal.ofReal M ^ p) *
        ∑' k : ℕ, ((ENNReal.ofReal M ^ p) * ENNReal.ofReal theta) ^ k) * mu univ := by
  let a := ENNReal.ofReal M ^ p
  let f : ℕ → X → ℝ≥0∞ := fun k x ↦ if M ^ k < u x then a ^ (k + 1) else 0
  have hf (k : ℕ) : Measurable (f k) := by
    change Measurable ({x | M ^ k < u x}.indicator (fun _ ↦ a ^ (k + 1)))
    exact measurable_const.indicator (measurableSet_lt measurable_const hu)
  have hi (k : ℕ) : ∫⁻ x, f k x ∂mu = a ^ (k + 1) * mu {x | M ^ k < u x} := by
    change (∫⁻ x, {x | M ^ k < u x}.indicator (fun _ ↦ a ^ (k + 1)) x ∂mu) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hu), lintegral_const]
    simp only [Measure.restrict_apply_univ]
  calc
    ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤ ∫⁻ x, 1 + ∑' k : ℕ, f k x ∂mu :=
      lintegral_mono (fun x ↦ rpow_le_geometric_indicators hM hp (u x))
    _ = mu univ + ∑' k : ℕ, a ^ (k + 1) * mu {x | M ^ k < u x} := by
      rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
        lintegral_tsum (fun k ↦ (hf k).aemeasurable)]
      congr 1
      exact tsum_congr hi
    _ ≤ mu univ + ∑' k : ℕ, a ^ (k + 1) * (ENNReal.ofReal theta ^ k * mu univ) := by
      exact add_le_add le_rfl
        (ENNReal.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (htail k) zero_le))
    _ = (1 + a * ∑' k : ℕ, (a * ENNReal.ofReal theta) ^ k) * mu univ := by
      have he (k : ℕ) : a ^ (k + 1) * (ENNReal.ofReal theta ^ k * mu univ) =
          (a * (a * ENNReal.ofReal theta) ^ k) * mu univ := by
        rw [pow_succ, mul_pow]
        ac_rfl
      simp_rw [he]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, add_mul, one_mul]

end OAI.Analysis.PDE.Elliptic
end
end WrapFile0625

noncomputable section WrapFile0626
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {X : Type*} [MeasurableSpace X]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem geometric_tail_moment {M theta : ℝ} (hM : 1 < M)
    (htheta : 0 < theta) (htheta1 : theta < 1) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ (mu : Measure X) (u : X → ℝ), Measurable u →
      (∀ k : ℕ, mu {x | M ^ k < u x} ≤ ENNReal.ofReal theta ^ k * mu univ) →
      ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤ ENNReal.ofReal C * mu univ := by
  obtain ⟨p, hp, hqreal⟩ := exists_moment_exponent hM htheta1
  have hM0 : 0 < M := zero_lt_one.trans hM
  let a : ℝ≥0∞ := ENNReal.ofReal M ^ p
  let q : ℝ≥0∞ := a * ENNReal.ofReal theta
  have hqeq : q = ENNReal.ofReal (theta * M ^ p) := by
    dsimp [q, a]
    rw [ENNReal.ofReal_mul htheta.le, ENNReal.ofReal_rpow_of_pos hM0]
    exact mul_comm _ _
  have hq : q < 1 := by
    rw [hqeq]
    exact ENNReal.ofReal_lt_one.mpr hqreal
  have ha : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hs : (∑' k : ℕ, q ^ k) ≠ ⊤ := (tsum_geometric_lt_top.mpr hq).ne
  let K : ℝ≥0∞ := 1 + a * ∑' k : ℕ, q ^ k
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.mul_ne_top ha hs⟩
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one le_self_add
  refine ⟨p, K.toReal, hp, ENNReal.toReal_pos hKpos.ne' hK, ?_⟩
  intro mu u hu htail
  rw [ENNReal.ofReal_toReal hK]
  exact lintegral_rpow_le_geometric_tail mu hu hM hp.le htail

end OAI.Analysis.PDE.Elliptic
end
end WrapFile0626

noncomputable section WrapFile0644
open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_oscillation_exponent {ρ θ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hθ1 : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ max ρ θ < ρ ^ α := by
  have hc : ContinuousAt (fun α : ℝ ↦ ρ ^ α) 0 :=
    Real.continuousAt_const_rpow hρ.ne'
  have he : ∀ᶠ α : ℝ in 𝓝 0, max ρ θ < ρ ^ α :=
    hc.eventually (lt_mem_nhds (by simpa only [Real.rpow_zero] using max_lt hρ1 hθ1))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  let α := min (r / 2) (1 / 2)
  have hα : 0 < α := lt_min (by positivity) (by norm_num)
  refine ⟨α, hα, lt_of_le_of_lt (min_le_right _ _) (by norm_num), hball ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hα]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem geometric_inhomogeneous_bound {ρ θ q B C : ℝ}
    (hρ : 0 ≤ ρ) (hρq : ρ ≤ q) (hθ : 0 ≤ θ) (hB : 0 ≤ B)
    (hsize : θ * C + B ≤ C * q) (ω : ℕ → ℝ) (hstart : ω 0 ≤ C)
    (hstep : ∀ k, ω (k + 1) ≤ θ * ω k + B * ρ ^ k) :
    ∀ k, ω k ≤ C * q ^ k := by
  intro k
  induction k with
  | zero => simpa using hstart
  | succ k ih =>
      calc
        ω (k + 1) ≤ θ * ω k + B * ρ ^ k := hstep k
        _ ≤ θ * (C * q ^ k) + B * q ^ k := add_le_add
          (mul_le_mul_of_nonneg_left ih hθ)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρq k) hB)
        _ = (θ * C + B) * q ^ k := by ring
        _ ≤ (C * q) * q ^ k := mul_le_mul_of_nonneg_right hsize (pow_nonneg (hρ.trans hρq) k)
        _ = C * q ^ (k + 1) := by rw [pow_succ]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_geometric_radius {ρ r : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ k : ℕ, ρ ^ (k + 1) < r ∧ r ≤ ρ ^ k := by
  have ht : Tendsto (fun k : ℕ ↦ ρ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1
  have hex : ∃ k : ℕ, ρ ^ k < r := (ht.eventually (gt_mem_nhds hr)).exists
  have hn : Nat.find hex ≠ 0 := by
    intro hn
    have hs := Nat.find_spec hex
    rw [hn, pow_zero] at hs
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨k, ?_, ?_⟩
  · simpa only [hk, Nat.succ_eq_add_one] using Nat.find_spec hex
  · exact le_of_not_gt (Nat.find_min hex (by omega))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile0644

noncomputable section WrapFile0645
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holder_decay_of_oscillation_contraction {ρ θ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∃ C > 0, ∀ ω : ℝ → ℝ, ω 1 ≤ A →
        (∀ r s, 0 < r → r ≤ s → s ≤ 1 → ω r ≤ ω s) →
        (∀ r, 0 < r → r ≤ 1 → ω (ρ * r) ≤ θ * ω r + B * r) →
        ∀ r, 0 < r → r ≤ 1 → ω r ≤ C * r ^ α := by
  obtain ⟨α, hα, hα1, hgap⟩ := exists_oscillation_exponent hρ hρ1 hθ1
  let q := ρ ^ α
  have hq : 0 < q := Real.rpow_pos_of_pos hρ _
  have hρq : ρ ≤ q := (le_max_left _ _).trans hgap.le
  have hθq : θ < q := (le_max_right _ _).trans_lt hgap
  refine ⟨α, hα, hα1, ?_⟩
  intro A B hA hB
  let D := A + B / (q - θ) + 1
  have hdiv : 0 ≤ B / (q - θ) := div_nonneg hB (sub_nonneg.mpr hθq.le)
  have hD : 0 < D := by dsimp [D]; linarith
  have hAD : A ≤ D := by dsimp [D]; linarith
  have hBD : B ≤ D * (q - θ) := (div_le_iff₀ (sub_pos.mpr hθq)).mp (by
    dsimp [D]
    linarith)
  have hsize : θ * D + B ≤ D * q := by nlinarith
  refine ⟨D / q, div_pos hD hq, ?_⟩
  intro ω hstart hmono hstep
  have hseq : ∀ k : ℕ, ω (ρ ^ k) ≤ D * q ^ k := by
    apply geometric_inhomogeneous_bound hρ.le hρq hθ hB hsize
      (fun k ↦ ω (ρ ^ k))
    · simpa using hstart.trans hAD
    · intro k
      have hs := hstep (ρ ^ k) (pow_pos hρ k) (pow_le_one₀ hρ.le hρ1.le)
      simpa only [pow_succ, mul_comm (ρ ^ k) ρ] using hs
  have hpowers (k : ℕ) : (ρ ^ k) ^ α = q ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Real.mul_rpow (pow_nonneg hρ.le k) hρ.le, ih, pow_succ]
  intro r hr hr1
  obtain ⟨k, hklo, hkhi⟩ := exists_geometric_radius hρ hρ1 hr hr1
  have hpow : q ^ k * q ≤ r ^ α := by
    have h := Real.rpow_le_rpow (pow_nonneg hρ.le (k + 1)) hklo.le hα.le
    rwa [hpowers, pow_succ] at h
  calc
    ω r ≤ ω (ρ ^ k) := hmono r (ρ ^ k) hr hkhi (pow_le_one₀ hρ.le hρ1.le)
    _ ≤ D * q ^ k := hseq k
    _ ≤ D * (r ^ α / q) := mul_le_mul_of_nonneg_left ((le_div_iff₀ hq).mpr hpow) hD.le
    _ = (D / q) * r ^ α := by ring

end OAI.Analysis.PDE.Elliptic
end
end WrapFile0645

noncomputable section WrapFile0388
noncomputable section

namespace OAI.Analysis.PDE.Green

open MeasureTheory Measure
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_directional {u : E → ℝ} (hu : ContDiff ℝ 1 u) (d : E) :
    Continuous (fun x ↦ fderiv ℝ u x d) :=
  (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_directional_by_parts {u v : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hs : HasCompactSupport u) (d : E) :
    (∫ x, u x * fderiv ℝ v x d ∂μ) =
      -(∫ x, fderiv ℝ u x d * v x ∂μ) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((continuous_directional hu d).mul hv.continuous).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ d).mul_right
  · exact (hu.continuous.mul (continuous_directional hv d)).integrable_of_hasCompactSupport
      hs.mul_right
  · exact (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hs.mul_right
  · intro x _
    exact hu.differentiable (by norm_num) x
  · intro x _
    exact hv.differentiable (by norm_num) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_by_parts {I : Type*} [Fintype I]
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (d : I → E) (F : I → E → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i)) :
    (∫ x, u x * (∑ i, fderiv ℝ (F i) x (d i)) ∂μ) =
      -(∫ x, ∑ i, fderiv ℝ u x (d i) * F i x ∂μ) := by
  have hleft (i : I) : Integrable (fun x ↦ u x * fderiv ℝ (F i) x (d i)) μ :=
    (hu.continuous.mul (continuous_directional (hF i) (d i))).integrable_of_hasCompactSupport
      hs.mul_right
  have hright (i : I) : Integrable (fun x ↦ fderiv ℝ u x (d i) * F i x) μ :=
    ((continuous_directional hu (d i)).mul (hF i).continuous).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ (d i)).mul_right
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ hleft i), integral_finsetSum _ (fun i _ ↦ hright i)]
  simp_rw [integral_directional_by_parts hu (hF _) hs]
  exact Finset.sum_neg_distrib _

end OAI.Analysis.PDE.Green
end
end WrapFile0388

noncomputable section WrapFile0391
noncomputable section
namespace OAI.Analysis.PDE.Green

open MeasureTheory Measure

section Differential
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realFlux (d : I → E) (K : I → I → E → ℝ) (v : E → ℝ) (i : I) (x : E) : ℝ :=
  ∑ j, K i j x * fderiv ℝ v x (d j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_realFlux (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v) (i : I) :
    ContDiff ℝ 1 (realFlux d K v i) := by
  apply ContDiff.sum
  intro j _
  exact (hK i j).mul ((hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem directional_twice {v : E → ℝ} (hv : ContDiff ℝ 2 v) (a b x : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ v y b) x a = fderiv ℝ (fderiv ℝ v) x a b := by
  have hD := (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hD x) (differentiableAt_const b)]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_realFlux (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v) (i : I) (x a : E) :
    fderiv ℝ (realFlux d K v i) x a =
      ∑ j, (fderiv ℝ (K i j) x a * fderiv ℝ v x (d j) +
        K i j x * fderiv ℝ (fderiv ℝ v) x a (d j)) := by
  have hV (j : I) : ContDiff ℝ 1 (fun y ↦ fderiv ℝ v y (d j)) :=
    (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  unfold realFlux
  rw [fderiv_fun_sum (fun j _ ↦ ((hK i j).mul (hV j)).differentiable (by norm_num) x)]
  simp only [r_sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_fun_mul ((hK i j).differentiable (by norm_num) x)
    ((hV j).differentiable (by norm_num) x)]
  simp only [r_add_apply, r_smul_apply,
    smul_eq_mul, directional_twice hv]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realFlux_divergence (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (d i) = 0) (x : E) :
    (∑ i, fderiv ℝ (realFlux d K v i) x (d i)) =
      ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j) := by
  simp_rw [fderiv_realFlux d K hK hv, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ fderiv ℝ (K i j) x (d i) * fderiv ℝ v x (d j))]
  simp only [← Finset.sum_mul, hdiv, zero_mul, Finset.sum_const_zero, zero_add]

end Differential

section Integral
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype I] {μ : Measure E} [IsAddHaarMeasure μ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem real_operator_green (d : I → E) (K : I → I → E → ℝ)
    {u v : E → ℝ} (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hs : HasCompactSupport u)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (d i) = 0) :
    (∫ x, u x * (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j)) ∂μ) =
      -(∫ x, ∑ i, ∑ j, K i j x * fderiv ℝ u x (d i) * fderiv ℝ v x (d j) ∂μ) := by
  have h := integral_divergence_by_parts (μ := μ) hu hs d (realFlux d K v)
    (contDiff_realFlux d K hK hv)
  simp_rw [realFlux_divergence d K hK hv hdiv] at h
  convert h using 3
  simp only [realFlux, Finset.mul_sum]
  funext x
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Integral
end OAI.Analysis.PDE.Green
end
end WrapFile0391

noncomputable section WrapFile0389
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter MeasureTheory Measure
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lipschitz_indicator_of_zero_frontier {S : Set E} {u : E → ℝ} {C : ℝ≥0}
    (hu : LipschitzWith C u) (hz : ∀ x ∈ frontier S, u x = 0) :
    LipschitzWith C (S.indicator u) := by
  have hcross (x y : E) (hx : x ∈ S) (hy : y ∉ S) :
      dist (u x) 0 ≤ (C : ℝ) * dist x y := by
    have hS : S ≠ univ := by intro he; exact hy (he ▸ mem_univ y)
    obtain ⟨z,hzS,hzd⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hS
    calc
      dist (u x) 0 = dist (u x) (u z) := by rw [hz z hzS]
      _ ≤ (C : ℝ) * dist x z := hu.dist_le_mul x z
      _ = (C : ℝ) * Metric.infDist x Sᶜ := by rw [hzd]
      _ ≤ (C : ℝ) * dist x y := mul_le_mul_of_nonneg_left
        (Metric.infDist_le_dist_of_mem hy) C.coe_nonneg
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simpa only [indicator_of_mem hx, indicator_of_mem hy] using hu.dist_le_mul x y
  · simpa only [indicator_of_mem hx, indicator_of_notMem hy] using hcross x y hx hy
  · simpa only [indicator_of_notMem hx, indicator_of_mem hy, dist_comm] using hcross y x hy hx
  · simp only [indicator_of_notMem hx, indicator_of_notMem hy, dist_self]
    positivity

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_indicator {S : Set E} {u : E → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (S.indicator u) := by
  apply hu.mono'
  intro x hx
  by_contra hn
  have hz : u x = 0 := image_eq_zero_of_notMem_tsupport hn
  have hzero : S.indicator u x = 0 := by by_cases h : x ∈ S <;> simp [h, hz]
  exact hx hzero

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lineDeriv_indicator_off_frontier {S : Set E} (hS : IsOpen S)
    {u : E → ℝ} (hu : Differentiable ℝ u) {x : E} (hx : x ∉ frontier S) (d : E) :
    lineDeriv ℝ (S.indicator u) x d = S.indicator (fun y ↦ fderiv ℝ u y d) x := by
  by_cases hm : x ∈ S
  · have he : S.indicator u =ᶠ[𝓝 x] u := by
      filter_upwards [hS.mem_nhds hm] with y hy
      exact indicator_of_mem hy u
    rw [he.lineDeriv_eq, (hu x).lineDeriv_eq_fderiv, indicator_of_mem hm]
  · have hc : x ∈ (closure S)ᶜ := by
      intro hh
      apply hx
      exact ⟨hh, by simpa only [hS.interior_eq] using hm⟩
    have he : S.indicator u =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
      exact indicator_of_notMem (fun hh ↦ hy (subset_closure hh)) u
    rw [he.lineDeriv_eq, indicator_of_notMem hm]
    exact (hasFDerivAt_const (0 : ℝ) x).hasLineDerivAt d |>.lineDeriv

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]

omit [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ae_lineDeriv_indicator {S : Set E} (hS : IsOpen S)
    (hnull : μ (frontier S) = 0) {u : E → ℝ} (hu : Differentiable ℝ u) (d : E) :
    (fun x ↦ lineDeriv ℝ (S.indicator u) x d) =ᵐ[μ]
      S.indicator (fun x ↦ fderiv ℝ u x d) := by
  have ha : ∀ᵐ x ∂μ, x ∉ frontier S := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [ha] with x hx
  exact lineDeriv_indicator_off_frontier hS hu hx d

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_directional_by_parts_zero_boundary {S : Set E} (hS : IsOpen S)
    (hnull : μ (frontier S) = 0) {u v : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hsu : HasCompactSupport u) (hsv : HasCompactSupport v)
    (hz : ∀ x ∈ frontier S, u x = 0) (d : E) :
    (∫ x in S, u x * fderiv ℝ v x d ∂μ) =
      -(∫ x in S, fderiv ℝ u x d * v x ∂μ) := by
  obtain ⟨C,hul⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsu hu (by norm_num)
  obtain ⟨D,hvl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsv hv (by norm_num)
  have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := μ) hvl
    (lipschitz_indicator_of_zero_frontier hul hz)
    (hasCompactSupport_indicator hsu) d
  have ha := ae_lineDeriv_indicator (μ := μ) hS hnull (hu.differentiable (by norm_num)) (-d)
  have hr : (∫ x, lineDeriv ℝ (S.indicator u) x (-d) * v x ∂μ) =
      -(∫ x in S, fderiv ℝ u x d * v x ∂μ) := by
    calc
      _ = ∫ x, S.indicator (fun y ↦ fderiv ℝ u y (-d)) x * v x ∂μ :=
        integral_congr_ae (ha.fun_mul (EventuallyEq.refl _ _))
      _ = ∫ x, S.indicator (fun y ↦ -(fderiv ℝ u y d * v y)) x ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
      _ = _ := by rw [integral_indicator hS.measurableSet, integral_neg]
  rw [hr] at h
  convert h using 1
  rw [← integral_indicator hS.measurableSet]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x ↦ by
    change S.indicator (fun y ↦ u y * fderiv ℝ v y d) x =
      lineDeriv ℝ v x d * S.indicator u x
    rw [(hv.differentiable (by norm_num) x).lineDeriv_eq_fderiv]
    by_cases hx : x ∈ S <;> simp [hx, mul_comm])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_by_parts_zero_boundary {I : Type*} [Fintype I]
    {S : Set E} (hS : IsOpen S) (hnull : μ (frontier S) = 0)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (hz : ∀ x ∈ frontier S, u x = 0)
    (d : I → E) (F : I → E → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hsF : ∀ i, HasCompactSupport (F i)) :
    (∫ x in S, u x * (∑ i, fderiv ℝ (F i) x (d i)) ∂μ) =
      -(∫ x in S, ∑ i, fderiv ℝ u x (d i) * F i x ∂μ) := by
  have hleft (i : I) : Integrable (fun x ↦ u x * fderiv ℝ (F i) x (d i)) (μ.restrict S) :=
    ((hu.continuous.mul (continuous_directional (hF i) (d i))).integrable_of_hasCompactSupport
      hs.mul_right).restrict
  have hright (i : I) : Integrable (fun x ↦ fderiv ℝ u x (d i) * F i x) (μ.restrict S) :=
    (((continuous_directional hu (d i)).mul (hF i).continuous).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ (d i)).mul_right).restrict
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ hleft i), integral_finsetSum _ (fun i _ ↦ hright i)]
  simp_rw [integral_directional_by_parts_zero_boundary hS hnull hu (hF _) hs (hsF _) hz]
  exact Finset.sum_neg_distrib _

end OAI.Analysis.PDE.Green
end
end WrapFile0389

noncomputable section WrapFile1114
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def oneSubInverse (K : E →L[ℝ] E) (hK : ‖K‖ < 1) : E →L[ℝ] E :=
  ↑((Units.oneSub K hK)⁻¹)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem oneSubInverse_equation (K : E →L[ℝ] E) (hK : ‖K‖ < 1) (f : E) :
    oneSubInverse K hK f - K (oneSubInverse K hK f) = f := by
  have h : ((Units.oneSub K hK : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) *
      ↑((Units.oneSub K hK)⁻¹) = 1 := (Units.oneSub K hK).val_inv
  have he := congrArg (fun T : E →L[ℝ] E => T f) h
  simpa only [Units.val_oneSub, mul_apply_eq_comp, sub_apply,
    one_apply_eq_self, oneSubInverse] using he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem oneSubInverse_bound (K : E →L[ℝ] E) (hK : ‖K‖ < 1) (f : E) :
    ‖oneSubInverse K hK f‖ ≤ ‖f‖ / (1 - ‖K‖) := by
  have he := oneSubInverse_equation K hK f
  have hy : oneSubInverse K hK f = f + K (oneSubInverse K hK f) := by
    exact sub_eq_iff_eq_add.mp he
  have hb : ‖oneSubInverse K hK f‖ ≤ ‖f‖ + ‖K‖ * ‖oneSubInverse K hK f‖ := by
    calc
      _ = ‖f + K (oneSubInverse K hK f)‖ := congrArg norm hy
      _ ≤ ‖f‖ + ‖K (oneSubInverse K hK f)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl (K.le_opNorm _)
  apply (le_div_iff₀ (sub_pos.mpr hK)).mpr
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem oneSubInverse_unique (K : E →L[ℝ] E) (hK : ‖K‖ < 1) (f u : E)
    (hu : u - K u = f) : u = oneSubInverse K hK f := by
  have hv := oneSubInverse_equation K hK f
  have he : u - oneSubInverse K hK f = K (u - oneSubInverse K hK f) := by
    rw [map_sub]
    calc
      _ = (u - K u) - (oneSubInverse K hK f - K (oneSubInverse K hK f)) +
          (K u - K (oneSubInverse K hK f)) := by abel
      _ = _ := by rw [hu, hv]; abel
  have hb : ‖u - oneSubInverse K hK f‖ ≤ ‖K‖ * ‖u - oneSubInverse K hK f‖ := by
    calc
      _ = ‖K (u - oneSubInverse K hK f)‖ := congrArg norm he
      _ ≤ _ := K.le_opNorm _
  have hz : ‖u - oneSubInverse K hK f‖ = 0 := by
    nlinarith [norm_nonneg (u - oneSubInverse K hK f)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1114

noncomputable section WrapFile1132
open MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coefficient_memLp (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    MemLp (fun x ↦ A x (f x)) 2 μ := by
  apply (Lp.memLp f).of_le_mul
  · have hc : Continuous (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) := by fun_prop
    exact hc.comp_aestronglyMeasurable (hA.prodMk (Lp.aestronglyMeasurable f))
  · filter_upwards [hAM] with x hx
    exact ((A x).le_opNorm (f x)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coefficientLp (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) : Lp E 2 μ :=
  (coefficient_memLp A hA hAM f).toLp (fun x ↦ A x (f x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coefficientLp_ae (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    coefficientLp A hA hAM f =ᵐ[μ] fun x ↦ A x (f x) :=
  (coefficient_memLp A hA hAM f).coeFn_toLp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_coefficientLp_le (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (_ : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    ‖coefficientLp A hA hAM f‖ ≤ M * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coefficientLp_ae A hA hAM f, hAM] with x hx hAx
  rw [hx]
  exact ((A x).le_opNorm (f x)).trans
    (mul_le_mul_of_nonneg_right hAx (norm_nonneg _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coefficientLpLinear (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ where
  toFun := coefficientLp A hA hAM
  map_add' f g := by
    ext1
    filter_upwards [coefficientLp_ae A hA hAM (f + g), coefficientLp_ae A hA hAM f,
      coefficientLp_ae A hA hAM g, Lp.coeFn_add f g,
      Lp.coeFn_add (coefficientLp A hA hAM f) (coefficientLp A hA hAM g)] with x hsum hf hg hadd hout
    simp only [hsum, hout, hf, hg, hadd, Pi.add_apply, map_add]
  map_smul' c f := by
    ext1
    filter_upwards [coefficientLp_ae A hA hAM (c • f), coefficientLp_ae A hA hAM f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (coefficientLp A hA hAM f)] with x hsmul hf hin hout
    simp only [hsmul, hout, hf, hin, Pi.smul_apply, map_smul, RingHom.id_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coefficientLpCLM (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  (coefficientLpLinear A hA hAM).mkContinuous M (norm_coefficientLp_le A hA hM hAM)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coefficientLpCLM_ae (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    coefficientLpCLM A hA hM hAM f =ᵐ[μ] fun x ↦ A x (f x) :=
  coefficientLp_ae A hA hAM f

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1132

noncomputable section WrapFile1133
noncomputable section
open MeasureTheory
namespace OAI.Analysis.PDE.Weak

variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fieldMultiplier_memLp (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (u : Lp E 2 μ) :
    MemLp (fun x ↦ A x (u x)) 2 μ := by
  apply (Lp.memLp u).of_le_mul
  · have hc : Continuous (fun p : (E →L[ℝ] F) × E ↦ p.1 p.2) := by fun_prop
    exact hc.comp_aestronglyMeasurable (hA.prodMk (Lp.aestronglyMeasurable u))
  · filter_upwards [hM] with x hx
    exact ((A x).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fieldMultiplier (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (u : Lp E 2 μ) : Lp F 2 μ :=
  (fieldMultiplier_memLp A hA hM u).toLp (fun x ↦ A x (u x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fieldMultiplier_ae (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (u : Lp E 2 μ) :
    fieldMultiplier A hA hM u =ᵐ[μ] fun x ↦ A x (u x) :=
  (fieldMultiplier_memLp A hA hM u).coeFn_toLp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_fieldMultiplier_le (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (u : Lp E 2 μ) :
    ‖fieldMultiplier A hA hM u‖ ≤ M * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [fieldMultiplier_ae A hA hM u, hM] with x hx hAx
  rw [hx]
  exact ((A x).le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_right hAx (norm_nonneg _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fieldMultiplierLinear (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ where
  toFun := fieldMultiplier A hA hM
  map_add' u w := by
    apply Lp.ext
    filter_upwards [fieldMultiplier_ae A hA hM (u + w), fieldMultiplier_ae A hA hM u,
      fieldMultiplier_ae A hA hM w, Lp.coeFn_add u w,
      Lp.coeFn_add (fieldMultiplier A hA hM u) (fieldMultiplier A hA hM w)]
      with x hsum hu hw hadd hout
    simp only [hsum, hout, hu, hw, hadd, Pi.add_apply, map_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [fieldMultiplier_ae A hA hM (c • u), fieldMultiplier_ae A hA hM u,
      Lp.coeFn_smul c u, Lp.coeFn_smul c (fieldMultiplier A hA hM u)]
      with x hsmul hu hin hout
    simp only [hsmul, hout, hu, hin, Pi.smul_apply, map_smul, RingHom.id_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fieldMultiplierCLM (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) : Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  (fieldMultiplierLinear A hA hM).mkContinuous M (norm_fieldMultiplier_le A hA hM)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fieldMultiplierCLM_ae (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (u : Lp E 2 μ) :
    fieldMultiplierCLM A hA hM u =ᵐ[μ] fun x ↦ A x (u x) :=
  fieldMultiplier_ae A hA hM u

end OAI.Analysis.PDE.Weak
end
end WrapFile1133

noncomputable section WrapFile1192
open MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coefficientEnergy (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ :=
  (((innerSL ℝ (E := Lp E 2 μ)).flip).comp (coefficientLpCLM A hA hM hAM)).flip

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coefficientEnergy_apply (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (g h : Lp E 2 μ) :
    coefficientEnergy A hA hM hAM g h = inner ℝ g (coefficientLpCLM A hA hM hAM h) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coefficientEnergy_eq_integral (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (g h : Lp E 2 μ) :
    coefficientEnergy A hA hM hAM g h = ∫ x, inner ℝ (g x) (A x (h x)) ∂μ := by
  rw [coefficientEnergy_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coefficientLpCLM_ae A hA hM hAM h] with x hx
  rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_coefficient_pairing (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (g h : Lp E 2 μ) :
    Integrable (fun x ↦ inner ℝ (g x) (A x (h x))) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) g (coefficientLpCLM A hA hM hAM h)).congr
  filter_upwards [coefficientLpCLM_ae A hA hM hAM h] with x hx
  rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_coefficientEnergy_apply_le (A : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) {M : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (g h : Lp E 2 μ) :
    ‖coefficientEnergy A hA hM hAM g h‖ ≤ M * ‖g‖ * ‖h‖ := by
  rw [coefficientEnergy_apply]
  calc
    _ ≤ ‖g‖ * ‖coefficientLpCLM A hA hM hAM h‖ := norm_inner_le_norm _ _
    _ ≤ ‖g‖ * (M * ‖h‖) := mul_le_mul_of_nonneg_left
      (norm_coefficientLp_le A hA hM hAM h) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coefficientEnergy_lower_bound (A : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M)
    (hell : ∀ᵐ x ∂μ, ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (g : Lp E 2 μ) : lam * ‖g‖ ^ 2 ≤ coefficientEnergy A hA hM hAM g g := by
  rw [coefficientEnergy_eq_integral]
  calc
    lam * ‖g‖ ^ 2 = ∫ x, lam * inner ℝ (g x) (g x) ∂μ := by
      rw [integral_const_mul, ← L2.inner_def, real_inner_self_eq_norm_sq]
    _ ≤ ∫ x, inner ℝ (g x) (A x (g x)) ∂μ := by
      apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) g g).const_mul lam)
        (integrable_coefficient_pairing A hA hM hAM g g)
      filter_upwards [hell] with x hx
      simpa only [real_inner_self_eq_norm_sq] using hx (g x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coefficientEnergy_isCoercive (A : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂μ, ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) :
    IsCoercive (coefficientEnergy A hA hM hAM) := by
  refine ⟨lam, hlam, ?_⟩
  intro g
  simpa only [pow_two, mul_assoc] using
    coefficientEnergy_lower_bound A hA hM hAM hell g

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1192

noncomputable section WrapFile1233
open Set MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def identityExtendCoefficient (Ω : Set X) (A : X → E →L[ℝ] E) : X → E →L[ℝ] E := by
  classical
  exact Ω.piecewise A (fun _ ↦ ContinuousLinearMap.id ℝ E)

omit [MeasurableSpace X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem identityExtendCoefficient_of_mem (Ω : Set X) (A : X → E →L[ℝ] E)
    {x : X} (hx : x ∈ Ω) : identityExtendCoefficient Ω A x = A x := by
  classical
  simp [identityExtendCoefficient, hx]

omit [MeasurableSpace X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem identityExtendCoefficient_of_not_mem (Ω : Set X) (A : X → E →L[ℝ] E)
    {x : X} (hx : x ∉ Ω) :
    identityExtendCoefficient Ω A x = ContinuousLinearMap.id ℝ E := by
  classical
  simp [identityExtendCoefficient, hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem identityExtendCoefficient_measurable (Ω : Set X) (hΩ : MeasurableSet Ω)
    (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A (μ.restrict Ω)) :
    AEStronglyMeasurable (identityExtendCoefficient Ω A) μ := by
  classical
  exact hA.piecewise hΩ.nullMeasurableSet aestronglyMeasurable_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem identityExtendCoefficient_bound (Ω : Set X) (A : X → E →L[ℝ] E)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, x ∈ Ω → ‖A x‖ ≤ M) :
    ∀ᵐ x ∂μ, ‖identityExtendCoefficient Ω A x‖ ≤ max M 1 := by
  filter_upwards [hAM] with x hx
  by_cases hmem : x ∈ Ω
  · rw [identityExtendCoefficient_of_mem Ω A hmem]
    exact (hx hmem).trans (le_max_left _ _)
  · rw [identityExtendCoefficient_of_not_mem Ω A hmem]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem identityExtendCoefficient_elliptic (Ω : Set X) (A : X → E →L[ℝ] E)
    {lam : ℝ} (hell : ∀ᵐ x ∂μ, x ∈ Ω → ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) :
    ∀ᵐ x ∂μ, ∀ v : E,
      min lam 1 * ‖v‖ ^ 2 ≤ inner ℝ v (identityExtendCoefficient Ω A x v) := by
  filter_upwards [hell] with x hx
  intro v
  by_cases hmem : x ∈ Ω
  · rw [identityExtendCoefficient_of_mem Ω A hmem]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hx hmem v)
  · rw [identityExtendCoefficient_of_not_mem Ω A hmem]
    simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul] using
      mul_le_mul_of_nonneg_right (min_le_right lam 1) (sq_nonneg ‖v‖)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1233

noncomputable section WrapFile0000
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped RealInnerProductSpace ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasLineDerivAt_euclidean_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ v : E) (hξ : ξ ≠ 0) :
    HasLineDerivAt ℝ (fun y : E => ‖y‖) (⟪ξ, v⟫ / ‖ξ‖) ξ v := by
  have hline : HasDerivAt (fun t : ℝ => ξ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hnorm := hline.norm_sq
  have hsqrt := hnorm.sqrt (by simp [hξ])
  change HasDerivAt (fun t : ℝ => ‖ξ + t • v‖) _ 0
  convert hsqrt using 1
  · ext t
    simp
  · simp
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def euclideanWavePhase {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : E) (T : ℝ) (ξ : E) : ℝ :=
  ⟪X, ξ⟫ - T * ‖ξ‖

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasLineDerivAt_euclideanWavePhase {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X ξ v : E) (T : ℝ) (hξ : ξ ≠ 0) :
    HasLineDerivAt ℝ (euclideanWavePhase X T)
      (⟪X, v⟫ - T * (⟪ξ, v⟫ / ‖ξ‖)) ξ v := by
  have hline : HasDerivAt (fun t : ℝ => ξ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hi := (innerSL ℝ X).hasFDerivAt.comp_hasDerivAt 0 hline
  have hn := hasLineDerivAt_euclidean_norm ξ v hξ
  change HasDerivAt (fun t : ℝ => ‖ξ + t • v‖) _ 0 at hn
  change HasDerivAt (fun t : ℝ => ⟪X, ξ + t • v⟫ - T * ‖ξ + t • v‖) _ 0
  exact hi.sub (hn.const_mul T)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclideanWavePhase_slope_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X ξ v : E) {T : ℝ} (hξ : ξ ≠ 0)
    (hv : ‖v‖ = 1) (halign : ⟪X, v⟫ = ‖X‖)
    (hT₀ : 0 ≤ T) (hT₁ : T ≤ 2) (hX : 3 ≤ ‖X‖) :
    ‖X‖ / 3 ≤ ⟪X, v⟫ - T * (⟪ξ, v⟫ / ‖ξ‖) := by
  have hξp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hinner : ⟪ξ, v⟫ ≤ ‖ξ‖ := by
    simpa only [hv, mul_one] using real_inner_le_norm ξ v
  have hdiv : ⟪ξ, v⟫ / ‖ξ‖ ≤ 1 := (div_le_one hξp).mpr hinner
  have hmul := mul_le_mul_of_nonneg_left hdiv hT₀
  rw [halign]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_off_cone_direction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : E) (hX : 3 ≤ ‖X‖) :
    ∃ v : E, ‖v‖ = 1 ∧ ⟪X, v⟫ = ‖X‖ ∧ ∀ (ξ : E) (T : ℝ), ξ ≠ 0 → 0 ≤ T → T ≤ 2 →
      ‖X‖ / 3 ≤ ⟪X, v⟫ - T * (⟪ξ, v⟫ / ‖ξ‖) := by
  have hx : 0 < ‖X‖ := by linarith
  let v : E := ‖X‖⁻¹ • X
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)]
    exact inv_mul_cancel₀ hx.ne'
  have ha : ⟪X, v⟫ = ‖X‖ := by
    simp only [v, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨v, hv, ha, ?_⟩
  intro ξ T hξ hT₀ hT₁
  exact euclideanWavePhase_slope_lower_bound X ξ v hξ hv ha hT₀ hT₁ hX

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) : ℂ :=
  Complex.exp (((φ x / h : ℝ) : ℂ) * Complex.I)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_oscillation {E : Type*} [TopologicalSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) (h : ℝ) : Continuous (oscillation φ h) := by
  unfold oscillation
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) :
    ‖oscillation φ h x‖ = 1 := by
  simp [oscillation, Complex.norm_exp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasLineDerivAt_oscillation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {d h : ℝ} {x v : E}
    (hφ : HasLineDerivAt ℝ φ d x v) :
    HasLineDerivAt ℝ (oscillation φ h)
      ((Complex.I / (h : ℂ)) * (d : ℂ) * oscillation φ h x) x v := by
  change HasDerivAt (fun t : ℝ => oscillation φ h (x + t • v)) _ 0
  change HasDerivAt (fun t : ℝ => φ (x + t • v)) d 0 at hφ
  convert ((hφ.div_const h).ofReal_comp.mul_const Complex.I).cexp using 1
  · ext t
    rfl
  · simp [oscillation, Complex.ofReal_div]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem oscillatory_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {b b' : E → ℂ} {h : ℝ} (hh : h ≠ 0) (v : E)
    (hφ : ∀ x ∈ tsupport b, HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ x, HasLineDerivAt ℝ b (b' x) x v)
    (hint : Integrable (fun x => oscillation φ h x * ((d x : ℂ) * b x)) μ)
    (hint' : Integrable (fun x => oscillation φ h x * b' x) μ)
    (hintb : Integrable (fun x => oscillation φ h x * b x) μ) :
    (∫ x, oscillation φ h x * ((d x : ℂ) * b x) ∂μ) =
      Complex.I * (h : ℂ) * ∫ x, oscillation φ h x * b' x ∂μ := by
  have hleft : Integrable
      (fun x => ((Complex.I / (h : ℂ)) * (d x : ℂ) * oscillation φ h x) * b x) μ := by
    convert hint.const_mul (Complex.I / (h : ℂ)) using 1
    ext x
    ring
  have hi := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) hleft hint' hintb
    (fun x hx => hasLineDerivAt_oscillation (hφ x hx)) (fun x _ => hb x)
  change (∫ x, oscillation φ h x * b' x ∂μ) =
    -(∫ x, ((Complex.I / (h : ℂ)) * (d x : ℂ) * oscillation φ h x) * b x ∂μ) at hi
  have hi' : (∫ x, oscillation φ h x * b' x ∂μ) =
      -(Complex.I / (h : ℂ) * ∫ x, oscillation φ h x * ((d x : ℂ) * b x) ∂μ) := by
    rw [← integral_const_mul]
    convert hi using 2
    congr 1
    ext x
    ring
  rw [hi']
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  field_simp
  simp [Complex.I_sq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem iterated_oscillatory_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a b : ℕ → E → ℂ} {h : ℝ} (hh : h ≠ 0) (v : E) (N : ℕ)
    (hφ : ∀ k < N, ∀ x ∈ tsupport (b k), HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ k < N, ∀ x, HasLineDerivAt ℝ (b k) (a (k + 1) x) x v)
    (ha : ∀ k < N, ∀ x, a k x = (d x : ℂ) * b k x)
    (hinta : ∀ k ≤ N, Integrable (fun x => oscillation φ h x * a k x) μ)
    (hintb : ∀ k < N, Integrable (fun x => oscillation φ h x * b k x) μ) :
    (∫ x, oscillation φ h x * a 0 x ∂μ) =
      (Complex.I * (h : ℂ)) ^ N * ∫ x, oscillation φ h x * a N x ∂μ := by
  have step (k : ℕ) (hk : k < N) :
      (∫ x, oscillation φ h x * a k x ∂μ) =
        Complex.I * (h : ℂ) * ∫ x, oscillation φ h x * a (k + 1) x ∂μ := by
    have hi := oscillatory_integration_by_parts hh v (hφ k hk) (hb k hk)
      (by simpa only [← ha k hk] using hinta k hk.le)
      (hinta (k + 1) hk) (hintb k hk)
    simpa only [← ha k hk] using hi
  have induction_step : ∀ k, k ≤ N →
      (∫ x, oscillation φ h x * a 0 x ∂μ) =
        (Complex.I * (h : ℂ)) ^ k * ∫ x, oscillation φ h x * a k x ∂μ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk), step k hk, pow_succ]
      ring
  exact induction_step N le_rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_integral_oscillation_mul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a b : ℕ → E → ℂ} {h : ℝ} (hh : 0 < h) (v : E) (N : ℕ)
    (hφ : ∀ k < N, ∀ x ∈ tsupport (b k), HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ k < N, ∀ x, HasLineDerivAt ℝ (b k) (a (k + 1) x) x v)
    (ha : ∀ k < N, ∀ x, a k x = (d x : ℂ) * b k x)
    (hinta : ∀ k ≤ N, Integrable (fun x => oscillation φ h x * a k x) μ)
    (hintb : ∀ k < N, Integrable (fun x => oscillation φ h x * b k x) μ) :
    ‖∫ x, oscillation φ h x * a 0 x ∂μ‖ ≤ h ^ N * ∫ x, ‖a N x‖ ∂μ := by
  rw [iterated_oscillatory_integration_by_parts hh.ne' v N hφ hb ha hinta hintb]
  simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hh]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le _)
  simpa only [norm_mul, norm_oscillation, one_mul] using
    norm_integral_le_integral_norm (fun x => oscillation φ h x * a N x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_wave_integral_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    (X v : E) (T : ℝ) {a b : ℕ → E → ℂ} {h : ℝ} (hh : 0 < h) (N : ℕ)
    (hsupp : ∀ k < N, (0 : E) ∉ tsupport (b k))
    (hb : ∀ k < N, ∀ ξ, HasLineDerivAt ℝ (b k) (a (k + 1) ξ) ξ v)
    (ha : ∀ k < N, ∀ ξ,
      a k ξ = ((⟪X, v⟫ - T * (⟪ξ, v⟫ / ‖ξ‖) : ℝ) : ℂ) * b k ξ)
    (hinta : ∀ k ≤ N, Integrable
      (fun ξ => oscillation (euclideanWavePhase X T) h ξ * a k ξ) μ)
    (hintb : ∀ k < N, Integrable
      (fun ξ => oscillation (euclideanWavePhase X T) h ξ * b k ξ) μ) :
    ‖∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a 0 ξ ∂μ‖ ≤
      h ^ N * ∫ ξ, ‖a N ξ‖ ∂μ := by
  apply norm_integral_oscillation_mul_le hh v N ?_ hb ha hinta hintb
  intro k hk ξ hξ
  apply hasLineDerivAt_euclideanWavePhase
  intro hzero
  apply hsupp k hk
  simpa only [hzero] using hξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_wave_integral_le_of_compactSupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    (X v : E) (T : ℝ) {a b : ℕ → E → ℂ} {h : ℝ} (hh : 0 < h) (N : ℕ)
    (hsupp : ∀ k < N, (0 : E) ∉ tsupport (b k))
    (hb : ∀ k < N, ∀ ξ, HasLineDerivAt ℝ (b k) (a (k + 1) ξ) ξ v)
    (ha : ∀ k < N, ∀ ξ,
      a k ξ = ((⟪X, v⟫ - T * (⟪ξ, v⟫ / ‖ξ‖) : ℝ) : ℂ) * b k ξ)
    (hca : ∀ k ≤ N, Continuous (a k)) (hsa : ∀ k ≤ N, HasCompactSupport (a k))
    (hcb : ∀ k < N, Continuous (b k)) (hsb : ∀ k < N, HasCompactSupport (b k)) :
    ‖∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a 0 ξ ∂μ‖ ≤
      h ^ N * ∫ ξ, ‖a N ξ‖ ∂μ := by
  have hc : Continuous (oscillation (euclideanWavePhase X T) h) := by
    apply continuous_oscillation
    unfold euclideanWavePhase
    fun_prop
  apply norm_wave_integral_le X v T hh N hsupp hb ha
  · intro k hk
    exact (hc.mul (hca k hk)).integrable_of_hasCompactSupport (hsa k hk).mul_left
  · intro k hk
    exact (hc.mul (hcb k hk)).integrable_of_hasCompactSupport (hsb k hk).mul_left

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def quotientAmplitude {E : Type*} (d : E → ℂ) (a : E → ℂ) : E → ℂ :=
  fun ξ => a ξ / d ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_quotientAmplitude_subset {E : Type*} [TopologicalSpace E]
    (d a : E → ℂ) : tsupport (quotientAmplitude d a) ⊆ tsupport a := by
  unfold quotientAmplitude
  simp_rw [div_eq_mul_inv]
  exact tsupport_mul_subset_left

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_quotientAmplitude {E : Type*} [TopologicalSpace E]
    (d : E → ℂ) {a : E → ℂ} (ha : HasCompactSupport a) :
    HasCompactSupport (quotientAmplitude d a) :=
  ha.of_isClosed_subset (isClosed_tsupport _) (tsupport_quotientAmplitude_subset d a)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_quotientAmplitude {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d a : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hd : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ d ξ) (hd₀ : ∀ ξ, d ξ ≠ 0) :
    ContDiff ℝ ∞ (quotientAmplitude d a) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have hz : (0 : E) ∉ tsupport (quotientAmplitude d a) :=
      fun h => hzero (tsupport_quotientAmplitude_subset d a h)
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hz)
  · unfold quotientAmplitude
    simp_rw [div_eq_mul_inv]
    exact ha.contDiffAt.mul ((hd ξ hξ).inv (hd₀ ξ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def differentiateAmplitude {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : E → ℂ) (v : E) (a : E → ℂ) : E → ℂ :=
  fun ξ => fderiv ℝ (quotientAmplitude d a) ξ v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiateAmplitude_regular {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d a : E → ℂ} (v : E)
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a)
    (hd : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ d ξ) (hd₀ : ∀ ξ, d ξ ≠ 0) :
    ContDiff ℝ ∞ (differentiateAmplitude d v a) ∧
      (0 : E) ∉ tsupport (differentiateAmplitude d v a) ∧
      HasCompactSupport (differentiateAmplitude d v a) := by
  have hq := contDiff_quotientAmplitude ha hzero hd hd₀
  have ht : tsupport (differentiateAmplitude d v a) ⊆ tsupport a :=
    (tsupport_fderiv_apply_subset ℝ v).trans (tsupport_quotientAmplitude_subset d a)
  refine ⟨?_, fun hz => hzero (ht hz), ?_⟩
  · exact (hq.fderiv_right (by simp)).clm_apply contDiff_const
  · exact (hasCompactSupport_quotientAmplitude d hs).fderiv_apply ℝ v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def iteratedAmplitude {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : E → ℂ) (v : E) (a : E → ℂ) : ℕ → E → ℂ
  | 0 => a
  | k + 1 => differentiateAmplitude d v (iteratedAmplitude d v a k)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem iteratedAmplitude_regular {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d a : E → ℂ} (v : E)
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a) (hs : HasCompactSupport a)
    (hd : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ d ξ) (hd₀ : ∀ ξ, d ξ ≠ 0) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedAmplitude d v a k) ∧
      (0 : E) ∉ tsupport (iteratedAmplitude d v a k) ∧
      HasCompactSupport (iteratedAmplitude d v a k) := by
  induction k with
  | zero => exact ⟨ha, hzero, hs⟩
  | succ k ih => exact differentiateAmplitude_regular v ih.1 ih.2.1 ih.2.2 hd hd₀

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rapid_decay_of_nonstationary_phase
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a : E → ℂ} (v : E)
    (hφc : Continuous φ)
    (hφ : ∀ ξ ≠ 0, HasLineDerivAt ℝ φ (d ξ) ξ v)
    (hd : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ (fun ξ => (d ξ : ℂ)) ξ)
    (hd₀ : ∀ ξ, d ξ ≠ 0)
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a) (hs : HasCompactSupport a)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h →
      ‖∫ ξ, oscillation φ h ξ * a ξ ∂μ‖ ≤ h ^ N * C := by
  let A := iteratedAmplitude (fun ξ => (d ξ : ℂ)) v a
  let B := fun k => quotientAmplitude (fun ξ => (d ξ : ℂ)) (A k)
  have hdn : ∀ ξ, (d ξ : ℂ) ≠ 0 := by intro ξ; exact_mod_cast hd₀ ξ
  have hA (k : ℕ) := iteratedAmplitude_regular v ha hzero hs hd hdn k
  have hBc (k : ℕ) : ContDiff ℝ ∞ (B k) :=
    contDiff_quotientAmplitude (hA k).1 (hA k).2.1 hd hdn
  have hBs (k : ℕ) : HasCompactSupport (B k) :=
    hasCompactSupport_quotientAmplitude _ (hA k).2.2
  refine ⟨∫ ξ, ‖A N ξ‖ ∂μ, integral_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro h hh
  apply norm_integral_oscillation_mul_le (a := A) (b := B) hh v N
  · intro k _ ξ hξ
    apply hφ ξ
    intro hz
    have hξA := tsupport_quotientAmplitude_subset (fun ξ => (d ξ : ℂ)) (A k) hξ
    exact (hA k).2.1 (hz ▸ hξA)
  · intro k _ ξ
    exact ((hBc k).differentiable (by simp) ξ).hasFDerivAt.hasLineDerivAt v
  · intro k _ ξ
    dsimp [B, quotientAmplitude]
    field_simp [hdn ξ]
  · intro k _
    exact ((continuous_oscillation hφc h).mul (hA k).1.continuous).integrable_of_hasCompactSupport
      (hA k).2.2.mul_left
  · intro k _
    exact ((continuous_oscillation hφc h).mul (hBc k).continuous).integrable_of_hasCompactSupport
      (hBs k).mul_left

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rapid_decay_euclidean_wave_off_cone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    (X : E) (T : ℝ) {a : E → ℂ}
    (hX : 3 ≤ ‖X‖) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 2)
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a) (hs : HasCompactSupport a)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h →
      ‖∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ‖ ≤ h ^ N * C := by
  obtain ⟨v, hv, halign, hbound⟩ := exists_off_cone_direction X hX
  let d : E → ℝ := fun ξ => ⟪X, v⟫ - T * (⟪ξ, v⟫ / ‖ξ‖)
  have hd₀ : ∀ ξ, d ξ ≠ 0 := by
    intro ξ
    apply ne_of_gt
    by_cases hξ : ξ = 0
    · subst ξ
      simp only [d, inner_zero_left, norm_zero, div_zero, mul_zero, sub_zero, halign]
      linarith
    · have hb := hbound ξ T hξ hT₀ hT₁
      dsimp [d]
      linarith
  apply rapid_decay_of_nonstationary_phase (d := d) v ?_ ?_ ?_ hd₀ ha hzero hs N
  · unfold euclideanWavePhase
    fun_prop
  · intro ξ hξ
    exact hasLineDerivAt_euclideanWavePhase X ξ v T hξ
  · intro ξ hξ
    have hn : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) ξ := contDiffAt_norm ℝ hξ
    have hi : ContDiffAt ℝ ∞ (fun y : E => ⟪y, v⟫) ξ := by
      simpa only [coe_innerSL_apply, real_inner_comm] using (innerSL ℝ v).contDiff.contDiffAt
    have hreal : ContDiffAt ℝ ∞ d ξ :=
      contDiffAt_const.sub (contDiffAt_const.mul (hi.div hn (norm_ne_zero_iff.mpr hξ)))
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hreal

end OAI.Analysis.Fourier.WavePackets
end WrapFile0000

noncomputable section WrapFile0001
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped RealInnerProductSpace ContDiff

section JointAmplitudes

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def jointAmplitudeStep (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) (q : P × E) : ℂ :=
  fderiv ℝ (quotientAmplitude d a) q (0, v q.1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_jointAmplitudeStep_subset (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : tsupport (jointAmplitudeStep d v a) ⊆ tsupport a := by
  apply (show tsupport (jointAmplitudeStep d v a) ⊆ tsupport (quotientAmplitude d a) from ?_).trans
    (tsupport_quotientAmplitude_subset d a)
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro q hq
  by_contra h
  have hz := fderiv_of_notMem_tsupport ℝ h
  exact hq (by simp [jointAmplitudeStep, hz])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem joint_quotient_contDiffOn {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ))
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) :
    ContDiffOn ℝ ∞ (quotientAmplitude d a) (U ×ˢ Set.univ) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  by_cases hqs : q.2 ∈ S
  · have haq : ContDiffAt ℝ ∞ a q := ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds hq)
    unfold quotientAmplitude
    simp_rw [div_eq_mul_inv]
    exact haq.mul ((hd q ⟨hq.1, hqs⟩).inv (hd₀ q ⟨hq.1, hqs⟩))
  · have hqz : q ∉ tsupport (quotientAmplitude d a) := by
      intro h
      exact hqs (hs (tsupport_quotientAmplitude_subset d a h)).2
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hqz)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem jointAmplitudeStep_contDiffOn {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ} {v : P → E}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) :
    ContDiffOn ℝ ∞ (jointAmplitudeStep d v a) (U ×ˢ Set.univ) := by
  have hq := joint_quotient_contDiffOn hU ha hs hd hd₀
  apply (hq.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).clm_apply
  exact (contDiff_const.prodMk (hv.comp contDiff_fst)).contDiffOn

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def jointAmplitude (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : ℕ → P × E → ℂ
  | 0 => a
  | k + 1 => jointAmplitudeStep d v (jointAmplitude d v a k)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem jointAmplitude_regular {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ} {v : P → E}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) (k : ℕ) :
    ContDiffOn ℝ ∞ (jointAmplitude d v a k) (U ×ˢ Set.univ) ∧
      tsupport (jointAmplitude d v a k) ⊆ Set.univ ×ˢ S := by
  induction k with
  | zero => exact ⟨ha, hs⟩
  | succ k ih =>
    exact ⟨jointAmplitudeStep_contDiffOn hU ih.1 hv ih.2 hd hd₀,
      (tsupport_jointAmplitudeStep_subset d v _).trans ih.2⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_slice {U : Set P} (hU : IsOpen U) {a : P × E → ℂ}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) {p : P} (hp : p ∈ U) :
    ContDiff ℝ ∞ (fun ξ => a (p, ξ)) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  exact (ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).comp ξ
    (contDiffAt_const.prodMk contDiffAt_id)

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_slice_subset {S : Set E} (hS : IsClosed S) {a : P × E → ℂ}
    (ha : tsupport a ⊆ Set.univ ×ˢ S) (p : P) :
    tsupport (fun ξ => a (p, ξ)) ⊆ S := by
  apply closure_minimal ?_ hS
  intro ξ hξ
  exact (ha (subset_tsupport _ hξ)).2

end JointAmplitudes

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_norm_le_of_compact_support_bound
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {S : Set E} (hS : IsCompact S)
    {f : E → ℂ} (hf : Function.support f ⊆ S) {C : ℝ}
    (hC : ∀ ξ ∈ S, ‖f ξ‖ ≤ C) : (∫ ξ, ‖f ξ‖ ∂μ) ≤ C * μ.real S := by
  have heq : (∫ ξ, ‖f ξ‖ ∂μ) = ∫ ξ in S, ‖f ξ‖ ∂μ := by
    rw [← integral_indicator hS.measurableSet]
    congr 1
    ext ξ
    by_cases hξ : ξ ∈ S
    · simp [hξ]
    · have hz : f ξ = 0 := by
        by_contra hn
        exact hξ (hf hn)
      simp [hξ, hz]
  rw [heq]
  have hb := norm_setIntegral_le_of_norm_le_const_ae' (μ := μ) (s := S) (f := fun ξ => ‖f ξ‖)
    hS.measure_lt_top (Filter.Eventually.of_forall fun ξ hξ => by simpa using hC ξ hξ)
  have hn : 0 ≤ ∫ ξ in S, ‖f ξ‖ ∂μ := integral_nonneg (fun ξ => norm_nonneg (f ξ))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_rapid_decay_of_nonstationary_phase
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {U K : Set P} {S : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hS : IsCompact S) {φ : P → E → ℝ} {d : P × E → ℝ} {v : P → E} {a : E → ℂ}
    (hφc : ∀ p ∈ U, Continuous (φ p)) (hv : ContDiff ℝ ∞ v)
    (hφ : ∀ p ∈ U, ∀ ξ ∈ S, HasLineDerivAt ℝ (φ p) (d (p, ξ)) ξ (v p))
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ (fun q => (d q : ℂ)) q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0)
    (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ h : ℝ, 0 < h →
      ‖∫ ξ, oscillation (φ p) h ξ * a ξ ∂μ‖ ≤ h ^ N * C := by
  let A := jointAmplitude (fun q => (d q : ℂ)) v (fun q : P × E => a q.2)
  let B := fun k => quotientAmplitude (fun q => (d q : ℂ)) (A k)
  have hdn : ∀ q ∈ U ×ˢ S, (d q : ℂ) ≠ 0 := by
    intro q hq
    exact_mod_cast hd₀ q hq
  have hstart : tsupport (fun q : P × E => a q.2) ⊆ Set.univ ×ˢ S := by
    intro q hq
    exact ⟨trivial, hs (tsupport_comp_subset_preimage a continuous_snd hq)⟩
  have hA (k : ℕ) : ContDiffOn ℝ ∞ (A k) (U ×ˢ Set.univ) ∧
      tsupport (A k) ⊆ Set.univ ×ˢ S :=
    jointAmplitude_regular hU (ha.comp contDiff_snd).contDiffOn hv hstart hd hdn k
  have hB (k : ℕ) : ContDiffOn ℝ ∞ (B k) (U ×ˢ Set.univ) ∧
      tsupport (B k) ⊆ Set.univ ×ˢ S :=
    ⟨joint_quotient_contDiffOn hU (hA k).1 (hA k).2 hd hdn,
      (tsupport_quotientAmplitude_subset _ _).trans (hA k).2⟩
  have hcont : ContinuousOn (A N) (K ×ˢ S) :=
    (hA N).1.continuousOn.mono (fun q hq => ⟨hKU hq.1, trivial⟩)
  obtain ⟨C, hCp, hC⟩ := ((hK.prod hS).image_of_continuousOn hcont).isBounded.exists_pos_norm_le
  refine ⟨C * μ.real S, mul_nonneg hCp.le ENNReal.toReal_nonneg, ?_⟩
  intro p hp h hh
  have hpU := hKU hp
  have hslice (k : ℕ) : tsupport (fun ξ => A k (p, ξ)) ⊆ S :=
    tsupport_slice_subset hS.isClosed (hA k).2 p
  have hbslice (k : ℕ) : tsupport (fun ξ => B k (p, ξ)) ⊆ S :=
    tsupport_slice_subset hS.isClosed (hB k).2 p
  have hdecay : ‖∫ ξ, oscillation (φ p) h ξ * a ξ ∂μ‖ ≤
      h ^ N * ∫ ξ, ‖A N (p, ξ)‖ ∂μ := by
    apply norm_integral_oscillation_mul_le (a := fun k ξ => A k (p, ξ))
      (b := fun k ξ => B k (p, ξ)) (d := fun ξ => d (p, ξ)) hh (v p) N
    · intro k _ ξ hξ
      exact hφ p hpU ξ (hbslice k hξ)
    · intro k _ ξ
      have hdiff := ((hB k).1.contDiffAt
        ((hU.prod isOpen_univ).mem_nhds (show (p, ξ) ∈ U ×ˢ Set.univ from ⟨hpU, trivial⟩))).differentiableAt (by simp)
      simpa [HasLineDerivAt, A, jointAmplitude, jointAmplitudeStep] using
        hdiff.hasFDerivAt.hasLineDerivAt (0, v p)
    · intro k _ ξ
      dsimp [B, quotientAmplitude]
      by_cases hξ : ξ ∈ S
      · field_simp [hdn (p, ξ) ⟨hpU, hξ⟩]
      · have hz : A k (p, ξ) = 0 := image_eq_zero_of_notMem_tsupport
          (fun hmem => hξ ((hA k).2 hmem).2)
        simp [hz]
    · intro k _
      have hsa : HasCompactSupport (fun ξ => A k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hslice k)
      exact ((continuous_oscillation (hφc p hpU) h).mul
        (contDiff_slice hU (hA k).1 hpU).continuous).integrable_of_hasCompactSupport
        hsa.mul_left
    · intro k _
      have hsb : HasCompactSupport (fun ξ => B k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hbslice k)
      exact ((continuous_oscillation (hφc p hpU) h).mul
        (contDiff_slice hU (hB k).1 hpU).continuous).integrable_of_hasCompactSupport
        hsb.mul_left
  apply hdecay.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le N)
  apply integral_norm_le_of_compact_support_bound hS
    (subset_trans (subset_tsupport _) (hslice N))
  intro ξ hξ
  exact hC _ ⟨(p, ξ), ⟨hp, hξ⟩, rfl⟩

section WaveParameters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def waveParameterDomain : Set (E × ℝ) :=
  {p | (3 : ℝ) / 4 < ‖p.1‖ ∧ |p.2| < (7 : ℝ) / 10}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def waveParameterCompact : Set (E × ℝ) :=
  Metric.sphere 0 1 ×ˢ Set.Icc 0 ((2 : ℝ) / 3)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def jointWaveSlope (q : (E × ℝ) × E) : ℝ :=
  ‖q.1.1‖ ^ 2 - q.1.2 * (⟪q.2, q.1.1⟫ / ‖q.2‖)

omit [InnerProductSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_waveParameterDomain : IsOpen (waveParameterDomain (E := E)) := by
  change IsOpen ({p : E × ℝ | (3 : ℝ) / 4 < ‖p.1‖} ∩ {p : E × ℝ | |p.2| < (7 : ℝ) / 10})
  apply IsOpen.inter
  exact isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
  exact isOpen_lt (continuous_abs.comp continuous_snd) continuous_const

omit [InnerProductSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveParameterCompact_subset_domain :
    waveParameterCompact (E := E) ⊆ waveParameterDomain := by
  intro p hp
  have hn : ‖p.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp.1
  change (3 : ℝ) / 4 < ‖p.1‖ ∧ |p.2| < (7 : ℝ) / 10
  rw [hn, abs_of_nonneg hp.2.1]
  constructor <;> linarith [hp.2.2]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem jointWaveSlope_pos {p : E × ℝ} (hp : p ∈ waveParameterDomain) (ξ : E) :
    0 < jointWaveSlope (p, ξ) := by
  have hr : |⟪ξ, p.1⟫ / ‖ξ‖| ≤ ‖p.1‖ := by
    by_cases hz : ξ = 0
    · simp [hz]
    · rw [abs_div, abs_of_pos (norm_pos_iff.mpr hz)]
      apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
      simpa only [mul_comm] using abs_real_inner_le_norm ξ p.1
  have hm := mul_le_mul_of_nonneg_left hr (abs_nonneg p.2)
  have ht : p.2 * (⟪ξ, p.1⟫ / ‖ξ‖) ≤ |p.2| * ‖p.1‖ := by
    calc
      _ ≤ |p.2 * (⟪ξ, p.1⟫ / ‖ξ‖)| := le_abs_self _
      _ ≤ _ := by simpa only [abs_mul] using hm
  have hn : 0 < ‖p.1‖ := by have := hp.1; linarith
  have hd : |p.2| < ‖p.1‖ := by have := hp.1; have := hp.2; linarith
  have hprod := mul_lt_mul_of_pos_right hd hn
  dsimp [jointWaveSlope]
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem jointWaveSlope_contDiffAt {q : (E × ℝ) × E} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => (jointWaveSlope q : ℂ)) q := by
  have hw : ContDiffAt ℝ ∞ (fun q : (E × ℝ) × E => q.1.1) q := contDiffAt_fst.fst
  have ht : ContDiffAt ℝ ∞ (fun q : (E × ℝ) × E => q.1.2) q := contDiffAt_fst.snd
  have hξ : ContDiffAt ℝ ∞ (fun q : (E × ℝ) × E => q.2) q := contDiffAt_snd
  have hn := (contDiffAt_norm ℝ hq).comp q hξ
  have hs : ContDiffAt ℝ ∞ jointWaveSlope q :=
    (hw.norm_sq ℝ).sub (ht.mul ((hξ.inner ℝ hw).div hn (norm_ne_zero_iff.mpr hq)))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp q hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_normalized_wave_decay [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (omega : E) (t : ℝ), ‖omega‖ = 1 → 0 ≤ t → t ≤ (2 : ℝ) / 3 →
      ∀ h : ℝ, 0 < h →
        ‖∫ ξ, oscillation (euclideanWavePhase omega t) h ξ * a ξ ∂μ‖ ≤ h ^ N * C := by
  have hk : IsCompact (waveParameterCompact (E := E)) :=
    (isCompact_sphere 0 1).prod isCompact_Icc
  obtain ⟨C, hC, hb⟩ := uniform_rapid_decay_of_nonstationary_phase
    (μ := μ) (φ := fun p => euclideanWavePhase p.1 p.2) (d := jointWaveSlope)
    (v := fun p : E × ℝ => p.1) isOpen_waveParameterDomain hk
    waveParameterCompact_subset_domain hs
    (by intro p _; unfold euclideanWavePhase; fun_prop) contDiff_fst
    (by
      intro p _ ξ hξ
      have hξ₀ : ξ ≠ 0 := by intro hz; exact hzero (hz ▸ hξ)
      simpa only [jointWaveSlope, real_inner_self_eq_norm_sq] using
        hasLineDerivAt_euclideanWavePhase p.1 ξ p.1 p.2 hξ₀)
    (by
      intro q hq
      apply jointWaveSlope_contDiffAt
      intro hz
      exact hzero (hz ▸ hq.2))
    (by intro q hq; exact (jointWaveSlope_pos hq.1 q.2).ne') ha (Set.Subset.refl _) N
  refine ⟨C, hC, ?_⟩
  intro omega t homega ht₀ ht₁ h hh
  apply hb (omega, t) ?_ h hh
  exact ⟨by simpa [Metric.mem_sphere, dist_zero_right] using homega, ht₀, ht₁⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_wave_integral_off_cone [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : E) (T h : ℝ), 3 ≤ ‖X‖ → 0 ≤ T → T ≤ 2 → 0 < h →
      ‖∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ‖ ≤ (h / ‖X‖) ^ N * C := by
  obtain ⟨C, hC, hb⟩ := uniform_normalized_wave_decay (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro X T h hX hT₀ hT₁ hh
  have hr : 0 < ‖X‖ := by linarith
  let omega : E := ‖X‖⁻¹ • X
  let t : ℝ := T / ‖X‖
  have homega : ‖omega‖ = 1 := by
    simp only [omega, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have ht₀ : 0 ≤ t := div_nonneg hT₀ hr.le
  have ht₁ : t ≤ (2 : ℝ) / 3 := by
    apply (div_le_iff₀ hr).mpr
    nlinarith
  have heq (ξ : E) : oscillation (euclideanWavePhase omega t) (h / ‖X‖) ξ =
      oscillation (euclideanWavePhase X T) h ξ := by
    have hp : euclideanWavePhase omega t ξ / (h / ‖X‖) = euclideanWavePhase X T ξ / h := by
      simp only [euclideanWavePhase, omega, t, real_inner_smul_left]
      field_simp
    simp only [oscillation, hp]
  simpa only [heq] using hb omega t homega ht₀ ht₁ (h / ‖X‖) (div_pos hh hr)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def semiclassicalWaveKernel [MeasurableSpace E]
    (μ : Measure E) (a : E → ℂ) (h T : ℝ) (X : E) : ℂ :=
  ((h : ℂ) ^ Module.finrank ℝ E)⁻¹ *
    ∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem semiclassicalWaveKernel_off_cone [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : E) (T h : ℝ), 3 ≤ ‖X‖ → 0 ≤ T → T ≤ 2 → 0 < h →
      ‖semiclassicalWaveKernel μ a h T X‖ ≤ C * h ^ N / (1 + ‖X‖) ^ N := by
  let n := Module.finrank ℝ E
  obtain ⟨C, hC, hb⟩ := uniform_wave_integral_off_cone (μ := μ) ha hzero hs (N + n)
  refine ⟨C * 2 ^ N, mul_nonneg hC (by positivity), ?_⟩
  intro X T h hX hT₀ hT₁ hh
  have hr : 0 < ‖X‖ := by linarith
  have hr₁ : 1 ≤ ‖X‖ := by linarith
  have hbase : 1 + ‖X‖ ≤ 2 * ‖X‖ := by linarith
  have hpowers : (1 + ‖X‖) ^ N ≤ 2 ^ N * ‖X‖ ^ (N + n) := by
    calc
      _ ≤ (2 * ‖X‖) ^ N := pow_le_pow_left₀ (by positivity) hbase N
      _ = 2 ^ N * ‖X‖ ^ N := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ (Nat.le_add_right N n)) (by positivity)
  calc
    ‖semiclassicalWaveKernel μ a h T X‖ =
        (h ^ n)⁻¹ * ‖∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ‖ := by
      simp only [semiclassicalWaveKernel, n, norm_mul, norm_inv, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    _ ≤ (h ^ n)⁻¹ * ((h / ‖X‖) ^ (N + n) * C) :=
      mul_le_mul_of_nonneg_left (hb X T h hX hT₀ hT₁ hh) (by positivity)
    _ = C * h ^ N / ‖X‖ ^ (N + n) := by
      rw [div_pow, pow_add h]
      field_simp
    _ ≤ C * 2 ^ N * h ^ N / (1 + ‖X‖) ^ N := by
      apply (div_le_div_iff₀ (pow_pos hr _) (by positivity)).mpr
      convert mul_le_mul_of_nonneg_left hpowers (mul_nonneg hC (pow_nonneg hh.le N)) using 1
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem semiclassicalWaveKernel_off_cone_rpow [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℝ) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : E) (T h : ℝ), 3 ≤ ‖X‖ → 1 ≤ T → T ≤ 2 →
      0 < h → h ≤ 1 → ‖semiclassicalWaveKernel μ a h T X‖ ≤
        C * h ^ N * (Real.sqrt (1 + ‖X‖ ^ 2)) ^ (-N) := by
  obtain ⟨C, hC, hb⟩ := semiclassicalWaveKernel_off_cone (μ := μ) ha hzero hs ⌈N⌉₊
  refine ⟨C, hC, ?_⟩
  intro X T h hX hT₀ hT₁ hh hh₁
  have hr : 0 < 1 + ‖X‖ := by positivity
  have hq : 0 < h / (1 + ‖X‖) := div_pos hh hr
  have hq₁ : h / (1 + ‖X‖) ≤ 1 := by
    apply (div_le_one hr).mpr
    linarith [norm_nonneg X]
  have hpower : (h / (1 + ‖X‖)) ^ ⌈N⌉₊ ≤ (h / (1 + ‖X‖)) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hq hq₁ (Nat.le_ceil N)
  have hsqrt : 0 < Real.sqrt (1 + ‖X‖ ^ 2) := by positivity
  have hsqrtle : Real.sqrt (1 + ‖X‖ ^ 2) ≤ 1 + ‖X‖ := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [norm_nonneg X]
  calc
    ‖semiclassicalWaveKernel μ a h T X‖ ≤ C * h ^ ⌈N⌉₊ / (1 + ‖X‖) ^ ⌈N⌉₊ :=
      hb X T h hX (by linarith) hT₁ hh
    _ = C * (h / (1 + ‖X‖)) ^ ⌈N⌉₊ := by rw [div_pow]; ring
    _ ≤ C * (h / (1 + ‖X‖)) ^ N := mul_le_mul_of_nonneg_left hpower hC
    _ = C * h ^ N / (1 + ‖X‖) ^ N := by rw [Real.div_rpow hh.le hr.le]; ring
    _ ≤ C * h ^ N / (Real.sqrt (1 + ‖X‖ ^ 2)) ^ N :=
      div_le_div_of_nonneg_left (mul_nonneg hC (Real.rpow_nonneg hh.le _))
        (Real.rpow_pos_of_pos hsqrt _) (Real.rpow_le_rpow hsqrt.le hsqrtle hN.le)
    _ = C * h ^ N * (Real.sqrt (1 + ‖X‖ ^ 2)) ^ (-N) := by
      rw [Real.rpow_neg hsqrt.le, div_eq_mul_inv]

end WaveParameters

end OAI.Analysis.Fourier.WavePackets
end WrapFile0001

noncomputable section WrapFile0007
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_semiclassicalWaveKernel {a : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h T : ℝ) :
    Continuous (semiclassicalWaveKernel μ a h T) := by
  apply continuous_const.mul
  apply continuous_of_dominated
    (bound := fun ξ => ‖a ξ‖)
  · intro X
    apply Continuous.aestronglyMeasurable
    exact (continuous_oscillation (by unfold euclideanWavePhase; fun_prop) h).mul ha
  · intro X
    exact Filter.Eventually.of_forall fun ξ => by simp [norm_oscillation]
  · exact (ha.integrable_of_hasCompactSupport hs).norm
  · apply Filter.Eventually.of_forall
    intro ξ
    unfold oscillation euclideanWavePhase
    fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def waveTail (μ : Measure E) (a : E → ℂ) (h T : ℝ) : E → ℂ :=
  {X : E | 3 ≤ ‖X‖}.indicator (semiclassicalWaveKernel μ a h T)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem stronglyMeasurable_waveTail {a : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h T : ℝ) :
    StronglyMeasurable (waveTail μ a h T) := by
  apply (continuous_semiclassicalWaveKernel ha hs h T).stronglyMeasurable.indicator
  exact measurableSet_le measurable_const measurable_norm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveTail_uniform_majorant {a : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T h : ℝ), 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
      ∀ X, ‖waveTail μ a h T X‖ ≤
        C * h ^ N * (1 + ‖X‖) ^ (-(Module.finrank ℝ E + 1 : ℝ)) := by
  let d := Module.finrank ℝ E + 1
  obtain ⟨C, hC, hb⟩ := semiclassicalWaveKernel_off_cone (μ := μ) ha hzero hs (N + d)
  refine ⟨C, hC, ?_⟩
  intro T h hT₀ hT₁ hh hh₁ X
  by_cases hX : 3 ≤ ‖X‖
  · rw [waveTail, Set.indicator_of_mem (show X ∈ {X : E | 3 ≤ ‖X‖} from hX)]
    have hw : 1 ≤ 1 + ‖X‖ := by linarith [norm_nonneg X]
    have hp : h ^ (N + d) ≤ h ^ N := by
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hh.le N) (pow_le_one₀ hh.le hh₁)
    have hwp : (1 + ‖X‖) ^ d ≤ (1 + ‖X‖) ^ (N + d) :=
      pow_le_pow_right₀ hw (Nat.le_add_left d N)
    calc
      _ ≤ C * h ^ (N + d) / (1 + ‖X‖) ^ (N + d) := hb X T h hX hT₀ hT₁ hh
      _ ≤ C * h ^ N / (1 + ‖X‖) ^ d := by
        apply div_le_div₀ (mul_nonneg hC (pow_nonneg hh.le _))
          (mul_le_mul_of_nonneg_left hp hC) (by positivity) hwp
      _ = _ := by
        rw [Real.rpow_neg (by positivity), ← Nat.cast_one, ← Nat.cast_add,
          Real.rpow_natCast]
        rfl
  · simp only [waveTail, Set.indicator_of_notMem (show X ∉ {X : E | 3 ≤ ‖X‖} from hX), norm_zero]
    positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveTail_integrable_and_L1_bound {a : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T h : ℝ), 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
      Integrable (waveTail μ a h T) μ ∧
      (∫ X, ‖waveTail μ a h T X‖ ∂μ) ≤ C * h ^ N := by
  let w : E → ℝ := fun X => (1 + ‖X‖) ^ (-(Module.finrank ℝ E + 1 : ℝ))
  have hi : Integrable w μ := integrable_one_add_norm (by linarith)
  obtain ⟨C, hC, hb⟩ := waveTail_uniform_majorant (μ := μ) ha hzero hs N
  refine ⟨C * ∫ X, w X ∂μ, mul_nonneg hC (integral_nonneg fun X => by positivity), ?_⟩
  intro T h hT₀ hT₁ hh hh₁
  have hbound := hb T h hT₀ hT₁ hh hh₁
  have hint : Integrable (waveTail μ a h T) μ :=
    (hi.const_mul (C * h ^ N)).mono'
      (stronglyMeasurable_waveTail ha.continuous hs h T).aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ X, C * h ^ N * w X ∂μ := integral_mono hint.norm (hi.const_mul _) hbound
    _ = _ := by rw [integral_const_mul]; ring

end OAI.Analysis.Fourier.WavePackets
end WrapFile0007

noncomputable section WrapFile0008
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal NNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_rpow_le_mass_mul {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, f x ∂ν) ^ p ≤ ν Set.univ ^ (p - 1) * ∫⁻ x, f x ^ p ∂ν := by
  have hp₀ : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hi : 0 ≤ 1 / p := by positivity
  have hi₁ : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp₀).mpr hp
    linarith
  have hhold := ENNReal.lintegral_mul_norm_pow_le
    (μ := ν) (f := fun x => f x ^ p) (g := fun _ => 1)
    (hf.pow_const p).aemeasurable measurable_const.aemeasurable
    hi hi₁ (by ring)
  simp only [← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one,
    ENNReal.one_rpow, mul_one, lintegral_const] at hhold
  have hpow := ENNReal.rpow_le_rpow hhold hp₀.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at hpow
  have hi_id : 1 / p * p = 1 := by field_simp
  have hi_id' : (1 - 1 / p) * p = p - 1 := by field_simp
  simpa only [hi_id, hi_id', ENNReal.rpow_one, one_mul, mul_comm] using hpow

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_weighted_rpow_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {k f : α → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, k x * f x ∂ν) ^ p ≤
      (∫⁻ x, k x ∂ν) ^ (p - 1) * ∫⁻ x, k x * f x ^ p ∂ν := by
  have hb := lintegral_rpow_le_mass_mul (ν := ν.withDensity k) hf hp
  simpa only [lintegral_withDensity_eq_lintegral_mul _ hk hf,
    lintegral_withDensity_eq_lintegral_mul _ hk (hf.pow_const p),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Pi.mul_apply] using hb

section Convolution

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_convolution_rpow_le {k f : G → ℝ≥0∞}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, k y * f (x - y) ∂μ) ^ p ∂μ) ≤
      (∫⁻ y, k y ∂μ) ^ p * ∫⁻ x, f x ^ p ∂μ := by
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, k y * f (x - y) ^ p ∂μ) ∂μ := by
      apply lintegral_mono
      intro x
      exact lintegral_weighted_rpow_le hk (hf.comp (measurable_const.sub measurable_id)) hp
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ x, ∫⁻ y, k y * f (x - y) ^ p ∂μ ∂μ) := by
      apply lintegral_const_mul''
      fun_prop
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, ∫⁻ x, k y * f (x - y) ^ p ∂μ ∂μ) := by
      rw [lintegral_lintegral_swap (by fun_prop)]
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        ((∫⁻ y, k y ∂μ) * ∫⁻ x, f x ^ p ∂μ) := by
      congr 1
      have hid (y : G) : (∫⁻ x, k y * f (x - y) ^ p ∂μ) =
          k y * ∫⁻ x, f x ^ p ∂μ := by
        have hm : AEMeasurable (fun x : G => f (x - y) ^ p) μ := by fun_prop
        rw [lintegral_const_mul'' (k y) hm,
          lintegral_sub_right_eq_self (fun x => f x ^ p) y]
      simp_rw [hid]
      exact lintegral_mul_const'' _ hk.aemeasurable
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      calc
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1) * (∫⁻ y, k y ∂μ) ^ (1 : ℝ) := by
          rw [ENNReal.rpow_one]
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1 + 1) :=
          (ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp) zero_le_one).symm
        _ = _ := by congr 1; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def complexConvolution (k f : G → ℂ) (μ : Measure G) (x : G) : ℂ :=
  ∫ y, k y * f (x - y) ∂μ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem aestronglyMeasurable_complexConvolution {k f : G → ℂ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (complexConvolution k f μ) μ := by
  exact hk.convolution (ContinuousLinearMap.mul ℂ ℂ) hf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexConvolution_rpow_integral_le {k f : G → ℂ}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, ‖complexConvolution k f μ x‖ₑ ^ p ∂μ) ≤
      (∫⁻ y, ‖k y‖ₑ ∂μ) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  apply le_trans ?_ (lintegral_convolution_rpow_le hk.enorm hf.enorm hp)
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow ?_ (by linarith)
  simpa only [complexConvolution, enorm_mul] using
    enorm_integral_le_lintegral_enorm (fun y => k y * f (x - y))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_complexConvolution_le_of_measurable {k f : G → ℂ}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (complexConvolution k f μ) p μ ≤ eLpNorm k 1 μ * eLpNorm f p μ := by
  have hp₀ : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr₀ : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top
    (aestronglyMeasurable_complexConvolution hk.aestronglyMeasurable hf.aestronglyMeasurable),
    eLpNorm_one_eq_lintegral_enorm hk.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top hf.aestronglyMeasurable]
  have hb := ENNReal.rpow_le_rpow (complexConvolution_rpow_integral_le (μ := μ) hk hf hpr)
    (show 0 ≤ 1 / p.toReal by positivity)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p.toReal by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr₀.ne', ENNReal.rpow_one] using hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_complexConvolution_le {k f : G → ℂ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (complexConvolution k f μ) p μ ≤ eLpNorm k 1 μ * eLpNorm f p μ := by
  have heq : complexConvolution k f μ = complexConvolution (hk.mk k) (hf.mk f) μ :=
    convolution_congr (ContinuousLinearMap.mul ℂ ℂ) hk.ae_eq_mk hf.ae_eq_mk
  rw [heq, eLpNorm_congr_ae hk.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  exact eLpNorm_complexConvolution_le_of_measurable hk.stronglyMeasurable_mk.measurable
    hf.stronglyMeasurable_mk.measurable hp hp_top

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_complexConvolution {k f : G → ℂ}
    (hk : Integrable k μ) {p : ℝ≥0∞} (hf : MemLp f p μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    MemLp (complexConvolution k f μ) p μ := by
  exact (eLpNorm_complexConvolution_le hk.aestronglyMeasurable hf.aestronglyMeasurable hp hp_top).trans_lt
    (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hk) hf.eLpNorm_lt_top)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexConvolution_integrable_ae_of_measurable {k f : G → ℂ}
    (hkm : Measurable k) (hfm : Measurable f)
    (hk : Integrable k μ) {p : ℝ≥0∞} (hf : MemLp f p μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    ∀ᵐ x ∂μ, Integrable (fun y => k y * f (x - y)) μ := by
  have hp₀ : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr₀ : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  let F : G → ℝ≥0∞ := fun x => ∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ ∂μ
  have hFm : Measurable F := by dsimp [F]; fun_prop
  have hfinite : (∫⁻ x, F x ^ p.toReal ∂μ) < ∞ := by
    apply (lintegral_convolution_rpow_le hkm.enorm hfm.enorm hpr).trans_lt
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hpr₀.le
        (by simpa only [hasFiniteIntegral_iff_enorm] using hk.hasFiniteIntegral.ne))
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp₀ hp_top hf)
  filter_upwards [ae_lt_top (hFm.pow_const p.toReal) hfinite.ne] with x hx
  refine ⟨(hkm.mul (hfm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simpa only [enorm_mul] using (ENNReal.rpow_lt_top_iff_of_pos hpr₀).mp hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexConvolution_integrable_ae {k f : G → ℂ}
    (hk : Integrable k μ) {p : ℝ≥0∞} (hf : MemLp f p μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    ∀ᵐ x ∂μ, Integrable (fun y => k y * f (x - y)) μ := by
  let hkm := hk.aestronglyMeasurable
  let hfm := hf.aestronglyMeasurable
  have hki : Integrable (hkm.mk k) μ := hk.congr hkm.ae_eq_mk
  have hfi : MemLp (hfm.mk f) p μ := hf.ae_eq hfm.ae_eq_mk
  filter_upwards [complexConvolution_integrable_ae_of_measurable
    hkm.stronglyMeasurable_mk.measurable hfm.stronglyMeasurable_mk.measurable
    hki hfi hp hp_top] with x hx
  apply hx.congr
  filter_upwards [hkm.ae_eq_mk,
    hfm.ae_eq_mk.comp_tendsto
      (quasiMeasurePreserving_sub_left_of_right_invariant μ x).tendsto_ae] with y hy hz
  change f (x - y) = hfm.mk f (x - y) at hz
  simp only [hy, hz]

end Convolution

section WaveTail

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveTail_convolution_integrable_ae {a : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) {T h : ℝ}
    (hT₀ : 0 ≤ T) (hT₁ : T ≤ 2) (hh : 0 < h) (hh₁ : h ≤ 1)
    {f : E → ℂ} {p : ℝ≥0∞} (hf : MemLp f p μ) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    ∀ᵐ x ∂μ, Integrable (fun y => waveTail μ a h T y * f (x - y)) μ := by
  obtain ⟨C, hC, hb⟩ := waveTail_integrable_and_L1_bound (μ := μ) ha hzero hs 0
  exact complexConvolution_integrable_ae (hb T h hT₀ hT₁ hh hh₁).1 hf hp hp_top

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveTail_convolution_eLpNorm_bound {a : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T h : ℝ), 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
      ∀ (f : E → ℂ) (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ → MemLp f p μ →
        MemLp (complexConvolution (waveTail μ a h T) f μ) p μ ∧
        eLpNorm (complexConvolution (waveTail μ a h T) f μ) p μ ≤
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p μ := by
  obtain ⟨C, hC, hb⟩ := waveTail_integrable_and_L1_bound (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro T h hT₀ hT₁ hh hh₁ f p hp hp_top hf
  obtain ⟨hint, hnorm⟩ := hb T h hT₀ hT₁ hh hh₁
  refine ⟨memLp_complexConvolution hint hf hp hp_top, ?_⟩
  apply (eLpNorm_complexConvolution_le hint.aestronglyMeasurable
    hf.aestronglyMeasurable hp hp_top).trans
  apply mul_le_mul' ?_ le_rfl
  have heq := (memLp_one_iff_integrable.mpr hint).eLpNorm_eq_integral_rpow_norm
    one_ne_zero ENNReal.one_ne_top
  simp only [ENNReal.toReal_one, Real.rpow_one, inv_one] at heq
  rw [heq]
  exact ENNReal.ofReal_le_ofReal hnorm

end WaveTail

end OAI.Analysis.Fourier.WavePackets
end WrapFile0008

noncomputable section WrapFile1144
open Set
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {T H Y : Type*} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev GradientCompletion (g : T →ₗ[ℝ] H) := ↥g.range.topologicalClosure

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def testGradient (g : T →ₗ[ℝ] H) : T →ₗ[ℝ] GradientCompletion g :=
  g.codRestrict g.range.topologicalClosure
    (fun t ↦ g.range.le_topologicalClosure (LinearMap.mem_range_self g t))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem coe_testGradient (g : T →ₗ[ℝ] H) (t : T) :
    (testGradient g t : H) = g t := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem denseRange_testGradient (g : T →ₗ[ℝ] H) : DenseRange (testGradient g) := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  have hx : (x : H) ∈ closure (Set.range g) := x.property
  obtain ⟨y, ⟨t, rfl⟩, ht⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨t, ht⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def completedValue (g : T →ₗ[ℝ] H) (v : T →ₗ[ℝ] Y) :
    GradientCompletion g →L[ℝ] Y := v.extendOfNorm (testGradient g)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem completedValue_testGradient (g : T →ₗ[ℝ] H) (v : T →ₗ[ℝ] Y)
    {C : ℝ} (hC : ∀ t, ‖v t‖ ≤ C * ‖g t‖) (t : T) :
    completedValue g v (testGradient g t) = v t :=
  LinearMap.extendOfNorm_eq (denseRange_testGradient g) ⟨C, hC⟩ t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_completedValue_le (g : T →ₗ[ℝ] H) (v : T →ₗ[ℝ] Y)
    {C : ℝ} (hC : ∀ t, ‖v t‖ ≤ C * ‖g t‖) (u : GradientCompletion g) :
    ‖completedValue g v u‖ ≤ C * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_testGradient g) C hC u

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem completedValue_pairing (g : T →ₗ[ℝ] H) (v : T →ₗ[ℝ] Y)
    {C : ℝ} (hC : ∀ t, ‖v t‖ ≤ C * ‖g t‖)
    (A : Y →L[ℝ] ℝ) (B : H →L[ℝ] ℝ)
    (h : ∀ t, A (v t) = B (g t)) (u : GradientCompletion g) :
    A (completedValue g v u) = B (u : H) := by
  have heq := (denseRange_testGradient g).equalizer
    (A.continuous.comp (completedValue g v).continuous)
    (B.continuous.comp continuous_subtype_val)
    (funext fun t ↦ by
      simpa only [Function.comp_apply, completedValue_testGradient g v hC, coe_testGradient] using h t)
  exact congrFun heq u

end OAI.Analysis.PDE.Variational
end
end WrapFile1144

noncomputable section WrapFile0574
noncomputable section
namespace OAI.Analysis.PDE.Concentration

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem input_rpow_square (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (L ^ (-(d : ℝ) / 2)) ^ 2 = (L ^ d)⁻¹ := by
  rw [← Real.rpow_mul_natCast hL]
  rw [show -(d : ℝ) / 2 * (2 : ℕ) = -(d : ℝ) by norm_num]
  rw [Real.rpow_neg hL, Real.rpow_natCast]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem input_density_scaling (d : ℕ) {h L : ℝ} (hh : 0 < h) (hL : 0 < L) :
    (h * L) ^ (2 * (d + 1)) * ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) ^ 2 =
      h ^ 2 * L ^ (d + 2) := by
  rw [mul_pow, mul_pow, input_rpow_square d hL.le, inv_pow]
  rw [show 2 * (d + 1) = d * 2 + 2 by omega, pow_add, pow_add, pow_mul]
  rw [show d + 2 = d + 2 from rfl, pow_add]
  have hh' : h ^ d ≠ 0 := pow_ne_zero _ hh.ne'
  have hL' : L ^ d ≠ 0 := pow_ne_zero _ hL.ne'
  rw [pow_mul]
  field_simp

end OAI.Analysis.PDE.Concentration
end
end WrapFile0574
