import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.BinJointEventsDischarge
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EmpiricalRangeTransfer
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MovingLimit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeRieszPrimitiveExpansion
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleBigO
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszSecantBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszHingeBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogErrorAllCutoffs

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RationalBinSmooth.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology

theorem fixedScaleEvent_bin_equiv {J k l N n : ℕ}
    (hJ : 0 < J) (hk : 0 < k) (hkj : k < J) (hl : 0 < l) (hlj : l < J)
    (hN : 1 ≤ N) (hn : n < N) :
    (higherBinEvent J k (canonicalBinVector J (N : ℝ) n) ∧
      higherBinEvent J l (canonicalBinVector J (N : ℝ) (n+1))) ↔
      fixedScaleEvent ((k : ℝ)/J) ((l : ℝ)/J) N n := by
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases hn0 : n = 0
  · subst n
    simp only [Nat.zero_add,canonicalBinVector_zero,canonicalBinVector_one,higherBinEvent,Pi.zero_apply,
      implies_true,true_and]
    simp [fixedScaleEvent,Real.rpow_nonneg,Real.one_le_rpow hx (show 0 ≤ (l : ℝ)/J by positivity)]
  · have hn1 : 1 ≤ n := by omega
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn.le
    have hsN : (n+1 : ℕ) ≤ N := by omega
    rw [higherBinEvent_iff hJ hk,higherBinEvent_iff hJ hl]
    exact and_congr
      (maxPrimeFac_le_iff_higher_counts_zero hx hJ hkj.le hn1 hnN).symm
      (maxPrimeFac_le_iff_higher_counts_zero hx hJ hlj.le (by omega) (by exact_mod_cast hsN)).symm

theorem fixedDensity_common_denominator
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hM : PrimeReciprocalMertensInput) (hMP : PrimeProductMertensInput)
    (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    (hBill : FiniteBinDistributionInput)
    {J k l : ℕ} (hJ : 2 ≤ J) (hk : 0 < k) (hkj : k < J) (hl : 0 < l) (hlj : l < J) :
    Tendsto (fixedDensity ((k : ℝ)/J) ((l : ℝ)/J)) atTop
      (𝓝 (dickmanCDF ((k : ℝ)/J)*dickmanCDF ((l : ℝ)/J))) := by
  obtain ⟨ν,hν,hνone,hνmean,hCDF⟩ := hBill J hJ
  have hh := bin_joint_event_limit hMR hMRT hKMT hFord hSD hSW hM hMP hMC
    (by omega : 0 < J) ν hν hνone hνmean (higherBinEvent J k) (higherBinEvent J l)
  have hkCDF : (∑ r with higherBinEvent J k r, ν r) = dickmanCDF ((k : ℝ)/J) := by
    unfold higherBinEvent
    convert hCDF k hk hkj using 1
    congr 3
  have hlCDF : (∑ r with higherBinEvent J l r, ν r) = dickmanCDF ((l : ℝ)/J) := by
    unfold higherBinEvent
    convert hCDF l hl hlj using 1
    congr 3
  rw [hkCDF,hlCDF] at hh
  have hjoint : Tendsto (fun N : ℕ => (∑ n ∈ range N,
      if fixedScaleEvent ((k : ℝ)/J) ((l : ℝ)/J) N n then (1 : ℂ) else 0)/(N : ℂ)) atTop
      (𝓝 (((dickmanCDF ((k : ℝ)/J) : ℝ) : ℂ)*(dickmanCDF ((l : ℝ)/J) : ℂ))) := by
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    congr 1
    apply sum_congr rfl
    intro n hn
    simp only [fixedScaleEvent_bin_equiv (by omega : 0 < J) hk hkj hl hlj hN (mem_range.mp hn)]
  have he := empirical_limit_of_range_limit (fun N => fixedScaleEvent ((k : ℝ)/J) ((l : ℝ)/J) N) hjoint
  have hr := (Complex.continuous_re.tendsto _).comp he
  change Tendsto (fun N => (empiricalCount (fixedScaleEvent ((k : ℝ)/J) ((l : ℝ)/J) N) N : ℝ)/N)
    atTop (𝓝 (dickmanCDF ((k : ℝ)/J)*dickmanCDF ((l : ℝ)/J)))
  simpa only [Function.comp_def,← Complex.ofReal_natCast,← Complex.ofReal_div,
    ← Complex.ofReal_mul,Complex.ofReal_re] using hr

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RationalBinSmoothDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem fixedDensity_common_denominator_proved
    (hKMT : CharacterDistanceDivergence) (hFord : FordUpperSieveInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hM : PrimeReciprocalMertensInput) (hMP : PrimeProductMertensInput)
    (hMC : ∀ B M : ℕ, FiniteMcDiarmidInput (Fin M) (auxiliaryPrimes B).powerset)
    (hBill : FiniteBinDistributionInput)
    {J k l : ℕ} (hJ : 2 ≤ J) (hk : 0 < k) (hkj : k < J) (hl : 0 < l) (hlj : l < J) :
    Tendsto (fixedDensity ((k : ℝ)/J) ((l : ℝ)/J)) atTop
      (𝓝 (dickmanCDF ((k : ℝ)/J)*dickmanCDF ((l : ℝ)/J))) := by
  obtain ⟨ν,hν,hνone,hνmean,hCDF⟩ := hBill J hJ
  have hh := bin_joint_event_limit_proved hKMT hFord hSD hSW hM hMP hMC
    (by omega : 0 < J) ν hν hνone hνmean (higherBinEvent J k) (higherBinEvent J l)
  have hkCDF : (∑ r with higherBinEvent J k r, ν r) = dickmanCDF ((k : ℝ)/J) := by
    unfold higherBinEvent
    convert hCDF k hk hkj using 1
    congr 3
  have hlCDF : (∑ r with higherBinEvent J l r, ν r) = dickmanCDF ((l : ℝ)/J) := by
    unfold higherBinEvent
    convert hCDF l hl hlj using 1
    congr 3
  rw [hkCDF,hlCDF] at hh
  have hjoint : Tendsto (fun N : ℕ => (∑ n ∈ range N,
      if fixedScaleEvent ((k : ℝ)/J) ((l : ℝ)/J) N n then (1 : ℂ) else 0)/(N : ℂ)) atTop
      (𝓝 (((dickmanCDF ((k : ℝ)/J) : ℝ) : ℂ)*(dickmanCDF ((l : ℝ)/J) : ℂ))) := by
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    congr 1
    apply sum_congr rfl
    intro n hn
    simp only [fixedScaleEvent_bin_equiv (by omega : 0 < J) hk hkj hl hlj hN (mem_range.mp hn)]
  have he := empirical_limit_of_range_limit (fun N => fixedScaleEvent ((k : ℝ)/J) ((l : ℝ)/J) N) hjoint
  have hr := (Complex.continuous_re.tendsto _).comp he
  change Tendsto (fun N => (empiricalCount (fixedScaleEvent ((k : ℝ)/J) ((l : ℝ)/J) N) N : ℝ)/N)
    atTop (𝓝 (dickmanCDF ((k : ℝ)/J)*dickmanCDF ((l : ℝ)/J)))
  simpa only [Function.comp_def,← Complex.ofReal_natCast,← Complex.ofReal_div,
    ← Complex.ofReal_mul,Complex.ofReal_re] using hr

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeUnsmoothing.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Asymptotics Set
open scoped Topology

theorem squarefreeSummatory_derivative_approx {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ b : ℕ → ℝ, b 0 = squarefreeLeadingConstant z/2 ∧ 0 < b 0 ∧
      ∀ H : ℕ, (fun x : ℝ => squarefreeSummatory z x-
        rieszLogDerivative b z (2*H+2) x) =O[atTop]
          (fun x => x*(Real.log x)^(z-2-H)) := by
  obtain ⟨b,hb,hb0,hF⟩ := squarefreeRieszPrimitive_expansion hz hz1
  refine ⟨b,hb,hb0,fun H => ?_⟩
  let K := 2*H+2
  obtain ⟨C,hC,herr⟩ := isBigO_uniform_log_square (hF K)
  obtain ⟨M,hM,hsecond⟩ := rieszLogSecondDerivative_uniform_bound b z K
  apply IsBigO.of_bound (M+2*C)
  filter_upwards [herr,eventually_gt_atTop (4:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ))] with x he hx4 hlog
  have hx : 0 < x := by linarith
  have hl : 0 < Real.log x := by linarith
  let B : ℝ := (H:ℝ)+2
  let h : ℝ := x/(Real.log x)^B
  have hB : 1 ≤ B := by dsimp [B]; have := Nat.cast_nonneg (α := ℝ) H; linarith
  have hpow : 2 ≤ (Real.log x)^B := by
    have hp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log x) hB
    rw [Real.rpow_one] at hp
    exact hlog.trans hp
  have hh : 0 < h := by dsimp [h]; positivity
  have hhx : h ≤ x/2 := div_le_div_of_nonneg_left hx.le (by norm_num) hpow
  have hxminus : 0 < x-h := by linarith
  have hbetween (t : ℝ) (ht : t ∈ Icc (x-h) (x+h)) : t ∈ Icc (x/2) (2*x) := by
    constructor <;> linarith [ht.1,ht.2]
  have hfirst (t : ℝ) (ht : t ∈ Icc (x-h) (x+h)) :
      HasDerivAt (rieszLogPolynomial b z K) (rieszLogDerivative b z K t) t :=
    hasDerivAt_rieszLogPolynomial b z K (by linarith [ht.1])
  have hsecond' (t : ℝ) (ht : t ∈ Icc (x-h) (x+h)) :
      HasDerivAt (rieszLogDerivative b z K) (rieszLogSecondDerivative b z K t) t :=
    hasDerivAt_rieszLogDerivative b z K (by linarith [ht.1])
  have hbound (t : ℝ) (ht : t ∈ Icc (x-h) (x+h)) :
      |rieszLogSecondDerivative b z K t| ≤ M*(Real.log x)^(z-1) :=
    hsecond x t hx hlog (hbetween t ht)
  have hsMinus := secant_error_of_second_derivative
    (a := x-h) (b := x) (x := x) (M := M*(Real.log x)^(z-1))
    (by linarith) ⟨by linarith,le_rfl⟩ (by positivity)
    (fun t ht => hfirst t ⟨ht.1,by linarith [ht.2]⟩)
    (fun t ht => hsecond' t ⟨ht.1,by linarith [ht.2]⟩)
    (fun t ht => hbound t ⟨ht.1,by linarith [ht.2]⟩)
  have hsPlus := secant_error_of_second_derivative
    (a := x) (b := x+h) (x := x) (M := M*(Real.log x)^(z-1))
    (by linarith) ⟨le_rfl,by linarith⟩ (by positivity)
    (fun t ht => hfirst t ⟨by linarith [ht.1],ht.2⟩)
    (fun t ht => hsecond' t ⟨by linarith [ht.1],ht.2⟩)
    (fun t ht => hbound t ⟨by linarith [ht.1],ht.2⟩)
  rw [show x-(x-h) = h by ring] at hsMinus
  rw [show x+h-x = h by ring] at hsPlus
  have hdMinus := (squarefreeRieszPrimitive_difference hz.le hxminus (by linarith : x-h ≤ x)).2
  have hdPlus := (squarefreeRieszPrimitive_difference hz.le hx (by linarith : x ≤ x+h)).1
  rw [show x-(x-h) = h by ring] at hdMinus
  rw [show x+h-x = h by ring] at hdPlus
  have hu := unsmooth_from_secants hh hdMinus hdPlus
    (he x ⟨by linarith,by linarith⟩)
    (he (x-h) (hbetween _ ⟨le_rfl,by linarith⟩))
    (he (x+h) (hbetween _ ⟨by linarith,le_rfl⟩)) hsMinus hsPlus
  have hbalance := unsmoothing_power_bound (l := Real.log x) (β := z-2-(K:ℝ)) (γ := z-1)
    (μ := z-2-H) (B := B) hx (by linarith) hC hM
    (by dsimp [K,B]; push_cast; linarith) (by dsimp [B]; linarith)
  have hfinal := hu.trans hbalance
  have hr : 0 ≤ x*(Real.log x)^(z-2-H) := by positivity
  simpa only [Real.norm_eq_abs,abs_of_nonneg hr,K,mul_assoc] using hfinal

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeSelbergDelange.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Asymptotics Finset
open scoped Topology

theorem squarefreeSummatory_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z ∧ 0 < c 0 ∧
      ∀ H : ℕ, (fun x : ℝ => squarefreeSummatory z x-
        x*∑ j ∈ range (H+1), c j*(Real.log x)^(z-1-j)) =O[atTop]
          (fun x => x*(Real.log x)^(z-2-H)) := by
  obtain ⟨b,hb,hb0,h⟩ := squarefreeSummatory_derivative_approx hz hz1
  refine ⟨rieszUnsmoothCoefficients b z,?_,?_,fun H => ?_⟩
  · simp only [rieszUnsmoothCoefficients,hb]
    ring
  · change 0 < 2*b 0
    positivity
  · have hh := (h H).add (rieszLogDerivative_truncation b z H (2*H+2) (by omega))
    apply hh.congr_left
    intro x
    ring

theorem squarefreeSelbergDelangeInput : PublishedInputs.SquarefreeSelbergDelangeInput := by
  intro z hz
  have hz0 : 0 < z := by rcases hz with rfl | rfl <;> norm_num
  have hz1 : z < 1 := by rcases hz with rfl | rfl <;> norm_num
  obtain ⟨c,hc,hc0,h⟩ := squarefreeSummatory_expansion hz0 hz1
  refine ⟨c,hc,hc0,fun H => ?_⟩
  apply log_error_all_cutoffs
    (fun x hx => squarefreeSummatory_abs_le hz0.le hz1.le (by linarith : 0 ≤ x))
    _ (h H)
  intro x hx
  exact (HasDerivAt.fun_sum (u := range (H+1)) (fun (j : ℕ) _ =>
    (hasDerivAt_log_rpow (z-1-j) (by linarith : 1 < x)).const_mul (c j))).continuousAt

end JointDickman

end OAI

end
