import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SelectedPrimeOdds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.JointDickman.Arithmetic.MertensDischarge
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortIntervalConsequences
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorCutoff
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ProductComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AuxiliaryScale.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Asymptotics
open scoped Topology

def auxiliaryCutoff (B : ℕ) : ℕ := B ^ 1000

noncomputable def auxiliaryUpper (B : ℕ) : ℝ := Real.exp (4 * (B : ℝ))

noncomputable def auxiliaryRatio (B : ℕ) : ℝ :=
  (B : ℝ) / (1000 * Real.log B)

noncomputable def auxiliaryPrimes (B : ℕ) : Finset ℕ :=
  largePrimeSet (auxiliaryUpper B) (auxiliaryCutoff B)

theorem auxiliaryCutoff_tendsto : Tendsto auxiliaryCutoff atTop atTop :=
  tendsto_pow_atTop (by norm_num : (1000 : ℕ) ≠ 0)

theorem auxiliaryUpper_tendsto : Tendsto auxiliaryUpper atTop atTop :=
  Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))

theorem auxiliaryCutoff_le_upper :
    ∀ᶠ B in atTop, (auxiliaryCutoff B : ℝ) ≤ auxiliaryUpper B := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 1000 (by norm_num : (0 : ℝ) < 4)).def
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
  have hpow : (0 : ℝ) ≤ (B : ℝ) ^ 1000 := pow_nonneg (Nat.cast_nonneg B) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hpow,
    abs_of_pos (Real.exp_pos _), one_mul, auxiliaryCutoff, auxiliaryUpper,
    Nat.cast_pow] using hB

theorem auxiliaryRatio_pos {B : ℕ} (hB : 1 < B) : 0 < auxiliaryRatio B := by
  have hBreal : (1 : ℝ) < B := by exact_mod_cast hB
  exact div_pos (by linarith) (mul_pos (by norm_num) (Real.log_pos hBreal))

theorem auxiliaryRatio_tendsto : Tendsto auxiliaryRatio atTop atTop := by
  have hlim : Tendsto (fun B : ℕ => 1000 * (Real.log B / (B : ℝ)))
      atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul 1000
  have hpos : ∀ᶠ B : ℕ in atTop, 0 < 1000 * (Real.log B / (B : ℝ)) := by
    filter_upwards [eventually_gt_atTop 1] with B hB
    have hBreal : (1 : ℝ) < B := by exact_mod_cast hB
    exact mul_pos (by norm_num) (div_pos (Real.log_pos hBreal) (by linarith))
  have hgt : Tendsto (fun B : ℕ => 1000 * (Real.log B / (B : ℝ)))
      atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hlim, hpos⟩
  convert hgt.inv_tendsto_nhdsGT_zero using 1
  ext B
  simp only [auxiliaryRatio, Pi.inv_apply, mul_inv_rev, inv_div]
  ring

theorem auxiliary_log_ratio (B : ℕ) :
    Real.log (auxiliaryUpper B) / Real.log (auxiliaryCutoff B) =
      4 * auxiliaryRatio B := by
  simp only [auxiliaryUpper, Real.log_exp, auxiliaryCutoff, Nat.cast_pow,
    Real.log_pow, auxiliaryRatio]
  ring

theorem auxiliary_primeNormalizer_tendsto
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Tendsto (fun B => primeNormalizer (auxiliaryPrimes B) z *
      auxiliaryRatio B ^ z) atTop (𝓝 ((4 : ℝ) ^ (-z))) := by
  have h := primeNormalizer_normalized_tendsto hM auxiliaryCutoff auxiliaryUpper
    auxiliaryCutoff_tendsto auxiliaryUpper_tendsto auxiliaryCutoff_le_upper hz hz1
  simp_rw [auxiliary_log_ratio] at h
  have hdiv := h.div_const ((4 : ℝ) ^ z)
  have heq : (fun B => primeNormalizer (largePrimeSet (auxiliaryUpper B)
      (auxiliaryCutoff B)) z * (4 * auxiliaryRatio B) ^ z / (4 : ℝ) ^ z)
      =ᶠ[atTop] (fun B => primeNormalizer (auxiliaryPrimes B) z * auxiliaryRatio B ^ z) := by
    filter_upwards [eventually_gt_atTop 1] with B hB
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (auxiliaryRatio_pos hB).le]
    change _ = primeNormalizer (largePrimeSet (auxiliaryUpper B) (auxiliaryCutoff B)) z * _
    have hfour : (4 : ℝ) ^ z ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) z).ne'
    field_simp
  simpa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)] using hdiv.congr' heq

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SingularFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def singularFactor (C : ℝ) (j : ℕ) : ℝ :=
  ∏ p ∈ j.primeFactors, (1 + C / p)

theorem singularFactor_one_le {C : ℝ} (hC : 0 ≤ C) (j : ℕ) :
    1 ≤ singularFactor C j := by
  exact one_le_prod₀ (fun p _ => le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p)))

theorem local_singular_power_bound {C : ℝ} (hC : 0 ≤ C) (r : ℕ)
    {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ (1 + C / p) ^ r - 1 ∧
      (1 + C / p) ^ r - 1 ≤ ((r : ℝ) * C * (1 + C) ^ (r - 1)) / p := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : 1 ≤ 1 + C / p := le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p))
  have hupper : 1 + C / p ≤ 1 + C := by
    linarith [div_le_self hC hp1]
  have hn : 0 ≤ (1 + C / p) ^ r - 1 := by
    exact sub_nonneg.mpr (one_le_pow₀ hx)
  refine ⟨hn, ?_⟩
  have h := abs_pow_sub_pow_le (1 + C / (p : ℝ)) 1 r
  simp only [one_pow, abs_of_nonneg hn, abs_of_nonneg (by positivity : 0 ≤ 1 + C / (p : ℝ)),
    abs_one, max_eq_left hx, add_sub_cancel_left, abs_of_nonneg (by positivity : 0 ≤ C / (p : ℝ))] at h
  calc
    _ ≤ C / (p : ℝ) * r * (1 + C / p) ^ (r - 1) := h
    _ ≤ C / (p : ℝ) * r * (1 + C) ^ (r - 1) := by gcongr
    _ = _ := by ring

open Classical in
theorem singularFactor_nat_moment {C : ℝ} (hC : 0 ≤ C) (r U : ℕ) :
    (∑ j ∈ Ioc 0 U, singularFactor C j ^ r) ≤
      Real.exp ((r : ℝ) * C * (1 + C) ^ (r - 1)) * U := by
  let P := Nat.primesLE U
  let b := fun p : ℕ => (1 + C / (p : ℝ)) ^ r - 1
  let K := (r : ℝ) * C * (1 + C) ^ (r - 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hb (p : ℕ) (hp : p ∈ P) : 0 ≤ b p :=
    (local_singular_power_bound hC r (hP p hp).one_le).1
  have hbBound (p : ℕ) (hp : p ∈ P) : b p / p ≤ K / (p : ℝ) ^ 2 := by
    have h := div_le_div_of_nonneg_right
      (local_singular_power_bound hC r (hP p hp).one_le).2 (Nat.cast_nonneg p)
    simpa [b, K, div_div, pow_two] using h
  have hsum : (∑ p ∈ P, b p / p) ≤ K := by
    calc
      _ ≤ ∑ p ∈ P, K / (p : ℝ) ^ 2 := sum_le_sum hbBound
      _ = K * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by simp_rw [div_eq_mul_inv]; rw [mul_sum]; simp
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left
        (by
          simpa using sum_reciprocal_square_tail P (by norm_num : (1 : ℕ) ≠ 0)
            (fun p hp => (hP p hp).one_lt)) hK
      _ = K := mul_one _
  have hprod : (∏ p ∈ P, (1 + b p / p)) ≤ Real.exp K := by
    calc
      _ ≤ ∏ p ∈ P, Real.exp (b p / p) := prod_le_prod₀
        (fun p hp => by have := hb p hp; positivity)
        (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (b p / p))
      _ = Real.exp (∑ p ∈ P, b p / p) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hsum
  have heq (j : ℕ) (hj : j ∈ Ioc 0 U) : singularFactor C j ^ r =
      ∏ p ∈ P, if p ∣ j then 1 + b p else 1 := by
    have hj0 : j ≠ 0 := Nat.ne_of_gt (mem_Ioc.mp hj).1
    have hfac : j.primeFactors = P.filter (fun p => p ∣ j) := by
      ext p
      simp only [P, mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hd, _⟩
        exact ⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd).trans (mem_Ioc.mp hj).2, hp⟩, hd⟩
      · rintro ⟨⟨_, hp⟩, hd⟩
        exact ⟨hp, hd, hj0⟩
    rw [singularFactor, hfac, ← prod_pow, prod_filter]
    apply prod_congr rfl
    intro p _
    simp [b]
  calc
    _ = ∑ j ∈ Ioc 0 U, ∏ p ∈ P, if p ∣ j then 1 + b p else 1 := sum_congr rfl heq
    _ ≤ (U : ℝ) * ∏ p ∈ P, (1 + b p / p) := divisor_product_mean P hP b hb U
    _ ≤ (U : ℝ) * Real.exp K := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg U)
    _ = _ := by ring

theorem singularFactor_real_moment {C : ℝ} (hC : 0 ≤ C) (r : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : ℕ,
      (∑ j ∈ Ioc 0 U, singularFactor C j ^ r) ≤ K * U := by
  refine ⟨Real.exp ((⌈r⌉₊ : ℝ) * C * (1 + C) ^ (⌈r⌉₊ - 1)), Real.exp_pos _, ?_⟩
  intro U
  refine (sum_le_sum (fun j _ => ?_)).trans (singularFactor_nat_moment hC ⌈r⌉₊ U)
  simpa only [Real.rpow_natCast] using
    Real.rpow_le_rpow_of_exponent_le (singularFactor_one_le hC j) (Nat.le_ceil r)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ChebyshevDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem primeCounting_le_self (N : ℕ) : Nat.primeCounting N ≤ N := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc
    _ ≤ (Icc 1 N).card := card_le_card (fun p hp =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le,(Nat.mem_primesLE.mp hp).1⟩)
    _ = N := by simp

theorem chebyshevPrimeCountingInput : PublishedInputs.ChebyshevPrimeCountingInput := by
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  let C : ℝ := max (Real.log 4+1) (Real.log (max 2 x₀))
  have hC : 0 ≤ C := (by positivity : (0 : ℝ) ≤ Real.log 4+1).trans (le_max_left _ _)
  refine ⟨C,hC,fun x hx => ?_⟩
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hxx : x₀ ≤ x
  · exact (hx₀ x hxx).trans (by
      apply div_le_div_of_nonneg_right _ hlog.le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · have hpn : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast primeCounting_le_self ⌊x⌋₊
    have hp : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x :=
      hpn.trans (Nat.floor_le (by linarith))
    have hlC : Real.log x ≤ C :=
      (Real.log_le_log (by linarith) ((le_of_not_ge hxx).trans (le_max_right _ _))).trans
        (le_max_right _ _)
    apply (le_div_iff₀ hlog).mpr
    calc
      _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right hp hlog.le
      _ ≤ x * C := mul_le_mul_of_nonneg_left hlC (by linarith)
      _ = _ := mul_comm _ _

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MarginalTupleDischarge.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem largePrimeTupleCount_tendsto_zero (h : ℕ) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun N : ℝ =>
      (primeTupleCount (largePrimeSet N (N^c)) (h+1) N : ℝ)/N)
      atTop (𝓝 0) :=
  largePrimeTupleCount_tendsto_of_published primeReciprocalMertensInput
    chebyshevPrimeCountingInput h hc hc1

theorem largePrimeTupleCount_scaled_tendsto_zero (h : ℕ) {A c : ℝ}
    (hA : 0 < A) (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun x : ℝ =>
      (primeTupleCount (largePrimeSet x (x^c)) (h+1) (A*x) : ℝ)/(A*x))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hcount⟩ := chebyshevPrimeCountingInput
  have hrecip := largePrimeSet_reciprocal_tendsto primeReciprocalMertensInput hc hc1
  have hreciple := hrecip.eventually (eventually_lt_nhds (show -Real.log c < -Real.log c+1 by linarith))
  have hlog : Tendsto (fun x : ℝ => Real.log (x^c)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_rpow_atTop hc)
  have hlim : Tendsto (fun x : ℝ => C*(-Real.log c+1)^h/Real.log (x^c))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le hx.le)
  · filter_upwards [hreciple,(tendsto_rpow_atTop hc).eventually (eventually_ge_atTop (2 : ℝ)),
      eventually_gt_atTop (0 : ℝ)] with x hrecipx hroot hx
    have hsum : 0 ≤ ∑ p ∈ largePrimeSet x (x^c), 1/(p : ℝ) :=
      sum_nonneg (fun _ _ => by positivity)
    have hb := primeTupleCount_bound (P := largePrimeSet x (x^c)) (y := x^c) (N := A*x) h
      (fun p hp => ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
      hC (by linarith : 1 < x^c) (mul_nonneg hA.le hx.le)
      (fun t ht => hcount t (hroot.trans ht))
    have hpow := pow_le_pow_left₀ hsum hrecipx.le h
    have hlogpos : 0 < Real.log (x^c) := Real.log_pos (by linarith)
    have hprod := hb.trans (mul_le_mul_of_nonneg_left hpow
      (by positivity : 0 ≤ C*(A*x)/Real.log (x^c)))
    calc
      _ ≤ ((C*(A*x)/Real.log (x^c))*(-Real.log c+1)^h)/(A*x) :=
        div_le_div_of_nonneg_right hprod (mul_nonneg hA.le hx.le)
      _ = _ := by field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RootFluctuationMGF.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open PublishedInputs

theorem exp_le_one_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1+x+x^2 := by
  have h := (le_abs_self (Real.exp x-1-x)).trans (Real.abs_exp_sub_one_sub_id_le hx)
  linarith only [h]

theorem bounded_root_centered_mgf {Ω : Type*} [Fintype Ω]
    (w Y : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hwone : (∑ x, w x) = 1)
    {a : ℝ} (ha : 0 ≤ a) (hY : ∀ x, 0 ≤ Y x ∧ Y x ≤ a)
    {σ t : ℝ} (hσ : |σ| ≤ 2) (ht : 0 ≤ t) (hsmall : 2*t*a ≤ 1) :
    finiteExpectation w (fun x => Real.exp (t*(σ*(Y x-finiteExpectation w Y)))) ≤
      Real.exp (4*t^2*a*finiteExpectation w Y) := by
  let μ := finiteExpectation w Y
  have hμ0 : 0 ≤ μ := finiteExpectation_nonneg w Y hw (fun x => (hY x).1)
  have hμa : μ ≤ a := by
    have h := finiteExpectation_mono w hw (fun x => (hY x).2)
    simpa only [finiteExpectation_const w hwone] using h
  have hdelta (x : Ω) : |Y x-μ| ≤ a := by
    rw [abs_le]
    constructor <;> linarith [hY x]
  have harg (x : Ω) : |t*(σ*(Y x-μ))| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_nonneg ht]
    calc
      _ ≤ t*(2*a) := mul_le_mul_of_nonneg_left
        (mul_le_mul hσ (hdelta x) (abs_nonneg _) (by norm_num)) ht
      _ ≤ 1 := by nlinarith only [hsmall]
  have hmean : finiteExpectation w (fun x => t*(σ*(Y x-μ))) = 0 := by
    rw [finiteExpectation_const_mul,finiteExpectation_const_mul,finiteExpectation_sub,
      finiteExpectation_const w hwone]
    change t*(σ*(μ-μ)) = 0
    ring
  have hYsq : finiteExpectation w (fun x => Y x^2) ≤ a*μ := by
    have h := finiteExpectation_mono w hw (fun x =>
      show Y x^2 ≤ a*Y x by nlinarith [hY x])
    simpa only [finiteExpectation_const_mul] using h
  have hvar0 : 0 ≤ finiteExpectation w (fun x => (Y x-μ)^2) :=
    finiteExpectation_nonneg w _ hw (fun _ => sq_nonneg _)
  have hvar : finiteExpectation w (fun x => (Y x-μ)^2) ≤ a*μ := by
    rw [finiteExpectation_centered_sq w Y hwone]
    change finiteExpectation w (fun x => Y x^2)-μ^2 ≤ a*μ
    nlinarith only [hYsq,sq_nonneg μ]
  have hσsq : σ^2 ≤ 4 := by nlinarith [sq_abs σ,abs_nonneg σ]
  have hsquare : finiteExpectation w (fun x => (t*(σ*(Y x-μ)))^2) ≤ 4*t^2*a*μ := by
    calc
      _ = (t^2*σ^2)*finiteExpectation w (fun x => (Y x-μ)^2) := by
        simp only [mul_pow,finiteExpectation_const_mul,mul_assoc]
      _ ≤ (t^2*σ^2)*(a*μ) := mul_le_mul_of_nonneg_left hvar (by positivity)
      _ ≤ (t^2*4)*(a*μ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hσsq (sq_nonneg t)) (mul_nonneg ha hμ0)
      _ = _ := by ring
  have hTaylor := finiteExpectation_mono w hw (fun x => exp_le_one_add_sq (harg x))
  rw [finiteExpectation_add,finiteExpectation_add,finiteExpectation_const w hwone,hmean] at hTaylor
  calc
    _ ≤ 1+4*t^2*a*μ := by linarith only [hTaylor,hsquare]
    _ ≤ Real.exp (4*t^2*a*μ) := by simpa only [add_comm] using Real.add_one_le_exp (4*t^2*a*μ)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteExponentialMaximum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open PublishedInputs

theorem finite_exp_expectation_le {Ω : Type*} [Fintype Ω]
    (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hwone : (∑ x, w x) = 1) :
    Real.exp (finiteExpectation w f) ≤ finiteExpectation w (fun x => Real.exp (f x)) := by
  have h := convexOn_exp.map_sum_le (t := univ) (w := w) (p := f)
    (fun x _ => hw x) hwone (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul,finiteExpectation] using h

noncomputable def finiteFamilyMaximum {J Ω : Type*} [Fintype J] [Nonempty J]
    (X : J → Ω → ℝ) (x : Ω) : ℝ :=
  univ.sup' univ_nonempty (fun j => X j x)

theorem finite_maximum_mgf {J Ω : Type*} [Fintype J] [Nonempty J] [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hwone : (∑ x, w x) = 1)
    (X : J → Ω → ℝ) {t V : ℝ} (ht : 0 < t)
    (hmgf : ∀ j, finiteExpectation w (fun x => Real.exp (t*X j x)) ≤ Real.exp V) :
    finiteExpectation w (finiteFamilyMaximum X) ≤
      (Real.log (Fintype.card J)+V)/t := by
  classical
  have hp (x : Ω) : Real.exp (t*finiteFamilyMaximum X x) ≤
      ∑ j, Real.exp (t*X j x) := by
    obtain ⟨j,hj,he⟩ := exists_mem_eq_sup' univ_nonempty (fun j => X j x)
    change univ.sup' univ_nonempty (fun j => X j x) = _ at he
    rw [show finiteFamilyMaximum X x = X j x from he]
    exact single_le_sum (f := fun j => Real.exp (t*X j x))
      (fun k _ => (Real.exp_pos _).le) hj
  have hupper := (finiteExpectation_mono w hw hp).trans
    (show finiteExpectation w (fun x => ∑ j, Real.exp (t*X j x)) ≤
      (Fintype.card J : ℝ)*Real.exp V from by
      rw [finiteExpectation_sum]
      simpa only [sum_const,card_univ,nsmul_eq_mul] using
        sum_le_sum (fun j (_ : j ∈ (univ : Finset J)) => hmgf j))
  have hjensen := finite_exp_expectation_le w
    (fun x => t*finiteFamilyMaximum X x) hw hwone
  rw [finiteExpectation_const_mul] at hjensen
  have hcard : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hexp : (Fintype.card J : ℝ)*Real.exp V =
      Real.exp (Real.log (Fintype.card J)+V) := by
    rw [Real.exp_add,Real.exp_log hcard]
  rw [hexp] at hupper
  have h := Real.exp_le_exp.mp (hjensen.trans hupper)
  apply (le_div_iff₀ ht).mpr
  nlinarith only [h]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/IndependentRootMaximum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open PublishedInputs

theorem independent_root_mgf {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (w Y : ι → Ω → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hwone : ∀ i, (∑ x, w i x) = 1)
    {a : ℝ} (ha : 0 ≤ a) (hY : ∀ i x, 0 ≤ Y i x ∧ Y i x ≤ a)
    (σ : ι → ℝ) (hσ : ∀ i, |σ i| ≤ 2) {t : ℝ} (ht : 0 ≤ t) (hsmall : 2*t*a ≤ 1) :
    finiteExpectation (siteProductMass w)
      (fun x => Real.exp (t*∑ i, σ i*(Y i (x i)-finiteExpectation (w i) (Y i)))) ≤
        Real.exp (4*t^2*a*(∑ i, finiteExpectation (w i) (Y i))) := by
  have hexp (x : ι → Ω) :
      Real.exp (t*∑ i, σ i*(Y i (x i)-finiteExpectation (w i) (Y i))) =
        ∏ i, Real.exp (t*(σ i*(Y i (x i)-finiteExpectation (w i) (Y i)))) := by
    rw [mul_sum,Real.exp_sum]
  simp_rw [hexp]
  rw [siteProduct_expectation_prod w
    (fun i x => Real.exp (t*(σ i*(Y i x-finiteExpectation (w i) (Y i)))))]
  calc
    _ ≤ ∏ i, Real.exp (4*t^2*a*finiteExpectation (w i) (Y i)) := by
      apply prod_le_prod₀
      · intro i _
        exact finiteExpectation_nonneg _ _ (hw i) (fun _ => (Real.exp_pos _).le)
      · intro i _
        exact bounded_root_centered_mgf (w i) (Y i) (hw i) (hwone i) ha (hY i) (hσ i) ht hsmall
    _ = _ := by rw [← Real.exp_sum,← mul_sum]

theorem independent_root_maximum {ι Ω J : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype J] [Nonempty J]
    (w Y : ι → Ω → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hwone : ∀ i, (∑ x, w i x) = 1)
    {a : ℝ} (ha : 0 ≤ a) (hY : ∀ i x, 0 ≤ Y i x ∧ Y i x ≤ a)
    (σ : J → ι → ℝ) (hσ : ∀ j i, |σ j i| ≤ 2)
    {t : ℝ} (ht : 0 < t) (hsmall : 2*t*a ≤ 1) :
    finiteExpectation (siteProductMass w)
      (finiteFamilyMaximum (fun j x => ∑ i, σ j i*(Y i (x i)-finiteExpectation (w i) (Y i)))) ≤
        (Real.log (Fintype.card J)+4*t^2*a*(∑ i, finiteExpectation (w i) (Y i)))/t := by
  apply finite_maximum_mgf (siteProductMass w) (siteProductMass_nonneg w hw)
    (siteProductMass_sum w hwone) _ ht
  intro j
  exact independent_root_mgf w Y hw hwone ha hY (σ j) (hσ j) ht.le hsmall

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateMatrix.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem realBilinear_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → κ → κ → ℝ) (f g : κ → ℝ) :
    realBilinear (fun i k => ∑ e, K e i k) f g = ∑ e, realBilinear (K e) f g := by
  unfold realBilinear
  simp only [sum_mul]
  calc
    _ = ∑ i, ∑ e, ∑ k, K e i k*f i*g k := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by rw [sum_comm]

noncomputable def candidateMatrix {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (row col : ι → κ) (v : ι → ℝ) (i k : κ) : ℝ :=
  ∑ e, ((if i = row e then if k = col e then v e else 0 else 0)+
    (if i = col e then if k = row e then v e else 0 else 0))

theorem candidateMatrix_bilinear {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col : ι → κ) (v : ι → ℝ) (f g : κ → ℝ) :
    realBilinear (candidateMatrix row col v) f g =
      ∑ e, v e*(f (row e)*g (col e)+f (col e)*g (row e)) := by
  unfold candidateMatrix
  rw [realBilinear_sum]
  apply sum_congr rfl
  intro e _
  simp [realBilinear,add_mul,ite_mul,sum_add_distrib]; ring

abbrev EdgeCutTest (κ : Type*) := ((κ → Bool) × (κ → Bool)) × Bool

noncomputable def edgeCutCoefficient {ι κ : Type*} (row col : ι → κ)
    (s : EdgeCutTest κ) (e : ι) : ℝ :=
  cutSign s.2*(cutSign (s.1.1 (row e))*cutSign (s.1.2 (col e))+
    cutSign (s.1.1 (col e))*cutSign (s.1.2 (row e)))

theorem edgeCutCoefficient_bound {ι κ : Type*} (row col : ι → κ)
    (s : EdgeCutTest κ) (e : ι) : |edgeCutCoefficient row col s e| ≤ 2 := by
  unfold edgeCutCoefficient
  rw [abs_mul,abs_cutSign,one_mul]
  have h := abs_add_le
    (cutSign (s.1.1 (row e))*cutSign (s.1.2 (col e)))
    (cutSign (s.1.1 (col e))*cutSign (s.1.2 (row e)))
  simpa only [abs_mul,abs_cutSign,one_mul,one_add_one_eq_two] using h

theorem candidateMatrix_cutMaximum_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col : ι → κ) (v : ι → ℝ) :
    kernelCutMaximum (candidateMatrix row col v) ≤
      finiteFamilyMaximum (fun s : EdgeCutTest κ => fun _ : Unit =>
        ∑ e, edgeCutCoefficient row col s e*v e) () := by
  classical
  apply kernelCutMaximum_le
  intro s t
  let b := decide (0 ≤ realBilinear (candidateMatrix row col v)
    (fun i => cutSign (s i)) (fun i => cutSign (t i)))
  have hb : cutSign b * realBilinear (candidateMatrix row col v)
      (fun i => cutSign (s i)) (fun i => cutSign (t i)) =
      |realBilinear (candidateMatrix row col v) (fun i => cutSign (s i)) (fun i => cutSign (t i))| := by
    have hscalar (x : ℝ) : cutSign (decide (0 ≤ x))*x = |x| := by
      by_cases hx : 0 ≤ x
      · simp [cutSign,hx,abs_of_nonneg hx]
      · simp [cutSign,hx,abs_of_neg (lt_of_not_ge hx)]
    exact hscalar _
  have he : (∑ e, edgeCutCoefficient row col ((s,t),b) e*v e) =
      cutSign b*realBilinear (candidateMatrix row col v) (fun i => cutSign (s i))
        (fun i => cutSign (t i)) := by
    rw [candidateMatrix_bilinear,mul_sum]
    apply sum_congr rfl
    intro e _
    dsimp [edgeCutCoefficient]
    ring
  rw [← hb,← he]
  exact le_sup' (fun q : EdgeCutTest κ => ∑ e, edgeCutCoefficient row col q e*v e)
    (mem_univ ((s,t),b))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteEventUnion.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs

open Classical in
theorem finiteProbability_exists_mem {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (I : Finset ι) (E : ι → Ω → Prop) :
    finiteProbability w (fun x => ∃ i ∈ I, E i x) ≤ ∑ i ∈ I, finiteProbability w (E i) := by
  have he : (fun x => ∃ i ∈ I, E i x) = (fun x => ∃ i : I, E i.val x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨i,hi,hE⟩
      exact ⟨⟨i,hi⟩,hE⟩
    · rintro ⟨i,hE⟩
      exact ⟨i.val,i.property,hE⟩
  rw [he]
  exact (finiteProbability_union_le w hw (fun i : I => E i.val)).trans_eq
    (sum_coe_sort I (fun i => finiteProbability w (E i)))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FinitePointMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs

theorem finiteMass_l1_le_two {A : Type*} [Fintype A] (w v : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hv : ∀ a, 0 ≤ v a)
    (hwone : ∑ a, w a = 1) (hvone : ∑ a, v a = 1) :
    (∑ a, |w a-v a|) ≤ 2 := by
  calc
    _ ≤ ∑ a, (w a+v a) := sum_le_sum (fun a _ => abs_sub_le_iff.mpr ⟨by linarith [hv a],by linarith [hw a]⟩)
    _ = 2 := by rw [sum_add_distrib,hwone,hvone]; norm_num

theorem finitePushMass_nonneg {Ω A : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (f : Ω → A) (a : A) :
    0 ≤ finitePushMass w f a := by
  classical
  unfold finitePushMass
  exact sum_nonneg (fun x _ => by split_ifs <;> first | exact hw x | rfl)

theorem finitePushMass_sum {Ω A : Type*} [Fintype Ω] [Fintype A]
    (w : Ω → ℝ) (f : Ω → A) : (∑ a, finitePushMass w f a) = ∑ x, w x := by
  classical
  unfold finitePushMass
  rw [sum_comm]
  simp

theorem finitePushMass_test_real {Ω A : Type*} [Fintype Ω] [Fintype A]
    (w : Ω → ℝ) (f : Ω → A) (F : A → ℝ) :
    (∑ a, finitePushMass w f a*F a) = ∑ x, w x*F (f x) := by
  classical
  unfold finitePushMass
  simp_rw [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

open Classical in
theorem finiteMass_l1_point {A : Type*} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hwone : ∑ a, w a = 1) (a₀ : A) :
    (∑ a, |w a-(if a = a₀ then 1 else 0)|) =
      2*finiteProbability w (fun a => a ≠ a₀) := by
  have hw0 : w a₀ ≤ 1 := by
    rw [← hwone]
    exact single_le_sum (fun a _ => hw a) (mem_univ _)
  have hs : (∑ a ∈ univ.erase a₀, w a)+w a₀ = 1 := by
    rw [sum_erase_add _ _ (mem_univ _),hwone]
  rw [← sum_erase_add _ _ (mem_univ a₀)]
  have he : (∑ a ∈ univ.erase a₀, |w a-(if a = a₀ then 1 else 0)|) =
      ∑ a ∈ univ.erase a₀, w a := by
    apply sum_congr rfl
    intro a ha
    rw [ite_eq_right (ne_of_mem_erase ha),sub_zero,abs_of_nonneg (hw a)]
  have hp : finiteProbability w (fun a => a ≠ a₀) = ∑ a ∈ univ.erase a₀, w a := by
    unfold finiteProbability
    dsimp only
    have heq : univ.erase a₀ = univ.filter (fun a => a ≠ a₀) := by ext a; simp [and_comm]
    rw [heq,sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases ha : a = a₀ <;> simp [ha]
  rw [he,ite_eq_left rfl,abs_of_nonpos (sub_nonpos.mpr hw0),hp]
  linarith only [hs]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteConditionalProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def uniformFiber {Ω α : Type*} [Fintype Ω]
    (f : Ω → α) (y : α) : Finset Ω := univ.filter (fun x => f x = y)

noncomputable def uniformImageMass {Ω α : Type*} [Fintype Ω]
    (f : Ω → α) (y : α) : ℝ := (uniformFiber f y).card/(Fintype.card Ω : ℝ)

noncomputable def uniformConditionalMass {Ω α : Type*} [Fintype Ω]
    (f : Ω → α) (y : α) (x : Ω) : ℝ :=
  if f x = y then 1/((uniformFiber f y).card : ℝ) else 0

theorem uniform_image_conditional {Ω α : Type*} [Fintype Ω]
    (f : Ω → α) (y : α) (x : Ω) :
    uniformImageMass f y * uniformConditionalMass f y x =
      if f x = y then 1/(Fintype.card Ω : ℝ) else 0 := by
  by_cases h : f x = y
  · have hc : (uniformFiber f y).card ≠ 0 := by
      apply card_ne_zero.mpr
      exact ⟨x,by simp [uniformFiber,h]⟩
    simp only [uniformImageMass,uniformConditionalMass,h,ite_true]
    have hc' : ((uniformFiber f y).card : ℝ) ≠ 0 := by exact_mod_cast hc
    field_simp
  · simp [uniformConditionalMass,h]


theorem finiteProduct_disintegration {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω α : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Fintype (α i)]
    (f : ∀ i, Ω i → α i) (w : ∀ i, Ω i → ℝ)
    (a : ∀ i, α i → ℝ) (k : ∀ i, α i → Ω i → ℝ)
    (hk : ∀ i y x, a i y*k i y x = if f i x = y then w i x else 0)
    (F : (∀ i, α i) → (∀ i, Ω i) → ℝ) :
    (∑ x, finiteProductMass w x * F (fun i => f i (x i)) x) =
      ∑ y, finiteProductMass a y *
        ∑ x, finiteProductMass (fun i => k i (y i)) x * F y x := by
  have hprod (x : ∀ i, Ω i) (y : ∀ i, α i) :
      finiteProductMass a y * finiteProductMass (fun i => k i (y i)) x =
        if (fun i => f i (x i)) = y then finiteProductMass w x else 0 := by
    simp only [finiteProductMass,← prod_mul_distrib,hk]
    by_cases he : (fun i => f i (x i)) = y
    · have he' (i : ι) : f i (x i) = y i := congrFun he i
      simp [he']
    · rw [ite_eq_right he]
      obtain ⟨i,hi⟩ : ∃ i, f i (x i) ≠ y i := by
        by_contra h
        push Not at h
        exact he (funext h)
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  symm
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [hprod,ite_mul,zero_mul]
  simp

theorem uniformProduct_disintegration {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω α : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Fintype (α i)]
    (f : ∀ i, Ω i → α i) (F : (∀ i, α i) → (∀ i, Ω i) → ℝ) :
    (∑ x, finiteProductMass (fun i (_ : Ω i) => 1/(Fintype.card (Ω i) : ℝ)) x *
      F (fun i => f i (x i)) x) =
    ∑ y, finiteProductMass (fun i => uniformImageMass (f i)) y *
      ∑ x, finiteProductMass (fun i => uniformConditionalMass (f i) (y i)) x * F y x :=
  finiteProduct_disintegration f _ _ _ (fun i y x => uniform_image_conditional (f i) y x) F

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FiniteWeightedUnion.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem sum_union_le_nonneg {α : Type*} [DecidableEq α] (S T : Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ S ∪ T, f x) ≤ (∑ x ∈ S, f x)+(∑ x ∈ T, f x) := by
  have h := sum_union_inter (s₁ := S) (s₂ := T) (f := f)
  have hi : 0 ≤ ∑ x ∈ S ∩ T, f x := sum_nonneg (fun x _ => hf x)
  linarith only [h,hi]

theorem sum_biUnion_le_nonneg {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (I : Finset ι) (S : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ I.biUnion S, f x) ≤ ∑ i ∈ I, ∑ x ∈ S i, f x := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (sum_union_le_nonneg _ _ f hf).trans (add_le_add le_rfl ih)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/DependentProductMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs Classical

theorem finiteProduct_expectation_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (p f : ∀ i, Ω i → ℝ) :
    finiteExpectation (finiteProductMass p) (fun x => ∏ i, f i (x i)) =
      ∏ i, finiteExpectation (p i) (f i) := by
  simp only [finiteExpectation,finiteProductMass,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => p i x*f i x)).symm

theorem finiteProduct_expectation_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Ω i → ℝ) (hp : ∀ i, ∑ x, p i x = 1)
    (i : ι) (f : Ω i → ℝ) :
    finiteExpectation (finiteProductMass p) (fun x => f (x i)) =
      finiteExpectation (p i) f := by
  let g : ∀ j, Ω j → ℝ := fun j x => if h : j = i then f (h ▸ x) else 1
  have hl (x : ∀ j, Ω j) : (∏ j, g j (x j)) = f (x i) := by
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ hji; simp [g,hji]
    · simp
  have hr : (∏ j, finiteExpectation (p j) (g j)) = finiteExpectation (p i) f := by
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ hji; simp [g,hji,finiteExpectation,hp]
    · simp
  simpa only [hl,hr] using finiteProduct_expectation_prod p g

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/GeneratingDegreeExpansion.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

noncomputable def primeGeneratingDegree (P : Finset ℕ) (z : ℕ → ℝ) (N h : ℕ) : ℝ := by
  classical
  exact ∑ D ∈ P.powersetCard h,
    if (∏ p ∈ D, p) ≤ N then (∏ p ∈ D, (z p-1))/(∏ p ∈ D, p : ℕ) else 0

theorem primeGeneratingModel_sum_degree (P : Finset ℕ) (z : ℕ → ℝ) (N J : ℕ)
    (hcard : ∀ D ∈ boundedPrimeSubsets P N, D.card ≤ J) :
    primeGeneratingModel P z N = ∑ h ∈ range (J+1), primeGeneratingDegree P z N h := by
  classical
  have hf := sum_fiberwise_of_maps_to (g := Finset.card) (s := boundedPrimeSubsets P N)
    (t := range (J+1)) (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (hcard D hD)))
    (fun D => (∏ p ∈ D, (z p-1))/(∏ p ∈ D, p : ℕ))
  rw [primeGeneratingModel, ← hf]
  apply sum_congr rfl
  intro h hh
  have he : (boundedPrimeSubsets P N).filter (fun D => D.card = h) =
      (P.powersetCard h).filter (fun D => (∏ p ∈ D, p) ≤ N) := by
    ext D
    simp only [boundedPrimeSubsets, mem_filter, mem_powersetCard, mem_powerset]
    tauto
  rw [he, sum_filter]
  rfl

open Classical in
theorem primeGeneratingDegree_ordered (P : Finset ℕ) (z : ℕ → ℝ) (N h : ℕ) :
    primeGeneratingDegree P z N h = ∑ v ∈ orderedPrimeTuples P h,
      if (∏ i, v i) ≤ N then (∏ i, (z (v i)-1))/(∏ i, v i : ℕ) else 0 := by
  classical
  rw [primeGeneratingDegree, sum_powersetCard_eq_ordered_tuples]
  apply sum_congr rfl
  intro v hv
  have hm := (orderedPrimeTuples_mem.mp hv).2
  have hp : (∏ p ∈ univ.image v, p : ℕ) = ∏ i, v i := prod_image hm.injective.injOn
  rw [hp, ordered_tuple_prod hm]

@[simp] theorem primeGeneratingDegree_zero (P : Finset ℕ) (z : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    primeGeneratingDegree P z N 0 = 1 := by
  classical
  simp [primeGeneratingDegree, hN.ne']

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/UnsmoothingPowerBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

theorem unsmoothing_power_bound {x l B β γ μ C M : ℝ}
    (hx : 0 < x) (hl : 1 ≤ l) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hβ : β+B ≤ μ) (hγ : γ-B ≤ μ) :
    (M*l^γ)*(x/l^B)+2*(C*x^2*l^β)/(x/l^B) ≤ (M+2*C)*x*l^μ := by
  have hl0 : 0 < l := by linarith
  have hpow : 0 < l^B := Real.rpow_pos_of_pos hl0 B
  have hfirst : (M*l^γ)*(x/l^B) = M*x*l^(γ-B) := by
    rw [Real.rpow_sub hl0]
    ring
  have hsecond : 2*(C*x^2*l^β)/(x/l^B) = 2*C*x*l^(β+B) := by
    rw [Real.rpow_add hl0]
    field_simp
  rw [hfirst,hsecond]
  have hb := Real.rpow_le_rpow_of_exponent_le hl hβ
  have hg := Real.rpow_le_rpow_of_exponent_le hl hγ
  nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*C*x by positivity),
    mul_le_mul_of_nonneg_left hg (show 0 ≤ M*x by positivity)]

end JointDickman

end OAI

end
