import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.PrimeNumberTheoremAnd.ResidueCalcOnRectangles
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.StrongPNT.PNT4_ZeroFreeRegion
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTMeanSquare
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.PrimeNumberTheoremAnd.Erdos970.MertensClassical
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.ModFivePerronInversion
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/PrimeReciprocalTheorem.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset

lemma sievePrimesUpTo_eq_Ioc (x : ℝ) :
    sievePrimesUpTo x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [sievePrimesUpTo, mem_filter, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨⟨hprime.pos, hp⟩, hprime⟩
  · rintro ⟨⟨_, hp⟩, hprime⟩
    exact ⟨hp, hprime⟩

theorem primeReciprocalInput : PrimeReciprocalInput := by
  obtain ⟨C, hC⟩ := Erdos970.Mertens.sum_prime_div_eq_log_log
  refine ⟨C, fun x hx => ?_⟩
  rw [sievePrimesUpTo_eq_Ioc]
  exact hC x hx

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/MRTPrimeBands.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def mrtPrimeBand (P Q : ℝ) : Finset ℕ :=
  sievePrimesUpTo Q \ sievePrimesUpTo P

lemma mrt_sievePrimesUpTo_mono {P Q : ℝ} (hPQ : P ≤ Q) :
    sievePrimesUpTo P ⊆ sievePrimesUpTo Q := by
  intro p hp
  rcases mem_filter.mp hp with ⟨hp, hprime⟩
  exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hp).trans (Nat.floor_mono hPQ)), hprime⟩

lemma mrtPrimeBand_prime {P Q : ℝ} {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : p.Prime :=
  sievePrimesUpTo_prime Q p (mem_sdiff.mp hp).1

lemma mrtPrimeBand_bounds {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : P < p ∧ (p : ℝ) ≤ Q := by
  have hpQ := (mem_sdiff.mp hp).1
  have hpP := (mem_sdiff.mp hp).2
  refine ⟨?_, sievePrimesUpTo_le Q hQ p hpQ⟩
  by_contra hnot
  have hple : (p : ℝ) ≤ P := le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    mrtPrimeBand_prime hp⟩)

lemma mrtPrimeBand_mass {P Q : ℝ} (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) =
      (∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) -
        ∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ) := by
  exact sum_sdiff_eq_sub (f := fun p : ℕ => (1 : ℝ) / p) (mrt_sievePrimesUpTo_mono hPQ)

theorem mrt_prime_band_mertens : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      |(∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) -
        (Real.log (Real.log Q) - Real.log (Real.log P))| ≤ C := by
  obtain ⟨C, hC⟩ := primeReciprocalInput
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨2 * C, by positivity, ?_⟩
  intro P Q hP hPQ
  rw [mrtPrimeBand_mass hPQ]
  have hQ := hP.trans hPQ
  have he : (∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) -
      (∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ)) -
      (Real.log (Real.log Q) - Real.log (Real.log P)) =
      ((∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) - Real.log (Real.log Q)) -
      ((∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ)) - Real.log (Real.log P)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [hC Q hQ, hC P hP])

theorem mrt_prime_band_product : ∃ C : ℝ, 0 < C ∧
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      Real.exp (-(∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ))) ≤
        C * Real.log P / Real.log Q := by
  obtain ⟨C, hC0, hC⟩ := mrt_prime_band_mertens
  refine ⟨Real.exp C, Real.exp_pos C, ?_⟩
  intro P Q hP hPQ
  have hP1 : 1 < P := lt_of_lt_of_le (by norm_num) hP
  have hQ1 : 1 < Q := hP1.trans_le hPQ
  have hm := (abs_le.mp (hC P Q hP hPQ)).1
  calc
    _ ≤ Real.exp (C + Real.log (Real.log P) - Real.log (Real.log Q)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (Real.log_pos hP1),
        Real.exp_log (Real.log_pos hQ1)]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszPrimeMass.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszMertensConstant : ℝ := Real.log 4 + 4

lemma halaszMertensConstant_nonneg : 0 ≤ halaszMertensConstant := by
  unfold halaszMertensConstant
  positivity

lemma halasz_prime_prefix_mass {x : ℝ} (hx : 1 ≤ x) :
    |(∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) - Real.log x| ≤
      halaszMertensConstant := by
  rw [sievePrimesUpTo_eq_Ioc]
  exact Erdos970.Mertens.sum_log_prime_div_eq_log hx

lemma halasz_prime_band_mass {P Q : ℝ} (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) =
      (∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) -
        ∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p := by
  exact sum_sdiff_eq_sub (f := fun p : ℕ => Real.log (p : ℝ) / p)
    (mrt_sievePrimesUpTo_mono hPQ)

lemma halasz_prime_band_mertens {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    |(∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) -
        (Real.log Q - Real.log P)| ≤ 2 * halaszMertensConstant := by
  rw [halasz_prime_band_mass hPQ]
  have he : (∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) -
      (∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p) -
      (Real.log Q - Real.log P) =
      ((∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) - Real.log Q) -
      ((∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p) - Real.log P) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by
    linarith [halasz_prime_prefix_mass hP, halasz_prime_prefix_mass (hP.trans hPQ)])

lemma halasz_prime_prefix_mass_le {x : ℝ} (hx : 1 ≤ x) :
    (∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) ≤
      Real.log x + halaszMertensConstant := by
  linarith [(abs_le.mp (halasz_prime_prefix_mass hx)).2]

lemma halasz_prime_band_mass_le {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) ≤
      Real.log Q - Real.log P + 2 * halaszMertensConstant := by
  linarith [(abs_le.mp (halasz_prime_band_mertens hP hPQ)).2]

lemma halasz_upper_half_prime_mass {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ mrtPrimeBand (x / 2) x, Real.log (p : ℝ) / p) ≤
      Real.log 2 + 2 * halaszMertensConstant := by
  have hx0 : 0 < x := by linarith
  have hm := halasz_prime_band_mass_le (P := x / 2) (Q := x)
    (by linarith) (by linarith)
  rw [Real.log_div (ne_of_gt hx0) (by norm_num)] at hm
  linarith

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszUnitPrimeWindows.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma halasz_prime_fixed_rows : ∃ R B : ℝ, 0 < R ∧ 2 ≤ B ∧
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ u : ℝ,
      (∑ p ∈ P, (Real.log (p : ℝ) / p) *
        (2 * B / (1 + B ^ 2 * (Real.log (p : ℝ) - u) ^ 2))) ≤ R := by
  obtain ⟨C, B, hC, hB, hwindow⟩ := halasz_prime_windows_above_square
  let M := Real.log (B ^ 2) + halaszMertensConstant
  have hBp : 0 < B := by linarith
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have hM : 0 ≤ M := add_nonneg (Real.log_nonneg hB2) halaszMertensConstant_nonneg
  refine ⟨16 * C + 2 * B * M, B, by positivity, hB, ?_⟩
  intro P hP u
  let L := P.filter (fun p : ℕ => B ^ 2 ≤ (p : ℝ))
  let S := P \ L
  let w := fun p : ℕ => Real.log (p : ℝ) / p
  let K := fun p : ℕ => 2 * B / (1 + B ^ 2 * (Real.log (p : ℝ) - u) ^ 2)
  have hLP : L ⊆ P := filter_subset _ _
  have hw (p : ℕ) (hp : p ∈ P) : 0 ≤ w p :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _)
  have hlarge : ∑ p ∈ L, w p * K p ≤ 16 * C := by
    exact halasz_frequency_row_of_windows L (fun p => Real.log (p : ℝ)) w u hBp hC.le
      (fun p hp => hw p (hLP hp))
      (hwindow B L le_rfl (fun p hp => ⟨hP p (hLP hp), (mem_filter.mp hp).2⟩))
  have hsmall : ∑ p ∈ S, w p ≤ M := by
    have hsub : S ⊆ sievePrimesUpTo (B ^ 2) := by
      intro p hp
      obtain ⟨hpP, hpL⟩ := mem_sdiff.mp hp
      have hpB : (p : ℝ) < B ^ 2 := by
        by_contra! hn
        exact hpL (mem_filter.mpr ⟨hpP, hn⟩)
      exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (by positivity)).mpr hpB.le), hP p hpP⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (sievePrimesUpTo_prime _ p hp).one_le))
        (Nat.cast_nonneg _))).trans (halasz_prime_prefix_mass_le hB2)
  have hK (p : ℕ) : K p ≤ 2 * B := by
    apply div_le_self (by positivity)
    nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg (Real.log (p : ℝ) - u))]
  have hsmallrow : ∑ p ∈ S, w p * K p ≤ 2 * B * M := by
    calc
      _ ≤ ∑ p ∈ S, w p * (2 * B) :=
        sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hK p) (hw p (mem_sdiff.mp hp).1))
      _ = 2 * B * ∑ p ∈ S, w p := by rw [← sum_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
  have he : (∑ p ∈ P, w p * K p) = (∑ p ∈ L, w p * K p) + ∑ p ∈ S, w p * K p := by
    dsimp [S]
    rw [sum_sdiff_eq_sub hLP]
    ring
  change (∑ p ∈ P, w p * K p) ≤ _
  rw [he]
  exact add_le_add hlarge hsmallrow

theorem halasz_prime_mean_square_unit : ∃ C : ℝ, 0 < C ∧
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ (a : ℕ → ℂ) (u : ℝ),
      (∫ t in (u - 1 / 2)..(u + 1 / 2),
        ‖mrtExponentialPolynomial P
          (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ))
          (fun p => -Real.log (p : ℝ)) t‖ ^ 2) ≤
        C * ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p) := by
  obtain ⟨R, B, hR, hB, hrows⟩ := halasz_prime_fixed_rows
  refine ⟨Real.exp 1 * R, by positivity, ?_⟩
  intro P hP a u
  let w := fun p : ℕ => Real.log (p : ℝ) / p
  let freq := fun p : ℕ => -Real.log (p : ℝ)
  let phase := fun p => Complex.exp (((freq p * u : ℝ) : ℂ) * Complex.I)
  let D := mrtExponentialPolynomial P (fun p => a p * (w p : ℂ)) freq
  have hw (p : ℕ) (hp : p ∈ P) : 0 ≤ w p :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _)
  have hr : ∀ p ∈ P,
      (∑ q ∈ P, w q * (2 * B / (1 + B ^ 2 * (freq p - freq q) ^ 2))) ≤ R := by
    intro p _
    convert hrows P hP (Real.log (p : ℝ)) using 1
    apply sum_congr rfl
    intro q _
    dsimp [freq]
    ring
  have hm := halasz_mean_square_of_weighted_rows P (fun p => a p * phase p) w freq
    (by linarith : 0 < B) hw hr
  have he (t : ℝ) : mrtExponentialPolynomial P (fun p => (a p * phase p) * (w p : ℂ))
      freq t = D (t + u) := by
    dsimp only [D]
    rw [← halasz_polynomial_translate]
    unfold mrtExponentialPolynomial
    apply sum_congr rfl
    intro p _
    dsimp [phase]
    ring
  have hp (p : ℕ) : ‖a p * phase p‖ = ‖a p‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp_rw [he, hp] at hm
  have ht := intervalIntegral.integral_comp_add_right (fun t => ‖D t‖ ^ 2) u
    (a := -B) (b := B)
  rw [ht] at hm
  have hmono : (∫ t in (u - 1 / 2)..(u + 1 / 2), ‖D t‖ ^ 2) ≤
      ∫ t in (-B + u)..(B + u), ‖D t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t => sq_nonneg _))
    exact ((halasz_polynomial_continuous P _ freq).norm.pow 2).intervalIntegrable _ _
  exact hmono.trans hm

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszCauchyMeanSquare.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma halasz_polynomial_norm_le {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) :
    ‖mrtExponentialPolynomial S a freq t‖ ≤ ∑ i ∈ S, ‖a i‖ := by
  unfold mrtExponentialPolynomial
  exact (norm_sum_le _ _).trans (by
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl])

lemma halasz_cauchy_polynomial_integrable {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) :
    Integrable (fun t : ℝ => ‖mrtExponentialPolynomial S a freq t‖ ^ 2 * (1 + t ^ 2)⁻¹) := by
  have hc : Continuous (fun t : ℝ =>
      ‖mrtExponentialPolynomial S a freq t‖ ^ 2 * (1 + t ^ 2)⁻¹) := by
    apply ((halasz_polynomial_continuous S a freq).norm.pow 2).mul
    exact (continuous_const.add (continuous_id.pow 2)).inv₀
      (fun t => ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2))
  apply (integrable_inv_one_add_sq.const_mul ((∑ i ∈ S, ‖a i‖) ^ 2)).mono'
    hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (halasz_polynomial_norm_le S a freq t) 2)
    (by positivity)

lemma halasz_cauchy_integer_summable : Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹) := by
  have hsingle : Summable (fun k : ℤ => if k = 0 then (1 : ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    simp only [mem_singleton] at hk
    simp [hk]
  have hp := (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).add hsingle
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ hp
  intro k
  by_cases hk : k = 0
  · simp [hk]
  · rw [ite_eq_right hk, add_zero]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_ne_zero hk0)
      (show (k : ℝ) ^ 2 ≤ 1 + (k : ℝ) ^ 2 by linarith)

lemma halasz_cauchy_weight_window {k t : ℝ} (ht : t ∈ Set.Icc (k - 1 / 2) (k + 1 / 2)) :
    (1 + t ^ 2)⁻¹ ≤ 2 * (1 + k ^ 2)⁻¹ := by
  have hgap : (k - t) ^ 2 ≤ 1 / 4 := by
    have hp := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    nlinarith
  have hden : 1 + k ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (2 * t - k)]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hkpos : 0 < 1 + k ^ 2 := by positivity
  simpa only [div_eq_mul_inv, one_mul] using
    (div_le_div_iff₀ hpos hkpos).mpr (show (1 : ℝ) * (1 + k ^ 2) ≤ 2 * (1 + t ^ 2) by nlinarith)

theorem halasz_prime_mean_square_cauchy : ∃ C : ℝ, 0 < C ∧
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ a : ℕ → ℂ,
      (∫ t : ℝ, ‖mrtExponentialPolynomial P
        (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ))
        (fun p => -Real.log (p : ℝ)) t‖ ^ 2 * (1 + t ^ 2)⁻¹) ≤
        C * ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p) := by
  obtain ⟨C, hC, hm⟩ := halasz_prime_mean_square_unit
  let W := ∑' k : ℤ, (1 + (k : ℝ) ^ 2)⁻¹
  have hW : 0 ≤ W := tsum_nonneg (fun _ => by positivity)
  refine ⟨C * (1 + 2 * W), by positivity, ?_⟩
  intro P hP a
  let D := mrtExponentialPolynomial P
    (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ)) (fun p => -Real.log (p : ℝ))
  let M := ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)
  have hM : 0 ≤ M := sum_nonneg (fun p hp => mul_nonneg (sq_nonneg _)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _)))
  have hi : Integrable (fun t : ℝ => ‖D t‖ ^ 2 * (1 + t ^ 2)⁻¹) :=
    halasz_cauchy_polynomial_integrable P _ _
  have hs := hi.hasSum_intervalIntegral (-(1 / 2 : ℝ))
  have hb (k : ℤ) : (∫ t in (-(1 / 2 : ℝ) + k)..(-(1 / 2 : ℝ) + k + 1),
      ‖D t‖ ^ 2 * (1 + t ^ 2)⁻¹) ≤ (2 * C * M) * (1 + (k : ℝ) ^ 2)⁻¹ := by
    have he1 : -(1 / 2 : ℝ) + k = (k : ℝ) - 1 / 2 := by ring
    have he2 : -(1 / 2 : ℝ) + k + 1 = (k : ℝ) + 1 / 2 := by ring
    rw [he2, he1]
    have hc := (halasz_polynomial_continuous P
      (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ))
      (fun p => -Real.log (p : ℝ))).norm.pow 2
    calc
      _ ≤ ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2),
          (2 * (1 + (k : ℝ) ^ 2)⁻¹) * ‖D t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on (by linarith) hi.intervalIntegrable
          ((hc.const_mul _).intervalIntegrable _ _)
        intro t ht
        simpa only [D, Pi.pow_apply, mul_comm] using mul_le_mul_of_nonneg_left
          (halasz_cauchy_weight_window ht) (sq_nonneg ‖D t‖)
      _ = (2 * (1 + (k : ℝ) ^ 2)⁻¹) *
          ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), ‖D t‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (2 * (1 + (k : ℝ) ^ 2)⁻¹) * (C * M) :=
        mul_le_mul_of_nonneg_left (hm P hP a k) (by positivity)
      _ = _ := by ring
  have hsum := hs.summable.tsum_le_tsum hb (halasz_cauchy_integer_summable.mul_left (2 * C * M))
  rw [hs.tsum_eq, tsum_mul_left] at hsum
  change _ ≤ _
  change _ ≤ C * (1 + 2 * W) * M
  change _ ≤ 2 * C * M * W at hsum
  nlinarith

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszCauchySchwarz.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open MeasureTheory

lemma halasz_integral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) :
    (∫ t in a..b, f t * g t) ≤
      Real.sqrt (∫ t in a..b, f t ^ 2) * Real.sqrt (∫ t in a..b, g t ^ 2) := by
  let μ := volume.restrict (Set.Ioc a b)
  have hfm : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g μ := hg.aestronglyMeasurable
  have hfs : Integrable (fun t => f t ^ 2) μ :=
    ((hf.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hgs : Integrable (fun t => g t ^ 2) μ :=
    ((hg.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hfl : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfm).mpr hfs
  have hgl : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgm).mpr hgs
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0)
    (by simpa using hfl) (by simpa using hgl)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  simpa only [intervalIntegral.integral_of_le hab, μ] using h

lemma halasz_weighted_integral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b)
    (P Q : ℝ → ℂ) (hP : Continuous P) (hQ : Continuous Q) :
    (∫ t in a..b, ‖P t‖ * ‖Q t‖ / Real.sqrt (1 + t ^ 2)) ≤
      Real.sqrt (∫ t in a..b, ‖P t‖ ^ 2) *
        Real.sqrt (∫ t in a..b, ‖Q t‖ ^ 2 * (1 + t ^ 2)⁻¹) := by
  have hg : Continuous (fun t => ‖Q t‖ / Real.sqrt (1 + t ^ 2)) := by
    exact hQ.norm.div ((continuous_const.add (continuous_id.pow 2)).sqrt)
      (fun t => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have h := halasz_integral_cauchy_schwarz hab (fun t => ‖P t‖)
    (fun t => ‖Q t‖ / Real.sqrt (1 + t ^ 2)) hP.norm hg (fun _ => norm_nonneg _)
    (fun _ => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  have he (t : ℝ) : (‖Q t‖ / Real.sqrt (1 + t ^ 2)) ^ 2 =
      ‖Q t‖ ^ 2 * (1 + t ^ 2)⁻¹ := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    rfl
  simp_rw [he] at h
  simpa only [mul_div_assoc] using h

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFivePerronSeries.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex MeasureTheory Erdos970
open scoped BigOperators

lemma modFivePerron_term_kernel (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x : ℝ} (hx : 0 < x) (s : ℂ) :
    LSeries.term a s n * modFivePerronKernel x s =
      a n * modFivePerronKernel (x / (n : ℝ)) s := by
  rw [LSeries.term_of_ne_zero hn]
  unfold modFivePerronKernel
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n)]
  push_cast
  ring

lemma modFivePerron_term_integrable (a : ℕ → ℂ) (n : ℕ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Integrable (fun t : ℝ => LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp_rw [modFivePerron_term_kernel a hn hx]
    exact (modFivePerronKernel_integrable (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
      hσ).const_mul (a n)

lemma modFivePerron_term_norm (a : ℕ → ℂ) (n : ℕ) (x σ t : ℝ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖LSeries.term a (σ : ℂ) n‖ *
        ‖modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  simp only [norm_mul, LSeries.norm_term_eq, Complex.add_re, Complex.ofReal_re,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

theorem modFivePerron_series_interchange (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ)) :
    Erdos970.VerticalIntegral' (fun s => LSeries a s * modFivePerronKernel x s) σ =
      ∑' n : ℕ, Erdos970.VerticalIntegral'
        (fun s => LSeries.term a s n * modFivePerronKernel x s) σ := by
  have hi := modFivePerronKernel_integrable hx hσ
  have hterms := fun n => modFivePerron_term_integrable a n hx hσ
  have hnorm : Summable (fun n : ℕ => ∫ t : ℝ,
      ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
        modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    simp_rw [modFivePerron_term_norm, integral_const_mul]
    exact ha.norm.mul_right _
  have he := integral_tsum_of_summable_integral_norm hterms hnorm
  simp only [Erdos970.VerticalIntegral', Erdos970.VerticalIntegral, smul_eq_mul]
  rw [tsum_mul_left, tsum_mul_left, he]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => tsum_mul_right.symm

lemma modFivePerron_term_value (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (hxn : x ≠ (n : ℝ)) :
    Erdos970.VerticalIntegral' (fun s => LSeries.term a s n * modFivePerronKernel x s) σ =
      if (n : ℝ) < x then a n * ((1 - (n : ℝ) / x : ℝ) : ℂ) else 0 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hk : (fun s => LSeries.term a s n * modFivePerronKernel x s) =
      fun s => a n * modFivePerronKernel (x / (n : ℝ)) s := by
    funext s
    exact modFivePerron_term_kernel a hn hx s
  rw [hk]
  have hconst : Erdos970.VerticalIntegral' (fun s => a n * modFivePerronKernel (x / (n : ℝ)) s) σ =
      a n * Erdos970.VerticalIntegral' (modFivePerronKernel (x / (n : ℝ))) σ := by
    simp only [Erdos970.VerticalIntegral', Erdos970.VerticalIntegral, smul_eq_mul, integral_const_mul]
    ring
  rw [hconst]
  by_cases hnlt : (n : ℝ) < x
  · rw [ite_eq_left hnlt]
    have hp := modFivePerron_gt_one ((one_lt_div hn').mpr hnlt) hσ
    change Erdos970.VerticalIntegral' (modFivePerronKernel (x / (n : ℝ))) σ = _ at hp
    rw [hp]
    congr 1
    push_cast
    field_simp
  · rw [ite_eq_right hnlt]
    have hlt : x < (n : ℝ) := lt_of_le_of_ne (le_of_not_gt hnlt) hxn
    have hp := modFivePerron_lt_one (div_pos hx hn') ((div_lt_one hn').mpr hlt) hσ
    change Erdos970.VerticalIntegral' (modFivePerronKernel (x / (n : ℝ))) σ = 0 at hp
    rw [hp, mul_zero]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveSmoothedPsi.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex MeasureTheory Finset Erdos970
open scoped BigOperators Classical

noncomputable def modFiveSmoothedPsi (χ : DirichletCharacter ℂ 5) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊,
    modFiveMangoldtTwist χ n * ((1 - (n : ℝ) / x : ℝ) : ℂ)

theorem modFivePerron_finite_sum (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ))
    (hxnat : ∀ n : ℕ, x ≠ (n : ℝ)) :
    Erdos970.VerticalIntegral' (fun s => LSeries a s * modFivePerronKernel x s) σ =
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((1 - (n : ℝ) / x : ℝ) : ℂ) := by
  rw [modFivePerron_series_interchange a hx hσ ha]
  have hz : ∀ n ∉ Icc 1 ⌊x⌋₊,
      Erdos970.VerticalIntegral' (fun s => LSeries.term a s n * modFivePerronKernel x s) σ = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      simp [Erdos970.VerticalIntegral', Erdos970.VerticalIntegral]
    · rw [modFivePerron_term_value a hn0 hx hσ (hxnat n)]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hnlarge : ⌊x⌋₊ < n := by
        by_contra! h
        exact hn (mem_Icc.mpr ⟨hn1, h⟩)
      have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt hnlarge
      exact ite_eq_right (not_lt.mpr hxn.le)
  rw [tsum_eq_sum hz]
  apply sum_congr rfl
  intro n hn
  have hn1 := (mem_Icc.mp hn).1
  have hn0 : n ≠ 0 := by omega
  rw [modFivePerron_term_value a hn0 hx hσ (hxnat n)]
  have hnle : (n : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hx.le)
  have hnlt : (n : ℝ) < x := lt_of_le_of_ne hnle (hxnat n).symm
  rw [ite_eq_left hnlt]

set_option maxHeartbeats 1200000 in
theorem modFiveSmoothedPsi_perron (χ : DirichletCharacter ℂ 5) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hxnat : ∀ n : ℕ, x ≠ (n : ℝ)) :
    modFiveSmoothedPsi χ x =
      Erdos970.VerticalIntegral' (fun s =>
        (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) *
          modFivePerronKernel x s) σ := by
  have ha : LSeriesSummable (modFiveMangoldtTwist χ) (σ : ℂ) :=
    χ.LSeriesSummable_twist_vonMangoldt (by simpa using hσ)
  rw [modFiveSmoothedPsi, ← modFivePerron_finite_sum (modFiveMangoldtTwist χ) hx
    (by linarith) ha hxnat]
  simp only [Erdos970.VerticalIntegral', Erdos970.VerticalIntegral]
  apply congrArg (fun z : ℂ => (1 / (2 * Real.pi * Complex.I)) • (Complex.I • z))
  apply integral_congr_ae
  filter_upwards [] with t
  have hs : 1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero] using hσ
  rw [modFive_twisted_series_logderiv χ hs]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveRightBound.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex ArithmeticFunction Erdos970
open scoped BigOperators

lemma modFive_mangoldt_norm (χ : DirichletCharacter ℂ 5) (n : ℕ) :
    ‖modFiveMangoldtTwist χ n‖ ≤ ‖(vonMangoldt n : ℂ)‖ := by
  unfold modFiveMangoldtTwist
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans_eq
    (one_mul _)

lemma modFive_logderiv_right_domination (χ : DirichletCharacter ℂ 5)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs : 1 < s.re := by simpa [s] using hσ
  have hsum := χ.LSeriesSummable_twist_vonMangoldt hs
  have hsum0 := LSeriesSummable_vonMangoldt (s := (σ : ℂ)) hσ
  have hterm (n : ℕ) : ‖LSeries.term (modFiveMangoldtTwist χ) s n‖ ≤
      ‖LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n‖ := by
    have he : ‖LSeries.term (modFiveMangoldtTwist χ) s n‖ =
        ‖LSeries.term (modFiveMangoldtTwist χ) (σ : ℂ) n‖ := by
      simp only [LSeries.norm_term_eq, s, add_re, ofReal_re, mul_I_re, ofReal_im,
        neg_zero, add_zero]
    rw [he]
    exact LSeries.norm_term_le _ (modFive_mangoldt_norm χ n)
  have heq : (∑' n, ‖LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n‖) =
      ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
    rw [Erdos970.helper_norm_neg_logDeriv_eq_tsum_norm σ hσ]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp
    · rw [LSeries.term_of_ne_zero hn]
  rw [← modFive_twisted_series_logderiv χ hs]
  change ‖∑' n, LSeries.term (modFiveMangoldtTwist χ) s n‖ ≤ _
  exact (norm_tsum_le_tsum_norm hsum.norm).trans
    ((hsum.norm.tsum_le_tsum hterm hsum0.norm).trans_eq heq)


theorem modFive_logderiv_right_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5) (δ t : ℝ), 0 < δ →
      ‖-deriv (DirichletCharacter.LFunction χ) (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
        DirichletCharacter.LFunction χ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          1 / δ + C := by
  obtain ⟨C, hC, hbound⟩ := Erdos970.Z0bound_const
  refine ⟨C, lt_trans zero_lt_one hC, ?_⟩
  intro χ δ t hδ
  have hmain := modFive_logderiv_right_domination χ (by linarith : 1 < 1 + δ) t
  have hz := hbound δ hδ
  have hz' : ‖-deriv riemannZeta (((1 + δ : ℝ) : ℂ)) /
      riemannZeta (((1 + δ : ℝ) : ℂ)) - 1 / (δ : ℂ)‖ ≤ C := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one, Erdos970.logDerivZeta, neg_div] using hz
  have hn : ‖(1 : ℂ) / (δ : ℂ)‖ = 1 / δ := by
    simp [abs_of_pos hδ]
  have hb := norm_le_insert' (-deriv riemannZeta (((1 + δ : ℝ) : ℂ)) /
      riemannZeta (((1 + δ : ℝ) : ℂ))) (1 / (δ : ℂ))
  exact hmain.trans (hb.trans (by rw [hn]; linarith))

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveVerticalTails.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex MeasureTheory Set Erdos970

lemma modFive_inverse_square_tail {f : ℝ → ℂ} {T D : ℝ}
    (hT : 0 < T) (hbound : ∀ t ∈ Ioi T, ‖f t‖ ≤ D / t ^ 2) :
    ‖∫ t in Ioi T, f t‖ ≤ D / T := by
  have hi : IntegrableOn (fun t : ℝ => D * t ^ (-2 : ℝ)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT).const_mul D
  have he : (∫ t in Ioi T, D * t ^ (-2 : ℝ)) = D / T := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  apply (norm_integral_le_of_norm_le hi ?_).trans_eq he
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  convert hbound t ht using 1
  rw [Real.rpow_neg (le_of_lt (hT.trans ht)), Real.rpow_two, div_eq_mul_inv]

lemma modFive_vertical_tails {f : ℂ → ℂ} {σ T D : ℝ}
    (hT : 0 < T)
    (hf : Integrable (fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * Complex.I)))
    (hbound : ∀ t : ℝ, T ≤ |t| →
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ D / t ^ 2) :
    ‖Erdos970.VerticalIntegral f σ - Erdos970.VIntegral f σ (-T) T‖ ≤ 2 * D / T := by
  have hup : ‖∫ t in Ioi T, f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ D / T := by
    apply modFive_inverse_square_tail hT
    intro t ht
    exact hbound t (by rw [abs_of_pos (hT.trans ht)]; exact ht.le)
  have hdown : ‖∫ t in Iic (-T), f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ D / T := by
    rw [← integral_comp_neg_Ioi T]
    apply modFive_inverse_square_tail hT
    intro t ht
    have hb := hbound (-t) (by rw [abs_neg, abs_of_pos (hT.trans ht)]; exact ht.le)
    simpa only [neg_sq] using hb
  have he := Erdos970.verticalIntegral_split_three (f := f) (σ := σ) (-T) T hf
  rw [he]
  have halg (a b c : ℂ) : a + b + c - b = a + c := by ring
  rw [halg]
  calc
    _ ≤ ‖Complex.I • (∫ t in Iic (-T), f ((σ : ℂ) + (t : ℂ) * Complex.I))‖ +
        ‖Complex.I • (∫ t in Ici T, f ((σ : ℂ) + (t : ℂ) * Complex.I))‖ := norm_add_le _ _
    _ = ‖∫ t in Iic (-T), f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
        ‖∫ t in Ioi T, f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [norm_smul, norm_smul, norm_I, one_mul, one_mul, integral_Ici_eq_integral_Ioi]
    _ ≤ D / T + D / T := add_le_add hdown hup
    _ = _ := by ring

lemma modFive_perron_integrable (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {x σ B : ℝ} (hx : 0 < x) (hσ : 1 < σ) (hB : 0 ≤ B)
    (hbound : ∀ t : ℝ,
      ‖-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B) :
    Integrable (fun t : ℝ => modFivePerronIntegrand χ x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hc : Continuous (fun t : ℝ =>
      modFivePerronIntegrand χ x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hsr : 1 ≤ ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hσ.le
    have hn := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hsr
    have h0 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, zero_re] at hr
      linarith
    have h1 : (σ : ℂ) + (t : ℂ) * Complex.I + 1 ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
        one_re, zero_re] at hr
      linarith
    have hline : ContinuousAt (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) t := by
      fun_prop
    exact (modFive_perron_integrand_differentiableAt χ hχ hx hn h0 h1).continuousAt.comp (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) hline
  have hi : Integrable (fun t : ℝ => B * (4 * x ^ σ / (1 + t ^ 2))) := by
    simpa only [div_eq_mul_inv, mul_assoc] using
      (integrable_inv_one_add_sq.const_mul (B * (4 * x ^ σ)))
  apply hi.mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    rw [modFivePerronIntegrand, norm_mul]
    exact mul_le_mul (hbound t) (modFive_perron_kernel_vertical hx (by linarith) t)
      (norm_nonneg _) hB

theorem modFive_perron_tail_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ δ x T : ℝ,
      0 < δ → 0 < x → 0 < T →
      ‖Erdos970.VerticalIntegral (modFivePerronIntegrand χ x) (1 + δ) -
        Erdos970.VIntegral (modFivePerronIntegrand χ x) (1 + δ) (-T) T‖ ≤
          2 * (1 / δ + C) * x ^ (1 + δ) / T := by
  obtain ⟨C, hC, hb⟩ := modFive_logderiv_right_bound
  refine ⟨C, hC, ?_⟩
  intro χ hχ δ x T hδ hx hT
  have hB : 0 ≤ 1 / δ + C := by positivity
  have hi := modFive_perron_integrable χ hχ hx (by linarith : 1 < 1 + δ) hB
    (hb χ δ · hδ)
  have ht := modFive_vertical_tails hT hi (D := (1 / δ + C) * x ^ (1 + δ)) ?_
  · simpa only [mul_assoc] using ht
  intro t ht
  have ht0 : t ≠ 0 := by intro he; simp [he] at ht; linarith
  rw [modFivePerronIntegrand, norm_mul]
  exact (mul_le_mul (hb χ δ t hδ) (modFive_perron_kernel_horizontal hx (1 + δ) ht0)
    (norm_nonneg _) hB).trans_eq (by ring)

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveSmoothedContour.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex Erdos970

lemma modFive_perron_normalization : ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ ≤ 1 := by
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  simp only [norm_div, norm_one, norm_mul, norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
  exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr hp

theorem modFive_smoothed_contour_bound : ∃ a C D : ℝ,
    0 < a ∧ a ≤ 1 / 4 ∧ 0 < C ∧ 0 < D ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ T x δ : ℝ,
      2 ≤ T → 1 ≤ x → 0 < δ → δ ≤ 1 →
      (∀ n : ℕ, x ≠ (n : ℝ)) →
      ‖modFiveSmoothedPsi χ x‖ ≤
        4 * Real.pi * C * Real.log (T + 2) ^ 2 * x ^ (1 - a / Real.log (T + 2)) +
          4 * C * Real.log (T + 2) ^ 2 * x ^ (1 + δ) / T ^ 2 +
          2 * (1 / δ + D) * x ^ (1 + δ) / T := by
  obtain ⟨a, C, ha, ha4, hC, hfinite⟩ := modFive_finite_perron_shift
  obtain ⟨D, hD, htail⟩ := modFive_perron_tail_bound
  refine ⟨a, C, D, ha, ha4, hC, hD, ?_⟩
  intro χ hχ T x δ hT hx hδ hδ1 hxnat
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hH : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hleft : 1 - a / Real.log (T + 2) ≤ 1 + δ := by
    have hd := div_nonneg ha.le hH.le
    linarith
  have hfin := hfinite χ hχ T x (1 + δ) hT hx hleft (by linarith)
  have hta := htail χ hχ δ x T hδ hxpos (by linarith)
  have hlength : 1 + δ - (1 - a / Real.log (T + 2)) ≤ 2 := by
    have hlog : 1 / 2 ≤ Real.log (T + 2) := by
      simpa only [abs_of_nonneg (by linarith : 0 ≤ T)] using modFive_log_height_ge_half T
    have hdiv : a / Real.log (T + 2) ≤ 1 := (div_le_one hH).mpr (by linarith)
    linarith
  have hfin' : ‖Erdos970.VIntegral (modFivePerronIntegrand χ x) (1 + δ) (-T) T‖ ≤
      4 * Real.pi * C * Real.log (T + 2) ^ 2 * x ^ (1 - a / Real.log (T + 2)) +
        4 * C * Real.log (T + 2) ^ 2 * x ^ (1 + δ) / T ^ 2 := by
    apply hfin.trans
    apply add_le_add le_rfl
    calc
      _ ≤ 2 * 2 * (C * Real.log (T + 2) ^ 2 * x ^ (1 + δ) / T ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlength (by norm_num))
          (by positivity)
      _ = _ := by ring
  have hvert : ‖Erdos970.VerticalIntegral (modFivePerronIntegrand χ x) (1 + δ)‖ ≤
      ‖Erdos970.VIntegral (modFivePerronIntegrand χ x) (1 + δ) (-T) T‖ +
        2 * (1 / δ + D) * x ^ (1 + δ) / T := by
    exact (norm_le_insert' _ _).trans (add_le_add le_rfl hta)
  rw [modFiveSmoothedPsi_perron χ hxpos (by linarith : 1 < 1 + δ) hxnat]
  change ‖(1 / (2 * Real.pi * Complex.I)) •
    Erdos970.VerticalIntegral (modFivePerronIntegrand χ x) (1 + δ)‖ ≤ _
  rw [norm_smul]
  calc
    _ ≤ ‖Erdos970.VerticalIntegral (modFivePerronIntegrand χ x) (1 + δ)‖ :=
      (mul_le_mul_of_nonneg_right modFive_perron_normalization (norm_nonneg _)).trans_eq
        (one_mul _)
    _ ≤ _ := hvert.trans (add_le_add hfin' le_rfl)

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFivePerronParameters.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Filter

lemma modFive_perron_height {y : ℝ} (hy : 2 ≤ y) :
    2 ≤ Real.exp y ∧ y ≤ Real.log (Real.exp y + 2) ∧
      Real.log (Real.exp y + 2) ≤ 2 * y := by
  have he : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  refine ⟨he, ?_, ?_⟩
  · simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos y) (by linarith : Real.exp y ≤ Real.exp y + 2)
  · have hh : Real.exp y + 2 ≤ Real.exp (2 * y) := by
      rw [show 2 * y = y + y by ring, Real.exp_add]
      nlinarith
    simpa only [Real.log_exp] using Real.log_le_log (by positivity) hh

lemma modFive_perron_right_power {y : ℝ} (hy : 0 < y) :
    (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) = Real.exp (y ^ 2 + 1) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  field_simp

lemma modFive_perron_left_power {a y H : ℝ} (ha : 0 ≤ a) (hy : 0 < y)
    (hH : 0 < H) (hHle : H ≤ 2 * y) :
    (Real.exp (y ^ 2)) ^ (1 - a / H) ≤ Real.exp (y ^ 2 - a * y / 2) := by
  have hq : y / 2 ≤ y ^ 2 / H := (le_div_iff₀ hH).mpr (by nlinarith)
  have hm := mul_le_mul_of_nonneg_left hq ha
  have he : a * (y ^ 2 / H) = y ^ 2 * (a / H) := by ring
  rw [he] at hm
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  apply Real.exp_le_exp.mpr
  nlinarith

lemma modFive_perron_polynomial_absorption (K c : ℝ) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, K * y ^ 2 * Real.exp (1 - c * y) ≤ 1 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).const_mul
    (K * Real.exp 1)
  simp only [mul_zero] at ht
  have he : (fun y : ℝ => K * y ^ 2 * Real.exp (1 - c * y)) =
      (fun y : ℝ => (K * Real.exp 1) * (y ^ (2 : ℝ) * Real.exp (-c * y))) := by
    funext y
    rw [Real.rpow_two, show 1 - c * y = 1 + (-c * y) by ring, Real.exp_add]
    ring
  rw [← he] at ht
  exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => h.le

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveSmoothedDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Filter

lemma modFive_contour_parameter_bound {a C D y : ℝ}
    (ha : 0 < a) (ha4 : a ≤ 1 / 4) (hC : 0 < C) (hD : 0 < D) (hy : 2 ≤ y) :
    4 * Real.pi * C * Real.log (Real.exp y + 2) ^ 2 *
        (Real.exp (y ^ 2)) ^ (1 - a / Real.log (Real.exp y + 2)) +
      4 * C * Real.log (Real.exp y + 2) ^ 2 *
        (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / (Real.exp y) ^ 2 +
      2 * (1 / (1 / y ^ 2) + D) *
        (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / Real.exp y ≤
      (16 * Real.pi * C + 16 * C + 2 * (1 + D)) * y ^ 2 *
        Real.exp (y ^ 2 + 1 - a * y / 2) := by
  have hyp : 0 < y := by linarith
  obtain ⟨_, hHlo, hHhi⟩ := modFive_perron_height hy
  have hHpos : 0 < Real.log (Real.exp y + 2) := hyp.trans_le hHlo
  have hHsq : Real.log (Real.exp y + 2) ^ 2 ≤ 4 * y ^ 2 := by
    convert pow_le_pow_left₀ hHpos.le hHhi 2 using 1; ring
  have hleft := modFive_perron_left_power ha.le hyp hHpos hHhi
  have hright := modFive_perron_right_power hyp
  have hheight : (Real.exp y) ^ 2 = Real.exp (2 * y) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  let F := Real.exp (y ^ 2 + 1 - a * y / 2)
  have hF : 0 ≤ F := (Real.exp_pos _).le
  have h1 : 4 * Real.pi * C * Real.log (Real.exp y + 2) ^ 2 *
      (Real.exp (y ^ 2)) ^ (1 - a / Real.log (Real.exp y + 2)) ≤
        (16 * Real.pi * C * y ^ 2) * F := by
    have hp : (Real.exp (y ^ 2)) ^ (1 - a / Real.log (Real.exp y + 2)) ≤ F :=
      hleft.trans (Real.exp_le_exp.mpr (by linarith))
    have hc : 4 * Real.pi * C * Real.log (Real.exp y + 2) ^ 2 ≤
        16 * Real.pi * C * y ^ 2 := by
      convert mul_le_mul_of_nonneg_left hHsq
        (by positivity : 0 ≤ 4 * Real.pi * C) using 1; ring
    exact mul_le_mul hc hp (Real.rpow_nonneg (Real.exp_pos _).le _)
      (by positivity)
  have h2 : 4 * C * Real.log (Real.exp y + 2) ^ 2 *
      (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / (Real.exp y) ^ 2 ≤
        (16 * C * y ^ 2) * F := by
    have he : Real.exp (y ^ 2 + 1 - 2 * y) ≤ F := by
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [hright, hheight, mul_div_assoc, ← Real.exp_sub]
    have hc : 4 * C * Real.log (Real.exp y + 2) ^ 2 ≤ 16 * C * y ^ 2 := by
      convert mul_le_mul_of_nonneg_left hHsq (by positivity : 0 ≤ 4 * C)
        using 1; ring
    exact mul_le_mul hc
      he (Real.exp_pos _).le (by positivity)
  have h3 : 2 * (1 / (1 / y ^ 2) + D) *
      (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / Real.exp y ≤
        (2 * (1 + D) * y ^ 2) * F := by
    have he : Real.exp (y ^ 2 + 1 - y) ≤ F := by
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [one_div_one_div, hright, mul_div_assoc, ← Real.exp_sub]
    have hysq : 1 ≤ y ^ 2 := by nlinarith
    have hc : 2 * (y ^ 2 + D) ≤ 2 * (1 + D) * y ^ 2 := by
      nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hysq)]
    exact mul_le_mul hc
      he (Real.exp_pos _).le (by positivity)
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp [F]; ring)

theorem modFive_smoothed_decay_exp_square : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ y : ℝ in atTop, ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 →
      (∀ n : ℕ, Real.exp (y ^ 2) ≠ (n : ℝ)) →
      ‖modFiveSmoothedPsi χ (Real.exp (y ^ 2))‖ ≤ Real.exp (y ^ 2 - c * y) := by
  obtain ⟨a, C, D, ha, ha4, hC, hD, hbound⟩ := modFive_smoothed_contour_bound
  let c := a / 4
  let K := 16 * Real.pi * C + 16 * C + 2 * (1 + D)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), modFive_perron_polynomial_absorption K c hc]
    with y hy hpoly χ hχ hxnat
  have hyp : 0 < y := by linarith
  have hδ : 0 < 1 / y ^ 2 := by positivity
  have hδ1 : 1 / y ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hx1 : 1 ≤ Real.exp (y ^ 2) := Real.one_le_exp (sq_nonneg y)
  have hmain := hbound χ hχ (Real.exp y) (Real.exp (y ^ 2)) (1 / y ^ 2)
    (modFive_perron_height hy).1 hx1 hδ hδ1 hxnat
  have hnum := modFive_contour_parameter_bound ha ha4 hC hD hy
  apply (hmain.trans hnum).trans
  have he : K * y ^ 2 * Real.exp (y ^ 2 + 1 - a * y / 2) =
      (K * y ^ 2 * Real.exp (1 - c * y)) * Real.exp (y ^ 2 - c * y) := by
    have hexp : y ^ 2 + 1 - a * y / 2 = (1 - c * y) + (y ^ 2 - c * y) := by
      dsimp [c]
      ring
    rw [hexp, Real.exp_add]
    ring
  change K * y ^ 2 * Real.exp (y ^ 2 + 1 - a * y / 2) ≤ _
  rw [he]
  exact (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans_eq (one_mul _)

theorem modFive_smoothed_decay : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℝ in atTop, ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 →
      (∀ n : ℕ, x ≠ (n : ℝ)) →
      ‖modFiveSmoothedPsi χ x‖ ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, hbound⟩ := modFive_smoothed_decay_exp_square
  refine ⟨c, hc, ?_⟩
  have hcomp := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually hbound
  filter_upwards [hcomp, eventually_ge_atTop (1 : ℝ)] with x hmain hx χ hχ hxnat
  dsimp only [Function.comp_def] at hmain
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hs : Real.sqrt (Real.log x) ^ 2 = Real.log x :=
    Real.sq_sqrt (Real.log_nonneg hx)
  have hb := hmain χ hχ (by simpa only [hs, Real.exp_log hxpos] using hxnat)
  simpa only [hs, Real.exp_log hxpos, sub_eq_add_neg, Real.exp_add,
    neg_mul] using hb

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszLogMean.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset

lemma halasz_sum_log_factorial (N : ℕ) :
    (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) = Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring

lemma halasz_sum_log_gap (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, (Real.log (N : ℝ) - Real.log (n : ℝ))) ≤ N := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, halasz_sum_log_factorial]
  have hst := Stirling.le_log_factorial_stirling (Nat.ne_zero_of_lt hN)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlogpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  simp only [Nat.add_sub_cancel] at *
  linarith

lemma halasz_logarithmic_sum_error (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) (hN : 1 ≤ N) :
    ‖(∑ n ∈ Icc 1 N, f n) * (Real.log (N : ℝ) : ℂ) -
      ∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)‖ ≤ (N : ℝ) := by
  let S := ∑ n ∈ Icc 1 N, f n
  let W := ∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)
  have he : S * (Real.log (N : ℝ) : ℂ) - W =
      ∑ n ∈ Icc 1 N, f n * ((Real.log (N : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) := by
    dsimp [S, W]
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum ?_).trans (halasz_sum_log_gap N hN)
  intro n hn
  have hn' := mem_Icc.mp hn
  have hlog : 0 ≤ Real.log (N : ℝ) - Real.log (n : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hn'.1) (by exact_mod_cast hn'.2))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  exact mul_le_of_le_one_left hlog (hf n hn'.1)

theorem halasz_logarithmic_mean_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)‖ + N := by
  let S := ∑ n ∈ Icc 1 N, f n
  let W := ∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)
  have hgap := halasz_logarithmic_sum_error f hf N hN
  have hh := norm_add_le W (S * (Real.log (N : ℝ) : ℂ) - W)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hnorm : ‖S * (Real.log (N : ℝ) : ℂ)‖ = Real.log (N : ℝ) * ‖S‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogN, mul_comm]
  rw [add_sub_cancel, hnorm] at hh
  exact hh.trans (add_le_add le_rfl hgap)

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszPrimeConvolution.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszPrimeConvolution (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ p ∈ (Icc 1 N).filter Nat.Prime,
    (Real.log (p : ℝ) : ℂ) * f p * (∑ m ∈ Icc 1 (N / p), f m)

lemma halasz_log_sum_rows (f : ℕ → ℂ)
    (hf : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)) =
      ∑ d ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt d : ℂ) * f d *
        (∑ m ∈ Icc 1 (N / d), f m) := by
  rw [halasz_logarithmic_sum f hf N, halasz_hyperbola_rows
    (fun a b => (ArithmeticFunction.vonMangoldt a : ℂ) * f a * f b) N]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]

lemma halasz_prime_convolution_difference (f : ℕ → ℂ)
    (hf : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)) - halaszPrimeConvolution f N =
      ∑ d ∈ Icc 1 N, (halaszPrimePowerWeight d : ℂ) * f d *
        (∑ m ∈ Icc 1 (N / d), f m) := by
  rw [halasz_log_sum_rows f hf N, halaszPrimeConvolution, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  by_cases hd : d.Prime
  · simp [hd, halaszPrimePowerWeight, ArithmeticFunction.vonMangoldt_apply_prime hd]
  · simp [hd, halaszPrimePowerWeight]


theorem halasz_log_sum_prime_error (f : ℕ → ℂ) (hbound : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) (N : ℕ) :
    ‖(∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)) - halaszPrimeConvolution f N‖ ≤
      (N : ℝ) * halaszPrimePowerConstant := by
  rw [halasz_prime_convolution_difference f hmul N]
  exact halasz_prime_power_error f hbound N

theorem halasz_prime_convolution_mean_bound (f : ℕ → ℂ) (hbound : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖halaszPrimeConvolution f N‖ + (halaszPrimePowerConstant + 1) * (N : ℝ) := by
  have he := halasz_log_sum_prime_error f hbound hmul N
  have ht := norm_add_le (halaszPrimeConvolution f N)
    ((∑ n ∈ Icc 1 N, f n * (Real.log (n : ℝ) : ℂ)) - halaszPrimeConvolution f N)
  rw [add_sub_cancel] at ht
  have hh := halasz_logarithmic_mean_bound f hbound N hN
  linarith

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszInnerApproximation.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset

lemma halasz_prime_log_approximation (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (M : ℕ) (hM : 1 ≤ M) :
    ‖(∑ n ∈ Icc 1 M, f n) * (Real.log (M : ℝ) : ℂ) -
      halaszPrimeConvolution f M‖ ≤ (halaszPrimePowerConstant + 1) * (M : ℝ) := by
  have he := halasz_logarithmic_sum_error f hf M hM
  have hp := halasz_log_sum_prime_error f hf hmul M
  have ht := norm_add_le
    ((∑ n ∈ Icc 1 M, f n) * (Real.log (M : ℝ) : ℂ) -
      ∑ n ∈ Icc 1 M, f n * (Real.log (n : ℝ) : ℂ))
    ((∑ n ∈ Icc 1 M, f n * (Real.log (n : ℝ) : ℂ)) -
      halaszPrimeConvolution f M)
  rw [sub_add_sub_cancel] at ht
  linarith

lemma halasz_prime_inner_approximation (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (M : ℕ) (hM : 2 ≤ M) :
    ‖(∑ n ∈ Icc 1 M, f n) - halaszPrimeConvolution f M / (Real.log (M : ℝ) : ℂ)‖ ≤
      (halaszPrimePowerConstant + 1) * (M : ℝ) / Real.log (M : ℝ) := by
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hc : (Real.log (M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hlog
  have he : (∑ n ∈ Icc 1 M, f n) -
      halaszPrimeConvolution f M / (Real.log (M : ℝ) : ℂ) =
      ((∑ n ∈ Icc 1 M, f n) * (Real.log (M : ℝ) : ℂ) -
        halaszPrimeConvolution f M) / (Real.log (M : ℝ) : ℂ) := by
    field_simp
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog]
  exact div_le_div_of_nonneg_right (halasz_prime_log_approximation f hf hmul M (by omega))
    (le_of_lt hlog)

noncomputable def halaszInnerErrorConstant : ℝ :=
  halaszPrimePowerConstant + 1 + Real.log 2

lemma halaszInnerErrorConstant_nonneg : 0 ≤ halaszInnerErrorConstant := by
  unfold halaszInnerErrorConstant
  have hC := halaszPrimePowerConstant_nonneg
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith


lemma halasz_real_log_approximation (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (M : ℕ) (hM : 1 ≤ M) {x : ℝ} (hMx : (M : ℝ) ≤ x) (hxM : x ≤ 2 * M) :
    ‖(∑ n ∈ Icc 1 M, f n) * (Real.log x : ℂ) -
      halaszPrimeConvolution f M‖ ≤ halaszInnerErrorConstant * x := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hx0 : 0 < x := hM0.trans_le hMx
  have hlog0 : 0 ≤ Real.log x - Real.log (M : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log hM0 hMx)
  have hlog2 : Real.log x - Real.log (M : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_log hx0 hxM
    rw [Real.log_mul (by norm_num) hM0.ne'] at h
    linarith
  have he : (∑ n ∈ Icc 1 M, f n) * (Real.log x : ℂ) -
      halaszPrimeConvolution f M =
      (∑ n ∈ Icc 1 M, f n) * ((Real.log x - Real.log (M : ℝ) : ℝ) : ℂ) +
      ((∑ n ∈ Icc 1 M, f n) * (Real.log (M : ℝ) : ℂ) -
        halaszPrimeConvolution f M) := by push_cast; ring
  rw [he]
  calc
    _ ≤ ‖(∑ n ∈ Icc 1 M, f n) * ((Real.log x - Real.log (M : ℝ) : ℝ) : ℂ)‖ +
        ‖(∑ n ∈ Icc 1 M, f n) * (Real.log (M : ℝ) : ℂ) -
          halaszPrimeConvolution f M‖ := norm_add_le _ _
    _ ≤ (M : ℝ) * Real.log 2 + (halaszPrimePowerConstant + 1) * M := by
      apply add_le_add _ (halasz_prime_log_approximation f hf hmul M hM)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]
      exact mul_le_mul (halasz_bounded_prefix_norm f hf M) hlog2 hlog0 (Nat.cast_nonneg _)
    _ = halaszInnerErrorConstant * (M : ℝ) := by unfold halaszInnerErrorConstant; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hMx halaszInnerErrorConstant_nonneg

lemma halasz_real_inner_approximation (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (M : ℕ) (hM : 1 ≤ M) {x : ℝ} (hx : 1 < x)
    (hMx : (M : ℝ) ≤ x) (hxM : x ≤ 2 * M) :
    ‖(∑ n ∈ Icc 1 M, f n) - halaszPrimeConvolution f M / (Real.log x : ℂ)‖ ≤
      halaszInnerErrorConstant * x / Real.log x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hc : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hlog
  have he : (∑ n ∈ Icc 1 M, f n) - halaszPrimeConvolution f M / (Real.log x : ℂ) =
      ((∑ n ∈ Icc 1 M, f n) * (Real.log x : ℂ) -
        halaszPrimeConvolution f M) / (Real.log x : ℂ) := by field_simp
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog]
  exact div_le_div_of_nonneg_right (halasz_real_log_approximation f hf hmul M hM hMx hxM)
    hlog.le

end TwoPointCorrelations

end OAI

end
