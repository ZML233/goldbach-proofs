import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogarithmicAvoidanceRecurrence
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeDivisorReciprocals
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ChernoffParameters.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem exists_prefix_tilt {τ : ℝ} (hτ : 0 < τ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ τ ∧ s ≤ 1 / 10 ∧ Real.exp s ≤ 2 ∧ Real.exp (-s) ≤ 2 ∧
      ∀ g : ℝ, 0 ≤ g → g ≤ 1 →
        -s * τ + (g / 2) * (Real.exp s - 1 - s) ≤ -s * τ / 2 ∧
        -s * τ + (g / 2) * (Real.exp (-s) - 1 + s) ≤ -s * τ / 2 := by
  let s := min τ (1 / 10 : ℝ)
  have hs : 0 < s := lt_min hτ (by norm_num)
  have hsτ : s ≤ τ := min_le_left _ _
  have hs1 : s ≤ 1 / 10 := min_le_right _ _
  have hp := Real.abs_exp_sub_one_sub_id_le (show |s| ≤ 1 by rw [abs_of_pos hs]; linarith)
  have hn := Real.abs_exp_sub_one_sub_id_le (show |-s| ≤ 1 by rw [abs_neg, abs_of_pos hs]; linarith)
  have hp0 : 0 ≤ Real.exp s - 1 - s := by linarith [Real.add_one_le_exp s]
  have hn0 : 0 ≤ Real.exp (-s) - 1 + s := by linarith [Real.add_one_le_exp (-s)]
  have hp2 := (abs_le.mp hp).2
  have hn2 := (abs_le.mp hn).2
  refine ⟨s, hs, hsτ, hs1, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (s - 1 / 10)]
  · calc
      Real.exp (-s) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2 := by norm_num
  · intro g hg hg1
    have hst := mul_nonneg hs.le (sub_nonneg.mpr hsτ)
    constructor
    · have hmul := mul_nonneg (sub_nonneg.mpr hg1) hp0
      nlinarith
    · have hmul := mul_nonneg (sub_nonneg.mpr hg1) hn0
      nlinarith

theorem tail_tilt_margin :
    0 < (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 10 : ℝ))) - (2 / 5 : ℝ) * (1 / 10) := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |-(1 / 10 : ℝ)| ≤ 1 by norm_num))).2
  norm_num at h ⊢
  linarith


theorem regularity_prefix_chernoff_decay
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {τ : ℝ} (hτ : 0 < τ) :
    ∃ s : ℝ, 0 < s ∧ Real.exp s ≤ 2 ∧ Real.exp (-s) ≤ 2 ∧
      ∀ c g : ℝ, 0 < c → 0 < g → g ≤ 1 →
      Tendsto (fun B : ℕ => Real.exp (-s * (g / 2 + τ) * auxiliaryLogLength B +
        ((Real.exp s - 1) / 2) *
          (∑ p ∈ largePrimeSet (Real.exp (c * (B : ℝ) ^ g)) (auxiliaryCutoff B), 1 / (p : ℝ))))
        atTop (𝓝 0) ∧
      Tendsto (fun B : ℕ => Real.exp (s * (g / 2 - τ) * auxiliaryLogLength B +
        ((Real.exp (-s) - 1) / 2) *
          (∑ p ∈ largePrimeSet (Real.exp (c * (B : ℝ) ^ g)) (auxiliaryCutoff B), 1 / (p : ℝ))))
        atTop (𝓝 0) := by
  obtain ⟨s, hs, _hsτ, _hs1, he, hen, hmargin⟩ := exists_prefix_tilt hτ
  refine ⟨s, hs, he, hen, ?_⟩
  intro c g hc hg hg1
  let m := fun B : ℕ => ∑ p ∈ largePrimeSet (Real.exp (c * (B : ℝ) ^ g)) (auxiliaryCutoff B), 1 / (p : ℝ)
  have hm : Tendsto (fun B => m B / auxiliaryLogLength B) atTop (𝓝 g) :=
    regularity_prefix_prime_sum_tendsto hM hc hg
  have hpos : -s * (g / 2 + τ) + ((Real.exp s - 1) / 2) * g < 0 := by
    have h := (hmargin g hg.le hg1).1
    nlinarith [mul_pos hs hτ]
  have hneg : s * (g / 2 - τ) + ((Real.exp (-s) - 1) / 2) * g < 0 := by
    have h := (hmargin g hg.le hg1).2
    nlinarith [mul_pos hs hτ]
  have hℓ : ∀ᶠ B : ℕ in atTop, auxiliaryLogLength B ≠ 0 :=
    (auxiliaryLogLength_tendsto.eventually_gt_atTop 0).mono (fun _ h => ne_of_gt h)
  constructor
  · have hlim := (hm.const_mul ((Real.exp s - 1) / 2)).const_add (-s * (g / 2 + τ))
    have hprod := hlim.neg_mul_atTop hpos auxiliaryLogLength_tendsto
    apply Real.tendsto_exp_atBot.comp (hprod.congr' ?_)
    filter_upwards [hℓ] with B hB
    dsimp [m]
    field_simp
  · have hlim := (hm.const_mul ((Real.exp (-s) - 1) / 2)).const_add (s * (g / 2 - τ))
    have hprod := hlim.neg_mul_atTop hneg auxiliaryLogLength_tendsto
    apply Real.tendsto_exp_atBot.comp (hprod.congr' ?_)
    filter_upwards [hℓ] with B hB
    dsimp [m]
    field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/DyadicTailSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem geometric_sum_under_cap (S : Finset ℕ) {r w : ℝ}
    (hr : 1 < r) (hw : 0 ≤ w) (hcap : ∀ i ∈ S, w * r ^ i ≤ 1) :
    (∑ i ∈ S, w * r ^ i) ≤ r / (r - 1) := by
  classical
  by_cases hS : S.Nonempty
  · let m := S.max' hS
    have hm : m ∈ S := S.max'_mem hS
    have hsub : S ⊆ range (m + 1) := by
      intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (S.le_max' i hi))
    have hsum : (∑ i ∈ range (m + 1), w * r ^ i) * (r - 1) = w * (r ^ (m + 1) - 1) := by
      rw [← mul_sum, mul_assoc, geom_sum_mul]
    have hlast := hcap m hm
    calc
      _ ≤ ∑ i ∈ range (m + 1), w * r ^ i := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ r / (r - 1) := by
        apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
        rw [hsum, pow_succ]
        have h := mul_le_mul_of_nonneg_right hlast (by linarith : 0 ≤ r)
        nlinarith
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    simp only [he, sum_empty]
    positivity

theorem dyadic_power_sum_bound (S : Finset ℕ) {B Y a : ℝ}
    (hB : 0 < B) (hY : 0 ≤ Y) (ha : 0 < a)
    (hcap : ∀ i ∈ S, (2 : ℝ) ^ i * Y ≤ B) :
    (∑ i ∈ S, (((2 : ℝ) ^ i * Y) / B) ^ a) ≤
      (2 : ℝ) ^ a / ((2 : ℝ) ^ a - 1) := by
  have heq (i : ℕ) : (((2 : ℝ) ^ i * Y) / B) ^ a =
      (Y / B) ^ a * ((2 : ℝ) ^ a) ^ i := by
    rw [mul_div_assoc, Real.mul_rpow (by positivity) (div_nonneg hY hB.le),
      ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  simp_rw [heq]
  apply geometric_sum_under_cap S (Real.one_lt_rpow (by norm_num) ha) (Real.rpow_nonneg (div_nonneg hY hB.le) _)
  intro i hi
  rw [← heq]
  have hle : ((2 : ℝ) ^ i * Y) / B ≤ 1 := (div_le_one hB).mpr (hcap i hi)
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ ((2 : ℝ) ^ i * Y) / B) hle ha.le
  simpa only [Real.one_rpow] using h

noncomputable def tailSaving : ℝ := (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 10 : ℝ))) - (2 / 5 : ℝ) * (1 / 10)

theorem tailSaving_pos : 0 < tailSaving := tail_tilt_margin

theorem tail_chernoff_factor_bound {B Y M K C : ℝ}
    (hB : 0 < B) (hY : 0 < Y) (hM : Real.log (B / Y) - K ≤ M) :
    Real.exp ((1 / 10 : ℝ) * ((2 / 5 : ℝ) * Real.log (B / Y) - C) +
      ((Real.exp (-(1 / 10 : ℝ)) - 1) / 2) * M) ≤
    Real.exp (K * ((1 - Real.exp (-(1 / 10 : ℝ))) / 2)) *
      Real.exp (-(1 / 10 : ℝ) * C) * (Y / B) ^ tailSaving := by
  have hexp : Real.exp (-(1 / 10 : ℝ)) ≤ 1 := by
    calc
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
      _ = 1 := Real.exp_zero
  have hm := mul_le_mul_of_nonpos_left hM (show (Real.exp (-(1 / 10 : ℝ)) - 1) / 2 ≤ 0 by linarith)
  have hlog : Real.log (Y / B) = -Real.log (B / Y) := by
    rw [Real.log_div hY.ne' hB.ne', Real.log_div hB.ne' hY.ne']
    ring
  rw [Real.rpow_def_of_pos (div_pos hY hB), ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hlog]
  unfold tailSaving
  nlinarith

theorem dyadic_tail_chernoff_sum (S : Finset ℕ) {B Y K C : ℝ}
    (hB : 0 < B) (hY : 0 < Y) (M : ℕ → ℝ)
    (hM : ∀ i ∈ S, Real.log (B / ((2 : ℝ) ^ i * Y)) - K ≤ M i)
    (hcap : ∀ i ∈ S, (2 : ℝ) ^ i * Y ≤ B) :
    (∑ i ∈ S, Real.exp ((1 / 10 : ℝ) * ((2 / 5 : ℝ) * Real.log (B / ((2 : ℝ) ^ i * Y)) - C) +
      ((Real.exp (-(1 / 10 : ℝ)) - 1) / 2) * M i)) ≤
      (Real.exp (K * ((1 - Real.exp (-(1 / 10 : ℝ))) / 2)) *
        ((2 : ℝ) ^ tailSaving / ((2 : ℝ) ^ tailSaving - 1))) * Real.exp (-(1 / 10 : ℝ) * C) := by
  calc
    _ ≤ ∑ i ∈ S, Real.exp (K * ((1 - Real.exp (-(1 / 10 : ℝ))) / 2)) *
        Real.exp (-(1 / 10 : ℝ) * C) * (((2 : ℝ) ^ i * Y) / B) ^ tailSaving :=
      sum_le_sum (fun i hi => tail_chernoff_factor_bound hB (by positivity) (hM i hi))
    _ = (Real.exp (K * ((1 - Real.exp (-(1 / 10 : ℝ))) / 2)) * Real.exp (-(1 / 10 : ℝ) * C)) *
        ∑ i ∈ S, (((2 : ℝ) ^ i * Y) / B) ^ tailSaving := by rw [mul_sum]
    _ ≤ _ := by
      have h : (Real.exp (K * ((1 - Real.exp (-(1 / 10 : ℝ))) / 2)) * Real.exp (-(1 / 10 : ℝ) * C)) *
          (∑ i ∈ S, (((2 : ℝ) ^ i * Y) / B) ^ tailSaving) ≤
          (Real.exp (K * ((1 - Real.exp (-(1 / 10 : ℝ))) / 2)) * Real.exp (-(1 / 10 : ℝ) * C)) *
          ((2 : ℝ) ^ tailSaving / ((2 : ℝ) ^ tailSaving - 1)) :=
        mul_le_mul_of_nonneg_left (dyadic_power_sum_bound S hB hY.le tailSaving_pos hcap) (by positivity)
      convert h using 1; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AmplificationScaleSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem amplification_scale_sum (S : Finset ℕ) {B L : ℝ}
    (hB : 0 < B) (hL : 0 < L)
    (hcap : ∀ i ∈ S, (2 : ℝ)^i * L ≤ 8 * B) :
    (∑ i ∈ S, (((2 : ℝ)^i * L) / B)^amplificationExponent / ((2 : ℝ)^i * L)) ≤
      ((8 : ℝ)^(amplificationExponent - 1) *
        ((2 : ℝ)^(amplificationExponent - 1) /
          ((2 : ℝ)^(amplificationExponent - 1) - 1))) / B := by
  have ha : 0 < amplificationExponent - 1 := sub_pos.mpr amplificationExponent_gt_one
  have heq (i : ℕ) :
      (((2 : ℝ)^i * L) / B)^amplificationExponent / ((2 : ℝ)^i * L) =
      (8 : ℝ)^(amplificationExponent - 1) / B *
        (((2 : ℝ)^i * L) / (8 * B))^(amplificationExponent - 1) := by
    have hx : 0 < (2 : ℝ)^i * L := by positivity
    have hratio : ((2 : ℝ)^i * L) / B = 8 * (((2 : ℝ)^i * L) / (8 * B)) := by field_simp
    have hpow : (((2 : ℝ)^i * L) / B)^(amplificationExponent - 1) =
        (8 : ℝ)^(amplificationExponent - 1) *
          (((2 : ℝ)^i * L) / (8 * B))^(amplificationExponent - 1) := by
      rw [hratio, Real.mul_rpow (by norm_num) (by positivity)]
    calc
      _ = (((2 : ℝ)^i * L) / B)^(amplificationExponent - 1) / B := by
        rw [Real.rpow_sub (div_pos hx hB), Real.rpow_one]
        field_simp
      _ = _ := by rw [hpow]; ring
  simp_rw [heq]
  rw [← mul_sum]
  have hsum := dyadic_power_sum_bound S (mul_pos (by norm_num : (0 : ℝ) < 8) hB)
    hL.le ha hcap
  have hh := mul_le_mul_of_nonneg_left hsum
    (by positivity : (0 : ℝ) ≤ (8 : ℝ)^(amplificationExponent - 1) / B)
  convert hh using 1; ring

theorem amplification_no_change_tendsto :
    Tendsto (fun B : ℕ => (B : ℝ) * (auxiliaryRatio B)^(-amplificationExponent))
      atTop (𝓝 0) := by
  have ht := amplification_log_loss.comp tendsto_natCast_atTop_atTop
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hlog : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast hB)
  rw [auxiliaryRatio, Real.rpow_neg (by positivity : (0 : ℝ) ≤ B / (1000 * Real.log B)),
    Real.div_rpow hB0.le (by positivity)]
  dsimp only [Function.comp_def]
  field_simp

theorem four_tail_coin_bound {B Y C : ℝ} {n : ℕ}
    (hB : 0 < B) (hY : 0 < Y)
    (hn : 4 * ((2 / 5 : ℝ) * Real.log (B / Y) - C) ≤ (n : ℝ)) :
    (1 / 2 : ℝ)^n ≤ (2 : ℝ)^(4 * C) * (Y / B)^amplificationExponent := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (1 / 2 : ℝ)^n = Real.exp (-(n : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
      show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
    congr 1
    ring
  rw [hpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (div_pos hY hB), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlogs : Real.log (Y / B) = -Real.log (B / Y) := by
    rw [Real.log_div hY.ne' hB.ne', Real.log_div hB.ne' hY.ne']
    ring
  rw [hlogs]
  have hh := mul_le_mul_of_nonneg_right hn hlog2.le
  unfold amplificationExponent
  nlinarith only [hh]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/IntervalRemainder.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter
open scoped Topology

theorem coefficient_interval_remainder_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ B : ℕ in atTop, ∀ L : ℝ, Real.exp (δ * B) ≤ L →
      coefficientScale B ^ 2 *
        (2 * (sieveCutoff (δ / 8) B + 1 : ℝ) * (sieveCutoff (δ / 8) B : ℝ) ^ 2) ≤ L := by
  have hlim : Tendsto (fun B : ℕ => 4 * ((B : ℝ) ^ 2 /
      Real.exp ((5 * δ / 8) * B))) atTop (𝓝 0) := by
    have h := (isLittleO_pow_exp_pos_mul_atTop 2 (by linarith : 0 < 5 * δ / 8)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, mul_zero] using
      (h.comp tendsto_natCast_atTop_atTop).const_mul 4
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    coefficientScale_eventually_le, sieveCutoff_eventually (by linarith : 0 < δ / 8)]
    with B hsmall hscale hcut
  intro L hL
  have hF : 1 ≤ Real.exp ((δ / 8) * B) := by
    have hZ1 : (1 : ℝ) ≤ sieveCutoff (δ / 8) B := by exact_mod_cast (show 1 ≤ sieveCutoff (δ / 8) B by omega)
    exact hZ1.trans hcut.2.2.2
  have hZ0 : (0 : ℝ) ≤ sieveCutoff (δ / 8) B := Nat.cast_nonneg _
  have hZF : (sieveCutoff (δ / 8) B : ℝ) + 1 ≤ 2 * Real.exp ((δ / 8) * B) := by linarith [hcut.2.2.2]
  have heq : Real.exp ((δ / 8) * B) ^ 3 * Real.exp ((5 * δ / 8) * B) = Real.exp (δ * B) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (B : ℝ) ^ 2 * (2 * (2 * Real.exp ((δ / 8) * B)) * Real.exp ((δ / 8) * B) ^ 2) := by
      apply mul_le_mul (pow_le_pow_left₀ (coefficientScale_nonneg B) hscale 2)
      · gcongr
        exact hcut.2.2.2
      · positivity
      · positivity
    _ = (4 * ((B : ℝ) ^ 2 / Real.exp ((5 * δ / 8) * B))) * Real.exp (δ * B) := by
      rw [← heq]
      field_simp
      ring
    _ ≤ 1 * Real.exp (δ * B) := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
    _ ≤ L := by simpa only [one_mul] using hL

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/TwoFormSubtraction.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem affine_residue_root_sub {p : ℕ} [Fact p.Prime] (b j x : ZMod p) (hj : j ≠ 0) :
    b-j*x = 0 ↔ x = b/j := by
  rw [eq_div_iff hj]
  constructor <;> intro h <;> linear_combination -h

theorem two_form_interval_sieve_sub
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (θ : ℕ → ℝ) (j b u v Z : ℕ),
      u ≤ v → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 4 ≤ p ∧ ¬ p ∣ j ∧ ¬ p ∣ b) →
      (∀ p ∈ P, 0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico u v, ∏ p ∈ P,
        residueWeight (θ p) 0 (n : ZMod p) *
          residueWeight (θ p) 0 ((b : ZMod p) - j * n)) ≤
        C * ((v : ℝ) - u) * (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2 +
          2 * (Z + 1 : ℝ) * (Z : ℝ) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := form_interval_sieve hFord hM (by norm_num : 0 < (2 : ℕ))
  refine ⟨C, hC, ?_⟩
  intro P θ j b u v Z huv hZ hP hθ
  classical
  let : ∀ p : P, Fact p.val.Prime := fun p => ⟨(hP p.val p.property).1⟩
  let root : (p : P) → Fin 2 → ZMod p.val := fun p => ![0, (b : ZMod p.val) / (j : ZMod p.val)]
  let t : P → Fin 2 → ℝ := fun p _ => θ p.val
  have hroot (p : P) : (0 : ZMod p.val) ≠ (b : ZMod p.val) / (j : ZMod p.val) := by
    let : Fact p.val.Prime := ⟨(hP p.val p.property).1⟩
    have hb : (b : ZMod p.val) ≠ 0 := by simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.2
    have hj : (j : ZMod p.val) ≠ 0 := by simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.1
    exact (div_ne_zero hb hj).symm
  have heq (p : P) (x : ZMod p.val) : formRootWeight (root p) (t p) x =
      residueWeight (θ p.val) 0 x * residueWeight (θ p.val) 0 ((b : ZMod p.val) - j * x) := by
    let : Fact p.val.Prime := ⟨(hP p.val p.property).1⟩
    have hj : (j : ZMod p.val) ≠ 0 := by simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.1
    change formRootWeight ![0, (b : ZMod p.val) / (j : ZMod p.val)] (fun _ => θ p.val) x = _
    rw [formRootWeight_two]
    congr 1
    by_cases hx : x = (b : ZMod p.val) / (j : ZMod p.val)
    · simp [residueWeight, affine_residue_root_sub _ _ _ hj, hx]
    · simp [residueWeight, affine_residue_root_sub _ _ _ hj, hx]
  have hmean (p : P) : (∑ x ∈ range p.val, formRootWeight (root p) (t p) (x : ZMod p.val)) / p.val ≤
      (1 - (1 - θ p.val) / p.val) ^ 2 := by
    let : Fact p.val.Prime := ⟨(hP p.val p.property).1⟩
    have h := sum_two_residueWeights_bound (θ p.val) (0 : ZMod p.val)
      ((b : ZMod p.val) / (j : ZMod p.val)) (hroot p)
    rw [real_residue_sum_eq_range] at h
    have hpoint (x : ZMod p.val) : formRootWeight (root p) (t p) x =
        residueWeight (θ p.val) 0 x * residueWeight (θ p.val) ((b : ZMod p.val) / (j : ZMod p.val)) x := by
      exact formRootWeight_two _ _ _ _
    simpa only [hpoint] using h
  have hh := hbound P root t u v Z huv hZ
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.1⟩)
    (fun p _ => hθ p.val p.property)
  simp_rw [heq] at hh
  have hprod : (∏ p : P, (∑ x ∈ range p.val, formRootWeight (root p) (t p) (x : ZMod p.val)) / p.val) ≤
      (∏ p ∈ P, (1 - (1 - θ p) / p)) ^ 2 := by
    calc
      _ ≤ ∏ p : P, (1 - (1 - θ p.val) / p.val) ^ 2 := prod_le_prod₀
        (fun p _ => div_nonneg (sum_nonneg (fun x _ => by
          rw [heq]
          exact mul_nonneg (residueWeight_nonneg _ _ (hθ p.val p.property).1)
            (residueWeight_nonneg _ _ (hθ p.val p.property).1))) (Nat.cast_nonneg _))
        (fun p _ => hmean p)
      _ = _ := by rw [prod_pow, P.prod_coe_sort (fun p : ℕ => (1 - (1 - θ p) / p))]
  have hweight (n : ℕ) : (∏ p : P, residueWeight (θ p.val) 0 (n : ZMod p.val) *
      residueWeight (θ p.val) 0 ((b : ZMod p.val) - j * n)) =
      ∏ p ∈ P, residueWeight (θ p) 0 (n : ZMod p) * residueWeight (θ p) 0 ((b : ZMod p) - j * n) :=
    P.prod_coe_sort (fun p : ℕ => residueWeight (θ p) 0 (n : ZMod p) *
      residueWeight (θ p) 0 ((b : ZMod p) - j * n))
  simp_rw [hweight] at hh
  simp_rw [heq] at hprod
  refine hh.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left hprod (mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast huv)))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RegularPrefixChoices.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def regularPrefixChoices (B L k : ℕ) (R : Finset ℕ) (d : ℕ) : Finset (Finset ℕ) :=
  (primePrefix B ((k : ℝ)/L) R).powerset.filter (fun Y => Y.card = d)

theorem regularPrefixChoices_entropy {L k : ℕ} (hk : k ∈ Icc 1 L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (τ : ℝ), 0 ≤ τ → τ ≤ τ₀ →
      ∀ (B : ℕ) (C : ℝ) (R : Finset ℕ) (d : ℕ), 0 < auxiliaryLogLength B →
        RegularPrimeSet B L τ C R →
        ((regularPrefixChoices B L k R d).card : ℝ) ≤
          ((R.card : ℝ)+1)*Real.exp
            (((((k : ℝ)/L)/2)*Real.binEntropy
              (2*min ((d : ℝ)/(((k : ℝ)/L)*auxiliaryLogLength B)) (1/2))+ε)*auxiliaryLogLength B) := by
  have hg : 0 < (k : ℝ)/L := div_pos
    (by exact_mod_cast (by have := (mem_Icc.mp hk).1; omega : 0 < k))
    (by exact_mod_cast (by have := (mem_Icc.mp hk).1; have := (mem_Icc.mp hk).2; omega : 0 < L))
  obtain ⟨τ₀,hτ₀,hwin⟩ := subset_card_window_entropy hg hε
  refine ⟨τ₀,hτ₀,?_⟩
  intro τ hτ hτsmall B C R d hℓ hR
  let g := (k : ℝ)/L
  let Q := primePrefix B g R
  let r := min ((d : ℝ)/(g*auxiliaryLogLength B)) (1/2)
  have hQsub : Q ⊆ R := by
    dsimp only [Q,primePrefix]
    split_ifs
    · exact filter_subset _ _
    · exact subset_rfl
  have hQcard := hR.1 k hk
  have hQnorm : |(Q.card : ℝ)/auxiliaryLogLength B-g/2| ≤ τ := by
    have hl := (le_div_iff₀ hℓ).mpr hQcard.1
    have hu := (div_le_iff₀ hℓ).mpr hQcard.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hr : 0 ≤ r := le_min (div_nonneg (Nat.cast_nonneg _) (mul_pos hg hℓ).le) (by norm_num)
  have hr1 : r ≤ 1/2 := min_le_right _ _
  have hwindow : regularPrefixChoices B L k R d ⊆ subsetCardWindow Q (auxiliaryLogLength B) g r τ := by
    intro Y hY
    obtain ⟨hY,hcard⟩ := mem_filter.mp hY
    have hsub : Y ⊆ Q := mem_powerset.mp hY
    apply mem_filter.mpr
    refine ⟨hY,?_⟩
    rw [hcard]
    have hdc : (d : ℝ) ≤ Q.card := by exact_mod_cast (hcard ▸ card_le_card hsub)
    have hdu : (d : ℝ) ≤ (g/2+τ)*auxiliaryLogLength B := hdc.trans hQcard.2
    by_cases hd : (d : ℝ)/(g*auxiliaryLogLength B) ≤ 1/2
    · dsimp only [r]
      rw [min_eq_left hd]
      have he : (d : ℝ)/auxiliaryLogLength B-g*((d : ℝ)/(g*auxiliaryLogLength B)) = 0 := by
        field_simp [show g ≠ 0 from hg.ne',hℓ.ne']
        ring
      rw [he,abs_zero]
      linarith
    · dsimp only [r]
      rw [min_eq_right (le_of_not_ge hd)]
      have hlow := (le_div_iff₀ (mul_pos hg hℓ)).mp (le_of_not_ge hd)
      have hhigh := (div_le_iff₀ hℓ).mpr hdu
      rw [abs_of_nonneg (by
        have hh : g/2 ≤ (d : ℝ)/auxiliaryLogLength B :=
          (le_div_iff₀ hℓ).mpr (by nlinarith [hlow])
        nlinarith : 0 ≤ (d : ℝ)/auxiliaryLogLength B-g*(1/2))]
      linarith
  have hcount : ((regularPrefixChoices B L k R d).card : ℝ) ≤
      (subsetCardWindow Q (auxiliaryLogLength B) g r τ).card := by exact_mod_cast card_le_card hwindow
  have hh := hwin Q (auxiliaryLogLength B) r τ hℓ hτ hτsmall hr hr1 hQnorm
  have hcard : (Q.card : ℝ)+1 ≤ (R.card : ℝ)+1 := by
    have hc : (Q.card : ℝ) ≤ R.card := by exact_mod_cast card_le_card hQsub
    linarith
  exact hcount.trans (hh.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le))

end JointDickman

end OAI

end
