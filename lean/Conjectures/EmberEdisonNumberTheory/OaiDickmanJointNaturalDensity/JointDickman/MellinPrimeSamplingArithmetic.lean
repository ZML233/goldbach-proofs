import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.PrimeGaps.TaylorBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SquarefreeCharacterEuler
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseErrorLimit
import Mathlib.Analysis.Calculus.MeanValue
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeZetaPoleLog
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.OscillatoryThetaError
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FractionalPowerBoundary
import Mathlib.Data.Nat.GCD.BigOperators
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.DyadicPrimePartition

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/DirichletGrowth.lean
Apache License 2.0.
-/

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinPrefixBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Complex

lemma angularMellinPolynomial_cpow (S : Finset ℕ) (a : ℕ → ℂ)
    (hS : ∀ n ∈ S, 0 < n) (t : ℝ) :
    angularMellinPolynomial S a t =
      ∑ n ∈ S, (n : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * I)) * a n := by
  unfold angularMellinPolynomial
  apply sum_congr rfl
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (hS n hn).ne'
  have hexp : -((1 : ℂ) + (t : ℂ) * I) = (-1 : ℂ) + (-((t : ℂ) * I)) := by ring
  rw [hexp, cpow_add _ _ hn0, cpow_neg_one, cpow_def_of_ne_zero hn0, ← Complex.natCast_log]
  have he : (Real.log (n : ℝ) : ℂ) * -((t : ℂ) * I) =
      ((-Real.log (n : ℝ) * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [he]
  ring


theorem angularMellinPolynomial_le_of_prefix (a : ℕ → ℂ) {X T D t : ℝ}
    (hX : 0 < X) (hT : 0 ≤ T) (hD : 0 ≤ D) (ht : |t| ≤ T)
    (hprefix : ∀ u ∈ Set.Icc X (4 * X), ‖∑ n ∈ Icc 0 ⌊u⌋₊, a n‖ ≤ D) :
    ‖angularMellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊) a t‖ ≤
      (5 + 3 * T) * D / X := by
  let s : ℂ := 1 + (t : ℂ) * I
  let φ : ℝ → ℂ := fun u => (u : ℂ) ^ (-s)
  let φ' : ℝ → ℂ := fun u => (-s) * (u : ℂ) ^ (-(s + 1))
  have hs : s.re = 1 := by simp [s]
  have hs0 : s ≠ 0 := by intro hh; rw [hh] at hs; simp at hs
  have hsnorm : ‖s‖ ≤ 1 + T := by
    have hh := norm_add_le (1 : ℂ) ((t : ℂ) * I)
    simp only [norm_one, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hh
    exact hh.trans (by linarith)
  have hd (u : ℝ) (hu : u ∈ Set.Icc X (4 * X)) : HasDerivAt φ (φ' u) u := by
    have hu0 : 0 < u := hX.trans_le hu.1
    dsimp [φ, φ']
    rw [show -(s + 1) = -s - 1 by ring]
    exact hasDerivAt_ofReal_cpow_const hu0.ne' (neg_ne_zero.mpr hs0)
  have hc : ContinuousOn φ' (Set.Icc X (4 * X)) := by
    intro u hu
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (hX.trans_le hu.1).ne'))).continuousWithinAt
  have hv (u : ℝ) (hu : u ∈ Set.Icc X (4 * X)) : ‖φ u‖ ≤ 1 / X := by
    have hu0 : 0 < u := hX.trans_le hu.1
    dsimp [φ]
    rw [norm_cpow_eq_rpow_re_of_pos hu0, neg_re, hs]
    simpa only [Real.rpow_neg_one, one_div] using one_div_le_one_div_of_le hX hu.1
  have hv' (u : ℝ) (hu : u ∈ Set.Icc X (4 * X)) : ‖φ' u‖ ≤ (1 + T) / X ^ 2 := by
    have hu0 : 0 < u := hX.trans_le hu.1
    have hp : X ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hX.le hu.1 2
    dsimp [φ']
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hu0]
    have he : (-(s + 1)).re = (-2 : ℝ) := by norm_num [hs]
    rw [he]
    have hpow : u ^ (-2 : ℝ) = 1 / u ^ 2 := by
      rw [Real.rpow_neg hu0.le, Real.rpow_two, one_div]
    rw [hpow, one_div, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hsnorm (sq_nonneg u)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hX) hp)
  have hb := complex_partial_summation_bound a φ φ' hX.le (by linarith) hD
    (show 0 ≤ 1 / X by positivity) (show 0 ≤ (1 + T) / X ^ 2 by positivity)
    hd hc hv hv' hprefix
  rw [angularMellinPolynomial_cpow _ _ (by
    intro n hn
    exact (Nat.zero_le ⌊X⌋₊).trans_lt (mem_Ioc.mp hn).1)]
  change ‖∑ n ∈ Ioc ⌊X⌋₊ ⌊4 * X⌋₊, φ n * a n‖ ≤ _
  apply hb.trans_eq
  field_simp
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinSieveRegularity.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex

noncomputable def mellinSieveFunction (N t x : ℝ) : ℂ :=
  (mellinSieveWeight N x : ℂ)*Complex.exp (((-Real.log x*t : ℝ) : ℂ)*I)

lemma mellin_power_phase {x : ℝ} (hx : 0 < x) (r t : ℝ) :
    (x : ℂ)^((r : ℂ)-(t : ℂ)*I) =
      ((x^r : ℝ) : ℂ)*Complex.exp (((-Real.log x*t : ℝ) : ℂ)*I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le]
  rw [show (Real.log x : ℂ)*((r : ℂ)-(t : ℂ)*I) =
    ((Real.log x*r : ℝ) : ℂ)+(((-Real.log x*t : ℝ) : ℂ)*I) by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos hx]

lemma mellinSieveFunction_left {N x : ℝ} (hN : 0 < N) (hx : 0 < x)
    (hxN : x ≤ N) (t : ℝ) :
    mellinSieveFunction N t x = (1/(N : ℂ))*(x : ℂ)^((1 : ℂ)-(t : ℂ)*I) := by
  rw [mellinSieveFunction, mellinSieveWeight_left hN hx hxN,
    (show (x : ℂ)^((1 : ℂ)-(t : ℂ)*I) = _ from
      by simpa only [Complex.ofReal_one] using mellin_power_phase hx 1 t), Real.rpow_one]
  push_cast
  ring

lemma mellinSieveFunction_right {N x : ℝ} (hN : 0 < N) (hxN : N ≤ x) (t : ℝ) :
    mellinSieveFunction N t x = (N : ℂ)^3*(x : ℂ)^((-3 : ℂ)-(t : ℂ)*I) := by
  have hx := hN.trans_le hxN
  rw [mellinSieveFunction, mellinSieveWeight_right hN hxN,
    show ((-3 : ℂ)-(t : ℂ)*I) = (((-3 : ℝ) : ℂ)-(t : ℂ)*I) by norm_num,
    mellin_power_phase hx, Real.rpow_neg hx.le]
  simp only [Real.rpow_ofNat, Complex.ofReal_inv, Complex.ofReal_pow]
  push_cast
  ring

lemma norm_mellin_exponent (r t : ℝ) :
    ‖(r : ℂ)-(t : ℂ)*I‖ ≤ |r|+|t| := by
  simpa only [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using
    norm_sub_le (r : ℂ) ((t : ℂ)*I)

lemma mellinSieveFunction_left_sub {N a b : ℝ} (hN : 0 < N)
    (ha : 0 < a) (hab : a ≤ b) (hbN : b ≤ N) (t : ℝ) :
    ‖mellinSieveFunction N t b-mellinSieveFunction N t a‖ ≤
      ((3+|t|)/N)*(b-a) := by
  let s : ℂ := 1-(t : ℂ)*I
  have hs : s.re = 1 := by simp [s]
  have hs0 : s ≠ 0 := by intro he; rw [he] at hs; simp at hs
  have hder (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt (fun x : ℝ => (1/(N : ℂ))*(x : ℂ)^s)
        ((1/(N : ℂ))*(s*(x : ℂ)^(s-1))) x := by
    exact (hasDerivAt_ofReal_cpow_const (ha.trans_le hx.1).ne' hs0).const_mul _
  have hbound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      ‖(1/(N : ℂ))*(s*(x : ℂ)^(s-1))‖ ≤ (3+|t|)/N := by
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx.1)]
    simp only [Complex.sub_re, hs, one_re, sub_self, Real.rpow_zero, mul_one,
      norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    have hh := norm_mellin_exponent 1 t
    norm_num at hh
    dsimp [s]
    apply (show (1/N)*‖(1 : ℂ)-(t : ℂ)*I‖ = ‖(1 : ℂ)-(t : ℂ)*I‖/N by ring).trans_le
    exact div_le_div_of_nonneg_right (hh.trans (by linarith)) hN.le
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hder x hx).hasDerivWithinAt) hbound (convex_Icc a b)
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  rw [mellinSieveFunction_left hN (ha.trans_le hab) hbN,
    mellinSieveFunction_left hN ha (hab.trans hbN)]
  exact hh

lemma mellinSieveFunction_right_sub {N a b : ℝ} (hN : 0 < N)
    (hNa : N ≤ a) (hab : a ≤ b) (t : ℝ) :
    ‖mellinSieveFunction N t b-mellinSieveFunction N t a‖ ≤
      ((3+|t|)/N)*(b-a) := by
  let s : ℂ := -3-(t : ℂ)*I
  have hs : s.re = -3 := by simp [s]
  have hs0 : s ≠ 0 := by intro he; rw [he] at hs; norm_num at hs
  have hder (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt (fun x : ℝ => (N : ℂ)^3*(x : ℂ)^s)
        ((N : ℂ)^3*(s*(x : ℂ)^(s-1))) x := by
    exact (hasDerivAt_ofReal_cpow_const (hN.trans_le (hNa.trans hx.1)).ne' hs0).const_mul _
  have hbound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      ‖(N : ℂ)^3*(s*(x : ℂ)^(s-1))‖ ≤ (3+|t|)/N := by
    have hxN : N ≤ x := hNa.trans hx.1
    have hx0 : 0 < x := hN.trans_le hxN
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [Complex.sub_re, hs, one_re, show (-3:ℝ)-1 = -4 by norm_num,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    rw [Real.rpow_neg hx0.le, show (4:ℝ) = (4:ℕ) by norm_num, Real.rpow_natCast]
    have hh : ‖s‖ ≤ 3+|t| := by simpa [s] using norm_mellin_exponent (-3) t
    have hp : N^4 ≤ x^4 := pow_le_pow_left₀ hN.le hxN 4
    have hfrac : N^3*(x^4)⁻¹ ≤ 1/N := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hx0 4) hN]
      nlinarith
    calc
      _ = (N^3*(x^4)⁻¹)*‖s‖ := by ring
      _ ≤ (1/N)*(3+|t|) := mul_le_mul hfrac hh (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hder x hx).hasDerivWithinAt) hbound (convex_Icc a b)
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  rw [mellinSieveFunction_right hN (hNa.trans hab), mellinSieveFunction_right hN hNa]
  exact hh

lemma norm_mellinSieveFunction (N t x : ℝ) :
    ‖mellinSieveFunction N t x‖ = |mellinSieveWeight N x| := by
  rw [mellinSieveFunction, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

lemma mellinSieveFunction_zero (N t : ℝ) : mellinSieveFunction N t 0 = 0 := by
  simp [mellinSieveFunction, mellinSieveWeight]

lemma norm_mellinSieveFunction_le {N x : ℝ} (hN : 0 < N) (hx : 0 ≤ x) (t : ℝ) :
    ‖mellinSieveFunction N t x‖ ≤ x/N := by
  rw [norm_mellinSieveFunction, abs_of_nonneg (mellinSieveWeight_nonneg hN.le hx)]
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [mellinSieveWeight]
  by_cases hxN : x ≤ N
  · exact (mellinSieveWeight_left hN hx hxN).le
  · have hNx : N ≤ x := le_of_not_ge hxN
    rw [mellinSieveWeight_right hN hNx]
    have hr : N/x ≤ 1 := (div_le_one hx).mpr hNx
    exact (pow_le_one₀ (by positivity) hr).trans ((one_le_div hN).mpr hNx)


lemma mellinSieveFunction_sub {N a b : ℝ} (hN : 0 < N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    ‖mellinSieveFunction N t b-mellinSieveFunction N t a‖ ≤
      ((3+|t|)/N)*|b-a| := by
  suffices hh : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ‖mellinSieveFunction N t b-mellinSieveFunction N t a‖ ≤
        ((3+|t|)/N)*(b-a) by
    rcases le_total a b with hab | hba
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh a b ha hab
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hh b a hb hba
  intro a b ha hab
  rcases eq_or_lt_of_le ha with rfl | ha
  · rw [mellinSieveFunction_zero, sub_zero, sub_zero]
    apply (norm_mellinSieveFunction_le hN hab t).trans
    have hc : 1/N ≤ (3+|t|)/N :=
      div_le_div_of_nonneg_right (by linarith [abs_nonneg t]) hN.le
    simpa only [one_mul, div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hc hab
  · by_cases hbN : b ≤ N
    · exact mellinSieveFunction_left_sub hN ha hab hbN t
    · by_cases hNa : N ≤ a
      · exact mellinSieveFunction_right_sub hN hNa hab t
      · have haN : a ≤ N := le_of_not_ge hNa
        have hNb : N ≤ b := le_of_not_ge hbN
        calc
          _ ≤ ‖mellinSieveFunction N t b-mellinSieveFunction N t N‖ +
              ‖mellinSieveFunction N t N-mellinSieveFunction N t a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ((3+|t|)/N)*(b-N)+((3+|t|)/N)*(N-a) := add_le_add
            (mellinSieveFunction_right_sub hN le_rfl hNb t)
            (mellinSieveFunction_left_sub hN ha haN le_rfl t)
          _ = _ := by ring

lemma mellinSieveFunction_continuousOn {N : ℝ} (hN : 0 < N) (t : ℝ) :
    ContinuousOn (mellinSieveFunction N t) (Set.Ici 0) := by
  exact (LipschitzOnWith.of_dist_le' (fun a ha b hb => by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using mellinSieveFunction_sub hN hb ha t)).continuousOn

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinWeightedLogPhase.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Complex Problem337
open scoped Topology

lemma mellinSieveFunction_dilate {N d x : ℝ} (hN : 0 < N) (hd : 0 < d)
    (hx : 0 < x) (t : ℝ) :
    mellinSieveFunction N t (d*x) =
      Complex.exp (((-Real.log d*t : ℝ) : ℂ)*I)*mellinSieveFunction (N/d) t x := by
  have hw : mellinSieveWeight N (d*x) = mellinSieveWeight (N/d) x := by
    unfold mellinSieveWeight
    rw [Real.log_mul hd.ne' hx.ne', Real.log_div hN.ne' hd.ne']
    rw [show Real.log d+Real.log x-Real.log N =
      Real.log x-(Real.log N-Real.log d) by ring]
    congr 1
    field_simp
  unfold mellinSieveFunction
  rw [hw, Real.log_mul hd.ne' hx.ne', mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma linear_log_phase_sum_bound (t : ℝ) (L R : ℤ) (hL : 0 < L) (hLR : L ≤ R)
    {D : ℝ} (hD : 0 ≤ D)
    (hpartial : ∀ V, L ≤ V → V ≤ R →
      ‖∑ n ∈ Icc L V, (n:ℂ)^(-((t:ℂ)*I))‖ ≤ D) :
    ‖∑ n ∈ Icc L R, (n:ℂ)*(n:ℂ)^(-((t:ℂ)*I))‖ ≤ 2*D*((R:ℝ)+1) := by
  have hh := increasing_weighted_sum_Icc_bound
    (fun n => (n:ℂ)^(-((t:ℂ)*I))) (fun n => (n:ℝ)) L R hLR hD
    (fun n hn => by exact_mod_cast (hL.le.trans hn))
    (fun i _ j _ hij => by change (i:ℝ) ≤ (j:ℝ); exact_mod_cast hij) hpartial
  simpa only [Complex.real_smul, Complex.ofReal_intCast, Int.cast_add, Int.cast_one] using hh

lemma mellinSieveFunction_left_sum {N : ℝ} (hN : 0 < N) (t : ℝ)
    (L R : ℤ) (hL : 0 < L) (hLR : L ≤ R) (hRN : (R:ℝ) ≤ N)
    {D : ℝ} (hD : 0 ≤ D)
    (hpartial : ∀ V, L ≤ V → V ≤ R →
      ‖∑ n ∈ Icc L V, (n:ℂ)^(-((t:ℂ)*I))‖ ≤ D) :
    ‖∑ n ∈ Icc L R, mellinSieveFunction N t n‖ ≤ 2*D*((R:ℝ)+1)/N := by
  have he : (∑ n ∈ Icc L R, mellinSieveFunction N t n) =
      (1/(N:ℂ))*(∑ n ∈ Icc L R, (n:ℂ)*(n:ℂ)^(-((t:ℂ)*I))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hL.trans_le (mem_Icc.mp hn).1
    rw [mellinSieveFunction_left hN hn0 (le_trans (by exact_mod_cast (mem_Icc.mp hn).2) hRN),
      show (1:ℂ)-(t:ℂ)*I = 1+(-((t:ℂ)*I)) by ring,
      cpow_add _ _ (by exact_mod_cast hn0.ne'), cpow_one]
    push_cast
    ring
  rw [he, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have hh := linear_log_phase_sum_bound t L R hL hLR hD hpartial
  have := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1/N by positivity)
  simpa only [one_div_mul_eq_div] using this

lemma mellinSieveFunction_right_sum {N : ℝ} (hN : 0 < N) (t : ℝ)
    (L R : ℤ) (hL : 0 < L) (hNL : N ≤ (L:ℝ))
    {D : ℝ} (hD : 0 ≤ D)
    (hpartial : ∀ V, L ≤ V → V ≤ R →
      ‖∑ n ∈ Icc L V, (n:ℂ)^(-((t:ℂ)*I))‖ ≤ D) :
    ‖∑ n ∈ Icc L R, mellinSieveFunction N t n‖ ≤ N^3*D*(L:ℝ)^(-3:ℝ) := by
  have he : (∑ n ∈ Icc L R, mellinSieveFunction N t n) =
      (N:ℂ)^3*(∑ n ∈ Icc L R, (((n:ℝ)^(-3:ℝ):ℝ):ℂ)*(n:ℂ)^(-((t:ℂ)*I))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hL.trans_le (mem_Icc.mp hn).1
    have hNn : N ≤ (n:ℝ) := hNL.trans (by exact_mod_cast (mem_Icc.mp hn).1)
    rw [mellinSieveFunction_right hN hNn,
      show (-3:ℂ)-(t:ℂ)*I = ((-3:ℝ):ℂ)+(-((t:ℂ)*I)) by push_cast; ring,
      cpow_add _ _ (by exact_mod_cast hn0.ne')]
    rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp, ← ofReal_cpow hn0.le]
  rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have hh := rpow_weighted_sum_Icc_bound
    (fun n => (n:ℂ)^(-((t:ℂ)*I))) L R (σ := 3) hL hD (by norm_num) hpartial
  have := mul_le_mul_of_nonneg_left hh (show 0 ≤ N^3 by positivity)
  simpa only [mul_assoc] using this

theorem angular_log_phase_uniform (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∀ᶠ U : ℝ in atTop, ∀ (t : ℝ) (L R : ℤ),
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Icc L R, (n:ℂ)^(-((t:ℂ)*I))‖ ≤ A*U^(1-δ) := by
  obtain ⟨A,δ,hA,hδ,hbound⟩ := logarithmic_phase_uniform B hB
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [hbound, eventually_gt_atTop (0:ℝ)] with U hbound hU
  intro t L R hlo hhi hL hR
  have he : (∑ n ∈ Icc L R, (n:ℂ)^(-((t:ℂ)*I))) =
      ∑ n ∈ Icc L R, differencingPhase (0*n+(-t/(2*Real.pi))*Real.log (n:ℝ)) := by
    apply sum_congr rfl
    intro n hn
    have hn0 : (0:ℝ) < n := hU.trans_le (hL.trans (by exact_mod_cast (mem_Icc.mp hn).1))
    simpa only [zero_mul, zero_add] using imaginary_power_as_log_phase t (by exact_mod_cast hn0)
  rw [he]
  exact hbound 0 (-t/(2*Real.pi)) L R
    (by simpa only [neg_div, abs_neg] using hlo)
    (by simpa only [neg_div, abs_neg] using hhi) hL hR

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinProfileBlock.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

lemma mellin_sum_Icc_split (f : ℤ → ℂ) {L K R : ℤ} (hLK : L ≤ K) (hKR : K < R) :
    (∑ n ∈ Icc L R, f n) = (∑ n ∈ Icc L K, f n)+(∑ n ∈ Icc (K+1) R, f n) := by
  have he : Icc L R = Icc L K ∪ Icc (K+1) R := by
    ext n
    simp only [mem_Icc, mem_union]
    omega
  rw [he, sum_union]
  apply disjoint_left.mpr
  intro n hn hn'
  simp only [mem_Icc] at hn hn'
  omega

lemma mellin_profile_crossing_bound {N : ℝ} (hN : 1 ≤ N) (t : ℝ) (L R : ℤ)
    (hL : 0 < L) (hLN : (L:ℝ) ≤ N) (hNR : N < (R:ℝ))
    {D : ℝ} (hD : 0 ≤ D)
    (hpartial : ∀ A B : ℤ, L ≤ A → B ≤ R →
      ‖∑ n ∈ Icc A B, (n:ℂ)^(-((t:ℂ)*Complex.I))‖ ≤ D) :
    ‖∑ n ∈ Icc L R, mellinSieveFunction N t n‖ ≤ 6*D := by
  let K : ℤ := ⌊N⌋
  have hLK : L ≤ K := Int.le_floor.mpr hLN
  have hKN : (K:ℝ) ≤ N := Int.floor_le N
  have hNK : N < (K:ℝ)+1 := Int.lt_floor_add_one N
  have hKR : K < R := by exact_mod_cast hKN.trans_lt hNR
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hl := mellinSieveFunction_left_sum hN0 t L K hL hLK hKN hD
    (fun V _ hVK => hpartial L V le_rfl (hVK.trans hKR.le))
  have hr := mellinSieveFunction_right_sum hN0 t (K+1) R (by omega)
    (by exact_mod_cast hNK.le) hD (fun V _ hVR => hpartial (K+1) V (by omega) hVR)
  have hlb : 2*D*((K:ℝ)+1)/N ≤ 4*D := by
    apply (div_le_iff₀ hN0).mpr
    nlinarith
  have hrb : N^3*D*((K+1:ℤ):ℝ)^(-3:ℝ) ≤ D := by
    have hK0 : (0:ℝ) < (K+1:ℤ) := by exact_mod_cast (show 0 < K+1 by omega)
    have hK : N ≤ ((K+1:ℤ):ℝ) := by exact_mod_cast hNK.le
    rw [Real.rpow_neg hK0.le, Real.rpow_ofNat]
    have hc : N^3*((((K+1:ℤ):ℝ)^3)⁻¹) ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos hK0 3)]
      exact pow_le_pow_left₀ hN0.le hK 3
    nlinarith
  rw [mellin_sum_Icc_split _ hLK hKR]
  exact (norm_add_le _ _).trans (by linarith [hl,hr])

lemma mellin_profile_block_bound {N U A δ : ℝ} (hN : 1 ≤ N) (hU : 1 ≤ U)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) (L R : ℤ)
    (hUL : U ≤ (L:ℝ)) (hRU : (R:ℝ) ≤ 2*U)
    (hpartial : ∀ l r : ℤ, L ≤ l → r ≤ R →
      ‖∑ n ∈ Icc l r, (n:ℂ)^(-((t:ℂ)*Complex.I))‖ ≤ A*U^(1-δ)) :
    ‖∑ n ∈ Icc L R, mellinSieveFunction N t n‖ ≤ 6*A*N^(1-δ) := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hL : 0 < L := by exact_mod_cast (hU0.trans_le hUL)
  have hD : 0 ≤ A*U^(1-δ) := by positivity
  by_cases hLR : L ≤ R
  swap
  · simp only [Icc_eq_empty_of_lt (lt_of_not_ge hLR), sum_empty, norm_zero]
    positivity
  by_cases hRN : (R:ℝ) ≤ N
  · have hUN : U ≤ N := hUL.trans ((by exact_mod_cast hLR : (L:ℝ) ≤ R).trans hRN)
    have hh := mellinSieveFunction_left_sum hN0 t L R hL hLR hRN hD
      (fun V _ hVR => hpartial L V le_rfl hVR)
    have hp : U^(1-δ) ≤ N^(1-δ) := Real.rpow_le_rpow hU0.le hUN (by linarith)
    apply hh.trans
    apply (div_le_iff₀ hN0).mpr
    have hR : (R:ℝ)+1 ≤ 3*U := by linarith
    calc
      2*(A*U^(1-δ))*((R:ℝ)+1) ≤ 6*A*U^(1-δ)*U := by nlinarith [mul_nonneg hA (Real.rpow_nonneg hU0.le (1-δ))]
      _ ≤ 6*A*N^(1-δ)*N := mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hUN hU0.le (by positivity)
  by_cases hNL : N ≤ (L:ℝ)
  · have hh := mellinSieveFunction_right_sum hN0 t L R hL hNL hD
      (fun V _ hVR => hpartial L V le_rfl hVR)
    have hL0 : (0:ℝ) < L := by exact_mod_cast hL
    have hc : N^3*(L:ℝ)^(-3:ℝ) ≤ 1 := by
      rw [Real.rpow_neg hL0.le, Real.rpow_ofNat, ← div_eq_mul_inv,
        div_le_one (pow_pos hL0 3)]
      exact pow_le_pow_left₀ hN0.le hNL 3
    have hcore : N^3*(U^(1-δ)*(L:ℝ)^(-3:ℝ)) ≤ N^(1-δ) := by
      by_cases hUN : U ≤ N
      · have hp := Real.rpow_le_rpow hU0.le hUN (show 0 ≤ 1-δ by linarith)
        calc
          _ = (N^3*(L:ℝ)^(-3:ℝ))*U^(1-δ) := by ring
          _ ≤ 1*N^(1-δ) := mul_le_mul hc hp (Real.rpow_nonneg hU0.le _) (by norm_num)
          _ = _ := one_mul _
      · have hNU : N ≤ U := le_of_not_ge hUN
        calc
          _ ≤ N^3*(U^(1-δ)*U^(-3:ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hN0.le 3)
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hU0.le _)
            exact Real.rpow_le_rpow_of_nonpos hU0 hUL (by norm_num)
          _ = N^3*U^(-2-δ) := by rw [← Real.rpow_add hU0]; congr 2; ring
          _ ≤ N^3*N^(-2-δ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hN0 hNU (by linarith)) (by positivity)
          _ = N^(1-δ) := by rw [← Real.rpow_natCast N 3, ← Real.rpow_add hN0]; congr 1; norm_num; ring
    have hb : N^3*(A*U^(1-δ))*(L:ℝ)^(-3:ℝ) ≤ A*N^(1-δ) := by
      calc
        _ = A*(N^3*(U^(1-δ)*(L:ℝ)^(-3:ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcore hA
    exact hh.trans (hb.trans (by nlinarith [mul_nonneg hA (Real.rpow_nonneg hN0.le (1-δ))]))
  · have hLN : (L:ℝ) ≤ N := le_of_not_ge hNL
    have hUN := hUL.trans hLN
    have hh := mellin_profile_crossing_bound hN t L R hL hLN (lt_of_not_ge hRN) hD hpartial
    exact hh.trans (by
      have hp := Real.rpow_le_rpow hU0.le hUN (show 0 ≤ 1-δ by linarith)
      calc
        6*(A*U^(1-δ)) = (6*A)*U^(1-δ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity))


theorem mellin_profile_block_uniform (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ᶠ U : ℝ in atTop, ∀ (N t : ℝ) (L R : ℤ), 1 ≤ N →
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Icc L R, mellinSieveFunction N t n‖ ≤ A*N^(1-δ) := by
  obtain ⟨A,δ,hA,hδ,hbound⟩ := angular_log_phase_uniform B hB
  let ε : ℝ := min δ 1
  have hε : 0 < ε := lt_min hδ zero_lt_one
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  refine ⟨6*A,ε,by positivity,hε,hε1,?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1:ℝ)] with U hbound hU
  intro N t L R hN hlo hhi hL hR
  have hh := mellin_profile_block_bound hN hU hA.le hε hε1 t L R hL hR (by
    intro l r hLl hrR
    apply (hbound t l r hlo hhi (hL.trans (by exact_mod_cast hLl))
      ((by exact_mod_cast hrR : (r:ℝ) ≤ R).trans hR)).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) hA.le)
  simpa only [mul_assoc] using hh

theorem mellin_dilated_profile_block_uniform (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ᶠ U : ℝ in atTop, ∀ (N d t : ℝ) (L R : ℤ), 0 < d → d ≤ N →
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Icc L R, mellinSieveFunction N t (d*n)‖ ≤ A*(N/d)^(1-δ) := by
  obtain ⟨A,δ,hA,hδ,hδ1,hbound⟩ := mellin_profile_block_uniform B hB
  refine ⟨A,δ,hA,hδ,hδ1,?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1:ℝ)] with U hbound hU
  intro N d t L R hd hdN hlo hhi hL hR
  have hN : 0 < N := hd.trans_le hdN
  have he : (∑ n ∈ Icc L R, mellinSieveFunction N t (d*n)) =
      Complex.exp (((-Real.log d*t:ℝ):ℂ)*Complex.I)*
        ∑ n ∈ Icc L R, mellinSieveFunction (N/d) t n := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    exact mellinSieveFunction_dilate hN hd
      (lt_of_lt_of_le zero_lt_one (hU.trans (hL.trans (by exact_mod_cast (mem_Icc.mp hn).1)))) t
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact hbound (N/d) t L R ((one_le_div hd).mpr hdN) hlo hhi hL hR

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SeparatedMellinKernel.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations

lemma separated_cauchy_kernel_sum (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) (t : ℝ) :
    (∑ u ∈ S, 1/(1+(u-t)^2)) ≤ 8 := by
  let F : ℝ → ℝ := fun x => 1/(1+(x-t)^2)
  let F' : ℝ → ℝ := fun x => -2*(x-t)/(1+(x-t)^2)^2
  have hD (x : ℝ) : 0 < 1+(x-t)^2 := by positivity
  have hF : Continuous F := continuous_const.div
    (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
    (fun x => (hD x).ne')
  have hder (x : ℝ) : HasDerivAt F (F' x) x := by
    have hh := ((hasDerivAt_id x).sub_const t).pow 2
    have hi := (hh.const_add 1).inv (hD x).ne'
    convert hi using 1
    · funext y
      simp [F, one_div]
    · dsimp [F']
      ring
  have hb (x : ℝ) : |F' x| ≤ F x := by
    dsimp [F', F]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_pow, abs_of_pos (hD x)]
    apply (div_le_div_iff₀ (sq_pos_of_pos (hD x)) (hD x)).mpr
    have ha := sq_nonneg (|x-t|-1)
    rw [sub_sq, sq_abs] at ha
    nlinarith [hD x]
  have hval (u : ℝ) : F u ≤ ∫ x in u..(u+1), 2*F x := by
    have hh := mrt_value_le_unit_integral F F' F hF hder hF
      (fun x => by dsimp [F]; positivity) hb u
    convert hh using 1
    congr 1
    funext x
    ring
  let M : ℝ := (∑ u ∈ S, |u|)+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hrange : ∀ u ∈ S, -M ≤ u ∧ u+1 ≤ M := by
    intro u hu
    have hh : |u| ≤ ∑ v ∈ S, |v| := single_le_sum (fun v _ => abs_nonneg v) hu
    have hh' := abs_le.mp hh
    dsimp [M]
    constructor <;> linarith
  have hs := mrt_sum_unit_integrals_le S (fun x => 2*F x) (hF.const_mul 2)
    (fun x => by dsimp [F]; positivity) hsep (-M) M (by linarith) hrange
  have hint : (∫ x in -M..M, F x) ≤ Real.pi := by
    change (∫ x in -M..M, (fun y : ℝ => 1/(1+y^2)) (x-t)) ≤ _
    rw [intervalIntegral.integral_comp_sub_right (fun y : ℝ => 1/(1+y^2)) t, integral_one_div_one_add_sq]
    linarith [Real.arctan_lt_pi_div_two (M-t), Real.neg_pi_div_two_lt_arctan (-M-t)]
  calc
    _ = ∑ u ∈ S, F u := rfl
    _ ≤ ∑ u ∈ S, ∫ x in u..(u+1), 2*F x := sum_le_sum fun u _ => hval u
    _ ≤ ∫ x in -M..M, 2*F x := hs
    _ = 2*(∫ x in -M..M, F x) := intervalIntegral.integral_const_mul _ _
    _ ≤ 2*Real.pi := mul_le_mul_of_nonneg_left hint (by norm_num)
    _ ≤ 8 := by linarith [Real.pi_lt_four]

lemma separated_mellin_profile_rows (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) {N : ℝ} (hN : 0 ≤ N) (t : ℝ) :
    (∑ u ∈ S, 4*N/(4+(t-u)^2)) ≤ 32*N := by
  calc
    _ ≤ ∑ u ∈ S, 4*N*(1/(1+(u-t)^2)) := by
      apply sum_le_sum
      intro u _
      rw [mul_one_div, show (t-u)^2 = (u-t)^2 by ring]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    _ = 4*N*(∑ u ∈ S, 1/(1+(u-t)^2)) := (mul_sum _ _ _).symm
    _ ≤ 4*N*8 := mul_le_mul_of_nonneg_left (separated_cauchy_kernel_sum S hsep t)
      (by positivity)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinSieveQuadratic.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped ComplexConjugate

noncomputable def mellinSieveMainKernel (N t : ℝ) : ℂ :=
  Complex.exp (((-Real.log N*t : ℝ) : ℂ)*Complex.I) * ((4*N/(4+t^2) : ℝ) : ℂ)

noncomputable def mellinSieveMain (N : ℝ) (S : Finset ℝ) (b : ℝ → ℂ) : ℝ :=
  N * ∫ v : ℝ, Real.exp (-|v|/(1/2)) *
    ‖mrtExponentialPolynomial S (fun t => b t *
      Complex.exp (((-Real.log N*t : ℝ) : ℂ)*Complex.I)) (fun t => -t) v‖^2

lemma mellinSieveMain_nonneg {N : ℝ} (hN : 0 ≤ N) (S : Finset ℝ) (b : ℝ → ℂ) :
    0 ≤ mellinSieveMain N S b := by
  unfold mellinSieveMain
  apply mul_nonneg hN
  exact integral_nonneg (fun _ => by positivity)

lemma norm_mellinSieveMainKernel {N : ℝ} (hN : 0 ≤ N) (t : ℝ) :
    ‖mellinSieveMainKernel N t‖ = 4*N/(4+t^2) := by
  unfold mellinSieveMainKernel
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma mellinSieveMain_eq (N : ℝ) (S : Finset ℝ) (b : ℝ → ℂ) :
    mellinSieveMain N S b = ∑ t ∈ S, ∑ u ∈ S,
      ((b t*conj (b u))*mellinSieveMainKernel N (t-u)).re := by
  unfold mellinSieveMain
  rw [mrt_weighted_mean_square S _ _ (by norm_num : (0:ℝ) < 1/2), mul_sum]
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  have hp := mrt_phase_pair (-Real.log N*t) (-Real.log N*u)
  rw [show -Real.log N*t - -Real.log N*u = -Real.log N*(t-u) by ring] at hp
  have he : (b t*Complex.exp (((-Real.log N*t : ℝ) : ℂ)*Complex.I))*
      conj (b u*Complex.exp (((-Real.log N*u : ℝ) : ℂ)*Complex.I)) =
      (b t*conj (b u))*Complex.exp (((-Real.log N*(t-u) : ℝ) : ℂ)*Complex.I) := by
    rw [map_mul, ← hp]
    ring
  rw [he]
  unfold mellinSieveMainKernel
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hden : 0 < 4+(t-u)^2 := by positivity
  field_simp
  ring

lemma mellinSieveMain_bound {N : ℝ} (hN : 0 ≤ N) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) (b : ℝ → ℂ) :
    mellinSieveMain N S b ≤ 32*N*∑ t ∈ S, ‖b t‖^2 := by
  rw [mellinSieveMain_eq]
  calc
    _ ≤ ∑ t ∈ S, ∑ u ∈ S, ‖b t‖*‖b u‖*(4*N/(4+(t-u)^2)) := by
      apply sum_le_sum
      intro t _
      apply sum_le_sum
      intro u _
      simpa only [norm_mul, Complex.norm_conj, norm_mellinSieveMainKernel hN] using
        Complex.re_le_norm ((b t*conj (b u))*mellinSieveMainKernel N (t-u))
    _ ≤ _ := by
      apply mrt_symmetric_row_bound S _ (fun t => ‖b t‖) (32*N)
        (fun _ _ _ _ => by positivity) _ (fun t _ => separated_mellin_profile_rows S hsep hN t)
      intro t _ u _
      rw [show (t-u)^2 = (u-t)^2 by ring]


lemma mellin_quadratic_kernel_error (S : Finset ℝ) (b : ℝ → ℂ)
    (K L : ℝ → ℝ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (herror : ∀ t ∈ S, ∀ u ∈ S, ‖K t u-L t u‖ ≤ δ) :
    |(∑ t ∈ S, ∑ u ∈ S, ((b t*conj (b u))*K t u).re) -
      (∑ t ∈ S, ∑ u ∈ S, ((b t*conj (b u))*L t u).re)| ≤
        δ*S.card*∑ t ∈ S, ‖b t‖^2 := by
  have he : (∑ t ∈ S, ∑ u ∈ S, ((b t*conj (b u))*K t u).re) -
      (∑ t ∈ S, ∑ u ∈ S, ((b t*conj (b u))*L t u).re) =
      (∑ t ∈ S, ∑ u ∈ S, (b t*conj (b u))*(K t u-L t u)).re := by
    simp only [Complex.re_sum, mul_sub, Complex.sub_re, sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ‖∑ t ∈ S, ∑ u ∈ S, (b t*conj (b u))*(K t u-L t u)‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ t ∈ S, ∑ u ∈ S, ‖(b t*conj (b u))*(K t u-L t u)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun t _ => norm_sum_le _ _)
    _ ≤ ∑ t ∈ S, ∑ u ∈ S, ‖b t‖*‖b u‖*δ := by
      apply sum_le_sum
      intro t ht
      apply sum_le_sum
      intro u hu
      simp only [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (herror t ht u hu) (by positivity)
    _ = δ*(∑ t ∈ S, ‖b t‖)^2 := by
      simp only [← sum_mul, ← mul_sum]
      ring
    _ ≤ _ := by
      have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun t => ‖b t‖)
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hh
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hδ

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinSieveIntegral.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Complex

lemma mellinSieveFunction_atom (N t x : ℝ) :
    mellinSieveFunction N t x =
      Complex.exp (((-Real.log N*t : ℝ) : ℂ)*I)*mellinSieveAtom N t x := by
  unfold mellinSieveFunction mellinSieveAtom
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma integral_mellinSieveFunction (N t : ℝ) :
    (∫ x in Set.Ioi (0:ℝ), mellinSieveFunction N t x) = mellinSieveMainKernel N t := by
  simp_rw [mellinSieveFunction_atom]
  rw [integral_const_mul, integral_mellinSieveAtom]
  rfl

lemma mellinSieveFunction_tail_norm {N B : ℝ} (hN : 0 < N) (hNB : N ≤ B) (t : ℝ) :
    (∫ x in Set.Ioi B, ‖mellinSieveFunction N t x‖) = N^3/(2*B^2) := by
  have hB : 0 < B := hN.trans_le hNB
  have he (x : ℝ) (hx : x ∈ Set.Ioi B) :
      ‖mellinSieveFunction N t x‖ = N^3*x^(-3:ℝ) := by
    have hNx := hNB.trans hx.le
    rw [norm_mellinSieveFunction, abs_of_nonneg (mellinSieveWeight_nonneg hN.le
      (hN.le.trans hNx)), mellinSieveWeight_right hN hNx,
      Real.rpow_neg (hN.le.trans hNx), Real.rpow_ofNat]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hB]
  norm_num only [neg_add_cancel_left, show (-3:ℝ)+1 = -2 by norm_num]
  rw [Real.rpow_neg hB.le, Real.rpow_two]
  ring

lemma mellinSieveFunction_tail_integrable {N B : ℝ} (hN : 0 < N) (hNB : N ≤ B) (t : ℝ) :
    IntegrableOn (mellinSieveFunction N t) (Set.Ioi B) := by
  have hB : 0 < B := hN.trans_le hNB
  have hm : AEStronglyMeasurable (mellinSieveFunction N t) (volume.restrict (Set.Ioi B)) :=
    ((mellinSieveFunction_continuousOn hN t).mono (by
      intro x hx
      exact (hB.trans hx).le)).aestronglyMeasurable measurableSet_Ioi
  apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hB).const_mul (N^3) |>.mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mellinSieveFunction, abs_of_nonneg (mellinSieveWeight_nonneg hN.le
    (hB.trans hx).le), mellinSieveWeight_right hN (hNB.trans hx.le),
    Real.rpow_neg (hB.trans hx).le, Real.rpow_ofNat]
  exact le_of_eq (by ring)

lemma mellinSieveFunction_integrable {N : ℝ} (hN : 0 < N) (t : ℝ) :
    IntegrableOn (mellinSieveFunction N t) (Set.Ioi 0) := by
  have hleft : IntegrableOn (mellinSieveFunction N t) (Set.Ioc 0 N) :=
    ((mellinSieveFunction_continuousOn hN t).mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hright := mellinSieveFunction_tail_integrable hN le_rfl t
  have hu : Set.Ioc (0:ℝ) N ∪ Set.Ioi N = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (h | h) <;> linarith [hN]
    · intro hx
      by_cases hxN : x ≤ N
      · exact Or.inl ⟨hx,hxN⟩
      · exact Or.inr (lt_of_not_ge hxN)
  rw [← hu]
  exact hleft.union hright


theorem mellinSieveFunction_integral_error {N B : ℝ} (hN : 0 < N) (hNB : N ≤ B) (t : ℝ) :
    ‖(∫ x in (0:ℝ)..B, mellinSieveFunction N t x) - mellinSieveMainKernel N t‖ ≤
      N^3/(2*B^2) := by
  have hB := hN.trans_le hNB
  have hi := mellinSieveFunction_integrable hN t
  have hu : Set.Ioc (0:ℝ) B ∪ Set.Ioi B = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (h | h) <;> linarith [hB]
    · intro hx
      by_cases hxB : x ≤ B
      · exact Or.inl ⟨hx,hxB⟩
      · exact Or.inr (lt_of_not_ge hxB)
  have he := setIntegral_union (f := mellinSieveFunction N t)
    (s := Set.Ioc 0 B) (t := Set.Ioi B) (by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact (not_lt_of_ge hx.2) hy)
    measurableSet_Ioi (hi.mono_set Set.Ioc_subset_Ioi_self)
    (hi.mono_set (Set.Ioi_subset_Ioi hB.le))
  rw [hu, integral_mellinSieveFunction] at he
  rw [intervalIntegral.integral_of_le hB.le, he,
    show ((∫ x in Set.Ioc (0:ℝ) B, mellinSieveFunction N t x) -
      ((∫ x in Set.Ioc (0:ℝ) B, mellinSieveFunction N t x)+
        ∫ x in Set.Ioi B, mellinSieveFunction N t x)) =
      -(∫ x in Set.Ioi B, mellinSieveFunction N t x) by ring, norm_neg]
  exact (norm_integral_le_integral_norm _).trans_eq (mellinSieveFunction_tail_norm hN hNB t)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinSieveRemainder.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset
open scoped Classical ComplexConjugate

lemma primeDivisorEvents_subset_iff {P D : Finset ℕ}
    (hD : D ⊆ P) (hprime : ∀ p ∈ D, p.Prime) (n : ℕ) :
    D ⊆ primeDivisorEvents P n ↔ (∏ p ∈ D, p) ∣ n := by
  rw [primeProduct_dvd_iff D hprime]
  constructor
  · intro h p hp
    exact (mem_filter.mp (h hp)).2
  · intro h p hp
    exact mem_filter.mpr ⟨hD hp, h p hp⟩

noncomputable def mellinSieveDiscreteKernel (K d : ℕ) (N t : ℝ) : ℂ :=
  mellinSampleKernel ((Icc 1 K).filter (fun n => d ∣ n)) (fun n => mellinSieveWeight N n) t

noncomputable def mellinSieveSquareWeight (N : ℝ) (S : Finset ℝ) (b : ℝ → ℂ) (n : ℕ) : ℝ :=
  mellinSieveWeight N n * ‖∑ t ∈ S, b t *
    Complex.exp (((-Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)‖^2

lemma mellinSieveSquareWeight_nonneg {N : ℝ} (hN : 0 ≤ N)
    (S : Finset ℝ) (b : ℝ → ℂ) (n : ℕ) : 0 ≤ mellinSieveSquareWeight N S b n := by
  exact mul_nonneg (mellinSieveWeight_nonneg hN (Nat.cast_nonneg n)) (sq_nonneg _)

lemma mellinSieveMain_div (N : ℝ) (S : Finset ℝ) (b : ℝ → ℂ) (d : ℕ) :
    mellinSieveMain N S b / d = ∑ t ∈ S, ∑ u ∈ S,
      ((b t*conj (b u))*(mellinSieveMainKernel N (t-u)/(d : ℂ))).re := by
  rw [mellinSieveMain_eq, sum_div]
  apply sum_congr rfl
  intro t _
  rw [sum_div]
  apply sum_congr rfl
  intro u _
  rw [← mul_div_assoc]
  simp only [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]


theorem mellin_sieve_remainder_bound {P D : Finset ℕ}
    (hD : D ⊆ P) (hprime : ∀ p ∈ D, p.Prime)
    (K : ℕ) (N : ℝ) (S : Finset ℝ) (b : ℝ → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hkernel : ∀ t ∈ S, ∀ u ∈ S,
      ‖mellinSieveDiscreteKernel K (∏ p ∈ D, p) N (t-u) -
        mellinSieveMainKernel N (t-u)/((∏ p ∈ D, p : ℕ) : ℂ)‖ ≤ δ) :
    |sieveRemainder (fun n : Icc 1 K => primeDivisorEvents P n)
      (fun n => mellinSieveSquareWeight N S b n) (mellinSieveMain N S b)
      (fun p => 1/(p : ℝ)) D| ≤ δ*S.card*∑ t ∈ S, ‖b t‖^2 := by
  have hcond (n : Icc 1 K) := primeDivisorEvents_subset_iff hD hprime n
  have hi : sieveIntersection (fun n : Icc 1 K => primeDivisorEvents P n)
      (fun n => mellinSieveSquareWeight N S b n) D =
      ∑ n ∈ (Icc 1 K).filter (fun n => (∏ p ∈ D, p) ∣ n), mellinSieveSquareWeight N S b n := by
    unfold sieveIntersection
    simp_rw [hcond]
    rw [(Icc 1 K).sum_coe_sort (fun n : ℕ => if (∏ p ∈ D, p) ∣ n then
      mellinSieveSquareWeight N S b n else 0), sum_filter]
  have hp : (∏ p ∈ D, 1/(p : ℝ)) = 1/((∏ p ∈ D, p : ℕ) : ℝ) := by
    rw [prod_div_distrib]
    simp
  unfold sieveRemainder
  rw [hi, hp, mul_one_div, mellinSieveMain_div]
  rw [show (∑ n ∈ (Icc 1 K).filter (fun n => (∏ p ∈ D, p) ∣ n),
      mellinSieveSquareWeight N S b n) = ∑ t ∈ S, ∑ u ∈ S,
      ((b t*conj (b u))*mellinSieveDiscreteKernel K (∏ p ∈ D, p) N (t-u)).re from
    mellin_weighted_dual_identity _ S (fun n => mellinSieveWeight N n) b]
  exact mellin_quadratic_kernel_error S b _ _ hδ hkernel

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinSieveGrid.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset MeasureTheory

lemma sum_grid_eq_filter {E : Type*} [AddCommMonoid E] (f : ℕ → E)
    (K d : ℕ) (hd : 0 < d) :
    (∑ m ∈ range (K/d), f (d*(m+1))) =
      ∑ n ∈ (Icc 1 K).filter (fun n => d ∣ n), f n := by
  rw [riemann_sum_range_succ_eq_Icc (fun m => f (d*m))]
  apply sum_bij (fun m _ => d*m)
  · intro m hm
    obtain ⟨hm1, hmK⟩ := mem_Icc.mp hm
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right _ _⟩
    have hh := (Nat.le_div_iff_mul_le hd).mp hmK
    simpa only [Nat.mul_comm] using hh
  · intro m hm n hn he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro n hn
    obtain ⟨hnK, hdn⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnK⟩ := mem_Icc.mp hnK
    have he : d*(n/d) = n := Nat.mul_div_cancel' hdn
    refine ⟨n/d, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnK⟩, he⟩
    have hdle := Nat.le_of_dvd (by omega : 0 < n) hdn
    exact Nat.div_pos hdle hd
  · intro m hm
    rfl

lemma mellinSieve_grid_riemann {N d : ℝ} (hN : 0 < N) (hd : 0 < d)
    (M : ℕ) (t : ℝ) :
    ‖(∑ m ∈ range M, mellinSieveFunction N t (d*(m+1))) -
      (d⁻¹ : ℂ)*(∫ x in (0:ℝ)..d*M, mellinSieveFunction N t x)‖ ≤
        (M:ℝ)*d*((3+|t|)/N) := by
  have hh := lipschitz_riemann_sum_error
    (fun x => mellinSieveFunction N t (d*x)) M
    (L := d*((3+|t|)/N)) (by positivity) (by
      intro x hx y hy
      have hb := mellinSieveFunction_sub hN (mul_nonneg hd.le hx.1)
        (mul_nonneg hd.le hy.1) t
      rw [← mul_sub, abs_mul, abs_of_pos hd] at hb
      exact hb.trans_eq (by ring))
  rw [intervalIntegral.integral_comp_mul_left (f := mellinSieveFunction N t) hd.ne', mul_zero,
    Complex.real_smul] at hh
  simpa only [mul_assoc, Complex.ofReal_inv] using hh


theorem mellinSieve_grid_error {N : ℝ} (hN : 0 < N) (K d : ℕ) (hd : 0 < d)
    (hB : N ≤ (d:ℝ)*(K/d:ℕ)) (t : ℝ) :
    ‖mellinSieveDiscreteKernel K d N t-mellinSieveMainKernel N t/(d:ℂ)‖ ≤
      (K/d:ℕ)*(d:ℝ)*((3+|t|)/N) + N^3/((d:ℝ)*2*((d:ℝ)*(K/d:ℕ))^2) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have he : mellinSieveDiscreteKernel K d N t =
      ∑ m ∈ range (K/d), mellinSieveFunction N t ((d:ℝ)*(m+1)) := by
    unfold mellinSieveDiscreteKernel mellinSampleKernel
    change (∑ n ∈ (Icc 1 K).filter (fun n => d ∣ n), mellinSieveFunction N t n) = _
    rw [← sum_grid_eq_filter (fun n => mellinSieveFunction N t n) K d hd]
    apply sum_congr rfl
    intro m hm
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [he]
  have hg := mellinSieve_grid_riemann hN hdR (K/d) t
  have ht := mellinSieveFunction_integral_error hN hB t
  let I : ℂ := ∫ x in (0:ℝ)..(d:ℝ)*(K/d:ℕ), mellinSieveFunction N t x
  calc
    _ ≤ ‖(∑ m ∈ range (K/d), mellinSieveFunction N t ((d:ℝ)*(m+1))) - (d:ℂ)⁻¹*I‖ +
        ‖(d:ℂ)⁻¹*I-mellinSieveMainKernel N t/(d:ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (K/d:ℕ)*(d:ℝ)*((3+|t|)/N) + N^3/((d:ℝ)*2*((d:ℝ)*(K/d:ℕ))^2) := by
      apply add_le_add hg
      rw [div_eq_mul_inv, mul_comm (mellinSieveMainKernel N t), ← mul_sub,
        norm_mul, norm_inv, Complex.norm_natCast]
      have hh := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hdR.le)
      exact hh.trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterLFunctionCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Finset LargePrimeGaps

lemma sum_nat_Icc_int_cast {E : Type*} [AddCommMonoid E] (f : ℤ → E) (a b : ℕ) :
    (∑ n ∈ Icc a b, f (n:ℤ)) = ∑ n ∈ Icc (a:ℤ) (b:ℤ), f n := by
  apply sum_bij (fun (n : ℕ) _ => (n:ℤ))
  · intro n hn
    exact mem_Icc.mpr ⟨by exact_mod_cast (mem_Icc.mp hn).1,
      by exact_mod_cast (mem_Icc.mp hn).2⟩
  · intro n _ m _ h
    exact_mod_cast h
  · intro m hm
    have hm0 : 0 ≤ m := (Nat.cast_nonneg a).trans (mem_Icc.mp hm).1
    refine ⟨m.toNat, mem_Icc.mpr ⟨?_,?_⟩, Int.toNat_of_nonneg hm0⟩
    · exact_mod_cast (show (a:ℤ) ≤ (m.toNat:ℤ) by simpa [Int.toNat_of_nonneg hm0] using (mem_Icc.mp hm).1)
    · exact_mod_cast (show (m.toNat:ℤ) ≤ (b:ℤ) by simpa [Int.toNat_of_nonneg hm0] using (mem_Icc.mp hm).2)
  · intro n hn
    rfl

lemma character_LFunction_cutoff_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 1 ≤ s.re)
    (hs2 : s.re ≤ 2) (N : ℕ) (hN : 1 ≤ N) (ht : |s.im| ≤ N) :
    ‖χ.LFunction s - ∑ n ∈ Icc 1 N, χ (n:ZMod q)*(n:ℂ)^(-s)‖ ≤ 4*((q:ℝ)+1) := by
  have hs0 : 0 < s.re := by linarith
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  let A := seriesDiscrepancy (positiveCoefficients (fun n => χ (n:ZMod q))) 0
  have he := regularSeries_cutoff (positiveCoefficients_zero (fun n => χ (n:ZMod q)))
    (D := (q:ℝ)+1) (by positivity) (fun t _ => discrepancy_character_bound hχ t) hN hs0
  rw [regularSeries_character_eq hχ hs0] at he
  simp only [zero_mul, sub_zero] at he
  have hp : (∑ n ∈ Icc 1 N, positiveCoefficients (fun n => χ (n:ZMod q)) n*(n:ℂ)^(-s)) =
      ∑ n ∈ Icc 1 N, χ (n:ZMod q)*(n:ℂ)^(-s) := by
    apply sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    simp [positiveCoefficients, hn0]
  rw [hp] at he
  have htbound := discrepancyTail_norm_le hN0 (by positivity : (0:ℝ) ≤ q+1)
    (measurable_seriesDiscrepancy _ (0:ℂ))
    (fun t (_ : (N:ℝ) < t) => discrepancy_character_bound hχ t) hs0
  have hpow : (N:ℝ)^(-s.re) ≤ (N:ℝ)⁻¹ := by
    simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hNR (show -s.re ≤ -1 by linarith)
  have hnorm : ‖s‖ ≤ 2+(N:ℝ) := by
    have hh := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs0] at hh
    linarith
  have htail : ‖discrepancyTail A N s‖ ≤ ((q:ℝ)+1)*(N:ℝ)⁻¹ := by
    exact htbound.trans (by
      calc
        _ ≤ ((q:ℝ)+1)*(N:ℝ)^(-s.re) := div_le_self (by positivity) hs
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity))
  have hc : ‖A N * (N:ℂ)^(-s)‖ ≤ ((q:ℝ)+1)*(N:ℝ)⁻¹ := by
    rw [norm_mul, show (N:ℂ) = ((N:ℝ):ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos hN0, neg_re]
    exact mul_le_mul (discrepancy_character_bound hχ N) hpow (by positivity) (by positivity)
  have herr : χ.LFunction s - ∑ n ∈ Icc 1 N, χ (n:ZMod q)*(n:ℂ)^(-s) =
      -(A N*(N:ℂ)^(-s))+s*discrepancyTail A N s := by
    dsimp [A]
    rw [he]
    abel
  rw [herr]
  calc
    _ ≤ ‖A N*(N:ℂ)^(-s)‖ + ‖s‖*‖discrepancyTail A N s‖ := by
      simpa only [norm_neg,norm_mul] using norm_add_le (-(A N*(N:ℂ)^(-s))) (s*discrepancyTail A N s)
    _ ≤ ((q:ℝ)+1)*(N:ℝ)⁻¹ + (2+(N:ℝ))*(((q:ℝ)+1)*(N:ℝ)⁻¹) :=
      (add_le_add) hc (mul_le_mul hnorm htail (norm_nonneg _) (by positivity))
    _ ≤ 4*((q:ℝ)+1) := by
      have hNi : (N:ℝ)*(N:ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN0.ne'
      have hile : (N:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNR
      nlinarith [Nat.cast_nonneg (α := ℝ) q]

lemma character_LFunction_head_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 ≤ s.re) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ (n:ZMod q)*(n:ℂ)^(-s)‖ ≤ 1+Real.log N := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖χ (n:ZMod q)*(n:ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)⁻¹ := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      rw [norm_mul, show (n:ℂ) = ((n:ℝ):ℂ) by simp,
        norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
      exact (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans
        (by simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show -s.re ≤ -1 by linarith))
    _ = (harmonic N:ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ _ := harmonic_le_one_add_log N

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinSieveHighFrequency.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology


theorem mellin_profile_high_blocks (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ V : ℝ, 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (N d t : ℝ) (Z K J : ℕ), 0 < d → d ≤ N → 0 < Z → V ≤ Z →
        K ≤ 2^J*Z → ((2^J*Z:ℕ):ℝ)^(1/2:ℝ) ≤ |t/(2*Real.pi)| →
        |t/(2*Real.pi)| ≤ (Z:ℝ)^B →
        ‖∑ n ∈ Ioc Z K, mellinSieveFunction N t (d*n)‖ ≤
          (J:ℝ)*A*(N/d)^(1-δ) := by
  obtain ⟨A,δ,hA,hδ,hδ1,hbound⟩ := mellin_dilated_profile_block_uniform B hB
  obtain ⟨V,hV⟩ := eventually_atTop.mp hbound
  refine ⟨A,δ,V,hA,hδ,hδ1,?_⟩
  intro N d t Z K J hd hdN hZ hVZ hK hlo hhi
  have hblocks := sum_dyadic_blocks (Ioc Z K)
    (fun n => mellinSieveFunction N t (d*n)) Z J (by
      intro n hn
      exact ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hK⟩)
  rw [hblocks]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range J, A*(N/d)^(1-δ) := by
      apply sum_le_sum
      intro j hj
      have hjJ : j ≤ J := (mem_range.mp hj).le
      have hZU : Z ≤ 2^j*Z := by
        simpa only [one_mul] using Nat.mul_le_mul_right Z (Nat.one_le_pow j 2 (by norm_num))
      have hUU : 2^j*Z ≤ 2^J*Z := Nat.mul_le_mul_right Z
        (Nat.pow_le_pow_right (by norm_num) hjJ)
      have he : ((Ioc Z K).filter (fun n => 2^j*Z < n ∧ n ≤ 2^(j+1)*Z)) =
          Icc (2^j*Z+1) (min K (2^(j+1)*Z)) := by
        ext n
        simp only [mem_filter, mem_Ioc, mem_Icc, le_min_iff]
        omega
      rw [he]
      have hcast := sum_nat_Icc_int_cast (fun n : ℤ => mellinSieveFunction N t (d*n))
        (2^j*Z+1) (min K (2^(j+1)*Z))
      simp only [Int.cast_natCast] at hcast
      rw [hcast]
      apply hV ((2^j*Z:ℕ):ℝ) (hVZ.trans (by exact_mod_cast hZU)) N d t _ _ hd hdN
      · exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hUU) (by norm_num)).trans hlo
      · exact hhi.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hZU) (by linarith))
      · push_cast
        linarith
      · have hh : min K (2^(j+1)*Z) ≤ 2*(2^j*Z) := by
          have hm := min_le_right K (2^(j+1)*Z)
          simpa only [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm
        exact_mod_cast hh
    _ = _ := by simp; ring

lemma mellin_profile_small_sum {N d : ℝ} (hN : 0 < N) (hd : 0 ≤ d)
    (t : ℝ) (M Z : ℕ) (hMZ : M ≤ Z) :
    ‖∑ m ∈ Icc 1 M, mellinSieveFunction N t (d*m)‖ ≤ d*(Z:ℝ)^2/N := by
  have hpoint (m : ℕ) (hm : m ∈ Icc 1 M) :
      ‖mellinSieveFunction N t (d*m)‖ ≤ d*(Z:ℝ)/N := by
    apply (norm_mellinSieveFunction_le hN (mul_nonneg hd (Nat.cast_nonneg m)) t).trans
    apply div_le_div_of_nonneg_right _ hN.le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Icc.mp hm).2.trans hMZ) hd
  calc
    _ ≤ ∑ m ∈ Icc 1 M, ‖mellinSieveFunction N t (d*m)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Icc 1 M, d*(Z:ℝ)/N := sum_le_sum hpoint
    _ = (M:ℝ)*(d*(Z:ℝ)/N) := by simp
    _ ≤ (Z:ℝ)*(d*(Z:ℝ)/N) := mul_le_mul_of_nonneg_right (by exact_mod_cast hMZ) (by positivity)
    _ = _ := by ring

lemma mellinSieveDiscreteKernel_grid (N t : ℝ) (K d : ℕ) (hd : 0 < d) :
    mellinSieveDiscreteKernel K d N t =
      ∑ m ∈ Icc 1 (K/d), mellinSieveFunction N t ((d:ℝ)*m) := by
  unfold mellinSieveDiscreteKernel mellinSampleKernel
  change (∑ n ∈ (Icc 1 K).filter (fun n => d ∣ n), mellinSieveFunction N t n) = _
  rw [← sum_grid_eq_filter (fun n => mellinSieveFunction N t n) K d hd,
    riemann_sum_range_succ_eq_Icc (fun m => mellinSieveFunction N t ((d*m:ℕ):ℝ))]
  apply sum_congr rfl
  intro m hm
  simp only [Nat.cast_mul]


theorem mellinSieve_high_error (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ V : ℝ, 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (N t : ℝ) (d K Z J : ℕ), 0 < d → (d:ℝ) ≤ N → 0 < Z → V ≤ Z →
        K/d ≤ 2^J*Z → ((2^J*Z:ℕ):ℝ)^(1/2:ℝ) ≤ |t/(2*Real.pi)| →
        |t/(2*Real.pi)| ≤ (Z:ℝ)^B →
        ‖mellinSieveDiscreteKernel K d N t-mellinSieveMainKernel N t/(d:ℂ)‖ ≤
          (d:ℝ)*(Z:ℝ)^2/N + (J:ℝ)*A*(N/d)^(1-δ) + 4*N/((d:ℝ)*(4+t^2)) := by
  obtain ⟨A,δ,V,hA,hδ,hδ1,hbound⟩ := mellin_profile_high_blocks B hB
  refine ⟨A,δ,V,hA,hδ,hδ1,?_⟩
  intro N t d K Z J hd hdN hZ hV hK hlo hhi
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hN : 0 < N := hdR.trans_le hdN
  have hb := hbound N d t Z (K/d) J hdR hdN hZ hV hK hlo hhi
  have he : (∑ m ∈ Icc 1 (K/d), mellinSieveFunction N t ((d:ℝ)*m)) =
      (∑ m ∈ Icc 1 (min Z (K/d)), mellinSieveFunction N t ((d:ℝ)*m)) +
        ∑ m ∈ Ioc Z (K/d), mellinSieveFunction N t ((d:ℝ)*m) := by
    have hu : Icc 1 (K/d) = Icc 1 (min Z (K/d)) ∪ Ioc Z (K/d) := by
      ext m
      simp only [mem_Icc, mem_Ioc, mem_union, le_min_iff]
      omega
    rw [hu, sum_union]
    apply disjoint_left.mpr
    intro m hm hm'
    have := (mem_Icc.mp hm).2
    have := (mem_Ioc.mp hm').1
    omega
  rw [mellinSieveDiscreteKernel_grid N t K d hd, he]
  have hs := mellin_profile_small_sum hN hdR.le t (min Z (K/d)) Z (min_le_left _ _)
  have hm : ‖mellinSieveMainKernel N t/(d:ℂ)‖ = 4*N/((d:ℝ)*(4+t^2)) := by
    rw [norm_div, norm_mellinSieveMainKernel hN.le, Complex.norm_natCast]
    field_simp
  calc
    _ ≤ ‖∑ m ∈ Icc 1 (min Z (K/d)), mellinSieveFunction N t ((d:ℝ)*m)‖ +
        ‖∑ m ∈ Ioc Z (K/d), mellinSieveFunction N t ((d:ℝ)*m)‖ +
          ‖mellinSieveMainKernel N t/(d:ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by rw [hm]; exact add_le_add (add_le_add hs hb) le_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinSieveScale.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

lemma mellinSieve_grid_error_coarse {N : ℝ} (hN : 0 < N) (K d : ℕ) (hd : 0 < d)
    (hNK : N ≤ (K:ℝ)/2) (hdK : (d:ℝ) ≤ (K:ℝ)/2) (t : ℝ) :
    ‖mellinSieveDiscreteKernel K d N t-mellinSieveMainKernel N t/(d:ℂ)‖ ≤
      (K:ℝ)*(3+|t|)/N + 2*N^3/((d:ℝ)*(K:ℝ)^2) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hK0 : (0:ℝ) < K := by linarith
  let L : ℝ := (d:ℝ)*(K/d:ℕ)
  have hL : (K:ℝ)/2 ≤ L := by
    have hmod : K % d < d := Nat.mod_lt K hd
    have he := Nat.mod_add_div K d
    have heR : (K:ℝ) = (K % d:ℕ)+(d:ℝ)*(K/d:ℕ) := by exact_mod_cast he.symm
    have hmR : ((K % d:ℕ):ℝ) < d := by exact_mod_cast hmod
    dsimp [L]
    linarith
  have hLK : L ≤ K := by dsimp [L]; exact_mod_cast Nat.mul_div_le K d
  have hL0 : 0 < L := (by linarith : 0 < (K:ℝ)/2).trans_le hL
  have hh := mellinSieve_grid_error hN K d hd (hNK.trans hL) t
  apply hh.trans
  apply add_le_add
  · have ht : 0 ≤ (3+|t|)/N := by positivity
    calc
      _ = L*((3+|t|)/N) := by dsimp [L]; ring
      _ ≤ _ := by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hLK ht
  · change N^3/((d:ℝ)*2*L^2) ≤ _
    calc
      _ ≤ N^3/((d:ℝ)*2*((K:ℝ)/2)^2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL 2) (by positivity)
      _ = _ := by field_simp


theorem mellinSieve_integer_scale_low (q d : ℕ) (hq : 2 ≤ q) (hd : 0 < d) (hdq : d ≤ q)
    {N t : ℝ} (hNlo : (q:ℝ)^10 ≤ N) (hNhi : N ≤ (q:ℝ)^11)
    (ht : |t| ≤ (q:ℝ)^7) :
    ‖mellinSieveDiscreteKernel (q^12) d N t-mellinSieveMainKernel N t/(d:ℂ)‖ ≤
      6*(q:ℝ)^9 := by
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hN : 0 < N := (pow_pos hq0 10).trans_le hNlo
  have hNK : N ≤ ((q^12:ℕ):ℝ)/2 := by
    push_cast
    apply hNhi.trans
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), pow_succ]
    nlinarith [pow_pos hq0 11]
  have hdK : (d:ℝ) ≤ ((q^12:ℕ):ℝ)/2 := by
    have hdR : (d:ℝ) ≤ q := by exact_mod_cast hdq
    have hp : (q:ℝ)^2 ≤ (q:ℝ)^12 := pow_le_pow_right₀ hq1 (by norm_num)
    push_cast
    linarith [sq_nonneg ((q:ℝ)-2)]
  have hh := mellinSieve_grid_error_coarse hN (q^12) d hd hNK hdK t
  have hfirst : ((q^12:ℕ):ℝ)*(3+|t|)/N ≤ 4*(q:ℝ)^9 := by
    calc
      _ ≤ (q:ℝ)^12*(3+(q:ℝ)^7)/(q:ℝ)^10 := by push_cast; gcongr
      _ = (q:ℝ)^2*(3+(q:ℝ)^7) := by field_simp
      _ ≤ 4*(q:ℝ)^9 := by
        have hp := one_le_pow₀ hq1 (n := 7)
        nlinarith [mul_nonneg (sq_nonneg (q:ℝ)) (sub_nonneg.mpr hp)]
  have hsecond : 2*N^3/((d:ℝ)*((q^12:ℕ):ℝ)^2) ≤ 2*(q:ℝ)^9 := by
    have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
    calc
      _ ≤ 2*((q:ℝ)^11)^3/(1*((q:ℝ)^12)^2) := by push_cast; gcongr
      _ = _ := by field_simp
  exact hh.trans (by linarith)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinSieveUniform.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

lemma mellin_integer_dyadic_scale (q : ℕ) (hq : 0 < q) :
    q^12 ≤ 2^(Nat.log 2 (q^3)+1)*q^9 ∧
      2^(Nat.log 2 (q^3)+1)*q^9 ≤ 2*q^12 := by
  have hlo := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (q^3)).le
  have hhi := Nat.pow_log_le_self 2 (pow_ne_zero 3 hq.ne')
  constructor
  · convert Nat.mul_le_mul_right (q^9) hlo using 1; ring
  · rw [pow_succ]
    have hh := Nat.mul_le_mul_right (2*q^9) hhi
    convert hh using 1 <;> ring

lemma mellin_integer_frequency_scale (q : ℕ) (hq : 16 ≤ q) {t : ℝ}
    (ht : (q:ℝ)^7 ≤ |t|) :
    (((2^(Nat.log 2 (q^3)+1)*q^9:ℕ):ℝ))^(1/2:ℝ) ≤ |t/(2*Real.pi)| := by
  have hqR : (16:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hs := (mellin_integer_dyadic_scale q (by omega)).2
  have hsR : (((2^(Nat.log 2 (q^3)+1)*q^9:ℕ):ℝ)) ≤ 2*(q:ℝ)^12 := by exact_mod_cast hs
  have hroot : (((2^(Nat.log 2 (q^3)+1)*q^9:ℕ):ℝ))^(1/2:ℝ) ≤ 2*(q:ℝ)^6 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
    nlinarith [pow_nonneg hq0.le 12]
  apply hroot.trans
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi), le_div_iff₀ (by positivity)]
  have hp : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have h1 : 2*(q:ℝ)^6*(2*Real.pi) ≤ 16*(q:ℝ)^6 := by nlinarith [pow_nonneg hq0.le 6]
  have h2 : 16*(q:ℝ)^6 ≤ (q:ℝ)^7 := by
    calc
      16*(q:ℝ)^6 ≤ (q:ℝ)*(q:ℝ)^6 := mul_le_mul_of_nonneg_right hqR (pow_nonneg hq0.le 6)
      _ = (q:ℝ)^7 := by ring
  exact h1.trans (h2.trans ht)


theorem mellinSieve_integer_scale_uniform (B : ℝ) (hB : 1 ≤ B) :
    ∃ A δ V : ℝ, 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (q d : ℕ), 16 ≤ q → 0 < d → d ≤ q → V ≤ (q:ℝ)^9 →
      ∀ (N t : ℝ), (q:ℝ)^10 ≤ N → N ≤ (q:ℝ)^11 → |t| ≤ (q:ℝ)^B →
      ‖mellinSieveDiscreteKernel (q^12) d N t-mellinSieveMainKernel N t/(d:ℂ)‖ ≤
        6*(q:ℝ)^9 + (Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ) := by
  obtain ⟨A,δ,V,hA,hδ,hδ1,hhigh⟩ := mellinSieve_high_error B (by linarith)
  refine ⟨A,δ,V,hA,hδ,hδ1,?_⟩
  intro q d hq hd hdq hV N t hNlo hNhi ht
  have hqR : (16:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hN : 0 < N := (pow_pos hq0 10).trans_le hNlo
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdR : (d:ℝ) ≤ q := by exact_mod_cast hdq
  have hdN : (d:ℝ) ≤ N := hdR.trans ((le_self_pow₀ hq1 (by norm_num : 10 ≠ 0)).trans hNlo)
  have hrest : 0 ≤ (Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ) := by positivity
  by_cases htlow : |t| ≤ (q:ℝ)^7
  · exact (mellinSieve_integer_scale_low q d (by omega) hd hdq hNlo hNhi htlow).trans (le_add_of_nonneg_right hrest)
  have htbig : (q:ℝ)^7 ≤ |t| := le_of_not_ge htlow
  have hlo := mellin_integer_frequency_scale q hq htbig
  have hhi : |t/(2*Real.pi)| ≤ (((q^9:ℕ):ℝ))^B := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)]
    apply (div_le_self (abs_nonneg t) (by linarith [Real.pi_gt_three] : 1 ≤ 2*Real.pi)).trans
    apply ht.trans
    exact Real.rpow_le_rpow hq0.le (by
      simpa only [Nat.cast_pow] using le_self_pow₀ hq1 (by norm_num : 9 ≠ 0)) (by linarith)
  have hk : q^12/d ≤ 2^(Nat.log 2 (q^3)+1)*q^9 :=
    (Nat.div_le_self _ _).trans (mellin_integer_dyadic_scale q (by omega)).1
  have hh := hhigh N t d (q^12) (q^9) (Nat.log 2 (q^3)+1) hd hdN
    (pow_pos (by omega : 0 < q) 9) (by simpa only [Nat.cast_pow] using hV) hk hlo hhi
  have hs : (d:ℝ)*((q^9:ℕ):ℝ)^2/N ≤ (q:ℝ)^9 := by
    calc
      _ ≤ (q:ℝ)*((q:ℝ)^9)^2/(q:ℝ)^10 := by push_cast; gcongr
      _ = _ := by field_simp
  have hm : 4*N/((d:ℝ)*(4+t^2)) ≤ (q:ℝ)^9 := by
    have ht2 : (q:ℝ)^14 ≤ t^2 := by
      have hp := pow_le_pow_left₀ (pow_nonneg hq0.le 7) htbig 2
      simpa only [sq_abs, ← pow_mul] using hp
    have hq3 : (4:ℝ) ≤ (q:ℝ)^3 := by nlinarith [one_le_pow₀ hq1 (n := 2)]
    have hq14 : 4*(q:ℝ)^11 ≤ (q:ℝ)^14 := by
      have hp := mul_le_mul_of_nonneg_left hq3 (pow_nonneg hq0.le 11)
      convert hp using 1 <;> ring
    have hx : 4*N ≤ (d:ℝ)*(4+t^2) := by nlinarith [hNhi, hd1, sq_nonneg t]
    exact ((div_le_one (by positivity)).mpr hx).trans (one_le_pow₀ hq1)
  have hp : (N/(d:ℝ))^(1-δ) ≤ N^(1-δ) :=
    Real.rpow_le_rpow (by positivity) (div_le_self hN.le hd1) (by linarith)
  have hj : (Nat.log 2 (q^3)+1:ℕ)*A*(N/d)^(1-δ) ≤
      (Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ) := mul_le_mul_of_nonneg_left hp (by positivity)
  exact hh.trans (by linarith [pow_nonneg hq0.le 9])

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinPrimeSampling.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical


theorem mellin_prime_sampling : ∃ C : ℝ, 0 < C ∧
    ∀ (K Z : ℕ) (P Q : Finset ℕ) (N : ℝ) (S : Finset ℝ) (δ : ℝ),
      2 ≤ Z → 0 < N → 0 ≤ δ →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z) →
      Q ⊆ Icc 1 K → (∀ q ∈ Q, q.Prime ∧ Z < q) →
      (∀ q ∈ Q, N ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*N) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) →
      (∀ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ Z),
        ∀ t ∈ S, ∀ u ∈ S,
          ‖mellinSieveDiscreteKernel K (∏ p ∈ D, p) N (t-u) -
            mellinSieveMainKernel N (t-u)/((∏ p ∈ D, p : ℕ) : ℂ)‖ ≤ δ) →
      ∀ a : ℕ → ℂ,
      (∑ t ∈ S, ‖mrtExponentialPolynomial Q a (fun n => -Real.log (n : ℝ)) t‖^2) ≤
        8*(32*C*N*(∏ p ∈ P, (1-1/(p : ℝ))) + (Z+1:ℕ)*δ*S.card)*
          ∑ q ∈ Q, ‖a q‖^2 := by
  obtain ⟨C, hC, hsieve⟩ := prime_weighted_sieve
  refine ⟨C, hC, ?_⟩
  intro K Z P Q N S δ hZ hN hδ hP hQ hQprime hQN hsep hkernel a
  have hprod : 0 ≤ ∏ p ∈ P, (1-1/(p : ℝ)) := by
    apply prod_nonneg
    intro p hp
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (hP p hp).1.one_lt.le
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ) < p)).mpr hp1)
  have hcost : 0 ≤ 8*(32*C*N*(∏ p ∈ P, (1-1/(p : ℝ))) +
      (Z+1:ℕ)*δ*S.card) := by positivity
  apply mellin_samples_of_dual Q S a hcost
  intro b
  let B : ℝ := ∑ t ∈ S, ‖b t‖^2
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => sq_nonneg _)
  have hR : 0 ≤ δ*S.card*B := by positivity
  have hrem (D : Finset ℕ)
      (hD : D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ Z)) :
      |sieveRemainder (fun n : Icc 1 K => primeDivisorEvents P n)
        (fun n => mellinSieveSquareWeight N S b n) (mellinSieveMain N S b)
        (fun p => 1/(p : ℝ)) D| ≤ δ*S.card*B := by
    have hDP := mem_powerset.mp (mem_filter.mp hD).1
    exact mellin_sieve_remainder_bound hDP (fun p hp => (hP p (hDP hp)).1)
      K N S b hδ (hkernel D hD)
  have hs := hsieve K Z P Q (mellinSieveSquareWeight N S b)
    (mellinSieveMain N S b) (δ*S.card*B) hZ
    (mellinSieveMain_nonneg hN.le S b) hR hP hQ hQprime
    (fun n _ => mellinSieveSquareWeight_nonneg hN.le S b n) hrem
  have hmain := mellinSieveMain_bound hN.le S hsep b
  have hupper : (∑ q ∈ Q, mellinSieveSquareWeight N S b q) ≤
      (32*C*N*(∏ p ∈ P, (1-1/(p : ℝ))) + (Z+1:ℕ)*δ*S.card)*B := by
    apply hs.trans
    calc
      _ ≤ C*(32*N*B)*(∏ p ∈ P, (1-1/(p : ℝ))) + (Z+1:ℕ)*(δ*S.card*B) := by
        apply add_le_add _ le_rfl
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmain hC.le) hprod
      _ = _ := by ring
  have hlower : (1/8:ℝ)*(∑ q ∈ Q, ‖∑ t ∈ S, b t *
      Complex.exp (((-Real.log (q : ℝ)*t : ℝ) : ℂ)*Complex.I)‖^2) ≤
        ∑ q ∈ Q, mellinSieveSquareWeight N S b q := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    exact mul_le_mul_of_nonneg_right
      (mellinSieveWeight_interval hN (hQN q hq).1 (hQN q hq).2) (sq_nonneg _)
  have hh := hlower.trans hupper
  change _ ≤ _*B
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/MellinPrimeSamplingArithmetic.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical

theorem mellin_prime_sampling_arithmetic (B : ℝ) (hB : 1 ≤ B) :
    ∃ C A δ V : ℝ, 0 < C ∧ 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (q Z : ℕ) (P Q : Finset ℕ) (N : ℝ) (S : Finset ℝ),
      16 ≤ q → 2 ≤ Z → Z ≤ q → V ≤ (q:ℝ)^9 →
      (q:ℝ)^10 ≤ N → N ≤ (q:ℝ)^11 →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z) →
      (∀ p ∈ Q, p.Prime ∧ Z < p ∧ N ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*N) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) →
      (∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ (q:ℝ)^B) →
      ∀ a : ℕ → ℂ,
      (∑ t ∈ S, ‖mrtExponentialPolynomial Q a (fun n => -Real.log (n:ℝ)) t‖^2) ≤
        8*(32*C*N*(∏ p ∈ P, (1-1/(p:ℝ))) + (Z+1:ℕ)*
          (6*(q:ℝ)^9 + (Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ))*S.card)*
            ∑ p ∈ Q, ‖a p‖^2 := by
  obtain ⟨C,hC,hsample⟩ := mellin_prime_sampling
  obtain ⟨A,δ,V,hA,hδ,hδ1,hkernel⟩ := mellinSieve_integer_scale_uniform B hB
  refine ⟨C,A,δ,V,hC,hA,hδ,hδ1,?_⟩
  intro q Z P Q N S hq hZ hZq hV hNl hNu hP hQ hsep hdiam a
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hN : 0 < N := (pow_pos hq0 10).trans_le hNl
  have hQK : Q ⊆ Icc 1 (q^12) := by
    intro p hp
    apply mem_Icc.mpr
    refine ⟨(hQ p hp).1.one_le, ?_⟩
    have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
    have hcut : 2*N ≤ (q:ℝ)^12 := by
      apply (mul_le_mul_of_nonneg_left hNu (by norm_num : (0:ℝ) ≤ 2)).trans
      calc
        2*(q:ℝ)^11 ≤ (q:ℝ)*(q:ℝ)^11 := mul_le_mul_of_nonneg_right hq2 (pow_nonneg hq0.le 11)
        _ = _ := by ring
    exact_mod_cast (hQ p hp).2.2.2.trans hcut
  apply hsample (q^12) Z P Q N S _ hZ hN (by positivity) hP hQK
    (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩)
    (fun p hp => (hQ p hp).2.2) hsep _ a
  intro D hD x hx y hy
  have hDP : D ⊆ P := mem_powerset.mp (mem_filter.mp hD).1
  have hd : 0 < ∏ p ∈ D, p := prod_pos (fun p hp => (hP p (hDP hp)).1.pos)
  have hdq : (∏ p ∈ D, p) ≤ q := (mem_filter.mp hD).2.trans hZq
  exact hkernel q (∏ p ∈ D, p) hq hd hdq hV N (x-y) hNl hNu (hdiam x hx y hy)

end JointDickman

end OAI

end
