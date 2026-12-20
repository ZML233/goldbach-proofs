import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.QuarticFieldBase
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Local Invariants and Generators of the Quartic Field K

Defines the explicit generators b0..b4, units u0..u2, real embeddings embR1 and embR2,
prime valuations vPi, vPi2, vPi43, the pi2-power basis basisPi2O, and the elementary
2-adic character chi1 : K → ZMod 2.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial NumberField

/-! ## Section 3: Generators `b0..b4`, Real Embeddings, Valuations `vPi`, and `chi1` -/

/-- Explicit generators of `K(S, 2)` in `K`. -/
noncomputable def b0 : K := -1
noncomputable def b1 : K := theta
noncomputable def b2 : K := -theta ^ 3 + 3 * theta - 3
noncomputable def b3 : K := theta - 1
noncomputable def b4 : K := 2 * theta + 3

/-- Corresponding elements in `𝓞 K`. -/
noncomputable def b0O : 𝓞 K := -1
noncomputable def b1O : 𝓞 K := thetaO
noncomputable def b2O : 𝓞 K := -thetaO ^ 3 + 3 * thetaO - 3
noncomputable def b3O : 𝓞 K := pi2O
noncomputable def b4O : 𝓞 K := pi43O

/-- `α = 2 θ^3` as an element of `𝓞 K`. -/
noncomputable def alphaO : 𝓞 K := 2 * thetaO ^ 3

lemma coe_b0O : (b0O : K) = b0 := by simp [b0O, b0]
lemma coe_b1O : (b1O : K) = b1 := rfl
lemma coe_b2O : (b2O : K) = b2 := by
  simp [b2O, b2, coe_thetaO, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
lemma coe_b3O : (b3O : K) = b3 := rfl
lemma coe_b4O : (b4O : K) = b4 := rfl
lemma coe_alphaO : (alphaO : K) = alpha := by
  simp [alphaO, alpha, coe_thetaO, map_mul, map_pow, map_ofNat]

lemma b3_eq_pi2 : b3 = pi2 := rfl
lemma b4_eq_pi43 : b4 = pi43 := rfl

/-- Explicit units `u0, u1, u2` in `(𝓞 K)ˣ`. -/
noncomputable def u0 : (𝓞 K)ˣ := -1

noncomputable def u1 : (𝓞 K)ˣ where
  val := thetaO
  inv := thetaO ^ 3 + 2 * thetaO ^ 2
  val_inv := by
    have h : thetaO ^ 4 + 2 * thetaO ^ 3 - 1 = 0 := by linear_combination thetaO_pow_four
    linear_combination h
  inv_val := by
    have h : thetaO ^ 4 + 2 * thetaO ^ 3 - 1 = 0 := by linear_combination thetaO_pow_four
    linear_combination h

noncomputable def u2 : (𝓞 K)ˣ where
  val := b2O
  inv := -3 * thetaO ^ 3 - thetaO + 1
  val_inv := by
    simp only [b2O]
    have h : thetaO ^ 4 + 2 * thetaO ^ 3 - 1 = 0 := by linear_combination thetaO_pow_four
    linear_combination (3 * thetaO ^ 2 - 6 * thetaO + 4) * h
  inv_val := by
    simp only [b2O]
    have h : thetaO ^ 4 + 2 * thetaO ^ 3 - 1 = 0 := by linear_combination thetaO_pow_four
    linear_combination (3 * thetaO ^ 2 - 6 * thetaO + 4) * h

lemma coe_u0 : ((u0 : 𝓞 K) : K) = b0 := by simp [u0, b0]
lemma coe_u1 : ((u1 : 𝓞 K) : K) = b1 := rfl
lemma coe_u2 : ((u2 : 𝓞 K) : K) = b2 := coe_b2O

lemma neg_alpha_eq_b2_mul_sq :
    -alpha = b2 * (2 * theta ^ 3 - theta ^ 2 - 1) ^ 2 := by
  simp only [alpha, b2]
  have h : theta ^ 4 + 2 * theta ^ 3 - 1 = 0 := by linear_combination theta_pow_four
  linear_combination (4 * theta ^ 5 - 12 * theta ^ 4 + 13 * theta ^ 3 - 6 * theta ^ 2 + 3 * theta - 3) * h

lemma two_sub_alpha_eq_neg_b3_mul_sq :
    2 - alpha = (-b3) * (theta ^ 3 + 2 * theta ^ 2 + theta) ^ 2 := by
  simp only [alpha, b3]
  have h : theta ^ 4 + 2 * theta ^ 3 - 1 = 0 := by linear_combination theta_pow_four
  linear_combination (theta ^ 3 + theta ^ 2 - 2) * h

/-- Auxiliary cofactor `v2O = -(3 π₂^3 + 6 π₂^2 + 5 π₂ + 1)` with `2 * v2O = π₂^4`. -/
noncomputable def v2O : 𝓞 K := -3 * pi2O ^ 3 - 6 * pi2O ^ 2 - 5 * pi2O - 1

lemma two_mul_v2O : (2 : 𝓞 K) * v2O = pi2O ^ 4 := by
  exact pi2O_pow_four_eq.symm

/-- Auxiliary cofactor `w43O = 4 θ^2 - 4 θ + 3` with `π₄₃^2 * w43O = 43`. -/
noncomputable def w43O : 𝓞 K := 4 * thetaO ^ 2 - 4 * thetaO + 3

lemma pi43O_sq_mul_w43O : pi43O ^ 2 * w43O = 43 := by
  rw [pi43O_eq, w43O]
  have h : thetaO ^ 4 + 2 * thetaO ^ 3 - 1 = 0 := by linear_combination thetaO_pow_four
  linear_combination 16 * h

lemma alphaO_sub_four : alphaO - 4 = -pi43O * alphaO := by
  rw [alphaO, pi43O_eq]
  have h : thetaO ^ 4 + 2 * thetaO ^ 3 - 1 = 0 := by linear_combination thetaO_pow_four
  linear_combination 4 * h

lemma alpha_sub_four : alpha - 4 = -pi43 * alpha := by
  have h := congrArg (algebraMap (𝓞 K) K) alphaO_sub_four
  simpa only [map_sub, map_mul, map_neg, map_ofNat, coe_alphaO, coe_pi43O] using h

/-! ### Real Embeddings `embR1` and `embR2` -/

private def hQuarticReal (x : ℝ) : ℝ := x ^ 4 + 2 * x ^ 3 - 1

private lemma continuousOn_hQuarticReal (a b : ℝ) :
    ContinuousOn hQuarticReal (Set.Icc a b) := by
  unfold hQuarticReal
  fun_prop

private lemma exists_r1 :
    ∃ r : ℝ, r ∈ Set.Icc (-2107 / 1000 : ℝ) (-2106 / 1000 : ℝ) ∧ hQuarticReal r = 0 := by
  have hab : (-2107 / 1000 : ℝ) ≤ -2106 / 1000 := by norm_num
  have h1 : (0 : ℝ) < hQuarticReal (-2107 / 1000) := by
    unfold hQuarticReal; norm_num
  have h2 : hQuarticReal (-2106 / 1000) < 0 := by
    unfold hQuarticReal; norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (hQuarticReal (-2106 / 1000)) (hQuarticReal (-2107 / 1000)) :=
    ⟨h2.le, h1.le⟩
  exact intermediate_value_Icc' hab (continuousOn_hQuarticReal _ _) h0

private lemma exists_r2 :
    ∃ r : ℝ, r ∈ Set.Icc (71 / 100 : ℝ) (72 / 100 : ℝ) ∧ hQuarticReal r = 0 := by
  have hab : (71 / 100 : ℝ) ≤ 72 / 100 := by norm_num
  have h1 : hQuarticReal (71 / 100) < 0 := by
    unfold hQuarticReal; norm_num
  have h2 : (0 : ℝ) < hQuarticReal (72 / 100) := by
    unfold hQuarticReal; norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (hQuarticReal (71 / 100)) (hQuarticReal (72 / 100)) :=
    ⟨h1.le, h2.le⟩
  exact intermediate_value_Icc hab (continuousOn_hQuarticReal _ _) h0

/-- Negative real root `r₁ ∈ [-2.107, -2.106]` of `hQuartic`. -/
noncomputable def r1 : ℝ := exists_r1.choose

/-- Positive real root `r₂ ∈ [0.71, 0.72]` of `hQuartic`. -/
noncomputable def r2 : ℝ := exists_r2.choose

lemma r1_bounds : (-2107 / 1000 : ℝ) ≤ r1 ∧ r1 ≤ -2106 / 1000 := exists_r1.choose_spec.1
lemma r2_bounds : (71 / 100 : ℝ) ≤ r2 ∧ r2 ≤ 72 / 100 := exists_r2.choose_spec.1

lemma hQuarticReal_r1 : r1 ^ 4 + 2 * r1 ^ 3 - 1 = 0 := exists_r1.choose_spec.2
lemma hQuarticReal_r2 : r2 ^ 4 + 2 * r2 ^ 3 - 1 = 0 := exists_r2.choose_spec.2

private lemma hQuartic_eval2_r1 : Polynomial.eval₂ (algebraMap ℚ ℝ) r1 hQuartic = 0 := by
  simp only [hQuartic, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    eval₂_one, eq_ratCast, Rat.cast_ofNat]
  exact hQuarticReal_r1

private lemma hQuartic_eval2_r2 : Polynomial.eval₂ (algebraMap ℚ ℝ) r2 hQuartic = 0 := by
  simp only [hQuartic, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    eval₂_one, eq_ratCast, Rat.cast_ofNat]
  exact hQuarticReal_r2

/-- First real embedding `K →+* ℝ` sending `θ ↦ r₁ ∈ [-2.107, -2.106]`. -/
noncomputable def embR1 : K →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) r1 hQuartic_eval2_r1

/-- Second real embedding `K →+* ℝ` sending `θ ↦ r₂ ∈ [0.71, 0.72]`. -/
noncomputable def embR2 : K →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) r2 hQuartic_eval2_r2

lemma embR1_theta : embR1 theta = r1 := AdjoinRoot.lift_root hQuartic_eval2_r1
lemma embR2_theta : embR2 theta = r2 := AdjoinRoot.lift_root hQuartic_eval2_r2

lemma embR1_rat (q : ℚ) : embR1 (algebraMap ℚ K q) = (q : ℝ) := by
  change AdjoinRoot.lift (algebraMap ℚ ℝ) r1 hQuartic_eval2_r1 (AdjoinRoot.of hQuartic q) = (q : ℝ)
  simp

lemma embR2_rat (q : ℚ) : embR2 (algebraMap ℚ K q) = (q : ℝ) := by
  change AdjoinRoot.lift (algebraMap ℚ ℝ) r2 hQuartic_eval2_r2 (AdjoinRoot.of hQuartic q) = (q : ℝ)
  simp

lemma embR1_b0_neg : embR1 b0 < 0 := by simp [b0]
lemma embR1_b1_neg : embR1 b1 < 0 := by
  rw [b1, embR1_theta]; linarith [r1_bounds.2]

lemma embR1_b2_pos : 0 < embR1 b2 := by
  simp only [b2, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat, embR1_theta]
  have hlo := r1_bounds.1
  have hhi := r1_bounds.2
  have hsq : (2106 / 1000 : ℝ) ^ 2 ≤ r1 ^ 2 := by nlinarith
  have hcube : r1 ^ 3 ≤ -(2106 / 1000 : ℝ) ^ 3 := by nlinarith
  linarith

lemma embR1_b3_neg : embR1 b3 < 0 := by
  simp only [b3, map_sub, map_one, embR1_theta]
  linarith [r1_bounds.2]

lemma embR1_b4_neg : embR1 b4 < 0 := by
  simp only [b4, map_add, map_mul, map_ofNat, embR1_theta]
  linarith [r1_bounds.2]

lemma embR2_b0_neg : embR2 b0 < 0 := by simp [b0]
lemma embR2_b1_pos : 0 < embR2 b1 := by
  rw [b1, embR2_theta]; linarith [r2_bounds.1]

lemma embR2_b2_neg : embR2 b2 < 0 := by
  simp only [b2, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat, embR2_theta]
  have hlo := r2_bounds.1
  have hhi := r2_bounds.2
  have hcube : (0 : ℝ) < r2 ^ 3 := by positivity
  linarith

/-- Sign character at `embR1` valued in `ZMod 2` (`1` iff negative). -/
noncomputable def sgnR1 (x : K) : ZMod 2 := if embR1 x < 0 then 1 else 0

/-- Sign character at `embR2` valued in `ZMod 2` (`1` iff negative). -/
noncomputable def sgnR2 (x : K) : ZMod 2 := if embR2 x < 0 then 1 else 0

lemma sgnR1_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    sgnR1 (x * y) = sgnR1 x + sgnR1 y := by
  have hx' : embR1 x ≠ 0 := (map_ne_zero embR1).mpr hx
  have hy' : embR1 y ≠ 0 := (map_ne_zero embR1).mpr hy
  simp only [sgnR1, map_mul]
  rcases lt_or_gt_of_ne hx' with hxlt | hxgt <;> rcases lt_or_gt_of_ne hy' with hylt | hygt
  · have hpos : ¬ embR1 x * embR1 y < 0 := not_lt.mpr (mul_pos_of_neg_of_neg hxlt hylt).le
    simp [hxlt, hylt, hpos]; decide
  · have hneg : embR1 x * embR1 y < 0 := mul_neg_of_neg_of_pos hxlt hygt
    have hypos : ¬ embR1 y < 0 := not_lt.mpr hygt.le
    simp [hxlt, hypos, hneg]
  · have hneg : embR1 x * embR1 y < 0 := mul_neg_of_pos_of_neg hxgt hylt
    have hxpos : ¬ embR1 x < 0 := not_lt.mpr hxgt.le
    simp [hxpos, hylt, hneg]
  · have hpos : ¬ embR1 x * embR1 y < 0 := not_lt.mpr (mul_pos hxgt hygt).le
    have hxpos : ¬ embR1 x < 0 := not_lt.mpr hxgt.le
    have hypos : ¬ embR1 y < 0 := not_lt.mpr hygt.le
    simp [hxpos, hypos, hpos]

lemma sgnR2_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    sgnR2 (x * y) = sgnR2 x + sgnR2 y := by
  have hx' : embR2 x ≠ 0 := (map_ne_zero embR2).mpr hx
  have hy' : embR2 y ≠ 0 := (map_ne_zero embR2).mpr hy
  simp only [sgnR2, map_mul]
  rcases lt_or_gt_of_ne hx' with hxlt | hxgt <;> rcases lt_or_gt_of_ne hy' with hylt | hygt
  · have hpos : ¬ embR2 x * embR2 y < 0 := not_lt.mpr (mul_pos_of_neg_of_neg hxlt hylt).le
    simp [hxlt, hylt, hpos]; decide
  · have hneg : embR2 x * embR2 y < 0 := mul_neg_of_neg_of_pos hxlt hygt
    have hypos : ¬ embR2 y < 0 := not_lt.mpr hygt.le
    simp [hxlt, hypos, hneg]
  · have hneg : embR2 x * embR2 y < 0 := mul_neg_of_pos_of_neg hxgt hylt
    have hxpos : ¬ embR2 x < 0 := not_lt.mpr hxgt.le
    simp [hxpos, hylt, hneg]
  · have hpos : ¬ embR2 x * embR2 y < 0 := not_lt.mpr (mul_pos hxgt hygt).le
    have hxpos : ¬ embR2 x < 0 := not_lt.mpr hxgt.le
    have hypos : ¬ embR2 y < 0 := not_lt.mpr hygt.le
    simp [hxpos, hypos, hpos]

lemma sgnR1_sq {x : K} (hx : x ≠ 0) : sgnR1 (x ^ 2) = 0 := by
  rw [sq, sgnR1_mul hx hx]
  generalize sgnR1 x = z
  fin_cases z <;> decide

lemma sgnR2_sq {x : K} (hx : x ≠ 0) : sgnR2 (x ^ 2) = 0 := by
  rw [sq, sgnR2_mul hx hx]
  generalize sgnR2 x = z
  fin_cases z <;> decide

lemma sgnR1_eq_zero_iff {x : K} (hx : x ≠ 0) : sgnR1 x = 0 ↔ 0 < embR1 x := by
  have hx' : embR1 x ≠ 0 := (map_ne_zero embR1).mpr hx
  simp only [sgnR1]
  rcases lt_or_gt_of_ne hx' with hlt | hgt
  · simp [hlt, hlt.le]
  · have hnot : ¬ embR1 x < 0 := not_lt.mpr hgt.le
    simp [hnot, hgt]

/-! ### Prime Valuations `vPi` on `𝓞 K` and `K` -/

lemma finiteMultiplicity_of_prime {p a : 𝓞 K} (hp : Prime p) (ha : a ≠ 0) :
    FiniteMultiplicity p a := by
  rw [FiniteMultiplicity.def]
  set N := Ideal.absNorm (Ideal.span ({a} : Set (𝓞 K)))
  refine ⟨N, fun hdvd => ?_⟩
  have hle : Ideal.span ({a} : Set (𝓞 K)) ≤ Ideal.span ({p ^ (N + 1)} : Set (𝓞 K)) :=
    (Ideal.span_singleton_le_span_singleton).mpr hdvd
  have hnorm_dvd : Ideal.absNorm (Ideal.span ({p ^ (N + 1)} : Set (𝓞 K))) ∣ N :=
    Ideal.absNorm_dvd_absNorm_of_le hle
  have hNpos : 0 < N := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have hbot : Ideal.span ({a} : Set (𝓞 K)) = ⊥ := Ideal.absNorm_eq_zero_iff.mp h0
    exact ha (Ideal.span_singleton_eq_bot.mp hbot)
  have hnorm_le : Ideal.absNorm (Ideal.span ({p ^ (N + 1)} : Set (𝓞 K))) ≤ N :=
    Nat.le_of_dvd hNpos hnorm_dvd
  have hpow_norm : Ideal.absNorm (Ideal.span ({p ^ (N + 1)} : Set (𝓞 K))) =
      Ideal.absNorm (Ideal.span ({p} : Set (𝓞 K))) ^ (N + 1) := by
    rw [← Ideal.span_singleton_pow, map_pow]
  have hp2 : 2 ≤ Ideal.absNorm (Ideal.span ({p} : Set (𝓞 K))) := by
    have hne0 : Ideal.absNorm (Ideal.span ({p} : Set (𝓞 K))) ≠ 0 := by
      intro h0
      exact hp.ne_zero (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h0))
    have hne1 : Ideal.absNorm (Ideal.span ({p} : Set (𝓞 K))) ≠ 1 := by
      intro h1
      have htop : Ideal.span ({p} : Set (𝓞 K)) = ⊤ := Ideal.absNorm_eq_one_iff.mp h1
      exact hp.not_isUnit (Ideal.span_singleton_eq_top.mp htop)
    omega
  have h2pow : N < 2 ^ (N + 1) := lt_trans (Nat.lt_two_pow_self (n := N)) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self N))
  have hle2 : 2 ^ (N + 1) ≤ Ideal.absNorm (Ideal.span ({p} : Set (𝓞 K))) ^ (N + 1) :=
    Nat.pow_le_pow_left hp2 (N + 1)
  omega

/-- Prime multiplicity on `𝓞 K`. -/
noncomputable def vPiO (p a : 𝓞 K) : ℕ := multiplicity p a

lemma vPiO_mul {p a b : 𝓞 K} (hp : Prime p) (ha : a ≠ 0) (hb : b ≠ 0) :
    vPiO p (a * b) = vPiO p a + vPiO p b := by
  have hfa := finiteMultiplicity_of_prime hp ha
  have hfb := finiteMultiplicity_of_prime hp hb
  have hfab := finiteMultiplicity_of_prime hp (mul_ne_zero ha hb)
  have he := emultiplicity_mul hp (a := a) (b := b)
  rw [hfab.emultiplicity_eq_multiplicity, hfa.emultiplicity_eq_multiplicity,
    hfb.emultiplicity_eq_multiplicity, ← Nat.cast_add] at he
  exact Nat.cast_injective (R := ℕ∞) he

lemma vPiO_one {p : 𝓞 K} (hp : Prime p) : vPiO p 1 = 0 := by
  have h1 := vPiO_mul hp one_ne_zero one_ne_zero
  simp only [mul_one] at h1
  omega

lemma vPiO_eq_zero_iff {p a : 𝓞 K} (hp : Prime p) (ha : a ≠ 0) :
    vPiO p a = 0 ↔ ¬ p ∣ a := by
  have hf := finiteMultiplicity_of_prime hp ha
  constructor
  · intro h0 hdvd
    have hpos := multiplicity_pos_of_dvd hdvd hf
    change 0 < vPiO p a at hpos
    omega
  · intro hndvd
    by_contra hne
    have hpos : 1 ≤ vPiO p a := Nat.pos_of_ne_zero hne
    have hdvd : p ^ 1 ∣ a := (pow_dvd_pow p hpos).trans (pow_multiplicity_dvd p a)
    exact hndvd (by simpa using hdvd)

lemma vPiO_self {p : 𝓞 K} (hp : Prime p) : vPiO p p = 1 := by
  have hf := finiteMultiplicity_of_prime hp hp.ne_zero
  have h1 : 1 ≤ vPiO p p := multiplicity_pos_of_dvd (dvd_refl p) hf
  have h2 : ¬ p ^ 2 ∣ p := by
    rintro ⟨c, hc⟩
    have hpc : p * (1 - p * c) = 0 := by linear_combination hc
    have h1pc : 1 - p * c = 0 := (mul_eq_zero.mp hpc).resolve_left hp.ne_zero
    exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c, by linear_combination -h1pc⟩)
  have hlt : vPiO p p < 2 := by
    by_contra hge
    push Not at hge
    exact h2 ((pow_dvd_pow p hge).trans (pow_multiplicity_dvd p p))
  omega

lemma vPiO_pow {p a : 𝓞 K} (hp : Prime p) (ha : a ≠ 0) (n : ℕ) :
    vPiO p (a ^ n) = n * vPiO p a := by
  induction n with
  | zero => simp [vPiO_one hp]
  | succ n ih =>
    rw [pow_succ, vPiO_mul hp (pow_ne_zero n ha) ha, ih]
    ring

lemma exists_eq_pow_mul_not_dvd {p a : 𝓞 K} (hp : Prime p) (ha : a ≠ 0) :
    ∃ u : 𝓞 K, u ≠ 0 ∧ ¬ p ∣ u ∧ a = p ^ vPiO p a * u := by
  obtain ⟨u, hu⟩ := pow_multiplicity_dvd p a
  change a = p ^ vPiO p a * u at hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
    exact ha hu
  have hndvd : ¬ p ∣ u := by
    intro hdvd
    have hv := vPiO_mul hp (pow_ne_zero (vPiO p a) hp.ne_zero) hu0
    rw [← hu, vPiO_pow hp hp.ne_zero, vPiO_self hp, mul_one] at hv
    have hpos : 0 < vPiO p u := multiplicity_pos_of_dvd hdvd (finiteMultiplicity_of_prime hp hu0)
    omega
  exact ⟨u, hu0, hndvd, hu⟩

lemma vPiO_add_ge {p a b : 𝓞 K} (hp : Prime p) (hab : a + b ≠ 0) :
    min (vPiO p a) (vPiO p b) ≤ vPiO p (a + b) := by
  set m := min (vPiO p a) (vPiO p b)
  have hda : p ^ m ∣ a := (pow_dvd_pow p (min_le_left _ _)).trans (pow_multiplicity_dvd p a)
  have hdb : p ^ m ∣ b := (pow_dvd_pow p (min_le_right _ _)).trans (pow_multiplicity_dvd p b)
  have hdab : p ^ m ∣ a + b := dvd_add hda hdb
  obtain ⟨c, hc⟩ := hdab
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hab hc
  have hv := vPiO_mul hp (pow_ne_zero m hp.ne_zero) hc0
  rw [← hc, vPiO_pow hp hp.ne_zero, vPiO_self hp, mul_one] at hv
  omega

lemma vPiO_neg {p a : 𝓞 K} (hp : Prime p) (ha : a ≠ 0) : vPiO p (-a) = vPiO p a := by
  have hneg1 : vPiO p (-1 : 𝓞 K) = 0 := by
    rw [vPiO_eq_zero_iff hp (by norm_num)]
    intro hdvd
    exact hp.not_isUnit (isUnit_of_dvd_one (dvd_neg.mp hdvd))
  rw [show -a = (-1 : 𝓞 K) * a by ring, vPiO_mul hp (by norm_num) ha, hneg1, zero_add]

lemma vPiO_add_eq_left {p a b : 𝓞 K} (hp : Prime p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : vPiO p a < vPiO p b) : a + b ≠ 0 ∧ vPiO p (a + b) = vPiO p a := by
  have hab : a + b ≠ 0 := by
    intro h0
    have hba : b = -a := by linear_combination h0
    rw [hba, vPiO_neg hp ha] at hlt
    omega
  refine ⟨hab, le_antisymm ?_ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hge := vPiO_add_ge hp (a := a + b) (b := -b) (by simpa using ha)
    rw [show a + b + -b = a by ring, vPiO_neg hp hb] at hge
    omega
  · have hge := vPiO_add_ge hp hab
    omega

open scoped Classical in
/-- Prime valuation `v_p : K → ℤ` (returning `0` at `0`). -/
noncomputable def vPi (p : 𝓞 K) (x : K) : ℤ :=
  if _hx : x = 0 then 0
  else
    let ac := IsFractionRing.div_surjective (A := 𝓞 K) x
    (vPiO p ac.choose : ℤ) - (vPiO p ac.choose_spec.choose : ℤ)

lemma vPi_div {p a c : 𝓞 K} (hp : Prime p) (ha : a ≠ 0) (hc : c ≠ 0) :
    vPi p ((a : K) / (c : K)) = (vPiO p a : ℤ) - (vPiO p c : ℤ) := by
  have hne : (a : K) / (c : K) ≠ 0 :=
    div_ne_zero (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha)
      (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hc)
  simp only [vPi, hne, ↓reduceDIte]
  set ac := IsFractionRing.div_surjective (A := 𝓞 K) ((a : K) / (c : K))
  set a' : 𝓞 K := ac.choose
  set c' : 𝓞 K := ac.choose_spec.choose
  have hc' : c' ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ac.choose_spec.choose_spec.1
  have heq : (a' : K) / (c' : K) = (a : K) / (c : K) := ac.choose_spec.choose_spec.2
  have ha' : a' ≠ 0 := by
    intro h0
    simp [h0] at heq
    exact hne heq.symm
  have hcrossK : (a' : K) * (c : K) = (a : K) * (c' : K) := by
    have hcK : (c : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hc
    have hc'K : (c' : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hc'
    exact (div_eq_div_iff hc'K hcK).mp heq
  have hcross : a' * c = a * c' := NumberField.RingOfIntegers.coe_injective (by simpa using hcrossK)
  have hv := congrArg (fun z : 𝓞 K => (vPiO p z : ℤ)) hcross
  rw [vPiO_mul hp ha' hc, vPiO_mul hp ha hc'] at hv
  push_cast at hv
  linarith

lemma vPi_coe {p a : 𝓞 K} (hp : Prime p) (ha : a ≠ 0) :
    vPi p (a : K) = (vPiO p a : ℤ) := by
  have h := vPi_div hp ha (one_ne_zero : (1 : 𝓞 K) ≠ 0)
  simp only [map_one, div_one, vPiO_one hp, Nat.cast_zero, sub_zero] at h
  exact h

lemma vPi_one {p : 𝓞 K} (hp : Prime p) : vPi p 1 = 0 := by
  have h := vPi_coe hp (one_ne_zero : (1 : 𝓞 K) ≠ 0)
  simpa [vPiO_one hp] using h

lemma vPi_mul {p : 𝓞 K} (hp : Prime p) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    vPi p (x * y) = vPi p x + vPi p y := by
  obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  obtain ⟨b, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y
  have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hb0 : b ≠ 0 := by rintro rfl; simp at hy
  have hprod : ((a : K) / (c : K)) * ((b : K) / (d : K)) = ((a * b : 𝓞 K) : K) / ((c * d : 𝓞 K) : K) := by
    simp only [map_mul]; ring
  rw [hprod, vPi_div hp (mul_ne_zero ha0 hb0) (mul_ne_zero hc0 hd0),
    vPi_div hp ha0 hc0, vPi_div hp hb0 hd0, vPiO_mul hp ha0 hb0, vPiO_mul hp hc0 hd0]
  push_cast
  ring

lemma vPi_inv {p : 𝓞 K} (hp : Prime p) {x : K} (hx : x ≠ 0) :
    vPi p x⁻¹ = -vPi p x := by
  have h := vPi_mul hp hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, vPi_one hp] at h
  linarith

lemma vPi_div_field {p : 𝓞 K} (hp : Prime p) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    vPi p (x / y) = vPi p x - vPi p y := by
  rw [div_eq_mul_inv, vPi_mul hp hx (inv_ne_zero hy), vPi_inv hp hy]
  ring

lemma vPi_pow {p : 𝓞 K} (hp : Prime p) {x : K} (hx : x ≠ 0) (n : ℕ) :
    vPi p (x ^ n) = (n : ℤ) * vPi p x := by
  induction n with
  | zero => simp [vPi_one hp]
  | succ n ih =>
    rw [pow_succ, vPi_mul hp (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

lemma vPi_neg {p : 𝓞 K} (hp : Prime p) (x : K) : vPi p (-x) = vPi p x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hneg1 : vPi p (-1 : K) = 0 := by
      have h := vPi_coe hp (show (-1 : 𝓞 K) ≠ 0 by norm_num)
      rw [vPiO_neg hp one_ne_zero, vPiO_one hp] at h
      simpa using h
    rw [show -x = (-1 : K) * x by ring, vPi_mul hp (by norm_num) hx, hneg1, zero_add]

lemma vPi_add_ge {p : 𝓞 K} (hp : Prime p) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (vPi p x) (vPi p y) ≤ vPi p (x + y) := by
  obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  obtain ⟨b, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y
  have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hb0 : b ≠ 0 := by rintro rfl; simp at hy
  have hcK : (c : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hc0
  have hdK : (d : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hd0
  have hsum : ((a : K) / (c : K)) + ((b : K) / (d : K)) =
      (((a * d + b * c : 𝓞 K) : K)) / (((c * d : 𝓞 K) : K)) := by
    simp only [map_add, map_mul]
    field_simp [hcK, hdK]
  have hnum0 : a * d + b * c ≠ 0 := by
    intro h0
    rw [hsum] at hxy
    simp [h0] at hxy
  rw [hsum, vPi_div hp hnum0 (mul_ne_zero hc0 hd0), vPi_div hp ha0 hc0, vPi_div hp hb0 hd0]
  have hge := vPiO_add_ge hp hnum0
  rw [vPiO_mul hp ha0 hd0, vPiO_mul hp hb0 hc0] at hge
  rw [vPiO_mul hp hc0 hd0]
  omega

lemma vPi_add_eq_left {p : 𝓞 K} (hp : Prime p) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : vPi p x < vPi p y) : x + y ≠ 0 ∧ vPi p (x + y) = vPi p x := by
  have hxy : x + y ≠ 0 := by
    intro h0
    have hyx : y = -x := by linear_combination h0
    rw [hyx, vPi_neg hp] at hlt
    omega
  refine ⟨hxy, le_antisymm ?_ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hge := vPi_add_ge hp hxy (neg_ne_zero.mpr hy) (by simpa using hx)
    rw [show x + y + -y = x by ring, vPi_neg hp] at hge
    omega
  · have hge := vPi_add_ge hp hx hy hxy
    omega

/-- Valuation at `π₂ = θ - 1`. -/
noncomputable def vPi2 (x : K) : ℤ := vPi pi2O x

/-- Valuation at `π₄₃ = 2 θ + 3`. -/
noncomputable def vPi43 (x : K) : ℤ := vPi pi43O x

/-- 43-adic ramified valuation parity predicate on `K`. -/
def v_pi43_even (x : K) : Prop := Even (vPi43 x)

lemma not_pi43O_dvd_nat {n : ℕ} (hndvd : ¬ 43 ∣ n) : ¬ pi43O ∣ (n : 𝓞 K) := by
  intro hdvd
  have hnorm : Ideal.absNorm (Ideal.span ({pi43O} : Set (𝓞 K))) ∣
      Ideal.absNorm (Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K))) :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_span_singleton.mpr hdvd)
  rw [absNorm_span_pi43O, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, finrank_K] at hnorm
  have h43 : Nat.Prime 43 := by decide
  exact hndvd (h43.dvd_of_dvd_pow hnorm)

lemma not_pi43O_dvd_int {z : ℤ} (hndvd : ¬ (43 : ℤ) ∣ z) : ¬ pi43O ∣ (z : 𝓞 K) := by
  intro hdvd
  have hnat : pi43O ∣ (z.natAbs : 𝓞 K) := by
    rcases Int.natAbs_eq z with h | h
    · have h1 := congrArg (Int.cast (R := 𝓞 K)) h
      simp only [Int.cast_natCast] at h1
      rwa [← h1]
    · have h1 := congrArg (Int.cast (R := 𝓞 K)) h
      simp only [Int.cast_neg, Int.cast_natCast] at h1
      have h2 : (z.natAbs : 𝓞 K) = -(z : 𝓞 K) := by linear_combination h1
      rw [h2]
      exact dvd_neg.mpr hdvd
  exact not_pi43O_dvd_nat (fun h43 => hndvd (Int.natAbs_dvd_natAbs.mp h43)) hnat

lemma not_pi43O_dvd_w43O : ¬ pi43O ∣ w43O := by
  intro hdvd
  have h18 : w43O - pi43O * (2 * thetaO - 5) = (18 : 𝓞 K) := by
    rw [w43O, pi43O_eq]
    ring
  have hdvd18 : pi43O ∣ (18 : 𝓞 K) := by
    rw [← h18]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  exact not_pi43O_dvd_nat (by decide) hdvd18

lemma not_pi43O_dvd_alphaO : ¬ pi43O ∣ alphaO := by
  intro hdvd
  have htheta_unit : IsUnit thetaO := u1.isUnit
  have hdvd2 : pi43O ∣ (2 : 𝓞 K) := by
    rw [alphaO] at hdvd
    exact (IsUnit.dvd_mul_right (htheta_unit.pow 3)).mp hdvd
  exact not_pi43O_dvd_nat (by decide) hdvd2

lemma vPi43O_43 : vPiO pi43O (43 : 𝓞 K) = 2 := by
  have h := congrArg (vPiO pi43O) pi43O_sq_mul_w43O
  have hw0 : w43O ≠ 0 := fun h0 => not_pi43O_dvd_w43O (h0 ▸ dvd_zero _)
  rw [vPiO_mul prime_pi43O (pow_ne_zero 2 prime_pi43O.ne_zero) hw0,
    vPiO_pow prime_pi43O prime_pi43O.ne_zero, vPiO_self prime_pi43O,
    (vPiO_eq_zero_iff prime_pi43O hw0).mpr not_pi43O_dvd_w43O] at h
  omega

lemma vPi43_43 : vPi43 (43 : K) = 2 := by
  have h := vPi_coe prime_pi43O (show (43 : 𝓞 K) ≠ 0 by norm_num)
  simpa [vPi43, vPi43O_43, map_ofNat] using h

lemma vPi43_int {z : ℤ} (hz : z ≠ 0) :
    vPi43 (z : K) = 2 * (padicValInt 43 z : ℤ) := by
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  set k := padicValInt 43 z
  have hk_dvd : (43 : ℤ) ^ k ∣ z := padicValInt_dvd z
  obtain ⟨m, hm⟩ := hk_dvd
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hz hm
  have hm_ndvd : ¬ (43 : ℤ) ∣ m := by
    intro h43
    have hpow : (43 : ℤ) ^ (k + 1) ∣ z := by
      rw [hm, pow_succ]
      exact mul_dvd_mul_left _ h43
    have hge := ((padicValInt_dvd_iff (p := 43) (k + 1) z).mp hpow).resolve_left hz
    omega
  have hzK : (z : K) = (43 : K) ^ k * (m : K) := by
    have h := congrArg (Int.cast (R := K)) hm
    simpa using h
  have hmK0 : (m : K) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hmO0 : (m : 𝓞 K) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hvm : vPi43 (m : K) = 0 := by
    have h := vPi_coe prime_pi43O hmO0
    rw [(vPiO_eq_zero_iff prime_pi43O hmO0).mpr (not_pi43O_dvd_int hm_ndvd)] at h
    simpa [vPi43] using h
  rw [hzK, vPi43, vPi_mul prime_pi43O (pow_ne_zero k (by norm_num)) hmK0,
    vPi_pow prime_pi43O (by norm_num), show vPi pi43O (43 : K) = 2 from vPi43_43,
    show vPi pi43O (m : K) = 0 from hvm]
  ring

lemma vPi43_rat {q : ℚ} (hq : q ≠ 0) :
    vPi43 (algebraMap ℚ K q) = 2 * padicValRat 43 q := by
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hden0 : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  have hq_rat : q = (q.num : ℚ) / ((q.den : ℤ) : ℚ) := by
    simpa using (Rat.num_div_den q).symm
  have hq_eq : algebraMap ℚ K q = (q.num : K) / ((q.den : ℤ) : K) := by
    conv_lhs => rw [hq_rat]
    rw [map_div₀]
    simp
  rw [hq_eq, vPi43, vPi_div_field prime_pi43O (Int.cast_ne_zero.mpr hnum0) (Int.cast_ne_zero.mpr hden0)]
  change vPi43 (q.num : K) - vPi43 ((q.den : ℤ) : K) = 2 * padicValRat 43 q
  rw [vPi43_int hnum0, vPi43_int hden0]
  conv_rhs => rw [hq_rat]
  rw [padicValRat.div (Int.cast_ne_zero.mpr hnum0) (Int.cast_ne_zero.mpr hden0),
    padicValRat.of_int, padicValRat.of_int]
  ring

lemma vPi43_alpha_sub_four : vPi43 (alpha - 4) = 1 := by
  have ha0 : alphaO ≠ 0 := fun h => not_pi43O_dvd_alphaO (h ▸ dvd_zero _)
  have hne : -pi43O * alphaO ≠ 0 := mul_ne_zero (neg_ne_zero.mpr prime_pi43O.ne_zero) ha0
  have h := vPi_coe prime_pi43O hne
  rw [← alphaO_sub_four] at h
  have hval : vPiO pi43O (-pi43O * alphaO) = 1 := by
    rw [vPiO_mul prime_pi43O (neg_ne_zero.mpr prime_pi43O.ne_zero) ha0,
      vPiO_neg prime_pi43O prime_pi43O.ne_zero, vPiO_self prime_pi43O,
      (vPiO_eq_zero_iff prime_pi43O ha0).mpr not_pi43O_dvd_alphaO]
  rw [alphaO_sub_four, hval] at h
  have hcoe : ((alphaO - 4 : 𝓞 K) : K) = alpha - 4 := by
    simp [coe_alphaO, map_sub, map_ofNat]
  rw [← alphaO_sub_four, hcoe] at h
  simpa [vPi43] using h

lemma vPi43_b0 : vPi43 b0 = 0 := by
  rw [b0, vPi43, vPi_neg prime_pi43O, vPi_one prime_pi43O]

lemma vPi43_b1 : vPi43 b1 = 0 := by
  have h := vPi_coe prime_pi43O u1.ne_zero
  have hndvd : ¬ pi43O ∣ (u1 : 𝓞 K) := fun hd => prime_pi43O.not_isUnit (isUnit_of_dvd_unit hd u1.isUnit)
  rw [(vPiO_eq_zero_iff prime_pi43O u1.ne_zero).mpr hndvd] at h
  simpa [vPi43, coe_u1] using h

lemma vPi43_b2 : vPi43 b2 = 0 := by
  have h := vPi_coe prime_pi43O u2.ne_zero
  have hndvd : ¬ pi43O ∣ (u2 : 𝓞 K) := fun hd => prime_pi43O.not_isUnit (isUnit_of_dvd_unit hd u2.isUnit)
  rw [(vPiO_eq_zero_iff prime_pi43O u2.ne_zero).mpr hndvd] at h
  simpa [vPi43, coe_u2] using h

lemma vPi43_b3 : vPi43 b3 = 0 := by
  have hndvd : ¬ pi43O ∣ pi2O := by
    intro hdvd
    have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_span_singleton.mpr hdvd)
    rw [absNorm_span_pi43O, absNorm_span_pi2O] at hnorm
    omega
  have h := vPi_coe prime_pi43O prime_pi2O.ne_zero
  rw [(vPiO_eq_zero_iff prime_pi43O prime_pi2O.ne_zero).mpr hndvd] at h
  simpa [vPi43, b3_eq_pi2, coe_pi2O] using h

lemma vPi43_b4 : vPi43 b4 = 1 := by
  have h := vPi_coe prime_pi43O prime_pi43O.ne_zero
  rw [vPiO_self prime_pi43O] at h
  simpa [vPi43, b4_eq_pi43, coe_pi43O] using h

/-! ### `pi2O`-Power Basis and Elementary 2-adic Character `chi1` -/

/-- Integral power basis `{1, π₂, π₂^2, π₂^3}` of `𝓞 K` over `ℤ`. -/
noncomputable def basisPi2O : Module.Basis (Fin 4) ℤ (𝓞 K) := by
  refine Module.Basis.mk (v := fun i : Fin 4 => pi2O ^ (i : ℕ)) ?_ ?_
  · rw [linearIndependent_iff']
    intro s g hg i hi
    have hK := congrArg (algebraMap (𝓞 K) K) hg
    simp only [map_sum, map_zsmul, map_pow, map_zero, coe_pi2O] at hK
    have hK' : ∑ j ∈ s, (g j : ℚ) • pbPi2.basis (Fin.cast (by rw [pbPi2, PowerBasis.map_dim,
        AdjoinRoot.powerBasis_dim, gPi2_natDegree]) j) = 0 := by
      rw [← hK]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PowerBasis.coe_basis, pbPi2_gen, zsmul_eq_mul, Algebra.smul_def, eq_ratCast, Rat.cast_intCast]
      rfl
    have hli := (pbPi2.basis.reindex (finCongr (by rw [pbPi2, PowerBasis.map_dim,
      AdjoinRoot.powerBasis_dim, gPi2_natDegree]))).linearIndependent
    have hq := (linearIndependent_iff'.mp hli) s (fun j => (g j : ℚ)) (by simpa using hK') i hi
    exact Int.cast_injective (α := ℚ) (by simpa using hq)
  · intro x _
    have hx : x ∈ Submodule.span ℤ (Set.range fun i : Fin 4 => thetaO ^ (i : ℕ)) := by
      have h : x ∈ Submodule.span ℤ (Set.range basisThetaO) := basisThetaO.mem_span x
      have hrange : Set.range basisThetaO = Set.range (fun i : Fin 4 => thetaO ^ (i : ℕ)) := by
        ext y; simp [basisThetaO_apply]
      rwa [hrange] at h
    refine Submodule.span_le.mpr ?_ hx
    rintro _ ⟨i, rfl⟩
    have hth : thetaO = pi2O + 1 := by rw [pi2O_eq]; ring
    rw [hth]
    have hmem0 : (1 : 𝓞 K) ∈ Submodule.span ℤ (Set.range fun j : Fin 4 => pi2O ^ (j : ℕ)) :=
      Submodule.subset_span ⟨0, by simp⟩
    have hmem1 : pi2O ∈ Submodule.span ℤ (Set.range fun j : Fin 4 => pi2O ^ (j : ℕ)) :=
      Submodule.subset_span ⟨1, by simp⟩
    have hmem2 : pi2O ^ 2 ∈ Submodule.span ℤ (Set.range fun j : Fin 4 => pi2O ^ (j : ℕ)) :=
      Submodule.subset_span ⟨2, by simp⟩
    have hmem3 : pi2O ^ 3 ∈ Submodule.span ℤ (Set.range fun j : Fin 4 => pi2O ^ (j : ℕ)) :=
      Submodule.subset_span ⟨3, by simp⟩
    fin_cases i
    · dsimp only; simpa using hmem0
    · dsimp only; simpa using Submodule.add_mem _ hmem1 hmem0
    · dsimp only
      change (pi2O + 1) ^ (2 : ℕ) ∈ Submodule.span ℤ (Set.range fun j : Fin 4 => pi2O ^ (j : ℕ))
      rw [show (pi2O + 1) ^ (2 : ℕ) = pi2O ^ 2 + (2 : ℤ) • pi2O + 1 by simp; ring]
      exact Submodule.add_mem _ (Submodule.add_mem _ hmem2 (Submodule.smul_mem _ _ hmem1)) hmem0
    · dsimp only
      change (pi2O + 1) ^ (3 : ℕ) ∈ Submodule.span ℤ (Set.range fun j : Fin 4 => pi2O ^ (j : ℕ))
      rw [show (pi2O + 1) ^ (3 : ℕ) = pi2O ^ 3 + (3 : ℤ) • pi2O ^ 2 + (3 : ℤ) • pi2O + 1 by simp; ring]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hmem3
        (Submodule.smul_mem _ _ hmem2)) (Submodule.smul_mem _ _ hmem1)) hmem0

lemma basisPi2O_apply (i : Fin 4) : basisPi2O i = pi2O ^ (i : ℕ) := by
  simp [basisPi2O]

lemma basisPi2O_repr_linear (a0 a1 a2 a3 : ℤ) (i : Fin 4) :
    basisPi2O.repr
      ((a0 : 𝓞 K) + (a1 : 𝓞 K) * pi2O + (a2 : 𝓞 K) * pi2O ^ 2 + (a3 : 𝓞 K) * pi2O ^ 3) i =
      ![a0, a1, a2, a3] i := by
  have h0 : (a0 : 𝓞 K) = a0 • basisPi2O 0 := by simp [basisPi2O_apply]
  have h1 : (a1 : 𝓞 K) * pi2O = a1 • basisPi2O 1 := by simp [basisPi2O_apply]
  have h2 : (a2 : 𝓞 K) * pi2O ^ 2 = a2 • basisPi2O 2 := by simp [basisPi2O_apply]
  have h3 : (a3 : 𝓞 K) * pi2O ^ 3 = a3 • basisPi2O 3 := by simp [basisPi2O_apply]
  rw [h0, h1, h2, h3, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    basisPi2O.repr_self, basisPi2O.repr_self, basisPi2O.repr_self, basisPi2O.repr_self]
  fin_cases i <;> simp

/-- `0`-th bit modulo `2` in the `π₂`-power basis of `𝓞 K`. -/
noncomputable def bit0O (a : 𝓞 K) : ZMod 2 := (basisPi2O.repr a 0 : ZMod 2)

/-- `1`-st bit modulo `2` in the `π₂`-power basis of `𝓞 K`. -/
noncomputable def bit1O (a : 𝓞 K) : ZMod 2 := (basisPi2O.repr a 1 : ZMod 2)

lemma bit0O_add (a b : 𝓞 K) : bit0O (a + b) = bit0O a + bit0O b := by
  simp [bit0O, map_add]

lemma bit1O_add (a b : 𝓞 K) : bit1O (a + b) = bit1O a + bit1O b := by
  simp [bit1O, map_add]

lemma bit0O_zsmul (c : ℤ) (a : 𝓞 K) : bit0O (c • a) = (c : ZMod 2) * bit0O a := by
  unfold bit0O
  rw [map_zsmul]
  simp

lemma bit1O_zsmul (c : ℤ) (a : 𝓞 K) : bit1O (c • a) = (c : ZMod 2) * bit1O a := by
  unfold bit1O
  rw [map_zsmul]
  simp

lemma bit0O_two_mul (a : 𝓞 K) : bit0O (2 * a) = 0 := by
  rw [show (2 : 𝓞 K) * a = (2 : ℤ) • a by simp, bit0O_zsmul]
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

lemma bit1O_two_mul (a : 𝓞 K) : bit1O (2 * a) = 0 := by
  rw [show (2 : 𝓞 K) * a = (2 : ℤ) • a by simp, bit1O_zsmul]
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

lemma bit0O_linear (a0 a1 a2 a3 : ℤ) :
    bit0O ((a0 : 𝓞 K) + (a1 : 𝓞 K) * pi2O + (a2 : 𝓞 K) * pi2O ^ 2 + (a3 : 𝓞 K) * pi2O ^ 3) =
      (a0 : ZMod 2) := by
  simp only [bit0O, basisPi2O_repr_linear, Matrix.cons_val_zero]

lemma bit1O_linear (a0 a1 a2 a3 : ℤ) :
    bit1O ((a0 : 𝓞 K) + (a1 : 𝓞 K) * pi2O + (a2 : 𝓞 K) * pi2O ^ 2 + (a3 : 𝓞 K) * pi2O ^ 3) =
      (a1 : ZMod 2) := by
  simp only [bit1O, basisPi2O_repr_linear, Matrix.cons_val_one, Matrix.cons_val_zero]

lemma bit0O_pi2O_pow_ge_two {n : ℕ} (hn : 2 ≤ n) : bit0O (pi2O ^ n) = 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have h := bit0O_linear 0 0 1 0
    simpa using h
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt3
    · have h := bit0O_linear 0 0 0 1
      simpa using h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt3)
      rw [pow_add, pi2O_pow_four_eq, mul_assoc]
      exact bit0O_two_mul _

lemma bit1O_pi2O_pow_ge_two {n : ℕ} (hn : 2 ≤ n) : bit1O (pi2O ^ n) = 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have h := bit1O_linear 0 0 1 0
    simpa using h
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt3
    · have h := bit1O_linear 0 0 0 1
      simpa using h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt3)
      rw [pow_add, pi2O_pow_four_eq, mul_assoc]
      exact bit1O_two_mul _

private lemma sum_basisPi2O (a : 𝓞 K) :
    a = ∑ i : Fin 4, basisPi2O.repr a i • pi2O ^ (i : ℕ) := by
  have h := (basisPi2O.sum_repr a).symm
  simpa only [basisPi2O_apply] using h

private lemma bit0O_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓞 K) :
    bit0O (∑ i ∈ s, f i) = ∑ i ∈ s, bit0O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bit0O]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bit0O_add, ih]

private lemma bit1O_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓞 K) :
    bit1O (∑ i ∈ s, f i) = ∑ i ∈ s, bit1O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bit1O]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bit1O_add, ih]

private lemma bit0O_one : bit0O (1 : 𝓞 K) = 1 := by
  simpa using bit0O_linear 1 0 0 0

private lemma bit0O_pi2O : bit0O pi2O = 0 := by
  simpa using bit0O_linear 0 1 0 0

private lemma bit1O_one : bit1O (1 : 𝓞 K) = 0 := by
  simpa using bit1O_linear 1 0 0 0

private lemma bit1O_pi2O : bit1O pi2O = 1 := by
  simpa using bit1O_linear 0 1 0 0

lemma bit0O_mul (a b : 𝓞 K) : bit0O (a * b) = bit0O a * bit0O b := by
  conv_lhs => rw [sum_basisPi2O a, sum_basisPi2O b]
  rw [Finset.sum_mul_sum]
  simp_rw [bit0O_sum]
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, hval3,
    smul_mul_smul_comm, bit0O_zsmul, ← pow_add, Nat.reduceAdd, Nat.zero_add, Nat.add_zero]
  simp only [pow_zero, pow_one, bit0O_one, bit0O_pi2O,
    bit0O_pi2O_pow_ge_two (n := 2) (by decide), bit0O_pi2O_pow_ge_two (n := 3) (by decide),
    bit0O_pi2O_pow_ge_two (n := 4) (by decide), bit0O_pi2O_pow_ge_two (n := 5) (by decide),
    bit0O_pi2O_pow_ge_two (n := 6) (by decide), mul_zero, mul_one, add_zero]
  simp [bit0O]

lemma bit1O_mul (a b : 𝓞 K) :
    bit1O (a * b) = bit0O a * bit1O b + bit1O a * bit0O b := by
  conv_lhs => rw [sum_basisPi2O a, sum_basisPi2O b]
  rw [Finset.sum_mul_sum]
  simp_rw [bit1O_sum]
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, hval3,
    smul_mul_smul_comm, bit1O_zsmul, ← pow_add, Nat.reduceAdd, Nat.zero_add, Nat.add_zero]
  simp only [pow_zero, pow_one, bit1O_one, bit1O_pi2O,
    bit1O_pi2O_pow_ge_two (n := 2) (by decide), bit1O_pi2O_pow_ge_two (n := 3) (by decide),
    bit1O_pi2O_pow_ge_two (n := 4) (by decide), bit1O_pi2O_pow_ge_two (n := 5) (by decide),
    bit1O_pi2O_pow_ge_two (n := 6) (by decide), mul_zero, mul_one, add_zero, zero_add]
  simp [bit0O, bit1O]

lemma pi2O_dvd_two : pi2O ∣ (2 : 𝓞 K) := by
  refine ⟨-(pi2O ^ 3 + 6 * pi2O ^ 2 + 12 * pi2O + 10), ?_⟩
  have h := pi2O_pow_four_eq
  linear_combination h

lemma pi2O_dvd_iff_bit0O_eq_zero (a : 𝓞 K) : pi2O ∣ a ↔ bit0O a = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [bit0O_mul, show bit0O pi2O = 0 by simpa using bit0O_linear 0 1 0 0, zero_mul]
  · intro h0
    have h2dvd : (2 : ℤ) ∣ basisPi2O.repr a 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    obtain ⟨m, hm⟩ := h2dvd
    rw [sum_basisPi2O a, Fin.sum_univ_four]
    have hd0 : pi2O ∣ basisPi2O.repr a 0 • pi2O ^ (0 : ℕ) := by
      rw [hm, pow_zero, mul_smul]
      have h2m : (2 : ℤ) • (m • (1 : 𝓞 K)) = (2 : 𝓞 K) * (m • (1 : 𝓞 K)) := by simp
      rw [h2m]
      exact dvd_mul_of_dvd_left pi2O_dvd_two _
    have hd1 : pi2O ∣ basisPi2O.repr a 1 • pi2O ^ (1 : ℕ) := by
      rw [pow_one, zsmul_eq_mul]; exact dvd_mul_left _ _
    have hd2 : pi2O ∣ basisPi2O.repr a 2 • pi2O ^ (2 : ℕ) := by
      rw [zsmul_eq_mul, sq, ← mul_assoc]; exact dvd_mul_left _ _
    have hd3 : pi2O ∣ basisPi2O.repr a 3 • pi2O ^ (3 : ℕ) := by
      rw [zsmul_eq_mul, pow_succ, ← mul_assoc]; exact dvd_mul_left _ _
    exact dvd_add (dvd_add (dvd_add hd0 hd1) hd2) hd3

lemma bit0O_eq_one_of_not_dvd {a : 𝓞 K} (h : ¬ pi2O ∣ a) : bit0O a = 1 := by
  have hne : bit0O a ≠ 0 := fun h0 => h ((pi2O_dvd_iff_bit0O_eq_zero a).mpr h0)
  generalize bit0O a = z at hne ⊢
  fin_cases z
  · exact (hne rfl).elim
  · rfl

lemma bit0O_mul_pi2O_sq (a : 𝓞 K) : bit0O (pi2O ^ 2 * a) = 0 := by
  rw [bit0O_mul, bit0O_pi2O_pow_ge_two (le_refl 2), zero_mul]

lemma bit1O_mul_pi2O_sq (a : 𝓞 K) : bit1O (pi2O ^ 2 * a) = 0 := by
  rw [bit1O_mul, bit0O_pi2O_pow_ge_two (le_refl 2), bit1O_pi2O_pow_ge_two (le_refl 2)]
  simp

open scoped Classical in
/-- Elementary 2-adic `π₂^1`-character on `𝓞 K` (returning `0` at `0`). -/
noncomputable def chi1O (a : 𝓞 K) : ZMod 2 :=
  if ha : a = 0 then 0
  else bit1O (exists_eq_pow_mul_not_dvd prime_pi2O ha).choose

lemma chi1O_eq_bit1O_of_eq_pow_mul {a u : 𝓞 K} {v : ℕ}
    (hu : ¬ pi2O ∣ u) (h : a = pi2O ^ v * u) : chi1O a = bit1O u := by
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ dvd_zero _)
  have ha0 : a ≠ 0 := by rw [h]; exact mul_ne_zero (pow_ne_zero v prime_pi2O.ne_zero) hu0
  simp only [chi1O, ha0, ↓reduceDIte]
  set u' := (exists_eq_pow_mul_not_dvd prime_pi2O ha0).choose
  have hu'spec := (exists_eq_pow_mul_not_dvd prime_pi2O ha0).choose_spec
  have hv_eq : vPiO pi2O a = v := by
    rw [h, vPiO_mul prime_pi2O (pow_ne_zero v prime_pi2O.ne_zero) hu0,
      vPiO_pow prime_pi2O prime_pi2O.ne_zero, vPiO_self prime_pi2O, mul_one,
      (vPiO_eq_zero_iff prime_pi2O hu0).mpr hu, add_zero]
  have hmul_eq : pi2O ^ v * u' = pi2O ^ v * u := by
    calc
      pi2O ^ v * u' = pi2O ^ vPiO pi2O a * u' := by rw [hv_eq]
      _ = a := hu'spec.2.2.symm
      _ = pi2O ^ v * u := h
  have hu_eq : u' = u := mul_left_cancel₀ (pow_ne_zero v prime_pi2O.ne_zero) hmul_eq
  rw [hu_eq]

lemma chi1O_eq_bit1O_of_not_dvd {a : 𝓞 K} (h : ¬ pi2O ∣ a) : chi1O a = bit1O a :=
  chi1O_eq_bit1O_of_eq_pow_mul (v := 0) h (by simp)

lemma chi1O_mul {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    chi1O (a * b) = chi1O a + chi1O b := by
  obtain ⟨u, hu0, hu, hau⟩ := exists_eq_pow_mul_not_dvd prime_pi2O ha
  obtain ⟨w, hw0, hw, hbw⟩ := exists_eq_pow_mul_not_dvd prime_pi2O hb
  have huw : ¬ pi2O ∣ u * w := fun hd => (prime_pi2O.dvd_or_dvd hd).elim hu hw
  have hab : a * b = pi2O ^ (vPiO pi2O a + vPiO pi2O b) * (u * w) := by
    calc
      a * b = (pi2O ^ vPiO pi2O a * u) * (pi2O ^ vPiO pi2O b * w) := by rw [← hau, ← hbw]
      _ = pi2O ^ (vPiO pi2O a + vPiO pi2O b) * (u * w) := by rw [pow_add]; ring
  rw [chi1O_eq_bit1O_of_eq_pow_mul huw hab, chi1O_eq_bit1O_of_eq_pow_mul hu hau,
    chi1O_eq_bit1O_of_eq_pow_mul hw hbw, bit1O_mul, bit0O_eq_one_of_not_dvd hu,
    bit0O_eq_one_of_not_dvd hw, one_mul, mul_one, add_comm]

lemma chi1O_one : chi1O 1 = 0 := by
  have hndvd : ¬ pi2O ∣ (1 : 𝓞 K) := fun h => prime_pi2O.not_isUnit (isUnit_of_dvd_one h)
  rw [chi1O_eq_bit1O_of_not_dvd hndvd]
  exact bit1O_one

open scoped Classical in
/-- Elementary 2-adic `π₂^1`-character `chi1 : K → ZMod 2`. -/
noncomputable def chi1 (x : K) : ZMod 2 :=
  if _hx : x = 0 then 0
  else
    let ac := IsFractionRing.div_surjective (A := 𝓞 K) x
    chi1O ac.choose + chi1O ac.choose_spec.choose

lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> decide

private lemma zmod2_add_one_eq_zero : ∀ z : ZMod 2, z + 1 = 0 → z = 1 := by
  decide

private lemma zmod2_add_eq_sub : ∀ x y : ZMod 2, x + y = x - y := by
  decide

lemma chi1_div {a c : 𝓞 K} (ha : a ≠ 0) (hc : c ≠ 0) :
    chi1 ((a : K) / (c : K)) = chi1O a + chi1O c := by
  have hne : (a : K) / (c : K) ≠ 0 :=
    div_ne_zero (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha)
      (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hc)
  simp only [chi1, hne, ↓reduceDIte]
  set ac := IsFractionRing.div_surjective (A := 𝓞 K) ((a : K) / (c : K))
  set a' : 𝓞 K := ac.choose
  set c' : 𝓞 K := ac.choose_spec.choose
  have hc' : c' ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ac.choose_spec.choose_spec.1
  have heq : (a' : K) / (c' : K) = (a : K) / (c : K) := ac.choose_spec.choose_spec.2
  have ha' : a' ≠ 0 := by
    intro h0; simp [h0] at heq; exact hne heq.symm
  have hcrossK : (a' : K) * (c : K) = (a : K) * (c' : K) :=
    (div_eq_div_iff (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hc')
      (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hc)).mp heq
  have hcross : a' * c = a * c' := NumberField.RingOfIntegers.coe_injective (by simpa using hcrossK)
  have hv := congrArg chi1O hcross
  rw [chi1O_mul ha' hc, chi1O_mul ha hc'] at hv
  have hstep : chi1O a' + chi1O c + (chi1O c + chi1O c') = chi1O a + chi1O c' + (chi1O c + chi1O c') :=
    congrArg (· + (chi1O c + chi1O c')) hv
  calc
    chi1O a' + chi1O c'
        = chi1O a' + (chi1O c + chi1O c) + chi1O c' := by rw [zmod2_add_self, add_zero]
    _ = chi1O a' + chi1O c + (chi1O c + chi1O c') := by ring
    _ = chi1O a + chi1O c' + (chi1O c + chi1O c') := hstep
    _ = chi1O a + chi1O c + (chi1O c' + chi1O c') := by ring
    _ = chi1O a + chi1O c := by rw [zmod2_add_self, add_zero]

lemma chi1_coe {a : 𝓞 K} (ha : a ≠ 0) : chi1 (a : K) = chi1O a := by
  have h := chi1_div ha (one_ne_zero : (1 : 𝓞 K) ≠ 0)
  simpa [chi1O_one] using h

theorem chi1_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    chi1 (x * y) = chi1 x + chi1 y := by
  obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  obtain ⟨b, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y
  have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hb0 : b ≠ 0 := by rintro rfl; simp at hy
  have hprod : ((a : K) / (c : K)) * ((b : K) / (d : K)) = ((a * b : 𝓞 K) : K) / ((c * d : 𝓞 K) : K) := by
    simp only [map_mul]; ring
  rw [hprod, chi1_div (mul_ne_zero ha0 hb0) (mul_ne_zero hc0 hd0),
    chi1_div ha0 hc0, chi1_div hb0 hd0, chi1O_mul ha0 hb0, chi1O_mul hc0 hd0]
  ring

theorem chi1_sq {x : K} (hx : x ≠ 0) : chi1 (x ^ 2) = 0 := by
  rw [sq, chi1_mul hx hx]
  exact zmod2_add_self _

lemma chi1_one : chi1 1 = 0 := by
  have h := chi1_coe (one_ne_zero : (1 : 𝓞 K) ≠ 0)
  simpa [chi1O_one] using h

lemma chi1_inv {x : K} (hx : x ≠ 0) : chi1 x⁻¹ = chi1 x := by
  have h := chi1_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, chi1_one] at h
  calc
    chi1 x⁻¹ = chi1 x + (chi1 x + chi1 x⁻¹) := by
      rw [← add_assoc, zmod2_add_self, zero_add]
    _ = chi1 x + 0 := by rw [← h]
    _ = chi1 x := add_zero _

lemma chi1_div_field {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    chi1 (x / y) = chi1 x + chi1 y := by
  rw [div_eq_mul_inv, chi1_mul hx (inv_ne_zero hy), chi1_inv hy]

lemma chi1_pow {x : K} (hx : x ≠ 0) (n : ℕ) : chi1 (x ^ n) = (n : ZMod 2) * chi1 x := by
  induction n with
  | zero => simp [chi1_one]
  | succ n ih =>
    rw [pow_succ, chi1_mul (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem chi1_neg_one : chi1 (-1 : K) = 0 := by
  have hndvd : ¬ pi2O ∣ (-1 : 𝓞 K) := fun h => prime_pi2O.not_isUnit (isUnit_of_dvd_one (dvd_neg.mp h))
  have h := chi1_coe (show (-1 : 𝓞 K) ≠ 0 by norm_num)
  rw [chi1O_eq_bit1O_of_not_dvd hndvd] at h
  have hb : bit1O (-1 : 𝓞 K) = 0 := by simpa using bit1O_linear (-1) 0 0 0
  rw [hb] at h
  simpa using h

lemma chi1_neg (x : K) : chi1 (-x) = chi1 x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [show -x = (-1 : K) * x by ring, chi1_mul (by norm_num) hx, chi1_neg_one, zero_add]

theorem chi1_pi2 : chi1 pi2 = 0 := by
  have h := chi1_coe prime_pi2O.ne_zero
  have h1 : chi1O pi2O = 0 := by
    have hndvd : ¬ pi2O ∣ (1 : 𝓞 K) := fun hd => prime_pi2O.not_isUnit (isUnit_of_dvd_one hd)
    rw [chi1O_eq_bit1O_of_eq_pow_mul (v := 1) hndvd (by simp)]
    exact bit1O_one
  simpa [coe_pi2O, h1] using h

theorem chi1_theta : chi1 theta = 1 := by
  have hth : thetaO = ((1 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * pi2O + ((0 : ℤ) : 𝓞 K) * pi2O ^ 2
      + ((0 : ℤ) : 𝓞 K) * pi2O ^ 3 := by
    rw [pi2O_eq]; push_cast; ring
  have hndvd : ¬ pi2O ∣ thetaO := by
    rw [pi2O_dvd_iff_bit0O_eq_zero, hth, bit0O_linear]
    decide
  have h := chi1_coe u1.ne_zero
  change chi1 theta = chi1O thetaO at h
  rw [h, chi1O_eq_bit1O_of_not_dvd hndvd, hth, bit1O_linear]
  rfl

theorem chi1_b2 : chi1 b2 = 0 := by
  have hb2 : b2O = ((-1 : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * pi2O + ((-3 : ℤ) : 𝓞 K) * pi2O ^ 2
      + ((-1 : ℤ) : 𝓞 K) * pi2O ^ 3 := by
    simp only [b2O, pi2O_eq]
    push_cast
    ring
  have hndvd : ¬ pi2O ∣ b2O := by
    rw [pi2O_dvd_iff_bit0O_eq_zero, hb2, bit0O_linear]
    decide
  have h := chi1_coe u2.ne_zero
  change chi1 b2 = chi1O b2O at h
  rw [h, chi1O_eq_bit1O_of_not_dvd hndvd, hb2, bit1O_linear]
  rfl

private lemma v2O_linear :
    v2O = ((-1 : ℤ) : 𝓞 K) + ((-5 : ℤ) : 𝓞 K) * pi2O + ((-6 : ℤ) : 𝓞 K) * pi2O ^ 2
      + ((-3 : ℤ) : 𝓞 K) * pi2O ^ 3 := by
  simp only [v2O]
  push_cast
  ring

private lemma not_pi2O_dvd_v2O : ¬ pi2O ∣ v2O := by
  rw [pi2O_dvd_iff_bit0O_eq_zero, v2O_linear, bit0O_linear]
  decide

lemma vPi2O_two : vPiO pi2O (2 : 𝓞 K) = 4 := by
  have hv0 : v2O ≠ 0 := fun h => not_pi2O_dvd_v2O (h ▸ dvd_zero _)
  have h := congrArg (vPiO pi2O) two_mul_v2O
  rw [vPiO_mul prime_pi2O (by norm_num) hv0, vPiO_pow prime_pi2O prime_pi2O.ne_zero,
    vPiO_self prime_pi2O, (vPiO_eq_zero_iff prime_pi2O hv0).mpr not_pi2O_dvd_v2O] at h
  omega

lemma vPi2_two : vPi2 (2 : K) = 4 := by
  have h := vPi_coe prime_pi2O (show (2 : 𝓞 K) ≠ 0 by norm_num)
  simpa [vPi2, vPi2O_two, map_ofNat] using h

theorem chi1_two : chi1 (2 : K) = 1 := by
  have hv0 : v2O ≠ 0 := fun h => not_pi2O_dvd_v2O (h ▸ dvd_zero _)
  have h := congrArg chi1O two_mul_v2O
  have hpi4 : chi1O (pi2O ^ 4) = 0 := by
    have h1 := chi1_coe (pow_ne_zero 4 prime_pi2O.ne_zero)
    have hcoe4 : ((pi2O ^ 4 : 𝓞 K) : K) = pi2 ^ 4 := by
      simp [coe_pi2O]
    have hpi20 : pi2 ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr prime_pi2O.ne_zero
    rw [hcoe4, chi1_pow hpi20 4, chi1_pi2, mul_zero] at h1
    exact h1.symm
  have hv_chi : chi1O v2O = 1 := by
    rw [chi1O_eq_bit1O_of_not_dvd not_pi2O_dvd_v2O, v2O_linear, bit1O_linear]
    decide
  rw [chi1O_mul (by norm_num) hv0, hv_chi, hpi4] at h
  have h2 : chi1 (2 : K) = chi1O (2 : 𝓞 K) := by
    have hc := chi1_coe (show (2 : 𝓞 K) ≠ 0 by norm_num)
    simpa [map_ofNat] using hc
  rw [h2]
  exact zmod2_add_one_eq_zero _ h

theorem chi1_alpha : chi1 alpha = 0 := by
  have hth0 : theta ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr u1.ne_zero
  rw [alpha, chi1_mul (by norm_num) (pow_ne_zero 3 hth0), chi1_two, chi1_pow hth0 3, chi1_theta]
  decide

lemma vPi2_int {z : ℤ} (hz : z ≠ 0) :
    vPi2 (z : K) = 4 * (padicValInt 2 z : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k := padicValInt 2 z
  obtain ⟨m, hm⟩ := padicValInt_dvd (p := 2) z
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hz hm
  have hm_ndvd : ¬ (2 : ℤ) ∣ m := by
    intro h2
    have hpow : (2 : ℤ) ^ (k + 1) ∣ z := by rw [hm, pow_succ]; exact mul_dvd_mul_left _ h2
    have hge := ((padicValInt_dvd_iff (p := 2) (k + 1) z).mp hpow).resolve_left hz
    omega
  have hm_ndvdO : ¬ pi2O ∣ (m : 𝓞 K) := by
    rw [pi2O_dvd_iff_bit0O_eq_zero]
    have hml : (m : 𝓞 K) = (m : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * pi2O + ((0 : ℤ) : 𝓞 K) * pi2O ^ 2
        + ((0 : ℤ) : 𝓞 K) * pi2O ^ 3 := by simp
    rw [hml, bit0O_linear]
    exact fun h0 => hm_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mp h0)
  have hzK : (z : K) = (2 : K) ^ k * (m : K) := by
    have h := congrArg (Int.cast (R := K)) hm
    simpa using h
  have hmO0 : (m : 𝓞 K) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hvm : vPi2 (m : K) = 0 := by
    have h := vPi_coe prime_pi2O hmO0
    rw [(vPiO_eq_zero_iff prime_pi2O hmO0).mpr hm_ndvdO] at h
    simpa [vPi2] using h
  rw [hzK, vPi2, vPi_mul prime_pi2O (pow_ne_zero k (by norm_num)) (Int.cast_ne_zero.mpr hm0),
    vPi_pow prime_pi2O (by norm_num), show vPi pi2O (2 : K) = 4 from vPi2_two,
    show vPi pi2O (m : K) = 0 from hvm]
  ring

lemma vPi2_rat {q : ℚ} (hq : q ≠ 0) :
    vPi2 (algebraMap ℚ K q) = 4 * padicValRat 2 q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hden0 : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  have hq_rat : q = (q.num : ℚ) / ((q.den : ℤ) : ℚ) := by
    simpa using (Rat.num_div_den q).symm
  have hq_eq : algebraMap ℚ K q = (q.num : K) / ((q.den : ℤ) : K) := by
    conv_lhs => rw [hq_rat]
    rw [map_div₀]
    simp
  rw [hq_eq, vPi2, vPi_div_field prime_pi2O (Int.cast_ne_zero.mpr hnum0) (Int.cast_ne_zero.mpr hden0)]
  change vPi2 (q.num : K) - vPi2 ((q.den : ℤ) : K) = 4 * padicValRat 2 q
  rw [vPi2_int hnum0, vPi2_int hden0]
  conv_rhs => rw [hq_rat]
  rw [padicValRat.div (Int.cast_ne_zero.mpr hnum0) (Int.cast_ne_zero.mpr hden0),
    padicValRat.of_int, padicValRat.of_int]
  ring

lemma chi1_int {z : ℤ} (hz : z ≠ 0) :
    chi1 (z : K) = (padicValInt 2 z : ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k := padicValInt 2 z
  obtain ⟨m, hm⟩ := padicValInt_dvd (p := 2) z
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hz hm
  have hm_ndvd : ¬ (2 : ℤ) ∣ m := by
    intro h2
    have hpow : (2 : ℤ) ^ (k + 1) ∣ z := by rw [hm, pow_succ]; exact mul_dvd_mul_left _ h2
    have hge := ((padicValInt_dvd_iff (p := 2) (k + 1) z).mp hpow).resolve_left hz
    omega
  have hml : (m : 𝓞 K) = (m : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * pi2O + ((0 : ℤ) : 𝓞 K) * pi2O ^ 2
      + ((0 : ℤ) : 𝓞 K) * pi2O ^ 3 := by simp
  have hm_ndvdO : ¬ pi2O ∣ (m : 𝓞 K) := by
    rw [pi2O_dvd_iff_bit0O_eq_zero, hml, bit0O_linear]
    exact fun h0 => hm_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mp h0)
  have hmO0 : (m : 𝓞 K) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hchim : chi1 (m : K) = 0 := by
    have h := chi1_coe hmO0
    rw [chi1O_eq_bit1O_of_not_dvd hm_ndvdO, hml, bit1O_linear] at h
    simpa using h
  have hzK : (z : K) = (2 : K) ^ k * (m : K) := by
    have h := congrArg (Int.cast (R := K)) hm
    simpa using h
  rw [hzK, chi1_mul (pow_ne_zero k (by norm_num)) (Int.cast_ne_zero.mpr hm0),
    chi1_pow (by norm_num), chi1_two, hchim]
  ring

lemma chi1_rat {q : ℚ} (hq : q ≠ 0) :
    chi1 (algebraMap ℚ K q) = (padicValRat 2 q : ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hden0 : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  have hq_rat : q = (q.num : ℚ) / ((q.den : ℤ) : ℚ) := by
    simpa using (Rat.num_div_den q).symm
  have hq_eq : algebraMap ℚ K q = (q.num : K) / ((q.den : ℤ) : K) := by
    conv_lhs => rw [hq_rat]
    rw [map_div₀]
    simp
  rw [hq_eq, chi1_div_field (Int.cast_ne_zero.mpr hnum0) (Int.cast_ne_zero.mpr hden0),
    chi1_int hnum0, chi1_int hden0]
  conv_rhs => rw [hq_rat]
  rw [padicValRat.div (Int.cast_ne_zero.mpr hnum0) (Int.cast_ne_zero.mpr hden0),
    padicValRat.of_int, padicValRat.of_int]
  simp only [Int.cast_sub, Int.cast_natCast]
  exact zmod2_add_eq_sub _ _

lemma chi1_one_add_of_vPi2_ge_two {z : K} (hz : z ≠ 0) (hv : 2 ≤ vPi2 z) :
    chi1 (1 + z) = 0 := by
  obtain ⟨a, c, hc, hz_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) z
  have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have ha0 : a ≠ 0 := by rintro rfl; simp at hz_eq; exact hz hz_eq.symm
  obtain ⟨u, hu0, hu, hau⟩ := exists_eq_pow_mul_not_dvd prime_pi2O ha0
  obtain ⟨w, hw0, hw, hcw⟩ := exists_eq_pow_mul_not_dvd prime_pi2O hc0
  have hvz : vPi2 z = (vPiO pi2O a : ℤ) - (vPiO pi2O c : ℤ) := by
    rw [← hz_eq]; exact vPi_div prime_pi2O ha0 hc0
  have hge : vPiO pi2O c + 2 ≤ vPiO pi2O a := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
  have hz_simpl : z = ((pi2O ^ (2 + k) * u : 𝓞 K) : K) / (w : K) := by
    rw [← hz_eq, hau, hcw, hk]
    have hpK : (pi2O : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr prime_pi2O.ne_zero
    have hwK : (w : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hw0
    simp only [map_mul, map_pow, pow_add]
    field_simp [hpK, hwK]
  have h1z : 1 + z = ((w + pi2O ^ 2 * (pi2O ^ k * u) : 𝓞 K) : K) / (w : K) := by
    rw [hz_simpl]
    have hwK : (w : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hw0
    simp only [map_add, map_mul, map_pow, pow_add]
    field_simp [hwK]
  set numO : 𝓞 K := w + pi2O ^ 2 * (pi2O ^ k * u)
  have hnum_ndvd : ¬ pi2O ∣ numO := by
    rw [pi2O_dvd_iff_bit0O_eq_zero, bit0O_add, bit0O_mul_pi2O_sq, add_zero]
    exact fun h0 => hw ((pi2O_dvd_iff_bit0O_eq_zero w).mpr h0)
  have hnum0 : numO ≠ 0 := fun h0 => hnum_ndvd (h0 ▸ dvd_zero _)
  rw [h1z, chi1_div hnum0 hw0, chi1O_eq_bit1O_of_not_dvd hnum_ndvd,
    chi1O_eq_bit1O_of_not_dvd hw, bit1O_add, bit1O_mul_pi2O_sq, add_zero]
  exact zmod2_add_self _

lemma chi1_add_eq_left {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hv : vPi2 x + 2 ≤ vPi2 y) :
    chi1 (x + y) = chi1 x := by
  have hyx0 : y / x ≠ 0 := div_ne_zero hy hx
  have hvyx : 2 ≤ vPi2 (y / x) := by
    rw [vPi2, vPi_div_field prime_pi2O hy hx]
    change 2 ≤ vPi2 y - vPi2 x
    omega
  have h1z0 : 1 + y / x ≠ 0 := by
    have hlt : vPi2 (1 : K) < vPi2 (y / x) := by
      rw [vPi2, vPi_one prime_pi2O]; omega
    exact (vPi_add_eq_left prime_pi2O one_ne_zero hyx0 hlt).1
  have hxy : x + y = x * (1 + y / x) := by field_simp [hx]
  rw [hxy, chi1_mul hx h1z0, chi1_one_add_of_vPi2_ge_two hyx0 hvyx, add_zero]

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
