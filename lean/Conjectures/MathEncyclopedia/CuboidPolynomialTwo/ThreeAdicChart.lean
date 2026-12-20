import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.ThreeAdicSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Singularity-Free 3-Adic Charts `U` and `W` and 2-Step Addition Law

This module constructs:
- the generic curve polynomial `fCurvePoly R`, cubic factorization `cubic_sq_sub_f_factor`,
  and explicit Bezout coprimality `quad_coprime_of_res_unit`;
- the smooth branches `y1Series`, `y2Series` of `y^2 = fCurve(z)` on `1 + 3 ℤ_[3]` and
  `1/2 + 3 ℤ_[3]`, and the 3-adic abelian integrals `log0, log1 : ChartU → ℚ_[3]`;
- the auxiliary Chart `W` (`W ≡ z^2 + 1 (mod 3)`, `V ≡ z (mod 3)`);
- the generic ring-level Step-1 and Step-2 cubic formulas (`mkStep1`, `mkStep2`) and their
  `ℤ_[3]` instantiations `step1_U_U`, `step2_W_U`, `addU`, together with `addU_E0U_left`.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open PowerSeries

/-! ### Section 1: Generic Curve Polynomial, Factorization, and Bezout Helpers -/

/-- The quintic `fCurve(z) = -16 z^5 + 48 z^4 - 48 z^3 + 16 z^2 + z` over any commutative ring. -/
noncomputable def fCurvePoly (R : Type*) [CommRing R] : Polynomial R :=
  Polynomial.C (-16 : R) * Polynomial.X ^ 5
    + Polynomial.C (48 : R) * Polynomial.X ^ 4
    + Polynomial.C (-48 : R) * Polynomial.X ^ 3
    + Polynomial.C (16 : R) * Polynomial.X ^ 2
    + Polynomial.X

/-- Direct evaluation of `fCurvePoly R` at `z : R`. -/
def fEvalR {R : Type*} [CommRing R] (z : R) : R :=
  -16 * z ^ 5 + 48 * z ^ 4 - 48 * z ^ 3 + 16 * z ^ 2 + z

lemma eval_fCurvePoly {R : Type*} [CommRing R] (z : R) :
    (fCurvePoly R).eval z = fEvalR z := by
  simp [fCurvePoly, fEvalR]
  ring

lemma fCurvePoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (fCurvePoly R).map φ = fCurvePoly S := by
  simp [fCurvePoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    map_neg, map_ofNat]

/-- Explicit Bezout identity for two monic quadratics whose resultant is invertible. -/
lemma quad_coprime_of_res_unit {R : Type*} [CommRing R]
    (w₁ w₀ u₁ u₀ invRes : R)
    (hres : quadRes u₁ u₀ (w₁ - u₁) (w₀ - u₀) * invRes = 1) :
    let P₁ : Polynomial R := Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀
    let P₃ : Polynomial R := Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀
    let p₁ := w₁ - u₁
    let p₀ := w₀ - u₀
    (Polynomial.C invRes * (Polynomial.C (-p₁) * Polynomial.X + Polynomial.C (p₀ - p₁ * u₁))) * P₁ +
    (Polynomial.C invRes * (Polynomial.C p₁ * Polynomial.X + Polynomial.C (p₁ ^ 2 - p₀ + p₁ * u₁))) * P₃ = 1 := by
  intro P₁ P₃ p₁ p₀
  have h1 :
      (Polynomial.C (-p₁) * Polynomial.X + Polynomial.C (p₀ - p₁ * u₁)) * P₁ +
      (Polynomial.C p₁ * Polynomial.X + Polynomial.C (p₁ ^ 2 - p₀ + p₁ * u₁)) * P₃ =
      Polynomial.C (quadRes u₁ u₀ p₁ p₀) := by
    simp only [P₁, P₃, p₁, p₀, quadRes, map_sub, map_add, map_mul, map_neg, map_pow]
    ring
  calc _ = Polynomial.C invRes *
        ((Polynomial.C (-p₁) * Polynomial.X + Polynomial.C (p₀ - p₁ * u₁)) * P₁ +
         (Polynomial.C p₁ * Polynomial.X + Polynomial.C (p₁ ^ 2 - p₀ + p₁ * u₁)) * P₃) := by ring
    _ = Polynomial.C invRes * Polynomial.C (quadRes u₁ u₀ p₁ p₀) := by rw [h1]
    _ = Polynomial.C (quadRes u₁ u₀ p₁ p₀ * invRes) := by rw [← map_mul, mul_comm]
    _ = 1 := by rw [hres, map_one]

/-- Coefficient extraction for an explicit degree-6 polynomial. -/
lemma coeff_deg6_poly {R : Type*} [CommRing R] (c6 c5 c4 c3 c2 c1 c0 : R) (n : ℕ) :
    (Polynomial.C c6 * Polynomial.X ^ 6 + Polynomial.C c5 * Polynomial.X ^ 5 +
     Polynomial.C c4 * Polynomial.X ^ 4 + Polynomial.C c3 * Polynomial.X ^ 3 +
     Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X +
     Polynomial.C c0).coeff n =
    if n = 6 then c6 else if n = 5 then c5 else if n = 4 then c4 else
    if n = 3 then c3 else if n = 2 then c2 else if n = 1 then c1 else
    if n = 0 then c0 else 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  rcases n with _ | _ | _ | _ | _ | _ | _ | k <;> simp

/-- Coefficient-matching factorization for `(a3 z^3 + A2 z^2 + A1 z + A0)^2 - fCurve(z)`
    divisible by a monic quartic `D = z^4 + s3 z^3 + s2 z^2 + s1 z + s0`. -/
lemma cubic_sq_sub_f_factor {R : Type*} [CommRing R] [IsDomain R]
    (a3 A2 A1 A0 invA3 s3 s2 s1 s0 : R)
    (ha3 : a3 * invA3 = 1)
    (hdvd : (Polynomial.X ^ 4 + Polynomial.C s3 * Polynomial.X ^ 3 +
             Polynomial.C s2 * Polynomial.X ^ 2 + Polynomial.C s1 * Polynomial.X + Polynomial.C s0) ∣
            (Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C A2 * Polynomial.X ^ 2 +
             Polynomial.C A1 * Polynomial.X + Polynomial.C A0) ^ 2 - fCurvePoly R) :
    let w1 := (2 * a3 * A2 + 16) * invA3 ^ 2 - s3
    let w0 := (A2 ^ 2 + 2 * a3 * A1 - 48) * invA3 ^ 2 - s3 * w1 - s2
    (Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C A2 * Polynomial.X ^ 2 +
     Polynomial.C A1 * Polynomial.X + Polynomial.C A0) ^ 2 - fCurvePoly R =
    Polynomial.C (a3 ^ 2) *
      (Polynomial.X ^ 4 + Polynomial.C s3 * Polynomial.X ^ 3 +
       Polynomial.C s2 * Polynomial.X ^ 2 + Polynomial.C s1 * Polynomial.X + Polynomial.C s0) *
      (Polynomial.X ^ 2 + Polynomial.C w1 * Polynomial.X + Polynomial.C w0) := by
  intro w1 w0
  set D : Polynomial R := Polynomial.X ^ 4 + Polynomial.C s3 * Polynomial.X ^ 3 +
    Polynomial.C s2 * Polynomial.X ^ 2 + Polynomial.C s1 * Polynomial.X + Polynomial.C s0
  set A : Polynomial R := Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C A2 * Polynomial.X ^ 2 +
    Polynomial.C A1 * Polynomial.X + Polynomial.C A0
  obtain ⟨K, hK⟩ := hdvd
  have hDdeg : D.natDegree = 4 := by
    have hlt : (Polynomial.C s3 * Polynomial.X ^ 3 + Polynomial.C s2 * Polynomial.X ^ 2 +
        Polynomial.C s1 * Polynomial.X + Polynomial.C s0).degree <
        (Polynomial.X ^ 4 : Polynomial R).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ (Polynomial.degree_C_le.trans_lt (by decide)))
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ((Polynomial.degree_C_mul_X_le _).trans_lt (by decide)))
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.degree_C_mul_X_pow_le 3 s3).trans_lt (by decide)
      · exact (Polynomial.degree_C_mul_X_pow_le 2 s2).trans_lt (by decide)
    have hD_eq : D = Polynomial.X ^ 4 + (Polynomial.C s3 * Polynomial.X ^ 3 +
        Polynomial.C s2 * Polynomial.X ^ 2 + Polynomial.C s1 * Polynomial.X + Polynomial.C s0) := by
      simp only [D]; ring
    rw [hD_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hlt]
    simp
  have hDne : D ≠ 0 := by
    intro h0; have := congrArg (fun p => p.coeff 4) h0; simp [D] at this
  have hA2 : A ^ 2 - fCurvePoly R =
      Polynomial.C (a3 ^ 2) * Polynomial.X ^ 6 +
      Polynomial.C (2 * a3 * A2 + 16) * Polynomial.X ^ 5 +
      Polynomial.C (A2 ^ 2 + 2 * a3 * A1 - 48) * Polynomial.X ^ 4 +
      Polynomial.C (2 * a3 * A0 + 2 * A2 * A1 + 48) * Polynomial.X ^ 3 +
      Polynomial.C (A1 ^ 2 + 2 * A2 * A0 - 16) * Polynomial.X ^ 2 +
      Polynomial.C (2 * A1 * A0 - 1) * Polynomial.X +
      Polynomial.C (A0 ^ 2) := by
    simp only [A, fCurvePoly, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]
    ring
  have hP6 : (A ^ 2 - fCurvePoly R).coeff 6 = a3 ^ 2 := by
    rw [hA2, coeff_deg6_poly]; rfl
  have hP5 : (A ^ 2 - fCurvePoly R).coeff 5 = 2 * a3 * A2 + 16 := by
    rw [hA2, coeff_deg6_poly]; rfl
  have hP4 : (A ^ 2 - fCurvePoly R).coeff 4 = A2 ^ 2 + 2 * a3 * A1 - 48 := by
    rw [hA2, coeff_deg6_poly]; rfl
  have hPdeg : (A ^ 2 - fCurvePoly R).natDegree ≤ 6 := by
    rw [hA2]
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [coeff_deg6_poly]
    have h6 : n ≠ 6 := by omega
    have h5 : n ≠ 5 := by omega
    have h4 : n ≠ 4 := by omega
    have h3 : n ≠ 3 := by omega
    have h2 : n ≠ 2 := by omega
    have h1 : n ≠ 1 := by omega
    have h0 : n ≠ 0 := by omega
    simp [h6, h5, h4, h3, h2, h1, h0]
  have hKne : K ≠ 0 := by
    intro hK0
    rw [hK0, mul_zero] at hK
    have hc := congrArg (fun p => p.coeff 6) hK
    rw [hP6, Polynomial.coeff_zero] at hc
    have h1 : (a3 * invA3) ^ 2 = 0 := by rw [mul_pow, hc, zero_mul]
    rw [ha3, one_pow] at h1
    exact one_ne_zero h1
  have hKdeg : K.natDegree ≤ 2 := by
    have hmul : (D * K).natDegree = D.natDegree + K.natDegree := Polynomial.natDegree_mul hDne hKne
    rw [← hK, hDdeg] at hmul
    omega
  have hKform : K = Polynomial.C (K.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (K.coeff 1) * Polynomial.X + Polynomial.C (K.coeff 0) := by
    ext n
    rcases n with _ | _ | _ | k
    · simp
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hDK_expand : D * K =
      Polynomial.C (K.coeff 2) * Polynomial.X ^ 6 +
      Polynomial.C (K.coeff 1 + s3 * K.coeff 2) * Polynomial.X ^ 5 +
      Polynomial.C (K.coeff 0 + s3 * K.coeff 1 + s2 * K.coeff 2) * Polynomial.X ^ 4 +
      Polynomial.C (s3 * K.coeff 0 + s2 * K.coeff 1 + s1 * K.coeff 2) * Polynomial.X ^ 3 +
      Polynomial.C (s2 * K.coeff 0 + s1 * K.coeff 1 + s0 * K.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (s1 * K.coeff 0 + s0 * K.coeff 1) * Polynomial.X +
      Polynomial.C (s0 * K.coeff 0) := by
    conv_lhs => rw [hKform]
    simp only [D, map_add, map_mul]
    ring
  have hinv : a3 ^ 2 * invA3 ^ 2 = 1 := by rw [← mul_pow, ha3, one_pow]
  have hc2 : K.coeff 2 = a3 ^ 2 := by
    have h := congrArg (fun p => p.coeff 6) (hK.trans hDK_expand)
    rw [hP6, coeff_deg6_poly] at h
    exact h.symm
  have hc1 : K.coeff 1 = a3 ^ 2 * w1 := by
    have h := congrArg (fun p => p.coeff 5) (hK.trans hDK_expand)
    rw [hP5, coeff_deg6_poly] at h
    have h' : 2 * a3 * A2 + 16 = K.coeff 1 + s3 * K.coeff 2 := h
    rw [hc2] at h'
    simp only [w1]
    linear_combination -h' - (2 * a3 * A2 + 16) * hinv
  have hc0 : K.coeff 0 = a3 ^ 2 * w0 := by
    have h := congrArg (fun p => p.coeff 4) (hK.trans hDK_expand)
    rw [hP4, coeff_deg6_poly] at h
    have h' : A2 ^ 2 + 2 * a3 * A1 - 48 = K.coeff 0 + s3 * K.coeff 1 + s2 * K.coeff 2 := h
    rw [hc2, hc1] at h'
    simp only [w0]
    linear_combination -h' - (A2 ^ 2 + 2 * a3 * A1 - 48) * hinv
  rw [hK, hKform, hc2, hc1, hc0]
  simp only [map_mul]
  ring

/-- Polynomial remainder of `-(a3 z^3 + A2 z^2 + A1 z + A0)` modulo `z^2 + w1 z + w0`. -/
lemma neg_cubic_mod_quad {R : Type*} [CommRing R] (a3 A2 A1 A0 w1 w0 : R) :
    -(Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C A2 * Polynomial.X ^ 2 +
      Polynomial.C A1 * Polynomial.X + Polynomial.C A0) -
    (Polynomial.C (-(a3 * (w1 ^ 2 - w0) - A2 * w1 + A1)) * Polynomial.X +
     Polynomial.C (-(a3 * w1 * w0 - A2 * w0 + A0))) =
    (Polynomial.C (-a3) * Polynomial.X + Polynomial.C (a3 * w1 - A2)) *
      (Polynomial.X ^ 2 + Polynomial.C w1 * Polynomial.X + Polynomial.C w0) := by
  simp only [map_neg, map_sub, map_add, map_mul, map_pow]
  ring

/-! ### Section 2: Smooth Branches `y1Series`, `y2Series` and 3-Adic Integrals `log0`, `log1` -/

lemma norm_sub_lt_one_Z3 {u v : Z3} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖u - v‖ < 1 := by
  rw [sub_eq_add_neg]
  exact PadicInt.norm_lt_one_add hu (by rwa [norm_neg])

lemma subst_one_PS {R : Type*} [CommRing R] (G : PowerSeries R) :
    (1 : PowerSeries R).subst G = 1 := by
  rw [show (1 : PowerSeries R) = PowerSeries.C 1 from rfl, PowerSeries.subst_C]
  rfl

/-- Polynomial `g₁(t) = f(1 + t) - 1 = t - 16 t^3 - 32 t^4 - 16 t^5` in `ℤ_[3][[t]]`. -/
noncomputable def g1Series : PowerSeries Z3 :=
  PowerSeries.X
    - PowerSeries.C (16 : Z3) * PowerSeries.X ^ 3
    - PowerSeries.C (32 : Z3) * PowerSeries.X ^ 4
    - PowerSeries.C (16 : Z3) * PowerSeries.X ^ 5

/-- Polynomial `g₂(t) = f(1/2 + t) - 1 = -4 t^2 + 8 t^3 + 8 t^4 - 16 t^5` in `ℤ_[3][[t]]`. -/
noncomputable def g2Series : PowerSeries Z3 :=
  PowerSeries.C (-4 : Z3) * PowerSeries.X ^ 2
    + PowerSeries.C (8 : Z3) * PowerSeries.X ^ 3
    + PowerSeries.C (8 : Z3) * PowerSeries.X ^ 4
    - PowerSeries.C (16 : Z3) * PowerSeries.X ^ 5

@[simp] lemma constantCoeff_g1Series : PowerSeries.constantCoeff g1Series = 0 := by
  simp [g1Series]

@[simp] lemma constantCoeff_g2Series : PowerSeries.constantCoeff g2Series = 0 := by
  simp [g2Series]

lemma eval3_one_add_g1 {t : Z3} (ht : ‖t‖ < 1) :
    eval3 (1 + g1Series) t = fEvalR (1 + t) := by
  simp only [g1Series, eval3_add _ _ ht, eval3_sub _ _ ht, eval3_mul _ _ ht, eval3_pow _ _ ht,
    eval3_one, eval3_C, eval3_X, fEvalR]
  ring

lemma eval3_one_add_g2 {t : Z3} (ht : ‖t‖ < 1) :
    eval3 (1 + g2Series) t = fEvalR (inv2Z3 + t) := by
  simp only [g2Series, eval3_add _ _ ht, eval3_sub _ _ ht, eval3_mul _ _ ht, eval3_pow _ _ ht,
    eval3_one, eval3_C, eval3_X, fEvalR]
  have h2 : (2 : Z3) * inv2Z3 = 1 := two_mul_inv2Z3
  have h16 : (16 : Z3) * inv2Z3 ^ 5 = inv2Z3 := by
    calc (16 : Z3) * inv2Z3 ^ 5 = ((2 : Z3) * inv2Z3) ^ 4 * inv2Z3 := by ring
      _ = inv2Z3 := by rw [h2, one_pow, one_mul]
  have h48 : (48 : Z3) * inv2Z3 ^ 4 = 3 := by
    calc (48 : Z3) * inv2Z3 ^ 4 = 3 * ((2 : Z3) * inv2Z3) ^ 4 := by ring
      _ = 3 := by rw [h2, one_pow, mul_one]
  have h48_3 : (48 : Z3) * inv2Z3 ^ 3 = 6 := by
    calc (48 : Z3) * inv2Z3 ^ 3 = 6 * ((2 : Z3) * inv2Z3) ^ 3 := by ring
      _ = 6 := by rw [h2, one_pow, mul_one]
  have h16_2 : (16 : Z3) * inv2Z3 ^ 2 = 4 := by
    calc (16 : Z3) * inv2Z3 ^ 2 = 4 * ((2 : Z3) * inv2Z3) ^ 2 := by ring
      _ = 4 := by rw [h2, one_pow, mul_one]
  have h16_4 : (16 : Z3) * inv2Z3 ^ 4 = 1 := by
    calc (16 : Z3) * inv2Z3 ^ 4 = ((2 : Z3) * inv2Z3) ^ 4 := by ring
      _ = 1 := by rw [h2, one_pow]
  have h16_3 : (16 : Z3) * inv2Z3 ^ 3 = 2 := by
    calc (16 : Z3) * inv2Z3 ^ 3 = 2 * ((2 : Z3) * inv2Z3) ^ 3 := by ring
      _ = 2 := by rw [h2, one_pow, mul_one]
  linear_combination h16 - h48 + h48_3 - h16_2
    + t * (5 * h16_4 - 12 * h16_3 + 9 * h16_2 - 16 * h2)
    + t ^ 2 * (10 * h16_3 - 18 * h16_2 + 72 * h2)
    + t ^ 3 * (10 * h16_2 - 96 * h2)
    + t ^ 4 * (40 * h2)

/-- Smooth square-root branch `y₁(1 + t) = √(f(1 + t)) ∈ 1 + t ℤ_[3][[t]]`. -/
noncomputable def y1Series : PowerSeries Z3 := sqrtSeries.subst g1Series

/-- Reciprocal branch `1 / y₁(1 + t) ∈ 1 + t ℤ_[3][[t]]`. -/
noncomputable def invY1Series : PowerSeries Z3 := invSqrtSeries.subst g1Series

/-- Smooth square-root branch `y₂(1/2 + t) = √(f(1/2 + t)) ∈ 1 + t ℤ_[3][[t]]`. -/
noncomputable def y2Series : PowerSeries Z3 := sqrtSeries.subst g2Series

/-- Reciprocal branch `1 / y₂(1/2 + t) ∈ 1 + t ℤ_[3][[t]]`. -/
noncomputable def invY2Series : PowerSeries Z3 := invSqrtSeries.subst g2Series

lemma y1Series_sq : y1Series ^ 2 = 1 + g1Series := by
  have hg : PowerSeries.HasSubst g1Series :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_g1Series
  unfold y1Series
  rw [← PowerSeries.subst_pow hg, sqrtSeries_sq, PowerSeries.subst_add hg,
    subst_one_PS, PowerSeries.subst_X hg]

lemma y2Series_sq : y2Series ^ 2 = 1 + g2Series := by
  have hg : PowerSeries.HasSubst g2Series :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_g2Series
  unfold y2Series
  rw [← PowerSeries.subst_pow hg, sqrtSeries_sq, PowerSeries.subst_add hg,
    subst_one_PS, PowerSeries.subst_X hg]

lemma y1Series_mul_invY1Series : y1Series * invY1Series = 1 := by
  have hg : PowerSeries.HasSubst g1Series :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_g1Series
  unfold y1Series invY1Series
  rw [← PowerSeries.subst_mul hg, sqrtSeries_mul_invSqrtSeries, subst_one_PS]

lemma y2Series_mul_invY2Series : y2Series * invY2Series = 1 := by
  have hg : PowerSeries.HasSubst g2Series :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_g2Series
  unfold y2Series invY2Series
  rw [← PowerSeries.subst_mul hg, sqrtSeries_mul_invSqrtSeries, subst_one_PS]

@[simp] lemma constantCoeff_y1Series : PowerSeries.constantCoeff y1Series = 1 := by
  rw [← eval3_at_zero, y1Series, eval3_subst_zero _ _ constantCoeff_g1Series (by simp),
    eval3_at_zero, constantCoeff_g1Series, eval3_at_zero, constantCoeff_sqrtSeries]

@[simp] lemma constantCoeff_y2Series : PowerSeries.constantCoeff y2Series = 1 := by
  rw [← eval3_at_zero, y2Series, eval3_subst_zero _ _ constantCoeff_g2Series (by simp),
    eval3_at_zero, constantCoeff_g2Series, eval3_at_zero, constantCoeff_sqrtSeries]

@[simp] lemma constantCoeff_invY1Series : PowerSeries.constantCoeff invY1Series = 1 := by
  rw [← eval3_at_zero, invY1Series, eval3_subst_zero _ _ constantCoeff_g1Series (by simp),
    eval3_at_zero, constantCoeff_g1Series, eval3_at_zero, constantCoeff_invSqrtSeries]

@[simp] lemma constantCoeff_invY2Series : PowerSeries.constantCoeff invY2Series = 1 := by
  rw [← eval3_at_zero, invY2Series, eval3_subst_zero _ _ constantCoeff_g2Series (by simp),
    eval3_at_zero, constantCoeff_g2Series, eval3_at_zero, constantCoeff_invSqrtSeries]

/-- Branch `y₁(z)` on the disk `z ≡ 1 (mod 3)`. -/
noncomputable def y1Branch (z : Z3) : Z3 := eval3 y1Series (z - 1)

/-- Branch `y₂(z)` on the disk `z ≡ 2 (mod 3)`. -/
noncomputable def y2Branch (z : Z3) : Z3 := eval3 y2Series (z - inv2Z3)

lemma y1Branch_sq {z : Z3} (hz : PadicInt.toZMod z = 1) :
    (y1Branch z) ^ 2 = fEvalR z := by
  have hlt : ‖z - 1‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, hz, map_one, sub_self]
  unfold y1Branch
  rw [← eval3_pow _ 2 hlt, y1Series_sq, eval3_one_add_g1 hlt, add_sub_cancel]

lemma y2Branch_sq {z : Z3} (hz : PadicInt.toZMod z = 2) :
    (y2Branch z) ^ 2 = fEvalR z := by
  have hlt : ‖z - inv2Z3‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, hz, toZMod_inv2Z3, sub_self]
  unfold y2Branch
  rw [← eval3_pow _ 2 hlt, y2Series_sq, eval3_one_add_g2 hlt, add_sub_cancel]

lemma toZMod_y1Branch {z : Z3} (hz : PadicInt.toZMod z = 1) :
    PadicInt.toZMod (y1Branch z) = 1 := by
  have hlt : ‖z - 1‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, hz, map_one, sub_self]
  unfold y1Branch
  rw [toZMod_eval3 _ hlt, constantCoeff_y1Series, map_one]

lemma toZMod_y2Branch {z : Z3} (hz : PadicInt.toZMod z = 2) :
    PadicInt.toZMod (y2Branch z) = 1 := by
  have hlt : ‖z - inv2Z3‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, hz, toZMod_inv2Z3, sub_self]
  unfold y2Branch
  rw [toZMod_eval3 _ hlt, constantCoeff_y2Series, map_one]

lemma y1Branch_eq_sqrtUnit3 {z : Z3} (hz : PadicInt.toZMod z = 1) :
    y1Branch z = sqrtUnit3 (fEvalR z) :=
  eq_sqrtUnit3_of_sq (y1Branch_sq hz) (toZMod_y1Branch hz)

lemma y2Branch_eq_sqrtUnit3 {z : Z3} (hz : PadicInt.toZMod z = 2) :
    y2Branch z = sqrtUnit3 (fEvalR z) :=
  eq_sqrtUnit3_of_sq (y2Branch_sq hz) (toZMod_y2Branch hz)

/-- Integrand `1 / (2 y₁(1 + t))` of `ω₀` on the disk `z ≡ 1 (mod 3)`. -/
noncomputable def w0Branch1 : PowerSeries Z3 := PowerSeries.C inv2Z3 * invY1Series

/-- Integrand `1 / (2 y₂(1/2 + t))` of `ω₀` on the disk `z ≡ 2 (mod 3)`. -/
noncomputable def w0Branch2 : PowerSeries Z3 := PowerSeries.C inv2Z3 * invY2Series

/-- Integrand `(1 + t) / (2 y₁(1 + t))` of `ω₁` on the disk `z ≡ 1 (mod 3)`. -/
noncomputable def w1Branch1 : PowerSeries Z3 :=
  PowerSeries.C inv2Z3 * (1 + PowerSeries.X) * invY1Series

/-- Integrand `(1/2 + t) / (2 y₂(1/2 + t))` of `ω₁` on the disk `z ≡ 2 (mod 3)`. -/
noncomputable def w1Branch2 : PowerSeries Z3 :=
  PowerSeries.C inv2Z3 * (PowerSeries.C inv2Z3 + PowerSeries.X) * invY2Series

/-- Singularity-free chart `U`: pairs `(z₁, z₂) ∈ ℤ_[3] × ℤ_[3]` with `z₁ ≡ 1, z₂ ≡ 2 (mod 3)`. -/
structure ChartU where
  z₁ : Z3
  z₂ : Z3
  hz₁ : PadicInt.toZMod z₁ = 1
  hz₂ : PadicInt.toZMod z₂ = 2

lemma ChartU.ext {p q : ChartU} (h1 : p.z₁ = q.z₁) (h2 : p.z₂ = q.z₂) : p = q := by
  cases p; cases q; simp_all

/-- Base point `E₀ = ((1, 1), (1/2, 1))` of Chart `U`. -/
noncomputable def E0U : ChartU where
  z₁ := 1
  z₂ := inv2Z3
  hz₁ := map_one _
  hz₂ := toZMod_inv2Z3

/-- First 3-adic abelian logarithm `log0(z₁, z₂) = ∫_1^{z₁} ω₀ + ∫_{1/2}^{z₂} ω₀`. -/
noncomputable def log0 (p : ChartU) : Q3 :=
  intEval3 w0Branch1 (p.z₁ - 1) + intEval3 w0Branch2 (p.z₂ - inv2Z3)

/-- Second 3-adic abelian logarithm `log1(z₁, z₂) = ∫_1^{z₁} ω₁ + ∫_{1/2}^{z₂} ω₁`. -/
noncomputable def log1 (p : ChartU) : Q3 :=
  intEval3 w1Branch1 (p.z₁ - 1) + intEval3 w1Branch2 (p.z₂ - inv2Z3)

@[simp] lemma log0_E0U : log0 E0U = 0 := by
  simp [log0, E0U, intEval3_at_zero]

@[simp] lemma log1_E0U : log1 E0U = 0 := by
  simp [log1, E0U, intEval3_at_zero]

/-! ### Section 3: Chart `W` and Generic 2-Step Cubic Addition Formula -/

/-- Auxiliary Chart `W`: monic quadratic `W = z^2 + w₁ z + w₀ ≡ z^2 + 1 (mod 3)` and linear
    `V = v₁ z + v₀ ≡ z (mod 3)` dividing `fCurve - V^2`. -/
structure ChartW where
  w₁ : Z3
  w₀ : Z3
  v₁ : Z3
  v₀ : Z3
  hw₁ : PadicInt.toZMod w₁ = 0
  hw₀ : PadicInt.toZMod w₀ = 1
  hv₁ : PadicInt.toZMod v₁ = 1
  hv₀ : PadicInt.toZMod v₀ = 0
  hdvd : (Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀) ∣
         fCurvePoly Z3 - (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀) ^ 2

/-- Pure ring-level Step 1 coefficients (cubic through `Q₁, L₁` and `Q₂, L₂`). -/
structure Step1Data (R : Type*) [CommRing R] where
  a3 : R
  a2 : R
  A2 : R
  A1 : R
  A0 : R
  w1 : R
  w0 : R

def Step1Data.v1 {R : Type*} [CommRing R] (d : Step1Data R) : R :=
  -(d.a3 * (d.w1 ^ 2 - d.w0) - d.A2 * d.w1 + d.A1)

def Step1Data.v0 {R : Type*} [CommRing R] (d : Step1Data R) : R :=
  -(d.a3 * d.w1 * d.w0 - d.A2 * d.w0 + d.A0)

/-- Compute Step 1 data from `(u₁, v₁, u₂, v₂, y₁u, y₂u, m₁, m₂)` and explicit inverses
    `invDet`, `invA3`. -/
def mkStep1 {R : Type*} [CommRing R]
    (u₁ v₁ u₂ v₂ y₁u y₂u m₁ m₂ invDet invA3 : R) : Step1Data R :=
  let q11 := -(u₁ + v₁)
  let q10 := u₁ * v₁
  let q21 := -(u₂ + v₂)
  let q20 := u₂ * v₂
  let l11 := m₁
  let l10 := y₁u - m₁ * u₁
  let l21 := m₂
  let l20 := y₂u - m₂ * u₂
  let p1 := q11 - q21
  let p0 := q10 - q20
  let d1 := l21 - l11
  let d0 := l20 - l10
  let a3 := (p0 * d1 - p1 * d0) * invDet
  let a2 := (p1 * q20 * d1 + (p0 - p1 * q21) * d0) * invDet
  let A2 := a2 + a3 * q11
  let A1 := l11 + a2 * q11 + a3 * q10
  let A0 := l10 + a2 * q10
  let s3 := q11 + q21
  let s2 := q10 + q20 + q11 * q21
  let w1 := (2 * a3 * A2 + 16) * invA3 ^ 2 - s3
  let w0 := (A2 ^ 2 + 2 * a3 * A1 - 48) * invA3 ^ 2 - s3 * w1 - s2
  ⟨a3, a2, A2, A1, A0, w1, w0⟩

/-- Algebraic properties of `mkStep1` over any integral domain `R`. -/
lemma mkStep1_spec {R : Type*} [CommRing R] [IsDomain R]
    (u₁ v₁ u₂ v₂ y₁u y₂u m₁ m₂ invDet invA3 : R)
    (hdet : quadRes (-(u₂ + v₂)) (u₂ * v₂) (-(u₁ + v₁) - -(u₂ + v₂)) (u₁ * v₁ - u₂ * v₂) * invDet = 1)
    (ha3 : (mkStep1 u₁ v₁ u₂ v₂ y₁u y₂u m₁ m₂ invDet invA3).a3 * invA3 = 1)
    (hdvd1 : ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C v₁)) ∣
             fCurvePoly R - (Polynomial.C m₁ * Polynomial.X + Polynomial.C (y₁u - m₁ * u₁)) ^ 2)
    (hdvd2 : ((Polynomial.X - Polynomial.C u₂) * (Polynomial.X - Polynomial.C v₂)) ∣
             fCurvePoly R - (Polynomial.C m₂ * Polynomial.X + Polynomial.C (y₂u - m₂ * u₂)) ^ 2) :
    let d := mkStep1 u₁ v₁ u₂ v₂ y₁u y₂u m₁ m₂ invDet invA3
    let A : Polynomial R := Polynomial.C d.a3 * Polynomial.X ^ 3 +
      Polynomial.C d.A2 * Polynomial.X ^ 2 + Polynomial.C d.A1 * Polynomial.X + Polynomial.C d.A0
    let Q₁ : Polynomial R := (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C v₁)
    let Q₂ : Polynomial R := (Polynomial.X - Polynomial.C u₂) * (Polynomial.X - Polynomial.C v₂)
    let W : Polynomial R := Polynomial.X ^ 2 + Polynomial.C d.w1 * Polynomial.X + Polynomial.C d.w0
    let V : Polynomial R := Polynomial.C d.v1 * Polynomial.X + Polynomial.C d.v0
    Q₁ ∣ A - (Polynomial.C m₁ * Polynomial.X + Polynomial.C (y₁u - m₁ * u₁)) ∧
    Q₂ ∣ A - (Polynomial.C m₂ * Polynomial.X + Polynomial.C (y₂u - m₂ * u₂)) ∧
    A ^ 2 - fCurvePoly R = Polynomial.C (d.a3 ^ 2) * (Q₁ * Q₂) * W ∧
    W ∣ -A - V ∧
    W ∣ fCurvePoly R - V ^ 2 := by
  intro d A Q₁ Q₂ W V
  set q11 := -(u₁ + v₁)
  set q10 := u₁ * v₁
  set q21 := -(u₂ + v₂)
  set q20 := u₂ * v₂
  set L₁ : Polynomial R := Polynomial.C m₁ * Polynomial.X + Polynomial.C (y₁u - m₁ * u₁)
  set L₂ : Polynomial R := Polynomial.C m₂ * Polynomial.X + Polynomial.C (y₂u - m₂ * u₂)
  have hQ₁ : Q₁ = Polynomial.X ^ 2 + Polynomial.C q11 * Polynomial.X + Polynomial.C q10 := by
    simp only [Q₁, q11, q10, map_neg, map_add, map_mul]; ring
  have hQ₂ : Q₂ = Polynomial.X ^ 2 + Polynomial.C q21 * Polynomial.X + Polynomial.C q20 := by
    simp only [Q₂, q21, q20, map_neg, map_add, map_mul]; ring
  have hAL₁ : A - L₁ = (Polynomial.C d.a3 * Polynomial.X + Polynomial.C d.a2) * Q₁ := by
    rw [hQ₁]
    simp only [A, L₁, d, mkStep1, q11, q10, map_add, map_sub, map_mul, map_neg]
    ring
  have hAL₂ : Q₂ ∣ A - L₂ := by
    set p1 := q11 - q21
    set p0 := q10 - q20
    set d1 := m₂ - m₁
    set d0 := (y₂u - m₂ * u₂) - (y₁u - m₁ * u₁)
    set det := quadRes q21 q20 p1 p0
    have hrem : Polynomial.C det * (L₁ - L₂) +
        (Polynomial.C (p0 * d1 - p1 * d0) * Polynomial.X +
         Polynomial.C (p1 * q20 * d1 + (p0 - p1 * q21) * d0)) * Q₁ =
        Q₂ * (Polynomial.C (p0 * d1 - p1 * d0) * Polynomial.X +
              Polynomial.C ((p0 * d1 - p1 * d0) * p1 + (p1 * q20 * d1 + (p0 - p1 * q21) * d0))) := by
      rw [hQ₁, hQ₂]
      simp only [L₁, L₂, det, quadRes, p1, p0, d1, d0, map_add, map_sub, map_mul, map_pow]
      ring
    refine ⟨Polynomial.C invDet * (Polynomial.C (p0 * d1 - p1 * d0) * Polynomial.X +
      Polynomial.C ((p0 * d1 - p1 * d0) * p1 + (p1 * q20 * d1 + (p0 - p1 * q21) * d0))), ?_⟩
    have hinv : Polynomial.C invDet * Polynomial.C det = 1 := by
      rw [← map_mul, mul_comm, hdet, map_one]
    have hAlhs : A - L₂ = (L₁ - L₂) + (Polynomial.C d.a3 * Polynomial.X + Polynomial.C d.a2) * Q₁ := by
      linear_combination hAL₁
    rw [hAlhs]
    calc (L₁ - L₂) + (Polynomial.C d.a3 * Polynomial.X + Polynomial.C d.a2) * Q₁
        = Polynomial.C invDet * (Polynomial.C det * (L₁ - L₂) +
            (Polynomial.C (p0 * d1 - p1 * d0) * Polynomial.X +
             Polynomial.C (p1 * q20 * d1 + (p0 - p1 * q21) * d0)) * Q₁) := by
          simp only [d, mkStep1, q11, q10, q21, q20, p1, p0, d1, d0, map_mul, map_sub]
          linear_combination -(L₁ - L₂) * hinv
      _ = _ := by rw [hrem]; ring
  have hQ1_dvd : Q₁ ∣ A ^ 2 - fCurvePoly R := by
    obtain ⟨k₁, hk₁⟩ := hdvd1
    refine ⟨(Polynomial.C d.a3 * Polynomial.X + Polynomial.C d.a2) * (A + L₁) - k₁, ?_⟩
    linear_combination (A + L₁) * hAL₁ - hk₁
  have hQ2_dvd : Q₂ ∣ A ^ 2 - fCurvePoly R := by
    obtain ⟨k₂, hk₂⟩ := hdvd2
    obtain ⟨kA, hkA⟩ := hAL₂
    refine ⟨kA * (A + L₂) - k₂, ?_⟩
    linear_combination (A + L₂) * hkA - hk₂
  have hcop := quad_coprime_of_res_unit q11 q10 q21 q20 invDet hdet
  rw [← hQ₁, ← hQ₂] at hcop
  have hQ12_dvd : Q₁ * Q₂ ∣ A ^ 2 - fCurvePoly R := by
    obtain ⟨k₁, hk₁⟩ := hQ1_dvd
    obtain ⟨k₂, hk₂⟩ := hQ2_dvd
    set S₁ := Polynomial.C invDet * (Polynomial.C (-(q11 - q21)) * Polynomial.X +
      Polynomial.C ((q10 - q20) - (q11 - q21) * q21))
    set S₂ := Polynomial.C invDet * (Polynomial.C (q11 - q21) * Polynomial.X +
      Polynomial.C ((q11 - q21) ^ 2 - (q10 - q20) + (q11 - q21) * q21))
    refine ⟨S₁ * k₂ + S₂ * k₁, ?_⟩
    calc A ^ 2 - fCurvePoly R
        = (S₁ * Q₁ + S₂ * Q₂) * (A ^ 2 - fCurvePoly R) := by rw [hcop, one_mul]
      _ = S₁ * Q₁ * (Q₂ * k₂) + S₂ * Q₂ * (Q₁ * k₁) := by rw [← hk₂, ← hk₁]; ring
      _ = Q₁ * Q₂ * (S₁ * k₂ + S₂ * k₁) := by ring
  have hQ12_exp : Q₁ * Q₂ =
      Polynomial.X ^ 4 + Polynomial.C (q11 + q21) * Polynomial.X ^ 3 +
      Polynomial.C (q10 + q20 + q11 * q21) * Polynomial.X ^ 2 +
      Polynomial.C (q11 * q20 + q10 * q21) * Polynomial.X +
      Polynomial.C (q10 * q20) := by
    rw [hQ₁, hQ₂]
    simp only [map_add, map_mul]
    ring
  rw [hQ12_exp] at hQ12_dvd
  have hfac : A ^ 2 - fCurvePoly R = Polynomial.C (d.a3 ^ 2) * (Q₁ * Q₂) * W := by
    have h := cubic_sq_sub_f_factor d.a3 d.A2 d.A1 d.A0 invA3
      (q11 + q21) (q10 + q20 + q11 * q21) (q11 * q20 + q10 * q21) (q10 * q20) ha3 hQ12_dvd
    dsimp only at h
    rw [← hQ12_exp] at h
    exact h
  have hWV : W ∣ -A - V := by
    refine ⟨Polynomial.C (-d.a3) * Polynomial.X + Polynomial.C (d.a3 * d.w1 - d.A2), ?_⟩
    simp only [A, V, W, Step1Data.v1, Step1Data.v0]
    exact (neg_cubic_mod_quad d.a3 d.A2 d.A1 d.A0 d.w1 d.w0).trans (mul_comm _ _)
  have hWf : W ∣ fCurvePoly R - V ^ 2 := by
    obtain ⟨kV, hkV⟩ := hWV
    refine ⟨-Polynomial.C (d.a3 ^ 2) * (Q₁ * Q₂) + kV * (-A + V), ?_⟩
    linear_combination -hfac + (-A + V) * hkV
  exact ⟨⟨Polynomial.C d.a3 * Polynomial.X + Polynomial.C d.a2, by rw [hAL₁]; ring⟩,
    hAL₂, hfac, hWV, hWf⟩

/-- Pure ring-level Step 2 coefficients (cubic through `(W, V)` and `-E₀ = {(1, -1), (1/2, -1)}`). -/
structure Step2Data (R : Type*) [CommRing R] where
  b3 : R
  b2 : R
  B2 : R
  B1 : R
  B0 : R
  u1 : R
  u0 : R

def Step2Data.vu1 {R : Type*} [CommRing R] (d : Step2Data R) : R :=
  -(d.b3 * (d.u1 ^ 2 - d.u0) - d.B2 * d.u1 + d.B1)

def Step2Data.vu0 {R : Type*} [CommRing R] (d : Step2Data R) : R :=
  -(d.b3 * d.u1 * d.u0 - d.B2 * d.u0 + d.B0)

/-- Compute Step 2 data from `(w1, w0, v1, v0)` and explicit inverses `inv2, invW1, invW2, invB3`. -/
def mkStep2 {R : Type*} [CommRing R]
    (w1 w0 v1 v0 inv2 invW1 invW2 invB3 : R) : Step2Data R :=
  let r1 := -(1 + v1 + v0) * invW1
  let r2 := -(1 + inv2 * v1 + v0) * invW2
  let b3 := 2 * (r1 - r2)
  let b2 := r1 - b3
  let B2 := b2 + b3 * w1
  let B1 := v1 + b2 * w1 + b3 * w0
  let B0 := v0 + b2 * w0
  let s3 := w1 - 3 * inv2
  let s2 := w0 - 3 * inv2 * w1 + inv2
  let u1 := (2 * b3 * B2 + 16) * invB3 ^ 2 - s3
  let u0 := (B2 ^ 2 + 2 * b3 * B1 - 48) * invB3 ^ 2 - s3 * u1 - s2
  ⟨b3, b2, B2, B1, B0, u1, u0⟩

/-- Algebraic properties of `mkStep2` over any integral domain `R`. -/
lemma mkStep2_spec {R : Type*} [CommRing R] [IsDomain R]
    (w1 w0 v1 v0 inv2 invW1 invW2 invB3 : R)
    (h2 : (2 : R) * inv2 = 1)
    (hW1 : (1 + w1 + w0) * invW1 = 1)
    (hW2 : (inv2 ^ 2 + inv2 * w1 + w0) * invW2 = 1)
    (hb3 : (mkStep2 w1 w0 v1 v0 inv2 invW1 invW2 invB3).b3 * invB3 = 1)
    (hdvdW : (Polynomial.X ^ 2 + Polynomial.C w1 * Polynomial.X + Polynomial.C w0) ∣
             fCurvePoly R - (Polynomial.C v1 * Polynomial.X + Polynomial.C v0) ^ 2) :
    let d := mkStep2 w1 w0 v1 v0 inv2 invW1 invW2 invB3
    let B : Polynomial R := Polynomial.C d.b3 * Polynomial.X ^ 3 +
      Polynomial.C d.B2 * Polynomial.X ^ 2 + Polynomial.C d.B1 * Polynomial.X + Polynomial.C d.B0
    let W : Polynomial R := Polynomial.X ^ 2 + Polynomial.C w1 * Polynomial.X + Polynomial.C w0
    let E0P : Polynomial R := (Polynomial.X - 1) * (Polynomial.X - Polynomial.C inv2)
    let U : Polynomial R := Polynomial.X ^ 2 + Polynomial.C d.u1 * Polynomial.X + Polynomial.C d.u0
    let VU : Polynomial R := Polynomial.C d.vu1 * Polynomial.X + Polynomial.C d.vu0
    W ∣ B - (Polynomial.C v1 * Polynomial.X + Polynomial.C v0) ∧
    B.eval 1 = -1 ∧
    B.eval inv2 = -1 ∧
    B ^ 2 - fCurvePoly R = Polynomial.C (d.b3 ^ 2) * (W * E0P) * U ∧
    U ∣ -B - VU ∧
    U ∣ fCurvePoly R - VU ^ 2 := by
  intro d B W E0P U VU
  set V : Polynomial R := Polynomial.C v1 * Polynomial.X + Polynomial.C v0
  have hBW : B - V = (Polynomial.C d.b3 * Polynomial.X + Polynomial.C d.b2) * W := by
    simp only [B, V, W, d, mkStep2, map_add, map_sub, map_mul, map_neg]
    ring
  have hB1 : B.eval 1 = -1 := by
    have h1 := congrArg (Polynomial.eval 1) hBW
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, V, W, d, mkStep2] at h1
    linear_combination h1 - (1 + v1 + v0) * hW1
  have hB2 : B.eval inv2 = -1 := by
    have h1 := congrArg (Polynomial.eval inv2) hBW
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, V, W, d, mkStep2] at h1
    have hlin : (2 * (-(1 + v1 + v0) * invW1 - -(1 + inv2 * v1 + v0) * invW2)) * inv2 +
        (-(1 + v1 + v0) * invW1 - 2 * (-(1 + v1 + v0) * invW1 - -(1 + inv2 * v1 + v0) * invW2)) =
        -(1 + inv2 * v1 + v0) * invW2 := by
      linear_combination (-(1 + v1 + v0) * invW1 + (1 + inv2 * v1 + v0) * invW2) * h2
    linear_combination h1 + (inv2 ^ 2 + w1 * inv2 + w0) * hlin - (1 + inv2 * v1 + v0) * hW2
  have hW_dvd : W ∣ B ^ 2 - fCurvePoly R := by
    obtain ⟨kW, hkW⟩ := hdvdW
    refine ⟨(Polynomial.C d.b3 * Polynomial.X + Polynomial.C d.b2) * (B + V) - kW, ?_⟩
    linear_combination (B + V) * hBW - hkW
  have hE1_dvd : (Polynomial.X - 1) ∣ B ^ 2 - fCurvePoly R := by
    rw [show (1 : Polynomial R) = Polynomial.C 1 from (map_one Polynomial.C).symm,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      hB1, eval_fCurvePoly, fEvalR]
    ring
  have hE2_dvd : (Polynomial.X - Polynomial.C inv2) ∣ B ^ 2 - fCurvePoly R := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      hB2, eval_fCurvePoly, fEvalR]
    have h16_5 : (16 : R) * inv2 ^ 5 = inv2 := by
      calc (16 : R) * inv2 ^ 5 = ((2 : R) * inv2) ^ 4 * inv2 := by ring
        _ = inv2 := by rw [h2, one_pow, one_mul]
    have h48_4 : (48 : R) * inv2 ^ 4 = 3 := by
      calc (48 : R) * inv2 ^ 4 = 3 * ((2 : R) * inv2) ^ 4 := by ring
        _ = 3 := by rw [h2, one_pow, mul_one]
    have h48_3 : (48 : R) * inv2 ^ 3 = 6 := by
      calc (48 : R) * inv2 ^ 3 = 6 * ((2 : R) * inv2) ^ 3 := by ring
        _ = 6 := by rw [h2, one_pow, mul_one]
    have h16_2 : (16 : R) * inv2 ^ 2 = 4 := by
      calc (16 : R) * inv2 ^ 2 = 4 * ((2 : R) * inv2) ^ 2 := by ring
        _ = 4 := by rw [h2, one_pow, mul_one]
    linear_combination h16_5 - h48_4 + h48_3 - h16_2
  have hE0P_dvd : E0P ∣ B ^ 2 - fCurvePoly R := by
    obtain ⟨k1, hk1⟩ := hE1_dvd
    obtain ⟨k2, hk2⟩ := hE2_dvd
    have hcopE : (2 : Polynomial R) * (Polynomial.X - Polynomial.C inv2) -
        (2 : Polynomial R) * (Polynomial.X - 1) = 1 := by
      have hC2 : (2 : Polynomial R) * Polynomial.C inv2 = 1 := by
        rw [show (2 : Polynomial R) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
          ← map_mul, h2, map_one]
      linear_combination -hC2
    refine ⟨(2 : Polynomial R) * k1 - (2 : Polynomial R) * k2, ?_⟩
    calc B ^ 2 - fCurvePoly R
        = ((2 : Polynomial R) * (Polynomial.X - Polynomial.C inv2) -
           (2 : Polynomial R) * (Polynomial.X - 1)) * (B ^ 2 - fCurvePoly R) := by rw [hcopE, one_mul]
      _ = (2 : Polynomial R) * (Polynomial.X - Polynomial.C inv2) * (B ^ 2 - fCurvePoly R) -
          (2 : Polynomial R) * (Polynomial.X - 1) * (B ^ 2 - fCurvePoly R) := by ring
      _ = (2 : Polynomial R) * (Polynomial.X - Polynomial.C inv2) * ((Polynomial.X - 1) * k1) -
          (2 : Polynomial R) * (Polynomial.X - 1) * ((Polynomial.X - Polynomial.C inv2) * k2) := by
            congr 1
            · rw [hk1]
            · rw [hk2]
      _ = E0P * ((2 : Polynomial R) * k1 - (2 : Polynomial R) * k2) := by simp only [E0P]; ring
  have hE0_eq : E0P = Polynomial.X ^ 2 + Polynomial.C (-3 * inv2) * Polynomial.X + Polynomial.C inv2 := by
    have h3 : (3 : R) * inv2 = 1 + inv2 := by linear_combination h2
    have hC : Polynomial.C (-3 * inv2) = -(1 + Polynomial.C inv2) := by
      rw [show (-3 : R) * inv2 = -(3 * inv2) by ring, h3, map_neg, map_add, map_one]
    rw [hC]; simp only [E0P]; ring
  have hWE_dvd : W * E0P ∣ B ^ 2 - fCurvePoly R := by
    obtain ⟨kW, hkW⟩ := hW_dvd
    obtain ⟨kE, hkE⟩ := hE0P_dvd
    have hres_unit : quadRes (-3 * inv2) inv2 (w1 - (-3 * inv2)) (w0 - inv2) * (invW1 * invW2) = 1 := by
      have h3 : (3 : R) * inv2 = 1 + inv2 := by linear_combination h2
      have hq : quadRes (-3 * inv2) inv2 (w1 - (-3 * inv2)) (w0 - inv2) =
          (1 + w1 + w0) * (inv2 ^ 2 + inv2 * w1 + w0) := by
        simp only [quadRes]
        rw [show -3 * inv2 = -(1 + inv2) by linear_combination -h3]
        ring
      rw [hq]
      calc (1 + w1 + w0) * (inv2 ^ 2 + inv2 * w1 + w0) * (invW1 * invW2)
          = ((1 + w1 + w0) * invW1) * ((inv2 ^ 2 + inv2 * w1 + w0) * invW2) := by ring
        _ = 1 := by rw [hW1, hW2, mul_one]
    have hcop := quad_coprime_of_res_unit w1 w0 (-3 * inv2) inv2 (invW1 * invW2) hres_unit
    rw [← hE0_eq] at hcop
    set S₁ := Polynomial.C (invW1 * invW2) *
      (Polynomial.C (-(w1 - (-3 * inv2))) * Polynomial.X +
       Polynomial.C ((w0 - inv2) - (w1 - (-3 * inv2)) * (-3 * inv2)))
    set S₂ := Polynomial.C (invW1 * invW2) *
      (Polynomial.C (w1 - (-3 * inv2)) * Polynomial.X +
       Polynomial.C ((w1 - (-3 * inv2)) ^ 2 - (w0 - inv2) + (w1 - (-3 * inv2)) * (-3 * inv2)))
    refine ⟨S₁ * kE + S₂ * kW, ?_⟩
    calc B ^ 2 - fCurvePoly R
        = (S₁ * W + S₂ * E0P) * (B ^ 2 - fCurvePoly R) := by rw [hcop, one_mul]
      _ = S₁ * W * (E0P * kE) + S₂ * E0P * (W * kW) := by rw [← hkE, ← hkW]; ring
      _ = W * E0P * (S₁ * kE + S₂ * kW) := by ring
  have hWE_exp : W * E0P =
      Polynomial.X ^ 4 + Polynomial.C (w1 - 3 * inv2) * Polynomial.X ^ 3 +
      Polynomial.C (w0 - 3 * inv2 * w1 + inv2) * Polynomial.X ^ 2 +
      Polynomial.C (w1 * inv2 - 3 * inv2 * w0) * Polynomial.X +
      Polynomial.C (w0 * inv2) := by
    rw [hE0_eq]
    simp only [W, map_add, map_sub, map_mul, map_neg, map_ofNat]
    ring
  rw [hWE_exp] at hWE_dvd
  have hfac : B ^ 2 - fCurvePoly R = Polynomial.C (d.b3 ^ 2) * (W * E0P) * U := by
    have h := cubic_sq_sub_f_factor d.b3 d.B2 d.B1 d.B0 invB3
      (w1 - 3 * inv2) (w0 - 3 * inv2 * w1 + inv2) (w1 * inv2 - 3 * inv2 * w0) (w0 * inv2) hb3 hWE_dvd
    dsimp only at h
    rw [← hWE_exp] at h
    exact h
  have hUV : U ∣ -B - VU := by
    refine ⟨Polynomial.C (-d.b3) * Polynomial.X + Polynomial.C (d.b3 * d.u1 - d.B2), ?_⟩
    simp only [B, VU, U, Step2Data.vu1, Step2Data.vu0]
    exact (neg_cubic_mod_quad d.b3 d.B2 d.B1 d.B0 d.u1 d.u0).trans (mul_comm _ _)
  have hUf : U ∣ fCurvePoly R - VU ^ 2 := by
    obtain ⟨kV, hkV⟩ := hUV
    refine ⟨-Polynomial.C (d.b3 ^ 2) * (W * E0P) + kV * (-B + VU), ?_⟩
    linear_combination -hfac + (-B + VU) * hkV
  exact ⟨⟨Polynomial.C d.b3 * Polynomial.X + Polynomial.C d.b2, by rw [hBW]; ring⟩,
    hB1, hB2, hfac, hUV, hUf⟩

/-! ### Section 4: `Z3` Instantiation of `step1_U_U`, `step2_W_U`, `addU`, and `addU_E0U_left` -/

/-- Explicit inverse of a unit in `ℤ_[3]` from `toZMod x ≠ 0`. -/
noncomputable def invUnitZ3 {x : Z3} (hx : PadicInt.toZMod x ≠ 0) : Z3 :=
  ((isUnit_of_toZMod_ne_zero hx).unit⁻¹ : Z3ˣ)

lemma mul_invUnitZ3 {x : Z3} (hx : PadicInt.toZMod x ≠ 0) :
    x * invUnitZ3 hx = 1 :=
  Units.mul_inv (isUnit_of_toZMod_ne_zero hx).unit

lemma toZMod_invUnitZ3_of_eq_one {x : Z3} (hx1 : PadicInt.toZMod x = 1)
    (hx : PadicInt.toZMod x ≠ 0) : PadicInt.toZMod (invUnitZ3 hx) = 1 := by
  have h := congrArg PadicInt.toZMod (mul_invUnitZ3 hx)
  rw [map_mul, hx1, one_mul, map_one] at h
  exact h

lemma toZMod_invUnitZ3_of_eq_two {x : Z3} (hx2 : PadicInt.toZMod x = 2)
    (hx : PadicInt.toZMod x ≠ 0) : PadicInt.toZMod (invUnitZ3 hx) = 2 := by
  have h := congrArg PadicInt.toZMod (mul_invUnitZ3 hx)
  rw [map_mul, hx2, map_one] at h
  have h2 : (2 : ZMod 3) * 2 = 1 := by decide
  calc PadicInt.toZMod (invUnitZ3 hx)
      = 1 * PadicInt.toZMod (invUnitZ3 hx) := (one_mul _).symm
    _ = 2 * (2 * PadicInt.toZMod (invUnitZ3 hx)) := by rw [← mul_assoc, h2]
    _ = 2 := by rw [h, mul_one]

/-- A power series in `ℤ_[3][[S]]` with `toZMod (F 0) ≠ 0` is a unit. -/
lemma isUnit_PS_of_toZMod_ne_zero {F : PowerSeries Z3}
    (hF : PadicInt.toZMod (PowerSeries.constantCoeff F) ≠ 0) : IsUnit F :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_of_toZMod_ne_zero hF)

/-- Explicit inverse of a unit in `ℤ_[3][[S]]`. -/
noncomputable def invUnitPS {F : PowerSeries Z3}
    (hF : PadicInt.toZMod (PowerSeries.constantCoeff F) ≠ 0) : PowerSeries Z3 :=
  ((isUnit_PS_of_toZMod_ne_zero hF).unit⁻¹ : (PowerSeries Z3)ˣ)

lemma mul_invUnitPS {F : PowerSeries Z3}
    (hF : PadicInt.toZMod (PowerSeries.constantCoeff F) ≠ 0) :
    F * invUnitPS hF = 1 :=
  Units.mul_inv (isUnit_PS_of_toZMod_ne_zero hF).unit

lemma eval3_invUnitPS {F : PowerSeries Z3}
    (hF : PadicInt.toZMod (PowerSeries.constantCoeff F) ≠ 0)
    {q : Z3} (hq : ‖q‖ < 1) (hFq : PadicInt.toZMod (eval3 F q) ≠ 0) :
    eval3 (invUnitPS hF) q = invUnitZ3 hFq := by
  have hmul : eval3 F q * eval3 (invUnitPS hF) q = 1 := by
    rw [← eval3_mul _ _ hq, mul_invUnitPS hF, eval3_one]
  have hinv := mul_invUnitZ3 hFq
  calc eval3 (invUnitPS hF) q
      = invUnitZ3 hFq * (eval3 F q * eval3 (invUnitPS hF) q) := by
          rw [← mul_assoc, mul_comm (invUnitZ3 hFq), hinv, one_mul]
    _ = invUnitZ3 hFq := by rw [hmul, mul_one]

/-- Divided difference `m = (y(u) - y(v)) / (u - v)` on `ℤ_[3]`. -/
noncomputable def divDiffZ3 (F : PowerSeries Z3) (u v : Z3) : Z3 :=
  eval3 (divX (shift3 F v)) (u - v)

lemma divDiffZ3_spec (F : PowerSeries Z3) {u v : Z3} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    (u - v) * divDiffZ3 F u v = eval3 F u - eval3 F v := by
  have huv : ‖u - v‖ < 1 := norm_sub_lt_one_Z3 hu hv
  have h := eval3_shift3 F hv huv
  rw [add_sub_cancel] at h
  have h1 := congrArg (fun H => eval3 H (u - v)) (X_mul_divX_add (shift3 F v))
  rw [eval3_add _ _ huv, eval3_C, constantCoeff_shift3, eval3_mul _ _ huv, eval3_X, h] at h1
  unfold divDiffZ3
  linear_combination h1

lemma divDiffZ3_mul (F G : PowerSeries Z3) {u v : Z3} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    divDiffZ3 (F * G) u v = eval3 F u * divDiffZ3 G u v + divDiffZ3 F u v * eval3 G v := by
  have huv : ‖u - v‖ < 1 := norm_sub_lt_one_Z3 hu hv
  unfold divDiffZ3
  rw [shift3_mul F G hv, divX_mul, eval3_add _ _ huv, eval3_mul _ _ huv, eval3_mul _ _ huv,
    eval3_C, constantCoeff_shift3, eval3_shift3 F hv huv, add_sub_cancel]

lemma toZMod_divDiffZ3 (F : PowerSeries Z3) {u v : Z3} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    PadicInt.toZMod (divDiffZ3 F u v) = PadicInt.toZMod (PowerSeries.coeff 1 F) := by
  have huv : ‖u - v‖ < 1 := norm_sub_lt_one_Z3 hu hv
  unfold divDiffZ3
  rw [toZMod_eval3 _ huv, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, divX, PowerSeries.coeff_mk]
  have hs := (summable_shift3_coeff F hv 1).sum_add_tsum_nat_add 1
  rw [shift3, PowerSeries.coeff_mk, ← hs]
  simp only [Finset.range_one, Finset.sum_singleton, add_zero, Nat.choose_self, Nat.cast_one,
    one_mul, pow_zero, mul_one, map_add]
  have htail : ‖∑' m : ℕ, (Nat.choose (1 + (m + 1)) 1 : Z3) *
      PowerSeries.coeff (1 + (m + 1)) F * v ^ (m + 1)‖ < 1 := by
    have hle : ‖∑' m : ℕ, (Nat.choose (1 + (m + 1)) 1 : Z3) *
        PowerSeries.coeff (1 + (m + 1)) F * v ^ (m + 1)‖ ≤ (3 : ℝ)⁻¹ := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le fun m => ?_
      rw [norm_mul]
      calc ‖(Nat.choose (1 + (m + 1)) 1 : Z3) * PowerSeries.coeff (1 + (m + 1)) F‖ *
            ‖v ^ (m + 1)‖
          ≤ 1 * ((3 : ℝ)⁻¹) ^ (m + 1) := mul_le_mul (PadicInt.norm_le_one _)
            (norm_pow_le_inv_three_pow hv (m + 1)) (norm_nonneg _) zero_le_one
        _ = ((3 : ℝ)⁻¹) ^ (m + 1) := one_mul _
        _ ≤ (3 : ℝ)⁻¹ := by
            simpa using pow_le_pow_of_le_one (by positivity) (by norm_num : (3 : ℝ)⁻¹ ≤ 1)
              (Nat.succ_le_succ (Nat.zero_le m))
    linarith
  rw [norm_lt_one_iff_toZMod_eq_zero.mp htail, add_zero]

lemma coeff_one_y1Series : PowerSeries.coeff 1 y1Series = inv2Z3 := by
  have h := congrArg (PowerSeries.coeff 1) y1Series_sq
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton] at h
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_y1Series, one_mul,
    mul_one, map_add, PowerSeries.coeff_one, g1Series, map_sub, PowerSeries.coeff_X,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at h
  simp only [Nat.one_ne_zero, ↓reduceIte, OfNat.one_ne_ofNat, mul_zero, sub_zero, zero_add] at h
  calc PowerSeries.coeff 1 y1Series
      = inv2Z3 * (PowerSeries.coeff 1 y1Series + PowerSeries.coeff 1 y1Series) := by
          linear_combination -PowerSeries.coeff 1 y1Series * inv2Z3_mul_two
    _ = inv2Z3 := by rw [h, mul_one]

lemma coeff_one_y2Series : PowerSeries.coeff 1 y2Series = 0 := by
  have h := congrArg (PowerSeries.coeff 1) y2Series_sq
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton] at h
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_y2Series, one_mul,
    mul_one, map_add, PowerSeries.coeff_one, g2Series, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow] at h
  simp only [Nat.one_ne_zero, ↓reduceIte, OfNat.one_ne_ofNat, mul_zero, sub_zero, add_zero] at h
  calc PowerSeries.coeff 1 y2Series
      = inv2Z3 * (PowerSeries.coeff 1 y2Series + PowerSeries.coeff 1 y2Series) := by
          linear_combination -PowerSeries.coeff 1 y2Series * inv2Z3_mul_two
    _ = 0 := by rw [h, mul_zero]

/-- Key quadratic divisibility `(z - u)(z - v) ∣ f(z) - L(z)^2` uniformly covering `u = v`. -/
lemma branch_quad_dvd_f_sub_L_sq {R : Type*} [CommRing R]
    (u v y_u y_v m : R)
    (hyu : y_u ^ 2 = fEvalR u)
    (hdiff : (u - v) * m = y_u - y_v)
    (hfdiff : (y_u + y_v) * m =
      -16 * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4)
      + 48 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3)
      - 48 * (u ^ 2 + u * v + v ^ 2)
      + 16 * (u + v) + 1) :
    ((Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C v)) ∣
    fCurvePoly R - (Polynomial.C m * Polynomial.X + Polynomial.C (y_u - m * u)) ^ 2 := by
  set q3 : R := -16
  set q2 : R := -16 * (u + v) + 48
  set q1 : R := -16 * (u ^ 2 + u * v + v ^ 2) + 48 * (u + v) - 48
  set q0 : R := -16 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) +
    48 * (u ^ 2 + u * v + v ^ 2) - 48 * (u + v) + 16 - m ^ 2
  refine ⟨Polynomial.C q3 * Polynomial.X ^ 3 + Polynomial.C q2 * Polynomial.X ^ 2 +
    Polynomial.C q1 * Polynomial.X + Polynomial.C q0, ?_⟩
  have hrel1 : fEvalR u - y_u ^ 2 = 0 := by linear_combination -hyu
  have hrel2 : m * (2 * y_u - m * (u - v)) -
      (-16 * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4)
      + 48 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3)
      - 48 * (u ^ 2 + u * v + v ^ 2)
      + 16 * (u + v) + 1) = 0 := by
    linear_combination -m * hdiff + hfdiff
  have hpoly : fCurvePoly R - (Polynomial.C m * Polynomial.X + Polynomial.C (y_u - m * u)) ^ 2 -
      ((Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C v)) *
        (Polynomial.C q3 * Polynomial.X ^ 3 + Polynomial.C q2 * Polynomial.X ^ 2 +
         Polynomial.C q1 * Polynomial.X + Polynomial.C q0) =
      Polynomial.C (fEvalR u - y_u ^ 2) +
      Polynomial.C (-(m * (2 * y_u - m * (u - v)) -
        (-16 * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4)
        + 48 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3)
        - 48 * (u ^ 2 + u * v + v ^ 2)
        + 16 * (u + v) + 1))) * (Polynomial.X - Polynomial.C u) := by
    simp only [fCurvePoly, fEvalR, q3, q2, q1, q0, map_sub, map_add, map_mul, map_neg, map_pow,
      map_ofNat, map_one]
    ring
  rw [hrel1, hrel2, neg_zero] at hpoly
  simp only [map_zero, zero_mul, add_zero] at hpoly
  exact sub_eq_zero.mp hpoly

lemma divDiffZ3_f1_eq (u v : Z3) (hu : PadicInt.toZMod u = 1) (hv : PadicInt.toZMod v = 1) :
    (y1Branch u + y1Branch v) * divDiffZ3 y1Series (u - 1) (v - 1) =
      -16 * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4)
      + 48 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3)
      - 48 * (u ^ 2 + u * v + v ^ 2)
      + 16 * (u + v) + 1 := by
  have hu' : ‖u - 1‖ < 1 := by rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, hu, map_one, sub_self]
  have hv' : ‖v - 1‖ < 1 := by rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, hv, map_one, sub_self]
  have hmul := divDiffZ3_mul y1Series y1Series hu' hv'
  rw [← sq, y1Series_sq] at hmul
  have hL : eval3 y1Series (u - 1) * divDiffZ3 y1Series (u - 1) (v - 1) +
      divDiffZ3 y1Series (u - 1) (v - 1) * eval3 y1Series (v - 1) =
      (y1Branch u + y1Branch v) * divDiffZ3 y1Series (u - 1) (v - 1) := by
    unfold y1Branch; ring
  rw [← hL, ← hmul]
  have huv : ‖(u - 1) - (v - 1)‖ < 1 := norm_sub_lt_one_Z3 hu' hv'
  have hpoly : shift3 (1 + g1Series) (v - 1) =
      PowerSeries.C (fEvalR v) + PowerSeries.X *
        (PowerSeries.C (-16 * (5 * v ^ 4) + 48 * (4 * v ^ 3) - 48 * (3 * v ^ 2) + 16 * (2 * v) + 1) +
         PowerSeries.C (-16 * (10 * v ^ 3) + 48 * (6 * v ^ 2) - 48 * (3 * v) + 16) * PowerSeries.X +
         PowerSeries.C (-16 * (10 * v ^ 2) + 48 * (4 * v) - 48) * PowerSeries.X ^ 2 +
         PowerSeries.C (-16 * (5 * v) + 48) * PowerSeries.X ^ 3 +
         PowerSeries.C (-16) * PowerSeries.X ^ 4) := by
    refine eq_of_eval3_eq fun q hq => ?_
    have hvq : ‖(v - 1) + q‖ < 1 := PadicInt.norm_lt_one_add hv' hq
    rw [eval3_shift3 _ hv' hq, eval3_one_add_g1 hvq]
    simp only [eval3_add _ _ hq, eval3_mul _ _ hq, eval3_pow _ _ hq, eval3_C, eval3_X, fEvalR]
    ring
  have hdiv : divX (shift3 (1 + g1Series) (v - 1)) =
      PowerSeries.C (-16 * (5 * v ^ 4) + 48 * (4 * v ^ 3) - 48 * (3 * v ^ 2) + 16 * (2 * v) + 1) +
      PowerSeries.C (-16 * (10 * v ^ 3) + 48 * (6 * v ^ 2) - 48 * (3 * v) + 16) * PowerSeries.X +
      PowerSeries.C (-16 * (10 * v ^ 2) + 48 * (4 * v) - 48) * PowerSeries.X ^ 2 +
      PowerSeries.C (-16 * (5 * v) + 48) * PowerSeries.X ^ 3 +
      PowerSeries.C (-16) * PowerSeries.X ^ 4 := by
    apply PowerSeries.ext; intro n
    have := congrArg (PowerSeries.coeff (n + 1)) hpoly
    simpa [divX, PowerSeries.coeff_succ_X_mul] using this
  unfold divDiffZ3
  rw [hdiv]
  simp only [eval3_add _ _ huv, eval3_mul _ _ huv, eval3_pow _ _ huv, eval3_C, eval3_X]
  ring

lemma divDiffZ3_f2_eq (u v : Z3) (hu : PadicInt.toZMod u = 2) (hv : PadicInt.toZMod v = 2) :
    (y2Branch u + y2Branch v) * divDiffZ3 y2Series (u - inv2Z3) (v - inv2Z3) =
      -16 * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4)
      + 48 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3)
      - 48 * (u ^ 2 + u * v + v ^ 2)
      + 16 * (u + v) + 1 := by
  have hu' : ‖u - inv2Z3‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, hu, toZMod_inv2Z3, sub_self]
  have hv' : ‖v - inv2Z3‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, hv, toZMod_inv2Z3, sub_self]
  have hmul := divDiffZ3_mul y2Series y2Series hu' hv'
  rw [← sq, y2Series_sq] at hmul
  have hL : eval3 y2Series (u - inv2Z3) * divDiffZ3 y2Series (u - inv2Z3) (v - inv2Z3) +
      divDiffZ3 y2Series (u - inv2Z3) (v - inv2Z3) * eval3 y2Series (v - inv2Z3) =
      (y2Branch u + y2Branch v) * divDiffZ3 y2Series (u - inv2Z3) (v - inv2Z3) := by
    unfold y2Branch; ring
  rw [← hL, ← hmul]
  have huv : ‖(u - inv2Z3) - (v - inv2Z3)‖ < 1 := norm_sub_lt_one_Z3 hu' hv'
  have hpoly : shift3 (1 + g2Series) (v - inv2Z3) =
      PowerSeries.C (fEvalR v) + PowerSeries.X *
        (PowerSeries.C (-16 * (5 * v ^ 4) + 48 * (4 * v ^ 3) - 48 * (3 * v ^ 2) + 16 * (2 * v) + 1) +
         PowerSeries.C (-16 * (10 * v ^ 3) + 48 * (6 * v ^ 2) - 48 * (3 * v) + 16) * PowerSeries.X +
         PowerSeries.C (-16 * (10 * v ^ 2) + 48 * (4 * v) - 48) * PowerSeries.X ^ 2 +
         PowerSeries.C (-16 * (5 * v) + 48) * PowerSeries.X ^ 3 +
         PowerSeries.C (-16) * PowerSeries.X ^ 4) := by
    refine eq_of_eval3_eq fun q hq => ?_
    have hvq : ‖(v - inv2Z3) + q‖ < 1 := PadicInt.norm_lt_one_add hv' hq
    rw [eval3_shift3 _ hv' hq, eval3_one_add_g2 hvq]
    have hadd : inv2Z3 + (v - inv2Z3 + q) = v + q := by ring
    rw [hadd]
    simp only [eval3_add _ _ hq, eval3_mul _ _ hq, eval3_pow _ _ hq, eval3_C, eval3_X, fEvalR]
    ring
  have hdiv : divX (shift3 (1 + g2Series) (v - inv2Z3)) =
      PowerSeries.C (-16 * (5 * v ^ 4) + 48 * (4 * v ^ 3) - 48 * (3 * v ^ 2) + 16 * (2 * v) + 1) +
      PowerSeries.C (-16 * (10 * v ^ 3) + 48 * (6 * v ^ 2) - 48 * (3 * v) + 16) * PowerSeries.X +
      PowerSeries.C (-16 * (10 * v ^ 2) + 48 * (4 * v) - 48) * PowerSeries.X ^ 2 +
      PowerSeries.C (-16 * (5 * v) + 48) * PowerSeries.X ^ 3 +
      PowerSeries.C (-16) * PowerSeries.X ^ 4 := by
    apply PowerSeries.ext; intro n
    have := congrArg (PowerSeries.coeff (n + 1)) hpoly
    simpa [divX, PowerSeries.coeff_succ_X_mul] using this
  unfold divDiffZ3
  rw [hdiv]
  simp only [eval3_add _ _ huv, eval3_mul _ _ huv, eval3_pow _ _ huv, eval3_C, eval3_X]
  ring

/-- Mod-3 unit checks for Step 1 on `ChartU × ChartU`. -/
lemma step1_mod3_units (p q : ChartU) :
    PadicInt.toZMod (quadRes (-(p.z₂ + q.z₂)) (p.z₂ * q.z₂)
      (-(p.z₁ + q.z₁) - -(p.z₂ + q.z₂)) (p.z₁ * q.z₁ - p.z₂ * q.z₂)) = 1 ∧
    PadicInt.toZMod (divDiffZ3 y1Series (p.z₁ - 1) (q.z₁ - 1)) = 2 ∧
    PadicInt.toZMod (divDiffZ3 y2Series (p.z₂ - inv2Z3) (q.z₂ - inv2Z3)) = 0 := by
  have hp1 : ‖p.z₁ - 1‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, p.hz₁, map_one, sub_self]
  have hq1 : ‖q.z₁ - 1‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, q.hz₁, map_one, sub_self]
  have hp2 : ‖p.z₂ - inv2Z3‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, p.hz₂, toZMod_inv2Z3, sub_self]
  have hq2 : ‖q.z₂ - inv2Z3‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, q.hz₂, toZMod_inv2Z3, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · simp only [quadRes, map_add, map_sub, map_mul, map_neg, map_pow,
      p.hz₁, q.hz₁, p.hz₂, q.hz₂]
    decide
  · rw [toZMod_divDiffZ3 _ hp1 hq1, coeff_one_y1Series, toZMod_inv2Z3]
  · rw [toZMod_divDiffZ3 _ hp2 hq2, coeff_one_y2Series, map_zero]

/-- Step 1 on `ChartU × ChartU → ChartW`. -/
noncomputable def step1_U_U (p q : ChartU) : ChartW :=
  let m₁ := divDiffZ3 y1Series (p.z₁ - 1) (q.z₁ - 1)
  let m₂ := divDiffZ3 y2Series (p.z₂ - inv2Z3) (q.z₂ - inv2Z3)
  let det := quadRes (-(p.z₂ + q.z₂)) (p.z₂ * q.z₂)
    (-(p.z₁ + q.z₁) - -(p.z₂ + q.z₂)) (p.z₁ * q.z₁ - p.z₂ * q.z₂)
  let hdet_mod : PadicInt.toZMod det = 1 := (step1_mod3_units p q).1
  let hdet_ne : PadicInt.toZMod det ≠ 0 := by rw [hdet_mod]; decide
  let invDet := invUnitZ3 hdet_ne
  let hinvD : PadicInt.toZMod invDet = 1 := toZMod_invUnitZ3_of_eq_one hdet_mod hdet_ne
  let hm1 : PadicInt.toZMod m₁ = 2 := (step1_mod3_units p q).2.1
  let hm2 : PadicInt.toZMod m₂ = 0 := (step1_mod3_units p q).2.2
  let d0 := mkStep1 p.z₁ q.z₁ p.z₂ q.z₂ (y1Branch p.z₁) (y2Branch p.z₂) m₁ m₂ invDet 0
  let ha3_mod : PadicInt.toZMod d0.a3 = 2 := by
    simp only [d0, mkStep1, map_mul, map_sub, map_add, map_neg, p.hz₁, q.hz₁, p.hz₂, q.hz₂,
      toZMod_y1Branch p.hz₁, toZMod_y2Branch p.hz₂, hinvD]
    rw [hm1, hm2]; decide
  let ha3_ne : PadicInt.toZMod d0.a3 ≠ 0 := by rw [ha3_mod]; decide
  let invA3 := invUnitZ3 ha3_ne
  let hinvA : PadicInt.toZMod invA3 = 2 := toZMod_invUnitZ3_of_eq_two ha3_mod ha3_ne
  let d := mkStep1 p.z₁ q.z₁ p.z₂ q.z₂ (y1Branch p.z₁) (y2Branch p.z₂) m₁ m₂ invDet invA3
  have hspec := mkStep1_spec p.z₁ q.z₁ p.z₂ q.z₂ (y1Branch p.z₁) (y2Branch p.z₂) m₁ m₂
    invDet invA3 (mul_invUnitZ3 hdet_ne) (mul_invUnitZ3 ha3_ne)
    (branch_quad_dvd_f_sub_L_sq p.z₁ q.z₁ (y1Branch p.z₁) (y1Branch q.z₁) m₁
      (y1Branch_sq p.hz₁)
      (by
        have hp1 : ‖p.z₁ - 1‖ < 1 := by
          rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, p.hz₁, map_one, sub_self]
        have hq1 : ‖q.z₁ - 1‖ < 1 := by
          rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, q.hz₁, map_one, sub_self]
        simpa [y1Branch, m₁] using divDiffZ3_spec y1Series hp1 hq1)
      (divDiffZ3_f1_eq p.z₁ q.z₁ p.hz₁ q.hz₁))
    (branch_quad_dvd_f_sub_L_sq p.z₂ q.z₂ (y2Branch p.z₂) (y2Branch q.z₂) m₂
      (y2Branch_sq p.hz₂)
      (by
        have hp2 : ‖p.z₂ - inv2Z3‖ < 1 := by
          rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, p.hz₂, toZMod_inv2Z3, sub_self]
        have hq2 : ‖q.z₂ - inv2Z3‖ < 1 := by
          rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, q.hz₂, toZMod_inv2Z3, sub_self]
        simpa [y2Branch, m₂] using divDiffZ3_spec y2Series hp2 hq2)
      (divDiffZ3_f2_eq p.z₂ q.z₂ p.hz₂ q.hz₂))
  { w₁ := d.w1
    w₀ := d.w0
    v₁ := d.v1
    v₀ := d.v0
    hw₁ := by
      simp only [d, mkStep1, map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat,
        p.hz₁, q.hz₁, p.hz₂, q.hz₂, toZMod_y1Branch p.hz₁, toZMod_y2Branch p.hz₂, hinvD, hinvA]
      rw [hm1, hm2]; decide
    hw₀ := by
      simp only [d, mkStep1, map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat,
        p.hz₁, q.hz₁, p.hz₂, q.hz₂, toZMod_y1Branch p.hz₁, toZMod_y2Branch p.hz₂, hinvD, hinvA]
      rw [hm1, hm2]; decide
    hv₁ := by
      simp only [Step1Data.v1, d, mkStep1, map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat,
        p.hz₁, q.hz₁, p.hz₂, q.hz₂, toZMod_y1Branch p.hz₁, toZMod_y2Branch p.hz₂, hinvD, hinvA]
      rw [hm1, hm2]; decide
    hv₀ := by
      simp only [Step1Data.v0, d, mkStep1, map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat,
        p.hz₁, q.hz₁, p.hz₂, q.hz₂, toZMod_y1Branch p.hz₁, toZMod_y2Branch p.hz₂, hinvD, hinvA]
      rw [hm1, hm2]; decide
    hdvd := hspec.2.2.2.2 }

/-- Step 2 on `ChartW → ChartU`. -/
noncomputable def step2_W_U (w : ChartW) : ChartU :=
  let hW1_mod : PadicInt.toZMod (1 + w.w₁ + w.w₀) = 2 := by
    simp only [map_add, map_one, w.hw₁, w.hw₀]; decide
  let hW2_mod : PadicInt.toZMod (inv2Z3 ^ 2 + inv2Z3 * w.w₁ + w.w₀) = 2 := by
    simp only [map_add, map_mul, map_pow, toZMod_inv2Z3, w.hw₁, w.hw₀]; decide
  let hW1_ne : PadicInt.toZMod (1 + w.w₁ + w.w₀) ≠ 0 := by rw [hW1_mod]; decide
  let hW2_ne : PadicInt.toZMod (inv2Z3 ^ 2 + inv2Z3 * w.w₁ + w.w₀) ≠ 0 := by rw [hW2_mod]; decide
  let invW1 := invUnitZ3 hW1_ne
  let invW2 := invUnitZ3 hW2_ne
  let hinvW1 : PadicInt.toZMod invW1 = 2 := toZMod_invUnitZ3_of_eq_two hW1_mod hW1_ne
  let hinvW2 : PadicInt.toZMod invW2 = 2 := toZMod_invUnitZ3_of_eq_two hW2_mod hW2_ne
  let d0 := mkStep2 w.w₁ w.w₀ w.v₁ w.v₀ inv2Z3 invW1 invW2 0
  let hb3_mod : PadicInt.toZMod d0.b3 = 1 := by
    simp only [d0, mkStep2, map_mul, map_sub, map_add, map_neg, map_one, map_ofNat,
      toZMod_inv2Z3, w.hv₁, w.hv₀, hinvW1, hinvW2]
    decide
  let hb3_ne : PadicInt.toZMod d0.b3 ≠ 0 := by rw [hb3_mod]; decide
  let invB3 := invUnitZ3 hb3_ne
  let hinvB3 : PadicInt.toZMod invB3 = 1 := toZMod_invUnitZ3_of_eq_one hb3_mod hb3_ne
  let d := mkStep2 w.w₁ w.w₀ w.v₁ w.v₀ inv2Z3 invW1 invW2 invB3
  have hu1_mod : PadicInt.toZMod d.u1 = 0 := by
    simp only [d, mkStep2, map_sub, map_add, map_mul, map_neg, map_pow, map_one, map_ofNat,
      toZMod_inv2Z3, w.hw₁, w.hv₁, w.hv₀, hinvW1, hinvW2, hinvB3]
    decide
  have hu0_mod : PadicInt.toZMod d.u0 = 2 := by
    simp only [d, mkStep2, map_sub, map_add, map_mul, map_neg, map_pow, map_one, map_ofNat,
      toZMod_inv2Z3, w.hw₁, w.hw₀, w.hv₁, w.hv₀, hinvW1, hinvW2, hinvB3]
    decide
  let disc := d.u1 ^ 2 - 4 * d.u0
  have hdisc : PadicInt.toZMod disc = 1 := by
    simp only [disc, map_sub, map_pow, map_mul, map_ofNat, hu1_mod, hu0_mod]; decide
  let s := sqrtUnit3 disc
  have hs_mod : PadicInt.toZMod s = 1 := toZMod_sqrtUnit3 hdisc
  { z₁ := (-d.u1 - s) * inv2Z3
    z₂ := (-d.u1 + s) * inv2Z3
    hz₁ := by simp only [map_mul, map_sub, map_neg, hu1_mod, hs_mod, toZMod_inv2Z3]; decide
    hz₂ := by simp only [map_mul, map_add, map_neg, hu1_mod, hs_mod, toZMod_inv2Z3]; decide }

/-- Singularity-free addition law on Chart `U`. -/
noncomputable def addU (p q : ChartU) : ChartU :=
  step2_W_U (step1_U_U p q)

/-- Key algebraic identity: `addU E0U q = q` (because `B = -A` in Step 2). -/
lemma addU_E0U_left (q : ChartU) : addU E0U q = q := by
  set m₁ := divDiffZ3 y1Series (1 - 1) (q.z₁ - 1)
  set m₂ := divDiffZ3 y2Series (inv2Z3 - inv2Z3) (q.z₂ - inv2Z3)
  set det := quadRes (-(inv2Z3 + q.z₂)) (inv2Z3 * q.z₂)
    (-(1 + q.z₁) - -(inv2Z3 + q.z₂)) (1 * q.z₁ - inv2Z3 * q.z₂)
  have hdet_mod : PadicInt.toZMod det = 1 := (step1_mod3_units E0U q).1
  have hdet_ne : PadicInt.toZMod det ≠ 0 := by rw [hdet_mod]; decide
  set invDet := invUnitZ3 hdet_ne
  have hinvD : PadicInt.toZMod invDet = 1 := toZMod_invUnitZ3_of_eq_one hdet_mod hdet_ne
  have hm1 : PadicInt.toZMod m₁ = 2 := (step1_mod3_units E0U q).2.1
  have hm2 : PadicInt.toZMod m₂ = 0 := (step1_mod3_units E0U q).2.2
  set d0 := mkStep1 1 q.z₁ inv2Z3 q.z₂ (y1Branch 1) (y2Branch inv2Z3) m₁ m₂ invDet 0
  have ha3_mod : PadicInt.toZMod d0.a3 = 2 := by
    have hy1 : PadicInt.toZMod (y1Branch 1) = 1 := toZMod_y1Branch (map_one _)
    have hy2 : PadicInt.toZMod (y2Branch inv2Z3) = 1 := toZMod_y2Branch toZMod_inv2Z3
    simp only [d0, mkStep1, map_mul, map_sub, map_add, map_neg, map_one, toZMod_inv2Z3,
      q.hz₁, q.hz₂, hy1, hy2, hinvD]
    rw [hm1, hm2]; decide
  have ha3_ne : PadicInt.toZMod d0.a3 ≠ 0 := by rw [ha3_mod]; decide
  set invA3 := invUnitZ3 ha3_ne
  set d1 := mkStep1 1 q.z₁ inv2Z3 q.z₂ (y1Branch 1) (y2Branch inv2Z3) m₁ m₂ invDet invA3
  set w := step1_U_U E0U q
  have hw1 : w.w₁ = d1.w1 := rfl
  have hw0 : w.w₀ = d1.w0 := rfl
  have hv1 : w.v₁ = d1.v1 := rfl
  have hv0 : w.v₀ = d1.v0 := rfl
  have hspec1 := mkStep1_spec 1 q.z₁ inv2Z3 q.z₂ (y1Branch 1) (y2Branch inv2Z3) m₁ m₂
    invDet invA3 (mul_invUnitZ3 hdet_ne) (mul_invUnitZ3 ha3_ne)
    (branch_quad_dvd_f_sub_L_sq 1 q.z₁ (y1Branch 1) (y1Branch q.z₁) m₁
      (y1Branch_sq (map_one _))
      (by
        have h1 : ‖(1 : Z3) - 1‖ < 1 := by simp
        have hq1 : ‖q.z₁ - 1‖ < 1 := by
          rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, q.hz₁, map_one, sub_self]
        simpa [y1Branch, m₁] using divDiffZ3_spec y1Series h1 hq1)
      (divDiffZ3_f1_eq 1 q.z₁ (map_one _) q.hz₁))
    (branch_quad_dvd_f_sub_L_sq inv2Z3 q.z₂ (y2Branch inv2Z3) (y2Branch q.z₂) m₂
      (y2Branch_sq toZMod_inv2Z3)
      (by
        have h2 : ‖inv2Z3 - inv2Z3‖ < 1 := by simp
        have hq2 : ‖q.z₂ - inv2Z3‖ < 1 := by
          rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, q.hz₂, toZMod_inv2Z3, sub_self]
        simpa [y2Branch, m₂] using divDiffZ3_spec y2Series h2 hq2)
      (divDiffZ3_f2_eq inv2Z3 q.z₂ toZMod_inv2Z3 q.hz₂))
  have hW1_mod : PadicInt.toZMod (1 + w.w₁ + w.w₀) = 2 := by
    simp only [map_add, map_one, w.hw₁, w.hw₀]; decide
  have hW2_mod : PadicInt.toZMod (inv2Z3 ^ 2 + inv2Z3 * w.w₁ + w.w₀) = 2 := by
    simp only [map_add, map_mul, map_pow, toZMod_inv2Z3, w.hw₁, w.hw₀]; decide
  have hW1_ne : PadicInt.toZMod (1 + w.w₁ + w.w₀) ≠ 0 := by rw [hW1_mod]; decide
  have hW2_ne : PadicInt.toZMod (inv2Z3 ^ 2 + inv2Z3 * w.w₁ + w.w₀) ≠ 0 := by rw [hW2_mod]; decide
  set invW1 := invUnitZ3 hW1_ne
  set invW2 := invUnitZ3 hW2_ne
  have hinvW1 : PadicInt.toZMod invW1 = 2 := toZMod_invUnitZ3_of_eq_two hW1_mod hW1_ne
  have hinvW2 : PadicInt.toZMod invW2 = 2 := toZMod_invUnitZ3_of_eq_two hW2_mod hW2_ne
  set d20 := mkStep2 w.w₁ w.w₀ w.v₁ w.v₀ inv2Z3 invW1 invW2 0
  have hb3_mod : PadicInt.toZMod d20.b3 = 1 := by
    simp only [d20, mkStep2, map_mul, map_sub, map_add, map_neg, map_one, map_ofNat,
      toZMod_inv2Z3, w.hv₁, w.hv₀, hinvW1, hinvW2]; decide
  have hb3_ne : PadicInt.toZMod d20.b3 ≠ 0 := by rw [hb3_mod]; decide
  set invB3 := invUnitZ3 hb3_ne
  set d2 := mkStep2 w.w₁ w.w₀ w.v₁ w.v₀ inv2Z3 invW1 invW2 invB3
  have hspec2 := mkStep2_spec w.w₁ w.w₀ w.v₁ w.v₀ inv2Z3 invW1 invW2 invB3
    two_mul_inv2Z3 (mul_invUnitZ3 hW1_ne) (mul_invUnitZ3 hW2_ne) (mul_invUnitZ3 hb3_ne)
    w.hdvd
  set A : Polynomial Z3 := Polynomial.C d1.a3 * Polynomial.X ^ 3 +
    Polynomial.C d1.A2 * Polynomial.X ^ 2 + Polynomial.C d1.A1 * Polynomial.X + Polynomial.C d1.A0
  set B : Polynomial Z3 := Polynomial.C d2.b3 * Polynomial.X ^ 3 +
    Polynomial.C d2.B2 * Polynomial.X ^ 2 + Polynomial.C d2.B1 * Polynomial.X + Polynomial.C d2.B0
  set W : Polynomial Z3 := Polynomial.X ^ 2 + Polynomial.C w.w₁ * Polynomial.X + Polynomial.C w.w₀
  set V : Polynomial Z3 := Polynomial.C w.v₁ * Polynomial.X + Polynomial.C w.v₀
  have hA1 : A.eval 1 = 1 := by
    have h1 : (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C q.z₁) ∣
        A - (Polynomial.C m₁ * Polynomial.X + Polynomial.C (y1Branch 1 - m₁ * 1)) := hspec1.1
    obtain ⟨k1, hk1⟩ := h1
    have he := congrArg (Polynomial.eval 1) hk1
    have hy1 : y1Branch 1 = 1 := by unfold y1Branch; rw [sub_self, eval3_at_zero, constantCoeff_y1Series]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_self, zero_mul, hy1] at he
    linear_combination he
  have hA2 : A.eval inv2Z3 = 1 := by
    have h2 : (Polynomial.X - Polynomial.C inv2Z3) * (Polynomial.X - Polynomial.C q.z₂) ∣
        A - (Polynomial.C m₂ * Polynomial.X + Polynomial.C (y2Branch inv2Z3 - m₂ * inv2Z3)) := hspec1.2.1
    obtain ⟨k2, hk2⟩ := h2
    have he := congrArg (Polynomial.eval inv2Z3) hk2
    have hy2 : y2Branch inv2Z3 = 1 := by
      unfold y2Branch; rw [sub_self, eval3_at_zero, constantCoeff_y2Series]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_self, zero_mul, hy2] at he
    linear_combination he
  have hB1 : B.eval 1 = -1 := hspec2.2.1
  have hB2 : B.eval inv2Z3 = -1 := hspec2.2.2.1
  have hB_eq_negA : B = -A := by
    have hBW : B - V = (Polynomial.C d2.b3 * Polynomial.X + Polynomial.C d2.b2) * W := by
      have hB2eq : d2.B2 = d2.b2 + d2.b3 * w.w₁ := rfl
      have hB1eq : d2.B1 = w.v₁ + d2.b2 * w.w₁ + d2.b3 * w.w₀ := rfl
      have hB0eq : d2.B0 = w.v₀ + d2.b2 * w.w₀ := rfl
      simp only [B, V, W, hB2eq, hB1eq, hB0eq, map_add, map_mul]
      ring
    have hAW : -A - V = (Polynomial.C (-d1.a3) * Polynomial.X + Polynomial.C (d1.a3 * d1.w1 - d1.A2)) * W := by
      simp only [A, V, W, hw1, hw0, hv1, hv0, Step1Data.v1, Step1Data.v0]
      exact neg_cubic_mod_quad d1.a3 d1.A2 d1.A1 d1.A0 d1.w1 d1.w0
    have hdiff : B - (-A) = (Polynomial.C (d2.b3 + d1.a3) * Polynomial.X +
        Polynomial.C (d2.b2 - (d1.a3 * d1.w1 - d1.A2))) * W := by
      have h0 : B - (-A) = (B - V) - (-A - V) := by ring
      rw [h0, hBW, hAW]
      simp only [map_add, map_sub, map_neg]
      ring
    have he1 := congrArg (Polynomial.eval 1) hdiff
    have he2 := congrArg (Polynomial.eval inv2Z3) hdiff
    simp only [Polynomial.eval_sub, Polynomial.eval_neg, hB1, hB2, hA1, hA2,
      sub_self, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, one_pow, mul_one, W] at he1 he2
    have hW1_nz : (1 + w.w₁ + w.w₀) ≠ 0 := fun h => by
      have h1 : (1 + w.w₁ + w.w₀) * invW1 = 1 := mul_invUnitZ3 hW1_ne
      rw [h, zero_mul] at h1; exact zero_ne_one h1
    have hW2_nz : (inv2Z3 ^ 2 + inv2Z3 * w.w₁ + w.w₀) ≠ 0 := fun h => by
      have h2 : (inv2Z3 ^ 2 + inv2Z3 * w.w₁ + w.w₀) * invW2 = 1 := mul_invUnitZ3 hW2_ne
      rw [h, zero_mul] at h2; exact zero_ne_one h2
    have hc1 : (d2.b3 + d1.a3) + (d2.b2 - (d1.a3 * d1.w1 - d1.A2)) = 0 := by
      have h1' : ((d2.b3 + d1.a3) + (d2.b2 - (d1.a3 * d1.w1 - d1.A2))) * (1 + w.w₁ + w.w₀) = 0 := by
        linear_combination -he1
      exact (mul_eq_zero.mp h1').resolve_right hW1_nz
    have hc2 : (d2.b3 + d1.a3) * inv2Z3 + (d2.b2 - (d1.a3 * d1.w1 - d1.A2)) = 0 := by
      have h2' : ((d2.b3 + d1.a3) * inv2Z3 + (d2.b2 - (d1.a3 * d1.w1 - d1.A2))) *
          (inv2Z3 ^ 2 + inv2Z3 * w.w₁ + w.w₀) = 0 := by
        linear_combination -he2
      exact (mul_eq_zero.mp h2').resolve_right hW2_nz
    have hb3eq : d2.b3 + d1.a3 = 0 := by
      have hsub : (d2.b3 + d1.a3) * (1 - inv2Z3) = 0 := by linear_combination hc1 - hc2
      have hne : (1 : Z3) - inv2Z3 ≠ 0 := fun h => by
        have hz := congrArg PadicInt.toZMod h
        rw [map_sub, map_one, toZMod_inv2Z3, map_zero] at hz
        exact (by decide : (1 : ZMod 3) - 2 ≠ 0) hz
      exact (mul_eq_zero.mp hsub).resolve_right hne
    have hb2eq : d2.b2 - (d1.a3 * d1.w1 - d1.A2) = 0 := by linear_combination hc1 - hb3eq
    rw [hb3eq, hb2eq] at hdiff
    simp only [map_zero, zero_mul, zero_add] at hdiff
    exact sub_eq_zero.mp hdiff
  have hb3_sq : d2.b3 ^ 2 = d1.a3 ^ 2 := by
    have hc3 := congrArg (fun p => p.coeff 3) hB_eq_negA
    simp only [B, A, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc3
    simp only [↓reduceIte, mul_one, OfNat.ofNat_ne_zero, add_zero] at hc3
    have : d2.b3 = -d1.a3 := by simpa using hc3
    rw [this, neg_sq]
  set U : Polynomial Z3 := Polynomial.X ^ 2 + Polynomial.C d2.u1 * Polynomial.X + Polynomial.C d2.u0
  set Qq : Polynomial Z3 := (Polynomial.X - Polynomial.C q.z₁) * (Polynomial.X - Polynomial.C q.z₂)
  set E0P : Polynomial Z3 := (Polynomial.X - 1) * (Polynomial.X - Polynomial.C inv2Z3)
  have hEqPoly : Polynomial.C (d1.a3 ^ 2) * W * E0P * U =
      Polynomial.C (d1.a3 ^ 2) * W * E0P * Qq := by
    have h1 : A ^ 2 - fCurvePoly Z3 = Polynomial.C (d1.a3 ^ 2) *
        (((Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C q.z₁)) *
         ((Polynomial.X - Polynomial.C inv2Z3) * (Polynomial.X - Polynomial.C q.z₂))) * W :=
      hspec1.2.2.1
    have h2 : B ^ 2 - fCurvePoly Z3 = Polynomial.C (d2.b3 ^ 2) * (W * E0P) * U :=
      hspec2.2.2.2.1
    rw [hB_eq_negA, neg_sq, hb3_sq] at h2
    calc _ = Polynomial.C (d1.a3 ^ 2) * (W * E0P) * U := by ring
      _ = A ^ 2 - fCurvePoly Z3 := h2.symm
      _ = Polynomial.C (d1.a3 ^ 2) *
          (((Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C q.z₁)) *
           ((Polynomial.X - Polynomial.C inv2Z3) * (Polynomial.X - Polynomial.C q.z₂))) * W := h1
      _ = Polynomial.C (d1.a3 ^ 2) * W * E0P * Qq := by simp only [E0P, Qq, map_one]; ring
  have hfac_ne : Polynomial.C (d1.a3 ^ 2) * W * E0P ≠ 0 := by
    have ha : Polynomial.C (d1.a3 ^ 2) ≠ 0 := by
      rw [Polynomial.C_ne_zero]
      intro h0
      have ha3_inv : d1.a3 * invA3 = 1 := mul_invUnitZ3 ha3_ne
      have h1 : (d1.a3 * invA3) ^ 2 = 0 := by rw [mul_pow, h0, zero_mul]
      rw [ha3_inv, one_pow] at h1
      exact one_ne_zero h1
    have hW : W ≠ 0 := fun h0 => by have := congrArg (fun p => p.coeff 2) h0; simp [W] at this
    have hE : E0P ≠ 0 := fun h0 => by
      have h := congrArg (Polynomial.eval 0) h0
      simp only [E0P, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_zero, zero_sub,
        neg_mul, neg_neg, one_mul] at h
      have h2 := two_mul_inv2Z3
      rw [h, mul_zero] at h2
      exact zero_ne_one h2
    exact mul_ne_zero (mul_ne_zero ha hW) hE
  have hUQ : U = Qq := mul_left_cancel₀ hfac_ne hEqPoly
  have hu1_eq : d2.u1 = -(q.z₁ + q.z₂) := by
    have h := congrArg (fun p => p.coeff 1) hUQ
    have hQ' : Qq = Polynomial.X ^ 2 + Polynomial.C (-(q.z₁ + q.z₂)) * Polynomial.X +
        Polynomial.C (q.z₁ * q.z₂) := by
      simp only [Qq, map_neg, map_add, map_mul]; ring
    rw [hQ'] at h; simpa [U] using h
  have hu0_eq : d2.u0 = q.z₁ * q.z₂ := by
    have h := congrArg (fun p => p.coeff 0) hUQ
    have hQ' : Qq = Polynomial.X ^ 2 + Polynomial.C (-(q.z₁ + q.z₂)) * Polynomial.X +
        Polynomial.C (q.z₁ * q.z₂) := by
      simp only [Qq, map_neg, map_add, map_mul]; ring
    rw [hQ'] at h; simpa [U] using h
  have hs_eq : sqrtUnit3 (d2.u1 ^ 2 - 4 * d2.u0) = q.z₂ - q.z₁ := by
    symm
    apply eq_sqrtUnit3_of_sq
    · rw [hu1_eq, hu0_eq]; ring
    · simp only [map_sub, q.hz₂, q.hz₁]; decide
  apply ChartU.ext
  · change (-d2.u1 - sqrtUnit3 (d2.u1 ^ 2 - 4 * d2.u0)) * inv2Z3 = q.z₁
    rw [hs_eq, hu1_eq]
    linear_combination q.z₁ * two_mul_inv2Z3
  · change (-d2.u1 + sqrtUnit3 (d2.u1 ^ 2 - 4 * d2.u0)) * inv2Z3 = q.z₂
    rw [hs_eq, hu1_eq]
    linear_combination q.z₂ * two_mul_inv2Z3

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
