import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.ThreeAdicChart

/-!
# Additivity of 3-Adic Abelian Logarithms on Chart `U`

This module proves:
- unit inversion, square roots, and polynomial-coefficient differentiation over `PowerSeries ℤ_[3]`;
- `cubic_deriv_const_factor` and `abel_const_factor`: differentiating `A^2 - f = c * P₁ * P₂ * P₃`
  with constant factor `P₂` produces the exact hypothesis of `abel_quad_quad`;
- `chartU_roots_log_eq`: expressing `log0` and `log1` along any 1-parameter family in Chart `U`
  directly as `intEval3` of `omega0Num` and `omega1Num`;
- `step2_W_U_log_eq`: reusable Step-2 Abel transport from any 1-parameter family in Chart `W`
  to Chart `U`;
- `log_addU`, `log0_addU`, `log1_addU`: additivity of `log0` and `log1` under `addU`.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open PowerSeries

/-! ### Section 1: Units, Square Roots, and Differentiation over `PowerSeries ℤ_[3]` -/

lemma toZMod_constantCoeff_invUnitPS_of_eq_one {F : PowerSeries Z3}
    (h1 : PadicInt.toZMod (PowerSeries.constantCoeff F) = 1)
    (hF : PadicInt.toZMod (PowerSeries.constantCoeff F) ≠ 0) :
    PadicInt.toZMod (PowerSeries.constantCoeff (invUnitPS hF)) = 1 := by
  have h := congrArg (fun G => PadicInt.toZMod (PowerSeries.constantCoeff G)) (mul_invUnitPS hF)
  simp only [map_mul, map_one, h1, one_mul] at h
  exact h

lemma toZMod_constantCoeff_invUnitPS_of_eq_two {F : PowerSeries Z3}
    (h2 : PadicInt.toZMod (PowerSeries.constantCoeff F) = 2)
    (hF : PadicInt.toZMod (PowerSeries.constantCoeff F) ≠ 0) :
    PadicInt.toZMod (PowerSeries.constantCoeff (invUnitPS hF)) = 2 := by
  have h := congrArg (fun G => PadicInt.toZMod (PowerSeries.constantCoeff G)) (mul_invUnitPS hF)
  simp only [map_mul, map_one, h2] at h
  have h22 : (2 : ZMod 3) * 2 = 1 := by decide
  calc PadicInt.toZMod (PowerSeries.constantCoeff (invUnitPS hF))
      = 1 * PadicInt.toZMod (PowerSeries.constantCoeff (invUnitPS hF)) := (one_mul _).symm
    _ = 2 * (2 * PadicInt.toZMod (PowerSeries.constantCoeff (invUnitPS hF))) := by
        rw [← mul_assoc, h22]
    _ = 2 := by rw [h, mul_one]

lemma eval3_invUnitPS_eq {F : PowerSeries Z3}
    (hF : PadicInt.toZMod (PowerSeries.constantCoeff F) ≠ 0)
    {q : Z3} (hq : ‖q‖ < 1) {x : Z3} (hx : eval3 F q = x) (hx_ne : PadicInt.toZMod x ≠ 0) :
    eval3 (invUnitPS hF) q = invUnitZ3 hx_ne := by
  subst hx
  exact eval3_invUnitPS hF hq hx_ne

lemma eval3_eq_hom (F : PowerSeries Z3) {q : Z3} (hq : ‖q‖ < 1) :
    eval3 F q = eval3Hom hq F := rfl

/-- Square root in `ℤ_[3][[X]]` of a series whose constant term is `≡ 1 (mod 3)`. -/
noncomputable def sqrtPS (F : PowerSeries Z3)
    (hF : PadicInt.toZMod (PowerSeries.constantCoeff F) = 1) : PowerSeries Z3 :=
  let c := sqrtUnit3 (PowerSeries.constantCoeff F)
  let hc_ne : PadicInt.toZMod (PowerSeries.constantCoeff F) ≠ 0 := by rw [hF]; decide
  let H := PowerSeries.C (invUnitZ3 hc_ne) * F - 1
  PowerSeries.C c * sqrtSeries.subst H

lemma sqrtPS_sq (F : PowerSeries Z3)
    (hF : PadicInt.toZMod (PowerSeries.constantCoeff F) = 1) :
    sqrtPS F hF ^ 2 = F := by
  unfold sqrtPS
  set c := sqrtUnit3 (PowerSeries.constantCoeff F)
  set hc_ne : PadicInt.toZMod (PowerSeries.constantCoeff F) ≠ 0 := by rw [hF]; decide
  set H := PowerSeries.C (invUnitZ3 hc_ne) * F - 1
  have hH0 : PowerSeries.constantCoeff H = 0 := by
    simp only [H, map_sub, map_mul, map_one, PowerSeries.constantCoeff_C]
    rw [mul_comm, mul_invUnitZ3 hc_ne, sub_self]
  have hHs : PowerSeries.HasSubst H := PowerSeries.HasSubst.of_constantCoeff_zero' hH0
  have hc2 : c ^ 2 = PowerSeries.constantCoeff F := sqrtUnit3_sq hF
  rw [mul_pow, ← map_pow, hc2, ← PowerSeries.subst_pow hHs, sqrtSeries_sq,
    PowerSeries.subst_add hHs, subst_one_PS, PowerSeries.subst_X hHs]
  have h1 : 1 + H = PowerSeries.C (invUnitZ3 hc_ne) * F := by simp only [H]; ring
  rw [h1, ← mul_assoc, ← map_mul, mul_invUnitZ3 hc_ne, map_one, one_mul]

lemma constantCoeff_sqrtPS (F : PowerSeries Z3)
    (hF : PadicInt.toZMod (PowerSeries.constantCoeff F) = 1) :
    PowerSeries.constantCoeff (sqrtPS F hF) = sqrtUnit3 (PowerSeries.constantCoeff F) := by
  unfold sqrtPS
  set hc_ne : PadicInt.toZMod (PowerSeries.constantCoeff F) ≠ 0 := by rw [hF]; decide
  set H := PowerSeries.C (invUnitZ3 hc_ne) * F - 1
  have hH0 : PowerSeries.constantCoeff H = 0 := by
    simp only [H, map_sub, map_mul, map_one, PowerSeries.constantCoeff_C]
    rw [mul_comm, mul_invUnitZ3 hc_ne, sub_self]
  have h1 : PowerSeries.constantCoeff (sqrtSeries.subst H) = 1 := by
    rw [← eval3_at_zero, eval3_subst_zero _ _ hH0 (by simp), eval3_at_zero, hH0,
      eval3_at_zero, constantCoeff_sqrtSeries]
  rw [map_mul, PowerSeries.constantCoeff_C, h1, mul_one]

lemma eval3_sqrtPS (F : PowerSeries Z3)
    (hF : PadicInt.toZMod (PowerSeries.constantCoeff F) = 1)
    {q : Z3} (hq : ‖q‖ < 1) :
    eval3 (sqrtPS F hF) q = sqrtUnit3 (eval3 F q) := by
  apply eq_sqrtUnit3_of_sq
  · rw [← eval3_pow _ 2 hq, sqrtPS_sq F hF]
  · rw [toZMod_eval3 _ hq, constantCoeff_sqrtPS F hF, toZMod_sqrtUnit3 hF]

lemma subst3_y1_sq {Z : PowerSeries Z3}
    (hZ : PadicInt.toZMod (PowerSeries.constantCoeff Z) = 1) :
    subst3 y1Series (Z - 1) ^ 2 = fEvalR Z := by
  have hG0 : ‖PowerSeries.constantCoeff (Z - 1)‖ < 1 := by
    simp only [norm_lt_one_iff_toZMod_eq_zero, map_sub, map_one, hZ, sub_self]
  refine eq_of_eval3_eq fun q hq => ?_
  have hZq : PadicInt.toZMod (eval3 Z q) = 1 := by rw [toZMod_eval3 Z hq, hZ]
  rw [eval3_pow _ 2 hq, eval3_subst3 _ _ hG0 hq, eval3_sub _ _ hq, eval3_one]
  change y1Branch (eval3 Z q) ^ 2 = eval3 (fEvalR Z) q
  rw [y1Branch_sq hZq, eval3_eq_hom (fEvalR Z) hq]
  simp only [fEvalR, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  rfl

lemma subst3_y2_sq {Z : PowerSeries Z3}
    (hZ : PadicInt.toZMod (PowerSeries.constantCoeff Z) = 2) :
    subst3 y2Series (Z - PowerSeries.C inv2Z3) ^ 2 = fEvalR Z := by
  have hG0 : ‖PowerSeries.constantCoeff (Z - PowerSeries.C inv2Z3)‖ < 1 := by
    simp only [norm_lt_one_iff_toZMod_eq_zero, map_sub, PowerSeries.constantCoeff_C, hZ,
      toZMod_inv2Z3, sub_self]
  refine eq_of_eval3_eq fun q hq => ?_
  have hZq : PadicInt.toZMod (eval3 Z q) = 2 := by rw [toZMod_eval3 Z hq, hZ]
  rw [eval3_pow _ 2 hq, eval3_subst3 _ _ hG0 hq, eval3_sub _ _ hq, eval3_C]
  change y2Branch (eval3 Z q) ^ 2 = eval3 (fEvalR Z) q
  rw [y2Branch_sq hZq, eval3_eq_hom (fEvalR Z) hq]
  simp only [fEvalR, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  rfl

lemma subst3_y1_mul_invY1 {Z : PowerSeries Z3}
    (hZ : PadicInt.toZMod (PowerSeries.constantCoeff Z) = 1) :
    subst3 y1Series (Z - 1) * subst3 invY1Series (Z - 1) = 1 := by
  have hG0 : ‖PowerSeries.constantCoeff (Z - 1)‖ < 1 := by
    simp only [norm_lt_one_iff_toZMod_eq_zero, map_sub, map_one, hZ, sub_self]
  rw [← subst3_mul _ _ _ hG0, y1Series_mul_invY1Series]
  exact subst3_C 1 _

lemma subst3_y2_mul_invY2 {Z : PowerSeries Z3}
    (hZ : PadicInt.toZMod (PowerSeries.constantCoeff Z) = 2) :
    subst3 y2Series (Z - PowerSeries.C inv2Z3) *
      subst3 invY2Series (Z - PowerSeries.C inv2Z3) = 1 := by
  have hG0 : ‖PowerSeries.constantCoeff (Z - PowerSeries.C inv2Z3)‖ < 1 := by
    simp only [norm_lt_one_iff_toZMod_eq_zero, map_sub, PowerSeries.constantCoeff_C, hZ,
      toZMod_inv2Z3, sub_self]
  rw [← subst3_mul _ _ _ hG0, y2Series_mul_invY2Series]
  exact subst3_C 1 _

/-- Coefficientwise formal derivative `d/dS` on `Polynomial (PowerSeries ℤ_[3])`. -/
noncomputable def polyDerivPS (P : Polynomial (PowerSeries Z3)) : Polynomial (PowerSeries Z3) :=
  P.sum fun n a => Polynomial.monomial n (PowerSeries.derivative a)

lemma coeff_polyDerivPS (P : Polynomial (PowerSeries Z3)) (n : ℕ) :
    (polyDerivPS P).coeff n = PowerSeries.derivative (P.coeff n) := by
  change (Polynomial.lcoeff (PowerSeries Z3) n)
    (∑ k ∈ P.support, Polynomial.monomial k (PowerSeries.derivative (P.coeff k))) = _
  rw [map_sum]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hkn]
    · intro h; exact (h hn).elim
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
    · intro k hk
      have hkn : k ≠ n := fun h => hn (h ▸ hk)
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hkn]

lemma polyDerivPS_add (P Q : Polynomial (PowerSeries Z3)) :
    polyDerivPS (P + Q) = polyDerivPS P + polyDerivPS Q := by
  ext n
  simp [coeff_polyDerivPS]

lemma polyDerivPS_sub (P Q : Polynomial (PowerSeries Z3)) :
    polyDerivPS (P - Q) = polyDerivPS P - polyDerivPS Q := by
  ext n
  simp [coeff_polyDerivPS]

lemma polyDerivPS_neg (P : Polynomial (PowerSeries Z3)) :
    polyDerivPS (-P) = -polyDerivPS P := by
  ext n
  simp [coeff_polyDerivPS]

lemma polyDerivPS_C (a : PowerSeries Z3) :
    polyDerivPS (Polynomial.C a) = Polynomial.C (PowerSeries.derivative a) := by
  ext n
  cases n <;> simp [coeff_polyDerivPS]

lemma polyDerivPS_X : polyDerivPS Polynomial.X = 0 := by
  apply Polynomial.ext; intro n
  have h1 : PowerSeries.derivative (1 : PowerSeries Z3) = 0 := by
    rw [show (1 : PowerSeries Z3) = PowerSeries.C 1 from rfl, PowerSeries.derivative_C]
  rw [coeff_polyDerivPS, Polynomial.coeff_zero, Polynomial.coeff_X]
  split_ifs
  · exact h1
  · exact map_zero _

lemma polyDerivPS_mul (P Q : Polynomial (PowerSeries Z3)) :
    polyDerivPS (P * Q) = polyDerivPS P * Q + P * polyDerivPS Q := by
  apply Polynomial.ext; intro n
  simp only [coeff_polyDerivPS, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  conv_lhs => rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun p _ => mul_comm (Q.coeff p.2) _

lemma polyDerivPS_sq (P : Polynomial (PowerSeries Z3)) :
    polyDerivPS (P ^ 2) = 2 * P * polyDerivPS P := by
  rw [sq, polyDerivPS_mul]
  ring

lemma polyDerivPS_const_poly (P : Polynomial Z3) :
    polyDerivPS (P.map PowerSeries.C) = 0 := by
  ext n
  simp [coeff_polyDerivPS, Polynomial.coeff_map, PowerSeries.derivative_C]

lemma polyDerivPS_fCurvePoly : polyDerivPS (fCurvePoly (PowerSeries Z3)) = 0 := by
  rw [← fCurvePoly_map (PowerSeries.C : Z3 →+* PowerSeries Z3)]
  exact polyDerivPS_const_poly (fCurvePoly Z3)

lemma polyDerivPS_monic_quad (w₁ w₀ : PowerSeries Z3) :
    polyDerivPS (Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀) =
      Polynomial.C (PowerSeries.derivative w₁) * Polynomial.X +
        Polynomial.C (PowerSeries.derivative w₀) := by
  simp only [polyDerivPS_add, polyDerivPS_sq, polyDerivPS_mul, polyDerivPS_C, polyDerivPS_X,
    mul_zero, add_zero, zero_add]

lemma degree_polyDerivPS_le (P : Polynomial (PowerSeries Z3)) :
    (polyDerivPS P).degree ≤ P.degree := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro n hn
  rw [coeff_polyDerivPS, Polynomial.coeff_eq_zero_of_degree_lt hn, map_zero]

/-- If `F` vanishes at `r₁, r₂` with `r₁ - r₂` invertible, then `(X - r₁)(X - r₂) ∣ F`.
    If moreover `F.degree ≤ 3`, the quotient has degree `≤ 1`. -/
lemma poly_dvd_of_two_roots_unit {R : Type*} [CommRing R] [IsDomain R]
    (F : Polynomial R) (r₁ r₂ inv12 : R)
    (h12 : (r₁ - r₂) * inv12 = 1)
    (h1 : F.eval r₁ = 0) (h2 : F.eval r₂ = 0) :
    ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) ∣ F := by
  obtain ⟨G, hG⟩ := Polynomial.dvd_iff_isRoot.mpr h1
  have hG2 : G.eval r₂ = 0 := by
    have he := congrArg (Polynomial.eval r₂) hG
    simp only [h2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at he
    have hmul : (r₁ - r₂) * G.eval r₂ = 0 := by linear_combination he
    calc G.eval r₂ = ((r₁ - r₂) * inv12) * G.eval r₂ := by rw [h12, one_mul]
      _ = inv12 * ((r₁ - r₂) * G.eval r₂) := by ring
      _ = 0 := by rw [hmul, mul_zero]
  obtain ⟨H, hH⟩ := Polynomial.dvd_iff_isRoot.mpr hG2
  exact ⟨H, by rw [hG, hH]; ring⟩

lemma degree_quot_le_one_of_deg_le_three {R : Type*} [CommRing R] [IsDomain R]
    {F P Q : Polynomial R} (hF : F.degree ≤ 3) (hP : P.degree = 2) (hEQ : F = Q * P) :
    Q.degree ≤ 1 := by
  by_cases hQ : Q = 0
  · rw [hQ, Polynomial.degree_zero]; exact bot_le
  · have hPne : P ≠ 0 := fun h => by rw [h, Polynomial.degree_zero] at hP; exact absurd hP (by decide)
    rw [Polynomial.degree_eq_natDegree hQ]
    have hmul : F.degree = Q.degree + P.degree := by rw [hEQ, Polynomial.degree_mul]
    rw [hP, Polynomial.degree_eq_natDegree hQ] at hmul
    have hle : ((Q.natDegree + 2 : ℕ) : WithBot ℕ) ≤ (3 : WithBot ℕ) := by
      have : ((Q.natDegree : WithBot ℕ) + 2) = ((Q.natDegree + 2 : ℕ) : WithBot ℕ) := by norm_cast
      rw [← this, ← hmul]
      exact hF
    have hnat : Q.natDegree + 2 ≤ 3 := WithBot.coe_le_coe.mp hle
    exact_mod_cast (by omega : Q.natDegree ≤ 1)

/-- Differentiating `A^2 - f = C(c) * P₁ * P₂ * P₃` with constant factor `P₂` gives the
    exact derivative identity required by `abel_quad_quad`. -/
lemma cubic_deriv_const_factor
    {w₁ w₀ u₁ u₀ c : PowerSeries Z3}
    {A Q : Polynomial (PowerSeries Z3)}
    {P₂_Z V₂_Z : Polynomial Z3}
    (hP₂_ne : P₂_Z.map PowerSeries.C ≠ 0)
    (hQdeg : Q.degree ≤ 1)
    (hA_const : A - V₂_Z.map PowerSeries.C = Q * P₂_Z.map PowerSeries.C)
    (hfac : A ^ 2 - fCurvePoly (PowerSeries Z3) =
      Polynomial.C c *
        (Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀) *
        (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) *
        P₂_Z.map PowerSeries.C) :
    ∃ m₁ m₀ : PowerSeries Z3,
      2 * A * (Polynomial.C m₁ * Polynomial.X + Polynomial.C m₀) =
        Polynomial.C (PowerSeries.derivative c) *
          (Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀) *
          (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) +
        Polynomial.C c * (
          (Polynomial.C (PowerSeries.derivative w₁) * Polynomial.X +
            Polynomial.C (PowerSeries.derivative w₀)) *
            (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) +
          (Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀) *
            (Polynomial.C (PowerSeries.derivative u₁) * Polynomial.X +
              Polynomial.C (PowerSeries.derivative u₀))) := by
  set P₁ : Polynomial (PowerSeries Z3) :=
    Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀
  set P₃ : Polynomial (PowerSeries Z3) :=
    Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀
  set P₂ : Polynomial (PowerSeries Z3) := P₂_Z.map PowerSeries.C
  have hQ'deg : (polyDerivPS Q).degree ≤ 1 := (degree_polyDerivPS_le Q).trans hQdeg
  have hQ'form : polyDerivPS Q =
      Polynomial.C ((polyDerivPS Q).coeff 1) * Polynomial.X +
      Polynomial.C ((polyDerivPS Q).coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hlt : (polyDerivPS Q).degree < ((n + 2 : ℕ) : WithBot ℕ) :=
        hQ'deg.trans_lt (by exact_mod_cast (by omega : 1 < n + 2))
      rw [Polynomial.coeff_eq_zero_of_degree_lt hlt]
      simp
  refine ⟨(polyDerivPS Q).coeff 1, (polyDerivPS Q).coeff 0, ?_⟩
  have hA' : polyDerivPS A = polyDerivPS Q * P₂ := by
    have h1 := congrArg polyDerivPS hA_const
    rw [polyDerivPS_sub, polyDerivPS_const_poly, sub_zero, polyDerivPS_mul,
      polyDerivPS_const_poly, mul_zero, add_zero] at h1
    exact h1
  have hdiff_full := congrArg polyDerivPS hfac
  rw [polyDerivPS_sub, polyDerivPS_sq, polyDerivPS_fCurvePoly, sub_zero, hA',
    polyDerivPS_mul, polyDerivPS_const_poly, mul_zero, add_zero,
    polyDerivPS_mul, polyDerivPS_mul, polyDerivPS_C,
    polyDerivPS_monic_quad w₁ w₀, polyDerivPS_monic_quad u₁ u₀] at hdiff_full
  have hmul : (2 * A * polyDerivPS Q) * P₂ =
      (Polynomial.C (PowerSeries.derivative c) * P₁ * P₃ +
        Polynomial.C c * (
          (Polynomial.C (PowerSeries.derivative w₁) * Polynomial.X +
            Polynomial.C (PowerSeries.derivative w₀)) * P₃ +
          P₁ * (Polynomial.C (PowerSeries.derivative u₁) * Polynomial.X +
            Polynomial.C (PowerSeries.derivative u₀)))) * P₂ := by
    linear_combination hdiff_full
  have hcancel := mul_right_cancel₀ hP₂_ne hmul
  rwa [← hQ'form]

/-- Combined Abel transport for a relation `A^2 - f = C(c) * P₁ * P₃ * P₂` with constant `P₂`. -/
theorem abel_const_factor
    {w₁ w₀ u₁ u₀ v₁ v₀ t₁ t₀ c : PowerSeries Z3}
    {A Q S₁ S₃ : Polynomial (PowerSeries Z3)}
    {P₂_Z V₂_Z : Polynomial Z3}
    (hc : c ≠ 0)
    (hr₁ : quadRes w₁ w₀ v₁ v₀ ≠ 0)
    (hr₃ : quadRes u₁ u₀ t₁ t₀ ≠ 0)
    (hP₂_ne : P₂_Z.map PowerSeries.C ≠ 0)
    (hQdeg : Q.degree ≤ 1)
    (hA_const : A - V₂_Z.map PowerSeries.C = Q * P₂_Z.map PowerSeries.C)
    (hcop : S₁ * (Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀) +
            S₃ * (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) = 1)
    (hA₁ : (Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀) ∣
           A - (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀))
    (hA₃ : (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) ∣
           A - (Polynomial.C t₁ * Polynomial.X + Polynomial.C t₀))
    (hfac : A ^ 2 - fCurvePoly (PowerSeries Z3) =
      Polynomial.C c *
        (Polynomial.X ^ 2 + Polynomial.C w₁ * Polynomial.X + Polynomial.C w₀) *
        (Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) *
        P₂_Z.map PowerSeries.C) :
    omega0Num (PowerSeries.derivative w₁) (PowerSeries.derivative w₀) v₁ v₀ *
        quadRes u₁ u₀ t₁ t₀ +
      omega0Num (PowerSeries.derivative u₁) (PowerSeries.derivative u₀) t₁ t₀ *
        quadRes w₁ w₀ v₁ v₀ = 0 ∧
    omega1Num w₁ w₀ (PowerSeries.derivative w₁) (PowerSeries.derivative w₀) v₁ v₀ *
        quadRes u₁ u₀ t₁ t₀ +
      omega1Num u₁ u₀ (PowerSeries.derivative u₁) (PowerSeries.derivative u₀) t₁ t₀ *
        quadRes w₁ w₀ v₁ v₀ = 0 := by
  obtain ⟨m₁, m₀, hdiff⟩ := cubic_deriv_const_factor hP₂_ne hQdeg hA_const hfac
  exact abel_quad_quad hc hr₁ hr₃ hcop hA₁ hA₃ hdiff

/-! ### Section 2: Reusable `chartU_roots_log_eq` and `step2_W_U_log_eq` -/

/-- Construct a `ChartU` point from monic quadratic coefficients `(u₁, u₀) ≡ (0, 2) (mod 3)`. -/
noncomputable def rootsToChartU (u₁ u₀ : Z3)
    (hu₁ : PadicInt.toZMod u₁ = 0) (hu₀ : PadicInt.toZMod u₀ = 2) : ChartU :=
  let hdisc : PadicInt.toZMod (u₁ ^ 2 - 4 * u₀) = 1 := by
    simp only [map_sub, map_pow, map_mul, map_ofNat, hu₁, hu₀]; decide
  let s := sqrtUnit3 (u₁ ^ 2 - 4 * u₀)
  let hs : PadicInt.toZMod s = 1 := toZMod_sqrtUnit3 hdisc
  { z₁ := (-u₁ - s) * inv2Z3
    z₂ := (-u₁ + s) * inv2Z3
    hz₁ := by simp only [map_mul, map_sub, map_neg, hu₁, hs, toZMod_inv2Z3]; decide
    hz₂ := by simp only [map_mul, map_add, map_neg, hu₁, hs, toZMod_inv2Z3]; decide }

lemma rootsToChartU_sum_prod (u₁ u₀ : Z3)
    (hu₁ : PadicInt.toZMod u₁ = 0) (hu₀ : PadicInt.toZMod u₀ = 2) :
    let p := rootsToChartU u₁ u₀ hu₁ hu₀
    p.z₁ + p.z₂ = -u₁ ∧ p.z₁ * p.z₂ = u₀ := by
  intro p
  set hdisc : PadicInt.toZMod (u₁ ^ 2 - 4 * u₀) = 1 := by
    simp only [map_sub, map_pow, map_mul, map_ofNat, hu₁, hu₀]; decide
  set s := sqrtUnit3 (u₁ ^ 2 - 4 * u₀)
  have hs2 : s ^ 2 = u₁ ^ 2 - 4 * u₀ := sqrtUnit3_sq hdisc
  have h2 : (2 : Z3) * inv2Z3 = 1 := two_mul_inv2Z3
  constructor
  · change (-u₁ - s) * inv2Z3 + (-u₁ + s) * inv2Z3 = -u₁
    linear_combination -u₁ * h2
  · change ((-u₁ - s) * inv2Z3) * ((-u₁ + s) * inv2Z3) = u₀
    have h4 : (4 : Z3) * inv2Z3 ^ 2 = 1 := by
      calc (4 : Z3) * inv2Z3 ^ 2 = ((2 : Z3) * inv2Z3) ^ 2 := by ring
        _ = 1 := by rw [h2, one_pow]
    linear_combination -inv2Z3 ^ 2 * hs2 + u₀ * h4

lemma rootsToChartU_eq_of_sum_prod (p : ChartU) (u₁ u₀ : Z3)
    (hu₁ : PadicInt.toZMod u₁ = 0) (hu₀ : PadicInt.toZMod u₀ = 2)
    (hsum : p.z₁ + p.z₂ = -u₁) (hprod : p.z₁ * p.z₂ = u₀) :
    rootsToChartU u₁ u₀ hu₁ hu₀ = p := by
  have hs : sqrtUnit3 (u₁ ^ 2 - 4 * u₀) = p.z₂ - p.z₁ := by
    symm
    apply eq_sqrtUnit3_of_sq
    · rw [show u₁ = -(p.z₁ + p.z₂) by linear_combination hsum, ← hprod]; ring
    · simp only [map_sub, p.hz₂, p.hz₁]; decide
  apply ChartU.ext
  · change (-u₁ - sqrtUnit3 (u₁ ^ 2 - 4 * u₀)) * inv2Z3 = p.z₁
    rw [hs, show -u₁ = p.z₁ + p.z₂ from hsum.symm]
    linear_combination p.z₁ * two_mul_inv2Z3
  · change (-u₁ + sqrtUnit3 (u₁ ^ 2 - 4 * u₀)) * inv2Z3 = p.z₂
    rw [hs, show -u₁ = p.z₁ + p.z₂ from hsum.symm]
    linear_combination p.z₂ * two_mul_inv2Z3

/-- Express `log0` and `log1` along any 1-parameter family `(U(S), V(S))` in Chart `U`
    directly as `intEval3` of `omega0Num` and `omega1Num`. -/
theorem chartU_roots_log_eq
    (U₁ U₀ V₁ V₀ : PowerSeries Z3)
    (hU₁ : PadicInt.toZMod (PowerSeries.constantCoeff U₁) = 0)
    (hU₀ : PadicInt.toZMod (PowerSeries.constantCoeff U₀) = 2)
    (hV₁ : PadicInt.toZMod (PowerSeries.constantCoeff V₁) = 0)
    (hV₀ : PadicInt.toZMod (PowerSeries.constantCoeff V₀) = 1)
    (hdvd : (Polynomial.X ^ 2 + Polynomial.C U₁ * Polynomial.X + Polynomial.C U₀) ∣
            fCurvePoly (PowerSeries Z3) - (Polynomial.C V₁ * Polynomial.X + Polynomial.C V₀) ^ 2)
    {q : Z3} (hq : ‖q‖ < 1) :
    let hres_ne : PadicInt.toZMod (PowerSeries.constantCoeff (quadRes U₁ U₀ V₁ V₀)) ≠ 0 := by
      simp only [quadRes, map_sub, map_add, map_mul, map_pow, hU₁, hU₀, hV₁, hV₀]; decide
    let pq : ChartU := rootsToChartU (eval3 U₁ q) (eval3 U₀ q)
      (by rw [toZMod_eval3 _ hq, hU₁]) (by rw [toZMod_eval3 _ hq, hU₀])
    let p0 : ChartU := rootsToChartU (PowerSeries.constantCoeff U₁) (PowerSeries.constantCoeff U₀)
      hU₁ hU₀
    log0 pq - log0 p0 =
      intEval3 (PowerSeries.C inv2Z3 *
        omega0Num (PowerSeries.derivative U₁) (PowerSeries.derivative U₀) V₁ V₀ *
        invUnitPS hres_ne) q ∧
    log1 pq - log1 p0 =
      intEval3 (PowerSeries.C inv2Z3 *
        omega1Num U₁ U₀ (PowerSeries.derivative U₁) (PowerSeries.derivative U₀) V₁ V₀ *
        invUnitPS hres_ne) q := by
  intro hres_ne pq p0
  have hdisc : PadicInt.toZMod (PowerSeries.constantCoeff (U₁ ^ 2 - 4 * U₀)) = 1 := by
    simp only [map_sub, map_pow, map_mul, map_ofNat, hU₁, hU₀]; decide
  set S : PowerSeries Z3 := sqrtPS (U₁ ^ 2 - 4 * U₀) hdisc
  have hS_sq : S ^ 2 = U₁ ^ 2 - 4 * U₀ := sqrtPS_sq _ hdisc
  have hS_mod : PadicInt.toZMod (PowerSeries.constantCoeff S) = 1 := by
    rw [constantCoeff_sqrtPS, toZMod_sqrtUnit3 hdisc]
  set Z₁ : PowerSeries Z3 := (-U₁ - S) * PowerSeries.C inv2Z3
  set Z₂ : PowerSeries Z3 := (-U₁ + S) * PowerSeries.C inv2Z3
  have hZ₁_mod : PadicInt.toZMod (PowerSeries.constantCoeff Z₁) = 1 := by
    simp only [Z₁, map_mul, map_sub, map_neg, PowerSeries.constantCoeff_C, hU₁, hS_mod,
      toZMod_inv2Z3]
    decide
  have hZ₂_mod : PadicInt.toZMod (PowerSeries.constantCoeff Z₂) = 2 := by
    simp only [Z₂, map_mul, map_add, map_neg, PowerSeries.constantCoeff_C, hU₁, hS_mod,
      toZMod_inv2Z3]
    decide
  have hC2 : (2 : PowerSeries Z3) * PowerSeries.C inv2Z3 = 1 := by
    rw [show (2 : PowerSeries Z3) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      ← map_mul, two_mul_inv2Z3, map_one]
  have hsum : Z₁ + Z₂ = -U₁ := by
    simp only [Z₁, Z₂]
    linear_combination -U₁ * hC2
  have hprod : Z₁ * Z₂ = U₀ := by
    simp only [Z₁, Z₂]
    have h4 : (4 : PowerSeries Z3) * PowerSeries.C inv2Z3 ^ 2 = 1 := by
      calc (4 : PowerSeries Z3) * PowerSeries.C inv2Z3 ^ 2
          = ((2 : PowerSeries Z3) * PowerSeries.C inv2Z3) ^ 2 := by ring
        _ = 1 := by rw [hC2, one_pow]
    linear_combination -PowerSeries.C inv2Z3 ^ 2 * hS_sq + U₀ * h4
  have hU₁_eq : U₁ = -(Z₁ + Z₂) := by linear_combination hsum
  have hU₀_eq : U₀ = Z₁ * Z₂ := hprod.symm
  have hU₁'_eq : PowerSeries.derivative U₁ = -(PowerSeries.derivative Z₁ + PowerSeries.derivative Z₂) := by
    rw [hU₁_eq, map_neg, map_add]
  have hU₀'_eq : PowerSeries.derivative U₀ =
      PowerSeries.derivative Z₁ * Z₂ + Z₁ * PowerSeries.derivative Z₂ := by
    rw [hU₀_eq, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  set Y₁ : PowerSeries Z3 := subst3 y1Series (Z₁ - 1)
  set Y₂ : PowerSeries Z3 := subst3 y2Series (Z₂ - PowerSeries.C inv2Z3)
  have hG1 : ‖PowerSeries.constantCoeff (Z₁ - 1)‖ < 1 := by
    simp only [norm_lt_one_iff_toZMod_eq_zero, map_sub, map_one, hZ₁_mod, sub_self]
  have hG2 : ‖PowerSeries.constantCoeff (Z₂ - PowerSeries.C inv2Z3)‖ < 1 := by
    simp only [norm_lt_one_iff_toZMod_eq_zero, map_sub, PowerSeries.constantCoeff_C, hZ₂_mod,
      toZMod_inv2Z3, sub_self]
  have hV_Z₁_sq : (V₁ * Z₁ + V₀) ^ 2 = fEvalR Z₁ := by
    obtain ⟨K, hK⟩ := hdvd
    have he := congrArg (Polynomial.eval Z₁) hK
    have hroot : Z₁ ^ 2 + U₁ * Z₁ + U₀ = 0 := by rw [hU₁_eq, hU₀_eq]; ring
    simp only [Polynomial.eval_sub, eval_fCurvePoly, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hroot, zero_mul] at he
    linear_combination -he
  have hV_Z₂_sq : (V₁ * Z₂ + V₀) ^ 2 = fEvalR Z₂ := by
    obtain ⟨K, hK⟩ := hdvd
    have he := congrArg (Polynomial.eval Z₂) hK
    have hroot : Z₂ ^ 2 + U₁ * Z₂ + U₀ = 0 := by rw [hU₁_eq, hU₀_eq]; ring
    simp only [Polynomial.eval_sub, eval_fCurvePoly, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hroot, zero_mul] at he
    linear_combination -he
  have hV_Z₁ : V₁ * Z₁ + V₀ = Y₁ := by
    refine eq_of_eval3_eq fun r hr => ?_
    have hZr : PadicInt.toZMod (eval3 Z₁ r) = 1 := by rw [toZMod_eval3 _ hr, hZ₁_mod]
    rw [eval3_subst3 _ _ hG1 hr, eval3_sub _ _ hr, eval3_one]
    change eval3 (V₁ * Z₁ + V₀) r = y1Branch (eval3 Z₁ r)
    rw [y1Branch_eq_sqrtUnit3 hZr]
    apply eq_sqrtUnit3_of_sq
    · rw [← eval3_pow _ 2 hr, hV_Z₁_sq, eval3_eq_hom _ hr]
      simp only [fEvalR, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
      rfl
    · rw [toZMod_eval3 _ hr]
      simp only [map_add, map_mul, hV₁, hV₀, hZ₁_mod]; decide
  have hV_Z₂ : V₁ * Z₂ + V₀ = Y₂ := by
    refine eq_of_eval3_eq fun r hr => ?_
    have hZr : PadicInt.toZMod (eval3 Z₂ r) = 2 := by rw [toZMod_eval3 _ hr, hZ₂_mod]
    rw [eval3_subst3 _ _ hG2 hr, eval3_sub _ _ hr, eval3_C]
    change eval3 (V₁ * Z₂ + V₀) r = y2Branch (eval3 Z₂ r)
    rw [y2Branch_eq_sqrtUnit3 hZr]
    apply eq_sqrtUnit3_of_sq
    · rw [← eval3_pow _ 2 hr, hV_Z₂_sq, eval3_eq_hom _ hr]
      simp only [fEvalR, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
      rfl
    · rw [toZMod_eval3 _ hr]
      simp only [map_add, map_mul, hV₁, hV₀, hZ₂_mod]; decide
  have hsplit := omega_split_identities Z₁ Z₂ (PowerSeries.derivative Z₁)
    (PowerSeries.derivative Z₂) Y₁ Y₂ V₁ V₀ hV_Z₁ hV_Z₂
  rw [← hU₁_eq, ← hU₀_eq, ← hU₁'_eq, ← hU₀'_eq] at hsplit
  set invY₁ : PowerSeries Z3 := subst3 invY1Series (Z₁ - 1)
  set invY₂ : PowerSeries Z3 := subst3 invY2Series (Z₂ - PowerSeries.C inv2Z3)
  have hinv_res : invUnitPS hres_ne = invY₁ * invY₂ := by
    have h1 : quadRes U₁ U₀ V₁ V₀ * (invY₁ * invY₂) = 1 := by
      rw [hsplit.1]
      calc (Y₁ * Y₂) * (invY₁ * invY₂)
          = (Y₁ * invY₁) * (Y₂ * invY₂) := by ring
        _ = 1 := by rw [subst3_y1_mul_invY1 hZ₁_mod, subst3_y2_mul_invY2 hZ₂_mod, mul_one]
    have h2 : quadRes U₁ U₀ V₁ V₀ * invUnitPS hres_ne = 1 := mul_invUnitPS hres_ne
    calc invUnitPS hres_ne
        = ((invY₁ * invY₂) * quadRes U₁ U₀ V₁ V₀) * invUnitPS hres_ne := by
          rw [mul_comm (invY₁ * invY₂), h1, one_mul]
      _ = (invY₁ * invY₂) * (quadRes U₁ U₀ V₁ V₀ * invUnitPS hres_ne) := by ring
      _ = invY₁ * invY₂ := by rw [h2, mul_one]
  have hZ₁_eval : eval3 Z₁ q = pq.z₁ := by
    have hdisc_eval : eval3 (U₁ ^ 2 - 4 * U₀) q = eval3 U₁ q ^ 2 - 4 * eval3 U₀ q := by
      rw [eval3_eq_hom _ hq]; simp only [map_sub, map_pow, map_mul, map_ofNat]; rfl
    change eval3 ((-U₁ - S) * PowerSeries.C inv2Z3) q =
      (-eval3 U₁ q - sqrtUnit3 (eval3 U₁ q ^ 2 - 4 * eval3 U₀ q)) * inv2Z3
    rw [eval3_mul _ _ hq, eval3_sub _ _ hq, eval3_neg, eval3_C, eval3_sqrtPS _ hdisc hq, hdisc_eval]
  have hZ₂_eval : eval3 Z₂ q = pq.z₂ := by
    have hdisc_eval : eval3 (U₁ ^ 2 - 4 * U₀) q = eval3 U₁ q ^ 2 - 4 * eval3 U₀ q := by
      rw [eval3_eq_hom _ hq]; simp only [map_sub, map_pow, map_mul, map_ofNat]; rfl
    change eval3 ((-U₁ + S) * PowerSeries.C inv2Z3) q =
      (-eval3 U₁ q + sqrtUnit3 (eval3 U₁ q ^ 2 - 4 * eval3 U₀ q)) * inv2Z3
    rw [eval3_mul _ _ hq, eval3_add _ _ hq, eval3_neg, eval3_C, eval3_sqrtPS _ hdisc hq, hdisc_eval]
  have hZ₁_0 : PowerSeries.constantCoeff Z₁ = p0.z₁ := by
    unfold Z₁ p0 rootsToChartU
    dsimp only
    rw [map_mul, map_sub, map_neg, PowerSeries.constantCoeff_C, constantCoeff_sqrtPS]
    simp [map_sub, map_pow, map_mul, map_ofNat]
  have hZ₂_0 : PowerSeries.constantCoeff Z₂ = p0.z₂ := by
    unfold Z₂ p0 rootsToChartU
    dsimp only
    rw [map_mul, map_add, map_neg, PowerSeries.constantCoeff_C, constantCoeff_sqrtPS]
    simp [map_sub, map_pow, map_mul, map_ofNat]
  have hdZ₁ : PowerSeries.derivative (Z₁ - 1) = PowerSeries.derivative Z₁ := by
    rw [map_sub, show (1 : PowerSeries Z3) = PowerSeries.C 1 from rfl, PowerSeries.derivative_C,
      sub_zero]
  have hdZ₂ : PowerSeries.derivative (Z₂ - PowerSeries.C inv2Z3) = PowerSeries.derivative Z₂ := by
    rw [map_sub, PowerSeries.derivative_C, sub_zero]
  constructor
  · have hch1 := intEval3_chain w0Branch1 (Z₁ - 1) hG1 hq
    have hch2 := intEval3_chain w0Branch2 (Z₂ - PowerSeries.C inv2Z3) hG2 hq
    rw [eval3_sub _ _ hq, eval3_one, hZ₁_eval, map_sub, map_one, hZ₁_0, hdZ₁] at hch1
    rw [eval3_sub _ _ hq, eval3_C, hZ₂_eval, map_sub, PowerSeries.constantCoeff_C, hZ₂_0,
      hdZ₂] at hch2
    have hsum_int : log0 pq - log0 p0 =
        intEval3 (subst3 w0Branch1 (Z₁ - 1) * PowerSeries.derivative Z₁ +
          subst3 w0Branch2 (Z₂ - PowerSeries.C inv2Z3) * PowerSeries.derivative Z₂) q := by
      rw [intEval3_add _ _ hq, ← hch1, ← hch2]
      unfold log0; ring
    rw [hsum_int]
    congr 1
    have hw01 : subst3 w0Branch1 (Z₁ - 1) = PowerSeries.C inv2Z3 * invY₁ := by
      unfold w0Branch1
      rw [subst3_mul _ _ _ hG1, subst3_C]
    have hw02 : subst3 w0Branch2 (Z₂ - PowerSeries.C inv2Z3) = PowerSeries.C inv2Z3 * invY₂ := by
      unfold w0Branch2
      rw [subst3_mul _ _ _ hG2, subst3_C]
    rw [hw01, hw02, hsplit.2.1, hinv_res]
    calc PowerSeries.C inv2Z3 * invY₁ * PowerSeries.derivative Z₁ +
          PowerSeries.C inv2Z3 * invY₂ * PowerSeries.derivative Z₂
        = PowerSeries.C inv2Z3 * invY₁ * (Y₂ * invY₂) * PowerSeries.derivative Z₁ +
          PowerSeries.C inv2Z3 * invY₂ * (Y₁ * invY₁) * PowerSeries.derivative Z₂ := by
            rw [subst3_y2_mul_invY2 hZ₂_mod, subst3_y1_mul_invY1 hZ₁_mod, mul_one, mul_one]
      _ = PowerSeries.C inv2Z3 *
            (PowerSeries.derivative Z₁ * Y₂ + PowerSeries.derivative Z₂ * Y₁) *
            (invY₁ * invY₂) := by ring
  · have hch1 := intEval3_chain w1Branch1 (Z₁ - 1) hG1 hq
    have hch2 := intEval3_chain w1Branch2 (Z₂ - PowerSeries.C inv2Z3) hG2 hq
    rw [eval3_sub _ _ hq, eval3_one, hZ₁_eval, map_sub, map_one, hZ₁_0, hdZ₁] at hch1
    rw [eval3_sub _ _ hq, eval3_C, hZ₂_eval, map_sub, PowerSeries.constantCoeff_C, hZ₂_0,
      hdZ₂] at hch2
    have hsum_int : log1 pq - log1 p0 =
        intEval3 (subst3 w1Branch1 (Z₁ - 1) * PowerSeries.derivative Z₁ +
          subst3 w1Branch2 (Z₂ - PowerSeries.C inv2Z3) * PowerSeries.derivative Z₂) q := by
      rw [intEval3_add _ _ hq, ← hch1, ← hch2]
      unfold log1; ring
    rw [hsum_int]
    congr 1
    have hw11 : subst3 w1Branch1 (Z₁ - 1) = PowerSeries.C inv2Z3 * Z₁ * invY₁ := by
      have h1s : subst3 (1 : PowerSeries Z3) (Z₁ - 1) = 1 := by
        rw [show (1 : PowerSeries Z3) = PowerSeries.C 1 from rfl, subst3_C]
      unfold w1Branch1
      rw [subst3_mul _ _ _ hG1, subst3_mul _ _ _ hG1, subst3_C, subst3_add _ _ _ hG1,
        h1s, subst3_X, add_sub_cancel]
    have hw12 : subst3 w1Branch2 (Z₂ - PowerSeries.C inv2Z3) = PowerSeries.C inv2Z3 * Z₂ * invY₂ := by
      unfold w1Branch2
      rw [subst3_mul _ _ _ hG2, subst3_mul _ _ _ hG2, subst3_C, subst3_add _ _ _ hG2,
        subst3_C, subst3_X]
      ring
    rw [hw11, hw12, hsplit.2.2, hinv_res]
    calc PowerSeries.C inv2Z3 * Z₁ * invY₁ * PowerSeries.derivative Z₁ +
          PowerSeries.C inv2Z3 * Z₂ * invY₂ * PowerSeries.derivative Z₂
        = PowerSeries.C inv2Z3 * Z₁ * invY₁ * (Y₂ * invY₂) * PowerSeries.derivative Z₁ +
          PowerSeries.C inv2Z3 * Z₂ * invY₂ * (Y₁ * invY₁) * PowerSeries.derivative Z₂ := by
            rw [subst3_y2_mul_invY2 hZ₂_mod, subst3_y1_mul_invY1 hZ₁_mod, mul_one, mul_one]
      _ = PowerSeries.C inv2Z3 *
            (Z₁ * PowerSeries.derivative Z₁ * Y₂ + Z₂ * PowerSeries.derivative Z₂ * Y₁) *
            (invY₁ * invY₂) := by ring

lemma eval3_mkStep2
    (W₁ W₀ V₁ V₀ invW1PS invW2PS invB3PS : PowerSeries Z3)
    {q : Z3} (hq : ‖q‖ < 1) :
    let d := mkStep2 W₁ W₀ V₁ V₀ (PowerSeries.C inv2Z3) invW1PS invW2PS invB3PS
    let dq := mkStep2 (eval3 W₁ q) (eval3 W₀ q) (eval3 V₁ q) (eval3 V₀ q)
      inv2Z3 (eval3 invW1PS q) (eval3 invW2PS q) (eval3 invB3PS q)
    eval3 d.u1 q = dq.u1 ∧ eval3 d.u0 q = dq.u0 := by
  intro d dq
  have hC : eval3Hom hq (PowerSeries.C inv2Z3) = inv2Z3 := eval3_C inv2Z3 q
  constructor <;>
  · simp only [d, dq, mkStep2, eval3_eq_hom _ hq, map_sub, map_add, map_mul, map_neg, map_pow,
      map_one, map_ofNat, hC]

/-- Reusable Step-2 Abel transport: for any 1-parameter family `(W(S), V(S))` in Chart `W`,
    `log_k(step2_W_U (w q)) - log_k(step2_W_U (w 0))` equals the 3-adic integral of
    `omega_k(W, V)` from `0` to `q`. -/
theorem step2_W_U_log_eq
    (W₁ W₀ V₁ V₀ : PowerSeries Z3)
    (hW₁ : PadicInt.toZMod (PowerSeries.constantCoeff W₁) = 0)
    (hW₀ : PadicInt.toZMod (PowerSeries.constantCoeff W₀) = 1)
    (hV₁ : PadicInt.toZMod (PowerSeries.constantCoeff V₁) = 1)
    (hV₀ : PadicInt.toZMod (PowerSeries.constantCoeff V₀) = 0)
    (hdvd : (Polynomial.X ^ 2 + Polynomial.C W₁ * Polynomial.X + Polynomial.C W₀) ∣
            fCurvePoly (PowerSeries Z3) - (Polynomial.C V₁ * Polynomial.X + Polynomial.C V₀) ^ 2)
    (w_at : ∀ r : Z3, ‖r‖ < 1 → ChartW)
    (hw_eq : ∀ (r : Z3) (hr : ‖r‖ < 1),
      (w_at r hr).w₁ = eval3 W₁ r ∧ (w_at r hr).w₀ = eval3 W₀ r ∧
      (w_at r hr).v₁ = eval3 V₁ r ∧ (w_at r hr).v₀ = eval3 V₀ r)
    {q : Z3} (hq : ‖q‖ < 1) :
    let hres_ne : PadicInt.toZMod (PowerSeries.constantCoeff (quadRes W₁ W₀ V₁ V₀)) ≠ 0 := by
      simp only [quadRes, map_sub, map_add, map_mul, map_pow, hW₁, hW₀, hV₁, hV₀]; decide
    log0 (step2_W_U (w_at q hq)) - log0 (step2_W_U (w_at 0 (by simp))) =
      intEval3 (PowerSeries.C inv2Z3 *
        omega0Num (PowerSeries.derivative W₁) (PowerSeries.derivative W₀) V₁ V₀ *
        invUnitPS hres_ne) q ∧
    log1 (step2_W_U (w_at q hq)) - log1 (step2_W_U (w_at 0 (by simp))) =
      intEval3 (PowerSeries.C inv2Z3 *
        omega1Num W₁ W₀ (PowerSeries.derivative W₁) (PowerSeries.derivative W₀) V₁ V₀ *
        invUnitPS hres_ne) q := by
  intro hres_ne
  set inv2PS : PowerSeries Z3 := PowerSeries.C inv2Z3
  have h2PS : (2 : PowerSeries Z3) * inv2PS = 1 := by
    rw [show (2 : PowerSeries Z3) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      ← map_mul, two_mul_inv2Z3, map_one]
  have hW1_mod : PadicInt.toZMod (PowerSeries.constantCoeff (1 + W₁ + W₀)) = 2 := by
    simp only [map_add, map_one, hW₁, hW₀]; decide
  have hW2_mod : PadicInt.toZMod (PowerSeries.constantCoeff (inv2PS ^ 2 + inv2PS * W₁ + W₀)) = 2 := by
    simp only [inv2PS, map_add, map_mul, map_pow, PowerSeries.constantCoeff_C,
      toZMod_inv2Z3, hW₁, hW₀]
    decide
  have hW1_ne : PadicInt.toZMod (PowerSeries.constantCoeff (1 + W₁ + W₀)) ≠ 0 := by
    rw [hW1_mod]; decide
  have hW2_ne : PadicInt.toZMod (PowerSeries.constantCoeff (inv2PS ^ 2 + inv2PS * W₁ + W₀)) ≠ 0 := by
    rw [hW2_mod]; decide
  set invW1 := invUnitPS hW1_ne
  set invW2 := invUnitPS hW2_ne
  have hinvW1 : PadicInt.toZMod (PowerSeries.constantCoeff invW1) = 2 :=
    toZMod_constantCoeff_invUnitPS_of_eq_two hW1_mod hW1_ne
  have hinvW2 : PadicInt.toZMod (PowerSeries.constantCoeff invW2) = 2 :=
    toZMod_constantCoeff_invUnitPS_of_eq_two hW2_mod hW2_ne
  set d0 := mkStep2 W₁ W₀ V₁ V₀ inv2PS invW1 invW2 0
  have hb3_mod : PadicInt.toZMod (PowerSeries.constantCoeff d0.b3) = 1 := by
    simp only [d0, mkStep2, inv2PS, map_mul, map_sub, map_add, map_neg, map_one, map_ofNat,
      PowerSeries.constantCoeff_C, toZMod_inv2Z3, hV₁, hV₀, hinvW1, hinvW2]
    decide
  have hb3_ne : PadicInt.toZMod (PowerSeries.constantCoeff d0.b3) ≠ 0 := by rw [hb3_mod]; decide
  set invB3 := invUnitPS hb3_ne
  have hinvB3 : PadicInt.toZMod (PowerSeries.constantCoeff invB3) = 1 :=
    toZMod_constantCoeff_invUnitPS_of_eq_one hb3_mod hb3_ne
  set d := mkStep2 W₁ W₀ V₁ V₀ inv2PS invW1 invW2 invB3
  have hspec := mkStep2_spec W₁ W₀ V₁ V₀ inv2PS invW1 invW2 invB3
    h2PS (mul_invUnitPS hW1_ne) (mul_invUnitPS hW2_ne) (mul_invUnitPS hb3_ne) hdvd
  have hu1_mod : PadicInt.toZMod (PowerSeries.constantCoeff d.u1) = 0 := by
    simp only [d, mkStep2, inv2PS, map_sub, map_add, map_mul, map_neg, map_pow, map_one, map_ofNat,
      PowerSeries.constantCoeff_C, toZMod_inv2Z3, hW₁, hV₁, hV₀, hinvW1, hinvW2, hinvB3]
    decide
  have hu0_mod : PadicInt.toZMod (PowerSeries.constantCoeff d.u0) = 2 := by
    simp only [d, mkStep2, inv2PS, map_sub, map_add, map_mul, map_neg, map_pow, map_one, map_ofNat,
      PowerSeries.constantCoeff_C, toZMod_inv2Z3, hW₁, hW₀, hV₁, hV₀, hinvW1, hinvW2, hinvB3]
    decide
  have hvu1_mod : PadicInt.toZMod (PowerSeries.constantCoeff d.vu1) = 0 := by
    have hB2m : PadicInt.toZMod (PowerSeries.constantCoeff d.B2) = 1 := by
      simp only [d, mkStep2, inv2PS, map_sub, map_add, map_mul, map_neg, map_one, map_ofNat,
        PowerSeries.constantCoeff_C, toZMod_inv2Z3, hW₁, hV₁, hV₀, hinvW1, hinvW2]
      decide
    have hB1m : PadicInt.toZMod (PowerSeries.constantCoeff d.B1) = 2 := by
      simp only [d, mkStep2, inv2PS, map_sub, map_add, map_mul, map_neg, map_one, map_ofNat,
        PowerSeries.constantCoeff_C, toZMod_inv2Z3, hW₁, hW₀, hV₁, hV₀, hinvW1, hinvW2]
      decide
    simp only [Step2Data.vu1, map_neg, map_add, map_sub, map_mul, map_pow,
      show PadicInt.toZMod (PowerSeries.constantCoeff d.b3) = 1 from hb3_mod,
      hu1_mod, hu0_mod, hB2m, hB1m]
    decide
  have hvu0_mod : PadicInt.toZMod (PowerSeries.constantCoeff d.vu0) = 1 := by
    have hB2m : PadicInt.toZMod (PowerSeries.constantCoeff d.B2) = 1 := by
      simp only [d, mkStep2, inv2PS, map_sub, map_add, map_mul, map_neg, map_one, map_ofNat,
        PowerSeries.constantCoeff_C, toZMod_inv2Z3, hW₁, hV₁, hV₀, hinvW1, hinvW2]
      decide
    have hB0m : PadicInt.toZMod (PowerSeries.constantCoeff d.B0) = 1 := by
      simp only [d, mkStep2, inv2PS, map_sub, map_add, map_mul, map_neg, map_one, map_ofNat,
        PowerSeries.constantCoeff_C, toZMod_inv2Z3, hW₀, hV₁, hV₀, hinvW1, hinvW2]
      decide
    simp only [Step2Data.vu0, map_neg, map_add, map_sub, map_mul,
      show PadicInt.toZMod (PowerSeries.constantCoeff d.b3) = 1 from hb3_mod,
      hu1_mod, hu0_mod, hB2m, hB0m]
    decide
  -- Match `step2_W_U (w_at r hr)` with `rootsToChartU (eval3 d.u1 r) (eval3 d.u0 r)`
  have hstep2_eq : ∀ (r : Z3) (hr : ‖r‖ < 1),
      step2_W_U (w_at r hr) = rootsToChartU (eval3 d.u1 r) (eval3 d.u0 r)
        (by rw [toZMod_eval3 _ hr, hu1_mod]) (by rw [toZMod_eval3 _ hr, hu0_mod]) := by
    intro r hr
    rcases hw_eq r hr with ⟨hw1r, hw0r, hv1r, hv0r⟩
    set wr := w_at r hr
    have hW1r_ne : PadicInt.toZMod (1 + wr.w₁ + wr.w₀) ≠ 0 := by
      simp only [map_add, map_one, wr.hw₁, wr.hw₀]; decide
    have hW2r_ne : PadicInt.toZMod (inv2Z3 ^ 2 + inv2Z3 * wr.w₁ + wr.w₀) ≠ 0 := by
      simp only [map_add, map_mul, map_pow, toZMod_inv2Z3, wr.hw₁, wr.hw₀]; decide
    have hinvW1_r : eval3 invW1 r = invUnitZ3 hW1r_ne := by
      have he : eval3 (1 + W₁ + W₀) r = 1 + wr.w₁ + wr.w₀ := by
        rw [eval3_add _ _ hr, eval3_add _ _ hr, eval3_one, hw1r, hw0r]
      exact eval3_invUnitPS_eq hW1_ne hr he hW1r_ne
    have hinvW2_r : eval3 invW2 r = invUnitZ3 hW2r_ne := by
      have he : eval3 (inv2PS ^ 2 + inv2PS * W₁ + W₀) r =
          inv2Z3 ^ 2 + inv2Z3 * wr.w₁ + wr.w₀ := by
        rw [eval3_add _ _ hr, eval3_add _ _ hr, eval3_pow _ 2 hr, eval3_mul _ _ hr, eval3_C,
          hw1r, hw0r]
      exact eval3_invUnitPS_eq hW2_ne hr he hW2r_ne
    have hb3r_eval : eval3 d0.b3 r =
        (mkStep2 wr.w₁ wr.w₀ wr.v₁ wr.v₀ inv2Z3 (invUnitZ3 hW1r_ne) (invUnitZ3 hW2r_ne) 0).b3 := by
      have hC : eval3Hom hr (PowerSeries.C inv2Z3) = inv2Z3 := eval3_C inv2Z3 r
      simp only [d0, mkStep2, inv2PS, eval3_eq_hom _ hr, map_sub, map_add, map_mul, map_neg,
        map_one, map_ofNat, hC]
      change 2 * (-(1 + eval3 V₁ r + eval3 V₀ r) * eval3 invW1 r -
          -(1 + inv2Z3 * eval3 V₁ r + eval3 V₀ r) * eval3 invW2 r) = _
      rw [hv1r, hv0r, hinvW1_r, hinvW2_r]
    have hb3r_ne : PadicInt.toZMod
        (mkStep2 wr.w₁ wr.w₀ wr.v₁ wr.v₀ inv2Z3 (invUnitZ3 hW1r_ne) (invUnitZ3 hW2r_ne) 0).b3 ≠ 0 := by
      rw [← hb3r_eval, toZMod_eval3 _ hr]; exact hb3_ne
    have hinvB3_r : eval3 invB3 r = invUnitZ3 hb3r_ne :=
      eval3_invUnitPS_eq hb3_ne hr hb3r_eval hb3r_ne
    have hevd := eval3_mkStep2 W₁ W₀ V₁ V₀ invW1 invW2 invB3 hr
    rw [← hw1r, ← hw0r, ← hv1r, ← hv0r, hinvW1_r, hinvW2_r, hinvB3_r] at hevd
    apply ChartU.ext
    · unfold step2_W_U rootsToChartU
      dsimp only
      rw [hevd.1, hevd.2]
    · unfold step2_W_U rootsToChartU
      dsimp only
      rw [hevd.1, hevd.2]
  have hlogU := chartU_roots_log_eq d.u1 d.u0 d.vu1 d.vu0 hu1_mod hu0_mod hvu1_mod hvu0_mod
    hspec.2.2.2.2.2 hq
  -- Rewrite the LHS of `hlogU` using `hstep2_eq`
  have h0_eq : step2_W_U (w_at 0 (by simp)) =
      rootsToChartU (PowerSeries.constantCoeff d.u1) (PowerSeries.constantCoeff d.u0)
        hu1_mod hu0_mod := by
    rw [hstep2_eq 0 (by simp)]
    apply ChartU.ext <;> simp [rootsToChartU, eval3_at_zero]
  rw [hstep2_eq q hq, h0_eq, hlogU.1, hlogU.2]
  -- Apply `abel_const_factor` to `(W, U)` with fixed factor `E₀ = (X - 1)(X - inv2Z3)`
  set B : Polynomial (PowerSeries Z3) := Polynomial.C d.b3 * Polynomial.X ^ 3 +
    Polynomial.C d.B2 * Polynomial.X ^ 2 + Polynomial.C d.B1 * Polynomial.X + Polynomial.C d.B0
  set E0_Z : Polynomial Z3 := (Polynomial.X - 1) * (Polynomial.X - Polynomial.C inv2Z3)
  have hE0_map : E0_Z.map PowerSeries.C =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C inv2PS) := by
    simp [E0_Z, inv2PS, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_C]
  have hE0_ne : E0_Z.map PowerSeries.C ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval 0) h0
    rw [hE0_map] at he
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_zero, zero_sub, neg_mul, neg_neg, one_mul] at he
    rw [he, mul_zero] at h2PS
    exact zero_ne_one h2PS
  have hB_const : ∃ Q : Polynomial (PowerSeries Z3), Q.degree ≤ 1 ∧
      B - ((-1 : Polynomial Z3)).map PowerSeries.C = Q * E0_Z.map PowerSeries.C := by
    have h12_ne : PadicInt.toZMod (PowerSeries.constantCoeff ((1 : PowerSeries Z3) - inv2PS)) ≠ 0 := by
      simp only [inv2PS, map_sub, map_one, PowerSeries.constantCoeff_C, toZMod_inv2Z3]; decide
    have hB1 : B.eval 1 = -1 := hspec.2.1
    have hB2 : B.eval inv2PS = -1 := hspec.2.2.1
    have hdvdE : ((Polynomial.X - Polynomial.C (1 : PowerSeries Z3)) *
        (Polynomial.X - Polynomial.C inv2PS)) ∣ (B - ((-1 : Polynomial Z3)).map PowerSeries.C) := by
      apply poly_dvd_of_two_roots_unit _ 1 inv2PS (invUnitPS h12_ne) (mul_invUnitPS h12_ne)
      · rw [Polynomial.eval_sub, Polynomial.map_neg, Polynomial.map_one, Polynomial.eval_neg,
          Polynomial.eval_one, hB1, sub_self]
      · rw [Polynomial.eval_sub, Polynomial.map_neg, Polynomial.map_one, Polynomial.eval_neg,
          Polynomial.eval_one, hB2, sub_self]
    rw [map_one, ← hE0_map] at hdvdE
    obtain ⟨Q, hQ⟩ := hdvdE
    refine ⟨Q, ?_, by rw [hQ, mul_comm]⟩
    have hBdeg : (B - ((-1 : Polynomial Z3)).map PowerSeries.C).degree ≤ 3 := by
      refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.degree_add_le _ _).trans (max_le ?_ (Polynomial.degree_C_le.trans (by decide)))
        refine (Polynomial.degree_add_le _ _).trans (max_le ?_
          ((Polynomial.degree_C_mul_X_le _).trans (by decide)))
        refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans le_rfl
        · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans (by decide)
      · rw [Polynomial.map_neg, Polynomial.map_one, Polynomial.degree_neg, Polynomial.degree_one]
        decide
    have hE0deg : (E0_Z.map PowerSeries.C).degree = 2 := by
      rw [hE0_map, Polynomial.degree_mul, Polynomial.degree_X_sub_C,
        show (1 : Polynomial (PowerSeries Z3)) = Polynomial.C 1 from (map_one _).symm,
        Polynomial.degree_X_sub_C]
      rfl
    exact degree_quot_le_one_of_deg_le_three hBdeg hE0deg (by rw [hQ, mul_comm])
  obtain ⟨Q_B, hQB_deg, hQB_eq⟩ := hB_const
  have hres_W_ne : quadRes W₁ W₀ V₁ V₀ ≠ 0 := fun h0 =>
    hres_ne (by rw [h0, map_zero, map_zero])
  have hres_U_mod : PadicInt.toZMod (PowerSeries.constantCoeff (quadRes d.u1 d.u0 d.vu1 d.vu0)) = 1 := by
    simp only [quadRes, map_sub, map_add, map_mul, map_pow, hu1_mod, hu0_mod, hvu1_mod, hvu0_mod]
    decide
  have hres_U_ne_mod : PadicInt.toZMod (PowerSeries.constantCoeff (quadRes d.u1 d.u0 d.vu1 d.vu0)) ≠ 0 := by
    rw [hres_U_mod]; decide
  have hres_U_ne : quadRes d.u1 d.u0 (-d.vu1) (-d.vu0) ≠ 0 := by
    have hqeq : quadRes d.u1 d.u0 (-d.vu1) (-d.vu0) = quadRes d.u1 d.u0 d.vu1 d.vu0 := by
      simp only [quadRes]; ring
    rw [hqeq]
    intro h0
    exact hres_U_ne_mod (by rw [h0, map_zero, map_zero])
  have hc_ne : d.b3 ^ 2 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun G => PadicInt.toZMod (PowerSeries.constantCoeff G)) h0
    rw [map_pow, map_pow, show PadicInt.toZMod (PowerSeries.constantCoeff d.b3) = 1 from hb3_mod,
      map_zero, map_zero] at h1
    exact (by decide : (1 : ZMod 3) ^ 2 ≠ 0) h1
  have hWU_res_ne : PadicInt.toZMod (PowerSeries.constantCoeff
      (quadRes d.u1 d.u0 (W₁ - d.u1) (W₀ - d.u0))) ≠ 0 := by
    simp only [quadRes, map_sub, map_add, map_mul, map_pow, hu1_mod, hu0_mod, hW₁, hW₀]; decide
  have hcop := quad_coprime_of_res_unit W₁ W₀ d.u1 d.u0 (invUnitPS hWU_res_ne)
    (mul_invUnitPS hWU_res_ne)
  have hA3 : (Polynomial.X ^ 2 + Polynomial.C d.u1 * Polynomial.X + Polynomial.C d.u0) ∣
      B - (Polynomial.C (-d.vu1) * Polynomial.X + Polynomial.C (-d.vu0)) := by
    obtain ⟨K, hK⟩ := hspec.2.2.2.2.1
    refine ⟨-K, ?_⟩
    simp only [map_neg]
    linear_combination -hK
  have hfac : B ^ 2 - fCurvePoly (PowerSeries Z3) =
      Polynomial.C (d.b3 ^ 2) *
        (Polynomial.X ^ 2 + Polynomial.C W₁ * Polynomial.X + Polynomial.C W₀) *
        (Polynomial.X ^ 2 + Polynomial.C d.u1 * Polynomial.X + Polynomial.C d.u0) *
        E0_Z.map PowerSeries.C := by
    have h := hspec.2.2.2.1
    rw [hE0_map]
    linear_combination h
  have habel := abel_const_factor hc_ne hres_W_ne hres_U_ne hE0_ne hQB_deg hQB_eq hcop
    hspec.1 hA3 hfac
  have hqneg : quadRes d.u1 d.u0 (-d.vu1) (-d.vu0) = quadRes d.u1 d.u0 d.vu1 d.vu0 := by
    simp only [quadRes]; ring
  have ho0neg : omega0Num (PowerSeries.derivative d.u1) (PowerSeries.derivative d.u0) (-d.vu1) (-d.vu0) =
      -omega0Num (PowerSeries.derivative d.u1) (PowerSeries.derivative d.u0) d.vu1 d.vu0 := by
    simp only [omega0Num]; ring
  have ho1neg : omega1Num d.u1 d.u0 (PowerSeries.derivative d.u1) (PowerSeries.derivative d.u0)
      (-d.vu1) (-d.vu0) =
      -omega1Num d.u1 d.u0 (PowerSeries.derivative d.u1) (PowerSeries.derivative d.u0) d.vu1 d.vu0 := by
    simp only [omega1Num]; ring
  rw [hqneg, ho0neg, ho1neg] at habel
  constructor
  · apply congrArg (fun F => intEval3 F q)
    have h0eq : omega0Num (PowerSeries.derivative d.u1) (PowerSeries.derivative d.u0) d.vu1 d.vu0 *
        invUnitPS hres_U_ne_mod =
        omega0Num (PowerSeries.derivative W₁) (PowerSeries.derivative W₀) V₁ V₀ *
          invUnitPS hres_ne := by
      have hmul : omega0Num (PowerSeries.derivative W₁) (PowerSeries.derivative W₀) V₁ V₀ *
            quadRes d.u1 d.u0 d.vu1 d.vu0 =
          omega0Num (PowerSeries.derivative d.u1) (PowerSeries.derivative d.u0) d.vu1 d.vu0 *
            quadRes W₁ W₀ V₁ V₀ := by
        linear_combination habel.1
      calc omega0Num (PowerSeries.derivative d.u1) (PowerSeries.derivative d.u0) d.vu1 d.vu0 *
            invUnitPS hres_U_ne_mod
          = (omega0Num (PowerSeries.derivative d.u1) (PowerSeries.derivative d.u0) d.vu1 d.vu0 *
              quadRes W₁ W₀ V₁ V₀) * invUnitPS hres_ne * invUnitPS hres_U_ne_mod := by
            have := mul_invUnitPS hres_ne
            linear_combination -omega0Num (PowerSeries.derivative d.u1)
              (PowerSeries.derivative d.u0) d.vu1 d.vu0 * invUnitPS hres_U_ne_mod * this
        _ = (omega0Num (PowerSeries.derivative W₁) (PowerSeries.derivative W₀) V₁ V₀ *
              quadRes d.u1 d.u0 d.vu1 d.vu0) * invUnitPS hres_ne * invUnitPS hres_U_ne_mod := by
            rw [← hmul]
        _ = omega0Num (PowerSeries.derivative W₁) (PowerSeries.derivative W₀) V₁ V₀ *
              invUnitPS hres_ne := by
            have := mul_invUnitPS hres_U_ne_mod
            linear_combination omega0Num (PowerSeries.derivative W₁)
              (PowerSeries.derivative W₀) V₁ V₀ * invUnitPS hres_ne * this
    rw [mul_assoc, h0eq, ← mul_assoc]
  · apply congrArg (fun F => intEval3 F q)
    have h1eq : omega1Num d.u1 d.u0 (PowerSeries.derivative d.u1) (PowerSeries.derivative d.u0)
          d.vu1 d.vu0 * invUnitPS hres_U_ne_mod =
        omega1Num W₁ W₀ (PowerSeries.derivative W₁) (PowerSeries.derivative W₀) V₁ V₀ *
          invUnitPS hres_ne := by
      have hmul : omega1Num W₁ W₀ (PowerSeries.derivative W₁) (PowerSeries.derivative W₀) V₁ V₀ *
            quadRes d.u1 d.u0 d.vu1 d.vu0 =
          omega1Num d.u1 d.u0 (PowerSeries.derivative d.u1) (PowerSeries.derivative d.u0)
            d.vu1 d.vu0 * quadRes W₁ W₀ V₁ V₀ := by
        linear_combination habel.2
      calc omega1Num d.u1 d.u0 (PowerSeries.derivative d.u1) (PowerSeries.derivative d.u0)
              d.vu1 d.vu0 * invUnitPS hres_U_ne_mod
          = (omega1Num d.u1 d.u0 (PowerSeries.derivative d.u1) (PowerSeries.derivative d.u0)
              d.vu1 d.vu0 * quadRes W₁ W₀ V₁ V₀) * invUnitPS hres_ne * invUnitPS hres_U_ne_mod := by
            have := mul_invUnitPS hres_ne
            linear_combination -omega1Num d.u1 d.u0 (PowerSeries.derivative d.u1)
              (PowerSeries.derivative d.u0) d.vu1 d.vu0 * invUnitPS hres_U_ne_mod * this
        _ = (omega1Num W₁ W₀ (PowerSeries.derivative W₁) (PowerSeries.derivative W₀) V₁ V₀ *
              quadRes d.u1 d.u0 d.vu1 d.vu0) * invUnitPS hres_ne * invUnitPS hres_U_ne_mod := by
            rw [← hmul]
        _ = omega1Num W₁ W₀ (PowerSeries.derivative W₁) (PowerSeries.derivative W₀) V₁ V₀ *
              invUnitPS hres_ne := by
            have := mul_invUnitPS hres_U_ne_mod
            linear_combination omega1Num W₁ W₀ (PowerSeries.derivative W₁)
              (PowerSeries.derivative W₀) V₁ V₀ * invUnitPS hres_ne * this
    rw [mul_assoc, h1eq, ← mul_assoc]

/-! ### Section 3: Additivity of `log0` and `log1` on `ChartU` -/

lemma eval3_mkStep1
    (u₁ v₁ u₂ v₂ y₁u y₂u m₁ m₂ invDet invA3 : PowerSeries Z3)
    {q : Z3} (hq : ‖q‖ < 1) :
    let d := mkStep1 u₁ v₁ u₂ v₂ y₁u y₂u m₁ m₂ invDet invA3
    let dq := mkStep1 (eval3 u₁ q) (eval3 v₁ q) (eval3 u₂ q) (eval3 v₂ q)
      (eval3 y₁u q) (eval3 y₂u q) (eval3 m₁ q) (eval3 m₂ q) (eval3 invDet q) (eval3 invA3 q)
    eval3 d.w1 q = dq.w1 ∧ eval3 d.w0 q = dq.w0 ∧
    eval3 d.v1 q = dq.v1 ∧ eval3 d.v0 q = dq.v0 := by
  intro d dq
  have ha3 : eval3 d.a3 q = dq.a3 := by
    simp only [d, dq, mkStep1, eval3_eq_hom _ hq, map_sub, map_add, map_mul, map_neg]
  have hA2 : eval3 d.A2 q = dq.A2 := by
    simp only [d, dq, mkStep1, eval3_eq_hom _ hq, map_sub, map_add, map_mul, map_neg]
  have hA1 : eval3 d.A1 q = dq.A1 := by
    simp only [d, dq, mkStep1, eval3_eq_hom _ hq, map_sub, map_add, map_mul, map_neg]
  have hA0 : eval3 d.A0 q = dq.A0 := by
    simp only [d, dq, mkStep1, eval3_eq_hom _ hq, map_sub, map_add, map_mul, map_neg]
  have hw1 : eval3 d.w1 q = dq.w1 := by
    simp only [d, dq, mkStep1, eval3_eq_hom _ hq, map_sub, map_add, map_mul, map_neg, map_pow,
      map_ofNat]
  have hw0 : eval3 d.w0 q = dq.w0 := by
    simp only [d, dq, mkStep1, eval3_eq_hom _ hq, map_sub, map_add, map_mul, map_neg, map_pow,
      map_ofNat]
  refine ⟨hw1, hw0, ?_, ?_⟩
  · simp only [Step1Data.v1, eval3_eq_hom _ hq, map_sub, map_add, map_mul, map_neg, map_pow]
    change -(eval3 d.a3 q * (eval3 d.w1 q ^ 2 - eval3 d.w0 q) -
      eval3 d.A2 q * eval3 d.w1 q + eval3 d.A1 q) = _
    rw [ha3, hA2, hA1, hw1, hw0]
  · simp only [Step1Data.v0, eval3_eq_hom _ hq, map_sub, map_add, map_mul, map_neg]
    change -(eval3 d.a3 q * eval3 d.w1 q * eval3 d.w0 q -
      eval3 d.A2 q * eval3 d.w0 q + eval3 d.A0 q) = _
    rw [ha3, hA2, hA0, hw1, hw0]

/-- Main additivity theorem on Chart `U`: `log0 (addU p q) = log0 p + log0 q` and
    `log1 (addU p q) = log1 p + log1 q`. -/
theorem log_addU (p q : ChartU) :
    log0 (addU p q) = log0 p + log0 q ∧ log1 (addU p q) = log1 p + log1 q := by
  have hp1_lt : ‖p.z₁ - 1‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, p.hz₁, map_one, sub_self]
  have hp2_lt : ‖p.z₂ - inv2Z3‖ < 1 := by
    rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, p.hz₂, toZMod_inv2Z3, sub_self]
  obtain ⟨c₁, hc₁⟩ := dvd_three_of_norm_lt_one hp1_lt
  obtain ⟨c₂, hc₂⟩ := dvd_three_of_norm_lt_one hp2_lt
  -- Parameterize the line from `E0U` (at `S = 0`) to `p` (at `S = 3`)
  set Z₁ : PowerSeries Z3 := 1 + PowerSeries.C c₁ * PowerSeries.X
  set Z₂ : PowerSeries Z3 := PowerSeries.C inv2Z3 + PowerSeries.C c₂ * PowerSeries.X
  have hZ₁_mod : PadicInt.toZMod (PowerSeries.constantCoeff Z₁) = 1 := by
    simp [Z₁]
  have hZ₂_mod : PadicInt.toZMod (PowerSeries.constantCoeff Z₂) = 2 := by
    simp [Z₂, toZMod_inv2Z3]
  have h3_lt : ‖(3 : Z3)‖ < 1 := by rw [norm_three_Z3]; norm_num
  have hZ₁_3 : eval3 Z₁ 3 = p.z₁ := by
    simp only [Z₁, eval3_add _ _ h3_lt, eval3_one, eval3_mul _ _ h3_lt, eval3_C, eval3_X]
    linear_combination -hc₁
  have hZ₂_3 : eval3 Z₂ 3 = p.z₂ := by
    simp only [Z₂, eval3_add _ _ h3_lt, eval3_C, eval3_mul _ _ h3_lt, eval3_X]
    linear_combination -hc₂
  have hG1 : ‖PowerSeries.constantCoeff (Z₁ - 1)‖ < 1 := by
    simp only [norm_lt_one_iff_toZMod_eq_zero, map_sub, map_one, hZ₁_mod, sub_self]
  have hG2 : ‖PowerSeries.constantCoeff (Z₂ - PowerSeries.C inv2Z3)‖ < 1 := by
    simp only [norm_lt_one_iff_toZMod_eq_zero, map_sub, PowerSeries.constantCoeff_C, hZ₂_mod,
      toZMod_inv2Z3, sub_self]
  set Y₁ : PowerSeries Z3 := subst3 y1Series (Z₁ - 1)
  set Y₂ : PowerSeries Z3 := subst3 y2Series (Z₂ - PowerSeries.C inv2Z3)
  set Q₁C : PowerSeries Z3 := PowerSeries.C q.z₁
  set Q₂C : PowerSeries Z3 := PowerSeries.C q.z₂
  have hZq1 : ‖PowerSeries.constantCoeff (Z₁ - Q₁C)‖ < 1 := by
    simp only [norm_lt_one_iff_toZMod_eq_zero, map_sub, Q₁C, PowerSeries.constantCoeff_C,
      hZ₁_mod, q.hz₁, sub_self]
  have hZq2 : ‖PowerSeries.constantCoeff (Z₂ - Q₂C)‖ < 1 := by
    simp only [norm_lt_one_iff_toZMod_eq_zero, map_sub, Q₂C, PowerSeries.constantCoeff_C,
      hZ₂_mod, q.hz₂, sub_self]
  set M₁ : PowerSeries Z3 := subst3 (divX (shift3 y1Series (q.z₁ - 1))) (Z₁ - Q₁C)
  set M₂ : PowerSeries Z3 := subst3 (divX (shift3 y2Series (q.z₂ - inv2Z3))) (Z₂ - Q₂C)
  have hM₁_eval : ∀ (r : Z3) (hr : ‖r‖ < 1),
      eval3 M₁ r = divDiffZ3 y1Series (eval3 Z₁ r - 1) (q.z₁ - 1) := by
    intro r hr
    unfold M₁ divDiffZ3
    rw [eval3_subst3 _ _ hZq1 hr, eval3_sub _ _ hr, eval3_C]
    congr 1; ring
  have hM₂_eval : ∀ (r : Z3) (hr : ‖r‖ < 1),
      eval3 M₂ r = divDiffZ3 y2Series (eval3 Z₂ r - inv2Z3) (q.z₂ - inv2Z3) := by
    intro r hr
    unfold M₂ divDiffZ3
    rw [eval3_subst3 _ _ hZq2 hr, eval3_sub _ _ hr, eval3_C]
    congr 1; ring
  have hY₁_eval : ∀ (r : Z3) (hr : ‖r‖ < 1), eval3 Y₁ r = y1Branch (eval3 Z₁ r) := by
    intro r hr
    unfold Y₁ y1Branch
    rw [eval3_subst3 _ _ hG1 hr, eval3_sub _ _ hr, eval3_one]
  have hY₂_eval : ∀ (r : Z3) (hr : ‖r‖ < 1), eval3 Y₂ r = y2Branch (eval3 Z₂ r) := by
    intro r hr
    unfold Y₂ y2Branch
    rw [eval3_subst3 _ _ hG2 hr, eval3_sub _ _ hr, eval3_C]
  have hM₁_mod : PadicInt.toZMod (PowerSeries.constantCoeff M₁) = 2 := by
    rw [← eval3_at_zero, hM₁_eval 0 (by simp), eval3_at_zero]
    have h0 : PowerSeries.constantCoeff Z₁ = (1 : Z3) := by simp [Z₁]
    rw [h0]
    exact (step1_mod3_units E0U q).2.1
  have hM₂_mod : PadicInt.toZMod (PowerSeries.constantCoeff M₂) = 0 := by
    rw [← eval3_at_zero, hM₂_eval 0 (by simp), eval3_at_zero]
    have h0 : PowerSeries.constantCoeff Z₂ = inv2Z3 := by simp [Z₂]
    rw [h0]
    exact (step1_mod3_units E0U q).2.2
  have hY₁_mod : PadicInt.toZMod (PowerSeries.constantCoeff Y₁) = 1 := by
    rw [← eval3_at_zero, hY₁_eval 0 (by simp), eval3_at_zero]
    exact toZMod_y1Branch hZ₁_mod
  have hY₂_mod : PadicInt.toZMod (PowerSeries.constantCoeff Y₂) = 1 := by
    rw [← eval3_at_zero, hY₂_eval 0 (by simp), eval3_at_zero]
    exact toZMod_y2Branch hZ₂_mod
  have hM₁_diff : (Z₁ - Q₁C) * M₁ = Y₁ - PowerSeries.C (y1Branch q.z₁) := by
    refine eq_of_eval3_eq fun r hr => ?_
    rw [eval3_mul _ _ hr, eval3_sub _ _ hr, eval3_sub _ _ hr, eval3_C, eval3_C,
      hM₁_eval r hr, hY₁_eval r hr]
    have hz1 : ‖eval3 Z₁ r - 1‖ < 1 := by
      rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, toZMod_eval3 _ hr, hZ₁_mod, map_one, sub_self]
    have hq1 : ‖q.z₁ - 1‖ < 1 := by
      rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, q.hz₁, map_one, sub_self]
    have hspec := divDiffZ3_spec y1Series hz1 hq1
    simpa [y1Branch] using hspec
  have hM₂_diff : (Z₂ - Q₂C) * M₂ = Y₂ - PowerSeries.C (y2Branch q.z₂) := by
    refine eq_of_eval3_eq fun r hr => ?_
    rw [eval3_mul _ _ hr, eval3_sub _ _ hr, eval3_sub _ _ hr, eval3_C, eval3_C,
      hM₂_eval r hr, hY₂_eval r hr]
    have hz2 : ‖eval3 Z₂ r - inv2Z3‖ < 1 := by
      rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, toZMod_eval3 _ hr, hZ₂_mod,
        toZMod_inv2Z3, sub_self]
    have hq2 : ‖q.z₂ - inv2Z3‖ < 1 := by
      rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, q.hz₂, toZMod_inv2Z3, sub_self]
    have hspec := divDiffZ3_spec y2Series hz2 hq2
    simpa [y2Branch] using hspec
  have hM₁_fdiff : (Y₁ + PowerSeries.C (y1Branch q.z₁)) * M₁ =
      -16 * (Z₁ ^ 4 + Z₁ ^ 3 * Q₁C + Z₁ ^ 2 * Q₁C ^ 2 + Z₁ * Q₁C ^ 3 + Q₁C ^ 4)
      + 48 * (Z₁ ^ 3 + Z₁ ^ 2 * Q₁C + Z₁ * Q₁C ^ 2 + Q₁C ^ 3)
      - 48 * (Z₁ ^ 2 + Z₁ * Q₁C + Q₁C ^ 2)
      + 16 * (Z₁ + Q₁C) + 1 := by
    refine eq_of_eval3_eq fun r hr => ?_
    have hz1 : PadicInt.toZMod (eval3 Z₁ r) = 1 := by rw [toZMod_eval3 _ hr, hZ₁_mod]
    have hCq1 : eval3Hom hr Q₁C = q.z₁ := eval3_C q.z₁ r
    have hCy1 : eval3Hom hr (PowerSeries.C (y1Branch q.z₁)) = y1Branch q.z₁ := eval3_C _ r
    simp only [eval3_eq_hom _ hr, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
      map_ofNat, hCq1, hCy1]
    change (eval3 Y₁ r + y1Branch q.z₁) * eval3 M₁ r = _
    rw [hY₁_eval r hr, hM₁_eval r hr]
    exact divDiffZ3_f1_eq (eval3 Z₁ r) q.z₁ hz1 q.hz₁
  have hM₂_fdiff : (Y₂ + PowerSeries.C (y2Branch q.z₂)) * M₂ =
      -16 * (Z₂ ^ 4 + Z₂ ^ 3 * Q₂C + Z₂ ^ 2 * Q₂C ^ 2 + Z₂ * Q₂C ^ 3 + Q₂C ^ 4)
      + 48 * (Z₂ ^ 3 + Z₂ ^ 2 * Q₂C + Z₂ * Q₂C ^ 2 + Q₂C ^ 3)
      - 48 * (Z₂ ^ 2 + Z₂ * Q₂C + Q₂C ^ 2)
      + 16 * (Z₂ + Q₂C) + 1 := by
    refine eq_of_eval3_eq fun r hr => ?_
    have hz2 : PadicInt.toZMod (eval3 Z₂ r) = 2 := by rw [toZMod_eval3 _ hr, hZ₂_mod]
    have hCq2 : eval3Hom hr Q₂C = q.z₂ := eval3_C q.z₂ r
    have hCy2 : eval3Hom hr (PowerSeries.C (y2Branch q.z₂)) = y2Branch q.z₂ := eval3_C _ r
    simp only [eval3_eq_hom _ hr, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
      map_ofNat, hCq2, hCy2]
    change (eval3 Y₂ r + y2Branch q.z₂) * eval3 M₂ r = _
    rw [hY₂_eval r hr, hM₂_eval r hr]
    exact divDiffZ3_f2_eq (eval3 Z₂ r) q.z₂ hz2 q.hz₂
  set det := quadRes (-(Z₂ + Q₂C)) (Z₂ * Q₂C)
    (-(Z₁ + Q₁C) - -(Z₂ + Q₂C)) (Z₁ * Q₁C - Z₂ * Q₂C)
  have hdet_mod : PadicInt.toZMod (PowerSeries.constantCoeff det) = 1 := by
    simp only [det, quadRes, Q₁C, Q₂C, map_sub, map_add, map_mul, map_neg, map_pow,
      PowerSeries.constantCoeff_C, hZ₁_mod, hZ₂_mod, q.hz₁, q.hz₂]
    decide
  have hdet_ne : PadicInt.toZMod (PowerSeries.constantCoeff det) ≠ 0 := by rw [hdet_mod]; decide
  set invDet := invUnitPS hdet_ne
  have hinvD : PadicInt.toZMod (PowerSeries.constantCoeff invDet) = 1 :=
    toZMod_constantCoeff_invUnitPS_of_eq_one hdet_mod hdet_ne
  set d10 := mkStep1 Z₁ Q₁C Z₂ Q₂C Y₁ Y₂ M₁ M₂ invDet 0
  have ha3_mod : PadicInt.toZMod (PowerSeries.constantCoeff d10.a3) = 2 := by
    simp only [d10, mkStep1, Q₁C, Q₂C, map_mul, map_sub, map_add, map_neg,
      PowerSeries.constantCoeff_C, hZ₁_mod, hZ₂_mod, q.hz₁, q.hz₂, hY₁_mod, hY₂_mod,
      hM₁_mod, hM₂_mod, hinvD]
    decide
  have ha3_ne : PadicInt.toZMod (PowerSeries.constantCoeff d10.a3) ≠ 0 := by rw [ha3_mod]; decide
  set invA3 := invUnitPS ha3_ne
  have hinvA : PadicInt.toZMod (PowerSeries.constantCoeff invA3) = 2 :=
    toZMod_constantCoeff_invUnitPS_of_eq_two ha3_mod ha3_ne
  set d1 := mkStep1 Z₁ Q₁C Z₂ Q₂C Y₁ Y₂ M₁ M₂ invDet invA3
  have hspec1 := mkStep1_spec Z₁ Q₁C Z₂ Q₂C Y₁ Y₂ M₁ M₂ invDet invA3
    (mul_invUnitPS hdet_ne) (mul_invUnitPS ha3_ne)
    (branch_quad_dvd_f_sub_L_sq Z₁ Q₁C Y₁ (PowerSeries.C (y1Branch q.z₁)) M₁
      (subst3_y1_sq hZ₁_mod) hM₁_diff hM₁_fdiff)
    (branch_quad_dvd_f_sub_L_sq Z₂ Q₂C Y₂ (PowerSeries.C (y2Branch q.z₂)) M₂
      (subst3_y2_sq hZ₂_mod) hM₂_diff hM₂_fdiff)
  have hw1_mod : PadicInt.toZMod (PowerSeries.constantCoeff d1.w1) = 0 := by
    simp only [d1, mkStep1, Q₁C, Q₂C, map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat,
      PowerSeries.constantCoeff_C, hZ₁_mod, hZ₂_mod, q.hz₁, q.hz₂, hY₁_mod, hY₂_mod,
      hM₁_mod, hM₂_mod, hinvD, hinvA]
    decide
  have hw0_mod : PadicInt.toZMod (PowerSeries.constantCoeff d1.w0) = 1 := by
    simp only [d1, mkStep1, Q₁C, Q₂C, map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat,
      PowerSeries.constantCoeff_C, hZ₁_mod, hZ₂_mod, q.hz₁, q.hz₂, hY₁_mod, hY₂_mod,
      hM₁_mod, hM₂_mod, hinvD, hinvA]
    decide
  have hv1_mod : PadicInt.toZMod (PowerSeries.constantCoeff d1.v1) = 1 := by
    simp only [Step1Data.v1, d1, mkStep1, Q₁C, Q₂C, map_sub, map_add, map_mul, map_neg, map_pow,
      map_ofNat, PowerSeries.constantCoeff_C, hZ₁_mod, hZ₂_mod, q.hz₁, q.hz₂, hY₁_mod, hY₂_mod,
      hM₁_mod, hM₂_mod, hinvD, hinvA]
    decide
  have hv0_mod : PadicInt.toZMod (PowerSeries.constantCoeff d1.v0) = 0 := by
    simp only [Step1Data.v0, d1, mkStep1, Q₁C, Q₂C, map_sub, map_add, map_mul, map_neg, map_pow,
      map_ofNat, PowerSeries.constantCoeff_C, hZ₁_mod, hZ₂_mod, q.hz₁, q.hz₂, hY₁_mod, hY₂_mod,
      hM₁_mod, hM₂_mod, hinvD, hinvA]
    decide
  -- Build the family `p_at r hr` and show `step1_U_U (p_at r hr) q` matches `eval3 d1 r`
  let p_at : ∀ r : Z3, ‖r‖ < 1 → ChartU := fun r hr =>
    { z₁ := eval3 Z₁ r
      z₂ := eval3 Z₂ r
      hz₁ := by rw [toZMod_eval3 _ hr, hZ₁_mod]
      hz₂ := by rw [toZMod_eval3 _ hr, hZ₂_mod] }
  let w_at : ∀ r : Z3, ‖r‖ < 1 → ChartW := fun r hr => step1_U_U (p_at r hr) q
  have hw_eq : ∀ (r : Z3) (hr : ‖r‖ < 1),
      (w_at r hr).w₁ = eval3 d1.w1 r ∧ (w_at r hr).w₀ = eval3 d1.w0 r ∧
      (w_at r hr).v₁ = eval3 d1.v1 r ∧ (w_at r hr).v₀ = eval3 d1.v0 r := by
    intro r hr
    set pr := p_at r hr
    have hdetr_eval : eval3 det r =
        quadRes (-(pr.z₂ + q.z₂)) (pr.z₂ * q.z₂)
          (-(pr.z₁ + q.z₁) - -(pr.z₂ + q.z₂)) (pr.z₁ * q.z₁ - pr.z₂ * q.z₂) := by
      have hCq1 : eval3Hom hr Q₁C = q.z₁ := eval3_C q.z₁ r
      have hCq2 : eval3Hom hr Q₂C = q.z₂ := eval3_C q.z₂ r
      simp only [det, quadRes, pr, p_at, eval3_eq_hom _ hr, map_sub, map_add, map_mul, map_neg,
        map_pow, hCq1, hCq2]
    have hdetr_ne : PadicInt.toZMod (quadRes (-(pr.z₂ + q.z₂)) (pr.z₂ * q.z₂)
        (-(pr.z₁ + q.z₁) - -(pr.z₂ + q.z₂)) (pr.z₁ * q.z₁ - pr.z₂ * q.z₂)) ≠ 0 := by
      rw [(step1_mod3_units pr q).1]; decide
    have hinvD_r : eval3 invDet r = invUnitZ3 hdetr_ne :=
      eval3_invUnitPS_eq hdet_ne hr hdetr_eval hdetr_ne
    have ha3r_eval : eval3 d10.a3 r =
        (mkStep1 pr.z₁ q.z₁ pr.z₂ q.z₂ (y1Branch pr.z₁) (y2Branch pr.z₂)
          (divDiffZ3 y1Series (pr.z₁ - 1) (q.z₁ - 1))
          (divDiffZ3 y2Series (pr.z₂ - inv2Z3) (q.z₂ - inv2Z3)) (invUnitZ3 hdetr_ne) 0).a3 := by
      have hCq1 : eval3Hom hr Q₁C = q.z₁ := eval3_C q.z₁ r
      have hCq2 : eval3Hom hr Q₂C = q.z₂ := eval3_C q.z₂ r
      have hY1' : eval3Hom hr Y₁ = y1Branch pr.z₁ := hY₁_eval r hr
      have hY2' : eval3Hom hr Y₂ = y2Branch pr.z₂ := hY₂_eval r hr
      have hM1' : eval3Hom hr M₁ = divDiffZ3 y1Series (pr.z₁ - 1) (q.z₁ - 1) := hM₁_eval r hr
      have hM2' : eval3Hom hr M₂ = divDiffZ3 y2Series (pr.z₂ - inv2Z3) (q.z₂ - inv2Z3) := hM₂_eval r hr
      have hD' : eval3Hom hr invDet = invUnitZ3 hdetr_ne := hinvD_r
      simp only [d10, mkStep1, pr, p_at, eval3_eq_hom _ hr, map_sub, map_add, map_mul, map_neg,
        hCq1, hCq2, hY1', hY2', hM1', hM2', hD']
    have ha3r_ne : PadicInt.toZMod
        (mkStep1 pr.z₁ q.z₁ pr.z₂ q.z₂ (y1Branch pr.z₁) (y2Branch pr.z₂)
          (divDiffZ3 y1Series (pr.z₁ - 1) (q.z₁ - 1))
          (divDiffZ3 y2Series (pr.z₂ - inv2Z3) (q.z₂ - inv2Z3)) (invUnitZ3 hdetr_ne) 0).a3 ≠ 0 := by
      rw [← ha3r_eval, toZMod_eval3 _ hr]; exact ha3_ne
    have hinvA_r : eval3 invA3 r = invUnitZ3 ha3r_ne :=
      eval3_invUnitPS_eq ha3_ne hr ha3r_eval ha3r_ne
    have hev := eval3_mkStep1 Z₁ Q₁C Z₂ Q₂C Y₁ Y₂ M₁ M₂ invDet invA3 hr
    simp only [Q₁C, Q₂C, eval3_C, hY₁_eval r hr, hY₂_eval r hr, hM₁_eval r hr, hM₂_eval r hr,
      hinvD_r, hinvA_r] at hev
    exact ⟨hev.1.symm, hev.2.1.symm, hev.2.2.1.symm, hev.2.2.2.symm⟩
  -- Step 2 Abel transport gives `log_k(addU p q) - log_k(addU E0U q) = ∫_0^3 ω_k(W, V)`
  have hstep2 := step2_W_U_log_eq d1.w1 d1.w0 d1.v1 d1.v0 hw1_mod hw0_mod hv1_mod hv0_mod
    hspec1.2.2.2.2 w_at hw_eq h3_lt
  have hp3 : p_at 3 h3_lt = p := ChartU.ext hZ₁_3 hZ₂_3
  have hp0 : p_at 0 (by simp) = E0U := ChartU.ext (by simp [p_at, Z₁, E0U, eval3_at_zero])
    (by simp [p_at, Z₂, E0U, eval3_at_zero])
  have hadd3 : step2_W_U (w_at 3 h3_lt) = addU p q := by
    change step2_W_U (step1_U_U (p_at 3 h3_lt) q) = addU p q
    rw [hp3]; rfl
  have hadd0 : step2_W_U (w_at 0 (by simp)) = q := by
    change step2_W_U (step1_U_U (p_at 0 (by simp)) q) = q
    rw [hp0]; exact addU_E0U_left q
  rw [hadd3, hadd0] at hstep2
  -- Step 1 Abel transport: `ω_k(W, V) = ω_k(P₁, L_P) = ω_k(Z₁, Y₁) + ω_k(Z₂, Y₂)`
  set A : Polynomial (PowerSeries Z3) := Polynomial.C d1.a3 * Polynomial.X ^ 3 +
    Polynomial.C d1.A2 * Polynomial.X ^ 2 + Polynomial.C d1.A1 * Polynomial.X + Polynomial.C d1.A0
  set P₂_Z : Polynomial Z3 := (Polynomial.X - Polynomial.C q.z₁) * (Polynomial.X - Polynomial.C q.z₂)
  have hq12_ne : PadicInt.toZMod (q.z₁ - q.z₂) ≠ 0 := by
    simp only [map_sub, q.hz₁, q.hz₂]; decide
  set s₂ : Z3 := (y1Branch q.z₁ - y2Branch q.z₂) * invUnitZ3 hq12_ne
  set V₂_Z : Polynomial Z3 := Polynomial.C s₂ * Polynomial.X + Polynomial.C (y1Branch q.z₁ - s₂ * q.z₁)
  have hP₂_map : P₂_Z.map PowerSeries.C =
      (Polynomial.X - Polynomial.C Q₁C) * (Polynomial.X - Polynomial.C Q₂C) := by
    simp [P₂_Z, Q₁C, Q₂C, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hP₂_ne : P₂_Z.map PowerSeries.C ≠ 0 := by
    intro h0
    have h2 := congrArg (fun P => P.coeff 2) h0
    rw [hP₂_map] at h2
    have he : ((Polynomial.X - Polynomial.C Q₁C) * (Polynomial.X - Polynomial.C Q₂C)).coeff 2 = 1 := by
      have : (Polynomial.X - Polynomial.C Q₁C) * (Polynomial.X - Polynomial.C Q₂C) =
          Polynomial.X ^ 2 + Polynomial.C (-(Q₁C + Q₂C)) * Polynomial.X + Polynomial.C (Q₁C * Q₂C) := by
        simp only [map_neg, map_add, map_mul]; ring
      rw [this]; simp
    rw [he, Polynomial.coeff_zero] at h2
    exact one_ne_zero h2
  have hA_q1 : A.eval Q₁C = PowerSeries.C (y1Branch q.z₁) := by
    have h1 : (Polynomial.X - Polynomial.C Z₁) * (Polynomial.X - Polynomial.C Q₁C) ∣
        A - (Polynomial.C M₁ * Polynomial.X + Polynomial.C (Y₁ - M₁ * Z₁)) := hspec1.1
    obtain ⟨K, hK⟩ := h1
    have he := congrArg (Polynomial.eval Q₁C) hK
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_self, mul_zero, zero_mul] at he
    linear_combination he - hM₁_diff
  have hA_q2 : A.eval Q₂C = PowerSeries.C (y2Branch q.z₂) := by
    have h2 : (Polynomial.X - Polynomial.C Z₂) * (Polynomial.X - Polynomial.C Q₂C) ∣
        A - (Polynomial.C M₂ * Polynomial.X + Polynomial.C (Y₂ - M₂ * Z₂)) := hspec1.2.1
    obtain ⟨K, hK⟩ := h2
    have he := congrArg (Polynomial.eval Q₂C) hK
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_self, mul_zero, zero_mul] at he
    linear_combination he - hM₂_diff
  have hA_Z1 : A.eval Z₁ = Y₁ := by
    have h1 : (Polynomial.X - Polynomial.C Z₁) * (Polynomial.X - Polynomial.C Q₁C) ∣
        A - (Polynomial.C M₁ * Polynomial.X + Polynomial.C (Y₁ - M₁ * Z₁)) := hspec1.1
    obtain ⟨K, hK⟩ := h1
    have he := congrArg (Polynomial.eval Z₁) hK
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_self, zero_mul] at he
    linear_combination he
  have hA_Z2 : A.eval Z₂ = Y₂ := by
    have h2 : (Polynomial.X - Polynomial.C Z₂) * (Polynomial.X - Polynomial.C Q₂C) ∣
        A - (Polynomial.C M₂ * Polynomial.X + Polynomial.C (Y₂ - M₂ * Z₂)) := hspec1.2.1
    obtain ⟨K, hK⟩ := h2
    have he := congrArg (Polynomial.eval Z₂) hK
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_self, zero_mul] at he
    linear_combination he
  have hA_const : ∃ Q : Polynomial (PowerSeries Z3), Q.degree ≤ 1 ∧
      A - V₂_Z.map PowerSeries.C = Q * P₂_Z.map PowerSeries.C := by
    have hV2_map : V₂_Z.map PowerSeries.C =
        Polynomial.C (PowerSeries.C s₂) * Polynomial.X +
        Polynomial.C (PowerSeries.C (y1Branch q.z₁ - s₂ * q.z₁)) := by
      simp [V₂_Z, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    have h12 : (Q₁C - Q₂C) * PowerSeries.C (invUnitZ3 hq12_ne) = 1 := by
      simp only [Q₁C, Q₂C, ← map_sub, ← map_mul, mul_invUnitZ3 hq12_ne, map_one]
    have hdvd2 : ((Polynomial.X - Polynomial.C Q₁C) * (Polynomial.X - Polynomial.C Q₂C)) ∣
        (A - V₂_Z.map PowerSeries.C) := by
      apply poly_dvd_of_two_roots_unit _ Q₁C Q₂C (PowerSeries.C (invUnitZ3 hq12_ne)) h12
      · rw [Polynomial.eval_sub, hA_q1, hV2_map]
        simp only [Q₁C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, ← map_mul, ← map_add]
        have : s₂ * q.z₁ + (y1Branch q.z₁ - s₂ * q.z₁) = y1Branch q.z₁ := by ring
        rw [this, sub_self]
      · rw [Polynomial.eval_sub, hA_q2, hV2_map]
        simp only [Q₂C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, ← map_mul, ← map_add]
        have hmul : s₂ * q.z₂ + (y1Branch q.z₁ - s₂ * q.z₁) = y2Branch q.z₂ := by
          simp only [s₂]
          linear_combination -(y1Branch q.z₁ - y2Branch q.z₂) * mul_invUnitZ3 hq12_ne
        rw [hmul, sub_self]
    rw [← hP₂_map] at hdvd2
    obtain ⟨Q, hQ⟩ := hdvd2
    refine ⟨Q, ?_, by rw [hQ, mul_comm]⟩
    have hAdeg : (A - V₂_Z.map PowerSeries.C).degree ≤ 3 := by
      refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.degree_add_le _ _).trans (max_le ?_ (Polynomial.degree_C_le.trans (by decide)))
        refine (Polynomial.degree_add_le _ _).trans (max_le ?_
          ((Polynomial.degree_C_mul_X_le _).trans (by decide)))
        refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans le_rfl
        · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans (by decide)
      · rw [hV2_map]
        exact (Polynomial.degree_add_le _ _).trans
          (max_le ((Polynomial.degree_C_mul_X_le _).trans (by decide))
            (Polynomial.degree_C_le.trans (by decide)))
    have hP2deg : (P₂_Z.map PowerSeries.C).degree = 2 := by
      rw [hP₂_map, Polynomial.degree_mul, Polynomial.degree_X_sub_C, Polynomial.degree_X_sub_C]
      rfl
    exact degree_quot_le_one_of_deg_le_three hAdeg hP2deg (by rw [hQ, mul_comm])
  obtain ⟨Q_A, hQA_deg, hQA_eq⟩ := hA_const
  -- Linear interpolant `V₁` on `P₁ = (X - Z₁)(X - Z₂)`
  have hZ12_ne : PadicInt.toZMod (PowerSeries.constantCoeff (Z₁ - Z₂)) ≠ 0 := by
    simp only [map_sub, hZ₁_mod, hZ₂_mod]; decide
  set v₁₁ : PowerSeries Z3 := (Y₁ - Y₂) * invUnitPS hZ12_ne
  set v₁₀ : PowerSeries Z3 := Y₁ - v₁₁ * Z₁
  have hv1Z1 : v₁₁ * Z₁ + v₁₀ = Y₁ := by simp only [v₁₀]; ring
  have hv1Z2 : v₁₁ * Z₂ + v₁₀ = Y₂ := by
    simp only [v₁₁, v₁₀]
    linear_combination -(Y₁ - Y₂) * mul_invUnitPS hZ12_ne
  set p11 : PowerSeries Z3 := -(Z₁ + Z₂)
  set p10 : PowerSeries Z3 := Z₁ * Z₂
  have hP1_eq : Polynomial.X ^ 2 + Polynomial.C p11 * Polynomial.X + Polynomial.C p10 =
      (Polynomial.X - Polynomial.C Z₁) * (Polynomial.X - Polynomial.C Z₂) := by
    simp only [p11, p10, map_neg, map_add, map_mul]; ring
  have hA1 : (Polynomial.X ^ 2 + Polynomial.C p11 * Polynomial.X + Polynomial.C p10) ∣
      A - (Polynomial.C v₁₁ * Polynomial.X + Polynomial.C v₁₀) := by
    rw [hP1_eq]
    apply poly_dvd_of_two_roots_unit _ Z₁ Z₂ (invUnitPS hZ12_ne) (mul_invUnitPS hZ12_ne)
    · simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, hA_Z1, hv1Z1, sub_self]
    · simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, hA_Z2, hv1Z2, sub_self]
  have hA3 : (Polynomial.X ^ 2 + Polynomial.C d1.w1 * Polynomial.X + Polynomial.C d1.w0) ∣
      A - (Polynomial.C (-d1.v1) * Polynomial.X + Polynomial.C (-d1.v0)) := by
    obtain ⟨K, hK⟩ := hspec1.2.2.2.1
    refine ⟨-K, ?_⟩
    simp only [map_neg]
    linear_combination -hK
  have hfac1 : A ^ 2 - fCurvePoly (PowerSeries Z3) =
      Polynomial.C (d1.a3 ^ 2) *
        (Polynomial.X ^ 2 + Polynomial.C p11 * Polynomial.X + Polynomial.C p10) *
        (Polynomial.X ^ 2 + Polynomial.C d1.w1 * Polynomial.X + Polynomial.C d1.w0) *
        P₂_Z.map PowerSeries.C := by
    have h := hspec1.2.2.1
    rw [hP1_eq, hP₂_map]
    linear_combination h
  have hsplit := omega_split_identities Z₁ Z₂ (PowerSeries.derivative Z₁)
    (PowerSeries.derivative Z₂) Y₁ Y₂ v₁₁ v₁₀ hv1Z1 hv1Z2
  have hp11' : PowerSeries.derivative p11 = -(PowerSeries.derivative Z₁ + PowerSeries.derivative Z₂) := by
    simp only [p11, map_neg, map_add]
  have hp10' : PowerSeries.derivative p10 =
      PowerSeries.derivative Z₁ * Z₂ + Z₁ * PowerSeries.derivative Z₂ := by
    simp only [p10, Derivation.leibniz, smul_eq_mul]; ring
  rw [← hp11', ← hp10'] at hsplit
  have hc1_ne : d1.a3 ^ 2 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun G => PadicInt.toZMod (PowerSeries.constantCoeff G)) h0
    rw [map_pow, map_pow, show PadicInt.toZMod (PowerSeries.constantCoeff d1.a3) = 2 from ha3_mod,
      map_zero, map_zero] at h1
    exact (by decide : (2 : ZMod 3) ^ 2 ≠ 0) h1
  have hr1_ne : quadRes p11 p10 v₁₁ v₁₀ ≠ 0 := by
    rw [hsplit.1]
    intro h0
    have h1 := congrArg (fun G => PadicInt.toZMod (PowerSeries.constantCoeff G)) h0
    rw [map_mul, map_mul, hY₁_mod, hY₂_mod, map_zero, map_zero] at h1
    exact (by decide : (1 : ZMod 3) * 1 ≠ 0) h1
  have hresW_ne_mod : PadicInt.toZMod (PowerSeries.constantCoeff (quadRes d1.w1 d1.w0 d1.v1 d1.v0)) ≠ 0 := by
    simp only [quadRes, map_sub, map_add, map_mul, map_pow, hw1_mod, hw0_mod, hv1_mod, hv0_mod]
    decide
  have hr3_ne : quadRes d1.w1 d1.w0 (-d1.v1) (-d1.v0) ≠ 0 := by
    have : quadRes d1.w1 d1.w0 (-d1.v1) (-d1.v0) = quadRes d1.w1 d1.w0 d1.v1 d1.v0 := by
      simp only [quadRes]; ring
    rw [this]
    exact fun h0 => hresW_ne_mod (by rw [h0, map_zero, map_zero])
  have hPW_res_ne : PadicInt.toZMod (PowerSeries.constantCoeff
      (quadRes d1.w1 d1.w0 (p11 - d1.w1) (p10 - d1.w0))) ≠ 0 := by
    simp only [quadRes, p11, p10, map_sub, map_add, map_mul, map_neg, map_pow,
      hZ₁_mod, hZ₂_mod, hw1_mod, hw0_mod]
    decide
  have hcop1 := quad_coprime_of_res_unit p11 p10 d1.w1 d1.w0 (invUnitPS hPW_res_ne)
    (mul_invUnitPS hPW_res_ne)
  have habel1 := abel_const_factor hc1_ne hr1_ne hr3_ne hP₂_ne hQA_deg hQA_eq hcop1 hA1 hA3 hfac1
  have hqWneg : quadRes d1.w1 d1.w0 (-d1.v1) (-d1.v0) = quadRes d1.w1 d1.w0 d1.v1 d1.v0 := by
    simp only [quadRes]; ring
  have ho0Wneg : omega0Num (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0) (-d1.v1) (-d1.v0) =
      -omega0Num (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0) d1.v1 d1.v0 := by
    simp only [omega0Num]; ring
  have ho1Wneg : omega1Num d1.w1 d1.w0 (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0)
      (-d1.v1) (-d1.v0) =
      -omega1Num d1.w1 d1.w0 (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0) d1.v1 d1.v0 := by
    simp only [omega1Num]; ring
  rw [hqWneg, ho0Wneg, ho1Wneg] at habel1
  -- Evaluate `log_k p - log_k E0U` via `intEval3_chain` along `(Z₁, Z₂)`
  set invY₁ : PowerSeries Z3 := subst3 invY1Series (Z₁ - 1)
  set invY₂ : PowerSeries Z3 := subst3 invY2Series (Z₂ - PowerSeries.C inv2Z3)
  have hdZ₁ : PowerSeries.derivative (Z₁ - 1) = PowerSeries.derivative Z₁ := by
    rw [map_sub, show (1 : PowerSeries Z3) = PowerSeries.C 1 from rfl, PowerSeries.derivative_C,
      sub_zero]
  have hdZ₂ : PowerSeries.derivative (Z₂ - PowerSeries.C inv2Z3) = PowerSeries.derivative Z₂ := by
    rw [map_sub, PowerSeries.derivative_C, sub_zero]
  have hZ₁_0 : PowerSeries.constantCoeff (Z₁ - 1) = 0 := by simp [Z₁]
  have hZ₂_0 : PowerSeries.constantCoeff (Z₂ - PowerSeries.C inv2Z3) = 0 := by simp [Z₂]
  constructor
  · have hch1 := intEval3_chain w0Branch1 (Z₁ - 1) hG1 h3_lt
    have hch2 := intEval3_chain w0Branch2 (Z₂ - PowerSeries.C inv2Z3) hG2 h3_lt
    rw [eval3_sub _ _ h3_lt, eval3_one, hZ₁_3, hZ₁_0, intEval3_at_zero, sub_zero, hdZ₁] at hch1
    rw [eval3_sub _ _ h3_lt, eval3_C, hZ₂_3, hZ₂_0, intEval3_at_zero, sub_zero, hdZ₂] at hch2
    have hlogp : log0 p =
        intEval3 (subst3 w0Branch1 (Z₁ - 1) * PowerSeries.derivative Z₁ +
          subst3 w0Branch2 (Z₂ - PowerSeries.C inv2Z3) * PowerSeries.derivative Z₂) 3 := by
      rw [intEval3_add _ _ h3_lt, ← hch1, ← hch2]; rfl
    have heq_int : PowerSeries.C inv2Z3 *
        omega0Num (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0) d1.v1 d1.v0 *
          invUnitPS hresW_ne_mod =
        subst3 w0Branch1 (Z₁ - 1) * PowerSeries.derivative Z₁ +
          subst3 w0Branch2 (Z₂ - PowerSeries.C inv2Z3) * PowerSeries.derivative Z₂ := by
      have hw01 : subst3 w0Branch1 (Z₁ - 1) = PowerSeries.C inv2Z3 * invY₁ := by
        unfold w0Branch1; rw [subst3_mul _ _ _ hG1, subst3_C]
      have hw02 : subst3 w0Branch2 (Z₂ - PowerSeries.C inv2Z3) = PowerSeries.C inv2Z3 * invY₂ := by
        unfold w0Branch2; rw [subst3_mul _ _ _ hG2, subst3_C]
      rw [hw01, hw02]
      have hmul : omega0Num (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0)
            d1.v1 d1.v0 * (Y₁ * Y₂) =
          (PowerSeries.derivative Z₁ * Y₂ + PowerSeries.derivative Z₂ * Y₁) *
            quadRes d1.w1 d1.w0 d1.v1 d1.v0 := by
        rw [← hsplit.1, ← hsplit.2.1]; linear_combination -habel1.1
      have hcore : omega0Num (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0)
            d1.v1 d1.v0 * invUnitPS hresW_ne_mod =
          invY₁ * PowerSeries.derivative Z₁ + invY₂ * PowerSeries.derivative Z₂ := by
        calc omega0Num (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0) d1.v1 d1.v0 *
              invUnitPS hresW_ne_mod
            = (omega0Num (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0) d1.v1 d1.v0 *
                (Y₁ * Y₂)) * (invY₁ * invY₂) * invUnitPS hresW_ne_mod := by
              have h1 := subst3_y1_mul_invY1 hZ₁_mod
              have h2 := subst3_y2_mul_invY2 hZ₂_mod
              calc _ = _ * ((Y₁ * invY₁) * (Y₂ * invY₂)) := by rw [h1, h2, mul_one, mul_one]
                _ = _ := by ring
          _ = ((PowerSeries.derivative Z₁ * Y₂ + PowerSeries.derivative Z₂ * Y₁) *
                quadRes d1.w1 d1.w0 d1.v1 d1.v0) * (invY₁ * invY₂) * invUnitPS hresW_ne_mod := by
              rw [hmul]
          _ = (PowerSeries.derivative Z₁ * Y₂ + PowerSeries.derivative Z₂ * Y₁) * (invY₁ * invY₂) := by
              have := mul_invUnitPS hresW_ne_mod
              linear_combination (PowerSeries.derivative Z₁ * Y₂ + PowerSeries.derivative Z₂ * Y₁) *
                (invY₁ * invY₂) * this
          _ = invY₁ * PowerSeries.derivative Z₁ * (Y₂ * invY₂) +
              invY₂ * PowerSeries.derivative Z₂ * (Y₁ * invY₁) := by ring
          _ = invY₁ * PowerSeries.derivative Z₁ + invY₂ * PowerSeries.derivative Z₂ := by
              rw [subst3_y2_mul_invY2 hZ₂_mod, subst3_y1_mul_invY1 hZ₁_mod, mul_one, mul_one]
      calc PowerSeries.C inv2Z3 *
            omega0Num (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0) d1.v1 d1.v0 *
            invUnitPS hresW_ne_mod
          = PowerSeries.C inv2Z3 * (omega0Num (PowerSeries.derivative d1.w1)
              (PowerSeries.derivative d1.w0) d1.v1 d1.v0 * invUnitPS hresW_ne_mod) := by ring
        _ = PowerSeries.C inv2Z3 *
              (invY₁ * PowerSeries.derivative Z₁ + invY₂ * PowerSeries.derivative Z₂) := by
            rw [hcore]
        _ = PowerSeries.C inv2Z3 * invY₁ * PowerSeries.derivative Z₁ +
            PowerSeries.C inv2Z3 * invY₂ * PowerSeries.derivative Z₂ := by ring
    have hdiff : log0 (addU p q) - log0 q = log0 p := by
      rw [hstep2.1, heq_int, ← hlogp]
    linear_combination hdiff
  · have hch1 := intEval3_chain w1Branch1 (Z₁ - 1) hG1 h3_lt
    have hch2 := intEval3_chain w1Branch2 (Z₂ - PowerSeries.C inv2Z3) hG2 h3_lt
    rw [eval3_sub _ _ h3_lt, eval3_one, hZ₁_3, hZ₁_0, intEval3_at_zero, sub_zero, hdZ₁] at hch1
    rw [eval3_sub _ _ h3_lt, eval3_C, hZ₂_3, hZ₂_0, intEval3_at_zero, sub_zero, hdZ₂] at hch2
    have hlogp : log1 p =
        intEval3 (subst3 w1Branch1 (Z₁ - 1) * PowerSeries.derivative Z₁ +
          subst3 w1Branch2 (Z₂ - PowerSeries.C inv2Z3) * PowerSeries.derivative Z₂) 3 := by
      rw [intEval3_add _ _ h3_lt, ← hch1, ← hch2]; rfl
    have heq_int : PowerSeries.C inv2Z3 *
        omega1Num d1.w1 d1.w0 (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0)
          d1.v1 d1.v0 * invUnitPS hresW_ne_mod =
        subst3 w1Branch1 (Z₁ - 1) * PowerSeries.derivative Z₁ +
          subst3 w1Branch2 (Z₂ - PowerSeries.C inv2Z3) * PowerSeries.derivative Z₂ := by
      have hw11 : subst3 w1Branch1 (Z₁ - 1) = PowerSeries.C inv2Z3 * Z₁ * invY₁ := by
        have h1s : subst3 (1 : PowerSeries Z3) (Z₁ - 1) = 1 := by
          rw [show (1 : PowerSeries Z3) = PowerSeries.C 1 from rfl, subst3_C]
        unfold w1Branch1
        rw [subst3_mul _ _ _ hG1, subst3_mul _ _ _ hG1, subst3_C, subst3_add _ _ _ hG1,
          h1s, subst3_X, add_sub_cancel]
      have hw12 : subst3 w1Branch2 (Z₂ - PowerSeries.C inv2Z3) = PowerSeries.C inv2Z3 * Z₂ * invY₂ := by
        unfold w1Branch2
        rw [subst3_mul _ _ _ hG2, subst3_mul _ _ _ hG2, subst3_C, subst3_add _ _ _ hG2,
          subst3_C, subst3_X]; ring
      rw [hw11, hw12]
      have hmul : omega1Num d1.w1 d1.w0 (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0)
            d1.v1 d1.v0 * (Y₁ * Y₂) =
          (Z₁ * PowerSeries.derivative Z₁ * Y₂ + Z₂ * PowerSeries.derivative Z₂ * Y₁) *
            quadRes d1.w1 d1.w0 d1.v1 d1.v0 := by
        rw [← hsplit.1, ← hsplit.2.2]; linear_combination -habel1.2
      have hcore : omega1Num d1.w1 d1.w0 (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0)
            d1.v1 d1.v0 * invUnitPS hresW_ne_mod =
          Z₁ * invY₁ * PowerSeries.derivative Z₁ + Z₂ * invY₂ * PowerSeries.derivative Z₂ := by
        calc omega1Num d1.w1 d1.w0 (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0)
              d1.v1 d1.v0 * invUnitPS hresW_ne_mod
            = (omega1Num d1.w1 d1.w0 (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0)
                d1.v1 d1.v0 * (Y₁ * Y₂)) * (invY₁ * invY₂) * invUnitPS hresW_ne_mod := by
              have h1 := subst3_y1_mul_invY1 hZ₁_mod
              have h2 := subst3_y2_mul_invY2 hZ₂_mod
              calc _ = _ * ((Y₁ * invY₁) * (Y₂ * invY₂)) := by rw [h1, h2, mul_one, mul_one]
                _ = _ := by ring
          _ = ((Z₁ * PowerSeries.derivative Z₁ * Y₂ + Z₂ * PowerSeries.derivative Z₂ * Y₁) *
                quadRes d1.w1 d1.w0 d1.v1 d1.v0) * (invY₁ * invY₂) * invUnitPS hresW_ne_mod := by
              rw [hmul]
          _ = (Z₁ * PowerSeries.derivative Z₁ * Y₂ + Z₂ * PowerSeries.derivative Z₂ * Y₁) *
                (invY₁ * invY₂) := by
              have := mul_invUnitPS hresW_ne_mod
              linear_combination (Z₁ * PowerSeries.derivative Z₁ * Y₂ +
                Z₂ * PowerSeries.derivative Z₂ * Y₁) * (invY₁ * invY₂) * this
          _ = Z₁ * invY₁ * PowerSeries.derivative Z₁ * (Y₂ * invY₂) +
              Z₂ * invY₂ * PowerSeries.derivative Z₂ * (Y₁ * invY₁) := by ring
          _ = Z₁ * invY₁ * PowerSeries.derivative Z₁ + Z₂ * invY₂ * PowerSeries.derivative Z₂ := by
              rw [subst3_y2_mul_invY2 hZ₂_mod, subst3_y1_mul_invY1 hZ₁_mod, mul_one, mul_one]
      calc PowerSeries.C inv2Z3 *
            omega1Num d1.w1 d1.w0 (PowerSeries.derivative d1.w1) (PowerSeries.derivative d1.w0)
              d1.v1 d1.v0 * invUnitPS hresW_ne_mod
          = PowerSeries.C inv2Z3 * (omega1Num d1.w1 d1.w0 (PowerSeries.derivative d1.w1)
              (PowerSeries.derivative d1.w0) d1.v1 d1.v0 * invUnitPS hresW_ne_mod) := by ring
        _ = PowerSeries.C inv2Z3 *
              (Z₁ * invY₁ * PowerSeries.derivative Z₁ + Z₂ * invY₂ * PowerSeries.derivative Z₂) := by
            rw [hcore]
        _ = PowerSeries.C inv2Z3 * Z₁ * invY₁ * PowerSeries.derivative Z₁ +
            PowerSeries.C inv2Z3 * Z₂ * invY₂ * PowerSeries.derivative Z₂ := by ring
    have hdiff : log1 (addU p q) - log1 q = log1 p := by
      rw [hstep2.2, heq_int, ← hlogp]
    linear_combination hdiff

lemma log0_addU (p q : ChartU) : log0 (addU p q) = log0 p + log0 q := (log_addU p q).1

lemma log1_addU (p q : ChartU) : log1 (addU p q) = log1 p + log1 q := (log_addU p q).2

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
